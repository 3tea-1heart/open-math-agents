import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-! # Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2` -/
-- Bit-parallel propagation checker adapted from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean (via LTS Wiki)

namespace OMA.P_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 217)) s
    Masked 217 g pm ∧
    ((∃ p < 217, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 217) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 217, AtBit j (pickMask g (tiles g (low 217)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 217 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 217 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 217)
    let bj := Nat.land s.2 (low 217)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 217 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 217 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 217 ≤ 218 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 217)
      let bj := Nat.land s.2 (low 217)
      have hvr : Fact 217 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 217 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 217)) (Nat.land s.2 (low 217))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 217 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 217 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 217)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 217)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 217)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 217 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 217 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 217 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 217 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 217)) rStep s
    have hs1 : ValidM 217 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 217)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 217 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 217 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 217 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 217 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 217 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 217 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 217 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 217 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 217 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 217 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 217 c j (z.red, z.blue) := by
  have hN : 217 ≤ 218 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 217 c → Valid 217 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 217)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 217 ≤ 218 := by decide
  have hvm : ValidM 217 c 0 0 (Nat.land s.1 (tiles 0 (low 217)), Nat.land s.2 (tiles 0 (low 217))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 217)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 217 ≤ 218 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 217 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 217)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 217))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR : Nat := 0x2100800000000000000000000000000
def initB : Nat := 0x20000ff280000000000000000000000000
def palCh0 : Nat := 0x1d192966211aa7a5a19c268a22432d28241fa3399d2ea8332b27328e3b2f94a698313c2aa29934938225a084639e3a77358c908037968b7a603830369f9a897c7897408f473e428d7f61544c9b564992515b5e41756a684e5c81585a55448364579550483f4a4586654d3d88525f91464f59534b
def palNc0 : Nat := 0x8370a2a7caa3578062ba4a61aa79d7a1e1d179a393f93169b5a1422314199388030968c325e272f252190778f2449948b2ca113348e81a29e3b982860542e3d5b406a3a684c643633924e3c4d7f8d9c5258468661455591898875979542835f474465433e4b59565c504f4a53575148


private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal217 {r : Fin 217 → Bool}
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ¬ Goal 217 (fun x => if h : x < 217 then r ⟨x, h⟩ else false) := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    refine noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt ?_
    intro t
    have ht := hall ⟨t.val, by omega⟩ (by dsimp; omega)
    have hbd : a + t.val * d < 217 := by
      have := t.isLt
      nlinarith
    simp only [dif_pos hbd] at ht
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hbd] using ht
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    refine noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt ?_
    intro t
    have ht := hall t (by omega)
    have hbd : a + t.val * d < 217 := by
      have := t.isLt
      nlinarith
    simp only [dif_pos hbd] at ht
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hbd] using ht

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro r h108 h116 hmid h105 h103 h107 h133 h121 noRed noBlue
  exfalso
  apply hclosed (fun x => if h : x < 217 then r ⟨x, h⟩ else false) (not_goal217 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 217, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 116 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with h | h | h
    · subst h; simpa [hx] using h107
    · subst h; simpa [hx] using h116
    · subst h; simpa [hx] using h121
  · intro x hx hbx
    have bits : ∀ i : Fin 217, initB.testBit i.val = true →
        i.val = 103 ∨ i.val = 105 ∨ (108 ≤ i.val ∧ i.val ≤ 115) ∨ i.val = 133 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with h | h | ⟨hlo, hhi⟩ | h
    · subst h; simpa [hx] using h103
    · subst h; simpa [hx] using h105
    · by_cases h108x : x = 108
      · subst h108x; simpa [hx] using h108
      · simp only [dif_pos hx]
        exact hmid ⟨x, hx⟩ (by dsimp at hlo ⊢; omega) (by dsimp at hhi ⊢; omega)
    · subst h; simpa [hx] using h133

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 118 (s 130 (s 82 (l0 0 (by decide +kernel)) (s 143 (l0 0 (by decide +kernel)) (s 138 (k 6 9 38 0x4dbbdac73816117018db6db58ea8d1418ce40214e91347426d7c00c0567a8f1b3e8419c1832d042a6891799c12d4ccb94a399c92b8848bc7062aa09cc3a45734fc859ca527005880b79ffd7606412f3332b75d626d6f888955c29c84ced8db176916864f67aaf368b4c669ec5d7991824b26e34481d87367037be16a8581239625718b80ca1b2cf024f410d34e051e01e80610e4b547b33e5bc01c95bb2b80c26c378f20c0041a69e28ce0ecf404d543fa06a4f289305adb5351ec661653b04964c6b308373762ebcd6fb4844300c29cb418decccd819c21b335c0613681e06f0ce10ca4ef351e021afa68767a033c8bc07c8cf21210c21cd64f288b8cbb3c3e4830e610d54120611e81e09b00e525906bca8e216fb6a31d148b514e2820de09ceccdda49a03297fa1698cb7c534898c24d8062d2e839b4635a153379b8c0a73ef37ad0ae01eaa69f2c260a024a81b9371ae474120d2d1cbbb108c9c456c7b (by decide +kernel)) (s 131 (l0 0 (by decide +kernel)) (s 87 (k 6 7 18 0xab55ee7e95759401d2940342dd23abd6b602812367d05bbb1868467855de7d4d34bc39ea9a15569f4de31ee99b66a9abd953f71e178c788845dde0db91b175d6ea652083f32e914e664903b0666af23bccc1c1945709b02 (by decide +kernel)) (k 6 9 33 0x29b85a835842716d4084a124b298c9ffc6d626d2d885ca6e8b7252a94b68ccfa67247b5959d985dc8d44a30719697d109b55dbaa664f60e502916e0ed04be50642389aeecea59385a64f65930f5967135f3b606ea3f2c8c8420f2b6de2e2016e24db6818411c46567aa76d4fed0994c64edc638665b01718da762174ce36d5043212019506a1249eff6d793936c85e02ce240ce3252e8a65eb4d63b48459fadb592a3472a905258405a79d1c553a0b00106b80043cc25a9716800fe0271190cbc56a72743c8d949a962294eba3b389493deaacf51e9ffdd6abd03e9344785769109a8630a986aa2450e841af8e3a66c3547f04b1925514b027429483f93fb3a5d1abb571312083579b172a896066d179fc63911c89474ba0e6966f1abde6824280d514f259371159640353d205823f7363980c1afb20cbe513d9fc7266e223b10192c88588de65d251c8482b83f509257e52ea27ff8baf35d6d00403a421546d21130860cb7dad53f96a04edc5d7baeb5ceb3d5da888c124b1cb296bba3df445b7c803c1a02e70a4a3c038a6b92b85c66106522d401678baf35d61ad0a99b6daa51e1e2520ba82acd57b0b96a74ffeb761eb2d619c995b289485746a66515b1ec572b63ebfd77b05960ed5ba43306751ece49188aaa18ee92490969c697832d651e76111cbb0d59808943f7138f0dcfe7951238a4b4630136add145cacc3c9200d22a9040f1393ac740025304b38a3d5514023134c4709b (by decide +kernel))))))) (s 99 (s 147 (k 6 9 47 0xd9b64662918837e8fa4700729181212d144484b4a8ba35546a3d2c84f911c090964407d286f413ed1ed3d839c2d0ae20a20093d2e914fa3136804ed7ba58071d1a99482c1d51bab40084fe9ecad91b1759eabd538886c1e59219f47a330570d614c621206e9ecad04845664371844ec427510da45734fcad6d5078b4ec560d29213e2df376d5d624dd6accec003412396528f2d400a080ed09fd278c4259152c39351ae5f5964b22a05228a76d38b07cce6b52904ac69f1983ae68ae9fca0cfb255edab63363251e82223e3b3aaaac4563cae2178901da14b96d357e3e18c2293ab5914749a76422425842c9d71a19ca85d4e4e2b74b9b38fad30f089091c52e582b20feea29d6cd61107844145a3c900a0fea0ddb6ca3d0b2640a332d817aa3f4bb9a7e4991282352a80586e2d2d80ba13216e40ad46d71d42ab885d66864e618cd82719606d62b1c5247352e123a1f108acf64f359747576110f39da1f807653b3c149fda2a90a6c26ea716c8aeaf0510be1b8f8890484720a08e0ae69bf344c709b310a709198478275b1683981745e22cf7118cad42bf54e9e20820303f55ec5d79ac969d84b50bd65be36431195c565906841da24101738abdec017cead6031c83f52ff18b4ccfe4335b5beb50bdec62033f80babff6fb271b03f43058cc1ae2befc6a6958a20ae0b6b2b (by decide +kernel)) (s 141 (s 140 (k 6 8 32 0x71a3183329671dbf889a3783349fe1a8e45bad984ecad6e51682f114f31b8d2112ba6db0136061a05c341275051c9d9d6dcdcc44aacd64abce527910d212061384c0f2ba7a31168399ef723b1134187492475b608651e5a410aec66f7b5f594ad0fc24b164ca062524aaf3deb66f1a9a110b44ad338218130e6f7586abccc26d740ec139a9e961a5675cb1a7a6d69791add7d89aff56626cecccc34b421babb2506424016755d1a16e20c148154138878368e3525a4d40a215884df2d81e547fc1cb47bfdd6865004a5291708328d323106f3deca4a514289845c6e39fd4f13616c0d59ad3217540f256da8db16fb509452e42505a3b2c9a906aca2b70b708a4340bd27a0ca10bc86880b0cb (by decide +kernel)) (k 6 9 34 0x4382c16e72c240955a4d3abd0991613580cd15b94d52d22b790074d7abd836922196c42c6959d1abdd6c7e606b5d0515acb288f58a21a4fff2b58efa28d3c2c426d2afd28f595ae82423306a1349743adbb5015834842a0855a418b75549c44306b6bc58a21a2f1d9aad218aa9185a3520756d2565372993ae356682726a10818c1a7134c57a25758175f6b9d71888541a637d8d64294a0d0336d0830feb605e09c9557a0586a620725410340fc4362d96e903ea3dfeb8ce28a6b901fc1dabb54e42264808f0a582297524ba07676665c56f529c615825a469294111600969a715a49c550084da933ce950a2e1c5e463e4b5f61e5165aaf54e400c452a636f292c6211c1714506ec859b4cb64fd7d719c10d2f1c0833161e4195de459e564819b0aec6f8db0f150f865af88a133de42d168f4159654f345b4d3c42290a9b4ecdab05f944abc44b4323535f3def5aab089d26a6210422b14baaaf54e8aca4e09b495e13c6f8ba076025feaedc553a18acabcf7942d20520ccd5cf90086094e338ad84710449a0c92d26ad0934edb74966c0c12d09b0a6bd761659401a25357bcc84b4f8f2b034c666b4a823c61470499c21e1329d8534f909a2b764db324600513f7daa2195922b628387951411f24af8cd9d9099c58c6a8e49400d15a4805876208af22c7757d28685d25e947a9d44a1c7319b350c785e16dcbd79aa73def205ee3d6eba0968ad849271a514e6987778b8fadabb54666d75e49607e123574139accf79abc8347cabd64ea767b41b5ef3502f2832d161308baf25e61341b649fd09bc9e915b4ac8053 (by decide +kernel))) (s 138 (s 136 (k 6 8 38 0x1274305482a636acc641bd082cc7dc2ff5a6223dec2108a473190b54186255e567084c97c6449b95194854b2560d71c25465f20690b920634d33b6561fd79908b430acfa19319e842e18b4a419d822f2384180bc4d2130830e7a8fa670b824be0a740b5f68a6c6d5d8faef57e7bc414095d0fede02e43d76c6d698a71069ae6402bfc60d9e76acc8471a0403873084a18c74a024ce193f951be266c1b73843c6bde2025ccda0fec8de56c6d518a7288e066c40b09610c6a1c5f48e5977f8c053523b3 (by decide +kernel)) (s 119 (k 5 6 22 0x7929d0cb210de2c4716817b79094211e41f4f238c28e1069668cc233821f6f96a5309b2a7910 (by decide +kernel)) (s 140 (k 6 7 26 0x4d62721223eeb5c65608f1819321283fad819bf9cc42472af0e680b40424ac912d397866057478d8ecc667b548d90992a8f0b2043389accbe0ce10d8c367937083426a044859245459c1cbd1e200b8398c80580339f8186bb2 (by decide +kernel)) (k 6 9 37 0x266e72880baa3e84620d63622430181ba020e17cb0c14c5dd470b584de025c6e0c6a211f67b5864516c1aabcb4e5ab1571f652c84d8405e9ffa8abc44860d2319884c5cabe301904b0668216e922d2134332833bf985edf105179b8909bc7bed00a21c2d86cb0cd7a8c0b418c6473dc566d20826d44467d4d5805bdf5793fb5905c3035fd5f2b75282ddbc02ce7a104717d19b1368044d2192c99d968318296dd31c1afb2676d25102934d5895d2dd4c2419dec3655efe4001c0631934fb9db270ce7bc44ae332970d76fa8f6b6d7c947cc6d4314197c1cc84cc6e6b8ccb67500b5f636bcd47b055ee084064159ec5c347ca1ea0cc26d7e7622e19cb47888a44484d4d0c3182c9d92b096f559109e4bfc610706bf53636c4d65abb690736b089038958244ac004ae1d1696cde31795d274c1f14b8be84d80b670338dcf98dacb41818c2cef3166ff016d6586d099dab3191f6e84a11406ad3593367da34cda38539696c09c7cd5638539683f8fb8d02fcdd8baf359683140336b332546e1369bc9ac861f0c4262dce7b36ea26d9cc5a340dc319ef0d14e5e595a6d618a8d85379a40670d0176575229dacc4cdcb4d4783768b0d8d8a9098c5937660ac47bc97f85a0d152c6b7d2ccd82f628112ab75b0f99486504671c3cc7169957ca3fe96b5c64308337586e56e867056656bec8cfa3deb4ccdbcae9578be8dc5a5f0635b288640bc05acb3615319bb1e6a31987c300cda5f346a9b0d69a199dacf5f2a84d83302d53e974e22e75510c964ced99b58441bedb690c0029c9542188ce691c2cc709b67288ecda6950091cda02ed1c26d0b (by decide +kernel))))) (s 144 (s 136 (k 6 7 31 0x18e1248219687f193f935e4636b6c541a730e84be03f09731b80378a5e4348e1d07f5b01340cc5fea9c94207cda25b63a18b58446257435f0805d8e3eaec23cacb08b540b708ea5ac55daa7692c9a9e425841ac884238d9f22ddfcf16c115dacb08407f231298ccc053adb93909e434920aed256d8e68ba4a4910bc7d7fabb5910fa293 (by decide +kernel)) (k 6 9 31 0x4382b9048e16e3a4b1d6ed19841a416e8228aab7dcc960d4d302bfd64414ad30415a1b1b3f626aab60769a7a233a3b821e95d910527b539b280a4ba48308297e0c466a6cad75b48060d465d6d2e81fb78d5fa846d6112bf1f356b81d19894be6f0036133b616b0c44f7ae90100d68f8b6084600b00c4a6332014ec3be562c8ec1fd658420d8b4172306927dd49f08b58cf1b0c02455148b580a72d05983742cd1a50d4f2c3b05a9a79899292c1e7969059adb4755ebade902515cf4814090a2977adb4755e9a76442c944370a5c0cb0c455c43f98a50cf96fb084a106bfd61ac0f3cab9648e0b2cb6a0189e2d78210c7bdb9366d5bdf03585adf2d026b6cc7dc6a9de524c247318ec66c40c14dc610bada293b21533620df286a919e561e92420ca2000ba0137bc47dc6220f18924210a337412c3373b1d19b576861726801b805b08b553aa363c16250d9998c8a41adc8414a76c8a2d3c85d16e924b3f955ccc21844dd7f28ae9cc924b0133537bd35f47d924f9715f3b23fa5813ac5d032f833803053303ca2d49646ce66b7c641e709a00525feb4d53a04fec825709b1ce4ebbdac3a51606bed61aa76d41352c8a842055390572f60e2102c18f014d09955439b5d9052ecf9a0d5a0041b2ac10bcb30c28aae23f94402c190173155e16152a73b29770c7cd51d28868a4e67234400f252f2b28da9c44764d7b2b0a34749fa16e10d548209c068a5ec82c762519b353c90f3e54e22430a8b57404412b84f87a1f149e4250492096ccdd106be78aa032e934f2b10a230034829bf3 (by decide +kernel))) (s 132 (s 140 (k 6 7 22 0x124040c0a45a1034863de463ed010027592af506627bcb4341fd0ca0845b81f2e6372e8f419cc420c07b374f35225787872198e924aa593c4709b5d063352eb3de525a8310a38f7948607f3960054136903063507bd34f4739927bd6401e2a84da680cd3ad73148206b (by decide +kernel)) (k 6 9 37 0x159d3d91b175e611f429cccb6576bad3ccad7dab37528f231492c11da1ca8420c12c079470e64fec5c785a818466c4184348ba096023727ff51b2362ea9c3c6a4d3f1b2c9fff8e229c379984184306e9afa1aeb54efa4907f0ae9020288cbe351c9d9dc6852829e434108ce0f43a0fe96190070162b47f0ae0ec038bbdc6c3d67aaf0f24757c26863a4ffe798d76d8c6cdaaaa3528834fc9031ba8c91c0a3ac14300f351f895a32b3a3b0b5feca3f24a88e269e38581ccd45e25047a03ac97faf33f063053435866a40b095915f76c3652b7f8baeb56606413f26960e8446524d429c33847013aa0d017e3473512cb6b08a48c5569551783f82be1646586a59344872023b33e689d00a14f0d4aa14ed064fe06dba19279b8021acf302a9b83f8570123228348e116a420c5966c0a703324920097cb218b10116f31f3c9cac053d0a44aecf3894df2cb8530301654c53aeca3cd4c4d7da790286b90d3e814d2c74a0c0296d8a0c7c1bc14b8c030512c9a5bf93c3a1920b22237ace8e18d9594626c2d798a84d80032d8e44432591d9d247f7128bcd444da7951b63676c6d7d8830de6e1f00332f80465b50a757f505f0c964c5d418050c96fd199afb332001949202f93abf1131190074d31ae185b48f5f028e453913e5c5f423c319e8741fc140cd0069cf006253b48694007d2891b429c50cb3037d00c44b231570c08e160e81ba4f016b80919e6dba3534add6bd145f00770b03462332abb84a3251f2768d0b (by decide +kernel))) (k 6 8 35 0x2c8f14947d0b8e088818b164acc445a8119bfde303b3190cb2cb51cb2c7c44420180a6842af63a8f1b343526800935c720a55226ed06704e6a3940e01d9b3c0e9b409ce5549a761adb7e441aff52ff5b63ebec2168c9761516a4353910619c42029010b708e4ad091c24f9592c8a961a90028d980a2c0d75f842204c4c842a408a4706721725b939e0a489a1c40522e551906fc7c40a83c42002230234b70ae0fc099c251429605a0c6821923853b78cb437297d30a482b83b35f544a28a21906b6e351c8c547c288385a6afcb55534f972bf48d580a1169728023c61471980fa19e26726c5a4d504429d6cd153a8f0876e5416590d2b90c0c0042dccc11c95d8e723ac704707e9e66072e442ccb (by decide +kernel))))))) (s 102 (s 141 (k 6 9 32 0x61a74e12828fdd8695932b5767a56dd3d539a94792ac804566847bd158140371e80cc274b04a24b1fbd9110830fe07c709a10e8f0d0855a26e04e52f35d334803de4ab272c56f0995a70a865b434450cc1394bc9fc93907bd4ca26af24e146bdea2c1b5567c5128d5357a1bdceb1dd4a5c3c421d593de5004fa5d1507f10a3e5369b3b46439a46959244b012e8a5c4511069aaaa62b12ac8f7b2b16506d324d9690e336ae814ef244542014fa0ae8e08e5512492f974238520978d4add9f0e86b6b4bc0d07f293b25311709d494f4166fb4cb0358ec6432c2708909658452456dd9a66e97933486df6aaabda444e28acf4653fbc5c4454da0a6ac4cdce22506c615044d70d022e109aaf5ae223b22b6559345767d0475935759e2a55e8adb444665333cbd58c26634db9d6baa88f1127f592981b9c692f1681380944d4f1915b6949bde42e56c704e163deb22a79380265368172958f40c18c14826a292ca470c5e1e6c715f193e4f401ba9828d24a612c906d053c6c547bd8373909fb279495cf3 (by decide +kernel)) (s 147 (k 6 8 27 0x567076d0ae7aaa820e63a7e75319f47a3129347b187cb1bca9c3c823d24814348e112c82423cecfc959fa2d2971b2483cc63b0f8fcba29209e420c0b80f2178c5610f43c35b75abb110798c824e29016cb284267e615d590d82b21f72263282b139419099ad2e824214eea6a7a1d576abc6c4e2ad5e4251cf39a65449b8c8a1719214825d0767a09269e5219158285819825d3d3680b80f2167c45b741d8136d1992c0a789af6fac93954231a38d574a382583f07741329189a25864108282f129d7e90f1f91461aad9ea3d8cf23dec25d06ed286707a0aa0d49a7e44349b9fb2b5907eca512588504064d01319840a9e3decacc68f07f5f2831115951a0ad5282582f6e709886442757a973d42dd8c25b2823a83032c8ecca7a310b7252893ce699536beb (by decide +kernel)) (s 123 (k 6 9 43 0x2576934d7d419385441c146ff0484707e9af637895042cb2f214dd379e58431a882388764ed7b638a95cabda422410b2c9eaa83f23019c3cac0d3892809aa999092f58398dcb2b9c026b53e572dceaaba9fc3c822229c0580630e77f887d0d7da3b336265a5febcd756faa700ee66d0c823ac83194884d32751ed0344a1e426ebf566ca42dd7c85fb5af620d2e8a71365a512582383f7b08b324aef0075536934c0746635f59b4844765d2d063510c80589374f5c01874d0cc76011b3d7c23bd835f648ac9e768adf641864f60df2564bbc3c9e5974a25e4b6026d6f9b928854e848d0eb3354e12d61aeb29044474164560af2331780992886f2c991108318a98e6aa830f21350529ae476ddb4d5fabb54ea3ccc23c64ca1b08a28155544741a611eda2190472559ea9d4782a699839ad8f55b8e923c6697d21b2aa581af3c420a9af124b60860bc01980177b4ea46159721cd0298e6131d0d1005572381794aef553186cc225cad6188823aa8640a765984186341179bc01d41a6bacd949190fa197d93a330733d0c89439d29a0259742eb36507904e36953dd7da1acf56e0a70412b69ec05c1419a741cd9cde21f35997d405bd41a92d5d6dacb566ca41172c90c22aab2f29a99a853061312768fe12c1d81300e43e4667d2e92008b53b8b4844e03484f0baa201e8e7917864fe3b318d270a5cec6583ac8b6b (by decide +kernel)) (s 138 (k 6 8 34 0x6adf0735121bdfeb1dc58c8a1121386e36c1c52c74c719884d1c95838a47a98d70500a60b0c144049afa1d14605a709204005c8e213637534511b3198198f05cc6e1d289ec65e06400c22aac0d3e91c29d24be0c69630d1f561bf26adf013988a5408e6c6e546d53a2a92c0246106f60b376649a2821d07f250c6021b28845f40610a8dd5147a14ef610dea1b0f80c9afa0c6320a4072f06307621a548f2b54913b009ec2e5f073546d1d9daff68b2626b4d14364d7d21885eed027909b0e6b67b2a36876e19b262cc61151ec6d84e10983ae35b6f2f5a25de36755551570a765684444e3d230ebb25638d3272a56327f7358baff5a6d1f491bf484da2f8318b8c420c33a199b232740cd54d06c2004be48b4d518f68d2f8318f9ec6bfdf42e21318419d9996a4 (by decide +kernel)) (s 132 (k 6 9 39 0x56780c6f67f14824648203238245e670174ed9205e5a096b9dd47e5aea0d043183f7df21b8a184d3b0344a161e443232c5f18690307ba741fdec05c05a1ce0fe0ec13bf801babd9c018a0172b3cdcfc61bc148325934eb320b9a0981824ce71413720c18d444a603fa69d768270827f7848c0a72b745387f473b4c3ca26e3ad5211a5cba6e7b119f8023570d2ff047198f37c8cc4a670099274f62e1a7d34754d4943ca4d3ad2e6afa460b24a39d98e13602122e32d8216231a9a92876a34e6492e825a6a49a994b73560fa0c60fdf58b1e80d662a304ad4b866ab242bb894ad30f28897d9ec2ea50dc60390ecfce1540ae05eacd1983983bbe434c218c138cbaa6e38e968f05834706554dc62308248c73f5ba468c1b813900120935ee519e56008347a11e52623ac97244d1f7e161ac3a47ba9d9a92680a06e0966114fe17188244a491db91f8d863291599950615a258030fe10c0780725fa2384dbabe868edf57614d2cf1d643 (by decide +kernel)) (k 6 8 30 0x35681596e29231129e8d371f35228349fda7928592476704f5749e72cd233e81340bae1b3e88153a8d84758e05349e809bbc25648e3b1393fbc24d29f7dab751e4a70dd4de30332f75559272395b85934231cfd0514206610f68f9ea950d8951c4e6d50659a943f980102721787e4d7da253e8588cf2cadab0232489e298385965b48cb05b92954fe8f9ca18ca44e0120975eb798dcb3dac9a7e232004808dc1fc3192b1668a1ba4587ccac6d83ae3753d790c6219d7b902254d7b21a15143d0e9e425605730dc8aeae4ffe48a3098580af95af30003c31be84a6b235762dc9c11ee47f512a90490139e90611d0a99580057d3d5d84a686350edb233e9ca0c3a251527be5ec2d8c420d238ecda1a8012c22e3110b86640cb (by decide +kernel))))))) (s 87 (s 100 (k 6 7 25 0x9db1484a2a0daba498c4a61e1e837a2b0f20a1849d7dadb2b78aa0feb64561ebad67b290c02d272f608874491e01404ab15c1cd9c15decb26c5daec4d7e2264eb9d6d87904e2a85398aef651784404152344bd2481358bb4c155d9c353 (by decide +kernel)) (s 141 (k 6 6 27 0x106de610c1a9894352841b1351e2232e3d76067903f51507fa9747134f08f489d22dc3394941a09455368139932c1a290ceda04e91e3e80f7938147a3a32b164e4f18ec8ac84 (by decide +kernel)) (s 138 (k 6 7 33 0x11b659b4f15c41c2a8243a32311c73ce84da131e2b8a5f412136eaecf110a6af2985432123ded396096dceb4c2412a8d94b60b0c9d8e7c810c3e874a27bd6426d02c72131964ac9a3d2700b05a64245e255714ac0d3e91c23df5b8 (by decide +kernel)) (k 6 9 43 0xcc810b8b420d15ecaaf6b31f6949204d18f902b4b731e24921d5d6765914d506c9103c8cb6a7d42c0073418c7e5059c34659d201b411cc7b50c0860dc18ce374ed0abe2ea8da00620368e4f08a431492e193eab8c297f35f47051c98db53597d6d618cbc471d26118d45226cbcce4ac70a76890046e4feec8ece6895c295d29007d688e0a468a48e293b37243374b700f550134707f08e9a4625200072ee24590c281667cdb23476f67a8f506163de09badbaa69947615243000591bca3689461c2abc0d21974d1b9322c93c752ff48c3e07e7bd7496390260a188e290d0b9434a4357ea76ea9f0e4f075466210d4e15225f404c97e8017522069550b91c26cb418c259d3449481b41003c353933e0b3223ae136d9ca3f3eb685381730d8d83ac76b2c9240da159db0758eca3d3d9549c29c478634d3c6151eaca035750f08821c21299aa896a2ba62026c417696f1889415c1998a00760a552c5b289ec09cf7b4941ac938e4ec76320b6924ccd10d129240cc1780f3573e6be0a67ebbd75ae30f0c9ef0884f81783816dceb0dbc223dfd05d3112bd5b54b61f3070f3190414108246f4c108737636aebed65aaf6b3f86c5a5d2a84183f06ede48b2110fe6aecbadaef02652c2d09b80a128e8f504c1082269f5290022d84af250f505a3248530b5de2a3f1800524011f5ab3 (by decide +kernel))))) (s 84 (s 138 (k 6 7 31 0x62d32387414c5d544747bdacc659150cb92e4a2eabad645472311584b0ecd9483431d922003187d0e831b568580ed641789b19411ef69405a326690615d21b205b3185423c454c0a5a9a48aa7a6605e4e5a68a30c58fd168319eaa9078e606e07c37a33327bda9292c8e3fa (by decide +kernel)) (s 141 (k 6 7 30 0xe6e4e828a1d313979308654c7e4e6c7550ca99c70607ed29661392e8258727c50538c827216d4fa9927420ce3d5b3c654b85bad4ee751f4b1448404e8261491696cda2df1df1752ef0a0c290d40d2a29a6898a47068e3ba4e6998228645440f596601d3697418d6c0bc1396f7ad2c1e5cc93d88438328291e30b380a7216f7b (by decide +kernel)) (s 123 (k 6 9 33 0x53d4116cb0f40a027225e6c511c1a2231354c45b2d61a592108c554d50d24103adaec9a00eed0a70fe4a0960fc1420e81b945f268d6e66b2ce41b94032687f2737a2567b4183fbc761ba833a9718e4226b811eaa27248ca31a40308f2d02f0166cc232d8530c4d34606686530b1903a9698d999d66616ca6920411c804158c62b4dd4e2e497d9caaa88030ae1390735963611532018d2a212c3b4ad0b2d63aa36528f0d213969615103f42d96aed4ca1358fe15b2d51ac31d4979e855e50f4ce4d25734e86ad28f3fb035e6b6d942220d4bb19054cfa313969783a09516d249741bd67b2d96a9487f2304ba39ad8239599facb586ea055761fc0b863512581f8272de8555411895e93d6d4fd6e702f5af15730ae8a75f00b4d73c06309ca0762d7ca74146410a106072e023356c7690c4507f2f24f72f4bb83b02ba820a7311948e99b59ac92a3693084305ea0f423d9c0ec1395961ba96433869b500c1ad813430d57461f92dfd5a2b506728f229c3f8470160bf5763ec5d63b2897c87a366308a9902a8c6147393f4b23648d0ad263139006b42d14d90982a055017c962d3d95b1761ea5c6c221a927a106ea3033a4309a6e3 (by decide +kernel)) (k 6 8 28 0x637981423839867513c6b6bfdc184d08c327423dbcc2730030fe12ca01897d9e9aadeeb6d3d99b23636bfd6b80356636415d027053f04b486a7292c33f57410c20476173a7e4929200062d6b45b1c06006f4bb0e829484786300e4a04ca0181fb8b4a87f441ba68ae921bd8461540bdc8a29231a875194b6a662105d83e8d400192c13f4b666c6d61ba900a75f003756d373b11e33e098883030c751d1c7e9ba05089a6a18c25ba909c533 (by decide +kernel))))) (s 81 (k 6 9 28 0x12932d25de0fd1598686b1df42b90f7f9c8fcc17447989cb5668b831a4ac75304b313f149a2d10d03aa88fc1fca41bd4146b7a2992092500b725249449608e6485e02170635103b6950f0dc660ce0dd04bdd24a38630aa01661c637535de85915807958ae2515bc0ca41391812d8f5400063098be5cdd93b175fef114b0c3c8ad202208200950c56f599c892f4121064a42697846515706901592554e4641cc909128b400d02d934d2f064726c582f904eea6508318d61127f3920a249f15abf56e620a91e5729329a2d33247bd9440ecf464c45b849d4d250605d141fd03c8697905cc514bacaf475948f96c32d5126ba50d2b9b97aa08cb0dc0ddec8188e5181689467951653d5872570ef1e4d1ae960b1048c906ce58022e78f26e45289c9b175fdea21138c5004320f232f6b70f7b (by decide +kernel)) (s 138 (k 6 8 28 0xeb9702c5c549a624e39ea2d32b109c28be9cceac08299146148b839bec154404d55bab36570c030c149078c0e3c5ccd81ba96c5e066de393032314c2c9d22b45c6cc41554e3021c82e604daa8039a988b43cb928cc635535e30390098b1ced144d58679a5388f076ba03ed3cd0c601b83ce4e42c5d7dabf6521340129aaa015530e476b7035e68a1b109cbab3327bdcd3 (by decide +kernel)) (s 141 (k 6 9 31 0xd59a52f2020e672e3986397ba35381832b2b632c533a9c54da2092e92c0fdbc04d53578644174bdd63ac3514fe4a864d4700355ec8904c5e4c239530c9f94912a2670030d1d785e2d1d28ae88972396cd9b24508019e4a0dc328ae825981d0d293b4a94732b5ee8292f25d2c9d5f728ac303fa0869420f25d04b4d66b6a9880894c22555147903b694edb0de4aa62c2254d732479482920d4b288e8e4c36c31455e3e20c24a4b2c9848242ecfb47ae88482886590daaf269209fd7bb287cba210d19515336a7d54b547471b2e0e1a9e59e80f55544d9ca5d366d36e5ccf14549aa00d582a92c93deb9e431c9a12d64fe04b512f12906d0334d5068639186ae134275f6badb4a2ba08607c9cd8bc66476cb303a81b40ec13b83b1598c422032cd6a16e298f7b9a654 (by decide +kernel)) (s 90 (s 147 (k 6 8 27 0x189b108f4850228b4adc2b97488f02e3bd69082485013934d5147a393ca63276b57f3e5eafc24f429ca32b6b029000429a2e6f10901a8cb714ac4e1f429c03a8f47b49aa7694e12d3fb80143443559f43a7e406ae1a6c45ea41096327b346a49fdb90112d143a0dece4b03f06e04ce920d9c01dc0e8e93fbabd0c15df4a58e311997412ca4f5902c80349a14f321a39883511c6ef3386412c1d8174fedab803a14ed21afa20edd04b6f00728c290b23406aaad17bc74d15504e33cb9405e75709b (by decide +kernel)) (s 123 (k 6 9 34 0x34dea412b7683f83f28aaf081880998bd5d0ab5024f7da19e01302d9e431cbd6e22213a9eb5670a89fc6c40659af565184a3508e01ce5ca64f0c0a14d965a48f06432c3367a6a392762bfc650c07c9c72f144e4de9c26de28dc0c15d59500c453d3d4a4bcd651e4240a231eecb2d09a5294acec9d528db2ce501abe4c07a9af5669ab7979c4c1554956780a04d48dc9e944adfa189a1fc0b683270b9541fa698614947411a1fbf935e4d29631007396d4dc9b2d5760451c99974365309cb8c45446c56f8db28ca64e082c8c599407a05c6d8baff184e59676030d9297a8a5d3107f190ebcadacb51fd44321973cf285344d226c039a833553087f01258a0d834740300df409ccba7a0301700e1bc7f25650c80a6a46e503e9b435e0dc2e09682e02a8f4a248021b1ca00318874ec6015cf1c9897498a4dfd500b76d07f6500c144946ad5c6c450a72018229b405ce4c568304b04ede357624520964d0b05b9d941e4308a7367a19a580a8b9941b1021acd83c8a028917288bc0a7a653b1080b0a5964dc9d285753501650df8b443f9e9b451a4bc72e45910ea06b18bc642a13a5d82d7a1fc37a581f81331ea2a9060a2c28e033792466086364260280b43260f4b0de2886411ce3 (by decide +kernel)) (k 6 8 23 0x2d3f7df60fd02d730babcfd45018cc12cb7b80bda574a4dab1f5bfc3225869a9c60b9c249031a0194701f11f6f86412c88cce660b5348314e23cece0b47636abc440fd0432f11caa78bc2080ca5fe882c24706a018aaf938c6f54733805ccaa712404ba5230d5b2daa8a11313f24959a7ad741408e3529311a5b87f417d0d75ba81579820175283095b1698749f2012e968d5dcb80a1a800f1c9d0f293579c033a6a00023cb4d4419491cb1a0c662d03b55288b7bcd3a251cbff3958b98804bc95415d35b5370a481434aea45ea8e0e6a93fbd3d91aa338e5c2252b7328143724109654b8327e056a5c33 (by decide +kernel)))) (k 6 8 25 0x264040b1f402ca5960ca7a05d0be454f183418e14480a336866865f6ca5130aa596c4f64f336b860a2656f20aeb5b6a20281e5d4c0129b0280588a3a8100491cbe1c585ab315303d66b697430a982c596847266b6ff1b213781bcd5d84531854002c64d802fa90944c9c63b3a982001c30076a2dae04d6cba1ab728e09419d6c909460042959c31e1800e1f4ba4a3b339ac26b4bc5734745d58388b995099ab0560f46a4041e30586608e718666ae8c81ba13106ba357ca421500406a8a38c6533 (by decide +kernel))))))))))) (s 123 (s 140 (s 94 (s 146 (k 6 9 34 0x246a51903b0e742514076d2025de22771ba9e9d04c5aa0c957534cc9593cb21674132d4b179a4b472a6730ca1914444aa28202db6024aa2ca4518b3d4ba197404d4c1bc0b8a999ac74115955c15a6ec72d173178754cba09a05040fd350c4ab065911a7e80baab822a3d647d12dbc92cbdd44aa011d01ce5fa74b59626c74055c06427de86831889b7b6d26c63414e1fd403b250f248040b959de6254a5034921709b427dcba0d5595349e56120c743304d861334467590ebec981209550b837bd9fc72cc8864921e289b87472aa350c62628029e590c8a88d1715a6e0b06d9ee282a2aaccd85a59e45486193d7b40a639b2415fea0c5432924322a9724d824a2a1d0d04847889a168a04db6a31131007351b2831d492e947af8651c42d8f60b683010d216d3d164431132e0e55991773 (by decide +kernel)) (s 154 (k 6 9 38 0x1137418ae5a6b1cadce8d4c0a8c561a023cc3a5f0631900309073ca0edaa010b81d8f6d104745014d2b70e2127269b050ea049a827f0b80980f377c4d95a474123b008c3566407d76505e7d0e9b41233128b418c1d9e68902701e84fe8e184535d4ca21272298a097454320217339c01a03e2b9cc56626d0740e190964aa11815e97403a793d7c30ce76b1a4abdb4e0059c14891eb623a05722196d65076b2e9b1792c7be13112b352e1a6ada63c74da7b0169b0802e56652507e0aef3bb563ab30d651d3c97496693429a7e9428a26413280a018aa28b03420c5c3a3333985936ed3a6c622b7b0da186ab509196236e86411d6ba19b46af22a766180484d9d676b041d0fd349e4543138f5851cf66d2e837889e52b02839838574edccf6024b2d4b90839e54184b94a974c52c0ada2558f24d2694a1379d946dbea0c1c9a0fe56614f8bb6eea63635152492b4868ab1c06096da07e09c01996cf1b2a8045e07363d41b536664ad284db4d91145c4212d8d41868acd46a5088d90cde31eaede505190f3 (by decide +kernel)) (s 142 (k 6 7 23 0x3b73b2900d5a10da02e0a02bfd73adb4318a00726948e92412c2730d321e01214318ba98ac0fe716c60cd04ccd659d8b525dc45ba00377168e8219cb1e72cd684e0504e0e74c322264b3c42819cb1c5e7fa4840465147009741798f3aacc843414a039d31819171eb (by decide +kernel)) (k 6 9 33 0xe78331ca069311a8b91c123ac0a3df97243bdc6522e1060a02a0dbac030adeb3391d015b841bc006d2f4182a6a6bc318f40f284d9160f9473e9fcaa570b9b4be0934f4a12dc574078b72507f5d219dc63cd41c1acd6eaec4d71ad7455662e31e09d65fa5ba3b0355ed212be4d3caf255b0ca231eee40120733763656091139e769e07412490036977befb426b029ae033c9394e780a5141b8a22705d0dda51043117c9d3cca021bd0df635f6b6c8c6a127520790d2b80c3a1960376332d1611d02b3aa61909e218b3a98e894820155e65c38bddb5c9e0d1d426d1a46e2735b52e9639530d684e3607e0ec349c8a02910129450e4b6b8a06ab139147509948036516edbfa90cd1c4e561aab2274923c21a6a88d5cc3a6d01104a0a28320104b1a52829cc5a6f2b3761988f6a8d2f0d4b432c14b874da029a6e2f2787574b36af652d3f97b135e6f65862e5d0cea5c40e92a6ab367b6e83701e024a2dd2c0fd4144d311a84b08600c65c8d8f58d4ff3c81f8d37463d75bc00ce5d157772f5deea017f269a8cb954a1703f510e69a5a6f0c5d1911edac7375b41fc23b407e5a51226a49bcea0105159e934db94d5b4047472b6d44c9d618d920eb63315d05734dd98b743f06e4ef6bfccd97b035f684de088c98f0fe05aa6f0b83f8496ca3c5621806e52d284649049440dc95c8a5c6b6fb189257e861125570494412ee546ca82f222194f31a5ae923048b924125113997ba9dc1a6e5a8b90cc8fa2198f78d2e28e4d24845e8e568e656108024328631eb16b24ce086ca5a0260d5c5dcdd9850f342 (by decide +kernel))))) (s 142 (k 6 8 47 0x1036c057704164c63ec3d73b28740a4d6018c25ac073b4c84e145ccf2252488dbeee5310980d2114600eee00cc33ad89c02627304301ea9c419685768110de4908040bd8c900b2993adf5b642350160a4f38cc914515d1d07301e314bf9a8e0de82b7d3c22efb31e154cbac85c57c3a600be5841d8795da08e92964c58341cd2b49ebbc814842083a6d01339ff4c2c4dcc2e193c8949231ef2b3b14a889b4b805e108c9eb89594a22f20a7011e91a9371698f770594c351fd9ca08ce2a2013087307e32e79cd7e7090b49098431fd089c20f555341cb9d4c465031d26c31fec9adb4f70e2c1c6424b5ddcb9c14f4040e2150461d703 (by decide +kernel)) (s 146 (k 6 9 44 0xb6690a8455d642696c1d6388905e44cb5d4ce2172b3b97b8828449a5e452b84cd2d75ac74168deb5b0908f185ac6c25816a825ac095d06eda330072d0132f706006b8cb46450479cf8afc860a57cd2ccd75abf750790c2ae6194f0b2a04a08c784010500582e19e8484da48ad8bde2602e2164ce835a74c82169852575a78398994cd2dd4e6577d080713ae96a0da4e1909b101cd5e4005c06096d276635ee6a9f4de4f39834dc117b749e52b30504ae6c530c1c146e0812d97b0b5d6b5d0cf221298e59373ac0c54a28af389adf57eea14e18c1463cf41cca28a993c12c65d06a8d598a5a30122e7903b7b00339eecf6bc9b0cba0a08827506abb31ed6c8434a1794a3d60b9a42a3ada32a0d64cd37998690f34b676c0d75a298f093d3683184b506d8d3c863b2134b159cd3 (by decide +kernel)) (s 138 (k 6 9 37 0xe37b81fb460de00ee24a1be81258640bc098072962597a8b4d61a8f0d054846411b85bb3909b89e008293563d6b30830ce34e96b1d940ae2316822a6426eeb5864e650c672e89f6db299bc2a04c74122f0732b2bf1b068eaa8570925731191d1e5a420a028242e508120aef6130282765159a2df59e4221548c01b998e8575ce161315965b46518c6839ba990404e5bc0887b2a9198029da6dcc10837979048034b9c460b5c6d6e1d2d119c04873710a98781261172c634a2a9cb7af1b4add136924b18b0375089554474a8c354c31c4c2dda21996c9604eaa3703b1d21299444c81a3c5a12322b76095a3b3c850b45bc4251178438550d11e02f332400d4c3aa210601cdd6cf2160a20a6f5c2663d9cf4d7e4e5d213b07814c6d0984a76fb0083b25094b129403f59e1a0a5139509391584f5c4c4071d87564e98d5a252a878a20913611c0198f606260306b4b5c7c886c3aa9b5d90ae93814b424399eaaa80737661546a626d6e1363af1c41dacb6c692131e96422420a567958ed126a6611e20cc44509a26e9c6bd2d5f8298fef54c11ca9cd1c040cd2d67ac7050851400305342b5a44b64d1b1e807080e311060a23c9c84c14d0398696899b9734c5429464eafc55e18f42600e424ee53388ac99a338d4073579557852f2fb4d602801f20406173c8b5957a6bf2d07f1b2d313213053b854210958c7b318d370f6ed06f6711aa6219380960e614e660c6a207e03cc7b1229c572557e7a026560db657ec3c2588909b29c8e94403cb59d703 (by decide +kernel)) (s 145 (l0 0 (by decide +kernel)) (s 152 (l0 0 (by decide +kernel)) (s 154 (k 6 8 31 0x2e3a6078840e10ca0a94c50737b21355eea0d4978a202651a23c608a472483f8736d78414e1419afd2d59a868260a686c6d4ba460e10d9db294198f409a2e00645c7d8561a025156c90211488015e97948469bb1b4357ecbd578b97594ea1d052bb1519f098e8195014aa16e9251eea410b86c9a6e683163483fb532b3a5c8adc8e5a612d944e7908959978f40a51e86026564d4903f6d6ecc3379b48348492cab3dc2d4e6d584a0662e0e60aacd94a5c3461861c9a70434b0ee72cb11233b839b6849004829e40c49a1cefb17073a33833016b2fedf7d88790712b0b89c1211eb (by decide +kernel)) (s 86 (k 6 8 26 0xac91272a8e80089b4dcef00b1708f0264a6051b432a2b4c44c1b81401b5a50d2b2134d16dae0928940407e2600d2217bb883dcd7cac08a1c467e55f039548c422b219d2e2db24ba0de8ae134654601fc95a4b4c7b8512d0675b0b853bb991829a45642622e93c0c08f1e46af2ae7d0e9ec049172e253143f71269914260a693bed0c7a34ec622ae6d139157dabf4260a073122aee2b2798531634 (by decide +kernel)) (s 82 (k 6 9 41 0x5270b6aee25e5126bdf69acad89918e5a3aaaf77701824d0ee8eccd81aa97bacf105a67028bc2a0e634caf25c8728928a383104a293dfb844f899b6e9e419a88b874aec2426fa2e30f2a325697b2d59b6369ec0d63ad7653484bb8554bb078550b924c9ed9eca0846586613312ee51ee7381afb5eea5de40c123338814b2ce43983955343409d158565e56586ea36d0ab6550868a5c6b3c212b48b849ca126d264088602dcd49423c6900e29ae3cccbea70dd2e1828be9344ac2b4ecf129c28bb844fa9db5c8b72d4d602e0aed1d1ed590cf33249aee5e5036681cf809372d5c28b89e94e618038051409792b322cb3f41225378a2af54626f658297dad711ed2f15441cd3c9425dcc0c4455539580a34fa2d04303e460939686c0ddcf20e0907f4334635da75b65e0a01450b89dd5895a5c6b6368ea3da7ba9081158149204e12790c470835b34be8d1d9996bc702e1d1cb6369e4aa222e2ac3606862a88656666b4d67aa31065a12710a86abb454f288b971b1282dd6b4dbec3415942a0e695a5eb82a944cc30bcca52e02152714581dae423d9b534eb3546f8213 (by decide +kernel)) (k 6 9 33 0xa94bad99b4971ba904f442272137126b061096e542050c611bc00ddc05c149ad20605eaca8f05c3271f343980bc01380685110d2124801d18f6e5c0dd1e66eb586c2ca6d4d1d129dcb4c84567d0c00e679039f0aaeed7971e45133488b8e72f63e03da5b5a0c4525339c5dc626d95d66c05426aac6d87453b1f5d6b7d5f9893c33edb0084c44153545b5e364e7108d5e0cea209609c03bf9399a91e9e86272133958655a293703f2d700a11e20cc78482b26634a374b636502447e1774fc22e5f2d974258030d775ae865c4dc90ba11d0df280a973b36363eb7d5fa428020de220ac33b61283f606ea1d0b76d552521bd2e84d2040d6aec7c55cf2738b0cf4b686c8d5db89d4dab4db16acc559742385ba01a8450475d686e00caed3710ab684a88e841839d674566abd51f52c408818f0d4679d1cb5363684cc7899f4d50655780a4752d33702924729a2284d45b5a6799244e1501051b8a26a8ae86b5657772f5eeb8d67ac7586afdd4ca0511426e2100a00689bb433938145461400ba72f4b2b0d6d66caed319317a4cd32542db55e2a3aa8c9c4a9a025d617c6af3426b2d59b293c7a1369642a26a8b6b5a5612f306f482001a285b87f070c289e6064a507d16ed5d61202210de46c6c7d83b035ceb7d59aaf49284a0de9e750cbcae4deeb0d69ac72b213054d5169362c899a71f636ca6822a62712aab88e80369593c84cb9904555253c0e56684c01b494bb08e9e9f0742a0a426ac1da5b80349f490cf01595facd78fa5d1d259a5b1769879cd3bec24 (by decide +kernel))))))))))) (s 77 (s 145 (s 96 (k 6 7 27 0x1b2028094180b812c502831b09b8f34e97ce611e19db4f5d1e221558ba66dde644d6629c2551a8f0f00f1322bb8cda4053139fb3b596ae68ea3c144cee393f36a2a4cc920192a88330da9cd00666e9143c22023022a805ac512f0373d51e5670ba324d7608c1a42666d15b (by decide +kernel)) (s 94 (k 6 9 26 0x1aa5c327111ed1d54e61d00f0cd326f3abcbd80398e54e154a64885a92a86cdb80a9d24162b8bcdc833380b92bd4f13d287004b564918b1e9733974d20d3905e61a91b8c34c21369ca4830c96213fd41e630a8c30ba5960e36c3d73ac3372a30cea25313854cdb818226652103d026f52bf55eb1e41a2e5102947d2e8cd92b2c980630fa6106ea3c27c15c9e9828e04cf1925c240905f1fb9955e8ae69de6e3592c75464e285e02e8a32bab5b09bb88c00ecd34f58e4aeaf1b04b36e94d34f64ec63949714fccd39c19d27991545413ecdd03349f41b19dc66c0351855244a05dd5f50c69575794566565ccd19c6479b4332ee40d2460de318533da41899778674feb3d8fac71b2401e9a426da1a4ce4e222a7261741cc37833164b9e4c19b426fa941b3682e1aee5d0a9c55961918c642aea02016da4655289f49a20ff68ce01d4cafc6c2a0a18eab (by decide +kernel)) (k 6 8 31 0x44c92b0d973ac34550e2023de542a7a251af3118cdf5185154c9f40bcc2c3d06340d9fc3c1a7a455802ed4670d592b213050cd04dcccb924a3bac6870c219c37bab4845c44a6605310e806a61b28a28aa2b3f029400552c372e8839a779afc6c84c155542a9d9c3d645e052aaebc81b9ebf6993884729d28288269d02244f0f2506e13336fb923d49d2f9fcea0a92321550661704b3d78abe66d83a02e504de69e911e0a396695e097d308c81bbd8826ba3323273b8f555a55c23d0330497a67e16210c59f09abc4486407679588aec351e1aa62b3b86c9fc445429be0ce29b14c219c17b858be011abaad7d73ac75302801944d77261011847a43d19b426eb3679c845918e065ed634 (by decide +kernel)))) (s 95 (s 149 (k 6 8 26 0x2ca500646100a50f2ce717b3d47838f4fb509dce207283d70f25665509ab3e41144f5a1aeb586821625233ca135f6ee456c52f515aeb5861e502a6d9ee28f61507245d3d10905c4b8c2c0a491b3aa6212e8666af25c491e4daa29a3d66600cc66d7c5020480f1af12a8cd83710421525230d6f92401a4d0dc44669e563365025cc62cb6f528add3f87904ac128adc26a8dd10b6d503f03e760f30b59e56192c7104a2bf71ad74324a13506366a9fa104a119c4679248f46caed54ca21349c4a0d8cee59345a54ecb (by decide +kernel)) (s 141 (k 6 8 32 0xa95a7ab0dc4b263059e34b865c90722b0ed12a24a10b58474a0045663eeae1b557ae70f319a402c31f15acf797b99e3407961096b26aeb3d6059c78ad65915f8e5e565ac735028740fcf587281338526306ac20fd2561b8456f2f1b94628ac03aa8f555b5e41482a094553a092e803a6bad6e4894a1145a4dcce4b2d3763ac342c908a0dd1eee755e0e48c72046a58e7aeaf9a2b82824b1452c8a097901e7acfd6c8add4b45c0fc039d6e10ae967d77a0fc5bb17e96fda8146ad2b05ce2dcac748ecd8e675c29d57bf0cb4b7e17899a56028d4c66a3 (by decide +kernel)) (s 89 (k 5 4 8 0x44d06ad1a5482e478d34008fcc2b924a (by decide +kernel)) (s 79 (k 6 8 26 0x766382b8b7fdceac9c955c721601316eaee1d43cba092d793d5157efceaec5d7195915838e45c7a9a01327756d2d56ed39967b8038010b8d46aeaadfe6e4efa4dabdd925eab7f97b17750f368475ceec7232b7b67ab05814820e211891823899d678ab8f429cd44a4649613d6aa22c88600cd45c0dd8b908c4cdb4a88a708e07c4cecf07f44905e88b8dcda5f04706e66fcdf8aeb390572535fb84901a67c82f3900e01cc66d12e8378477f04829e33f1b340e6d49052ff1b3 (by decide +kernel)) (k 6 9 34 0x179dacd5faaf58360b21309510aeda60d51423d9c32255ce5a1125c42e5e7b8d5c47951091fbdf6d659edace1b22802a9e859c43a065ef222f28f63ebec2c027712a7f5ce82c6756acc39795ae208f144dc0a2300173386b6c0258e2af0948cae3532f072ab98fc567a7bb8c5e0e349935033d8cd83895e50368315013383380777303790f1298b1621335b85878f780761007ddc1663726f518a92856c9213f759a894d92002b8f4a1602f31684328566c948cfa3b3b5b1f4961570cecb0519140dd61995cfa3b0a756615c9180c11d8ccbdace20b219418088cb55116e5e57ecd807bf6cb24b0e506f540f496aeb9c6c1e71369d9deef076d2b324e55bfb2c3c826a624662eaa002ba8b6ac75956f5a83cc5dc2c73100aa58a2aa0aa184d122b199d7b9500a3d3b98b038f4842669926367684012887330e1142e030b71d06f510cfb8c84267936d16710b72b0b964c3941b09b73b5765ec9da402511b0782c567136898ece7f69cc76d5230633969eb9c42b81370b6718213c5461e09096c3c2981ae7750584dcc99b5f0673b34a2a022738915b01ab41c02632ef211e8450c5bd4b404101c7a9ffd5e4210a24e7258b815a0e080a2124a19953 (by decide +kernel)))))) (s 160 (s 85 (k 6 8 22 0x22dc6b2753bbe26e2786e012af3019b7c13cb70ce10c178277aa30077d1842651e017336e33718af1ac79815f800ef53046086e21211ece70c298a7c94301b440ab3c9c9fc3555986a77b44700e00c15e8593517107f29609740f919e4925102b886355661839782b2bc49afc66d64740fe86601d3ff4e629be0666a19de03f504035c53539a6034286415a48c01d230db81c86f0b18692336817ae9dcabc6326b92338ab9b4ba42622edf65026a11196007573689cdd6e96d249c11803bb975858846a1af47fb46700e911415c48a289ae0342f5101eea8a08e66f97b8271405330c16b8628c30508cf15ce64b24b (by decide +kernel)) (k 6 9 38 0x9b65bc2a6d3303b190c673d98246d766654631c4c4b6358e21a415c6bc16eebdc91954552038a9daaaf1430715d106e2ecdbf5f0340dc9931c1cbd0b421daae1414da9c90c6954851a5c2c0d048478336f1174b8456d5e887310725a42608a7ad862ad266dd5c90861b8d03d27d8ef0c90251173c9240bd17b1e4caaaa30c8d818d8eb6fb1b1d9dfe666334194264c91e308288e8acecf5ae19cea21855581ad46d33235fe72b0656399b1031a4f868a9cb3d4514afde0093fb0fd59bfd71acf01156e84b08e82f14c1d61a98bc31b7b361014eac818dea2cd860d0100f3160a5bbc82b81f02e04c059b80403c65daaf22bd5d4c4412aa01368a778c835345b0d0cea090032d0508300eef908f106be672882b817037aeda4326a7c472e87eba4b2ea21329a2aa878020d59eb1d0c9fd77933579095547b7263c43248f50bedac9fd738b73909277f14cb2d63ba94784300204db2dd40208ea651e105c8acd865c262ae139b88975ae359eabc6c1e1102e601fa88e974afc3780864b5e2ba030e91567983530db838d8440f86acabf66eb8d6facf4260dc5403bd6a501701e2dff33bbc64c0040bca30a690891c2f5546362b078378375d30e219ca57fa467ebbda40791488375902760519ad6e1b185551e82f404fa1bbe81d9063c51a55234af81440f47e7779a9880afe68d553ebc834c82adad0241daa8cc18d64f0358e6afc4518c50e8379cba263c39cd3 (by decide +kernel))) (s 85 (k 6 8 31 0x68dced67ac759453f3c813011b80bfcf27a011b83180f55771bc23258cdf01ac01323387939783992202b248a8c7cde2fa06e09de46104e65d05edcd0e2f602e66dc950d07c8c6e7933807a4b1b5ced24105750651854cd8e99c03d09bfa0d556036fb5ceb7c01ba9411e11c1f807426b216e87eea0a23c23807426f250e08299880d4de9b373a0aaf0505ee22812a23a09604dccb1dc240577af2806008b5f2dfe8a2aaae094e4ea6c6d87abb5d348641514355f9a9d1066e9158070aeafdc48aa28a5f04906004c6571b48a829ae747676c9d77ae358ed28a0108587231e06f05eac813484a2874da712e75c6be7f01358e4e40b14441c8a71822ecf450d4928deaf214e25f0cb0757e0ab1d7491cd3 (by decide +kernel)) (s 90 (s 175 (k 6 8 35 0x95bbcaa01e500f8a88452e864b2e9de4085e456c4d73abb395de1e2b28836e1192bb55ea3d6401c0228e5202945bc2e28b9d00c0832ed68f318234acf60ab85748add6d60aceef757eb73ac3566ba0a0884fa733355e80888126e2b365b2c8adf5f77ac7b61ab31015d20409597d2fc6dd03823d9c494ce315d6e9becb2cc691ebc5aae907072c17a11c0cbe27c920c07885d240de0abbc55ec627e357d2d91b075c63167ac755ebe6f0133508b1f972de83915a05561b719c9bbc81e8e465598440e1c4c39224b (by decide +kernel)) (s 170 (k 6 8 27 0x25237a53cc8271709828b7ed65e1a66d336883f066360f3394cb281cc1bc1bbc6e1651981174d590aa4ce80a5d78d6e593d65334975879598890b5195947985de7e1003d42af591aae865b53858aabd5d828a2a340d61108909b7c968603c09a84626154acfabacb0e26a3166eaec4430fc7a2114586ba85cec4486212b369936594566a84c43419724e58a69862e8482405b6fb5d51a00960a10ebfc690f1cc1bc0590900c1700728de9159883923c8336ab84700f42e56bad44e01c2677d829742561983d70b85aeb089280b7996831bfd65aaa4ba8430f0e5f13 (by decide +kernel)) (s 185 (k 6 8 28 0x1a36d30d7d784c4c10256a94a60861d7c56c2cfc91010470d3e3e8554109d1ee11155cc2e566a84b996c09c746a28d2120862a1acfc9c1e7a84ed21223d24ce51006019c2594aa97421b47218b3109a0566ed28307d08b1821386c80624b51b75246deb355ec60832546e6693c4ebe84d4c32ed3e2133910801485e879e228ace0649c80622b633613110d78f66880c107066dd66a9e8e4204968387420458da02000c5f13 (by decide +kernel)) (k 6 9 34 0x54df082c05e8aa648b2f9c4cb368002c14e0bd65f19d1265584045558a2ce05e426291002c05eacdb91edc16102120715114e5aa8c206751eeeb4928d616342b08f693728864200028cc22a2e2ba85a3c22aac651e0aec8c5ad1e115d4262acd6d464084d275dd4e582e106de0066a09cfc1e0d18aa4115b61a6cd065c94adaa3d08340acc848acfce16399bb6190980925a20712d65c956be133d2a847693710177e28e076a4e018dfcc22e70aa7a71470189461913404f487e30f7c4fe9ddeb1d3f97969e2057b2106c4d63b8faed54e655156d78024ad01c0cfe02600da2a802f0b9bd2459e0e10307495b004ba06666c77f0032d3f0080cd115885852ead9b35682d6c759e4e2902632d555bb365a60544213e59daa40c585017578078095481a848573f3c4b1202053a1815478a8cb6a759ba8e0ce15c39d5a19c23a48cacf0a2ae1e4fe3f057353308b9b80f5464e0536be259e04c1c72d86b36b1e2eb6f52a2305e0ae328ace4147ae05f2872ba5658aa87ed0dca78debfd598086403ce4c0a70af54b683780f673000e0a74c5ae96c370080c2dc9466dcad8e61e31a2a1320d20ddb41bc3384b05e01cb795130801248c8e4a33022d46f28dac4fb54338172911e02cf403ae97814d229c39986e9ecfd51908643a426b2927200045e2d62368c5a8029c047a0963a39070c03067291010800f50d128419d4cb24e336c1158de7c80da314c84ce424b4f35284786f637c05380807a2b865079b82a8239e85386349787be26b9025d69ed554f4e46369338b8e924f480084c3239185190101cb4dc53 (by decide +kernel))))) (k 6 9 43 0x4747578555e0ce0dc679047a39bc66c07bc58daeb3a659fad70d77099d50029b57c1eb71b58615c64e1fcdaa8c62035772c43cdba29d5d8a8cc3218c1d785772c2c65603fb60577f0a77d1981d82701ea23734f626a6773a828633531e486a122dcb5e4df25b3e9b575c7d8ef6730c81386b816ebd8ac70305384ad73f02bc81e193d2d303bcc881a40306d0a73968caa4e1041e2b94be0a70ce528e0deda0ae6a6e16e4a06dabc869eda636c5d81ac3651096c6a7a27118949603e02c03955297cba06e07c09a2b644d2f1c0c39779cac53899a7aef58ec60de0aeb59968d1be671ef9041070425a626610f20b6b97c9104c8009044a0c6acd2cd21b02f79212f8358dacf5046456c58f7c8ae10e074da14eb27256946726a9cc02d3f8795c29c4782f01e866c7c26acd242c8ad4cd1b9c062502f1111e8aa67956682a0f790e15c3a6d0a7512c9e25386b42482a61ce9359aab49ac20c1cf141ea54490f030123899b7c4e4923480d21348ab6bc16e72508c6aebeb36585ec0ee86e0cc17bd803a473fbc50c174cdb84e327f2708b6b586c0dc15dc461931255b4345ad26a0270ba096eacb909a49c833b561a134820ee8fe2324baada9c07a357a14e215cda5f20050470aa0e6c3 (by decide +kernel))))))) (s 85 (s 84 (s 90 (k 6 8 30 0x1a34e84971958e04494b109eac74f388c9e2da5f02f70dc8d691e00845963c9402d44fa092e8cc23c039c48ba11fc402ba29443fb6a7a3c8de19c1b8073945338079469503ad3c8455202b35f0a5c332e9702eae42a23a3706320da693274848f40c3a7162288a306a5248d5c40c23ce5acdce01ee1f812c1c0d7faaf0948927ab2ca350d393268b682b9004ee63d339fc76ed4acbe70f477344368a21d1782bbe9645419a8f3b578a5b1e1272b386d8a3a921fca19941aa8962c351e52a20cde306483380f4cdf1886d4b31684184341338a5b1ee1b53 (by decide +kernel)) (s 82 (k 6 7 22 0xec8308f0e6ce08e10c1f9680f35720338c842724690045be4ce0e6a209602f1806a66d12ab801e23ef8a2ba580eca5953530023d66de9754f309b89b0055119b51eea8ac1786b3807b4ae70090d48581f64af8fc8a05e02cc911df4a2f22d0c9c5d2e19c0523c0c64639f879713 (by decide +kernel)) (s 94 (k 6 9 35 0x19d1fd4441b9974664911823959e424334635b2880b80739711d248b471604f60f426cbc23c3383f05e09da9b9d5fa09e8d5d8646425691509a1845559ba799794b2af42d726e35beb3dd431a54c472b06a7f0ce35a42c869ca88d4338431d65359b1970910dd54472662175405dcfe6d173369fc1aed7ddeb0c13918d372b1152e3a1a76336aa52c2b3c896d5d6db0b3b1f87404c94acd6423c31bcb8916dcea258f1322dacc55d53950d1247948130907ba338471533b51e566be92cdc0441184dbf9534e9e55c1a926a3ae66e8e0841a562ab711685a0109764e884318dabc354048e4d439b408ea23acdb93bcb8b4f5fe3a5210d77868abab3d8d91afb58e82a8dd4c16df6420ac8c399c9aa13757c3f1ba199dc3aa16143ad1a413abc998c04370e8688e0fd6fad73f249479595feb9c21ad36a5e3 (by decide +kernel)) (k 6 9 37 0x6c821f4061560002431b52740ddfc0395397643da27d04c248320cb4a0138033d043e4e9e45be66bb7821901301e50bc5229c34f6358e2aa1c30bc0a74f25f2e8398374312bd0a2da08b0c53958027963939c8d56f3cee45616b2d47aca2b58e12cd421871b43328dc4d67800fee2b1d09085e2331be8c6053a491e9eae2186d51e4e021cbf11b70b6b0596412e663eb8d7594e26d18f231c8e924e0c129aba52c0fc1b9a86f0ce09c4119e288eb05be138aca28ade8d16e16d2026120ced6426c041a83e257588b47b396288944f159eb618c00e98fc9a4d80329095d357abac330921533348dc8d6da2bb82485c5671f5605e57346977ab74902f68dc0cfc20c1573ac30fb688620c1da940609204e11c1b8af8addcae7d3b7dcc3a5e23392549533358ba92770e821db0d5da2ab7791d0637f0cb84cc006d804dc47426df442e2b0538c16f55b03f0066ab1742382f04ee5b247e5107e71c26607b4c817827456e4b460fd01de188a88f0ae0bd8343b4905769fe09b7d4a5da915c34e4980168a7515900660584dde54bee48c16c7905293d7d5d6515ae3508a21b36c1ae10ee052001b147463f9550ae397c40539c4b15cba68e1ee60e613618d622be8c7f2ad1c461422b7c2e6c56e25057c13318ffa36d9bc41cc19c25bb98d6649b05e04c07b86e542b9a389d5ab14aab (by decide +kernel))))) (s 176 (l0 0 (by decide +kernel)) (s 154 (k 6 9 33 0xb4cb03f713535b6b1dac3074b02ce6136155e6702f790a7717bcddc012c6ac790df6b7d638aa28049fd3c5a784e05ef6211413605d836581389609d0e669769dd24562dc17b8ba901d6aeb8d049ca029d0bca5638938545ba819f736c012e8b70925815914563a6afe9e006cdbd1b9dbb804d5a0354c56ced05dc2a693f3c847017a169589cf04b65145c20c43106387130e578a418c0f5bedc004e6652bb110d31fd4ae32d45503a20423d48ceda1f860470f26e2a7c9e85387307740f67a0a2883d4866db16a9d004409b0fe00cf4204b99ec6e6d03f456f2bf4ad172130ce964fe920bc09d6e4568a0bc40c791e92c6232c0f41849a55d8b72f193cc1fc14b45b996db0c58e1b5709b1c2b8a9f925a042d1882e4d817451b9c106ac3a26d3105c02f06f05e6601e8a026fa373c576062b3684100060407820cc7f100b2b129c352de83315a7aa70d2b1ead75d6b3d743ac3c8432e20de320a5894ad987b8d5f8c1d282b03749723a5c18340f296001c5b86708e5aced64ccb7d63a792504cc08f0b451cd38507829c1799b136754e06605dfc322aea03d4730836804abd35c8411500ab9e434ce70ecb3084c907e42bdd3cbaca017935711886785a3d68900b75f6aed4d9f8888109399415a0181f9f957a5865ca5c8a15d5db564d36019d5d71adb414f2490819aa33a4b448661d759bc89b787a66dc136a7d9b3d65a2b0789231136a5c4434127f14b0b5c686772418463304b48f593528178c2714a49ea49bc4616e0194ec6197492aec210783a4d3a103 (by decide +kernel)) (k 6 9 30 0x7b6e9a1c30460324817a470abd149ee2c84a7705a31a44dae93410c0028e2b7510bdcc780926b9513f847809753ff821662ec3d7faef653aa8f2302b0459adacac7713aa19ca4b8a5c2588dda941a1934d2e222d162b6707882e33971273247670f211e1fd3fb9a1892c3ca18fe4a47817150108a031e24d1e26dd4c359b5342d9209818b422480ba9c8081f992042e0fe960d363d86f2a70b3427305b1588ba813366782c3a40e19b430290bee769d1238109a5531f6f909825353e4ee6f5c0dc1da2a715106e46df22509b1968c824e78e0eb78808c28526e5f0cad30b13855e04869e48adb0853894304da2b636ea54e8615011061e2b975ec71b26e87f0506e32b1d539cb104aa337112918bcd63938538a9c5046788afc0f738bac6e78846f1d2f109140a5a21e28807a6bb8ed35b6d004658391ba96da48e338078c4530743043970abd09bc4968c8262e338003315beadd049c7e250c2852c6dbceaf0681e5542613f9f8b5e399c31b488033a1372567b441338240b6fb55ef203b419dec84dd4e21e009836416ef0043abe3f24880d1d967f1790cb66d93623e8fea208615d27f278cad91aeb5b6ea0dd479f9a16bd8e4400943d6df0677f0c8a969c880ae1fc07a8f450431b40255ee1cd36a70b6fa7f330c8e8670a7782514ae5d0d28b88e84da4801808c908e840ce8add4eee68a9636166a799e4ee623c3d751b (by decide +kernel))))) (s 84 (s 95 (k 6 9 38 0x1175757e84d042bc4b8823d9a6c3b363f98474662d02f40ec703e3ce1670477f26bc10b0a9dc0025c04633649842412dbc23c17bf82340b7801c15c4125f09bec59bae358efa05e267aba8f03033c4fa5f2d8541789bec571ac328fe197a180309550d059dcf2b01984d742baa89985a970b3b92424d0cd4018681799b65481a59024c57fc858cdabb51e7047a159b0dece00e011582a8a4bc9c19639d0ec258d0f2cdad71b0684acf348de4e0c61ab1d4412c1c6c929a601477bdbbd054b99b5511e18cc7d4ef4bb88b6fb5ceee06ebaaa05eb007b4a2b0d05702a640196b678d8748ad79ae35be16055505ea24a35e54e2ee10f291bd7791af074b64309b880cb604e1ad6da7b2b5864e051d22b7a36e35a6b1c6c164904e1a7e773c924be5b03b3d7ac00b99a647ab8e5e67e9045e11e19cb473850324700512aa0ce8a4829d4ba69f37d1b23f800f3400457e4a88a89c7ae2b615ceda0f8e9e423c3f85705e09cd4034acf4930e12c5e552440cd8b5bcd3a02e01d29d5d69ac35154666ca3e104b1a3183b25047737a1838d90c6174121bcb5d53281443c353 (by decide +kernel)) (s 145 (k 6 9 37 0x26406d02752ed212c21a3d2abb9e1f8a761e46bd0609e391d047bb4e583cbe943d3dc0a72f08f7ad23c3786706ea063a3c2340f5978f2726600e120e69136e1b4893208e0fce0681c72820c6d5d2ce4d356156144922761d7734b05882086dab292e1ccd4e7b5800e1fd441a14ed2e0e5e51b6b9cc2ae7f1d50f4f5d11e452650a218db7d71c2703960c714ec703e3cca43803c83b7d076b520703a7e00f2ce04e6adc946234e99c09d09f0a3aaa631d84c7211a7423c17903909788e2d24be2407a94bd11e400209b5a72e9dd266d7092b0c9f9dc29c318c8bcf160894ce0c60bc64e663b5cbc96943c1a4b346341cd84580c68ccd74f053041620864648c67a790370169ae14c0c38dcb4b1381ae358eadc62bf19053f3b8e3070b10423cc7baa0704699727af21fc64fcee08aa336701c6123 (by decide +kernel)) (s 90 (k 6 9 31 0x16d8af86747593803d3faff5d4534b69ccf0733346d06a6593534986d8ec13ca5d14f565b4d409dccd46bc1bcb340778c5fa1d807285bf075935133499b38e667e8003c04ea19b3101628867732e86395bcc18da4808f70b1459c13f32f4f211e92197619851e7a2ac6816f35903eead2d0c24c1a99fa79256b619a8cd9eb453a094febfde4549d08300a2f207692671eb562003dc33db80e96c121bc058ab3529de320ee70033d690309beb4bce1a1ae9a8c1078a1e3548ac80c6a5d4d3a67037332c412ff59ed653159a481aa5813a92e2dba34c5254410c1b8273d6e583bc75429b649c92e24919b38aa716738613778a65386690660240007ad9e3c853b3813b9865546ee81a953a39f963a09e4ce04ef5a24be0ce03c0389bb568004538764354314955911e526af15988006e724063d18af6bf3f09b272cf696b8dc4b28ace7d12832712b0535d94a2b5a6f2182ab1c944e192ebabbbed968a151904807b8793c5108d3a792892c7210d759c320965aeaec34922b3d72599c01d97831a88218273de61038d86908e6684e4a5d03702e03ca5718e8bca1140ab26becf5d370c823b36d1047456aecac00c14fc116c09ce017711903719f79a8ad4999d3c9a2cf3d655934486f09609c01a4f11a5986123 (by decide +kernel)) (s 80 (k 6 8 42 0x1eb14d3a801808f5f2f6896b23a84d819b20f104aa0d6d10000fa8625004230688ba5bc666b2d5daa30c60dcfc1a096b2acd0471b1b13616c1fcaac8d4b8eb6a28819b4020a58cdaa4003c5508f6863c2068d41fa7f60ec6c2d7796904da69daba8408c0025141a03ec2ee965d76f6d939540fc633b646bed71a834111532a8435812d65b1ac71a7ab81dcfd4435106aa4609580ac3bba7811555998d8cdae7546827e6d3810804a281cdd6bf0817ef5e54ced99b2b753b8c7b0b194267e512d6830a2b69b6c7273684b35624989cda12c030090d386802af9d7bf1c5571351b67ac71b27f3578021000f1804a2855c8 (by decide +kernel)) (k 6 9 42 0x3e7c552c7d1b34b887866d15d7e0ae6004599a464e2ce55589e195a990ebebd1eaa03cacd18292a04e1a1b3af1645640d5dcc2d64b59091a375b08b6cba929b5705b09b496bc1b47491054c8accd94bf5a2566d296955f51ac924b42129b96aa260062818c8caa363948b2690009a4782b85d05ef22df57939548cf1b5be7398dad756e9e0d032484d929402f131023368d955e40e641ebc1aacce5b2136029c345a0ce4cab0ebc97c19c358a6a945c43181839bc97cce0ceb64b043737c6777b4998bc9fda370359eca43248318284506a16bab7790763db4412cf90175e429c25ec6c1d61b07970cd6c26f211a5806f18c3305ec4ddeb5d5bab3433c8571335ae969b0004ea2ce07ea658ec6354cdd241cc0605eda14e922d0c8239792cce06e09c0796aa97cba07e3ac9965abb51e5611e10c2912da14e02d2411c09aa93f8c98c12333388b5794411c1f8272d763a8a2b66b49943d1a708557ad4ece08c0d65b58218335864e4520d2be0571187a5155430397d5e3c18ab9e484d60c81b84fc1d4c23c17be68860fc1b8cb5bc6bc4b14a4270abd021548cd241b41b64a88138032f3867eae5f16f26270c10aaa08119e3ab81f132a (by decide +kernel)))))) (s 147 (s 145 (k 6 8 30 0x26691e22361d131124c29d145b82b0a1339deb840da72c6cecf4b9705a51e2998144c80f462e80b83955e00f41173d7952f86585a5241bd3c9fc03a0300e172289861996c6acc8d4d72fcc26154361919bf5f9c070c55456566ede21d426317415df9c284ce52c31544c06730e9033f65e6620aa70432013b5d34d47a7a8f229530ba9aee4ec0a2a2d3b88c01e447b4858636a19098468e94d1e836e9eb1d518d86422b24d202f1a9d2fe36c10486410d6426553b33f5ee82da161165e8ad5923 (by decide +kernel)) (s 90 (k 6 9 29 0x189a5de17969abf4302826ed3872aaa22e1d7a487c352a3111ed1fc3780f0829d844472f01fa29628f769ba9062c9e31d98d526f351e9608ba4a2d1881b73adf43259450374f5d028807e12a2aa3551ef19b3d899205c1cd55b5371691167941118ba29b545c065f258d4f69c7569904c216802876ee5c26cc6d8516fa2a8155064e0667909bc9a328828f432c9ed4e6e7490d8159c6a702bb5291e0bcd4aec5541b2f566a3ce349ad75327606721153d6214e0bc07b46bea8d8ccfd5b4abd809c22250d13fbbaca566da4277ba83186c9df9475d3d3ce8f78e738c2e456ecccb81a447608e8a3367a1215d9411b5a7aa3630a9c5d1af5088ec7e395163357336ca55582e1378ae9751e2281b6b43f113b28879e8ec8d87ba82209b4e0268d76905d44e0c0860a0048e136ab578ecba9fc5b48f354260175e4ea7ae26d6b475da6a3190851e363d04381290549cdabcd5d8e8cbb2e0691052d11e2e3d0570cd5e697b9d8cda71740c7ad2da3b78849fdb1849f951a131105757222939612caedd4d6384175441aa3d519f845098cacb567136e88209752c7e3d0ab6b280f45073a53a07e02c1de0864b2f819c94e4574636e8631900b71766dc4e1eb2f61684c546115d824a3ca0960fec5053f2e80b80f28cbc645ad84ed29c23b8a396422e475ddd4d63909d4c2d7983f2d270383f902856715b (by decide +kernel)) (s 100 (k 6 8 35 0x2d7a842e2f36ae96ad39790974e15b933ca3942dd29fdc1c98786e1366a82091f98f0288a2816bd16e1203ef015b4adda9de6c49578ba6a6308a4393b3f5d0e2e9e983709b0de03c65c5056fb378ec22f64063338617921180702b436d32758e1608ea5d0555d44d868eba83c8a2213ec56aeb7d4b86bb9c28383acbd598d83c822291b36e3344bce15c56750d82c32d114238a78a07a590915c4c4e801cbc426967e71284524674f37435d5e632710472008c0fd5ffcbc3388b5367eca58e36793a95ca5c2c424571344831d1e0a7cad715b (by decide +kernel)) (k 6 9 33 0x146e66367d073076c6451d3578002280ae14fb1b37646b003186c4201eda1d09409245313601e91c50c666dc7042d1ac16d1d388a5133642430d820007395a5ba58538e8ab0c81e51b41b59478d904004bc8e39fd8b970cbac5ea1975e420c1cf4680f20207285d346eb9785941a46e9090e9a929a4820aa0dcc1ae56097424d67233047d9607e62452e955d9bf6386a2a43d61e810c11c55cba5a70e50e6eba710cae39412d08e2b2c386099aadc6213c4117847b4ac74501e23a2d019d9c01140c7a32412e88f136f22f02f48e19c4cdf8acb5a0c571b9c91218c548a5e502e02e03c47e6456d1c2b837a5863abb2645eaf4148119c5f4e6221f9ef71c0e0acf336288c904c2ba6e7909b2f08f337ec939e36be27cb0447b681faabd4e2242773d949a3c44fc6e1138a03de98adc2aba882008e020c62a0f10844ee19247c574cdf0db1c09d5faa754622213488f6f058c48a113f06f15186ae04d9cfc619733462010104ba19c6413ad7e91a0aea553a20322e6c5d2298747a42f19b719ea4fea3c04e22e031cbc193400df06388b8339f9dadc64f0a915dc2e18fa0530eab75a44a0d6466cb4e01d8b710d69a9bb3 (by decide +kernel))))) (s 161 (s 86 (k 6 9 39 0x1154fa50c0004b54b83f466e729600fdaa8403b817379dc2a7a0fc8cae1d794927295665f145728600fcadc99ca832b36521925603f6f0a91909bead6690b9d5787329232b348925a7a6a61cc6807eb1b50cee0076e8433c39ea0283107f07e4e684936181c4a4b03f6f2136cdbc4b97460241cabc3cca0381799c2a31e2054000179a60952d6a2b7a364a135c61e0d78a24b1c41f8cf51b7393999ae3753283c8613009c794b3b9d5b922e66bed65a189c9124b4c11824b0edda9871ebd20484c7fa1c0a758d0272c140b8bc0fc0f88aef04e3a29c8557a7f6f4fb40899a709284e4c28701fd0986b45e9800e0538ab1da048ce00bbb9c56dabd48d309e8c7f020dea207e915986938d47ae20e65078b90e351e8b83fb8090d2895c6e7f1281f88e34bca5d3c96773071189fd236b2b420633293c04ac07e539826492f28793659878834f2c713d1994431a39084a822e8ebfc8407d6bb19b4d20d184161461c901fa69f0db8c2cee6d3517861ebcab894ce07e5ad567f4560e4d19837a47732834b4058ad8e427f0589cee3d7a4ebc90808a84860582bdca08c3a1816213ea4e456dabb2664 (by decide +kernel)) (s 138 (k 6 9 39 0x24d7e193d63626d73ab770025d331796cfda03a461cb0d6456272172d6212c8c9018cd4c08eb20b139c5f41207e5631e52ae166f74fe16212b213090130849c129838998c7feaccb89930b2c7c23a33289ec422660e218c1b98ffdce0bcebc59454078648b6e97831a58cdb7676af403ad359e0ddac1e28121a08ec1bec7ac668563858cc9fc339589ce248b602e6abfd8e5ebfd6dac70b1589ce2a023bb82404caacfb9d6182b857778802b823baaff58e66c2ca226592c30f0ca136059ac67afaed91e41d1a559ac9063a3c1405959e6883719d578a874a003f4506f512abd5de60bdd63938e1280bb8712f083503085d5a267f3365e0e6a01c9da348454cd87302ebda3f81738a1c8ed409740c4a20dab0225c0241bc2b8371807d6128b46089d2a849c33691a71e69500e0a5871eb649911cc58e9fc9c7ac0bca0ab7faf75aeabd3f83750c0038c13372ed5052ff03271c84b18ac1abbc62c31efa09096c75be1a4e308a500260f10914b51cd3f499770a72f28672b8049c3529ca2b8049cba6aeafb056447979dcd0378c6d13973ac76528f210c80ab954d6b (by decide +kernel)) (s 102 (k 6 9 40 0x1e91a12d25c09b01e63a32c71303f31fdabd6e4e01388e943b844662f3268aed23f28338221a2a05d9400b77b00f7012a14790898f4ba07e9a61c7adafc8975653508f0e6f63de3403cf4a0d62e8a74d2a76b28f3b18f03e6163ba9058de83106aff4feb622c26b1c1c026096201e6a02e71606839ad8646047ab81d82703e33cab02f535c7a3308f08ef61370ac1ce308b719f6b718e2c82f04e03c75dce84d7129d404347155841f827273220e5044dd18f331e874b3dc11636b1acc03cf429c4db381981f29e9cee7071a98d10c669d01733178b418d6c327b00f3b73bc84702bb8458d86838e154883c9e770cb0f330072174a31a4fc3daca0c14544269bed7e2f0c80454410470e9ecb3fb9c1088869eb63dfb729aca3d0541c0f239442a29c155b9a8855983f110d0700bcb2b91d6d26100e70ee48d2c109ee4862071eb0847576c59736f960b80fa788ce183d94b62d8a58286f41cf27185cb334675b007426cc8b7e553c42e56e33d20fa6703b04e9a604d5fad6604e025ce067052e5d1d7d807155ceee48fe685e0fc059dba131ec5439aa8958ba10d53ac63ccc4173aaf351060fdbc01d141a4e5845ea1d2bbf83aef5c6b2472830906a1313005f14b9a754cc8a3 (by decide +kernel)) (s 94 (k 6 9 37 0xa6e73959696201cc45249203d5fa8f7507e5ac6771181409898ede9760eb8ce09b22653f8e9f9a45c625f06708e2a665b03f00e5085910469d07f01e46e85a45c29c33808ccbfc1fa974324869756c02f28d5152b1e5e5eb9cc146f56e286a375758e07d5f813017bfd4ba181fab921e80f3a7e5d0c6d96acd4b869c3d136cac87e9c1d41a199c2e4263a5663a2ab3cb97e68400bacba5bad94a3d940b9ab69c3888f18c6d65b45d1d00bad2931ed46dde9fd5788b79859ca8cfc29c4183f63068c02e56f85b285474e52ada11c046139e36e02920c6179742ab2c2d77b494789b1d7d5ccd0fd21c9450021a92e9722f5c2094405d22483f6f00721734c56e76300bb97dba9479db913cacf0f0886b135c6b1d948613138e37381b98513484a834f084644b0869b40dca0801297577d959b87a474ab338ca1124869f83c21845960c7a0b5310d23a3f0c3b3d109fee3d0c681a4ce8375318b3500d06a7f3f159bab1e7040b9b403c75d966435b83acf7951112b3387ade1a6d33f08acb82755fa4992081a608a8690c22420a56629125e2508303e05cac3a26491084d8d616ca073 (by decide +kernel)) (s 96 (l0 0 (by decide +kernel)) (s 82 (k 6 7 26 0x1537f9bc7e770a9c290a857d0490c22420d770a9c6031a1598b3296930a300903305e82e4982a9d2d89c529024e482e89be505844fcd16582e24ec6ccd57b8017716a42012ba923569971e430a582ca9749685a9174641e6ea943183688210a93367aa743058452c1ad083c96b01d0c7042a5c551905dc0ebeaf2b772c9a6748487874fc21a0cb (by decide +kernel)) (s 78 (k 6 7 25 0x24b1fd083fa54bc4a513afdae0919742b83a97410d058555cba6e656a37190ce25d3d1cb34e371aba2ab60160b8c6c10b185700869b8d58a74336114e022a505b929b461820aa5d5d246e0d6d1ebad29ae40595c2e2f152e42c223a465d37346647da84fa0de04c8524d5c43183b06605c9c60338aaead805c818e88e7189597dc (by decide +kernel)) (k 6 9 42 0x96e86142306975b49dc8908594786ad68d5295650b2f862ff6826757539dbab324dbe82861308685a525658ea8d949109b7502c655eadc8540a8cbadb5b908c2d368aa894b8888035b88b2b721a35b94c6133ab86753ee5c6b3d59bc8b3ac9e615f6bad3f9498ff254b8886928a371b59eacd4ba7f4914d929fd59a8f7737875e16eaebb6e256c9288e574a3c041fb1854b55daa37119eac2242a5c349c45332c2a72e881ba078072b79a794ee2cd9259c0790d0b8dc01ce3eaf4982e04480716119f09aeb6b0890869395b9a6f938ee3f3ab6ac3255b462c19f9541088444349cec8319821b78ade7f4170866005c07b2968a73f2d754efa7b2db5662242ca0b06a49c4b3b85463abd2d67a9719079baed0a8580c66183a84d4b9411e7f0d770090b05776bba31946b1093941e98ef0488f4b28272a823a384c02f4b35a9cda0128b0d4183f576a5cb582d103f31fca9794b8890b4503a106cac69d5688307e05c3c0229d8c56f59b29246378791882580be8b5d57a1844b49cc68a89483426ca622f0436f318441f8a9d83485f5734ec99654a8b55a938843a50437054ab6390a7f07ed12c84fde6aed419f8c41e6310945b4600b9e89c3a5ce0ec62152e79a0c5a00ed16c22ce07e2a2175233ad2f63200500d4763ca40cda576dbc85826693809b61584c70b411c67f5512137d00b51f26cf07ec61d205ae93a45d447b6fd29fd91ae330267136840058ca2100bd2e8668b5cfc5a72d468d734ecb (by decide +kernel))))))))) (s 154 (s 86 (k 6 9 30 0x7a347a4863fd71a89ce218d8b118f790133d00b0340e7e0808950e5103f2310844ad730457da8f52401c1cd2f1619839a881f8c77b64923859144b05b9981cd25af6b2b062383e8dc2dc53998b4450706607366c02450d36d0e633008bcb67f00746448683786b5b0f0a8392c6109bee0b156c0d0181f86f00ed2e42d0165b5b81fb78b5a3b1b583144cbcb80400190998507cd1039a5ae35f16882018ca311adca20175e6f2c07e01cb4090618660765e58c252d47560db6a5d09b9804b41fb4b9a7ea62f8806825bce66d31757942d46ea02ec770dc1b49221709f167710994f50be42c7a125a7e994f424fe0168515bd264d6221193118a05ba2be03d4fd0a72f2f96c0dc1380700643d8b2818f58049fcee596aec4be40cda49213fdc2081e84963f854d082c002a9c8aee50c024fe456c398225c439b284785124de62d81249039c920daea265d9a5e38426ebba3c2aea4322b18ca41fc32e69b5664 (by decide +kernel)) (s 94 (s 145 (k 6 7 29 0x6db3fb189cba0de04de4478c90405de45e07e0dcf50cba01c5594fc316aa049980b80719c2839b1e472838c7b84d3ece5ec2d6d878fc1a02e17ed52c357eabda47a1e00e2603158fc31a4340fc0ba4b9fd4b9d815238a (by decide +kernel)) (s 96 (k 6 6 18 0x3c6a06e426d65aeacc25939b514754b740161e3d3f0898fb2c0c84d5d8669d4f7d2052b39a705e43486b8378c6802c3cba6e3d3f18faec5b6eaa81583adf7b08844acf2b (by decide +kernel)) (s 90 (k 6 9 31 0x1fd7a0304833aa860087412c6b74761ec1df4bdca309e80c19dbc2e6f56086578aaedd32af7a403f6334814acd8ab31d1192da5d01f290ae0a21a4024e7646b9bb192574020fd2b41874da0ce11dbc91c56344cf973359eb1d7594220a263d033c0127348c30946e3eb3dac63c54f441ba9a4c643088e88252cbca45af4b3da4406596dc23a2f03f04e8ad9b61fd26fb47595b076514e0a63c6b7cea111019759b483474b205a65740a906107f1f991576c16e958eda30903c92d1750a37ac050334a4b40ce1aee355eca8aa5da650f25d5e01853bd90d2e1a024a30d68b3becde092882b8c81d80f201a62ca90dc20da5aac33888301e7a7e4edf2a93620c33843b54e602618c74da11e5a4b00be82e00e7a121060fdbcd2eeb49c21815de22263c82c7d043017b3db403b8096f3c6a5f343f6dffce0c0c704ef33c22d175b4b4e815d20967ac755eea433428521e4f2c89b5f00b6d546cec259998bd5d8da580f8c24a4110337ccb4769e4b3e92012c2be7f00f0167e7cb978299b313c47368ecc6d94d643106de4cde2d07ed22184fcccd5798f19426dab (by decide +kernel)) (k 6 8 35 0xb3a33a59c41b8b83183f70dd1d9faeb0cee2662954ed20d1903e2adf86495ba19dbc66dc523d10c5e18267881b045b80b2021c9626e82898fc5a51f321fa45fe5623721a6dae19208a3beedbeb1d5d93914cdf7ac0b84b710619c2182731171f99db23566d2413719696e661060ec1795991f47a468a9b875447e6d6840f598cad6ad20482e86bb1b0b430689ccaba0107e466b22866a506705eaafe5b1b33616bfd67aa7411061a5d452d2d9ecca0251c2380c3202e91b8d4a0fe901f82b66dde6093814b4ea1a557e16faa711657b2294a866158c3 (by decide +kernel))))) (s 90 (s 70 (k 6 9 34 0x19b670124d212da61451e963a13336f08404b952da55ec3d14ba0de3a960d6504426b29202120adb6096203983b6f2136d7e21d69723d4c71291474a45cda65e0cb1dbcb2d20154e2284da048a36383999b6f2db5aeb1c1fb89756c8736ff38994b5807305e8a647ad80f9e9dc6aa5a82efa4b2ead9e3d2fa985cc2dcc7b5c884a501bd6c07de368538481380b4f427f0b07742758c8336aa12c9d48800d470b5fa83211531ef20168a0168b2d62e839e2c826086f2091784783368100b94ac5d032f96cde3f0caeb576e5b22fb0927964356988a858e8abae27e2483967928f58264ac8a819d485e18f1d426506329b158330163266c6199e34c6510e660d66dbc02dc4c79b4d2d23b175f99fd63419073985b928c7be18adba28ba10940e4b196d8fa4b129bc50a56b81403259a59ed5ac2bb1c6076953f0cb8683fc85277d8cc7adb52e8a2f0321f8447369ece26c6afdc551fc67e18f55b69aeb11471d9ea58f071000684da8d32f6b (by decide +kernel)) (s 63 (k 6 9 32 0xf902de2af43229c5f4a0608358d496e15d40636110602c5cc38c4dca24ad8e8678e263f2321336560728372a74da0de09daa9ce608a0ccc20272b1414cdae8b731ec1f573b483512582398fe20060126607e02564fff580c7c8012e633258042381f6101347601bc15be747546a0c0307d0830de42e86964ba3a4a86e4c95995400602ddb5fe7c6aeafc44c085403f373476761a8a8ac604587e69512cb7bc0cf012493898599a499b2cdfa61053314beac38f58af43709e814e92cdc0cd14b809c4b41bd49cdd8facb576d603159b4c1a14b0e5e709894039ac84d836853a46c78b6cb03720d6bd1ee7eccc85b48ac01898606731e29d447a60e7e10c21bd792074da5122b4e012d714d92426e26d3d6df06f076de00eda5103f336df84308e9233da74e28ad1d8394b10b41c414a2004134ba48d6a3 (by decide +kernel)) (s 79 (k 6 9 32 0x5edb1e249741bc2380be0e2284c418aac752e1a0e7d014a59c000e1262493585374b5eeafd578886b89e04be8749200e20dfce2f4ba81c7a69966cc0e888807e1da42bb7099b823a87d048418070aa70e9883f00e7aa1bc8251368391596ddbdf98424d22284cb46e456001c20138abb3ee9319099882386b8e76b905ed6e3d083611d0a771e44fcd285b3d5d88a133f389fcc28264100724749b4d14d24567a401c84c404708c66e920fe056900752e84cb5da705d04617f14b20e84ea480629c422ba9da411d4962250485b89b51047006e04e2ae13201a8eea41cda771af6c92e83180f00ec03f84707e8a510bb8318f7d06707600c7491e21ba07e3a84c7409c04a20d116d502e08e4003c2b4880bc0241d20b61734b0e7a649a5d490239e8e820397190b050f0234497c99b1c7a0ce06092d80fac61c02f52f474008509b8b6924e20736b1db2400cf5e3685bb48442398f6f107d1486b8274bb99a6656d82380839a09e0ea5c83f863 (by decide +kernel)) (k 6 9 23 0x6a7088307efe19c6909b85b80ae8c78299b6d1334ba8f2710828084b30c808072b61e5614e938f319606f68deaa8c3394a977f18f07eca626f1205686e22cc62fdf171ad755e15c03949b8bce0cd8872a541c91c721ac9607e0dd14f0804795aa6cf57e224e2960eb20e2cd52b143e65e40ac70704708d02d7c9d651eca4ae029c378270564deb30d60d7a3301f03308b825d46bab61a6e85748a19552e253afa156845af4be0c682e0400e9d2d7e20b6da2c30e6426c5c2dcac3cc56bf11e0a12120ae024e10a0cdba5b6fd66c1d7d8cbf844d515d41499b75dba2696ea1b878357ca2073016e5a20edd2d817bc2d06f0aede71643e8630708616e88e10c1783f06609c27126061e37235d65669172f9c32062470b5db28840cbe596562aca0e09f69a804e05b7c9266c0c01f46627361e3785832ff9b5d7762b728900e22b2c0019c4d9b1052deb (by decide +kernel))))) (s 102 (k 6 9 29 0x24cb4b8012e91780aedbd8ac3073e8c45e6704b08d18dc4740fcc583afb59eb0d05400807bb85b915794169b5c53b5dabe38093501edad20b0c919a649b5764094be0e619c21a84fef2aa6662a756119146aa5baf96c0fc1780f657159eb63da149548a2b401ee153a8340dd6410c605c2cea0fc8cda04ee054d01c22a0d63dabc07939d9e95da14ed26b00f112083f0b3d8840a05d4bf1ae2b89f7286172e66c7d8daeb5c6b3d63ba9ac63c3f9089463c56890631934b695b98953ab984cc11dec32e28e98456cacd58f4560a84d8919d63abf58465002f7fa1803b4b600590c167f0e609d54615d8caf24cd2113110322ab2d05e4e98b685bfe668e3202011edda14eb1d51b4874c44a1900e8e709b8ac64c4e90a8e8bcbe192945640f5b1e99b9c01cc58049ec00c6424648a3ad5d432bd123 (by decide +kernel)) (k 6 9 35 0x133473193d80b94fd3c8c126959e86573e90f7348480199bc5231d81a65f652455e04b9397aff173493f878478272124be80c5e0e603eb7b94d241497723835e484c1b7eaebec4494eca52c68168c1d039a92e6467465a31579a4a5f431e073355b057104a5e6becfcb06370bc582c0b21341d073a600250398f32b4519c5f9322b0cb44860b7f8c104126e4277d3b8c0e9403883018f2b022a8ada156767f45157919823b0212b208584414a07301e5a3a31a0a9d93d653ad718338374531e11d141201e26ed5478a8b4b631772df6d69fa489ba41ba80ce0ec0407c0184b7997c9583a09007d42dc034052e2a7d18f30f5749748adf451b33d68e661858896525c484d40c6a549ca11edaee1d003145655ba19c1782700f0bcba6700f216748216cf1d60eb7c8c1645016403485144a6d7813ff32b52614b88be86303d655a356c76f17965a4828645310feee1561330c6951a4b7710683f270e82a2b7a34a80780a3a566c595c2685b3de1ebc8196c3a84c548179491620820d0ea13150317954c6b4619b3d4b8a97fa8f453145684c0590fab (by decide +kernel)))))) (s 19 (l0 0 (by decide +kernel)) (s 168 (s 86 (k 6 9 31 0x9cb703f7f2b719e9c1abad43b9918392307752976d1d426950e010026d9c51c04ab85c1fd4411c1fbf801837a1784ea3e8c78a70c6005ca22d65b43f60ae5103b710c685411613715b9da02c14eadba4c3dd49fdf41621368acdc90a9712b951068a22bd4f1109ca87f22b78be4f03794b858ce18e36956d1030a582137d5a2e0ebad71ac752e9fd2369c89b512132d071e9a9be6c7d3081467873e121e41bc17919e08f0d14b80c67ac79b57c17e8d39924be697c4ec74671f5ceabddc105b46f073808da77004f39185938b405b178800221e188bc0ce6e4e01784284dd5a29cfa50da9e585acae543f69734ff3a421a5c2c04e15e81e53deeb4c340411e382f043ba5ed189a6f4c7cad4a5f0270160e3531611426604d853ac4e2133d7562ae2878be42646515c6adc61396233541a73281730092178be080e28d1428681d9e919e386d33944cbd407eb0dc1238a3c5c0004b4cb44841a69a14263a7f9afc63009271d90998b75a3783805c3b9c56dab (by decide +kernel)) (s 94 (k 6 9 40 0x12acc4a2d0469706348f443008bc316fbc0a46833be85b8864cba7279a5b88f5d00b83c169600716e18c47121a23392dae2e6526ef58692e272baba48e129da56c518160ba45c18d6c11d22b709631680453d1e862b2e9c8c2361958fcb631ed0b5a79b8bb07606d60d78e2e60128f242157b6a8ae8c28ba293ad025d6d3c81ba476b74b31fb9b3f5875e56c6c4579b2d7cc0d64a1484ae9fc7e60b74b68ecad8d98f426f13a5ba9ac4e1d614884c65b568e1eba270b8745b9437244310b9a74912b0245a45d8d6597840083f50d2f134d09eb4dae4943ab0d0a945183ae2be49390d3c8ece09432d53254763ca5b4926f09837959f0d3a525a59f09b05b81aea3999b075b00969ba8449c2e3f36b69224898e2294acff26a6c6d7dbaaa718e27226c946ad6987ab528218274d1c37183d110e86b6a325494dae2617c56791b0741657e361284ac7a07e91a7fb2c16eba286e6345a5603f3d734c698ed5b169c71391d09b0ce65a7423c1fa69dd43c38b985c660ce7adaba5aaa605f244759e658d863337d58e462e6ef19bef49a753969c717b18799c8d83ae359eacd3fa086b69c16e6e3d1718136f665704d54476f0c31ea282492e837843287ab0c55b403cc7873 (by decide +kernel)) (s 102 (k 6 8 42 0x250fc1791945f49617209633819b8bd5784c6567a8311772cb4f2ddd482a115b46e0eb24e426021fc47a0d41861c9fd7454eb4382471e0e2e60a613656705ba1f83b016d195804aa9b1fc869ec3a9a44e73284d3da01a35251407954b70defa5d790435b00b05273373559e05d25048aa9c74daceb2956484b28e824be5b3d80b80f01e1ce68445b43731228341211eaaea5e0d0f5e8db0d59b481788875146600e074124d00b8ae85fbc2f955d81d0170f0880f452f3943f6f1aacf54e222a3a2f269e8527ae1307246abb5220858f5c2b8c9ae610fe0fd6509a409581a0d23087dc2a0e4ad8ea2300ed2bc407a1331e8a23373886e024f5548cbd6110fd70af915ec73f2699276842f865dc01b8425957091871ab518c6 (by decide +kernel)) (s 82 (k 6 8 24 0x16a7653c16ef640de260297110d1861f4c5a5c4434c284b00f1851e19843c134d0e0a9c8d3dc2af034e208249a2b2c3015824e46a3d0515e42623068858a658b5ec0e18f1c5e40fdc4e2b6a9421232d123038e23a137318b34ea51e1611490aa4233c1d36b565975bd0e78a2e6251c291d04fb4d43468d1bc152454dca210d18db8b794bbd235bd41561b816ebfd6fa4217b4ddc22790cad73f57ee0253f8a8e9053cd73159f96514a3ab878121bc31ad842d748e29a2d6952ec0bb2ed8e0aa270fc310cd2f8da0939a569bfc24bbd4b9f8414be9a4943144fe566ea762428818d2a2e232f79c4d8b (by decide +kernel)) (k 6 9 34 0x352219aabbfacd4a9709e5a6a157909b8acc8854355988b6b137194ad359eb1da3786126e927f1123139a208fce58e0a6a77ee6f9213f94370b77f18753033033e08884a26668529a6accaa137560bf41fc63171168526610d2607270548fd0a98586e7510a2576acd4b9d8748aa0c7459f004c2e65d14e6bcef60dc1e4f21845d4200b6807a130d69c8481d3f179e14a88e944de2b3b6e911b9a42a5e3b2cf112536b9a76587096cf51e9fc84e20d05781a6d1afc7d88c1ad4d63ac3270895943830d0a1360256182ead9bc719101222800e72d173b5feb0c449fcfc5a073021390fe0208e53dd2f016d100909b818c4691e1fd2c61b1fec77a409545a7658e427e32d4a5f168cb6bec80a131064551b09192f05a3ad0bc5256734e2b63ddb639f9baa74928fa01fa208543f9c29607cb5e0229f4e66d2497411d99ba0860fc5553908fcde4566627358e2586702a3c14dcda10620b54423abc5b20817258234c3d3699c8a59e0e78fdb9caa452c0ae0bd25c86ac7f28c8819012c4263e8a11cc502ba80adda790a7507e8f5d610025989dc1d4509bc497790ec13b848025161490859ef1a109b56dcd2c10a6e08a9c9c5a50e5e28aefe6f28517d398d4dcd3cc5d04302de2617f1afb20228f1c0d44d92837b78078c5b0a968b77b18fee599734d8b (by decide +kernel)))))) (s 138 (k 6 8 24 0x3e585040a45c0fdc36ef5d6abd65dcb48846295863fb17571319bb330741c2a5fe34dfea197bb0c8a89cca6e8ede7520b2a46c6cfd8d8a8cd946c0e229d3fb2a09ee3753f8b6360e4142c74feda65ea2c8a81c0fd623824ee64580d3080b84d8675b2467ec3d83a07d09375b28b8178c111d0d3abb8dc454d81a7907be933360eb9d578a909838818f65485a6dcfd9bac71915071e8093909b80b3 (by decide +kernel)) (s 142 (k 6 8 31 0x6db16ac47039c008d5d4711d11606c65e4882ae88c8a31e5a26cece1203409d257fa181c5a02e9314da0303700e93a17c41165d3a01e126f148b81fb98dcda4900b31feeb69088685388230181c703c84ca3480318ff411853867713b1038607916b807694e7ebbdacf210bed53b29dcb648101cc2c64b5c2c71016c58ed7220078c232c7a88402562e9b80505c3a9dc0a2ad07462deb (by decide +kernel)) (k 6 9 37 0x24dd2e231a378069453807eadc246a010cec6112081d4241454a1e98f9a775b66bd75713de33661b3409797599b281a370496bb57596abc8c2ad255f605100c2d20f068cd986f02ba51a5f2e833a5941fd2616b2099b3005d3c0aee6f1f9f1249d98b1936c11a219b83782f04eaddec660cda1be36bed09a7f5ce9291a485abc3c9fd8cee289e74bc2882f7f19b5b2af4fe19dd4526e1067e0d1814ec6e15f105314e6790d0183799b5c6da6f3b8c0a9398b35865d9ea5cd9aec5541aff4262061181920cc06833b7941f928184dca5de92320b84869740dda48a2d0cede4968609ced7aa11914c60ce9e7f966cdc6185d5c6daada4260aea2185d4c92c00756b376e2cb8d67a8f77038759e668f48b73a8f4feb6012f34940302079e8e3a72827e7a80708aa12b0340bd38fc9fc2c2231f9d8cf4d67dc7679190bbcee97a0dada8f0920aeb4730bb961a9d4d6494b3a9031e8a4d00689351192280133f60e02d8f66c85b18582ba0e93ff41948e16e66fe1ebedd44e10315db17770696ddc26e00600890e60eda474f2108a170181b940066da1636163b324bd104e08e2665bedc8c432947a09c80987ac752e64c918410b845f0dd6dc442e1362b7fa8f636b8d8c162716a286abce2336a1442b7c8bc1bc2583348f49022dda493d8d4d6917ada49187910790d1cbdafa9dc3aecb (by decide +kernel))))))))))))) (s 102 (s 138 (s 90 (k 6 9 31 0x69a1390f564b3431e26cb426e742286c9139856000d1349b2d1059e04c3cf0c7a5821b2b75a6c0a119421be9eb0a02cb1e9ecc20ecc7a8821b78099d3409b2d2582187bd92169b46f02602ca14b00ae36656bed79aaf5461e01451798ca645106963b332c83004cde9c3ad00514205ca02183ada67852c2ae0178114a24b106a40a32a70f8f411f4a23adde172e9880998f94dca25461105d5c26c1d8c5c05386f62ef28600cdd5c26026acb3accbe7f00f75e02ef3f01376dbe613d04375ecc4e5d18f2178229598114067d41a84d84105c64df1ab29ba7b234267e106520dc142227080832d028d96e6e4e426625005a07d6f9a174096204e52014307572c7c8904b41363750130d1f0098804b2586fa546823aba23d2c59a39ad85cf0f10a0c5e2fd16ea2052808966f3c6d4f5d5359b350419b442e25033002a02592c7416884d83c220dbc349b2098f5e622c2510c60053b930287e0b690d8ba6c52ef570033e6845288839af2bbda24be0967ee1440199abf4e8ea2108f30be2b0832e08a5114e5e733d80ba387423c17a88fc017c5202631da67300715f3d85cda9ebacd87a25338d50980b7d7c3 (by decide +kernel)) (s 100 (s 137 (l0 4 (by decide +kernel)) (s 146 (k 6 7 33 0x9348338ce7d5de11d4c0cc10caddd84dbd804d54504e6455718f5d6ca211f2b36a9b7b1cec40e09b546caeac6232e026c23bd8ecd7d9db2760ebac55f571acf3d330f9b6dbac35ec7021aa3271d93fb164521099b6d4e45170636131cfb1ea684711136e5e862730940b883d885b6db1d144e7b0135a6c58ec32e0873ec3e10620ecb5a4410843e7b0137d714c798b (by decide +kernel)) (s 139 (k 6 9 35 0x1d34cd0d8fae3650859e7aa4e99733892b362148c28e1061fdddcd6deebacdc4a10642c6d73b170561557d7daba18219837bd80b80b62b7208cca6634818f64b80982398f48bada7846f4421978e92be0132503b60e65d06f5b2894caaeef333bbb0a2c271a2de648819c4a4660fa34d81f5b1eeeec5d9058848a7dadc2aa29a7af0828f5306f54d660a67f370991c061d199ec21b1eef7273ea5689b955bf286ef2a3e8420c1cd661e82f083c92964a229c1fa183454001915eabf0071730e8ccfe554138dabece12d0573d090016e4a192685815828856298f471e8319f25c0ccf410cd51c6207eaaea515b18199c18d2c327b01730e085981d834c5232512086e253d98068199c18c0ba999f9392c9a1645317f2065b5b8a7cd47018c426d54cc18c434a71d59adea92410f3087f0d3107109144d8952b01365a096fe6f003054108318d1a8a063159108141c21dceca80714a7d84d9294c0e453066613adefb079009b2d29914ecd738faff0d401fc9cc8b (by decide +kernel)) (k 6 8 34 0x1a0413a871510ce22b5cc3c4df4cc22e7a5397b80010f26fc22e1365a08601d141678afd9902d70a7106320868e2135755e161930ea02f0ecdc52ee6151ed8142b9857c63dfadd616750140615ce631e4acf369a89f86504226700b76dce06618c64827919841a882bbab762a7a835ace209a445504ce61330830e609ce3324aee6894a63d84d80e308b84da586410cc5bd38a94d9e3200e35b610ab0437025d7b27f657c7d73ac70b109cb5c6ef2087410c0583f4d60c9d3f99995eabf860b4ce20c79ec71aba85ce060d714ac01a642cc2330577674363601ddc582183f329f5229094cfd5585540045178e7bfc139d98f9990585b59827f0b20895abb09888915844e7ea8dd389403bbb1593d951b0332298783c9540009565a2a198b10845a96c4 (by decide +kernel))))) (s 150 (k 6 8 35 0xa9938734f62ec2d65ac89c2af004825d791792cb1894e0c671a24921f726fb10a71b1382149a2ab914b2a857232090bab1e611862c62ace0024d19354e82ca27576fac31b1f85574059d508a6ac052b05c02311297c12cc7f02c9d63a97292890072410aa3a9aeac5c3c62c2426fd6c70f0898b88e80561fc6426aaa20b0a915dc2a8670c504b7b032bc913514ba02d0bb166e161d1052fac66dd08ee6350f06939a14785218cb9f1035b626abd641fda359bceee84d4c6c0aea528a546e85862a451d426602c259100635029c37952924db1d00687cd091432c56af00f150ce10d4c42dc3486f9380a47f14847777611465478e9f9a5639b1c2c1a10618d2c853a0b08a9909babea1d612cb (by decide +kernel)) (s 69 (l0 0 (by decide +kernel)) (s 85 (k 6 8 24 0x2e7650b4e65ee2a70041211ee20184427d636b21ac8a25a23380b9afc6c82921150914bbab431e84cac3a610b668635140ae017d0a81f23508e84c04d00cfe6138a54e80240c03998755d9393e0577d00f011103281b343d488a16d1e0167610b4421718f7026919a1633a1685e8ac2730d6401e9fd026a8a2808c0f9e1601b9dacf61108046ab7d57a8f0d7d081fd9c10cf4817405d91d0ada6bdd6ba29451415c41db45084df53 (by decide +kernel)) (s 170 (k 6 7 33 0x79121f31f616361131e8a822f0168af70ce9a820d114579317433275d01714a6426221d5901146d0f669d290a8c914ce0aeb210cc32033589857c2dcc245a6b1c448280b418c059420e1746c9fc4434ac62027102892f805b1f2454108f1f31ac2ba10c05d081a84a1e403cd83551b430564fea65967421eb (by decide +kernel)) (s 80 (k 6 7 26 0x3241f530eac8a98281b08f5d18f76d09c04a21cc3180b56fe2b9fc9c43ea8403f4673b012c311151c28a03fad6eb697c9a7a0125945a2a9b87ccfc845645096285c2dce0490cd36b807d5401e91565aa8c6a064ba7a136ce086b9a318c9ec63d4118f415d2311578a914b0b470fcd0b0a3ac1d5c2db7d3fa041270a8150c2161aaf111928205253344503915c0e9eb (by decide +kernel)) (k 6 9 44 0x10688517574ce7df09b1f5ce361d008e09178478d38cb28286293c557def47484c8809048aea3a20d8e05ed00c01d65678334106978ccd5d8c9675e84823ac0a36c9c0e948c402613d4d1905102f30410465409a842a611481c29d159148d86f714f82f9553fa08a9152009045e38f06a52f99c75ae311997c51c3104118f631d1eee02904064fec9d77b49f4b426e7dec3412115347a095914c782743384402e62106ce0ae0dc199a8436023cb404c4deb8f4ccd758698f09671610947b5817aa90565a270b692f70716909b3615008abdc5e089175542a42663c659102dced251e8e40a2f2586abc6c82564308a2a130130848bc23c17b09eadaa14e5a3d137b1d73b09832b9f3573128f41150d354fa310a72d02f04e86644043208e63c6c46723629c3f172141cc2f02418cf5e7293aa351a1cbab606e1193adf56e2a05e6ae16ab3b9f45e0c605c4df198128f1102890c81418dc038e08709c2d60b088a8c7880c642f88130b99e4a2c068d11e62b2096f00bb80906306e01c34f655e0e730458680a1eb46784a5d816a90bd1c3a31e6622b1e8a01d8406426ed6b158224621330670c632c20c74a86845158463c4219f700bc7c9360b58c4da0c64231612a9f5bb7d93ffb4d598a9170880b71d08f2732242d494c3ab2e29b0d12590196b8e8388de020c06535e213f1487ab02b08259120c26c1421afae37d078ac220b10983af32a61d5964ba04b02641c45c8020173d743 (by decide +kernel))))))))) (s 128 (s 90 (s 68 (k 6 9 36 0x196829571587c9e1d582ae6131e8c4826aec8d47a1805bc096167056d11001e9aaa31080578a659ec2652154560513079af33f6469e090ad827308f1933831a3924ac62270f80784a996782b08784369b5311e4dcd2e0a1215310b7672787482cf2d0d8a4d5d8f01306198494a228d6631e6268a2086acdd9e3af5bf4d6da3c5714b186c9bf2359e6afc4a2506e89668ce15c199ab8139e080a7161ddaa7929bd71688b6187cc27a1b392426f9b3c7c1e31eb15c6250a2f18300d35b8199484b00620d145e0ce9be2fb3d3c5a50926af61908030515ae06b3d61abf497882310e8d5f280607a79099adb0908c5e463a2275759e63d1292b919e882cf1b0eb384188d4f5763ebdc03eb75928a092f8a5444e713784400a4c8d3c1075804b99230f5ae61b91afb5863a362702a4b880343082757f4147ac5689651af4206c926268faaa353c00b42f78fa0a551893c360549686ae2296860cad08ecdab (by decide +kernel)) (s 58 (k 6 8 30 0x4b7635d6a1e41ef09818aacc5a4b063e75c7ba70e8caf33d283686b4de4a216747ba13475e6a0d44b4c6c4e1d0328b826b6ea42604a52afa450cd6d3c02a26264a6866aca08ae5d096427d484cecf59ea6e4e8522292664268675e9475f595c4f4c324bc8f5a118b3592c1b45a291a8d705d192394404f214e920decadc6b684c0cc2c43a94a007d613d7b1869f3883cb3d84204338ea49213567b9a0dc621360bd1c2dc0466133eaa80cf2490d7e8c45e490730936ac8d41b739dacf311984d968f5a58e98f372098e7e98537bd384ca2f8d4c5685496149259fc05089999a99fc9e1b2a975847c929165b030542ecccb6a7a56053 (by decide +kernel)) (k 6 9 36 0xcb4328dc2a3ac26262d718f50110b599b809b2baae55140274b89a098b40010c248a809c2139672429087c42965578a60e56b842130875b89ae352e3a63d204b2973351a57d6e6b8f4063325823be9935c20df41587aa30f2189cf0c7a8731692caa6759ccbc46b1049743228e4b401384a6065e66b944fe5502bc61450434de4008d93c63c4db38952541e909946a6b944413b5783fb791cceb0a59fcc5b24ba08e9614fd460461b53d5825d1d043026c2d5ceca205491abc810830053c41814a114023122f32c7d5fa7f1d0066552130568fa2009ab221478d28d884927c8947047412e92bc8038e9948307d00823419e4f67126b0084aa108a311d22280012aa013c9cdc0bbdd2509acb85b2561a9798d825bab555e0064ac1758421b284b0e7a90484b025bc8e304c024a1335079e265810650ea4b425026000c1205309e9a51abc9b408f67228c45a7b0172914a8824b0c843ad1f4a1b9990bdfc02793425412e97945df0038d29c3f86f0ce0278be0ae60c45a6ac9109440299618ca467524f96206ef17cce3000a4c4ba0452e8353ea5829d1eea4a26f00b0069a12cc7a210a3aa6140cf8820ce01d15a9b4b5e6abd4138746455f425a48941492e26f1ab18cf5d9e22 (by decide +kernel)))) (s 82 (k 6 9 41 0x357c82945c4ea5496e228ae27115338038684791805d9e627d03e5c4cc23da3924a1ce76822a08e8a0fcc347d5040c421d9f7a86c1e21148809bd6d56747b4341211115106a03a0900f3511ea5dcfe54c504937ebea3c8308b9fc867a12980e408a9a119ce7a9f434c66be4220f26252ed0c4df92a4624fee190547a1ea6928f71341a1441e188acea9c932ebe1e210c9a949a286e90a1d299c2219809108cc0edbc020a79355f139045450809685f100164678f6713fa4ad04379b835a9ce539906115d9793afb5ce3a0da3426cb40da318c86c4220b3f5f65ebed47bb9c09b0f0ca4993b8a47d9023530a073ea46e0eb5d478c828c537d2efab3d63801365a07e01d0cd49f9e22a59e320a5332292d58acebf24cd7c44318c9ec05d4cd6d6b8492c501c41840391987b28e8cce195a18d4620a472293864a4fa21e84a3e621734107812326a85eaa5111e420ce8a6a114ba7875d48c5a01308b8c4f220da2e187ac7352c355e23c451c1074259c32232293941984392bcc519586abc7455c22923cac2be8d3257caa6a924285428507099fd7432ba876a0fa13615c0598e4411e08f31106cae044248cb0d154228430db809822c754ea8d240462457d55200124b220cc53cb0d8c8a48f8985216a00d8288483785707e0ec8cd0d6d8e827783a190575501a650931083002257a14b (by decide +kernel)) (s 85 (k 6 9 32 0x6cc5178d353963a49b8ecf2b28201dc224f2ab46192a41f04e429200e603228c972d4d097900ca1060e656e4284dd40404b648fb9a1abbacc4034a806ba89620214b00d2831d5769fd948ab4c54ea6b0aa11cecfa99e582504b67392006252292ba3a48c7d81af35de20ddccfdd4aa00ecb8c6c820af0acd04089829d19847ae8378677b3f943478f2ba6ae23051152bf2b0f8646c2002c5968b64636b8d5da0ac873006f01d88301fc2b598219ab41853853980285441e0668860bcc029e48484e2510100ec05bb27006a91fcc448d5442404fe7803c024717048c66157a179990606e20dece2c9d6582f7f00f65ed504910a11b9dcae733014305a21f2281f833772d701232cb6b0c9828f04787310e6b1bea968ec5c1419ddc13df6329af18be5449608ede01e11e9d48e2ee341232c8671560354a2847887a3eb (by decide +kernel)) (s 91 (k 6 8 25 0xb2eddeb1d3f91824b199801f2ca4a103ca53c103b5a8f44e2131099f2743566f23508171884dba81f90829aa583ca6724e35d8344278c15c19d55d86799aef1d312f8ace14f99ed06136961903349d88552442cbcae13424387cca7f073006ecd96d6411288b639793a3e5502652e49e2ef2105253d883cae1312d10c1c09d208490335155e449a4a0765cd76712085e60e20d1692dccd3c84d949241f81cde5953a51e68aa015c0644d1e432131510f165a51abe27237881c460d0892c86f99b1f490009ccb1c0bde423c6463c9854b1d53a0b88ac4e495967b72759eca413149470384d9c0d03f04e3e70980b (by decide +kernel)) (s 84 (k 6 8 34 0x1cec7c322677006d288e1e924028200d201f80b500e231c4b3c106f2823571502ccc258808c0342a6144acc12c404601a06e2af09bceca45b5e8478194432671bbff37839f6afdcced77adb546823a20c565b58c7846084d74ecfa9bad96b1c6c3e580ed3400cb3981194c10746a7610527502d359db171b0460b104a1f92cb250e08c19c0039b81d00f2958218444e420 (by decide +kernel)) (s 95 (k 6 8 37 0x2ac7178338b3aec328aba6670ee10e6fa13c63c5c26d19a29207ecc906e26600692510ae4621247e26faac39817340ca131012c20207046d50a9a9b5884e25134d4e7818dec05dc327212807e8e756648c0e4d6c300aac407d8574219b84d88f6705707600dd509919a1b0b210a864342a63d4083005a510c81f847ab044404ba15110a81cc0a3b3d24e31265afac3496b02b134ba4a19870e94b60967853b248380c84dc24387cca9443da5c062f3d6cf1330e282a92afdf71ab (by decide +kernel)) (s 94 (k 6 9 45 0x4b6136b6c8d77b19049cae05e764922888e8ca48aac5d324184d8c821bd9fc02c01a425213eeb7b939851563aab135f01320ee152b26ba825ac2957387e46543b2867844b179487a38e09b40da44a284505706e8ab2c6c922a1eeac3a526158d29c640dc0f8d854e07301e9fc741525214613511ebe0862a69c3284c1c400c65a0a495b5c0cc138085c7a5d14e26cb48aecbbcc5292a30f00979cad79889494bb18ac9a0254eea45597a9afb6b35217ab8c410c078b93fb683f94631a838f4be484e20dd99e6f8bc1bc64527b37803846830630ae326f3d8a3ced53b591514624b0a6c519496d039e55c320f3909cd480eba622f0735b1b88c0e2957308197c3270e79b0c10602e02dc36985ec8a71e40a5231f077cd1a512b97cba01ec3d79aef5961fd1cabd249fc9c527b10818ddf53606d61950965882233c847a6bb0c2c3ae262ee730e90b91aef21090737b0f984c0e879327d09b49456322967ba93c22965961523cae33e068c48a02603ca45c5a0cee3e27535b6c65960a1a4704b2b0cb1379a38b43a0e481a3b3d264610cc49cbe02685c35272c571992cde50b5cc426cb41e1f0591565e57d443 (by decide +kernel)) (s 96 (k 6 6 26 0x4642bb940837901348aabe7124d42ae0549483e3150f2136a2006119d5a8d03b494b08713057019fc00d09f3e4d6313854642af6daa31118bb8a3 (by decide +kernel)) (k 6 9 36 0xae06ee6b6b5c00f9822924a2132df54e224fe3a096b2628a320a2a63d5434be71333554bd96a2d20557179959d71256f35be3ad21b24981550ee29dabc9b04be4b0c8a92ce8904700927185241eed5a32b31f7abc44740c2a3152f9048478736706305e70230351f009b4be09605c4c923084da8dd7d04ea1b0898a4a292cb2d0bbcc442a1a464c9f4925118f7b3780b998a30514702bac7b9825aaf4508c66092422a694260f1f343788c7a5f3afa0d8a5798228744a106327b109bac12860128e03129d7b56558589117551a8f091550682f6426c184cc1ef7590935d4064b2cb12064aaf8c189e44a491079b489b800c5c4e9409dc3292d10988300b2767ab842ba2fd266dba0c6a20863ad58c56be4e388b3da4a0fab1c30c26225107779082849ec2db1c63c2420ce3d944c41e6c6bcd598ea48650406311f31556790d01853a08c08844df67b193c9263d147a1365a7b3f3d44da29e424320f3ea4b2cbcae46ebe05703e04d99ca520882091794402c1b81375e04efb2730a1358ce6a443056906f6313807a2844526b7944099e9e7d0b0c45e2c6e53c1733819a1dc1004d88eb2baae26fb37883708912202a411ab0582790835f3870a37a8997c8329a826b30bf3443a115597b574208a90990704674bafb3f693035deb2d62b85384955c569d0a7330834b3f801a6bb3ce28310f22440cc1194424d706ad8946194e6b2eb0f3c5f0ca2849c0e988897dac321297b864520820ca376643 (by decide +kernel)))))))))) (s 143 (s 73 (s 147 (k 6 7 22 0xf5ca3d2e82ca26a673e9098435d253e8a09f42e671b8f4da2528823a79ed05076f01265e84b1c147a09dd5859461731d2dc0fdb4f4c006169388652b0d25e452c510aec2e617027597d5c4e784cca6872a878a46a3d6165fdcca90509c2d5da08291476293875072a8eb (by decide +kernel)) (k 6 9 35 0xe6db6575053b8653c52306a92e516092914717314bb51fc238136306b092854d165fe90a6a4ba9b314fa191c0512a6ae941fc66a6f2eac27a2b3d248d566107844a4d0d43e66b69ab31130be82934f4da2115309b4d432c586bc30819dceeb43301b9ba89173358ec2abd8ed40f584642c12433b5cd443c7d9435bc09b0fed184319e90854511c0638d2126497188318c803a3980697504c22dc0b8f3e44d97823837389e510984c1ea0b0d5dab70f108f484b42e710040d2c1146216e4ad8b04ad38875b0057a0febdc5cb0c3c18d356bb29034a280590b3363398345b94711098195ab0b2b32caba4a004d7587b2983aaa9f46a090290612b65821c0aedac07ca9808348488607a617543421b94c26a3020d640e6d9b4db5c50069dce52a46a5570da6a1a5d3d61441ad4a2fa19286ff0b7f8bab847a38f4da0c69ac2914503c1a14ee678d1e525aed69f97a50e00f620a5d312cbb518d8b450030ba9a805acc5c3c7053959a4bed547aabc14afd84d16636c3c0baaa8f1128924c4c228b63560ed20f1814e32712e9b8b42dd4b707693583cf242070c974c0a7506c29aa5382f71169b5a16a41ad52f56cb15cd21a4a6af0b2898800536935ad193c0685bb0fec43204eabd6380136aa1114655c6de201d542e65ea2e8184d982936aa9eb27613565029655ffcfd8b859dcd2ae7d278a5933 (by decide +kernel))) (s 136 (l0 0 (by decide +kernel)) (s 164 (l0 0 (by decide +kernel)) (s 63 (k 6 9 50 0x31005ba07931313a87fd6a420ccc44a8bc9a5042180274d71171ebf5b014019c605c426d16e11a4d84316e20c3fa69ca584d5129032c95441a9508832806601fd00a8037129d4c3985b998043c9e6d3b3b4dc4d4813699a4fe03353696b6c94e616eb60fe59a23848b70135186041cca0fe57e5abb1f5eeabc437030f298a43fb485b8b9807ac250acf862b599818960185b8a74d00e3e3e1265e5b6283cda2e14e66696d4d5d5182824040dd1abdc41b0b606bad455fa5951878dc4209008009582e030a76701f35073053575f6b1ca409c85d9711568c2a0f4a256f75d600f58fb0358ec22dd34e9469042e1364a2d06715756c5a64060805b9eac6e15f0274f3fa03e98a42489001981f3d492e92c0fd95e8b4c4dd481cee6cb4288695c75b5c1fc258137d26aab8e3338bb5029dc120121149d454ff324525ae821e286165379360fcc40bd1c5a7d29150d15096c945d1564621c5d8b3e70b8b704827205387f04e6c950836957144d7f58b52837b3807bb8dcb7d745460059a9a99bb8ad70f20a987c29c3f86b52766097a29c3fa6acbf805720f2b1458494ce3268a380cce0262dccc1fcd5a889a5389b252d9d5aa71b60eb4d61b1837b698013d794118aabe2649b9c3ce22d067137801c2e471896c0bc13845026df435a38d98c2a21615fe71f291e9340164eaee66ed20b298c0ebb9bdb44705ec658e4251eba09d57af775570474341d5d24b (by decide +kernel)) (s 58 (k 6 8 26 0x91a178eb0681e23c2b94f47b008e3fdf14b368b9847868c4a271c38f591095880e3ab89a91920b297aa208e6ac0243fb864d84644d47cfb2c11e1fcd54425b8ff7e1e228a7a15750916e19c19df62920735e566a545e2d02f352cd4a0fe11dfce1f5400a0904ff4066029c6499a15c185b928419eb2b0f04af68fe12c079abccc84ea11c4cae18514c8f6643f3d067080163ab2bf9a582485b6b9440c20dfc03dc34b3363ec609229e111e9ac0b25caba19b85358011a286c905d378f188d52420d66be80c4a08e0bdf5b28b07963ab69450663571305e27558a26540105c923122bd09592dda82650aa6fd1d25002f50d5a1901f6d753febc8d878e9888340a050b094ea11c147a11d31ab44d3 (by decide +kernel)) (s 147 (k 6 7 35 0xab6a30727f6301f09f68351e36406041b8b8f3458642745d5046b6ab5205279a4acd4b8802dd64c79436a0a78ecfb300c800487f04eb1445c0616e20c4df2fc2d0c6a41732698dad36315985749e49309d964f6c75d11308834f2383fa680fabb053ab6968d47a2dce2c9481fa2b2a72da6822a0e352813623c4183365f8c9e291c7733a (by decide +kernel)) (s 141 (k 6 8 30 0x196c0766afd431840082602dc0594f4d116eeabad8c82622d040063e69dcd0bc232701646c7c255551b29742a4a656c3b23429c9420c3fb8e84c58e22696e92132cb6a7ac2a480bab2f79a7f6d5137078091e2b289b8c5d53881c4c97286730c7c81853928c7d93760b2cac3711aa8f4f304a90d0a70feba0735b586aec2c9e5949309826008b1a400b8c44ad1394955d9c5d389243aca6dd6703cc2352e92587e (by decide +kernel)) (s 87 (k 6 8 32 0x42dbac3406251430c6d6bb49042c0e0528bb805abb08b70cd11c34b5d055faaf653089b630b9918eaf71b0584415dca025445bb2b6a21b7582b4400a28415c4a0e6f2de906b880a0b99c067773630e5d20f22844c05701eb1cdc2205675a1ea12a48137e8fa7a508067133aaca90ba7ad7682daf40cd6c19c4cf685b41f452886975e45e0de11ce352819a681c4144f44ccf84454050095106708e07ecd605618b81c33ae271c (by decide +kernel)) (k 6 9 33 0xd5a478830fe11c198530323596820fc14d0c847a8e1365a157a009c0e741f56feef0f06b425507f1845f486751254626bad65902b3b9000790d178041c0ae83e6aef4a5c2c1aa526a085bbb963420520a63c1000b8c4aacab62e13d5a1a8a992cf1d8942a03140d1b85383945137c9f5c091bb5a0057209f54787962abe26c355aac5d5713334cc8a4c429c1cd20d1a903b94b41763208a984ee3300f297011d378851a4d4f555851a6e36c1d75b1854a21fdf5b825220b0a900411e9207e05d37a50f22857a8a0b952edfa2ca9c3cc607e803426cb405d63b71dcfa0a57ed082b9488ba23c1c5a06ecab2fac6290c934c5bd545f4767c42260759294e05d6d90ab755e1e752504763089c594d08f453e8c9adc13aaf6d4f08be894ace1be3ebad47b45d24bac871abcab985749412d15eb307e25d07046a45053beac754e3208d6a795727f193481841bef7aea0a16e54cd31254e0eabd84857c02d40f1802ec40032eb2ff45a48a7614935d0d15c05beac7190b6e11926b5a28ee4f14bc57aa2ee566d19af7308940e582dd15d47102b29d87ceada80c1015e228f492cd09c07bebb1d539498cf309b41460a5f64c91420d978157208d43c61d56414bdad4f6bf3d4147ae6bd522313d3334755b6768a72d0c9736698ed6aba4a457c1d53b487cf281606979eaca2e5b288f40e70f2a21a7d01814e240aaec714e02df203c9fc52b0f4b2b0d4798a00d3d881483b6b8204adbaf45e7f2682402b9e57c02d45805ca41e70e6bfce8f99933 (by decide +kernel)))))))))) (s 90 (l0 0 (by decide +kernel)) (s 68 (k 6 8 28 0xd9021a2012210046d5100d2a2936838346ac058c1c435b948a20c440ccc591b2bf506452f9a58289515100f20cbc2000b8a5d4f5b0dc144bc07c426f814b0426da5e4f44194b84d63eb74d1673058d2122001e9ab47cb4500e80f8769d043137cab0d0c29b630ac97da081f4f31a9fcaceb3025984d86308e26f84fab284543956924a4b0d598aa2bc495329a4515a0c87582528c0c9d58f9aa8827b35ead52b144c45e253eb0ad93638978419af5a21e54200069dcf17eac999b1f0f06b09432facd942a1f3b8942a62f26d17b03b5732a05863de068f405c7cacd9462d7d24318c9f4451535491a252280c0144f4da3700f4d10a0046a46605a13 (by decide +kernel)) (s 148 (s 63 (k 6 9 30 0x31acd943aee7111800b8dc1bd57ca47371211524a6bc80985451441f9d7c82aba4ed9343307f7f0eab365089042c2a508e317738b0849d5e025b6c07c4de8350d238238ca0b2b918ad1208c548994348a5d2909bd33aa0b015047317711bf149f4a878be3d6099a8a62d29c1789b5104704e02c0194eedc882cf26f0a8c303102bb0c5a039c8dc3c2c3a0a101cc0838b912c3e40f5557189e2ea1380a8c411840cdaae2f0390c160def1034b89a3359b14d8816892837a8801816440a6715b0f81cc08cf2bfac96a918ae7411d652c04ee5b7c4164c584aaf41518073b84335c0c128cba580f9ebe2241150394136c0c144dc0ed22682bca00d0cc1c81e1781dbef8a3d58eca21826a08a87c63cc5aa83e33f3760ebac2cb26aa202c8ad437b086b4365e2047a6ad70d2384cf5f113288cc0b (by decide +kernel)) (s 58 (k 6 8 29 0x844066eca5038f41984f23285480bcc0954c3ad1e246e87ae2795f5fe76809141af2681007bc4d6a41db414aebc825b6a49c4d195e1c7d3565b5480f16e8a790a731e01204715687083cae933a21961a8f40160d488a033380454faf376508b28094a0f94be85b9b91c76fe429c37aab683914026124d16111507306eca8a792a809f48e713b0c04e2869f7f2073e85394b880f86aa8076d450084cdabea05ba2803e49432ca94cd92042bc98bc029ae86a002d83cac0904750cccc418c7cda8a7d0810ca3c35566ca0b0a9a149a33 (by decide +kernel)) (k 6 9 40 0x2afb05ec3aa147bb8c455e594caec8720251e979220a935c29c3794a4b99e46602602cede0868e880b2c9e92bd1e2469d25053b2020e270916110790475e0830de218fb1944cae1010229cc26d73d1bd64761d45057193f8657daa3695aed0238abc51e202ce279cadb640631216d781a61091684deaf08e86150391402f281fd2100a709057005e106ce03e526e0668a510d30aea8995a33faf37117501086bd1b20888683841482f30e268ca921f7718aa45cbe016a8ffd2509bd9740e8a90c9fe229603750d02d147a5d0730063250c7bb8c2c026522950ab0221437c822c7d2381b80a28c78099434765f6b5c55b4421715dad8c78865011f3267d48cdabc5b9cee6d0700b1914c9d6baaf11650890454a037bf38cc22121c79e02b01a34f5941e150f9018b84b0c26d4000cf582286791286dbeaed47b3755e22310d2284cd19cd609429fdb9ba0667037550117825ba8675b04731e6e1d2f80f9c4934ac33289dce0888a8754013454411da5e44482c6107a860b3b98470ab74c45e2d2d885856db459954083ad1a7d2ebc831a8994c784b109aa1145e7f1d9d76d232e9980da61f32be884d22733150333176bab354e164ada24a5f2c4b399bc04c5b9e84d98f4662663c23c11e1fda4220d530d8a2831d108782cdad0d437899d96514994dea0e4d6be564041e44d968a4a61d150aa2b (by decide +kernel)))) (k 6 9 47 0x297e9341dbd8c781b5c4bdd4be14ac370a77f02bf5790f048b8c40fc94aa2926b45eeb0d05c418cacf082cda492986b67f0f14885e5039758880156910886315003d36924523b33f5d05813839948af2906fd178c7a886704ed0e2e9737400ed3d4cf1c4b8d14a4da704d859de6b7d5d8a81ccabac447cf1989018cd2d9dba9eb2a3da1b82f69c6af35be52fcfd7971733683fb2b182c1a2b7027165578ab35a13aaf532f75d6b8d8c0a6136b438001cc832e012decead6c428f293407029c4addebca11099cae0125e25189f422f77866492eb6e701d047092507f00ea9d972e37968e241111065b4352072b3b1b4762ebad71b2844c6451f3006682071c08ae17188eb0118942bc3975ac3333eb2174521534ce8c1cc20dec6ee55e4820f9a4c4ba5462e130809096f2a25229712db3d6005688020ee9403c586651714df42974f06a4b48b8b49616d3e2f09b1060ec8c5a01602e0de11df5b1e7195b1759e66d3d94c29d6c56f3f86b89a5af3566ca49295132a97135f070636ae012ae1d09b2533831827217a5ab36503353089a879e46da066ede26d604a3ed11c55440019b89b503c35608a14ed276184587488e205cf608d212fe3d01313656f51878043798f3514e20d95d66ca72d1e50b0bc226e49171282731eabc85bb3bad8caced86c8d8394b19049442ca0d5303820486984c883358f4052a024c5856e9d7d9798f69233175c61ab7d67a9711387af24a1a8ad4e29ce1482b5674cca113186b74988e1e889e36b0814821332a31773 (by decide +kernel)))))))) (s 132 (s 128 (s 106 (k 6 8 27 0x22505968ad61f1886339181134b4890167acb11784a3957e060c602cb3804b993514dc62f0206325659b034961929993b075bea9c7c3a5aba3a4928894a45c6a6e1a815c08120cd8e1d34f46008ac94cc6cf80cc8c565de622531ed25a512ab70e405d30c12e561645555966ae264314c96d0c00ba63fb811998a6f142d70f23aad0029d53a4a425186270b2795b2739527c1d2497c19dec04cb5a28bc884600589ad8bd5abcba672d81baa98be4e6e04ce08600c05d4ec5ae3b3c6c92b094e2e07494602f10ba6af469d28a649711ab8af9642136f811d41b1b1d25185162f8038877980096565560b54a4809bf9adb3954b3cc78175b6663a9205a0463ca50a91365a0a2dd42eb694cec9f0f03395e6aa064b1975b1b34fb2da9cd3 (by decide +kernel)) (s 90 (s 138 (k 6 5 17 0xd38a24044a106e262703a253b349b89afb59317d5d6714882cb057f1d8e5d86a2 (by decide +kernel)) (k 6 9 34 0x14d3167aa31f12880e44b65c144c4ce512a844fa2a70a4d3a841c098429499ab8461286aea00a9d61b5b11169481f5be1e290853278ecea7b63b132b34da21a41918fa6636b1c6c9e5d450549031b94412de4aaf4bafea53e905843e78a50cbcd6988aa72d26d8279128b4610585a05e8ac88acb8dead6aa0fad3000acc4d79ad30f259245b83862c596ed24c2aaafab1b7453af80190bacdd67729e24be92a6bf8c59190410851ea201052ead28129c44ddabbcd65e0618d39c8d89abf54e5a5a7d10b10c22bad85dd6053c0d79a581cccc81d283c839a59fc82e4959c343860a721157d47072a08f2909792581f813070c20b526c13a4012b84ce38ce9607eb1b74bc0bc13839e9216293af09aba9d39a3d2084d533b2779b8d6784be8d7d5ed6685a0260048e0318f56600cac266954e52596da6dd098ac9210df41c9606dcad6788b4191490c314c9a62a9c5395964f0341150f334895910f6205d1c1c9042a8c5758e9f4614597d61d6a414af2a710a3ca45ade69508a3706308663fd331e555874d8d42574ce7b0e8c1556e860ae6202ba61ac415c05cc2614e6aaa7d586bbd6ba0a18142485ced5a48c80a507d18646367155741b9e3b329b549405ca49a2afa42402b8583b484134ec5ab4eb6c3c6c920fda298a4201da69d9f4814aa9d9eaad2f632512d00dc2b9692a2934ec820a765b5341ac43aafc7cd2d9bb0b606d0cc92101c5003e9f2a006108642eebb6589801007184718f4b0421f6f87841d6ea7f0952e1047a99cf309d98475ab8534f5d611c6098a4fa11718549944fad022b3644b2dcb (by decide +kernel))) (s 94 (k 6 9 41 0xa5024f2191564d7986031ad989b2d0ce639030d9a5618291914b0dc1fca2a9964032036590c290269af41add5d7fac18b668a669efa00ca53553a8f1b1937c9ad6412f16895fcd29e1b00321f53adf51eaed5b829599db4182aecbeb67205567f2bb533418f1604bc0d24d5fe0062a7aa87e4e82304c5657ea9c6c5a52b608d300cafc6c7a412b169c944f3aed4cb2d4961d15cacfa365d058b53c0a76614cb6b70e8b4ba03e04c0390a2918c4e3e8c6929093d2f8fb74502243ebb54e406c1e1852a5a6c2256010c2012064f37659f5f9c8abc6d73ac355ea0d054c3e790e82b8332ab9284d90f9c0e948b9a3cb40998e418737b146b6c8c6079656198b9874e174aa84876a3e3ed64f1ca8f05555d492d5d00305376771b7264a3d70e9c0084184b02e8cc5188478574b03b06644c9f466788a04e5023a86553cae0133b5ee0aba593aa9220b242cb3a099e989aa31f2e831aa6ed04b71f5198593aa00d659d82b9852ba622563951bc604787f0c60ec03bcb1f5d413d36815c5204620903f550b82183b377f230b2769ac31d12805b1eec3a6cc22a2906708604d641609332a4179dbb92335f5c6acc2c63d518631f1c7969149155421aca5895eaeb3d5426c534595589b8d59a0a396cb2f1b31e3c9926b0a38339d964ec301643ccc96ad1bc13713616bbda029044d98b63d4ca1e16d29628552028a1ab7825d6aa3d3593aef56e261505258ecfe808c38a1e292e3bac461362a026ca5de86393107961ad3114549279d5073 (by decide +kernel)) (k 6 8 31 0x114609602de30580aec7fc518ce52421822a498f2916988e3b0d3474b4e702944e0046244dce397a9aeb112d409ecc2a20166e1366bf49da6b0d5d8a8ac8a63c61480048e81cf3bb99b1b006c0d6388ac1360ec44829263cf4522000eba1b3b496460af599d8800010b9342296c410337d6a472dd20398dc6625017133c2d140901ee042063c14ac882e016767b1b531e4478405c4a08eac8863ddf62a2a6a473c9b456ec37025acb40bb0d3ce07452fa1800f4fae270d58dad32b148c039d562c (by decide +kernel))))) (s 138 (s 106 (k 6 9 38 0x169db3dac861f18a8be80b8c58be17316cb56e307c0ab60ad5e6f24895952871764e9e46accc4486150337f0968cee00c23d9c0ede5878a788009339ec04c62ef4fe114cc0d58c602c54e27090dc603360664551e3a0b29875c4ba1035a129c9dab72392c05bace0764a1185fcc1c5edb31717adacaa8596476614d8f763836a9576307c0a4a765d05628f8cc4a3aba18c6402cc5fcaac1c389e81d898e476080a7f916686bcd7c82b2307c20a5bc05cc34f84c2014f068e6a476a04625f2462ec0c62c730b8948738221815c55c063b0f804c1cb658d97cce16ee2861c8c7b8ae2e2c82d336e99c0fc17bf80f97842ea58030490470660af542c8a316008e482c94be31fec7092566914e720b39068b44a1004ae170634b11998a1b9659b21360a00676e62f9e593acf3d3146f192a886bb5d87c0cce44cd2a0629c002c36a6b248804d8032277839f602e23ca2d95cba12ce590c5361283180739e02cac9209b13369b644d8035463094b05c22c4cb348f1f38562546ba4feec87b6c9894128453f9c905a8ae94ce0b462269da8900b1d4ba6ae8698a3e09004d10cd3a7aef430187c4a0db69bf95d8f814ec2a31eec7464060b00cfe28f1c4eabb272cb2a8a73105193f88966510c819887c44a7258e81e2c128de0a8571049cb1134c0b34d8e917c313574966670b5f6b8c442a31ea13401aabd958ed1e49618e2fd34630860cdfc4adc8c4f4265d029814a52947b00e22e92c0cd34d6b2c816369fc2ca6152429330d39daf3414501730e82430220b7345ac0e3 (by decide +kernel)) (s 142 (k 6 9 37 0x36d8a2135e3f9c41e0551193f2654c0a9afe20ba2d76a059870136419268095426c440a3055845c46679d2d9da976f358ec30547c0ac485e0ab0a0c9fcde31fd8679ba1903f7f00b72d368102691428b135ce1230a48c7053a692bf5faeafa449ffe56c5d050c307c2a6552fa29c2a9420dbc510404c547c0e39fa5af3586fa52e0741bc4da49a389ab4be1900b1ae8823ac100139894728a3024e394936922d029f5ad84766ec0543407de6a27015b2f8be1d09b4b38979888c49079d56a4c6c242da2409de5e41ccd59c963960525a5a4552e22be0778c886fe3911452d7b0e83383b38f4b656c22e3a70031983384b68eb70df04eb8db17493135e6ca78124b079956b0c31e3cb0d1e68e8e164478ae732e969e423d7c1bc2584705e07d4c9fd812ff5d6b3da476488a1369231ecc11626829ae07452705b (by decide +kernel)) (s 154 (k 6 8 36 0x450b2b0145198bc22125aced85a2a8f4fe18d04dc5a1d687a076fe01682f8f74c00123a2d0637f00b6274f1b00aebc9f547888e20b7630b073720eda3cc30a546c2f652daed34c1d865e0c167429e58431982d604e0966986117119fab09a2e253ebecad073510c31fdc5d119f534dc4ae077db950190031d58ed61b20948549494cd5041ec621d017357e08821c015f7668280b253882805e0c951b0b89a1838ba2d7f9c2d67acb615462a3218d0c3ebc1bfc7619145d1c7d050403013256dcc785d2f259f547b402665a146199af3384a20ba2d7659110251c76665cd3 (by decide +kernel)) (s 136 (k 6 9 36 0x136d6e29d40130f1cfd8dadf536961267ecec8515a382d3f80586fa611058e960ecf2b5c6acc0cf63ad162f338a4217c158af03783f7f0c380a190437313afaef6768607e1ac0e5a918f6836468e2eb9d6394919e04a894844fa0164afd59894830026fa5f3ebd4ee467670b0199cf3a28cec4d919fcfa3205080173479f06228985c82d7798fe05f535448a0ba7f029ad703bed65abfc02dc589b0358e9a10dc2a315504af618b1f982c4c408593896ef2931083596a4d262503723616acd147c82ca49ffdf6eb39987f56e100574515fb2f21154d68314a03d814cec04259cbb1f593ac70923958abe92b766d36c3151f3436760aa3d2cafda46a26ce94ab145a240df0c3e6b31e6ab04fe252d0c8a718d449638e69c2218233c86887b1e5a20a5c5845c3a613 (by decide +kernel)) (s 70 (k 6 9 37 0x65c7c2cbec6c3a0ec94c3078027179289bce5adc6c1611309aa279379647495c523a5b9582805ae3a63e89bc1db430013c944b8d8b18f6a482a1a1cfae2e20533cf0ae05008dc41e36b4c616a93a15345547f3e666bafacdd6b868471215a6608309e24f81454218393404be2023c17a8feecc3d69ac7610c667f4b60e1174239080026f6710835f6faaa9a755d808c0e59e11854bfc6d94a61d290c713cdf21509681808f365d6b5d69b0ba8207815c42426071c9ae4c71254a4393463dd310b0ee80aec75818ff22981c29c41aaa0beafb52e2a0a371c9bc76639da1c05755398cc04dc4dc62a22335b546ca7d4d60f2066aabed6440c615d6f26824e270ba5b0715728957e365a4af24061482471e93dcd50835d228544c028e52d882eb757e00ab75a000ea0024552b94c8a72731b9e5e26e59060835f1d8829914010b15ae531c98988732a358466e7b1fd4be85c26ca2c70cd23d6c11cc7f73ef31b0eae9040113554a5c09b4d3faa5d44b9fa19b742bb32944d8330b38914ae5b18f01200203e1cc8ce43010c43fa2e6c715d133e82bbeb05b0c755348a719e72b5d6000453a29c841aa848e689673a995a298012bb63c2e24d91004308d8d55cc29c2403806e00c695228ea9f9e1ccfafcb0e6f9022d705b (by decide +kernel)) (s 64 (k 6 7 31 0x6add0e6f9098c32b327781450cc01cc7a5f289ec05c1ce2755e076eb530b860400e2c212c25ad6b156f9c5ca898a404cc3e84ba8c625ae0940049b8f4f631702e0681c0b1123dde2666f2c78daeb670635b642f1c42a02315c6e4704b0e507320674d631ffea9709749b91298751cce712a840d375ac767119fd073a2121640a45d30a0248a411c705b (by decide +kernel)) (s 130 (k 6 9 33 0x1c8128626223b0988df4b5fee263fa6d42ec7712b91905d355c11c4c01e00bbe12fd7b9625719847bf97c4226013897463f90b1daca055f515340106638471684b23cc4a7f098800a95452ea6410f148479cb912a3f84700609d83995c3203eda29763ff11693fbc58e8a2a51349588a2fce2c5399f5f8781928736f1cae8b5b6dd4d9f886568e731683f8eb0f392299c42a6546a3c47b8894604b7d734dd22cc1c52b442101607a0763a757e3620c119a52e044265d79339f59b7892305100739e20036761658652000618fa136e05b49b193eb60a555c520c39dd623eff0c5114789604e403784b00f60726ac752e1236293839e8c15eb912ba261b158bb7801aa30b2c77b098c35b255d0c6a62272392d605f50394df68a5a30950412ce7d124d126e3 (by decide +kernel)) (s 86 (k 6 6 22 0x2b6cf11106c20de8abe393271f086e718695ec5231fe1406a6cec4cf6391481cce6816e3eb32198092b87b378e4267d292e362c (by decide +kernel)) (s 74 (k 6 7 30 0x4b498548c11d1c5abac63802e6da94aa82e04782701e76232ca47324954e24ac25a9afc50dce251d70f26c6c1c242583358e26a6cec09a6814f578809beb44dd60a5a31c04b53370a484d9e3e7d5a6a65cec21cdd6b3d4c3e583af1c4fad4d87b8b719d94989bb4ed2ee05c627d5314904b571b85fa9a2241311c21f77abb05567eaeb58ea5d04551cde3b3d262c (by decide +kernel)) (k 6 9 33 0x3123980767378c442e8330571a233036b0d97c03d8f5d2d70d6811c388b893545d211882172f895d3182e4860ae4d5f1739bad3055d690431fdc9e2d8babe5d0c8c7fd7d6984310175310b15c1c55c261568f287c39b81878c7f0004be292d358e4a4d50ae2568b5e805919e4be066ce6f21c13ff1a4ad4d8bb4715c4f97370f2f8c405d136f80b98b0ce9329a1b805f3787ced3482672db4c44be5b2e819b780189815fc018583503901e188559baf93569ab758b62170ba18584422c24d570992cde26df1a8008cc0b251183897894f638c76af02f08f7d80305d15f6980b3a527d637da61d210fea1c40cbe00e8a4b068947044951423c6252a83d3d8c7b52596d2d84c0c3aad6972bc2618e05c12da12982d3d3880b6b21964141094f5cac3c3e57ec2132825437c5141196c7a4100b70c2d3084a55603084bd4f304985fd8dafb3b5905157b01702663fb93ea682729041322906890a9282598feb423869088f9a9b3761e86057d6960024a1098b19ba4a6e144c2a024ac0c7fba52546226b3fce168a3184d4d77aa30908ef48515431d97fba6281014f86f5148e4824a109439a212985e97cac35cb4bb5965c4d09424a0014e62f1a15c26256560e1120b09c4113555dc6f53a7b23616bed95a0aead8ecc0c04a8c3422a82945a6b2dcd3 (by decide +kernel))))))))))) (s 153 (s 78 (s 106 (k 6 9 32 0x7cd8a3e490579333d9838033696c0ec13a6a972052124dba9b3f626bdd63b294c92405cb604e52c0c4ae41198630160b6dde408c5a3676b49187c63da562203266b29826687609d80b72574ba0080024e5866a84cd2122e6d1881d9cbb1ec1da44124a5b0d04c48208d2b095c000438ca0120af134677b01739642f700c1612b2974d1c4d1bdc4dd69364a5b3f8ac3a0ae967a82eb0058b821b8715f0e825b4f7ba7f0d6d0c2531ee4a05d290814fb0694a4ae3586ca7126fba22564000b44aa8c14c78c6d7156b9dae341136be510270275ab4a7b38506d2a22e2b14be8d4e69c6789a5c048b813a97ed5ada7f45652d83563a0076c4e16acc25c481542a16e11b67296574850348492b6cd86a0c74821a922b3e85c016366950b83f86f016a02565ac300b174434ae2089ac0b (by decide +kernel)) (s 122 (k 6 8 30 0x7376366ec1c14014b970b29050063dc56bbadc3cea4fe1081b6cfeb25621709621e55018d5c2840052d2c0bbc4556fa973b2056ebe26d9e1b0982c1a8022a977a7f581cde5da69a6ad01c831ee87652e2f9b6c09dfcb5da398f4660761bfcfebdc6c260129789ad11a3d09b2d10aaf0b3794ce8b5599518d83c3a10e613600ca554da99254a7f3b040958e2d2e93c45bb78c37489b39109a9bb268d5d06f09973755e12205cd0210aa7391368933341046053f4d4e0a400c05d34a4419969d0836d1c99f078d4e0328961204c0c0ed04ea1106b43d09b07201810a563e9cc1cce44074f2c13085004293112ba59a03ef0dc15c4d856a14dee4361066a70421a8376b64204ac716169759b (by decide +kernel)) (s 142 (k 6 7 23 0x116b73c894fccd15193e9a5e4eae0cd7810c5565b467046067165c25282518f268f810527af00a254d78aa511d198737c291c7171401bd394c1d71acf412145786270839e611364ce9052a8e79852e1240e7d20bea8a834538f22274ca5529fc8583be8b935b4ba156d54eca112cb6a6798a31c0488a683842c5268be8179e9fcfa2063816e22703 (by decide +kernel)) (s 146 (k 6 8 32 0x3cb02e51f2b65079f42c064f22add4b8e9b4019dbd46ca38faba09604c5583acf415c6d2d978894c8a726824a0122e0263da07fd1835f54f2062516864fe156459588885b53759a4a10ea1114881869338802698b2b28c5a0165eb2c1d9288af758e9a1a3edd2d79ac7110031d12b6825988341bcc790396d5d0abebe8ecc924431b595aa352e167d09885b53d26592252d259e8aa3c24840056284c9a29690abb159b (by decide +kernel)) (k 6 9 37 0x1d499539d941fe210e000867570211800b9609b0e6fe31ef29f53463dd33c8a7024c441b0a26d3a9326b8b5b7d4d06a78c7b000e4f1294141bc1d9e9247cd1620b73fd7e9008673ea36d41686b4d9401f4b8da9076a5279a34f31e87dc6ea1145385211374cd0019269cf2231fb594828a5230a20f3c2b5b3c22e21060a6d38005386f0860edc49412cea004b08642ea739f945263d49a4e94a708e4263c038ab364ba1b28a411b584219cff2f322183b716d31e4a01b40cd03362b136ef28f45010de2034362304ac3d28879f15ce61934233e98f72cc51407521f48c10c01a02960a2ae1d3c9fc0a759949e585a58b397299988b0bb7badf5a652b1db4ca0860afaaa316a47278366d74d72f95af3695d4fe2e56e9211c8442cbeac9e696a8d1534e0bd558a48a4a517d25971b0db9ba490b5b666c0d63808c512cbf3c21a5ecacde103ec248de060e662ee310565663669315aa421a44dbe9192594d21b08ab3416151079b8b8ea9511d1e963888c7d03999b135e6a9d9492526d38d660e60dc14ca171287f4d7089acc0fca59b369d9de7e8e34bc37079c15104b45bf4fab8d0514c7bc136521b1c20fca96ebeda9646dba9601663c58e34bc9884da89ecde6e589f482692c63c581c4651283660890bc2acc3c8252728060eca565fd062e867216169e252b36661e61511c9ee54a8a2b361136a74c (by decide +kernel)))))) (s 73 (k 6 8 40 0x804a097958ba23d9c2bef71b298a45c4a1ca05e35700a45c63fe8d8839d2b11c52ba57018b418db4627538e6b02e76a69078c05cba40fe8402c44cfa1212d14b8d478585534d5c3990520a46974c215c3525007f073882b8204925733c0d26bdad0038d8b4a6552f34b97842b91c0a9609606ca116b12935d78f323351f388006847a0656704d8d94c3265c02589b16e6a5320613a8dd854da682f16b63a78e0c94ce60710a4b4786a63440236989be4b7382e310e699132794c4270230452a91c63fbcdd229c0fa2823886245ce250fd699a0b8c416765b246f50c2abc2305d18ffc49a618af4c9fcde00e81f5a91cb (by decide +kernel)) (s 88 (s 91 (k 6 7 38 0x65f758623960b97431988258130d0301f1569ebcd63a8300402ba5814e442abc40396ac45a14e5e496ea5405a4ca4d7da10cc59a72341392cb54e1e11e921fd35c6b63656523821e524b2ca82ca6407a0de (by decide +kernel)) (s 119 (k 6 4 9 0x124a8f41bd0068e41638 (by decide +kernel)) (s 147 (k 5 6 20 0x7e5688401a3e748035026f2ba6261410a77b28f0df05430e050b3f300011e63ce18093545068f42a0710b (by decide +kernel)) (s 140 (k 6 8 28 0x33361b8f420c39aa305348583599af3412268d696cdd5fa0b461216166af75b8900d844fa971807a93610348e3d0481cc3d02783547fbac02eb36a54d4010348211e63da03803090b22e23163c45b8783704e61b1b376167a681e696cec6c1a9e6138855018f00ba4db444a2e0e6f60066afa5b4107a05309c40159bbaceceafba5af75b60a4d7b3382bacf0f06904204594b2d04d9101c827310b2a6ea42cb (by decide +kernel)) (k 6 9 34 0x9b4570fe1bc0b8038e0dc29c1bbd8041c214baf74916ea9c3409e8d0a70def26e1551f484af7010061aa3407c434aff2236cf58ee255ea9d740402e934c3844c0372d7998a09073a0fa69e96108d56e9ebad71868fba55041ccc9d57b28442229d14a96e3168d2b0259dbd976b6bac711308a4aba20d6b41362e11c55c189285750f4413710b329ae54e21246f4031a4031a5a64b88634b89b92c9ae2329b54b260208779cec02cb58ed20d0514e02aa730370739ad680389687085d081a3d283f75aaf416d31f598598444b8de9da2020a9fe6974d36a08bddb849da0e092d019f95575c80b0dc9221e7c2a60eafc458ad060063085983aac711201a3b7628af2e21503925f169b6c0334086228a02cd4f229c25869241bc04f47ca511153c8684782731ee26842f2b0b081a46983b168fe32c58548af21bd1b78a68c570073536494e6606e9fc4183b6069af21675254130990d650ecb0a6ab72b68b4d5996980a8011b4c2a72d693160d056e86935acca6820c7e56d20b08ad3a6368b8949ad6c1988596c1a9b855a41ab8b029800966931b713c8d58f014489b40e06853155e9fc4c6147f22113434a0d9bb0b6b3400c26d9d8d6584410b9840a7040cba8da23426da317014f36aaf0d10800309a9b070e6b3d59aa367359c471e437bd400d16837808d3b1b0761eaccb4c26d794f349c09136a5dd41aa1dd6ca51e82165961ce512814b879a7b235c6822292e2383034c23e64ae1157925a4d4c3899de0169e183e385a40ca99b3 (by decide +kernel)))))) (k 6 9 34 0x2a6041205bd16e35941451e9b463fa57699a52c0256129a3fa54b8d82cda3a109663fed01f2d5d34f47a4857bec92a5de6ebdce2f283681d82745701d5c7d332e8a5894d256a9f7b7d6514e3ea0201262255706f2933027652cf4d6d0abda6a72b63901b3e8c4b604e59ba39aa3dd0d394924069d007aa81fa6b42ca9abe0707b4a72d03b0c6327f3a8e97cba353896368c7fc199b1b4ba1902700652cf9a1c2567b6a70f14a02564623c55d4fae69924d8e2e8a4fd2a472f4c01a3075ee329a0870c0876aa43e31e0a3107f6f0072d79289a09b61299853c725ee7a213acd5eeca1f084012c2da0aefa72aa4a24532a79a5b49b45724a461b5791a538f9b4749604e72f71905d69e6524aa8a42a126af004413985c23de5e0e238014a2412d5404dc441ad8039498935dab9506f30d4c2c5a7001e9f5873 (by decide +kernel))))) (s 88 (s 168 (k 6 9 38 0xd921c40180670cd18c2b9cb933aed579c4fe5ce2ebdd77b29ac8e45191823c97af818d14652464f6292df533495db520466471e8e4d8f779aa4fe01825864a4d27104714d34592d6ee4aad23727f7138017f56bdaec6c9fdf535c129b5c16ee3b5d8c65249c8a4bcd4b8d93447af9f5c04b6ba9e261af4dbeacd1348f4f3321a7044d6932b481c49504463d08f7b0a8731f20b7d002e692a71b04a7b915aee50a2a4a0b30feef003504605e264880b423dc45c6e4701f31e8ad60d6d7d09533c260b6852e9ffe3e1abfd75b4925848693b9fb3b1d00c232156216b890e111ef6133d252ea9d253cc36a308f493801e3af6a82416a462c868c6c20ec64a42e2d353e88f05ed58e11ef6266463e011cf23322f82dc929088e96a15c7d00901fa9764474b5710dee273fbafe888e08e2200fa329e492471009c60bdcc5a4f4f7e529d52187919864fc803202ef25106f82d1c63fdeee6ac718ca4f094b7513284472382e710c008afe88f52e42c5965ce6c690c609252e360108e02494c4966d67eadd026849c44ce0967b2cbd611314b8240dca4365f2e805a4414f342316831a5847f529711283392e70b20bf25ae48417febacd759c624cb1a3e328d24941ae839a4786afb5c006b058441246f157c55a020b094924151971b788499cfaf098570dd5da1b1f55e266d40c2220072696b1d94bbd75abb4129349ac9a9fd14c58f3 (by decide +kernel)) (s 173 (k 6 8 32 0x3f2c464edf133edc4d3fb8205b63c90505b899432929e5968b418dc10dc42ae8cf12bd854e26534924b2c592364a0710c230cb1e769e033a0bec505d4c2d6f8373b33768d2230a8146523518c525004005a3e709d2c54c5d7f8587cd21118afdfa7175b6a9d94a0dc2bff7faeb080ab1d65aaf18d26948e264ac2c8c9291885cd6b45cd5e9a207c922606605060e5f0a999aeb750587c1e66cf1393abb54e21b36787c3a920fc338395480aa384229b4c791313606b8d5d8d82c320215b8c6ca9c4cea11d84ecf7d91bd3577a4196d1555736730a6cd151d11725c5a3057075ae82302433a1427481033a2b3aa5d25198a79581bd9ce266442cb0a7eaea2385f3f840a9e2e0a293 (by decide +kernel)) (s 178 (k 6 9 38 0x11e16238234804d084930460d2c839c360b2d382149d1ae0858f9f62d003ac16c96934f656bfd94920b389fcb2ebf7779683b638b4040812569781cd4409c0198f6a753a699daeb5c6b5d5da4887906a0859818ca48db4c0b303755c64a43e97576a9cc7b09bcd26c3f8270061aaed24d241111978029a107668cc4e76a9c4787f52eaedc4cac656bb49242cd3c4366a49232162cb0a66963f0821823093c0488bb5d5faaf54eabecd23180082492a7100ae22d0701905da6ea26dd6d82ff47268995daaf111d98b352206b21ab55c060c60bc019a934b05b86f6933f5fe8e31fe9769eb6d6b8488f712a74d10b2dc9fa4f9759e95f90ba8978d388e31fc6fb57b1282d352c252dd243202e9a19c1390f1fce12b06d02adf5aeb1c44745592dba1547388e0c230999b389b7c11ce7aa470633b0570b0e8c788a0dee15c724d26a0beb4142e6136886c7063452b36d31605f5c233b7865c44c30c23905f63fe265afa064d2eb5660fc1c0a311f1498c76f3b94d20d2380586f08e22d2c4430e4d6da7b2b5d62aaa5a908cdafa87c8afcd8eca54e21a4000752ed05c18dfcb3dc2d3e80b5f242324854622ab96dab31f3598b0a8141c5cbd0481c31207310d2460d288018fbe76c1d7dacf1109b2f2286b58a471b9e017b780191bd66ca0ce10c09889b5c454f4899265e749b809a6b81663c54ba9fde5341a749e56bad749124b2da9fa4994136ad7d4831c45c92597578891584c3324056b80375045527f131c0d69309b1b037d6b148c58f3 (by decide +kernel)) (s 183 (s 158 (k 6 9 40 0xe6cd7221b00a727cba6207663c9424d41535c867e4662eabd418c3d09b19702bb71005f1b322d700b4dd4ca41690ce41ad524e1c424c22e2f08f670074f2cf414d16b2f65676581bd56bb16ab8cc1bc1dbe8818e1604813a69a5e347b4454ceef6b089245348860cbf9a2b84304ea64fe824a4a5d313030d00e2587189b586524a0a96b045705bb1a44a0c8c7fa6566b6c1d84a29c973a29292ae971f268497c0e636fa20835a9b8e26bc556c92e0aede00660a3c70b0dcda090674b20be54157fae75b6b3cb4600864b4acd25c444d21f269a9a2b53eae91824be6d654c96f149051334ac00f4c905031d9a048e4f5844e5aaaedccca3322a4b48280a42326bc0d8f903207311944fad48c5fa58f58eabd94d2091b20b5065a67144402003915c6404cc0634d231691465e13bc911b30801b9e9a9d949e3267994a9d47b0981aff5eeb3c038cb8a2a4fef2b06da3c318c08eafc54708c923532b566ca3927997b1700ea177b0894d9ba57278dc26c45e939175acb (by decide +kernel)) (k 6 9 37 0x383684ad402390c934c7d07f29b401d32404947134a4b3d75889825ba0bf340a03388cfd6635c1328901188d45388319032e4f035b6d672de141b58c4c5cb53c1a924a63c7ce0b26d7a053eaa7113893f8c196ecf96483934e5ce8ab033822ff3b45cb6fb1e34dc4ab4c7505a4a030620de34c061340cda02ec25d027710078b05c726e22b9da47bc829f402488c5a0c623e5088f84c5af25a518c4f6006a3c801c47b28e410c378de8a791d293696b04067823c2590f1476f41bc8a71063a525aec88c45712d36e2c5af6c754e82223e291c1d2d4fed9749d3365aa0cea661ec16b9c7d4903f2aad1708f35006f2bb626bbc44c0a4b3c45241beff5b6faa5cc5a4b1d53a086f00e61ac525e5d45c4a026522d7d4904b00edae6bb6876fe00e9aec78060e2e607ec273fbbad9405ba9aeb5b6b3c62e93c222e2d3152e8a52353ea6a47a7acb (by decide +kernel))) (s 163 (s 119 (k 6 5 23 0xbb554181f80758c4d67999598d86384706731ed6be82934801c34c0badd4abce083167c (by decide +kernel)) (s 146 (k 6 7 23 0xa9e993092c16931a4078b99c6094aa8e0ae0cc239e587cb11294415d15e5176fb0790400cbea7ff4ccd9894074b400c9802e6a8e4167189c7cc44563aa7411d4fef4f627635c63022c0de0ae74e1802e364168e5b1c885daf749b1ee726297112288f2d1700a68e4aafa62e26cb246cd9ea9c442e411101310de01d35778293fbd3d75b28e4fa2182de6497d0b3 (by decide +kernel)) (k 6 9 38 0x85e23b7b8ce3c90a7f7518228b2fb5a8ceaa004784869c4f4f221784e73a4706095c412aac730733106fc9d7f8a718a5d8442f2b416df6852d003ac9691118c505839403f12e8e32c9de2462e60859124dcad75867416aeb5cb5d432928ad163835cd7779683b64692304e2ca5fde788003f4d70e7b24472d755e16230999063df92060b8c4ebc76e13ea4562a7cb01cba0d69b70745480e2d1d6e4c0bba4478818e024d25aec2ff96e031288189af1d5ad224787f4d3a4ed76125a0299ac7cd36a60632e5ea63d3c6a1a2d6524613b3dbed1a0161b91c12c179972b4f0f8cc5ab1b492096726d653882046cd3aa7634630660bc0c8e5b00f0fea9c47ae92ce2491069005a6ab0dcc2050d07269d8e43a22f974f60ec1b557b593c30d5e42398f8a0e497c5a3029eaa31a8318294000fe1cd24f44bc68e9c4722691eba06605c9992052e813b016e05c85e907894156bac74d54e9e111d1560b4483380b4105348ec2192d313c2666ccf39cf2466d5a6a5fca76807733c702e6d11b9b244fe7230b105facc7c5a0a032683c1ae0b72245a91a431a6b8ac563d7fb4976e9208e2522b42d26138402300711180fd34478852e124daedf480269f11c7574cd86ad0a8b77b0382b88172aa73941e530c2d3d78af82382f7823c2c8e0c68a730468e3181c7b505b1db20011e15deca61031ccca602aaac276bd5e4f1c08ef194d1c40f200683fbf835b1701160b711c613002feb (by decide +kernel)))) (s 90 (k 6 7 23 0x18aab4394cd2d84003b4060ef8959bbac4482c099331c2278c1f5866ff653495ff224f34f2d6001ca43645197257b99959dd3937a155dabc441af4f62e8215d154b9c8c54c74b55d03f0263e741b2b5d674cb0130739ce66cad75a098ae7750f977b49fed0aea9e28060e1f3095f843019d4c36710f6dd06600dec62033c839b381df42f06f7d6d4652463 (by decide +kernel)) (k 6 9 48 0x41acc967d38f1346128736b36be68766e0dfe48236366e1a10c54cc815426f778892b98c40bcaacc21fad660e6de0068a32d879eb4c34a86c1600e181b864e4c2c498981ace33839841b6b6adf2cc3135a5c0830e602cdcc3c52240cdb50378d5d8e0bec3629c8a0c81c4a9ae1ec82faed63fed7e4dce2fb204b5c2282415c19a4b48c87323bc5a4ac034665d553995c60234abb76359b40c02c25d661da948ca2417c4bc9b40c02fac2d8522f305804e4aec14e3e8898edb0019b8940270c7beb489b0ceabfdd6cf9a036ebe814b858a4a6e44357792a49c2ed1cc0fa2934d4a4715c2a715599f6913f1b4156d8f955a66d36b089d9ce459a1c4082fa57863d63132ed4a9af16043233d2605414ec3e2d4e598633915c04ac417c2b42d4832f1b15c62332e92c92f8ab36d0313324764938d20648dda91609b19644f48d4fd748437102969d5f0358e8a527d686b024de35358444c004462d36892d0d9a401982ce625683ef4354cbb1d15e915d2491c03b417dd9b4248ad61b0f815f535a54cf09d8dba62252e92c01c37a53334ac188e456063fd2e727d12fd4d6933086eb7da9757098ccd254e7195a29c9e04a59558c6f66ed326e0c663fd2e8afac05c1249309dd6a9a6c72652eb78c7fd12432a9d7b889958b974d25d6da90d4ecb (by decide +kernel)))))))) (s 90 (k 6 8 30 0x735695554521b28358712c55b2777a8a4aa36b24782a65aac201d9973b0ce221b0f98563b254dce076ae6de42c097e33205aa8079799c121f1495b8a7457ad1bc2380f78ea311186d96dad970b48c4a45380f455de224820acf87b342f2b20b4819c5b433455de56173092368bc8e7e4aa95bcda0a7132c748de6128aa6c3dda1fb458529601ea2e726c0674d0ed35e188241cc33827116a24b2a6a7d49c9b0cb44db01349293c4731379abf531402a584418a700619ccc0dc078abdbd8f193536ae66cd312d8a563064b788a18ffe048481f818263c0c6ae02f984e2406219288af04cdd2609e606bbc447260e36505a15695887c80aa17189e41bd840e6b0aaef112c949012beb (by decide +kernel)) (k 6 9 34 0x1f2a3860aa587a55573e958444a151f085d6acd34319868b2971b1587c2a112304844d607daac523308b0790907e5afe8857681e809a2b94bc4b3880b5066a8276314023ec6f30b8c4662f2882ba581f8277b299e5e8a451951ef728ba61aa288f482c65a482702cf80224afda4163b0a8c4fa461f0d855bed82fd9338c4ecb280ac70c78a8cac1f2eb56ed210da9d7f75b5e6da0b2987cda90d5d6a975f132a018649155d96224d69427786560862007d31253b300961359ab43f81f55552c71f35744dbc8b4960cea27d23008c7880066aeb9a3cec525f01f2d006c4270903e6af54523b2f9e400dc3e2ca6900608cb326806081b871b4788854d0e268060be006aad86fd705bbad63b5821281dad46f0865e04eca6b0f8940eca517c82afa6ae2420060aa7042f8c34da8c1fc414a3824a6e444429d290fd34acda625e70e6095555343130a7292c76b05915b57a1ead046452c0912831b89873 (by decide +kernel))))))) (s 138 (s 96 (s 130 (s 90 (k 6 8 43 0xb531639694788938f41cc4cc03194805f4edf4b666364121096e2504a3908e17cde0274b4171129a185f03b6f09bf55b5636d50ec25743cf4340e2122334947a670989c3ade514b2089b680119009007f4503b09715141116b6fe5aa161421e8a3e4915f60a26091297cf63f343d249745adc8e9ba5983de880df1a3c0494818775ab82b2631d32097a182b8b41fc099297caade45248a7ca1cc05b800ebdb2401d54fc226e4c356f0ba9602602cedeab051408201c036a41ead4114ce355deb1cb4c14f4788094b1c6f99ac01d97944f655ee209f82412d64427d717108096f1ab2a89eb (by decide +kernel)) (k 6 9 31 0xc93078fca2738846e0caa4012f670bed7c327644883032abc4b9099a119e5ececf12d06355083192ab7ae404d0ec444c8ac02487bad579c853883107a096f6226f9cc7a6704b68e09e59598de1ece20c6ca5a272395cfa62eeda6c0ae203e91751c660def6533bbce4527d62b7697c6bf4358ef67103b79193efd142af226079618ba5834ba9180e88cf284aafb14c7ac874a4a2b6355e63a1168de38a0255c41ba7335468a6a1015c4014a318130df141e3932868bca21bddc525579553fce510f60012466f5d76df381cbe9842d060968aafc3198f130497415a538830c696396c20659d0c2e825f12eb164ee4265d5d043063d779c849f49c6acd247985d7b3b8a4d024f5c8d8e56e3641608a310a7512282b88f4da31ea031bd8139c6b5d1e4281a5407da03371118c78864db3d4785841180372b3ac589542a0951609a1f1206c228693acbc89a04b17007651f12abe1be47281457c09c84411c125372105644638d4d5b96a2b2beb0131871343d66302 (by decide +kernel))) (s 90 (k 6 9 35 0xe7738a2ef7534012eb80938a080c562101207079b2c0441009412f801f9d9eaa3212e07a4d3108f7b10ba928f7040c239f5d66cec44c2183a42d00e4c23e73f6363e311f884d14129ec31eb599245a0e60edc7ce4b03f5f7a1a1b2361e80848a35296c598dacc6c3e0503108844cc86e6e566b38b4b112b32110899c4020328efcba12253a6d30e9792c31b1edd38786a9874d4a7d460a7a556eb5882426c949609610d4c038d61208400e6a41e57fb44304e06ec59db335c6ea7b2a3713788504b2c340414b581e85b97839ad859d2e411e8941fc39b396c967b02703762d2c4ca1ba810b924b67b017557a9e21ccd5d7f403110431d00625ffee3753831190520180732e8c9f590dfae22d55253470a66039d34c7e711ab41884dab426fa2982487f5088e4a8c74b5f4e9aa2f1021f0474407f311c977abb115062d499cdd7ca4a8cc5240cf1300269ac406e7c8e6f6555b04b7d6a372f547874ca5a12ce288d6b96b289f9e93084b42be9ec02c3cb4251594b60d09248e00189a05621d178b4abefb0561080128a38eb48f1cd7e5558f04931694e1bc25bf9358d012a98962770f1d733f8e007d28c06352d8b55e23a2d1d20302d147579820e44ce8f5ad52b34841c875444b728e422749011349410c318b8dc62552c9b16a4deb (by decide +kernel)) (s 95 (k 6 8 32 0xd2547bec300f27d40e0dcb0e88b17cfab1d64003f9e9695bfe251213434114e1a3108e35be02efa920882fe6b37e10d321b38013160de8c89010828c135c28b1393582383386b94eb187023d95afb1b38f2065906a8908548acf9d00dadcbe3d5c67e38a226dfcfa0ce6ab2505658e222014b61658f67c60341340f1f1c70a226c94be3f22bc4b11afcec44563f308e0e8058466a0f0e601e6abcc2545f41211108ab22b08f796c26b2a433 (by decide +kernel)) (s 120 (k 6 8 31 0x5ba238070cdb164f03650118824317cf63e729c031997c4e2d6b3c9ec86111f33ab6eb9047052c7097b328e9c35e1388888b5e57c72ea710570e207845c602216908a9915e47cc787423a16866fa13605cd5c0a74b0e86f6308a98c3c82386b72556c78d6c0f1691685ea1adb05ce3abe28fe396e4701481d2f010c6a7cefb18bacd36470f251017230f95c69b4009fcfa02e7bd0fd677c3521b1ed1a4c782ac7a4921d894bec45a98e9692cfac2c3515959e428256016580405d8f88824398c9bc02c4435e4a282516881f1c59e461e4c6f5e161e3b3d964d8b (by decide +kernel)) (s 145 (k 6 9 34 0x4a70010b8dc20ca400f44a31e27c3d77acf51eda133470325511613562b63c44123a2d0d7ea4552b8a369241fd9c0bcc18f2052fa305283169441bc23b780399982b807a2904e6285238b1454a8c12a3bd645a728f224d6cf213388c4e7d4d682665794cc639816a80b1d0882567ab32b16984228031a16d5ed21108f5f03b4de5b8434509470484da87c48c70c0004e074607a336c266bed22101730ca4902768c0631ccea179d8942a31e4024b409c8c03d8422e060b9fc8db1424c79f9a44600e02b82750dcb4614c27326657abadbf844ca0bc6357571c05389694bb19f42a5302701eaa7d70ccf320282338f419c64aa1ada31ee0f9bdda7acf290735532768ec6d8b9c097d0675b0474568360d3ab05e31ee1914a6357843a5ac5412b1084cd5d7c323a46939d9ed1959f3 (by decide +kernel)) (s 92 (l0 0 (by decide +kernel)) (s 140 (k 6 9 34 0x34dcfd93b07916e123308f212c71134f696d2112722804ed661366140e8a08841499b0e806a9028a258004ac5118e96ab3490404666531f405268d2cb519b63107301e1220003b400bd9422d2d9d9690482cad0a283960951bc1282493f8631a63fb6d012f25515824c9b549218fcb4753606ca546b9d5d87894ca26cc78d530e9851456f5e168522c2cc3a82c8a0a919c74fd06348ae40662f297e443a0a6084c12c14583a2d329a9f479cbc94411c01b96a700493f819c0c4e616e5a0e601c9ccbd7588a2be9eb1c34ac59b5419c2ba87051403883b3d7c09b0ad04c41a482bb7937fd6c2e68c6f6006caf443334e520858848a3a6268c12420c034883c3a7acaec37d480a02f46f796d029c300060205e5198eabada4c802185f1efc6d5c5afa227906a49dde2859c392a08b28352472e17e9b841b2b828582d0399eb886a449349e13 (by decide +kernel)) (k 6 9 40 0x692067161d053f2a8732882b258a285bcda14b3985ce9aa9945743996b44e86752eabd5c6e235401d8d621d1692c12c44c8a2b431eb216d027f3635dec01780f55e63d64ae3306752ea3c451475a068dcce356094e302c5215b4ba7f01676693031d18f2a22138a4e4ad127f18b2240e972359630239841bd8db6078db44d132c72728a2beaf6d7ff16a337904fa6d28f39604a08efaf535710f85afb0f22b431e7a10662f098ad818faf3171894aa5df6e00426cc360231695409c1f8fbb29738603279296238465b6ef5461bca5f5e885bec4416114d57339fcd084c1142618ceaab94876fe6b28252afb941bc4402026827d2abeaecdc3caddac220aa1446af63959e29d1c4618affcd6b4bda8411c420470f99bacf090882b45025babb1f311199d18c4d82c9b1f4cbe4509166f833a6fd004315b8ea8823aab7af2b52664a701018ac0a5052a226c94aa09118020e81f9a3eaa6df0c982b83984717168078a83f827213635461e1d18e06340809b883b65348351502b84d9286411c0184f878a718d1f55354a2894026f106759589556f4c3 (by decide +kernel))))))))) (s 99 (s 73 (s 92 (k 6 6 26 0x6488e82fd66a8c6c1fd64ac3e0150c053bd97346f7116e5a106cbce8475905ea6f045462ba5e66d5174825e6abc6c821a01e0259e3ad140b85b81f294166ae4605255614 (by decide +kernel)) (s 84 (k 6 6 23 0x5af749bcd6097109603cac00399d8547e0677b9e4fcbfd718598c561010e410eb93562565dce6da2c2a293c8633e71100911373ad756ed66f128f8540a1cc804b61332 (by decide +kernel)) (k 6 9 31 0x15638a447039d058ace24167e604a02c21d52e54cac9b14f2f65d471782b8831902f02603d234690420c3780b3d300d232628f004c3ebfb22c6209caaa5546e473c8200647bdcc3884b994068aa34de00e02cb8d7e76acc4412605a6131bed10430664bc0b5f58605d4cd0a3c0105713012995da83b37844d5d5da9b37626bcd6588874a200422b28608a16e1fc4cdf9a2cbd6c2c1cd30a8fc526886709bed8c82563f340ae0fc634a8486f1912b110c50bc52d939baaf6904097d3686409d0bec8a55e7e1900b4a82ca595e12ab21a604707e00cc228b4a25b2ebebdf6acd05810b882f5ed5a0e6b65100b006c154d59e4bc4a41bcdc1ec1a0823c456781728c6c14d5c06f790318e44e60657895891a544904b097900ee6091a8185380b31b81ab7753455e695a601a3ad195d4ecf5825aabb75a186b0e846175cc0ed6e51e5cc5e190998da98fcd06374011d9eb04b58cd3a3799422a9e04b6201a74d023c7916ea25d357c4122004932a30b309d966555d2e55f804975ab8ec18d6435a388e5f5854e0fc4a64d1205c4180f450b9e4642054c202bfdc4a11c36643447772035c4d1c2b91c1204ea66a43286631d41c2c68107f14e02de37e79612e75f00e3a7e5702710d46aa510470196c03ca4cd86325c0642a1712b3b3050b4b1a256daec235f7b8478cec54d0fcc160b831807729500779412c607e09172a9fa88e6106a25335004aac125c7e10304784b9894a380100720f887cdcb (by decide +kernel)))) (s 78 (s 100 (k 6 7 30 0x2a4007ee6252e96ca225490cf838d825dc2a72526e16e62590d1d05324aad8a54ceb70a6e755ed2670574ed9a45330b9ea6e380600e01fb07d2686068178b833b99d015a0cda5f0430762399c09a935759b1680e1219cc2f31363489712f07301661d44a7d340340bdb465bb481e575e424ab30f59730988388c65424940276c8daa5d53 (by decide +kernel)) (k 6 9 35 0x123798748a055d1d55e2a5a0b380d1e99c725fe1bd27b0200330801324b760ebbcac2a630d81780f4fe0ad07c1252e2a1c00998dd1c2c17236b718817879420be6cce3f3410b23208428a6240ac527d4ba5e6a8ce5210dc00c40bddde282abb752098b4393f24ada6dfe660fe104416780261130a9791411d658cba20c047cd0fcaa20c18f7688002868435f68ad1042dc41abb0b3235963a253aa1e307d382c2fdeee2cd2d7dacb5900ce18c66e8101f928060e2ba52dabc22ed07d4148086298fcc0b4de550a9e2031611037248a371a41afb630e8c110e8acc8c2c2a400a6ab0505e4204a6f0b9c5afa190185d70b62cd20c3f82f28c182e527515305ba8820256c58419bd505aa80492512a3ecb709818b8a59ec01b56dc9a70e52eb69a38ab3e4c27550f24ac58637abc791300b45b85e494da6f083133c30e17370de220dddc2ab4c6c82a605397d2d758790dfcad71d2059a1398bb969a1bd314216f4ee71520b066c35322aa9e06848eb4f397c0c8063a3faf8e5ea874c3c4078c2e62f2a8cc20d05b0cf5416264002ec78eaecdd95858fc267554681e4f182c0fed4885082f9c45c32532eb0b108ecc09756baf90900053040131608dcde3579d90b3e6437a940025b61b3d7c146416e810475571a423d100de6e000ac253304b9740cb66f2a86c1aa67f20ad300b2c01b8e829c9a502e1ca930cd002293483c82d8574d5cd372d5798a4b4028021012c000046a43e0b5760ae639617978e3 (by decide +kernel))) (s 92 (k 6 7 21 0x1172848cc9ae3410245cf23177087902c1df8c116ff005b378541f8c814664d76a11ca3125a5218c6b4035da18820ec22833ad20494817db031684184d59b33b3f2d3518d853949d9411cb (by decide +kernel)) (s 84 (k 6 9 34 0x28d30867193eb833c8bc1cdecde3908961809a0c18c5522987414b5e594560b1a9c99f2a6e16b3d5da08bcf618d8cac7a4b18659923d1ab0b59eaedac22155d2c95974bc962579b441365e4b04302eb2abc454c8666d31ab08885d0d18de2a985acf566565d1ca580bb89953f38c1a521301335693f863820c0a952809a867067665abcdc2c2a052801c066d31684508a02de5e133215abc600cb3de0a92b4189606f6e8a703e7a6d04b08e00cbdeb3fa4d2dc1f99b940042b8d698d9242550544ce99d36800927f30985396b3698fcb1c18717ab740019e0a849a128c4b2c982f4de133a94c2ac2c235789263f00a425301209c05919601dcb332f2d9d4de010e6f1c22805b08b77f1d9bd1e6bd04b01e6af0865cd38500d259f9aae65e452205e5d0c2d60503 (by decide +kernel)) (s 86 (k 6 9 40 0x2a7f8038985388f0febe4b04306ede02602cc3b9855cbbc44c6010590c1a582ceff14b2a790ad1fd44fe00d578bc88bb96786f53218209361bb8d5952c19290d3f9c316ecd0b959a0b61047971091299c3220ceb12c55c29c044a5102f4d1e9fca6750cb09c43a6d0491dd000e6aece4dbad0c567918b8750d3cab8032a14eee585e02f7299e432b004f1d53ba2d62b0580acf509a1914694491a4a100069e4127b3f321b92c0182b8cc5e5d16b866508989c9d2d1008ccba4b04707e01e4648be495f514982d2a20dd505bb8a1d854be7104817637123823c6100fc87bb9cb607e05c03966a52e83186f6701f2d654505494450cea6252003a8ae269912f3a8678c2e6472e9d34c809b2b11d4a5aae7e361914efa15100910cc7abab8784cba0def0b782db3c5432017389923cbf823c1536b9fcde20f2da2d0631916f4ad48c3499b4520b3c8491c23cb794ee8210115756a97301b369db42f2974ac0ac6a15799c1685700b0dc15e260ce58018d8197c60dcee70ae35654f236192997388bf880f982953882495e40f5702ab094543a15d15a91418dcb (by decide +kernel)) (s 90 (s 70 (k 6 8 30 0xe5a4784b06e0abe25f4ba86a636614708339e04a106de6b2d618d9c5609b003a6d0674840244ad18f888e8c77b6f924b604e82fe3883b583a70edf710095c0481e0b210b96cf1c4ea533782fda27f3786732d49618e848143404aa35856c72f8570b70e640cb467026062f3381b817577b173abf57682c55740fc0f84847003a0de0275256a086436d93fb0705201aae16ef0058073252d5d6a902103a5b328131d684067c15c2dc3994b (by decide +kernel)) (s 119 (k 6 7 22 0x50dda490183f81f02e7e4b30e741fbaf4065d44230744779a4b25a2dc39867701a40cb7f9bc01c4df76eb465f512b2199cdc238063e8230cc23d7595ad3130183929c418c00ba21e2d19c74ba2d06f6d1290f8acc9cb (by decide +kernel)) (k 6 9 33 0x107778c2c68f0cc8a05e42561110814747482cb5d41ac24b176f06608e42b4db4507c0a00e5e2f8bae05ba58b5659598402906586717566b2ae2b00751cc5967e293736995a2dc6610b18a5c4a5104b06641813240ac4903360d82ab306f7b08e6305072ee6990b77d81f90bc20128c86f11e963aa38419471572e96b367af8c80b866eb209d984dc2dcbc0cd8068e8736f0a6930ca8e94b2ed768266546a044c24a112b0ea0b4b0c6bc4195d8de617198945a30d2c356c7aeb902320f3de057417170c1f080fe0dd7cfe7130a8601cd146216ede111580465a8ed5f847b79c43229696361951c3328baba300a5aec99ed6e473697400c33a2beb6415c6606e020fea255705cb9c8cace220020febe510c6a7d7d8491c178434e8cc5e0feba07e33b71065609a05c0ec74447cf60d210287f613a9d488eb696c751e566b6613a9d9d46f60c6ecf5719383b0814a04fbecda2f07301321aed02c65c5ec8af8c4259612d915b9789d2c74a3ab388a555d419181105572e8b5c3299ccda208ea8d9c55c2e61d0675101775635c402c0c44a29e58b5d4b2c26e783107f31c09cc3a3308f500ddc41ad2c6cb250001d7d73b495c09da0c8356c01d47fd1d83aaf11e5a021fc1b819d3337752e8ea12748585397d343b606b2c24eca8c841a09d4cb23a82c0b60b572f8a4ac2650d2924955e4b0c795b9331bafb075c656457138491e8cb4497462ec6132710de25d166b9764e4d2b (by decide +kernel)))) (s 74 (k 6 6 22 0x18d2241212ca2bc0d0e8241cc0b9c9e8a42a502419d6110e98c8a01830b99745a3a19ce7a83105b365a4c08f2e635596b0c448a5262d0f4c26ac (by decide +kernel)) (k 6 9 43 0x836086402ce4c8d6950ec10c034943cbb9a52d294a04b008a09208059f999c68980463508ab405ec023884349fc01357970e16f8ae45068bcfce704329696c8d77acb43348157d940d1b8d580b00554d06a56a68261656bed5d80a860e65d72dc4d73acb0d0fe0291c04b7f1cbbb0998b31fb5fb99755185841a40962a3b280902b3a303348854de6163029e98009c819db63d7d4d7182a484180357cb70f5a6d0059e9043a253937354823d18801bcfd5c24d4da5b1361e3a29128e82759602066d1c4390268a001887442f23356634a416d69cb46f705016082250cb39b81868f874c5c29306817b683f83700eaaf9c3202e11ecc24a4b1f3ccba5e3924010696cb26282ce59d2d18d09c6326c5904c958068dc626d2582581b8908676646c2da4f2618385cc6670b3c759c824b046b32882382711d88c674e20d0b1abebf2b95365f0594c0a01d0c321a1a35e04224100b70d5d6bacf61670170a687e2b839a89ec119db18bc25babb37666c6d7cabd0ca1e43f89bf8b4d00065b118c4895598a699056082315736924ba08f2ba7a0e60cd9cdce1eabc0436112d60a1a41a65f9931f06aca9a142558605d2630a839941900bced692af21cdc0699c6bf4b69088e4dcb5a62ebec4d99b076004c20685bbc96c6ae09434e5ec68e0e828aa8ca4dc34d53c7033e0e2128da9410decfe397e4246aca8b494a00ac34a8d2d35fa5ac3252872765894689423cb88b82182f58d68c356613 (by decide +kernel))))))))) (s 129 (s 97 (k 6 8 40 0xa4e98e0139382c1ccfcc23e053b0cb42909606814986d015240e63d096d24839857066ccea6c1147c9ac8d8c61e16a25611028e97496756e336f0c14415c0780b51006ebeb955f530113619decfa42011c87c0a9025952c14cd09193d80f81700682fd91f18b451e72015002489602643a7d259ec7ac2879b53d3368e611d65c29050580a6bf9c5d7e1456060afadca53001288482b909da6ea5f1e987840fd63dd8d7b86b1987b0823959d654865b8ba20dbcd71ab814b0db410c0c94577ba94103d0a72f326b128b3801beab941e82426deccac0847451902583b37e70a44abc0f8e200d5c3a0de32213721cd1bd058cb2bc456e5cd3 (by decide +kernel)) (s 84 (k 6 8 38 0x109cfd69a0bb82590f367000cd7a50c9441006c10b22873096de4ffd3847acfb0d57828a8275a74d905f42580f3d3f33b0d0d059fc01d0cccae77045fa8e11e3e605d0100ae409c14e7e101600c6595b077515854214a8886890a8c0800242b813297d1e81d80b113cdc9cce06e04274d60c60d5b32b62ec2d5782b83f0c08e04ce7b5652d37d14ba8ac2a1144c5c829ba787f3935f676abc24b6190277f1cf321a9142c98593847a2b9a7799840359a922872ead19197be051676b7d61949598d9142c1a0a826d2d95461863690a483468294fa243041046e3d0634d3ea20e3 (by decide +kernel)) (s 90 (k 6 9 36 0x16a5dfc6d228dc12076b07c622a05d1c3a5126ad33b007019abc23d44960b7778ecec416b3cfcc1da7708549461f4d501c54496393a5d87909059eb46a962b8f4a047b880f09da2161623d7c018239d7987e7d482cd59920849f188140cce3515553b229128414555c6bde9410676bcc242401c095da4b238fc062f02869e95ff4212adb67848890cc00b8d9fb255e9896484bc72764567892e19795bcdbdc7c7e15706e0aec232600ba6f31699b68c6c6373082b84b00e1a3e053f1eae99ca5d83a85c6620043afc2397f96484846161c9f8e1b558fad31b08f0aee4cd0de9fc00c9f9c2e81782710eaf2938a72d93a5879647cbcd57847213f1eb0251978570c82590fa5d05a7f66193b426d44a210d844186f5b1e984d7d3d9c38ab8bc32016f1d8dfa136b2c21f86c86592b1827365b1c6cb2193d0185386f192bf70036e9ecad64723d7b187856155b0857e7e40fa47311a4d86f016f3b1750d8ac61eb403573382383703e01d55af149a2e76e1f422410920b150540f0a5fd6a193c33b66ec3d05b00264a090fe10d634e83fa86e7bf1878b213656057d25944c4651273d59f4625130f12c7ad720caa093f9f588ea3adfa5f1ef6af0901d699111845085a7d673b6d01207ce4c7d83938248a72d598a53837357d0634177e7d58e5a55701476b57ac73127f60c3d679297c7bc46d1aba8646366af711eb2195b30901860126e2d06f28e4605a2953308f0129450268864e356acca21bb73904ac6242595f054486401d4158f590ca10631a0a40098a80c10556e3 (by decide +kernel)) (s 81 (k 6 7 36 0x4509c8cc1cc4a5bf6ca452ec15c3215fd7a127f5a6163f228f9ca467696c2d7185865f4f48c0fd0ceaf6920b324c803a5379ae756622194167e4d0902f016e0f5abacf0d3e99802099c128e02e4601087814b4499230c7432ff9b4411c13bf8a5e8607182d961a00eb205472088c81a43282cf41fac382afaa00596e (by decide +kernel)) (k 6 9 43 0x52db4c9cce315b6baafcd7f7048b418c17a26cfe3a0e618c01b1359eea2102bd8acd5d99b0f51ede31ecce1dca024247ac8f05af7328d11f0710ad61411847422b300e6b2ee74562568473e77b90b985b928f50594aabcca376600ced9cc2fe0162a222b1686402416ee555ee8182cca20ae0ddbc01cd57dac984901f00825d3d5667e6d3b8cb79ad759615c1faab31a0b0de2c466f8338c823bf8ca241a4001d86f1625737566ae04e9a0bcdc8249008ac18c3cce7958682de2c5130c46b1048178270160204af0732330be8164629714e4f2b0f5b2c918570675e6220900b65f1403c587e6cc55324d5868ab1c9a3d1501c9e2448095c02c039d9c882d5591d0bab79abc1bda915c348a324576163ab98342f65fa9bc709aed68f06a29e8b96c15c13acae7586e1fc726043282c4384e96c7d85af75ce7e3d2d00915fc3282dc39943808241872d4293d552c3c3c647e788e58f53e416c22958e22dd55e0517b8c906cd096f182c7147048f5c2cc324d4123813ab82423c63abc8483998f0121fc339c8650597920c0dec43f6d2cfd3d9bb1f5c6b1c256c30bcb9d94e07cc1c6482c41609c4372f472b04123308f04e1bc6412decb7fb2e4e9fd8c4655e4342cbe0b0155e31f5c2a389052b0f004822160b649fc848ad0c4cafa2dcbc4a416e3359a28c987f00847424feb20a41141a613f347852dea56f75ce8a82c63450c9643d297dfccf53ef8c1a4e2300728660110a808e3191aaf4882c5b94ad8d5c5556a4c0e3 (by decide +kernel)))))) (s 119 (l0 0 (by decide +kernel)) (s 90 (k 6 9 38 0x3b6d8020c6c28e5b188bc1cc13b82de1454c0cf714b88aaba9d2c16b89f9f17828491109752c0cdd4d593f2580354e0029a02cf5c118557b3d294a9a82353d70f134cea1f0e8c8058c63930c0c93555b91f2c0c9358018c40fd3b6e81f9f94c10018894d7c0c174dc96016220675593bfd647cd60115723b57e257b20804e3793ff448f2d0835104307ef601601d97bd508210eabd395af36b389387495f56585354ce05702a6c93792c10c0073097332f5a0a4a823832d4b5667370586e012b8c43a6703f3b3d914156ca23d048736f1f8200acf1120254710b8093e99402f32f23b5f6bac3392a80928b4de0165ab50cd65ef3086bfa81502a8636f3837338abece601611040053988d494ce6246840de4e7b1889e2b80ef01757178b4b2384afa07e8a8a4b087cb7474e2468f2b52f89b170b77ae31f289699c70acea3610f529db4ae4177e01607a491cf059cea4af0b4aae06e6c7d07f0c6a2488a7530023d2d857a11686431fd2d6646708e03df554f08a313e8309b11eba0865dafc91e248218ce1dd09dc5e89f8212839aabaa691ab090595b0b6edae82b25909676532c1f0ea2894627e0266afadc285a41fad8e128a6225712db3f188b3ab40bc2b58b3e01ea35a10e58a6d75a61a8a400caa2d1d7d1819da45cb5fa3aeeb55a6828245186e0934971bb2ce4ea59076acd8480c289e99c1cd66560c680c26a080980b2875fa11fc6a128195b84558e7094c2e8645accb4512b8c8474fc4074d063d34c3a9205353f128c200615621cbea76053 (by decide +kernel)) (s 87 (k 6 9 53 0x8d626d09b2f168218fbf66a99ca20bd8574398576f00335e8cf575ceabd42d86402c95c3a864cc221d3bbb70280b88fc1cf77160550027ace98ab997950720c6041869e918042aa9a6410d145a0fe02c038fbe5fdce28e9b8c50454c2412abb0d6353c5e98e485ae4d37199fc52cea06093615229f9d45c49a547219301271316530e9cb9485331a3195985d7d869fd5788874c46425b7f84adb58e220b1794c5a09602dd41567aaf1d1938be5ef5bad1a2f309b81d8199c327b01729f61aaf393f8740207d9da670c900fbf0d9954540a48d42044851419189c9058951a423901880731970e27a30ceb0d98c3a7e47048eb1c1211e12dc4e0ac904cbe28f563ebac8128a09e426dc5f2b1b25590c94bc8498a0a22a451d006640e0ba9c61348fa379577fad75468a723f1e80867708cd15d332944aebcb08680caa51170835f3433380d773ad77730a356e3d0e92a8781a473ea520f8d94c4e15009ecea9194e3d0cce15c52c477f20b75962ae0167266388a108cebdea020e14529bed73999518582476212c9e820c935e5d514ae4114fd04da441672caf0863 (by decide +kernel)) (s 84 (k 6 8 45 0xd528d9042c660068a3a0a90a5b44a665282f0108e3e51ef2315103b7b073fa4d6da9b335d63a0aa8c4442a1e2ca4517d10713aed5cce0c6c500960cde12974128a006e2ed78c67bfb8ac1180a905b4faf2ce233c2cc1e90340b3738bab1f825dc16202a415566006a519c2d87ca63f2420fe6a4d71b1b2bf390288f502a02e988ce26746042285e8bec73908bc80ba805085adcb95e1804bf6a326ac19387b0c2033f89d081b0d721f240ae6aa2f23d4d603a5104b8b95229caabab (by decide +kernel)) (s 81 (k 6 8 33 0x8638850d33ee7545313f0fbd5e457e75501cd0cf4905a16cb58e8a7e330b904e4ee61229820824faabdcc8e5574e2559e3a327852cb314ea82d20c797f27374826c1ba54eaca8a0909d5418416311cf02ed314002960f25e5f209dde4a15a1505b8bd86629fb9e5e4fadc729c5c3c6094bbc441fd5785940174721854723f26baa0b15016793142b83f83361a05d61a4ace3b33f616c15c721862faaaf4163c973e946b5cfe (by decide +kernel)) (k 6 9 32 0x3af0827540754220dc4c4cf4cbfaa0010e8e0f9b90ea800d4a323917844fcc4d858e8837938163b3aacb854750896c73e8c2200218ca857aa5c403ce11ca050c2a9982578d208bc15bb4925d03365f7592bb19d86be96ca281618a8c41cd8fc1f7d033510b2488327631e94cda182a608e38cd40f552388cae3d3eb0de8660bc7c02df6d862a31368058c7e753b3866a9fa65209173a9875058c1f0a8bb6c854c10c71d2e8ac56e502ee2ae03e4074b3eb3152c5ce82d3fbc5b144ebdc091ebc012b9c52c1c80fa04eba5a1901728f2b02b82f316b5ea986e0aee114e220c09b26f33f805988cc01d14f282613d0c81381700c08951c65be40c294584469a38bc87a20be0082427971493aa082b578078af46e634b61642516b208589c5a404024444378812c417c1a10601dde2a656015d05b9fce394bd173eb5aa5ca5b0d3a82cc485bc40a20c7c3a2afefa115d5140242f55ce1cddcbed57a2aa311058e43a82ce5bd0912db7ce567aaf3d15f519993f8ea0b2d14ae745311c89598cbd73f44442b3f09adac31502a0231ab8430f805c2c167a602514025117327eaec34da6150ebaa09e460d5449094f494b601e72f087cd198d1fd9cee5895adcbc31d411d0c60e56504ecb3160fcea6bad3fb03119894be390b299b4ae15108c25995dc82c04d5c046c5d016fa710882c8195058af25a7585ac340ce00ae6d118f409e8162a66209c5e0b772c29605f5b8e0aab (by decide +kernel)))))))))) (s 120 (s 86 (s 88 (k 6 8 27 0x47c012c3731680d0de3ac12460431ec0ad3257902d51bc8e11e10c21d854849ca0f4be794525187a9ae21cce4f15ab57666923625610282e6039aab85f259a5e769af6071e89b02b84a50634a02d92ced75ad30d38afda43611012d705b69a64749c7aaa46208a9a8cc8e66e71396c8aead2aaf004e0f9953d4df03be978e2c7c716e58f7a540c5f1aaa92aa3664de52dce1a01d2129455571b9a4026bd8c237692382801fcce11722d20cdc55db521d8337b03bd001c1ebc66b4b87f2388cae0c610c1982f71611d2f8630a1a39370c5aed223926968c3d35708e793eb (by decide +kernel)) (k 6 9 35 0x44d321ad8af67f1e8f8752464c42722c064cadc8955cfa018a399ea86960a2fa030c8041a08e07c059e488e8c80017d25025580129b935b1809c9f4c5d280ae033ab61ba1adb0b24ba8a99f3d799acaed63af22e24af21265f24a26818bb75947b2ac7904307300047c32fa426e9e1f4f2015d26a88643b5b894ca9ade053e98bb3d47a99e3aa19a33872359eea54ed278521bcc34f9bd159e42c4034a0eb635a622924a724d05379d7b2b12a8cc426d0103960487221b9a42562af2732a6ab7cdae01c10f49a1ccd78c1e5455c6e5d3efcae40062f14130109b873683786b173138a9c449535a42a82dd56c796a32f40161af18de481694be4030491abe9b4be69642eb08aa45af4be2adf07300e9af235d6da5a4ac2faaaae33168338992ccac382901e5c4f5b1f59faaa08f1b4765cea60134867626c530c9f454f5342118a0cb3a203b6db3b0815011470a6084e6842a76ba1b23596d24952e4a6a00b5f5806746599440fdbc02d97a81e094d0a80786a7029fa02ec28e310637d6b44cdd2459198b15d1d8783b1d191525491918f705b13ea7752b0ccba5b0815381f0a969e9475663 (by decide +kernel))) (s 90 (s 78 (k 6 9 41 0x193dbcd71ad357eacd8c82113cd4908a1361013982805d35e411dbc26e85dc99d676bed249460b283c45f0c1ad02b142b8a9c4134b8932b4fa10c4a0de46618bf4c66a6d0d9bb1b626b005b035517885a4305c0fc1b8d975b4989f5af86b428c4907262109ae7418602590717d198bc0bc84ba1b069c533493fa19933223ac6f349255d48862b28f207e7659a645463020e8a2ebe9c253f02b2888d6df65a137a8c05a4221bcd37335a6a8d0444ac0212ce4ec375329294616d63cc398ec62175f4d791587accce401a4bacf9bac37b18141c01f47a0969dbec665d2c70d5706f68c11453c005011e935a5785a4b3ea28865615dfe170c9bc9aa1c581ac829e8a3a84474412b480313c5d13672fa6cb0377b0033920d8b35d0d89acf69297630abab430f0bc49b65a4c4d8cc2c832b1042530827d1070833a1bc259d367b48444001d4939690def154ea5a012560b0a3a8cfce541a44a9198d720043c6005d14ae3d34626acd15c32ac0c6024064f66f3921404bc20606f5469182295c823304b4d7b1928d46309611c220ae978741441290700195f5b1705b (by decide +kernel)) (s 88 (k 6 9 38 0x163d6a6608ebdda1b17626a5d8c4226c05ac3730092f01359ee40a7e0244a28f4be03249d5d6662d8d7d968631b08b502572f8e49be9884651c0dd94616915da64969db443213acc6cb0e43e3f388181cdd64b00137293cc2dc0ca0f40ece4d284b665e98ba1a83253032e974f3d728f804242ba295401c245e1337e5961c3da13bc010b77a72b646c6d89b1824421d07049abcecfc0064f65300a0b68dc6aed57ad9a2e821bc58821db834a861357b19b864de0ae360a86093937e316c7b35d0d8daff631b8447c01cc7e697f22fbbd65828e924040dd37e92974f0477afb18f620e6c910e20cc0c3a073fa518edea3f128f8a284df75acb52e9e1d0966213602c15e384939649c029abacc24dcc5a24662f3d8138569969571b817a1967a6b1ac1b9c05cd5c531e1262d074a74da008a71076b02144d370c9735b85389b04e04d7db0b960e7509aaeb3b65651f4226857b5496732c6861a3e7d09610c03336b2d24c0ecbc1a423ac27afc04740b0064e3568073656bed14214196b912006023e6b07f11656ca1841142bd00c07fd25184025939885159b62c728474634081bc4cb9a09a7ff095e21433addd431a2fb0826316e4cad718894693ea92053 (by decide +kernel)) (s 83 (k 6 9 25 0x4da6563f0e80963de04a28e43a0e3050e04312c7c249c47912d05b49d960a3ad661984c784943891e0096c266757997864442354208a311f9e65f85561c31e20238a0b6d3428a08309682da4dab6db650580e84cb2d47a484500cd94e00266ef59653936e174bc4af24570c1cd882f932a7156821244e62360b08b3d095daaf51ee114413865de48825428f41115322880818d60333935675079f27276924209678ae2d3386535a3a8ac6dafc0e26dae7d038e2458960860fc05899e8560ed0dd7daeb59eacd05809f47a0de26454d675958517391abb13039f5ae72b4f3e93bc52d84cccd61959a4f1b7b8b0bc14c5239244efacb25658cae25e1938f0a5bf243d699ce066afd5da08895864fa9a19c2383879fab09cf13751f88147c9c8d87b034d69158752ccbdc854804886c5bae46c4c7421d538214491f9956aedfa30155863c64d2416fab (by decide +kernel)) (s 166 (l0 0 (by decide +kernel)) (s 148 (k 6 6 30 0x54a812df4c0b80c92072cbd06d17523031d31e22546da02416df31a343cfa8acd4e90266e30c2c4038d482fb59eb2dd43a2a26df59caed92f131079d48a8611596e432 (by decide +kernel)) (k 6 9 34 0x34894d666c0d04ac3e507a7a9d7a906faf2b2a0e013918ff4df62a122dc94b185e46a6680a1a9060a1525390c88692518fd1bc6aecb304ce5208a879f55a6b749008a1f74e08b2f05b034538a1a4d84b31e202007862672cb56050398d86d668be0c65a6e52759049420d625785812c21bf8f5a84a5ad04257009048a7507e094005ad154ec9ab353bca9cf4e2b5d14b5a3c65f0ab12a28a1690731b9a5e652b49eb9ac7680f0049426e4347d66b81ad36b1591561c2001c12825829b17658f37fbe880840c426dc0f3c57c11e1e894caf234f1e80616e628c44a70b0f45104ba1226c9482fb5eeafce36c011892426c219282b94f0a5f68220f412ca1290389e273223ca5050078621f35ab26297a61252e849d5d96d5a94b0c4fe606bfd77b5947a78bc04c404007a31eb5c37923c20c6d65baa0b6e37031b27f012e929e9f5a217a11e2297402610868205e9ac84f10312cb6ae56a5005669275358759c828a12c09365a592cb38a3d04c7803133965e560e017d26dfa5a0282dba438e1025056df0435f6bac19ab3416a9d4ba79e2289b31e7184c45a4b32bcdc319b8c588d5a2d48513480025248338635125814d859eaedae52a6838214431b84cfa43f1702d38106410c4c861125457d42250d0cda7a52522b7935c10f0e1120863652d017d1062eb6c7108830c6ca1005d7b8fa4ac2628ae0acc79bf3 (by decide +kernel))))))) (s 134 (s 74 (k 6 8 49 0x2570a39f7df6ea52e26683163a298f50b12a3f8c82581709fc9f7e805c184a43952ae1169231ab05526bd1e25863b510c230b4bd8c426c1fa4795daa33c1914b45161416b2fbf2f2a288a904049e955be5b84d9699c11df409b794188318a92421adb535deea411f0ebd88cc8d679fb87751152c315dab3250695865a5c403848f1e4f5850d78ad823a82510f5bac45438193f862cf283e4160eedcf5ccd8fab37f0c6a6c6d738680bacf750892ad9a391a535892d258236687f0548314129c038f414e93f5b9775da3dbc222e09691051147a590101707b04a2944318195cc25e05088b94229e9e4462b08311f9e72a6a338b9825a8b382382955cf18f48d4d70b73d027396e3 (by decide +kernel)) (s 78 (k 6 9 25 0x1a9d20278e2e63302f02603d0e50878c17cb601609f02b3b3d526468c04c14c012d6e011c9bd233e08ad89403856e5e1e0d026f1ec02e47f26bf5f014c019b8b0ad825bd855c0626a8c4494d59ed1bd6c9659f947a9a3e0510fac41668f1326b8731781d918a0ad04c02a0047a394520b779bc8dcb04b71f6369fce524b10475f4044e211570a82cc915c637ac39ab28ac6b32d98575a78714a891a8d5386998a347045198e45574f5ec6a4e46c2acc543e070c7d063bb410dfc92e8c3200c04d9799c44a918d5c8fa29643eb11a642e3d08a2026801146609671a09be9cc26c25847076fbe198fe30252209d805a9a25813566a8c159c260948a27af230537a38cd448e831872ec015c4e65602de9236b8daa599ae7586add578f825b09e82b6839c256870418b6d738f815dfe02603cf5f0da2da0c3a5f3d9fcb6ca5854d6b4960ed7220609b0ce09c01a0b5b6b2fae2b2b (by decide +kernel)) (k 6 9 38 0x111a8a0a5ac0c7833235c4a31fdc6c69a5afa8a452935411843f272f84aec6bfd5ba0a29b98faef59eb1d23c83fa88b40472bad479098f073dab9ee30e819240fd05adb1f51e9e117b20b650feb2d2c0e7025615309c8dc9aaa52d52c163289b416721532b07321ebad90a2b52dc18c244da591429c0482310130d70a59682c4144907301e74a88e130805283509011892452ce96bf6d10474901f2d4722b28080414fa7d1f3b3dec7cd01cc079489b4921be96bed058a82f2330e6940da6a5c95998a0feb0c410c179abbbcac8a91037004e2221451d510f81d80b097b24250e7fe814c63231c601f9f9465a94bcac14efe310b7650d39242d6978e1c0d0cd822a0b01238a7a8bed8dd54ff384cfc83bad566321db4ba08f875e28ac657c3b24390e0c7ebd490a1891524b52ae2ba9a91cc3e75baaf08e04b4809717322b85725a744189246ad6ce426da5e282839c1651630cefb02718e468911e962d00b4f06365eb9d63ab30d1d05136021718924b602e11e0c6246b4b0823d34038a943229105bf682e1035c08c46ae16c15c1780b1330b18f1247e6b5e53872deb (by decide +kernel)))) (s 130 (s 104 (k 6 7 34 0xb15658886c5180a9f57dba92c9a3265073d88b6fb5e6ea5060cd538a751088a92c36497928122d0c9ec401c7a220b32bea6b0131d3d4022a1b26818a1d0c8a7f04daa96299f6d18d2cf04cd19a139fc6b658d9827f090f248e8940c2637238046b5ce22a51e923112a4a798c0a9fd9405f5a73 (by decide +kernel)) (s 99 (k 6 7 30 0x34993af1a32e2e606556e36ea1132a82504b026b230ec8da5c1fd44fe6f0993c22a9c34428184a7b1074cf3b2d3961caec9582c9659c62e02dc1d816db0290989abb2560a8d63ccd230bf839d4a10c300e46f506613601e4ee8809697a910dcafd4c2a308e2d61c73e085cfa75032c82c71b639803af800483f857151c7910ba73d4be9d5918e84208218dab02 (by decide +kernel)) (k 6 9 41 0x3a7d7d8f582089471e5071010604f93f7eaca5f6bbc64dcf6296b4e36d9fc04c0780721e6520c091284786f6a4a84969a1299c21d4fa0b14a0922d308d4a0defaf4995e27a834c6310cad3690aa084780b71a2b89b0e619d6c12c1b8277f3780b81301e01c87e9c439ed523a941a1b0c34c65a6ea69147862016a5d59aa1279404ab974b4ce1902f29f57a8f68125104727772611cf21061fc5b54293103300e9e50619d79ad3090906f2771e65ebad4b885031df6b1da49fc045503628c83ca5d406f2161cdf69822304ef85a977874dfeb6d618d92cf61704999afb5e6acd538ca4839804472e3f8cd00c5c870b8d7d76c636362201093d079f51c6b44cf66a3028e94a8af9a128a90be904221071312597c7ac580cddbafb3b670174d684a3a203afab2c3c0af0f406656397af180b8d7830637b20805c423e8f471eb32275beccc8aea7ae211c08f6505600cc9757101e36799aef55e221101257b31ae53228884423292879d6e5ac4c1c55b538a81494447a9fd93b182c22328a75c6c006f38d71eae32a669cd56c1010029c694ac220c0bacbd651e5a4263598db3d0494de10612cb442eb5a6e2d20b07845f5e55c7a0a6294f31a45a020e7e0568ed027a78960826cfcfa9ac8a5ac7c60b004827f2e9796c6bcc7ec71d93 (by decide +kernel)))) (s 136 (k 6 4 10 0x167e824922951410c7910 (by decide +kernel)) (s 106 (s 97 (k 6 6 40 0x2d4833d576c5b7432016904e023718819958f7d03a6d2d84de2b4f5aeaccf4225061e1538ab89460958046752463c0991a3b231d0867e3d55e509474d18198630a4fe1a (by decide +kernel)) (s 84 (k 6 5 17 0x206eb0ab81f1cf2075d416056d25488a7a52 (by decide +kernel)) (k 6 9 44 0xc6d91d2f914f4ba08f2330831361cc378d29cbac4403c0de1a28d6d69ab369150498586a3d419d8f43a6d2af44da6b1d4796823d6727e84dca93573ad351e2246604d5a0d24043a09067056940d06ca9bd5967acb11491d12808a2c9479f981675a1a949e688cad058454de393275a6b0d542a6ad0c7ba652d03c549a46ea3388209e98271c805a2a7031999b56864a60d00e115c04da4f418decf2b5d61ab345090960bc058fb18c1183f89b9add6d61ab3090f30f3000fcfc683ab4c5451579283320aac86237791c03ce4b282e085a1285391b0f506a18437a7f6c6b3cbc05cac424a5153a085864c749e86410cac4ade02e02f29a10556091fd418083423908f89581b8cc5e0ce3204e3aca82411b95b275463e288a02619b9c19d2c12c1981330ef35deb2d8c828a4a9a1042f954d620d2106f5d0d5bd02dd2546924aa220c3fbd9bc35b2494214026d27a6700b40d555bf391aab318fe34e120f957aaa18f4bce491230e828a94cef6904174f42660e1ad18167675bad8cb4d67ac755ed231ef04dc96eb58eb4d67868f98217a984da5971ad359e12b2dd4a9d41878f41a1cdbc0aefb11546d28322415c34ccd61aaf0f128ece0549482cb75013153f92142e78252d823bf80989be8f4844d7ea449c2a70023129241a8451e80facfc4c4dfa844258a8c7b762512da3d24c027507a5b03b3b298340acea06e66bec24e04ddd8543a4a46096d1b9372fd61955c4955b8888c01235fb8f2855e8633129a98f639511c12252c4d10672aec9cc1c4fdcabe8dc8398ac12c721d7b45463 (by decide +kernel)))) (k 6 8 30 0x943b053c09453c954abd35a563091bb9792527f7032452d67067301a86ff489b6c1ddc8890a1ba80205e4e72ae5afa795790bd8943f84b58adc752423b4a084ae0c78e67b0460fa4562ed2a625430f992d2094a3c80588309631a42432089aaa30ce20827d06748fc96815a30c297009714104b58d6d6790a280411c61185543c90c620130dd1d8bb0f586c10c9a5a3e61cfcac992d4a023030acf83f3 (by decide +kernel)))))))) (s 99 (s 128 (s 130 (k 6 8 31 0x8da74179b803987420c62c307368cc4a28ccdd16eda250670156e6e2866013c16c52910f852e2820d2e9b8945ae2fb7c155c04c8f2123306702e001ba87308f04e30941fd9c73dc5b6a8d1ca48d1126d2c1e190a99dadf5a6e6595f017397955794e1a996439ee59945c55c7a54ff2bcf1087993aca69ce768a5c405f275ae3aba4508ba968458e20534e9c792d75466e410deb1ce547b96e76cbd6bac7086204ea9dcf039faad395041c5cc3a0906f04e91dcf78a83196508a7f68515d33d2251e469cc91a58388830cd8e01666c8d75b006eb0c3c627185b40ced22134f5224a27926b80f482c47c8539196bac70b300f2a3692e81365381a480e7dcb26a4 (by decide +kernel)) (s 106 (k 6 9 39 0x553a00eaaef496193d80baafa9c8c1a0511113801343bc1255731241bc25bd801acbb102e5252fc3f75304d310935b874b6294927f55232ca5844d2da3b1f79415a61061411e3aafd53a190416209e6547da54464308840d03f217959576841ad955e0924a26f0176a768cc20d55ea8f914825126bebe3a217538598069a341b75ac8c0f20a18212bc5624a107419c05ab369a850424b252205a1504232782c1a20d1024caf474715bdbebdd94c2b5d59a99bad960f71a73083251155ea9c21400c1c58549dfe596c3d8099a5b23576c23db22cbea4d34220f21522f219d0c203dd08830610d28f1f2835e6123160e5a82d26910de422d208209068acd06d06e19b942b2c902d043132f351e5a1034121132a4275b6aeced89b1f60ebfd79acf55e862109935c685c6662d5a55710ce0bc07a6ba97d7d8bb134330351e1608f26611e1ee84ced79ba85c62abc85c10a96dba4b718626b4d94860066016741b7ca883deca084202e2d27994660b3331d0d01f2a21a6d08f0cea27f04bb2311afb330b1086442ca94ce2b (by decide +kernel)) (s 90 (k 6 9 42 0x11d25e5d3f8843b4086f02e0a69092f38ad9cc18c1fbf87dc99dc6abd25748811e9cca207e0da1c3a5a472d81fa7995a08c62c1014ea255208bcba5b10bb1ab3325243808f5b14953a835910841857049a704e90869174429fd91ac7104a0a52c1750c02b2626b2d41878d4605599f4ba78441caaade9807d3c423ae496b17c511b8a545744180f6b1b39db28cb15b864c03f00e9021907062192d81b90b9e533c3c94d9b07547a5d246369441242a2bac2ba480a74a4d87f256b1b9406743028c34ba800ca78a4e2bb7d2b64815740e1040a404620c612c24de65430054f68f58eabc44610ac9e1767f21101e1145213566ecf2738d2ee46b0d578e8855086b63b30515768290a5eb74d28212507e947378baf2252e9fc6a60dd16e32eeb00c2474b880550481383b396a4e2fb7d24ac2a15bab4d6fabf1f28a4331c6ad20beda5b135be3e3519865ab249c0534214d90db6b3750784099dd41111f24ac9b167b47f04e9145fc225f0851e5a3e010062d8f25f299b88bcd90cd15c6619212c83dedf52505f3c994403f2555295d1d2287980ab2204ec68649511d1d9538890495bc56779a16b86e0066180496c09da7f32df5a6861149511584128d48272aa02ecb (by decide +kernel)) (k 6 9 39 0x59708cbaf2492e8cb5882407c346e01672b164cacf98b81a731c80a16d301594579395d730e8a4c9c540dc95e509eea7472825d043525c8437539fc019dbe368212cc47c3db0456f85b78c46455ac165d2c9ea609ccda5979d88097ad19c17a2b1b6b209880f51037703a08e12d5c842181f29c87955069434a2bd8eca0308f0fe09c05965997ca00c1a5d043717aab35a849d3b35202257515a5614f53a9b3b666d65c6aed3f8784d918f42e310e92c11c25598088048e4a14a97235a6d1438172ea88238abe76ccd2c45bec3e5d27999afb51e04cadf0b6b1e821ac9a918642564ab8f43a3e3164e6e33087725825cc26d958736a65951a575ec20c144a826103033752a3290d6a826c41b3362e303782b9b079940495065535211597838d6e2d5a5b3780389be5769a7f0de20a494251504ec00a5cf9dc51a94a0de10dfc73c3999aeb290c70c2ee2b0f924828829b17192dc74ba576adc2c6292d2ee0114732e88366429a91abb890e47cca58b22031d901c6180183fad94402c05911069862691714b07958066f12bbec84a22a622ab (by decide +kernel))))) (s 88 (s 141 (s 153 (k 6 7 25 0xd9a538049190a6d6ef022e993a9b4f78c605e8270da3e4726985d4604003208e42d5334aa352c5d04e42dad8da9b2760ece4fea0c45258538db04928af5bb293c1a4205e21e41fc13949ae5c990d1064b4b506e63ca9e5841014c6f42d061a2a726e0cb (by decide +kernel)) (s 148 (k 6 7 35 0x692e6d417fa9d99db3360eb9d578440518c161570f6124a9461332706405ef30e83fad9440fd3ff90238c713336a0507655eea781ee6475638f84c5a16566a6787a52a0b874378ab0f0f12af843c05e1635612afcad6196b80a933c70b661168855269891d8e4d1819db0f56e9fc3543890790d20be1cca8a4 (by decide +kernel)) (s 142 (k 5 3 6 0xed0261a57574 (by decide +kernel)) (s 119 (k 5 6 31 0x2379894ba1fd7419c178277f26bdf3035fea0da5acb386aa20720b28831e88cee05baa853843352060660fe92ea70b06836c91898cf13ca6650fe9042cb32 (by decide +kernel)) (s 173 (k 6 6 19 0xc42f50220e086221f94e0070f602e12eb0d7b058e38496544188c81b4477863ceb535c6b4de52440084053 (by decide +kernel)) (k 6 9 36 0x76c8c21510dc9062634dc444bcb08404962cb9e1d42955d670c84b1726905ad8b421b6fb0d41908800b0b9e0c3c98840270b06869756cf1e055a3dd29b44048ab47f6d28b2dd9598a6e0e8184dc82ce0347cdc8b08282661b7c586821e55ed2d73898a043a1789894b2ca48abc5462d8858062c9240a8e89432ea36b9f2060febe7f3a881d754fa6acd5a2165400f90e70135d05e1fd7411d940cd84b4d618c5762a20744a1964c3a1638d32bec2c1cdb5e5d52348ce5440685b83f65ec1093a82db41fc3782700e5dbb445e704312af10a3db938e61b69763248a83840e87f417c68f8b56cc2666e139266d246042665b328c5992edcbd71ad8204330e024b4fad61329a842c2f248296a4821e4b6672c0d048bc9208aa07325625965086085b93826e2bbb53849ac20543fb3951fc5a24fe00e9a6347595e4dcf2f6adc9fc1ba7821c91c21559ca8ff961eb8c3505f060903b7b395684934e01d00f84109301860f21a16eb1b85cc93839099004581a547dd9e584c59a91679710736ad02ed479803b95c96c2afa92036e9ecac2388868b7101a07eeaeeb03079d665ae0bb6af752a752ea0c2586b8903b3d6765403049ace0259c8210613b2161f0e854e9c1011e41d8271974cfd20a1780610e643f8072c704ecbc340c1fd6c9005f820c7d4ea6497a4ea4a483fa4107262210bc4c2dc31b8732b3e00431f81a99d5dc6f21dad52086a4b7090672f2a9abc5d1c9bb30988d92c2088e4fff4f566ca4f0f9602762d8322174c2165853 (by decide +kernel))))))) (s 147 (k 6 8 33 0xe5a3dc599190093289bcfedad1d57ba90422622271360eb6d95406838b505fa9c6cdae014066eda0c1423d34eeb4804435701b05ba8f7a5aa74821d59377269348a4411c975aa73082526d2d104a417fb9a35cb608e01d406984c2b59bb6b99bb0754e808059e41b90b59c594437b9d8eea110d2d38107cca6cd317310429086b27f79611c19649b650b2c86833abf9b41db403e80c2d940a9fa50b29c2520be7582e179003502e5b1469f67a0880feabc38b494da15c1d04b540498db3c4739847a0bf59ba86c3e6d0910700dba9b276d5f0cb2ae69c0d61cd823a315d8f9ac21c3ab45b3c34c263b4a9a1334b979a200e116b3a94b878c40ae2c2f64e0a86442c72d433 (by decide +kernel)) (s 84 (k 6 8 34 0xb1a6401840c1cc3380f305b91837a8fe87b9284863c33c404657dae348c262a65a7ae31b318cc222a74a1cc120400f223c0a2c1a0e701fc60a75b0b71f02f152d080183c9e9e423c21bb21daaf0d311d3792403968383f82f7f28ff2309fae7239e47c1a07e1182449702ddd5d9031c9e26d66e7136060e200dc65adb2763e30a4b3d63b5885c3ca38559b8d8145bad9434521c2a82582f4571a07c85a4340604ef211e02c1da79249db86e0ad8da9b4b66eb8d57b38a42a0212d34c99a8 (by decide +kernel)) (s 119 (k 6 7 34 0x15ddabd24c00f687122d7506e21fcd461781ca9dc398949a0d10402cc5d7fa18b54ad504c219c018bc4a21385b8baff65048bc865069a0b0820e2b2e937d929fc3141a69d487dfea4d85e417eb36b3ab8909d93166c32 (by decide +kernel)) (s 140 (k 6 9 38 0x2727c666f3408f6350019d24342e5f1082bf82c80a3c818bb636906b2c2a5203c113aec84eafb4c64b579cab62d086a03780760eb9d1c23c6431c2b8434365eb8d618f8d42e0766169b082534e16e46acc6c3e080661240d048b41cc9b92dabc3cf2fe00f5abc89b7f36baed9f81957e56325a0ae98b66d05710a9d41a4848b825a69acdaa6e16e91002f08a18039d1ec8b1780860bd340e600290cc15c879b080b2f203aaf0e10a3d9371a0a82f268906e0cdfc422bfa935d68490093a7af7701201e816faaf1b01884222d10ca51e1034c6681ab1dd46262192561324c1652d0f31db9b8ca0696135322248306f10f2be08603c4dd933c1a18c13b45706f1904301e26e44c59d4c3d84b1d0128c31048c445d5a2f5016d30d2a05c66153e58e01e2034b2e1992469b424e8edaea10c520398ce8fe1561bb685eafc642403d0284d0430735f0d2cb9be6e364f219c90cd511c303cde197f1a969857269241cbed5d909de58194d346344b75f63ec5d87aaf75089a4167012404ac044540ab0c34036f755e1acae09107d21416ea0042e5b30be9068a8c34b8617541233a496ea100a9211874be19655bb33a (by decide +kernel)) (k 6 9 47 0x17b9af92983127f200602447b28f61ea0c9595eeb032c34968ec8c25aaf6927f20767e504435c10d20a26951bea4a1ae142b55a14224b29c20ba0621ec7c33e5bb5941c7094a1079411885b928b4f6050b3bfc0b1b4b85386f026abf09ad10db8d5dab311209c28e017a4bca6134cac84c8aa752dc1c5cb7c09c8c4db17370677b00f01586aed598b8745a05eaa12cd4b2d25a109db8734809844cd44d20ae33d09284fa900ac8e60fe6bd8b71e47cd53b4040c0bdec43c696ad2e0c410691c1bdec4278c86112697d905972b4b706e07dbc02c4ca8c02d8d7d66d230daca5031b817043409fda018b404d3441845c913c8ce3c8cb14892e83381f35eedef76538516c3ac76826f2e6416c20116edab08381d0a999114a97faeb5c6a5d63ca088ba838243a9e387db75958ba007218e02afba3c0ad4d91a6bce6486f09605c44de82c616dab3546d61f3b8e244046790d2e8e97c3219757899ad1b3 (by decide +kernel))))))) (s 148 (s 73 (k 6 8 32 0x86a9069230091538476674c562f4888648059a145abe5460ebc80b2fb086266c47cf2aaca92bcc11c4434d7d9fae752eca4306f1f0cb40851e2b8241fd4ce4816195c10340fde2999f8f8638795d0109b99492914208e0936bfda3780bc5d59218a2b800e8040cc20864e524a2a683a31d7b170124263af40a495c0499599792b3704b6ef1b0a9b4acb0638073 (by decide +kernel)) (s 68 (k 6 7 40 0x15a97b06a36688a22eb6227a310178650f16c01ca49494d4f82e07612356cc2ad0c269f5690ad26c31d50178194494ce0860160a730a182e8ab290c1611181bc0f92948e949dcc39057da7f2b105f0a9e58ca6c257a084d2eb09e283149dc024a10662eab (by decide +kernel)) (s 78 (k 6 9 36 0x12e2a80cc6fb0b0c603a4061a1c655adc1c4219d41e1f02a0309a64cfc9a68732a1d02686700a05b37980428ebecabb0b1cb9370ca5416ee31d11151c11321a62f864a3f72d751ec62149039b400b415d4d59aa7506d2110a70d249858d01cca3205e01b84319cb616e61632883073008a3fc9055f67264cdd9b2d2dde4de7b2483fa181bbc7314294fef1c05c0e411c581a1d168640bd05dad22506e2b3ec355e2e073190c42163b08b6a07b176c31d8345423c6133236dcedccc65f611e4cc20c1cda1a40ea760b3b361e984e18e4fb327d86f074541cb6d951c4568083b7c3208e60539e9e4ba5b27be8b8d67879243462cbc888141c1639704df26883c8386348f9b8ba26f949fc846ce36dd6d2d8402f300aadd7d86a2a4b081c512148969d10601c14541c616c52ca32684a1aa9d74f4c279150d9ebe7020172b385a9e910d904160d512c8416eda616c69a42a760e67564ce2b29dc5260f12b30833900d16905c3702e007c100fb1c99fa19e2693c0a426aca8a9ccd6bacf0b0f99c56153b8836b08b420d008687020170a8fe11e4d5a8dd6c67ecdca24803c40bcce2e3430a9e5b514561a4f86cbcd71adb4f1590c9a7a59a6a81545e1497da0bf95d33 (by decide +kernel)) (k 6 8 29 0x629d5a5b1f5be360cec61177242aeb6daaccc2d82ae452105053a2bea45bcca22acd8ecdc02679e2b97439a8804a6211f0ebb854a0b853ba8e8e3a86c82f42f01a660e8628f17c42cfcc213e20b596bad4183702eeaadd0474e26a360fe5394e4a705582859cb610d70d41ba2805f2d8039470cd04ce69953160fd56dac9e401b08bc1cd8e8e4ad2d83ae359e8222a63d2f984d1d4e184d356609f0041d8110d90455222904ba18cb972110d8941fc3994f42e97934f4073 (by decide +kernel))))) (s 45 (l0 0 (by decide +kernel)) (s 137 (l0 0 (by decide +kernel)) (s 73 (k 6 8 26 0xcd4a120fce4700372887905e72e3cdabed08419f8e8a4900920a1078eaf739f8383780f28c7d87a42910e6156a9d1228533dcf92f0825291920b68368495b08080029e24a5092827163ca384d84302acd8566c25b1ab8736840f3904cc72a45c70400ab3080cd84606c167520f2a202438a4d47080079733a6857166f06949c2b342ca080ad49aadc9220aa0704b6815d4802c171c010892e997bab203997429b47b2a0a8ac17008694981c9dee3675f6b846af9173796300febdd918d905b4234a800ee64a806b5f5d6b5d5b8d82c92b2c3979016008417309b81a021c100308b85b4a72d2d8640bdbc00d95a9103164ceab (by decide +kernel)) (s 83 (s 129 (k 6 8 46 0x769c5722b88620fe5a29c13b9bdeedcb5310670fecbd77a0a99543784305e09db44215c0f80f357d1e3f7199bb17626b0d65747caddb40bd4ba18405707682cb4bcd3cb7d69a0ac6a56b4b69c128318c8c376f57ac84d8f2f426d6cde30abd9c15cacc4335701a49059d6aea34b5c6b7d6daaf673b803aa9f406252d9e5c158c34802458aacd6e7ebfd6faaf392bb5900613162356eb58e4a502a20d5c39eb2d355b5a26d73302f6931f5a6b6082ac5d64ddb63b9440e030a840012665b03f50f8251f2a381364a3567c81a66cb6b0025309bcdaa40b59281407367009f1112b71b2d56801bc08ec219c4d82771d4308124be59371acf580019cbd922a84938ce196a46ada9002698f3 (by decide +kernel)) (s 117 (k 6 7 31 0x15fd4ac5066840d7e95961e225737814d1d5995854ee071c5518bb3c2c01ba3b0f5ce2259393a10b4790ba61b357cab831aa8e4d6052cf38a00e46d62b1c304014f242cd854a6196134a8e38a87875b7dba95ca5ce3c947b471592998b1d6b15aed3d97aef1900ba327b186ad0c964be0b001d338cc0fc0b80725195734994d0b82de3e (by decide +kernel)) (k 6 9 39 0x356e968198b8d4b1f48e086ebdd8028ac9692a857273845a212ba2782a95c33b262c72a0a9e7e95bfd04e2383dc58540e200a083e66cacd5453880f1010a51cba437aa013b98e4d9650deaf1032ecfb8cd1ca4d9c26ab605e5215d4bbc3d543dad482092cf591058a208652f4bb075d03984442a2155ef6ac84366aa38b482e12403c2b8a985a50c1194e78a189b343f380cc03c2d07218214b084995ea36d970648094214be8c40bc0b87bd961e41640e11153474961374761ef1e584c576360eb0c4450c40e0adf6acca0b8d4eb3b91ac305eaec21a97410052c2a8dca42725612d1d95da885354b05c29d15d287f4b03b6d129745209cd4e4bc23939cd903328138920cb604e92c298288b669755b6b22a0510786204e21d7768a8355e82b239792b5d84b0dac05ba04e42abc4219d1eef3e10ae754e167902417071c40f202730c89422a9029511d159d915347050f98ae2e2043444f34a0430a8bce5a858f332e93a44b2811c7a2155ea0da595fc58a0c40bd2489d6c84655409cc5275a6a50bfd5783961c9e2e06c332888a89b0dd482c6d1c42c86d10c988440aa52b650ea37579ab70cb70a48c2d755e704144b039a9b3b1961046979672c99520b715fa6c33106f06e04ddb4335579313c837b6839cb00f28c9d03c50cfd3c42d5b9c9603eb265482fe8ec7d7db596faa7413487cae703658ee533 (by decide +kernel)))) (k 6 8 35 0x16b62e818258071f0af4c8f200043cf895d6ee60d252f6f30f9b410c4005d333476b83904210293094b298f36567608c4c238b5d05dc42b1d9466080ac96c751e421fc95647c1125d32f77671714e1e5aea9d054cb27003c58a2ba6605e23d5e1a0ae020e50c1b4521e5ab0f55e1654eb62900702e603607069b4ba0aed1e5248b6ddeda0ae02ba924002c6029c5cee38caca0d790d399c007ef8a26f0f984ee0d206070814959a099b838232672b630929256188a01906689691ba9ac35763e58d20bc95f32eb0929248307507200537cd6eda203f949826eb61027150020a584e4e2b (by decide +kernel))))))))) (s 96 (s 141 (s 154 (k 6 8 26 0x2ed2153888d44613b2d61582c3e6b14957d2a5e51e223e3178a8049993f8098f1a16612980b6cb4fd6e9e7900bc9980f9c6e72480980b0713320206af2ae4fee0b644ac925a56d229e69eb1d34ae31f47828ac16151d6495215792f3780414f26d6c972ed9c20a031799ca0c5d31c7ed07d3c763803d1482dc4d9204e566b6aedac9640c603e713c16151d7aa3f81f550476b05924f272290a828236b64eb3194c2ada3a92700cf36b290416e09eb31a732a32588d583c98c222a2124cb443357c18447a499ca56a1d2599595311e878e0272115248c75d80a19a668f1082fb9307411579033c8cce4d5e72791285560886342703cd643058347c52213 (by decide +kernel)) (s 142 (k 6 6 24 0xfb5c472d86389698295111e76110802043a6d0c887d66200444ce3f3420f126a110a480b6a06110416cea78347c620a886b0d5deafb38623f7da426461a3e533 (by decide +kernel)) (s 148 (k 6 7 30 0x30dbec8425a0ba84decb52e2230ddaea3164401e6021b85137389783984b09778416c09089b8908854e4c83bb463295b9021112a93fa09c4976be5c5e43219e0be758d6b1b6d96a5cc2a83980f416d2d99b0759eea650ea49c3d79178b4be4d77e70c560b0f8a4 (by decide +kernel)) (s 130 (k 6 9 34 0xd9e640b656e9e793694026f24cf92d2b37878e9b244c69060ae02d9e2d2a84d98966d0dac69d98122d03d5c96091eaa8c5c2d73e5871506c896a07a9bf13b3706ac470079452e2a1194c9a5cf453f2f50a0c20815393adcb907cb4c413be9e4c2e74c0232a6ba5ba1b3f65eb8d61ab750610b4c7dce82a1c554c7998ed6990143811c48e5eb2dc594a3c44703434067f07bdaf10d0d1d98112b880bc6180b70e6a0d910a578f4b65130844b9d946159a99244ce21a7269ceab655a06eaa1731b8aeae6571088ae13907903bb54663101f50f931cbda13a0967acb492b7650034f06938b4963910a4bc8240fcd4d4ef3006232d9ea5c6000c67bf2361ea0cec12d24752451a0e29a6346e5e6831d3516b72db31b588644e1d7b00a4637a3d9bb1b56e42a8db1f9431a9882c6bd2d935ecb395b6abc9c22114fedc713f3 (by decide +kernel)) (k 6 9 32 0x1e68f3597daf352e4a113680a408c2aceed00c0944efafb3b5f6a5c208834057c34d2e224010d3c221aaa0d1abb11cbc0d0c72674558b4434de40e804e2622d03770b64f2a89b503a22066c4d619ca6baad9e6be06e2248d398cc51ad5a953576ac298105e6f6110413672a2b2dc300803f3b5be419c2183711132a8b8199594535e18346611eda2a6a43c6afba4c2dcfccbd5b8852bf148a2e81b8433979bb075c6d64fe10d348898fc1144a10013684790bb9d943e154902752e76ccd83ae37f3c9ac9fc4cb4d5d8400a2f63568a8405c73eb76b0f8319eb854705e7f00bb2d9d56d9e1f027156d0fe2101487874a1385b9aa7f24d3e1d1535296f0b81b9452e90d5eab02aed4b70f4129318f99204e9a52e29d22d885e96b9c45d4124e995868685cdcba0de1166408c03988b8d42e4d565bc2bececbe0a8dec7d3faa7355f3398dcf97db3760eb3c453b6f813998378ce95ea9a9792c0fd5cc96d06e01bbc808f423ca59d14d72263d0a75f28366eaa06ebec4d83f1d5bea1e13125204ae18c26213696007a23d40eaf8439e32d6e4b246a4f2b62eb3b0bb1b5f606bed678b73571a8e2160127a393bcd4b9d85405204006224d1a8023809076b506752974f088aa0311d9f9790582a0249218fd7d97ae77905834a08bca49c9b970a24e554f22778242ae0143069cbdc61e1520cac134cf09b8 (by decide +kernel)))))) (s 144 (k 6 9 48 0x2d3a382a07f09b18dd659242132bc8db44026ea6c9d8c96137ee1d5069fc4523cb5b0d2f028686374253d9d5d050465104b6d5069fddc0a55705c9d4d7daaf631b8ccaa1af242da905ba4bd61366a767888e216855f690fc9aeaa3401abf51510333f323626bed699b963b5904b4d0748e0e6121363123d883800597a2e4805cbacbd6b508ca8c3cda0a09412f24028dc20d4459b24b6016b39726a29e5044a7f139df691ab6f9fc04cfcc783501a9b83c8012823125768b7353c823b0452556804d4380a09556420790ae8a8d3c4e09311c863aca0c08cdeb252ac88e98b95b2585a7f110d05489a1a2f2a8831d56dc607c3cda011c423668516788053b2fb48a19100b59ab60985cc20d79d8d8bae753286118cd9a0b72f2c6e17304727792d3c2183b58e42b3d4babf50bec5b979a2ab90d5e69e1305bb41424d102694a8a38d5de84092821bc28901801eabc0bc1d6466153 (by decide +kernel)) (s 147 (s 142 (k 6 5 21 0x634891b6ea7f39710961e69297612070f2506c9c45a0690a0b764 (by decide +kernel)) (k 6 9 60 0x252219ca6bc9241a71a3f81f01068bc5a5d3784dfa0febeced7fac7290834fea3d02c36669a124ef57e86822a82fed3d6c6165465aa2124f193e5b46e2d339ec09c2c71df6b3dd4c6488e11f56a38e42382f03ec64f058e008b4d120aac73ae55c6b3d57932d5455db70bc9a77d892318693f85825b69067169851231c71091eb81ebc0481d88f4012c19b696b38318434d3a9cade25e0e612da4e0909d7f4098c124105e00ce4b44238836451106b0d8c12db57dae3691684934e06504ab6e0eb8d5c1a9e611d5a12410b06b6a8a030463d76989231908a4da11e03da04a89fc5aaefb8c93d4eeb0f326669b1b7babf59ed20b3f8a75e55246508f26282e8240cf23308f2d027293a063dac8d4b88868dc82fa1614748c67985c07c0c5179a8f311e80974dc11da1681790be50e95fa830f049c4f13991208eacf110d056d417ec9eb355e984398472174ee4de45a61e632a9751c0dba7b275fe165f08b2b54a72f1c847009de4be06e9a21705b520d1f9c2d20c04a89781d82711e1bd9c11c218f9851f683eca394d23168179e84b7905f9e1527772606bed67829d4a5c448522c0d238fb7072916828f541f99f359a495a4785705e2ce876b0d3c4e7b4b505f722e42bbad94347e111f349acb03cf96e92970d6d2d48b27b188165007601c5474143482ff96bb489b53865ad9a06d82da00e2a9ada7ace0b3331866076b1d9481404aafd8d45a1ad3432c814124f13be88e1339cec6b4c349de723485a283f0cefb4826ee4c89b6f95d20b5532a4108e057acb8ee92970d6b2c8a048418f9e13 (by decide +kernel))) (s 150 (s 129 (k 6 9 43 0xc9e64b28a08dcfe4d70a0901f232eba98c0a2a9134f42dc4d97999e20a251ab936a0a3058aadaa067624e93021001e685e72efb5e6c9e96203404e56b4d65f9a2503b166975118a10168a4c4d7db598c42b1d226bd460a032f92c1a46482d02804109441e76b4dfca0da38fb597dba835a00aa352e9e480259362f93279cdd2c04c2c546c8134e5a148ce3285e4ef94ce6b118054ba03727f63344861cc8e506efb0f028842a07991a0696b1d51b28552c02a0fb9028254584c420cc5be5c82441828c500055764dac27590230a1c524abe0206a9efd4d65910887730db77a8f6561a027481506f44ed20c1bb467eca5a18bcd5986305e5250d6e3326bfab201497dc74b5389cac3409a9fc255582d92eb298b414e1e7d2919279a77bed052036e8ecfd95aef566d20b187141043494151eee0d1b885c16f144335371792c0cdfcb2fd412db43991d15585878379c85404a289e8649a37083626a8db5d41cc5c39aa33b0f04173d989aa34880419cb62fb81372ae8197418dec524f7a3d6bac30d0730762a02a0db4427f6874dd091cb788c365e652506a292a3d3c02500411c17ab76b65a5b03b02d14d3d09cf13ba2e97955444d88354682526d0d1b8b442e0b684c5fa09b8512d106c6d4d79aef5d69e150137248e4402f081fc2390ba685e00c9dd4789983d30afb633a83c86485e0e642f51a970d2394a340cdbcb2f959da797cc0d7780b0bf8009b395761e5a6a22cd10d3089b0e6bedd5466abd9c30a58d7e760218dfc72c4c3cea5117073106426c5bf3 (by decide +kernel)) (k 6 8 29 0xcc96e1bd6cd0b440046a2e371f845cc9a1d5b682c0f80b68168d1f95f81f113cbd8c90d9904d817b9a11d68150a72508c3a6d268fcc56f3601aacd05baac82ad81fc0185996201eda02eb7411d4820614b33444d9aad31d6124409a62b3c6e54ea0d04044068286905b69b53a44f0286a0472c990ddab60802510d1999ca22735b63ebed61b85920a68e4d8b95ae4042e2674483031ad9bc9ae818bacc41833c559aa711340d1b9418ea78c0737708b2a0b654d2213 (by decide +kernel))) (s 153 (k 6 9 41 0x2abba7b1354646106b217369c312aba05e760013758f423d5ba8aa750626d51b6b452ee7979d64d712ced89919e42496507ec9b1aff5d6da70379e8834f00aa33f139e50781424f53636461e04eafc24379a814b24f1c224734fe70b4fa1e052520652f35deb3ca43a04e03cf7b5368640bce53c3047aa360c55b6ba7f5a6ed3b5fb0819a4a5d3cb2388213623c03b4685d2d1e41506b4d0b43305068f4803cd0dc20d64e73b4054494ca6e4eb34424ba233cae9b837a83f47804710951aaf105a592cf0f1c815a06b65b3db5023813509bc7bf8407278dab76b20ad88ddeb3d441d8835752d4d5db0a38847200c047bd4011edac13fa38855188814f5b28042125a391cb710269f67c8b40cc1782969ac747358248223d64da704288696c4c90f21cd459c8ae35f4f5c002cab63c5844c026e12d2580380aff58ea5dacc631083552784d828847cee31e6c15d042bf52eaa11169882cc898366bf0d0a9eb18419182c0226ee577db1d5990a8316ec62d093f8d48142d9bcee6346c61c459b7c2238344dc076419dce79b66f70d076d02006012aa61715b1ead3772ab2211393c26ca5c15b3d53a381f83b10d0cc6168018782183b41632f88413979bc72f805efacad4480e5d096c89a2423c0780badcc5a3f43a54e4210527e66c16153 (by decide +kernel)) (s 142 (k 6 4 9 0x25a41498904444eedb7371f1c82c426fc (by decide +kernel)) (s 122 (k 6 8 33 0xd9b9fa83295be18d63aaf086254ea8c4594b44280ae6ca0f231e6a159485dc6a450aa7939bfd53a72142a06101678a25e4c463de98012c998c54f8145404c0696cfe31178b419c3cd76f704a0452af15012066790338b6e3ed1e1095a07ab30f368581450553c3609416335b81451144024c7d93e180d00345c627d20f208682c14e91a40256043137e836b9b67f0083b03e4020b70860bc4df7ad3d99aff1f028058de4d3b0cc36a05564ce739786af76320052a8c354d9558927f644444e7cb8db284dc4b88d969b5921681434e7e8141848d9224b80d3881885d6622161f0966842e97857cd05e1a6a27726ee4dcb (by decide +kernel)) (s 94 (k 6 8 43 0xe5b479c82f230483b55ec5004969a7f0d2d0f79e417c2ac65057408cc5e08e10c07a28e4a20833968840066d059bf09bda547f2a9f8e57535e0baa0d13be06bedd4d6480a2ad0a1a3f10493582c36552090b223a04908a79047086fe417fb3449431e76b2d418296ac6d268142dce4e4cf9c9a5d81adf59eea4fec61f184724be2a5b89969b819bd89dd8fb2d8c914bb8a39a96e0667267c1a26f0567b5844342ddb356981f3584414fce4ac98a9d6d296d2489c8194141a71113 (by decide +kernel)) (s 139 (k 6 4 14 0x1346a8be9c3c8b4fa8135e4031c88c (by decide +kernel)) (s 154 (k 6 7 31 0x25d6e330576f26bd1eb17baeb2855a2a349137820a11318740fb68d3d409d0542ff5ee1652ed6583a020a4517341b11db48ceafb94a07463e835e7290bc8c1426f4b429dca5c3f809090836706700e00c3ca0c84259c40c2cc551a0b78caa2f139ed110e8c7678881240190593b91388e88abb050b24983f3 (by decide +kernel)) (s 129 (s 128 (k 6 5 12 0xadbc10f8202704149e82b85a97230b8419ea8909e4612 (by decide +kernel)) (s 90 (k 6 8 32 0x2d3b9db3754ed60f0a809409091cb63636daa0fdd6706a244786f670377f2bbee5a7a58056db49b53c5a814425b8710f7ca82da7742ea482cdbe42b0dc4644ef8d96953979a5ecb6c6cdd81828190369851076a0d59b134835fa606bdd1ca3cb5018507a586e0c60625283452b321632eb5b6360548e25e0f3ea393b6ed1ecdcc45a6335959980307815b1b48dcea5a5a84b7f1393cc6acb51712edb2d59ba9417941879a1e98517137057217054ba440c1e8f02a9751ed6d678688471cba8b4bcaefb93de1b1c213 (by decide +kernel)) (k 6 9 34 0x490b0b4320dfac2a0a507f57666c7c15057f93baed42ed7b93b1f58e02da42b4dabb5365328800805c252114a8da77167dc47879571e9b423c31807416c4d5982bb9e403dcb97af70d28310748d651016615049cdc9f5172e28550d370835f6822082881859d0e1733f868e0680978e541b89420d55df6a2200c65a53873513f9355ba086b79f51c5a0765ac0dac526870a0c10a2a8fbd6818b8db20b935554288c5d7c06bef21cc8ebeb8c399b95585900282fa00640e72341a8e3d3c8d7b956619da1c1874d9e324d305e29fe41fd44317fafb77009cbcaab82fd0d7a3309b0fe11d87b5076a26223033453c979195a314228c5eb2c506a5c838015c91bc5405e5fc04c31aa7790272d11e11ce51c31628f6b62141a0050867262caed9adcebe38d668cab0ca4e5d14447843393ee2ad42cd959883a2183b282a9e67eb7c6c31ad7537ca520884a51c2e2d36fcade29140c65afaf272214424f218ea6b1ef1541e9342761da3cc269182557b8cddfcda80e4b59c9e010913bda69fd8c8281ae5e7b816b1c45283054fefac63162c1aadcc9a8fb8060de82fd96a3de5236905acb1d7f928675e0aea0c14dcb085be58013c83180b232811e82fa1fd4f5687f20adb66ea5c15611d6d41863392d59eea0548b144219c9c0beda4d61b05885c484eeb0f3 (by decide +kernel)))) (k 6 6 18 0x45c8058c803c4231b05b52148682b9da78fcdaa206128f1f883c81831a0b426e49512a2620aefa70f22d0634d72061c88ce5addac1e1d3841e42269cd8b (by decide +kernel))))))))))))) (s 141 (s 87 (s 92 (k 6 6 22 0x19362e83f65f05adf5b68204e2a8663f6c355e001da9743159004205230aac284489f17c1cc1fb782b80f35068bcd23a0128401380715396544a (by decide +kernel)) (k 6 9 47 0x2906cbe0b00f204c16520de03d73f2a31d72cbc5d176d84a3d289fcc419d14d1a3da095b3dabb3765ebcd6fab35d55e3a610400c45e5b00f19fc531493f9450c1ce292c1d09b4900f52efa8687346900e6b64d6d02700e4ee2cc6153573e52e1a1d292abc7c445b8e680e9a6a29c2baaf4e04efa0de161f23984127f1d8641f8a95957b284475e109951b30cc36f9410270266aef56db5904214201a3cdba6f1ab956843e30ea00fcc2889cbc835b6ae2e792481d93be4ec7d81adf5ae2dd67abb0b08ae8a87cca966107f0de6afd4f4020b1add5d679e902909329f9de6d60860c472780fc95828d07e11b49270823b0cb08f994c20b048138a81ca1f1f9b49207609d4bc2a81fac47048245cba6f0ab6a63462396080e529205e2ab21500f1f308f4ea26c3df28cf34c126bd7578e94410685bbb2342ddfce1a022aded5ea9d6c505b86f0ce0bc13a7f11150f8758440a482492ab00634a9098d408e051b9232da41b682b82720d09dc3d64703f277a4e152e567f32a381f9e90801f984f41304f5f8a41fd6c0fc3def34b00f5de10c44261002091f88e428007812625b286635eb319cd3e6104803906e7ed215d4b9c994ba35301b409ce5aedd2b6547ebb112397482322a43f3911eb62537033192d7451791cd628a1cb1aba07a12066f21511c0616ef22f07f5d03f191abd93bcce4f055b09a6d9c5d7b9d81fb2865e2c3d709a401a82c0c720a591c940521f9c8340bd140dcf42bb3740a09cc92259bb1965955434a2aa407a6afe48460c4de4872228b2d77882610a8e4c7c452004060240a7642ac0b (by decide +kernel))) (s 84 (k 6 9 45 0xb7ee060171aaf54e1a5b2455792d22967b05026c03b66e53587c100304973fa7353a098fc2606b8d4c3080abb23a35a01a8fafb2f5538b0db4a3fe96cdd8bb0b60eb9d71adf5314bc8681381920ae12c1fac9d5eca292145209a02810d54d4b42dd14a3dbe12ba0209db4ca66e52cbcc248033b3bad7186924b25313283c9accbd91ac8e1486965d06cb34444c0c34a4bada7277407c236e80fae358e9e2b005935904e100b361b41fc2291c29300124c2ba03e9fda26eb29ac9fc3564a471a481eb44e66c0d7bac35e6aecf5d45b83f396b04608001c6aec7d63868c6147027a614695d304b03f3958e1ac2389a6818fb58e5d2581f80339606b2ce18490cbcbce42ad399511c223d3452f28e252c7b47b4f5be1aa0d95102add5d6fab30d3092151c2032f9364ee30b1c96ac304708f04e3e70cc8a738ba0948afbcc9cf23155ea61d4810838514a89795d03259bc63dc987092366c7579051766e9c75d8587ca0d9966771f4152e00ccb2cac3a40a43184c79137db7dac94ad6e87f0c632700bdc494b6016c20ed47b5769eb143aa6aeecc88b2628697323821abbef4d5ca9c93f3 (by decide +kernel)) (s 117 (k 6 9 35 0x62bd392a90188230612f0098f1630f2e4a83e5966135f030b0a92298e3018f9284ce6cd7009c71e47435bac810a6f12622d258d36a701355b67afe410d6dee4f04d7c0d65bb384b401b862ca8e5e2945a0fef0a5800904ba3cdd6b9d5b86b86114a46072b0cdc6ac061191b2058fabb1f2a922c615ae11708304e72e00801e30514d6f424e356817b7807e3ebbd542e48a9ceccbd6986958e4ca955aa6397472b2d63aaf6b0cbc8c8c7ab10551d94cc0db4ca4ef97acf54e162118151c9e301d6458e76c4d8786b4902d0634d712f266357d1dd42a1d384208ca90e7d908f02cc1eed5f4739106031c16c922fd3222db183eaccf401a6b94daa55665a4ccf26a654560a48b035ce9e211d3b14a398811b8f4fe1920b7aa154162b1ab91188cc5a1add3f8d55567b193cc226cbcaa357220b168cc561d78caf15b8cc71d46d00304e5741788bc998079b22c22b13fbc9d8baf3210a72f093acca9e299bf3 (by decide +kernel)) (k 6 9 32 0xa6826d7d8cb7de4b1d41800f7cad57b5994ced9198ad35483980cda14eaafe027600147b73d5824478d404b21759b1b135e60084aac142c4fed7d71ac355e927f10b7662e563f381a909c0f9eb23576a9cd59cf62911ea100400c0630db7b8c3d4015c9ccd6af4108a02b95aaf0072fa86b857fb1f59ea9d2ccabcd410ac3190353a0b4804f188ecdf9a2c16106aaf54ea3dc03cc8eafa173382383700eaa2d67ec1d7dacf4165292f27f55ea9c6484cf2a01905f7e62eb9d3cc24b2a6a882fd95e6d6414f2eb4fef4f3d0ae4e74ce972d0d6f350625d6015384607a6cda0c20b887d1e76656aed539e96adf6503b4f600ebbd8072f230d6120166008651e2b8bc25fe4051a581b84d90ba9d643544b484c17886704efe24d82fda6d0961a830d40da0ae4e6e4d120fbc58da3577157aa74108c0083ecbd91b135766abed7409dfc7a9157959a53798abe9369e5beda11e19c13a44fed2fe3d35310029397b23556518cdd61982006511c6fcc691bcd5384a497c1ef95b8392c36062abc653c09d5b868670800e5c00db9badb0f2783413a83ee450339c3102f08aaba03e7a4e6a4d0694ecbd798029676224f008f5d481b2f4f4c209cc0b8d53fb65ba38f905949e4da04efe016e0c4d4741fd04c8c4482e6511c3b2008416bb415c0f93be56635e593 (by decide +kernel))))) (s 144 (s 90 (k 6 9 31 0x3adb4c430813136025f013ac788c226c43231b2787cd0b4a02595c016e816d2f56d1e8035b5cc4260986051a964e987340601220dcc2dc3faf984e7381aeb5b6365302721083682dc25bd8f58673b54ed06c9e39166d30d815d594d19c35a4c45a4b1c81789b216d3d0b74e46a09a44da837a148c5b89ca0d04298e470f4da05eb2f08ab8388835f0071d03f7307f2892027214e15eef347f59781f4d294ae15d01f6f00840f1893c062d36b848021bb1b4f6d01713939e3d69ce422d6143c6117208f43541946cd452b051f5ce538dc0afa508299b842755eb032214492bbe04e38a3824de0acd011f2a70f3c3c235e84daf8d90211f47a2f2f9d5a0524231614c2ec121431451c04be8a4d4ec9c2c1009c7d05104b28572c965e076ef20fe30ea6b0790cce315b606217b4c6c525154f54ad37535822d90a950ae5b6c4bf844caec8337419c8447837273465107a670573148aa6e353766fccc856fb576a6593f398a423d2c0fd42df6b242910d0145749603e914c4252616d67b0b9c0103370a6fd2d85a982018c419d21498717b9d1c21a98fc40a59c03d94852404f9394fc52488000e964cc826e96c8d83ae359eabd04fca65f0432121371bb6cf194edc25276471658320ee108f07e07d79c204ed18108d94c20d35a240553c10601ca5d76b27e7d7eac04a3953fb4d42094c7e32d32af42123292d6591801385ac5c00ba900601201df4f1b87aed7e99c09d5464fa1ef3483009412f89c00744229200514663 (by decide +kernel)) (s 87 (k 6 9 51 0x1abf42148e9b41211e1bc19b794b54acadb03efa161f0420db3d4bb19d7b51c55624cacd46727702c9bbada6b1dd45212137ebe92a4240ccd4c059393a9b40b9855c71d7f92f2d94789ba8528212612d31f1e92be901cd6af859800814cfaca8271558819c15aadd0ae07de41cc1781300e6af014a09b4920c60fdbc2a4a10800170e984c42dd54339e9c293eb446d0dd8437a1967a974708f0d631c7d295728995cfe220ccc59d150c9b35c6e6d26aafb4c4dd1215a922548e92c1bc4dac57238f4da11ea206662fc0932f9fc4b6d36309bd90081980bd0547501e228c33a324154f93e3c9ab9d202052007a32b253308c0a9a3878fa420dc7c0cb6026cbd801626bcc3cc601691e0b84dfb894a106cd23cdcb638fe00a5cc4209be5e19a009ac31368b4b601e02c88e929420062339fdd7db625bafb135d6b6d53a7f1168a6270e8cbb895f4c1420f223cf5f012610a884e1758d5c009197433128b37f87c11f47a5309b0509556240201d5b04a2a1d28402363824e4b338773e9041048478998b1abbb37e6136d92c621bc13b783dec700e4e693973262153576183908a4007470236924b9eda63226c09ac9ac9000333d2118656445431d5e (by decide +kernel)) (k 6 9 39 0x1f2747164da3eec54b8d9cca04c06eb68bc0dd4cce6b152e36596d466d82b9e83fb38646aee1e8b90188746607ea1053447899c911290110c604b993780e75a13bf80380b0cb100f2adaba2bcdae16e35918620ce6afa5812b800006bd1334f18aa6311857f8a63924b494a07d6a4357a06e6ae4df472952a238ea6e861442a6ccaaf3384418437b1abd9ec6531ebc79372cb23380195ad324730ce3208e19e3e3a46c07604cca34e4ec7593575ad3d8069f413413710d0766afd5ac5220da61b8c43b50b05381f357dafa80178469001a0160b6006e54dd26bcab9bc0ae44c49e6661e404095e5e1ae6471e6d1140864667ebab4dac2296052052120651d2968098d90cf6592db4feda1d6f1d9e31aba25abe76c2d81b582c3ac1ec8e310e9b45a0661104e42dccc4ac61900cac138cbe594fec22dd74aa6250cc71f6708b731f57eb00b2ad39b8dd0d81aff4d01e844dceb431057220a2a04db6da4420ae0462171984dca8258e828492068ecd0328d3888370a3e0eabd4c82096953f832f482e9bc4ac1d57a7f1f3eaa83452fb255f489cee06d220ae63850f4de20deb3b5f6c64170d4a3004a3c1ba40d0b7116861e60ea66841659f2af332ab6af81123cb3d449fd8c6e11ede591d65724a401d4fccd4480ba69984c1cb0ae3d14312af02d06dfa2e3530cbb8048571fd3f3c91395a13 (by decide +kernel)))) (s 90 (s 147 (k 6 9 42 0x22f4a003509716703b39f67a7f650182587baaaf05706efe4f3465692082213b202d5185d00885e797babf576ca0d5569e21a5cc6a407a500a1fb989418d6b818a0835d37959b0b5d6c271506b6d57879643cb1147d5d01f0df7fac74f07f4fedeb2b5ee0dbb412ba4b1c3d3503eb4de9e82deb2181455bb1b2f415a6bdc24e218b53cd3c2b8aac965a7326fd42215a842259bc00a2c4e74a48f4aed8ce02444a0c540169d860568f6e5c0049080a01f355d3afc24f34bed0910d6a18e2b4cf5deed3d97b035ce21aa1e855a73ea7270f5e6315d96be805943387c821bf9b7e06d2a2e276f84bcd61aaf41650045a81036cf55e224316af8a2bb77190909937726534d8f4a42423a19032978479725c23d9c9fdc0430f14713b742705d4b56564707cc1204362d480a095b09bbb78265d2f0d49100282584e975920b380ace8124285d2f1e9c4f35589d4e276f5d8f874f4a35354672ec984d6217cec3564b9b1d57b8590b8840a5a7102199e60204e665c250939f5e2c012b8dc1fc14c9d0c72a515d746e6d2f96593b1359e8618abf631935315fad2acd578029042d14e4e650510452a71b089798c4f0c8a90691e33f2b64eb6c6c30c048e82b83b06ed3d55cec6417d279ac42086c894f318632b55b91ae75b6d64128b4dad36d120ae4210f1d98af68a47d69507f036300613b2d74f078c4b2c99bf3 (by decide +kernel)) (s 153 (s 129 (s 88 (k 6 9 39 0x6db81da0de86c6cf4c79f18211c99b4cbb2c6156e14b03b52e725961210f0f05057235ee11e36b28428f3001598f8437296b3369079a3a9b801b8fa78489b4b112fc612c922e0324bf5091363204e42c131500afdd965a00ea483e6e51007801c54c33363602312c33ed71d10a97055b6aa12211380c7e7d60a0c9600692e1460cf4e3d0e82420d84d0d8d98ba8298cd2e7b09b0964174cbd24418486b6818c0cfc2751b3ace86afc9cacd5d86b09a168800727734431939317270c50dd998d42596acd24b4141241643733646b5da5146e00b8d049c522d3d5a6d144b52e3604e4209139845ab2ec40d365066a20001784bbfc01c15b0b2c269155960ca1155a6aed64e98e10661a4c209000a57eaa0960bc03968d95dad30d5901724ecc5764b5eb69a8d44af84463d3971acb69185b6eb70641369183f345eecd8a482a51a3e6d00819843221eb3 (by decide +kernel)) (k 6 9 33 0x19a74017c04e8efab8c4d8a80a7957a094878e42141f15ac404c03c2dabacc5b66f8b40bc098283f9e9800c511cc46ac160e9447a611061fc219c9dfec275ddadfde6bbcc01f291b045029d478cf1e62ebdcb42bb1568b5958175e6360f1805eca73c049b1a8c0482bea3b7a5ca409b054bad70f0d8c27884b2eb352447d55e40b4e283ec7f55fe01852cb5ed76a207c546c0a60ece7981ac9e939aa5062e117bad756ea5d8c0a74896920a2fe31f41fbadd4060521183b3acd04859f1f99aa925169b790e00cb0c6c7e5767655e820490a261c02f9e60e6e6819cf57cde3f0f995ae355e821a4084f4924e13304e37885f3b351383c22206db40798c425240e20bda4d9445d33982c690096803a096ba04f188d43cfad27141b62e06a1713b1c3d02f6ab86a7e4fe209ce16e86363b1c9d96d9529a4165b4230007a816309d56cb84d53cf0c45a0ce09c03b4210c9821f5d9d73b0f028c286e0f6ff249740fc0194bddb97a8989bc322e5900f1573936385a5f14b07c9c8d658d80c3e4b1c9ab8cb404e9bd4abb157d7c9923e6d2672b5d6c21f1ab45c3d59ba8847c12c2352c0907330e05cdc713d663 (by decide +kernel))) (k 6 8 27 0x306c140e24e5d6b7d8c126e3a895d216327f5beadcf52c6a6e149072c0daf174239e8898c42afdad255eb4803703756f6970010d043584628350ae72d0053acb1057013520473ebe4a1068b710676371054ed202b26c7d96dcd1372d954bc63dd834c36f2cc53497833a83ec7853cac21b1c9d4f71844128223cec411cb2eb34a505961e3d00c22e14ed0c353b94b3c44c63d2f1084aa36b18210280605a1b1c9f4436d320b2d5386a835491c993ab31b3081814dcbb27039c02bb7814015c23c079b6d96d6004e6e18211058dfe170484785701e767878d9654108c665d4f6af4f318d5f4471c11eea52e2260f144ab75f656bad6fb58dc222023ce4ec215da0be847d7a40030615d2975398b423f3 (by decide +kernel))) (s 150 (s 128 (k 6 9 39 0x6ed060f3ea08882986d30a383984847a57883b0c6a024bcfa5d2d0831672362632faa0c5d4e613cc2b1f4de0245b82f294f18b430c25a59f036d5e136c8e312918612325c6d4ba8320ce4ffd68c7d0574f3a83ca241b9baf7651829ca5218030535c2ab2c14b5c2018059fb4b2947b03f214300083504b2ff64ec7d81aef0f04994ea1139fda10d979dba006adfc8bfd5f9c8086cc4df4614a799961b4abe8d9a7b172d30302ba7965da4098390514097d0575b7e88835d6d61b0c5d01f5f62ab1da48089abb1f606bfd65804f3083683eb5d97afb596d609f4336f18f2aebb1b278618593c47f6204dc0669112c9d167012dc367f46109a7345c7c40099cca60817989ba92319698835ee1e511b2bf29651a82569615cfa78db6db0451571b8b43205efa60014ac5574b82b49b419058d61518115fd1e5d6de5e76eb57ea3c24ce4b2dbf81b2bacb7169f5a872d200c5d53075ce20a24268593392 (by decide +kernel)) (s 148 (k 6 9 34 0x751229227c471c8c8210694d63c63c88c379058eacb690c9686c05a644436631c9aede2da013114596221b1298170a70fefadd7ea8108a58e2c23396e12c21833593e1a4442a2620ced0414be85500c63e74f8429ffc9752dfbd492a3dc2d6ff17626fa670c493137855d4a4b4bfdd422401e5966033b19e27467596ea6b018441e305105aa773c9580a0099cc23e629ae4b308673576b743636eae2cad8ba4be8234630304739f943f85749717d10b529e113a99c60c43e59680bcedb722f3a3b49393444a3d8c5ac488b53421a476b4ab2980765af240520278ba6370adc9bad135332d71728f506de56fc814e07c23473250173d751bca9c3c829262356130cd717944f602e026e0fefadbf439315e90d1cc348b80525c4e7a832cd9a34b82889d4a17819ac9933 (by decide +kernel)) (s 143 (k 6 9 35 0x72f12914e6a72d07d9691eba2dc53b782420c05a83f59bd4d8faeb6b0893c01a008804b0adbb3f9016ea3d8855a030ab316ebfc538374fe6e68c03480432172c722d2c8c58877400e5024b13facb8a00841748a0935f1c7218c64de1d759aa1d198b419ca452fa1e01507c05d69e616d1674084094109b4acf10096d6d4e9cac6c1e17248e9a4a0dc16cf9aa402801b984ef6c2e66c8c3f828ab5766ecad5daa70015ca0196fb08b5947c1009cdd6fabb5a63e692a70561343050010032bf735cf02f38dfe596a9da43e4f1403345be920539c8501286a366290ab2c6cd2309e1f147d6abb1b2b646b7d5daa71b278cc022e0fe9a92dcb75ac426d41f2da4180731ec3e1b478ccb0e4649ae2a0dc16c2a5683e02ff5d6b1d2582b984ccacd3c80dc5a4b02f0cd6a04d25c4c45a0fed103eb523178484b130ae332e9fc05d3788cdd91a7f37248c40bca480b4daeabc9b24fe057ca61545c62096fad20ce52e5a403f136b9d0368031102825acd3d6387904a2580f8d9c24835495be967d0501f08125137a90ce52654632cea6f66d697d3d81adb053122014517052d22adc9a3a32ae80f9aa08740fdbc9512491686409d05de8c7e83a71e48d87cea600ca0dd76b2ca2c9933 (by decide +kernel)) (k 6 9 44 0x64d513584607dedb1b2814e85006553a401085012e610618ce43640104ceaf11652edacda4a0d94230172830126e0309b0c611c1b81356dd215c0ba6fd1abb1f596a5d045461800120613619c13a8ff9b9b84cd0f22c8d53a783f8f80b3c26c33802826e24098cb5a4e74801851c44debb19f57a0857066db653590460f8c5e2990c1f0472826f57a0982172575f58675ab0610261ac7d6baa711278b44787f7f1d659403b413c9fcc0da4b4d658f8004969a8193cd1d538c1363219759dc27250414f15063028c279578cf8222c22d1b34530449e52e04c009b2d3e8d9658397adb54e62b0f4f60f2b203968c8c26a8006ab606e0af3715586abc456494e4dcb5262010646beda404071505e05c055daa74f08030f9d43facb230026cb4fad2283624d2a00e4c99b2d18dd4224820c6c227210802007558ca1bc63525578be4b145852c32c0a0fbd8eabc37b596474221b318c20b612814eb4ef52cb30adc6c5a3ab018ca309683f84b06e04cd5ccb00e4fa72f47657f2a37643a (by decide +kernel))))) (s 156 (k 6 9 35 0xada21000c220cc7b910b432d00cf4a0c249e6b1c08409dceacf31f058c6e9ea725aed60518f15d1cf4e4ca1041a0b60c72fe6ff1abd76ca633689c220f3c5116683f99b2f606badac10813bfd48f0bc62d76e5eb3d5dba953a97111883c904178c3c596fcc9690706c10734298c9fc6c1a23c7c5a1262acc6080a88a9d5bab31106acb72f235902b1120dc5c72b0c3f996b70e8418376f16878542394010504be95cfe01f69e97da7f2e4b77a984114e63d03b3575d9c284cb302f3924b48b43238b1bcaae837758b6e0ae170a70fe0dc17813757ac74eb3696828242472d8bc5c2eabedac9628700cb26e9c7d945a0504b78b575ac3289662b930235a144608378038585a1904b5566c1e61315367d02ecfd91abb3327824a447a7f651896884ad103e04d3fb438ca2d506cf6971883fbc83986715764b2d39dadb3d639698cc6dd575985911242646768911c5e4910bea1f226cf3706ca5d05ac884c36e4eaedf53c0db699893cbad5db431767e56abd24ddb3c40b5459c427ac2236d10d9825f033085ab27f47ca0feb1398a69759ec15baaf6b04969f41431049e152074980a7812827d1b8bc92106b278c42c29f9933 (by decide +kernel)) (s 159 (k 6 9 41 0xbeedaeba6a31f51ae3650d8940c859e72e5ec7d85aff5f6b5d638098281e61337650086c0a2a2660c4e7c90aec7c0f0ab5c8239e45ed70d57ed64012d44c793385ea765ae359eea505982dd2eba061b24863b342580994a2bac2389be8ea1b32a01959e060f3605c74812977850c7c16b8d02a36859d5776b754e0afaf0a0840525e31e7cc942963b1f5feb8c6c6abac3c3e753d611709bd96d2633430bab264549dbcd6db486cc2104e52ec6596e372a000307f5113953a03d297271961d01609b4b18f73f80fe0ed0462026a0d8fb1984022f2bf49756d38a2062177da8965a1ba87c26755c865014bac965aa826eb00941fd5d97b0abbb546ab2f93b39f4e414aaa29e5fed63d133c0c9cc28e87905bb6d963aa2506cab2793437026dee400198f0a6e5718d80c9e3055b59b1f31e3cb8d65b18c2784cf5f64e42d26e8ebfdf4853cc9c213941b0f5ceb0d4782a498ad4e30f60ed1f564eb36b0f9c274396111724fccd2879959e9014e1f8b439da70dca2506c8ae8736daf35661e372794bb37385da4492d0412a6aeac99140aed8e4096c52e1478d844ca5e7f054a705253716831bf9bc63f6b9164a8da13 (by decide +kernel)) (s 168 (k 6 6 31 0x6a0f93b90add53b5815f4bc1e63207863ccad71d6559656bec45d5059c4854c16d1f5a514fe21385b64fd2e2069757d48f014d76a565557d3f3 (by decide +kernel)) (s 165 (k 6 8 37 0x2ce1e5ac24026e73703752a70040b4a0470d793afb5aeca6b0d97414e12828240bc4b23e8dc62091784ddc6b17ac82566abd41b481788bdf680e18095120c3c6c0a172e90b6da6c5e10d24a096a0c04b45c6e39726f659e6005102f2487cec844753910cc52582ab220ae59f79ac36b2870c55e4b03757009858c72600c0a1114fa01e42eaf1373a82d24fce06d86abd9502411e505b8074f7a0c3c20338f96b969cbd91f8e3ab968ad9a00943972aca5d5930f576ea54ed6372c9c251d3f1688991213 (by decide +kernel)) (s 171 (k 6 8 27 0x16bd32704decf2f248d9a1aef56ea3d97829f98fa42a742029c4c12d97ad7302e0f13bd93c6750e6e86325aea716455a9dcc89bbf1c59179231f5aeb3d8c22684f76b8e657ea9cb4a4b24894b09e59009a974e4f58649435aa5c865017875f2e0eadd95b5900cafb6524929783fa8338362adeaec96bba92153abb2b56636384ab25d6528321342eb245f27475aeb3d5f87f11591c1821aad6184aece2b70313bcf10aef0d63ec4d67b19d4e5d43290bc157e769b (by decide +kernel)) (s 87 (k 6 7 18 0x252a0ed67fd707e66eb21374eee4a5702482c9dd79679ab137826e84e93ad5e18293f20b20b2380ac26a0425de3e6737e9ca0788e670eb85ea54e7219592c8ea456f44b5965249643250e1099f1286b09ae28a078da2f08b (by decide +kernel)) (k 6 9 44 0x73566e91c37079c8c61370a415bad7b67a4400a3d0b76f140909bd1ed0dac5238d2b0c83296ab75d506cbd7d979435cb0a59af40ad003ae928e5e8362eb8d6baa76b32a44929169c4d2019c45f19f53175b58fae5b0afbed71ad756e0654e126b1480169c4840bc22e65bf3a98ad59cae6f2a7636c5d83af75ae9aadc6c10e5a1b2f5f6d6506ea71a4245e3f3498426f392a11afb276365a0a513f283137324e747acb3a49b91aef0156eea6b1686f59f47a0752f1f8147cce688ebad44b0d24c2b656eea51e32c608ca41f47a3f2bf05405e2a5c6bd133009dc89d9eb276ddc4d7da48b7452d775349856441a42912813051280794751d05592bf38d2a4e06e0ae0fc09a879fa8361ed4c91a813b480417c7be330b60bbd5b82828610032884dccb29b965a4a0db1b1361eea1d250862397598d8bc2ce8a2fa3107f1811c07bdc6812126ed682d7b5fb49c0aa0201fc09b19df6b2a0dd426f879c1b0e92aabba42f163fa802ea58195a80e0484781f29033482425a8365301e764a9cdb737633093cf197b1759eea59009403e26ee4f59647c3a32909435c26836d4022dd68860a8109018505894272012d14ae3d368478434f3816db49b02d765e0a92a3d6786ba8647ce58e390851149ef65ad393708bf4c6201a92054160280bcb268ba4a0d8c11e289c947be9f8e212b4ab5883993b85487e75045b6ecf5660cbadb068c807052d3728f6e4dc56d4065acb6ce029f86cc99d9089a13 (by decide +kernel))))))))))) (s 84 (s 128 (k 6 8 34 0x55b998808a2c282d7da181922ff586d6607200a4019b339162916849abd46f1b54efaf259f65b0351686b0c22d3f42300967220a5c289eb009ced2cc86770860524e5f6b0dac9000cb3ad552f2b0743e682bb11057a7082a887c03d86ae366831898d25f1e88aff1b0581485cf1abd7690800492c9c24494be7704707a3308f5100f41620844e7395b2762ec0d7bac37d119a410d64628357226891e3883b3d08e0830511536cd3319ac04aa954b447b793cb2d4b83731357d608c0800513b392 (by decide +kernel)) (s 147 (k 6 7 27 0x39b406b5941a0949206853b69e90030aba968436dd2646d6626b8d5d9820b0657988949b4b421c7d59152c7433b21d28748d6d1d3093c2a7af20cdfec3c22790c723a75f141a72ef3abeb49abe132ada00e4dc1373a3266273 (by decide +kernel)) (s 150 (k 6 8 28 0x83bf410c1998fbac6c1cddc80d5d00026c0bafaeb410908fe20b0d41948c5006985cc5bc2fb01a84a8b88e839b78d4fabda2db8fac341168318c9c44db494017d316110601a40b1b55596d7a7918a494944d2065052e63266a04f139b57c208400300d00f233d6191cdc4d799681919b14544f1543fa6a29dcc8c13a86c1abed18e407f40f0160a823502c9580dda75a9a822502f01284650c26eb53a09458c246690d9dc41e492557eb5421b88b705e51356909d2c0ec178527caa0e6b2cc5444a792581d96807433c6ca00b14d86ad16e8610de48219d436a708d09b68e07c1080060eadcb (by decide +kernel)) (s 88 (k 6 9 39 0x1b372b5bea9d8c1a1fd6cfe4f1138984b4f6732f64ebed67a97773088f0e67aa001a90fcad5382b80fe1a5005ed7d689061031e4b428d9a4dabed73ae341111d4830e4db6a50f9dc0ed0584404b879986cc62042e232b8c450ce4182a62211003c60eae15abd9ff520e6e36c0c3490a3c60820ceb3f4350db2d5eb040065f205cbc20c1780fd025e359a1b2835804b076bedafb2b292428202119c38a096c69b97b2b05e1a09ca4d04042846393827ad079217a920c60bc9c9a12ba10c1b889a5e5fca182eb696022a104bafb4767e1a21fca197840023d0cec9cbeb0d7f95524a1a9a4f4902003231cbb16151907dc4338337f1aba801c300d20947c0dac90207321683099ad959e46504a701a48c0d740ac1e4b66d626ca6b042001d5933 (by decide +kernel)) (k 6 9 45 0x12b545e50c60b08a0306a3a02dc611354042c944833411e985c6b0c6cc640c2e64f36afb434e4d082d24007d626ca202dc19d6ae0cc0d75b282c2a2003c8f472fa3da75a1dbb8c30226753738a5fcde50d1a5630b989419d05f2b78faaa096f2bdcd575abb31ec2e31b30bb73a8f78e15412df40ccd5de8f8c3b8a560998b1c982c696e517534f44a5f36b814484e86b9d6cea1116e19c7cb3d63abb65069878e0946ae2b35a94ed4a2d04b06e07d046af0dd2be519c1d9c990d1f5804ac40c268393759e82848187400c44cac3426e75b501060eadd6c404153da5d641b8f9dcc23d342063e1995366557acb9b14da2d13b9116e11cd5ef759eb1d94d6086a1ccd348b9f2a90178230a48b4600368d42505abacf112175b903e679d2ed2f0d3469b443f46e4fac12ac7a1899abf2548f57429de04a88039c6644cdb2e31f6b10008e10f680f23301ac5b4c3d8cba19676a9c2089356c15ce4addb58026c928a206e8e1076d8a4019abc4cd5dc08c1b4b48018d95ac4dac826d20b650d7373adf7714292581d9abb0c99902231c8 (by decide +kernel)))))) (s 97 (l0 0 (by decide +kernel)) (s 127 (l0 0 (by decide +kernel)) (s 147 (k 6 9 37 0x42d8211193f3c0280ef229d74bc19c1b89b9518874fc2e0deb618d1e676c4d6fa0bfa41a7ab229b3fb1834e4f5b44e70cc21f028c68d211f28873153f205a14344e5928821136a7e950343ac4d6fb19042a053d2d3c9b9b4dae469907b9d054d201a0670352e26c218e8b95da89079152e34f28f4fe82d7d90980dba03c8c32131dbb93f39198d7aa2e2c20613620d9c0edbc3acec4c3e5bed252e324302b08441af2ec971696c32397f59674a8994a76714a88c9ecf1e441a18e4e4421f3ebcadd374300481ca4574b0c3d7120f053a94b70d0a72510b0ab7da41a82fe86cfd97a187cc271d57644c816b23e54e3ad1dacb21502869297a1a2f028a8478eb09744e61986689f05b88985b076b2188544479f9b83212e12a03029c994e44554820e6dcd8ce3b3c209f05aa7c9381504fa6177100f2f5645c82d993f006bb643f102a5e9f41502c12dd207d678b02beb8656c1c2064c860079d643015c81a848b82186702603c038c77b6d9601369207d48402180f5eef2f616b1d6505879c416eab3285b200740e03fad759e19d8c22f05dc82fde6f074848f0f864a49101478a272614fc01ccdcbc7c516bb233019dc9b2195d3478c52f9a0fb183415419abe81e7d4916bf4d51cda5d01369c07576d6770b884df8ecc8659a252ba0304406405d2354e3ebcdd4ba551905487e404657086a0a9f56332fc3a0de83faf7acdd7f82b494bb590c10c65dc8a7d1881a5c5041cd29aaca8e3b1ca42dc23 (by decide +kernel)) (s 150 (s 81 (k 6 7 32 0x87c5716824347e0298462d3c0de09c03aab321211d0a860e279a13bf80f8c7b048418c934238685557879645a1d50f12206dc04c16651bcd40482da5b0b693f941858648ce16c0fc138c4109b90df8e5a5282a58658e5b0488f61f20673f20984b034c6893403c09250c99557bf201560582768c453eb5216e (by decide +kernel)) (s 128 (k 6 7 23 0x449d252852a2fa0333831b78c7851535864241cc82a359149b91fc65f4a1029581211ede60772301672a9c4454ca2dd2b5016ee114b16c326f279daec60568ae611a75350e611052ed220a60dc9fdd4e9161de2a8da40a465b622c23afa82a1442801083230a9b955655b53 (by decide +kernel)) (s 78 (k 6 9 38 0x2e6cb2cf42610e9ec09c098f973ae969f4b1a42c603491c0670ad1cc25837086655a78fa6179cea59619d9b66f01c80c0ce866cb7c803a0945f462672a9c86a701575b66e16570680a06902f07a616d4cac36df108c563ab70d1807c03a862e608140ae91c346eb3fb08a3eb34cfe324d6becfd7bad35157ec60b0684acbf909d0d3f90030b76d0c934b436112c355eea630171b5d6acd3fb688c0616e18d9cf61063212d0dc8c52aa16ece10610d358d4840b462c281799b407d75741bd6c10c07bb89dcb72d0371533a6a62991a2b80f2802173e82382f413c7d75b18752cd291545a09621c160512c263d686c222a5f642136ea65d2da14e5a193d813817026c270580397e305871bec6bea8342ddb45a191ab953087c9a9fcc3c52dd02e3a0e62180c1609b6ad66f0a005b1cbd1e235c0690f8b1c5845b8635b1c8c934c5b2f0b1f41bd2085106e2dcd4d0d7bb494b85834c3c056445482c05c01c81112b9cc72d2b041a0b586abdd4c6210e82b2b0552c2da14e925d2d80bbc885f23606aeda4160d4d59150051672a7a34ca690886984d59702a25288a20805811b8237c96cead1d811b6c0ec1b88804360c609d3cca6306b997cd1a45cb2cace9c9c27c26c411823947840e78d32ac8c7d246e5053533afacab7dac00293 (by decide +kernel)) (k 6 8 34 0x25ced84caba9a8216e0fc335c8c7e10ceb5d5db587c6afd44584ca2a682dcc0867340985d12b87c413739cb61373e5ceabc5490d5fa8eb0843ca225180c7f4694a1a11d00fe0fc9df2f0232e64025dae41d00dd6d46ea1d1796c11d93adb68a2617eabad5989b9978cbd00d1b88e5f23d5c94845c02faa5f174dae015109dcd05cd581bc8c2b7010092b28e8560b25011113837940d2cadf617acc745c4103a807b50996be62acdccf039e061b8e4caf3a0fc02df50dcb (by decide +kernel))))) (s 72 (k 6 9 45 0x1b36cec78b1ea428c11411da445404ab68ce18c17aa97c15c2c7ad25a7f06bebb9045290c14783a0907f7b00715596847c407461f9a03340481982f6111e12c47c23120e1832f9e2918e23a2541008e9f9d5c285010d3e9cc2bc6909ac8235ef45a0c6327b20bf547c5cd46c8bab13773038c12fcaed538c6b6b0c74a102159ec00b9505bb26a45da3cb2b4c4dec9898ea89c9c2a3c1d0b6b0e1ecabc0bb3c80b91cdad9548c0de81f25c6d18fee7d090ce83cab2fae310e84dc94f991053f2c74fec10b6f9f864faacc80d91c9e6797230b41fc95c0b9d595ad358eafd5998553d803aafbfd6185844fc128e0330885f668964b4cc4ee696d626acc44a46144e4e02a7375beacd3f9f8a481a48049bc11c33327c8955057471e824f62773290a403a574f66ee1518589dcca00ceb5d0505bbcd4bbb874448c612cbeca44051e289c98532d963226ce240ae814380d1683380b7e113 (by decide +kernel)) (s 136 (l0 0 (by decide +kernel)) (s 153 (k 6 9 33 0x3d5cbe069e0b069658073e0730568c0dc6239550470d208796e3910eb95b87924ee1129103168e132a6e74827502e6d2d96068e31b0ce9fc2cfa3e611486198238b224099e8399c8843e4029ca46e6d385532ffa16613c4d603a76f06268d80a6f34df000738a034620ce02d04a64994c132a44dc28c0d1b8e4dc7d72e870a4bc964adf26d5a69e57eee50b1d6202d39397ae34fe19cf4d5d2bd4d5d86828d6eb58e2205efa5b0c93434e207d01751b94ebecbc3440b807e8b4ddce1f4726c59a991b8259ab933c61791c2d3eab76820a56088c7e304bb984726be22b2db347b193464f1c28bd8f496506b0d59aa71b2882c220aee58223920c025e4fcdd262cf56ea9d4bac9f8c79532aeab44e96b8c2c820dede65ef42583f6909078c481a430a5606738fa522003c23 (by decide +kernel)) (s 162 (k 6 8 32 0x14ac7911d277c3d8446d30de0acfc6c4a401d90ac8a87493728150045b0086935839c20faafc09b2e16c8d98c2a752312949c99414e0ab3a4e68bd206e416fa4ef8cee485226e14e176e90d885d91d1510982da5d3c70c4b2819445d2d815fafb3826df50450812bab082c3606eee483ab5c1445058a8a509d22164eb3da20213a13fb46b708fa52659fab282de0376324213b8820baad129475dcc11ca24160ab211210a96584839833d5bf3 (by decide +kernel)) (k 6 9 38 0x153d1629389a31d482d8c90fc4144392dc419c015d13be085acdac12ce592d10f109839607e75c2ae13346189036833996f7ba3fa19c9cfa90d00a5268fa30a385819cfcd03a419f41fd20c1f1f8f5e4a100106705e426e156904601128ea411804c26e7d14070d4ca7551e2bb3534bab3da3f8c23148b70e60bce18941f1e6aeccd8fac7576c216607a9e5fe4ef65aa4432118e004be217bdc428f0d3f905b9c96eb0cc2bb54e6ae34967d51e1605772460b0fccab26f559e54581a013f2b8637c385218c0a006d10b2b83501e9187409dbc23856929487e613c5882467c40b6581a410676f01300ab02d47d385220aac9996e11966e755e7ae181b9b5adaeb5a6b0d5f8793cee2f0d6f354eb0dc027751f813d4efa3ba83582c59605d6e4a63e00b08baafb426001f84fd3840a80093ae0b60b75757e700c361135791f1b323ab45b2c287a61e0271335f773275f6afd63b1883c818ccabdc888ebd96592c1288955cc9d579c28126669643d5c0044a19ca1e9f97d8798c809c12d7dac41e51c0615ea5826a3e419e968a9d2d0b531d28416209b5acc10d5ee5b2c0d2abf383ce09a2095c0affacb708d489992686064e6655d1c600616e9607eb27427f64b84115c06153 (by decide +kernel))))))))))))))))))))))

end OMA.P_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2.closed_to_case
    OMA.P_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2.closed_root
