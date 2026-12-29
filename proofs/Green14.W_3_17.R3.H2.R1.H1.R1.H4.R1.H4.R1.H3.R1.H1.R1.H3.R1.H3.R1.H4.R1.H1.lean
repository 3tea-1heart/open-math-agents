import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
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
def two15At (M u b d : Nat) : Nat :=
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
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
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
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
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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


-- Each table entry is a cell number or two child indices.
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
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem closedAll :
    ClosedState 279 (0x20000000030001100000000000000000000000000000000, 0x408002049c00e04000020408000000000000000000000) :=
(br 73
(br 119
(br 161
(k 7 14 0x4bc76ab21fa13d34ce50c70cd24a7ba5e1fa24a3948baa61e2a2b0e18e34c34cd9a7a1fab6a8eb48698cd0a51caac9251950d69ca334324a094a9e98d11b2b23dd255a49a85193d19f724788f70c71a63dc76ab2a28448769611863dc799a6505395dc46d5f1250768fd32ab08628f327ab6925324b48729e25153f)
(br 98
(br 156
(k 7 17 0x1532ba6d8d30558c72163cc43c9b8a93b428c9792e36d9f0baabe4bc79bb61b33b4858db1cd5b028c669da6391b2b24bc4d4176668d33b4394b70e542c975dc61867d5b1863264dc5faee3d87887687692536231d5f19f63c8b8979452b2bba3617d326bb95311a36cba9a628256c9b92f2da5157b15f26e6199e1fa1e24dc234508c334d5913728230c5890f5d41faaf9b6758768768b10cf494871d62d657cdb0fd4bd3f)
(k 9 21 0x728668c32a636c4cc7593f2dc3346d94764d250c91a23fc5f8ae95333450454d8736caca3611b30e4fc52a8a3342d29fa4a978c98f11fa4bc08528cbf25e57d3f17627e8787e9a61e664c5a4a28e51da36d3f04b95b3b4b49252b254ca2a3624a25c8d9a62368790e12f33cc38d362c1453b4858d361c57ca295330e45d1b12c078a4a46cc1aba33eafa7e6c43c4ad92f2b23b5453fc33c32646ccf93f33c6da4a13733cb713f3f4eb0c495328210f1fa7598730c558ae9fe27e769461b628e3f46db263d8324eb21e2d29f9932dc2d263856d472be5153f4bc05b8ff60c43d5f336ae86d9415b4b4a7e4bcad9592a61fe56ca98c3a5ea2a3639ba60f10a29fe5d8a561c678a28fd1865d4398a299e0ed5dc3994524a4b9a605b887565371b6326a28c19752be16e648a39b67e9613ac17714aa29350950a636c619372c275aa687818535eba9da3ac7eabe45cbb95b1872d62a633cb58698f30c93b5595dc7fa8a28a54cad9874bcc0a3601cceb564b5a8e57c9a985282514ada66d387e8b68fd1d633e5b53f58422eb697d2eaad825e335692be7e8f324aa38978f11e627e5d55b5144dc759692b65155d033d2f514b695d1daacaf6183574ac82faacb2616d564a989a8c9a6e36d5d3ac35aae8cfada60c6d8bbad611a5e54528e57d3f0e518e334cf0518ab0fb1eda519234a36c649d634a3247599e4289fb12928584c49794942d6c18e2a822be504cd1b617b18ea08c93b55d2a65640bf664bc99d5745d86d9593b415a518670a996960cb72154546c2ba6c4c98428fb494214ed4fc51460d3f1775a4c70b09412da9f91b2d2668a53cce1)
)
(br 125
(k 7 16 0x2949994632426a528851925d8b71863ac3ac1ee46c5495a7099e36c698569692ba7882dc61a7a12e3dc619b62b49d49446c3d8ad0ce21c5b947028e5187b2369f96914a5f8b71767090b01462dd0f5dcaf9474949c92f14a6189c9a672851c5887b97226c9e96e1470e557ceb21e618bf0c31462244b9a63cc43c7b8d336cfd)
(br 80
(k 8 16 0x4fcba95905da7e54ca28ba99e15a6989f9928d8ba9451590ca64a5e768288c29355f4c686d9d71e64e82f25d8a91467095a6246984c8a31a62b4f14941126993f14a0a25745d4c99ee27e514a38528f712e1ec4d8eb68cdb06d1d64947b8db34c7699217514a34c4a9d65c9fa15f0b4a1e3dd3716923633d5325e4cc68c0bf33c5a4f316236c690d6aee3dc6d8feaea7e51c51cd3494694ba8a983cc6daba51d3f1a69292a0955a4be854c7ead24cc9f947494a513f2b2294a08653b4cd)
(br 62
(k 9 19 0xb9394588ad1c23f43f4db19a362514758ae97728a33c71d9312528e57ceb1454cda715f282514928eb30e27a9f9175ec494528ad38415a7e9593dcc9046ca53944944299a2b4f117721616954c9f96e13f2b6669763ac2ec5c9b687857cf11d62dc638cf1c214a7684e8bb14e3b4639fa13533cad03f4428ac9da9e8adaea4a8c88878c95749c8f30af91a9e96910f192ac947494cd05d99a2b416e6690b43c709ca15a334649a2ce82e4e51622b4708fd0fd36c66856ca095f2ba51d7514a1473f5450db1e69a8429ad15a929921a22145885d99a2b4f109718e27e5b8eb0b936d0f02d2758cf14e648e1494688ba82e86495d6b42dc8d27a5a446d5928e9299a0c9494ba84b8c936c759fa19a45c858850e143ce513927e50446d593b44f4a09471a2c4b3ae98514ed013d3ad5d4d4c93f415a7890f2b27289796b2723c4cd70413f19e92897334529751723b49a8d104cd5949427e214ce9592f692aba0db10ace8cf15a344dca8a2ba08e1ccfd15a9a89f9da6481faad969092aba9f99a09f9da42cc73942e4db1d68781b61c44299231c6785188533456a4a15a334e53c579027e5b8bb494ba99a4d4688668114cd1d614a2b44a90a928574eb2669a89f9da648728728fd335410758cf09f962669891762b5250cf19a729353c58b)
(k 9 23 0x2947e8d3394788ed19227412f1e657d251da9f9590811caa399a10a3245889d104162878f11920c6ac2674a386a5a310aaea4a2c24e4ed03c8bf334729fa5153f0aea7e51468ce513f1b67ead20668f22c47697e2ac334f1192528728fd3ac6992a24a3b47085b8bb1861ca75a1e2ac274768cd32431c428a33c45309d05292a7693504b9927e857c9c91b2fc698f11691e2ba870b5a728e207e93568c769891a64a82909d19a27e1e2a294a19a1fe30c7b0669fa3b4a50e53ac6992ad486689d0cd0cd1fa192769891ec7592a208ee2a651c0878c92dc54a4a668e54fc3f4a50ae93a3947e9d634c8308d23624a528649fa10411a254c914a76836c769a34fcac99a53815f4fc528a2ad24d4e110f1867697e4dc788c912e0e51da5f8c91ee4d4cf057d254fcac947064aba254549fa6688d8c91e62fa5a4928cd0cd324cf34cad0c48d3394669a212a56446c9c953282728c58ad9413b46898d5d41caaeafa16e46cba92f15b3b5451755b4236264ed1e6528698f121e3cd3527a3065d41a6618ab0d12745bb160b70ee20c4c9d63444b9923842d25f4998c739a6498d27a43ca54940539366d93d1ee27e62cb497e64856cf302999327a649d63b4b90c331634ce53f459)
)
)
)
)
)
(br 123
(br 162
(k 9 19 0x11a09b2da9796b07f9662ed431ad2dcd114b34c2ece11d60638cf34c70ace22c1d42dc3443e8ad30a67ace2daa3ad614133eae8c2833cd31c2c6ace5b53904d9972b4b6aea2da17e6745b96d18eb58db05b95a2a6b6aea878b382dd5d2ceb5a7e17233c6399d31a5b41f6688c712a4e4274b69765ba5e1b633a4283ecbb31a5c86da962da3ec78a7e34d433542bab48b4ada52c5dcb58a396d2fc639aa0d518e97a8610f18b3ecd52dc0b391a1a45296626c5f8bb3c4ff0d106aaba58d6d33c7586a8f114b50cdb0b393f2d65f8cf28e36c31c20ccf16e5ac998db43c51c6d8d506ad772fcf3286a59c212e5ac878db02f8b918e6a8ad33ca38eb34d2508d12a36c61c998cb9af16e2fd0f28e1f69f8214c79c217643cae98f34d67354070ace2ccbf21e5b818e2dd0f0be7099754c54c16e6396d1a6bb82dc5688538469ace67834d672da6da725ec2faac94b19d296b490898f0c29712fa316c7b5e35ebdac65ac20c2f97b5a416a0f5a52d2538d597b65ca996e36c58ca99395b52f07f8e12cc518d302dc4699236d2f0c954e110bb1661feb38569425288b50cdd1530eb172bb8494d3ac60a15acc71e652c1c25b8f310a599472fc2c6bb98305f0eea98b5818e2cd3165da736d0f19d12e0d51d65b86a8bf3cc6d831ce11e63546dad60c72d670a4aae9432c69f816e6a4815c4b69852fa294638114374952ec5385e539176639aa0972ac538b31691a352c4b9824e463839858d9f34e2f8b1966214bb36c52cf34bcfd)
(br 146
(k 9 20 0x67c384878eb5dc59c3ad7707d90d1b6879631771aa2cc34c79b6665c5bace9c92f0b39b62fcb59774cc1fc5582b4b19aa6785a8eb19a344598688b3326588689aa70a6eac82d24dc5a90d3ccd10d10c597948c7daee0d12d4c8b12708c48fb36c2dc5b58f1791f6bb825cb52d2c48b9354354688f34bc6bccb93710f16e32678c6857916662c7daee1776956b384384eb0bb99e5acf10b49d71fe3c4b136c26c26c439720bf21ebb9973165b8d29c26aaba2d231a354635913843857b0b70f18599ad78577384b58d55756706db262dc31e34abb9c20b3b12919712ee6ccd51b62da3552f585634fc18943c6a93f36c2b2624d48d564c6d82cce103764d7733c19a0d14fc469c2598a71b6354698bb97e1aa679e60669fa584db19e5646aa5ea5835a6d8d53c49182ccf30d54bd4b1a6a185ecc996763c166584e11e27f8694758d119e2da6a8608eb1aa7d99358478a7e1feba8678679aa2fc9781a65a99e2fcbd92f5649e83cdb32f65dd6752d47)
(br 126
(k 9 18 0x1925dc5b8db54c54d7528e4cc45c5dc3b9613cd4b0db1462dcbb93d58c1613856b2861412cc0b330a6e90a2d4c92dc5c814a2b86d30a7098e0fe2dc06e5998e798c10a516a3743cc528bbac228cd8992758624a08fb0b33259514a085574b1989614db0a71920519ba48c951165b8f30a7136639aa9f81ba384a0aeeae85ba660cf9e65acc7a829b85582c2334953855d05f2d62acd50574951166a8b08b0af21ac509c2141384b32dc10aae8435611ab334989aa79a7e06d53d5dc4d9b331eb486a8c597728c7993d1c29fa8e22e0956bc6a96e09c989254b74fd630ba9a66141855dc9b9a6ae961192177334d552cbf00b12dd5d38416e31d5d21a3ecd516b31e58cdb4fc1ccbb93d069b3e6cc638b34dd530c79b664d4b43c0638b35a4a097d294b699231a4f4b68c90c784980c638b10c76d4ba85f4ba94a64a8243c18931eb498232463c18271c64b5a615695d463cc2afaa58a58fb1ba2c46496d51cb58296b4871c5f162c299528452c9c9ba17659aa66d8e39b31725b466831c649b62ec262b69755045cac6272a984b8851772e2214a997629d4b35405f52cdb3cd2f)
(br 158
(k 8 18 0x10a0bf2ea798cf21e69817e4a97525e799a217532a9786996d32aa095310f214db043cc110a6d97b2941e6529a516e7084fcb49c20e115c59c14259d775a5472f65d42d2c491a1e2a08c98558694d11a633d895a4ba96152cac9e6064d692faa59e6584c10f30b73fc69a860acaf650c7f831d693cc5b9a29796a1926243165ada53124a94106554159c7d96a54c608a530a16e5ecb6814e518b31f65b85a98d2d2b697b5842d452ab235e5dc58442ab20b55856d031ab25057b58ca9a5e14119a564db2da2dc45c648a55a45a851815a5296628d633fc2d2bb8668b706db362dc97b12192b5852aeeb0a7e52d4312f17e63c4bc15ca9b0a6d8624bb95311a4a9c233c296584a9030946709432953937425c5f8cd2725744293729608d26e5f98928215d5044699e6983247d8ff296a190f0c134cdb0798c297516a6099e2dc6d8ff3ad0d)
(k 9 23 0x384a08d6b4a54c60ac26140d354cbeb0a33d3916700dd34c5c92ab39632fd4130e4c42d662dcf1a617ebd81acf367d372a62f6a589b87d96d54ca58db262878215231e633c2ec679af1775e417633ca321e429c216b33c429361615e49896b05388b2d65190a5b85b89b2e53f3540ae54cb510a32a2145ab4a36a5b4428b685b8ab14633c64a7e1a52dd695845b41954fda5585472b254ca5a5e2a6504584ac95322e97ad61612967f8c930418e16e294429667f8c950c1140c7264a92945b8650ea2553913f0852ec26e9796b0bb3ec31cdd33c5f826c3058914614642a7e1b71469f90f4cc694c9a725d44fcba825c97873695692cea382c25ac5b18e43c51a7eae8375395644bc87aa65b84bcbda8e4e4ac9531472a66956d16b087a725b97b5748d02f8b705a8c92eca994b2e40186b4bc63a866a8564b716b0971ba9c826c5c99ea08b09752720bbb1a5d53943d532966a94334c5b414a5d4bf5a4ac9432ba4e49b82fd6d09f98f26e5f9362ac639433542b2a193f17e3554b0bf2ea2c49c97702fcd5192ae93950431e2d24e57726e5fa9650cd33cc21e1fca994728228e6aada19e3544e50f34c0ea354c996314a32a634635af32e6e819acaac6a08fb2969782d26e9fea38baacea19b616a34c4dc6d8d32827989f8608d333c6da722dc304ca8db272294dd3ad0d)
)
)
)
)
(br 103
(br 121
(k 9 17 0x3c53d2960db71c9e83b4cd17e1f69eaee18a504b70c91e26b49184b8b72fc65cdb27aae94519719f32e6d99127a6dc5fab6197574db98527aa5a7e0632f663ca710e1973b46cd452b24d49e98e13916a4348b2ee0fb5dcca97165c64cdb94b1da4f589145312bda7e34d6713d18b34ca0863af62b2504eb0349a60f635469ab22a40bb9a625d670be494ad0bd9413157d5141d6624bb9a69e8a298909e91aad8ce88d3553552c19a354c499d584a086b46dbaa3acbdada16e5b53d1715153f05298e2b40c2638cd434314528ad5146aad2a382ee9e85dcd5564a395b73c635df06947b564b094110d14a10a629255a4504435592261da2dd3d574eb0d293d24a2dd5928251c65cd2bbe21c0f6ac862ad2159315df3acc7073d253142b275a6a3667dc929b127a13527ad99a956cb089ead2c486b4ae8b315d0fe54a4a34c9eaee04f574768c79b32269a8d33554b0a306ad67314c49972b60375dc7595d52d2514b2ce768b38cd35a8685845a96e52d3d4fd370b4989314b68a29135ec1fb65c65d6721c5847693d19f5b4a2862ad2bba7e2340a12cd6d1e23242b63b466ada9e89eab25151b19715217d2b25a4c5494bd82ee6157d1da5a4c5152a2a9626d2f)
(br 117
(k 8 17 0x18216e2e4b514a3445049f94b1526282145b9daae86289f9a28683b4a91593144d9ca34e56ca58d38c55dc0e569c6da9656d97043563086aee54d692baac82b2bb9615f43e868abaa5854d8b33a9ea6e21a3442d452a7a1972ee56d0f1f6a29fe1592343e93d2da54c20464c5187b4f427ac49350a365cc9afaa5a8e13718a28a1b6628c129ca30e50822646296e9fa4a05187b0fa538b728a34e868a2b1aa982a4868b908e315535dcad99709e991296469410a90850a52ea868b53044f4aca4a2986245a98222652cc524a3d81da43d592babb88993d54cb70434b52846294617d31a928ad97b4358f4dc2baa9860a7a21aac83b4b19595d4ae85b9754f4564c50baa7a3da6e36d5f14b062a6e1025394618921e9e96e9fa72282564a28fb1532b269c44cacaee65c0f12d4528b95dcce8fb1ca26c53a7a2b698a1e0c938e9e8728c55744f55b4fc5046d9530a74fc8995957d1b)
(br 127
(k 9 20 0x2f625cc496d58c16ab398ea095f03aabbaba0ee8699a59c2d4708e54f53f072a7aac8604b09892dabb9750b1a7a3b54115b27a16d1c29eaeeae9590cb98f17767d3d4c46bccb82dc709af2b66753d2b23147daee66ca0a8a33e1a1574b195916abb8c781ac2f8cebb88738445ce794510ea085dcdb9a74f58952c50474cc586e9f69e86b5412ee3fe3853d5744f55b17752d3f03527299a31a5f97557414e214cd2627695957d1b18611b2da514c490d26e2b2ba9da3c49a9821231560c71ecf133429ca308d32a1a757cb50d39972ce878f113f18e59c87abe72a7a56465c5f8234c517727eb69e2a283c4afac657535066a7a28d370c99e25d547193236574a39f606694228dad0c68e54f57d0fb2be35a6549e8fb4fc9a86ccafa7e9b8f60a743c29c51a7e14e9e84f4bb146146ac95d21e9b9472340a728d3f23631d9b051a7e2da6048da7ac49c216732e9f83d93d574ad866ab20fb21e628a55149a94736d25)
(br 125
(k 8 15 0xd6a7a28eb6827e68a7a52c5991a14b2ea46c4ca7a548b68549395ed4501eca3a9692892a720a5afa4fd454bc2a6a58bf46cc502daa9862a965750f17634d254d44d46988d12f11a2acc50bb26a574d118911a51cb335451418aa2afa16b2be564a9a1e9a854d0f236c694a28a4e454ca29611aa32eaea965ac08143d5923632e76c788bb54c5ed4b1592f686a5e0f60c53125a4bda1e97ace09e85bb9687a7246d5f08795f5dccb9452ba15f4f4314bda8a1aaaeace2baa5a7e15218a788548d552c6996b51cdd10f15f2a64fc4f4a94940672b42b43d96a87a961166a8354a59b731657d3f2ec2b41f9a615d21e10e9e9595dcafa362b25b8bd93f51ce11250dd12e97821ca918225d0f18d1251c24e4c512f3753f14734cdb)
(br 137
(k 8 18 0x869372b24d4aea1e34e0c2952879594bd4513d2822ea1022a45d97550425c8bab6564a2a5eb194b09714116e514b09532a43b8a2856d452a50f13157d1b09ea9654cb58c797743cb395f065cbbabe9e8548bf5149ca5e51ce512f2be48ca39a20c52ba878ba97605f96b4d50f2be26ce528e6a85a85b5410af9029e8e5054b2e5b4b18bb34aa289b8cd21ebd96918e9794b1970879524b87716e28a54ca598f2ee574e514157d1b17d28a4f4aea72354dd16708794525c3b8672ce45cb094158c4bcbb18e3129c865c63a5e63c5055f46cdb052ca316331c15a294628519869a8cd2da87852cb1a7a9ba7218e6749a90d0e521a8795f3544d45b8ada725a56b0a58db2beaea3651ce1)
(br 135
(br 112
(k 8 15 0x1422b429c3598915a628205452d45287695d15a15332e518c730d350b5076a6a14619c3ba8a568cd1ec334568768cd2da4090a17658ca28db0ed8d32b56b0ad1b63384694b1b6c984195f0af841144c49861ac6d8f60ce9a119c438da31e5f8c714e19729c4393718e628db28d250668a29a62945a8a339428c6e98e2d24fc5a55326a86810e4291631cc53540bb9462ecc8ac25753f26a5149c81a615a2ecd55dc1984b2c626ccb87b20cafab25b84945fab636c24abb9531aaac81b5591b63145fa8a1792b6574cd1b62fd3f03591718abb88752d1b)
(br 114
(k 8 15 0xa995f0c6aba1a714e2be58cb517eb399d06916e59a7a2be65c5b97718e9f807a1a5a719c69c7b1772a651a961a708d2d4c50d60db18a5499334d454945746d89f9771a617756cb4b1266d3d0d3b1218abba9634e0a918abb99b08acb8ae9a6a284d9692ba34c5393d31257d5346c31a59cbdac24c4c28b18b70c357d3d16310657d592a624aa5869c52c549322d4569972d2628b75152f05695d5d42ce54c3c56b4d4264d35142dcafa7e18f32e5dd3552cd5)
(br 110
(k 8 17 0x46cd698a13925e2a45a85d3144e56d5141524c8a316d2f68da7a27a17732e57cb1ada61458cbe96713f5853d26e1664dd592a618a5b4a996732e5654529697821ca31a62dc618af95b0a35745b97d3145687890a0c6a1a3145198e3c4a5059b2e2dc3e8c515b5b5454e418a114ae98d4e457cb09852e259caea7e2baa98264c5166a294b35428c32a54cbb9974bc6d95b5140b56955f166584a28db4fc65d4b14b574514c48a50312725ec528b52cd3d46ced)
(k 9 20 0x28d3d2da14621c4f4a928421c4c9662fc4949ca8a13d54cb896d2be2fa234af9592da9c85656d17e5f56b4d414528c8dafa17556c9f9535b419728d2557417e518234a33053531449418aa2afa14b146235672c657cac9534d42be234b5634a50bb95d2a61acafa4a24a6b49790a18a518c133418e1dd4526e6049f833e4daa630c19a5daee48c2ec61ad613726c73c4dc4c966bb8adb12c984dc63aee0bf2b4d996626c618f616731254c6194e5dc5d4b68c50c65688b859c815dcbf28d390bba7a33424660b260c12d4ba9891ec2be9cad61752b254c9eada296c4946b085a84698a56457d392d65d4584ba9636242ec51aa65b830cb6aea5dc2b56309eaf66944e5952da21aba98556417628cc732e45d5b1972b2314bda6e0f116a56d392c227aaf8c52daa9818e315771662f6b3ac257d3f1612c65654b0694c286d58ca596b2a6628b72daa2a5e12f314ba9592ba1362dcb68c496d1362ee5dab62c6aea7a0c4936ba8ba82d4b35b53d54c58ca996130a17765d5d0c498abaa9609798aaf8cea7a61421d5b29635a52d5d4fc264cd92f16e5d438e5dd2f2b65ac26d5319b2a6ba95d3141524c97518a5756d5151b3b427a568a914226415229c438c74e4a305faee58cb71752b2146565450c797754c4699d4f51b34c29418a234a312f19a6394e2fc46c5b46690a31a235892cc1dc1a64bca71722fc5b8a59af69c9b90e32e4dd63053b6e65c5c96326e2f84b98605b1932c657537564628b90c52baa993f43434c388528a32ba3c4c531c1e23356d17610e9a8c516e599da6a84d8af94a2a4a293512f00dcb392e45d2f1461174bcc4a36b18b093d27234c28a9795f32e6393623628c873b4db)
)
)
)
(k 7 14 0xfeae8ae816c8757ca70f631c28a7695f0bb5b411811ced31c57d970cf9522fa5e2363042baa588d8a325ea093558c152768e51c24d45f12f14131c9b0234b08692825658f2a69c82f651d612a6c59632dc3b45b939312b585a4baa96139574469594f4575410baba2142314709922eabcaa68d9a68b923)
)
)
)
)
)
)
(br 127
(br 121
(k 8 17 0xb391b16630e13d21a61c9aa9648ca32fc54859c4b9613ecae95b24a3c451c4dc5b4f14f4ae8b12ce2465ba7e15b25c62a96688708574589834fd2305faba4f4308b55040faa293f1455749a93d3c4c704d4a0a462d4c514252c25c358871620874f4b50b4a8e584ae94e18a4f54b24627e48c5893d31cd13ac57428a2d4c75049b94b0c728a5f9da2825d49293d03b4e298a5d54157421ca19612f676c97849421ce9ac2918a11253c4c70cbb3a4bcb094715b2c2bd87096108e2a5932ac48ca097b19c31cb74fc0ed156b69430589a25a4b74fc9716906b16e51c2fa7e51827a574ba9daa0a360d2b3a7091b12ea599a0bf18e788fb03ed4b0e1504b388314b2fd450fb4d4c514129666818a518eb28625c9a96752c638bf434db)
(br 146
(k 9 23 0x564518919ca5140cfa46518b70adaee2954515f4f4e128e5f8b909ea1616216e26cafa7a16627aada5e5649993510b16e574d9a8a8782ec7b1452be5b4ae95b2b24d50f3845581ecb106d3849a95f28e5f858cb095d1ca9f93548cc7017ebb9695150f1674d49995b16357c4cd4328e48cc3067cb4aba9f8c30c343c5f947043d612be34abc8d2aba9f93d28e1232b64f53728e5f8565371664f4bb384cd1820e52b63044fcbb17eaf82342d2ae9ca9f93548c15b091b3eac88958cbd93327e5da6e688998e12462d251c9e97e4fc5c81c2b392f26657cac98a4d49e8b72ec28a5749a95f43cc31827d818a3345d8a34fcac93543c2ce57432ead95d4f4999590a317ea293543c69c5fabe728ab28651c1971c2b3a8a57c9a81811ec58982a3a662ba07b25e694791425a4c504492e60a7e7d9b61452be56c5d97b17750c56d3330c9f94709b27a57ca397e17e2cc529472860bf1824b93330cd109e95d4d43f89b0e228c1065898a186688a531c1ca9e94715f2c631d433342fc4d98915216369cb39872365a42ed3f28651c9d15f27e51ca297d2942863f863334db3c456cba95928e30c9185a8a328e0b34dca3ab2708c71e2304254868f116a48c8d9a213a30c4fd0f36ceb)
(br 151
(k 9 23 0x50d0d13aa596d1674fc9e8c28b50334d2ab2858a936656c30c29c2946b31d4358c694b1a3618e3345a8b096e6153f0710c9a16879ab2f60b71828597b0a550c0e25045298e30d771430e6b2ad78518c11a22b25f4c73562cd9369c2e2d299361d6328e2fa5645dd432f6a58428b518235665ca3b2652d6903598e36c4285a8c1053bae63b26b3a8a18e2dc694e28cd5a419369cc396a61563069d7d58d455b42b256d93051a8232650c50daf69c2fa63454885504d5aee19a2a45f8c359cad9590c32b29bac643c16d2ee51cb09325a45b871c7728cb398e9f85ecc315636c5494352d0d37418e5dc684051b125abaa67cbdafa5a4c6a82b18bdab6564ba9471670b730a30aa098e3ed3f21e2625645f5472f65dca1a9627e51cb09630b4963564b39b328265cb705f4dd1765a56318f17664cc0ab221e5a55b42c0c73266e9691615dd6327e3ed434f40dd75cba98a50cb38bb14352c52d592d217558c1752fa8594331c31c859b6c987d8bf2b216e31c5faf65d85a4c5286a58a218e186549592d217b3145494352c6b035e6a50b25ca5ac62a5a3514e50e50ad13216718ab19ca618ab0278ac9432643ae6ac27afa609ba0a928639451acec698e18e30c428ad3440ad42cbd9ca5d82e2564428c142ca19ba6d815915a879861ba334bf1a219a5d86e86e9ca63a161412ea59cc31812ea5a43598e4fd434f4f10b51662dc4b8538b192e21e5645a9312dcc30879453145b97e0c528a56c9714543ca18629e22fcc704b96a28a5197b1e22c25f456d6d27a0a3585432b2060af6b384cab250cb6a8a638a283156325c4f4f130c5154b37450ccb864d412965646089eab6ba8ba8c50baac256d412b250d6d334ed)
(br 141
(k 9 17 0xe16b471063ace3357711a32a5f41c26d8bf2bed6985504ad8a097752c15b2fc0f6b498e708f10a097727e13112ac494156c3845aace1c21ad630e1574c709f95d28258cc736c52c17ce111a2dc575672fcdd14b19b056d773064a8b531cdd10a1c25042488536c789753353d0589b659c7a5770bc8e2c195b1c52fa16e65cc39a722e5ec31c7593134eafb5a0eb57d755045f4a097752cac83022a55b28252cb3b123340731babbaba624a09592dc2c4cd9890b517e36cc5a821ad282624bf1b6a58b38d116e7d9c22c25a45996317716134eb198e5647da869e9ca1770a21d62ec10e5d96613a2ceae9b131cc53842ea344eb15d0b71c2f886b15d504c70a59751c2d997605b9c2c39672f65f9ca05897d3150f1562fc4fd4136c67cad95d2962ce30659c9e98e52c60c9e9d6bb8879a927a64c14e894c717eb396d66cdd51416e25ce505f16e668c10528c53746088b8bdace2b2999431b34fc7b04cd772b66e8ae152584b685ecdd27e2ad5d2b2cd8b396109e991375771612babe8972b2348ba9672c6c495f15d19a2c29f95f2eaa098e1415d4ac83745aa7a57cba95931c5c8c13aced)
(k 9 24 0xa58999930ae9ba3ad4b27e8683754b27e31ced0c9923176859891462ea3b57b10b34a10b2f6b38d990b4f462c62ada22ebaa82b195f072aea998768eb2ea16643c7599d4f5370384b331659d3d5641da6699127a344334b395f27a43ce51af2ee6449e9672666e89e9d69f96e2da4346e8ac96e30417c5b9691a23126e8584af9754f4b693514116616134a57cc0a7a144c69892da6e8b69e21ba2aced2646098e18a18e5b45b4c53745c8b31826d8628c71820f16accbad218f4f4dd05f1723b4639355dca358c1773c4c316e2b236c688e29830dab27088a5374c70dd0d630c971f6a282dab48aca8a51cc75ec5dc638668b10374c358455b3e65cc78182214dd5a5470cd1da36c708e557c28e6d9f6868b496d1daba83c4e51c236c7da6a1591866e8e51da3847da8a9982ceb08b095f1469e8af9635b4264b696916e28d4531c2e4669451455b4db4fc051875394668d11824356914558d770a0b56b389e8508dd34e7ecc799f0feb393f36c45cab52d43)
)
)
)
)
(br 135
(br 117
(k 8 17 0x2ba3069e8c52be191324708c54fc34c52cbd96d1a61ecc30d357c1591865a98528a6e8a9945226628b92dc918b1054c54c950ee6294e2ec698634aeaa657c57c50ab22c48996e708db4e44f40ed54cada1a9c95916209530cc9854d0d27a5b94514e6e82dcb51ba648db30473c5186288e16ecb85a8c530609b96e25d7730ccd85b84e8ba999575350629695dd6d54c60caca46648d394e34c0a354ca594e34c619930f609c95d54cb0b06564b738464c4b9b69285853f2b20c53741dc539a622613669897166704c954c0dd4e4ed57c1770bed39b1063cc52dd3954c34d5f1834fce115312e57c9c93f36d1b)
(br 105
(k 8 21 0xb097e1611ac11734a9c8b7564a297e768a10ed46c18e5090d3f47d8354b914631c7e8ad0fd2fce519f0ad04398666cc79774e410e6194618e2fd1b59c5b8c999158c30a675671f61865acb38fb1b62ee57cb39d1574be96d17d33a76876a1a9c9615641765751b3563f4514c086ad45564aea72a98db9932a60c2abaaca725847ea6e0ed4e4272584a29632dc6d9fa0624873b56716e3ed1b4f4dd06eab20fd5acba91b24a2e4568e516e2d646cb39baa28d597954c2ed330574c8ad6584e127a9bad227a1caa98a9a162723b5771912ea4cc9c93d39665c5646449eaa6bb8a996b57cc70ac89c95d54ce11da9b84d8fe28a4e46d8a32365fab633a314868d50ba82159d4e5590518b721aba91b54c2dc638a95142dc468bb88696e61a7a76828c508775149e95313d17e514fd36c30c5b8db3ecc1030d675146b4cf8db2ea4f5632be0a33267e91b56d31)
(br 125
(k 8 18 0x68c52cbf0bf2cc6184b81665b4af90b21c4a90a68cd509c8d52d45d8a3052cfd204448c51664b986057d670ee12a6a8e6434bb3243044bc4a946538166619452ee4cd590851125dc858c9186a989795d2c2324af8388572be2ccc34f4b737457c998a58a59665a461d311675ac5184bc549662ba9887b2d228ca70fe2ce1fa9790b14b1325c852da72cc971452be54cb730c25c264af90e2dcdd0b38cb8872ce12e4bd7752c34ea596b54c5b93530c9f98a07ea5e25e4b88730c5b84b8b726a6297e728548dd037462aa68d9932ec4d8a30e5152538b396b216294bf0494711162ba5fa8a12a2a5392dc2c53f3844bc69c5f8ed9b70bf71c9f8e614b2b259c5198910b68d2f30c9719f146304d98ee0c4b4e4bd4b06e9422966249f98a3999f65cc389b042a4a10b31464b2614b19c25d93354b58514c393f3542b8a91862e4a321cdb)
(br 109
(k 9 22 0x1822946686087706698619a548b10c33045f10d366c486b3f401d8691d4a92ea2949a8fd3042a4304fd30ced044d5f2ec4e42be65c833f4c30c3192304b095342c549ba29621a69ce50d64fc32e9786b1cc1ab52c5155369c9c9861a75149ca266281aa8d92f22eb181faa59630cba9697b4e619661934bc7ecc996730e57c4bdb31dc4c4af9a715f2b25083e23b5674bccb9a75142e20bcc49674bd3f58c16b3f4299421ec0fd4bca120cc30f11c23051313f19f27e3043f44e8cd11c304a998a27a86b8e22e69c3b428454c9c9ba3b4648c32c64fcfd15331427a54cfd2a52f09e97d22ead9592a660b5e0c99592c65299f28a326c3a5e57c771cb27a4fd9726c2d25f5250f228c8d826c8309b26a2a4c10f228c8d9da5c98e0669fa5882f9822ec21a608b119a1ed1308d939284588bb20c2ecc314b2ce45ccb91b13944c3b8a33142a658cc32cc7f0b592f2365d83147886ea163f52f25c63c978ee11b1fa2b87e93f4bcd3b0e1675ac8d82724fd5b30ee39452b227e1cd674bc514b095969cc7067cc11c23c472a962c2b1818f302b49fa3154b4bc2c667cb097d2ba4f54b2b28d96b45cbf057d5315f30cc99894942da214a9a72624dd1392a634e2fd352be6a8638b31890ee6556b0ae28a6182995f056c9f94a2e46098a4d56b354ed0a994b12e42866d0b64cb58598bf2be6a9ca09f98f52d890c51e25b55316329659cd50b3a7e54d5f46c2a41c45295346ce10649422249a83f97218f52c2b652cc5354708624e154c7728c87)
(k 7 19 0xad95d0ad99334e5857738a57cc4a7a4dc515531250ad95d2d257cb19fa58461a7a2ba31461864cae9624f4fd5142a6ba95d2b25849e96e4cc30c59d5f16e0dd314b39692d6392aca8a979ca1254f40a516a9e9fa6e99a07e8b3112254aea8a7298926e6a9390a29594bc5282eab195b1ef0ac9633752f1ad4526e54c9a989354354e53c43549980bf1ad6b3554517915935539053a726b4c88bf0db87b2fd453f4e1)
)
)
)
)
(br 139
(k 9 23 0x27a21cdd17c2363f4b08f318d2daa1aee16339478a821da3f5331631e68594725cd304d4d152cb313644c46c28251d4b1411ba42c68b3e2f9630b32863cc8736c28e6397b0bb8fd05894a2c2b49c22fa4d4d112ea5b3e27a8d8bb93d06ad773ce79a9614b3cc619a716ea3815d2d2a59b12c2bb9fa564ba9411860baab2ae93126a097574be84aa7a4d436a25d771627e8c2ad25854b097262a09e60b152ca0a365ad9f34c684c287f0fd5dcc48b10c49a24b852c7ea7a3351b0609630f3a963c5692c43f4708b39d33ccb59615dcc488d8b49852dd411351ca3747e89b51cd363c0a10cd434ae9c20e118a869a23129a9af12ea5a2619f1ba3c467cb192ea587318e06306e7e8f383710e2d2cf8fe0b152c7e93518a3b4d318e79830aa59333f4ae9590c4ace9ea3628e28e998aca3667d6b36c58c6d8699335ac5b82c22d53d1a74d4c39a61a6bd9e68597e1ba1fa394970769823f4c7037498aba3f452a825651b13918e1e2c491b5ac1af4e45a93314158c4f585133584dd0999da58cc12622c21da1ad33aac9715dc98a6a2624345a9a126a5dd6d0608894d45656d4e49e89c8b51e21ca98aeaa184c4a9ada1852ea3254157450cba9853f51b0988b12b2234cfa6646d6b34c8987093316d27aa1a16af831d1b29659cb68639430be89752d0d3440bea822fd0d0a095f34e638bf3f47685fab65645b4c2a72b18b093d61c14e57cfd1da4f51b0304fd18a61c7f1b11693f4548d7a864b810ab49fa53a966d81ba2fcadac64f457d391e63c45049c93d394c742d2f)
(br 151
(k 9 22 0x3147e95f03ae624bb58cfd1455b5872ce28a5b46693d0b19fa57c3716359c57ca5b2e0f11ba324a906493d282b195f3f45f29c18a6e87f1523243f462862b0e2ead7a824e43f53d16d57cac98e0970ce6a85f0fd46c43846cfd1e22a44d9b60869255a4a295b05a446a4a514c552cd113f36c24abb8ad9fa6243456d2f651856d7731661c3b6b095b5b4971872ce8d97e11b2f6ad93f0c5192b69672862f646d590b48f13149c97b0c91523156d1691e2a18bd9432daa285dd434f4d10a09451453c4c50bbab67e9aa36cc73cc61831d3d1aa16d31d451da08d98a57c9728e18a26c548f131c2a4af9630afa369888db3e61cb487298e539b6898b182ad93272335411aa193346a297b34a03e9b5152a09310daada2a466a86b18c997d152a29fa6e80a716a6a8c159c59cc9ab26e97d0558a29326e8b11921ba728cd4f4f102c65a43998a5144b95f3f4c70a29a50669a716d50d63073152a29fa639ba09e95b282b194531cc901a703ec98a11a4c710a2a4609ba5f41453746698e6ad3d0638c131a32a5053d58d873c425c35e374a093958cfd1e23f9b60b397d3c4669ba3440615d9514beac66e856d3912e7e9b65f8564bda7a50c68c9c8fd354f30c39fa0bf192b18a08b33940ee136a28bf31257ca193d58cdd1a23c46a98e5da160628fd62ca332626c0a28b3234569ca2866e8fd30c58428c549ba18651cfd1366da961673cc3c54b1692966a4b38a29e26a8494971fa354e50970e5584539672be1452d2628fd30ea59b65f829498986068c5c8e622c4da7e5f8c33540ae3c5473446a4dd5ec159354f31e23751b1767d8a293d2ee16627a514dd39418b5149c9ba3541ba224608d15145147e97554c648a29aac38af95306ea8a5b4af872a826a95946cfb2263b4b7)
(br 159
(k 9 23 0x4cc4e5671235dce10a39871cc5dad61fa177584584cf8ae90d59d2318110a59ca5a8e709460bb99f494a33241aab59e21251da334d590e19a644a5877356bb8bd8b12962962d6669c2a383343846692abb8e79892f6b38a293d1021c21fc629a2a39462b658424a5a815d77434434cd3444343ec5f19a6a85a8cf815cfb17cd53f4973cc5742c2674ae98559cb68fd57c21c688970e159cf346c31621c60d870e115d1c2aface8d80e159d1b21d6b1a924aa383547090e28e4d9e66d8c186a8d09c216254bae0b098aa08668c48b128e918434c530a2d4a2a8228a649c23c4314a285f85f98a654419621e24f5893442ba2fd411e20bf6245a9c250cd521c3140b95045f98a65464aba50c9e828cbf13d1fc12512a294cd152b08d6abae684a8324cd12a2b87b0950d21ec5297ed088682aced574574b3a4a514c5384788668c51e21fc418654529c22ce628629465f9a219a60cb39430f1046628d115d32267c669672fcd55dc1891c47985097e3483cd5d0f351451a8211b2fc2a9aa6d8732c626c0db57d392c222c1b63c46492556c3c464925574b09e61925841391c2cd9ba584574c936c1ba3255d57d1b3acc70b495b3120cf8fd1c2ae8cf93d585770ded5824a5744a94259c869c2296c48708d106e629460d5b4abb8d53123129e830a314929c218a688708c5355770de0bb9611c2d5b661fc1da35441b3e4f59721c4f4eb57433e438589d6ad98e0b334417e6a85f3f4973cd37064aee5041465f81b85b2464dc3f81d85b2fc5708d98a0ed21ab3aee322eda822c4258518be708083494cd0639db4950d03262ba1a494b3ac25a835692aba59cc505a97ea2aee1251046288317e18e6dc654c52c487344324b094128a4d8494c90254349ba384714c9282ae8aeabec1818a7e8b5324b103d8b0aee1fa5a5472be0b3214b116a648e50c70c5aee57ced19538a649ba9e9d6354b7)
(k 8 21 0x15317b3ce58c998ba8c31c23143fa7227ab0abe7590b1e603f5955dcad94131ec38b712521a5dc29c868e10d112ed3aba5044f4c795d56c36630a28c4baee2eec7860c52aee11afdbee1b863d6918213d5dcc78c134c3449729c1c2314928fd624768d51bd4b0c497119f56cae80b33f5a71c24955d2e2bba962b625d4161cf32461811e23356909a8248cd24a4d4214669c23f85f4870d2a7a5157734cf3051492935674c4aee51a960fd1fc18921c7ea967996b36c2962c2c59e6d5869af60b74947e9af4ccaf92306a8e127a6249a8973cd1351c8d97e0aebae2c2574ad9b15dcba82babba82c39e633e4cc504ac93d1160b09366ac4f2dceb1a65ad5f15f51cc7)
)
)
)
)
)
)
)
)
(br 59
(br 80
(br 110
(br 141
(k 7 15 0xa982ee7f9171d634c60435e69a2e31c97aa621eb382d51721e3fd4b177296b1b0a1770ff1e22648999e3ac69ab6296b1b4a9e8504db12e2c6638a58e143c9f85a4a095f36d173f436c5eccf13d09ca7a3155335a4c4a5a1e16e18a67a7eae828c9e9132dc5dcc794b2265accf09cb0e5fcdb9b62d613954c504beac66d9130634cf54cfb4bc1b63b52f59c5046d92f0c71b6b394b3fc3ec6792f4fd45)
(br 156
(k 8 21 0x14b22e56c22e3dc67a965acafafa13725e5ed8522e3dd5931a13f57cd2985018a9798e6d8c319ead8978eb1eeacada0b18bbab2cc94a7d45487097b03ec75b4a5b97b1fa52838467bc65ac69cdc9b66841d6708d35644bd630eb56df5614c48684d5b72c69cd05acad8ea58d855b412f5b45496a6157d03ab0a2bebe88d75433217b1ee97b0aac98905995b4bcc4ada54dc54f41b65bc7e85b8d3384bb9412fac286145f0de618cf069a2e31c9f8bba1e33c1a68bafa16e3ac8d3155d0694bb15952cfb06e4ac91a7140c4a533c38a7096e18e59cc38564a538a5755336d0f063a5e21c4bc4bc529762ccdb0ab34c608a98ad16d4bccf3dd45)
(br 151
(k 9 20 0x38451cb70a085328e6d8c322e7e9910b7a8eceb2a2a60c91867e8c552c56caf9171eea0b0a0fb1ee7e83f563314e2862a966157d10f17628cbd88513258ca985ed8552d590629fe18e18ebd9d527e0ff3143dc629173f5631696154113f57c19a44c7bad2a39590f726243d535b42da879172fa52ca08ff3b408525457d99182d29951952b6304f69c55b47158915b38a6557d06190f3fc8b88791757cb395361417d34a858e12da31eea95f7b4608fd32a505630b78fb21eaf95312ac698710f18e3dc3dc67ac6bd833c7f8fc977366a39630428c1715596944dc8b837ee28c164c42cf134aac941615690ad8a33fc5d9672c657c33cfb1ee9fa7a14a18e7e8b510a304628f1043cc51661ee609b633c28c6798606089936d7d0e1714c71b431c4c88304c98e43c2643c4c76150b11a1695bc609930c16156d1c22285187e8e131c4286398a05b9b60f131d0b1ee4c832a8794b564a08f76741e421e6d8fb18f2fa7bb227eb0a2c858ca58f75f4d49532d232a3dcd59a73065b4a985f4bb9a931eb19531a759d9128219d65569615d50c9897216418ac8630db18e30c970db16e25cb39761762d430a5acdb31d931641b65d8b507f98e568c108592e3dc42932228b68608cf18ec98c31b4a5b321ee51c6145daa652c3fc2ec278791fe31cad1461c1384679ee18e7e9062da0ba654be852852b52c29fa1c25b85d8c9214db0428a30921e5a920133a1455926430a5f50b11a78842cd598e3ec5b47e92e2c63dc851cd1062162b26d9cd20158cb6b925d8b196b19d3c2acb4a52d9920421e664b7053a16304628b71c26d8c310b18244cc70fd3dc3044289717652d5931a1c228c34a3c4c71463dc991f11324284b859cdb1863ed951ee6e4fd182c292a0f116e7d8c70c915a33c5b8fb2d6859130708ab31cff2a545)
(k 8 16 0x2668b8a2a1e30cb7098a1e7d93f0ed0c3514ff0648fe2a4469a522e1a47f9893dc16e6182a65b4eb945392b79b67595f18f2be21657d8905b8b3ad6859775142ce5fcc8a8a62553296878504574bf95f4f50b1d69b8708bf87b1932fe4b9b605f09558cd32665b821658cb734c4b97f30d1714118e28264947147147504a98a994714c16609463869182bf9471fcdb03f966166304db1368b82c651c3f5fc519561bc54c4692343cf713d0aea46624a39ee43c758b74fcfd)
)
)
)
(br 112
(br 162
(k 8 22 0x2a4db88306d4e43dc2a67dada0c31b469a7a0f73ec0d67d97620c2ec51828c8108a156369333ecbf0bb30c64833d0f1ee4ccd32b41533ed6d2ba674850b69d92a476454885204ae91a2546d82ec5a8398851b4999f636c63842992254ea94a9289d16f27224a5a458d395b435a564eb12a4683ad9d0da4e828c3dab633c7596716b4fd5d07790f1fe518b52b4c502b4cf43ca38ff4d42b259c7f8c52b4e28db10f0ad19e3acc50b3bb26d86d9a68d87f8ef1a6a19da0bf17716663a1630c7d863cb5899aee448216a996b2ee638fb29416242cc898e5dd5b43c7584f4eb25ea3830a2b611204ae82acc717e5283f8bf0c918e979660fe1bceb3dc12f28e5acfb2fc8d90f1cd31c758b74fcfd)
(br 154
(k 6 10 0x3fc6983028b9fa9e94709b96f4955315327a3f499ad60ef5dc5992350c7982b4d31591b318a674cf14a879431de56d39)
(br 146
(k 8 18 0xde4fc9783fc5d8ef12f32e7da7eaf814687a1aad821a48d911b6af99951c1de9997b1ee4bc3ad6308507f8ef64cb795b334568e7ac632e43ac2875ade86a6e12f3aab690d51d5903ad6d51cc298d54c3f416f2d559664548629672c6435375f419a32268c999a1236c097b2de54cd2b5a204be9855e413718e3bc3bc7c5375dc4dcc36645b585063b3a3bc955641f631c77abe9f80cf21ecc95f3359d30a2b47e8ce8a930ab693f56ca9a721813aa235590b53aa4fc1cc7eb5a4a83a8fd1646b48108339a1b4a90a50eab8e26cd2939236ac8a9614c68adb120c72be46cff1ee51d7d0ac9a1324698678b30e6ab254c7343dabe5a88d15f1ee7e9f6b6a7a2ee674bc98326e21e0bb99e878ef2463cc5dceb4dc33c9c8cd3dd5910f30a634bc8cfa6ea984695f2d635a1e643ccd1392fec18678f330ab3aee2be60cb59629f859c7d9e633cc08eb1c70f36745b8cf1d69b8f74f55d)
(k 9 18 0x19d574a193325e051c878f718c588eb36c29c4fca92bad08878f728e99ada17e34cad3f42ee6b4af9fa5642d26a4d09533f49fb2a06d95d3ac9f85a55d15b6043eb4a7ea7a27e6542ba9f9fa4e4cd0b738a1442a6ae941073cc0943734ceb2ab49fa1d643c7f8b71c442a1a4a822e19a17650cfd0b7a8ece83f45d624c8ad215a33479ab2caa1a4e44347993916e3f443446d5b2c657cbe9593124e5a54f4a513f2b6564a988d93f574604ae967179031cdb43c97ab6294bea7233e4bc12a31d77574afa7e7e85748db3a624302ad93f15d5a4fd01b6638638c954d812be7e94a274568754f42ecac8ad0ea1f65048b8ff1b642838989027e9b9a522eae97e428a53cc4fc4fc853f50d6141a6564a9a3613f71543056c9f9474cc4184fd5b28ed2840b8a5a56d0a9a724fcafb0a7e8528ad8951526b4fd3121892ce418c4b6e26e3ecdba722a64bcdb9fa27e58cbf96b57d8503acfd286b78678c29594dca1a72312295cd6553d2d4334564cc989164d29c519d13f33a33d2f19a19d5a427e4bd692745a413a675692dac4baa2b466b2a27e654f3057d3f16e50ca3ada565c516d6950d13f15f2a65650d614be82fc5b8c19d616ec98c74fc27ea08cf2a68daba4e4c5)
)
)
)
(br 109
(br 118
(k 8 15 0x19e2fc5b8ef24643c57c3d8998eb51ca18c0967262a5b12079a8e6795f02fb0e51cef16e28e59caf8b765d53026ccfb0a2285f8da2ea57ca5a1a978398bb16e6184890f08b99e28c304b71e64d83bca321e4384bc5b98225c988e630c33c879d621e9198a28248c16e399764347582369791706d1cd4b1453c48690f2466094a0ba90f2463aca31762e83bc5f9170e64bc86a9625e4350f18648cc10ef21e31e2cd2f0f621e759325c88985295d2827787792f2be34d17062a8252cc699e2a65649e93343ccd)
(br 102
(k 8 15 0x32a43caf826dc7186a395b16954d991a71a7255ad0518528c521e7ead25641546295f10f14b28e989faba835a978c34c451d956950d15310f434af85d4af8ef3f5416341a67e81ee868350ca2c629cc51de7ea824e428d595f40bb1624b9020c10d33cc7ea1aba84348569435a51c7785921a45c879fa62ada17f3cc1935bcba8c518e3bcafa822fe69ca990f52c5b43bd5b4e4fd57456c988c10799a51995a5b32daba8fd0b190f2be52c45c8d8f72c6ba9c13f47f8a58c73cca50afaeabe82bad095b12a21e58c64885294fd07ea1e3fca31e6caa7a0ef28e2da50ca38d2a96978c30879fa34d0b6641ec4e55b182030a5e30cc11e61eca525418e878cf28e25e51cf71fe8681461eca5a1e3ddc557428e6786098a28e57c679535b43dd5d6b525)
(br 120
(k 4 6 0x3d8b692f1365f4c11392d2514a5)
(br 126
(k 9 23 0xbf90f2be51c77830a29463897515532b65f4af8a9a9651d2f0332d6a0814a5d98e858e61762ac7b8295750f7515410518be64cada5e0a717c7b67c29c528c717e57c3dcad90f4bc22e43ca542c28d230f6b184bc851171d40cc9198e51c558ef26c1763ed2f07526634c51a2e2fc779863721865fcef0bf31c50cc997f28e7b9d634e4e4af9432b61764b8a089746c868519f613679826c5f84d92ea285fa9618f2953943c4e5230b1a4650c282af89b2940c325d4156d171331a628c3989b18ea3856c7305dab65a4699867781e5692b616e69c1755a4ad94b74d472ba7784d98e7598a1762cc25c31d632941fc4b86d043d2325c7b8bf0f758c8509a90d2ec4b94a10a3e8be020585246428a53dc274bf03694a28c971cc22e4b85186d1de0c47530c10212503a4d4551d45292e4d84e4b70e63bc29628cc30aea2e4d857ca9a1e51c7325c428778a726243c8b9a60732c68794731cc52c451caf89d30a52c275351475e4b187d82997f3dcb3828d4b2de26c4ba8e2dc1d6a398e57c52cd985b93687aa61362dc54c7789736e878999892c650c9ea2e16d2a67589751c7b02a658d6f3dc878ef17e72428651da76045a42c6b494518535a4d83a9667b8c297ea58da0fb21e31d9f14b58c58cf70a59c72c62ec6394a3992a12a07331451ca5b8a2e850ca39255a4a594a5f50d4bc57c9782de4b8be4bd170b695d69cef30cc1)
(k 9 20 0xaf90f6b40a95d1750a99895d5c517424657475a4a0752fa929824e86085d8d32be01fcaf99254dad2720c234c3887b9761545d5d4c1434174e2925634186869415749517d19257c859891432be2746b4be98286a7a1d613d2ba3a97d305450a39e63fc77a6a0da5741544e850c450bab8a2542a8ba494be89d3050d1531a69a8ef2e40ef4949d2c457c3e8af8c12fa4e4a0a1a1534358d07b9850b18b7694e295f434c14f43cc608bb4d4a289a81e65b9432be4d4c1282869722c4a50afa8e4e43ac9193328e4e56d12a2b621e42c648c29233ed6d16d3cd3516d1692da2e885afa1a435a5f54b21e25c7d82fa2ea96798c94d49d028ca590f3bc79a6a5055d0979252725189c98216932669dad12f2364946099312f5bc6d097aea305850c14d458d395b46741ec4a935304928a98972b69c8979253249d0c113935a4950f2ceaea8a1853fc8789795f28e54cae9821824e48798e34c26a518bf18e34cf317617e33c504929fe1fe2dd6f21e4e4eb434c5)
)
)
)
)
(br 117
(k 8 15 0xb705b94a1f446925153312baa1a3c44941ecb72d456ca08ba95b51ca994504d84da1a9b86952551c57545564a598a0c4a7aa99591fe4fc18a2dcc4a6e51c56d3f3cced0a91de4fc1642ec952fa0ef19e248975745483cc2a4b71365745d91a1770c25b8f621e3bcb693d54c9d0bd9e94f4be87d30a52a4a0bf574246ae8b74fc52c9fa8643ced0ceafe5bc5747992328e5f83cca39230f64ccbf4fc5d4798c317e4fcc709998f2fcef0294b327e2fc469e67b9fa648494a991b33c2de9b8bf13928e678868ed1928796e28e17c4dccf286026575296a3881172324fd3bcc30ad8ed2ba18aac8928fd0c55a5470fd31cbf02a54b2ba768a09532ba868574a59473152533c324f73ccd3)
(br 105
(k 9 19 0x629860c564cb591b33c64833e21ca598a678b496225433c609929284e4a399e0c9304b48a330ccd1171374cca28ac99f3022ea67d333bc28aa990d43c1452ac8b9de25c296bb8ac94b0b32d44f53145caf99e2dc89833c5baa623416ea995b10e59d4526687a361450a30963344398277845cc146c5993116ea19da2de09519a768668b1324ef0ed0d22c4af92e2fc63828e5196b19214650c3984a99a22e50d4b304ef30c6ccb70224669de25ced16e2fc63a3605baa656ca29da2c50f3f42ee30cc526a2c46483994b3f4439f642c0c53bcad19a0993bccf23644c8591709994346ced3c42e4a28929e2324f70a705ad9f0fe9e8438c32ee1622356952ca082c46192e26a4484c84391a60a6e5f85f96e10e638f70bb95b10e564b497b2fc4da8e12e31cbb94b31a51c19a9288508b59ca39ee678a58184a589738e644ca985112b48ad953236b69393f41851fa5ad9f2eaa088b8cf9754dd530fd2eaa597b272ae8cf95922e34eae9394d42b2648c52a651d253bcf3)
(k 9 20 0x116cf97713628c5d8bc8c930c30cba98f014a61b3af4aee28652d5303046398642c518f325421630c30c5d90f23462b3a694cab321863248d8c16b55905d4c317727e64a86b68618b14e5250c31920c356454cd79924fd255742ec2fc648a530418e4186315230cc50d393718e5d90b05dad231cc33344dcb794b4d44f43f945051da73265143f9f627a5b50f49460821e744d29f613285a7a978d697d16d2f69ea361f606d06d2c56d0c157422c8796723525092afa9787fa36628979250fa2d49a94a11b43c7f8c10296b493f28e778ff27a5b59935a57525334f10a51253340fb6cc4399f494ef3dc136ba90b0322a5ad26348d99a13f4dc9798e30a2a4d399219a27e51c8d94b314549e292852d3728e18a78a6a7990d33c30c8d8ba8fd1461fa224528c130c8d9de2b65745583155d0c314a9e8bd8fd5d54b236798c485da8a6049f8c32ba13621a3bd7705490e26cbb966296618a5a2e2be4dc4f4b6a1e515134bc38e52ca28c62ecbb8530358cd5dcd982a57716e4396614b2ac514ba9592ccff0668c67791346c67c9f85754b2ea3f859c3fa9656caeaf66345ec9f95d2b22b267d4b46cf333ced)
)
)
)
)
)
(br 119
(br 161
(k 7 12 0x16d0db1927e8b788ba365143f4ba8cd24ab48e49812721da3851b5dc7b87885d9922943147d96e192709d6a98304529412ea768fb1ca0eb324628cd0c936cfd58411a5053d25e1fe3cc3cc7faee2ea8bad2a583429a96d1da9986992216d46d770b74fd5f)
(k 9 18 0x3247890f0db1da394708cd1cc504f309a9b6998728f10451da25ccd0ed19a6084d8b706d8b7216928ed1cc36c319fa2b426cf33259d07886d8c12acbb9451cc2acf326613528a399336a4182324ed28a1d67e85d4ed1fa668679caceba613528a7682b4c93f4728cd7043f40bb83a648e53f470a6a09783a174c951433e654978a526ced15d1fa3342ba335771d62f86a0a53b47e852a6a5144d0e106d9fa574d68e11ca2a66ccc099f3349b49405d5a52514729654cd68fd4d41a7296928f327e64892ad2ae8494eb1da2ba67a8a3c47d10f1ee25e2dc6a4a51cc13a92945023352254ed0bf296ae8fd1ad2be51ca58a5aba66aee0bf28c258a59a6cf84959d2ba1b67e9d61923043b4cd1f4384398eb20c51c30652d5d26abb8678d31e2a28648d367c15621ccf99e394494cd1f4ad11d790698f329c6146d92f25c34c7095621e2364cc72b3e4bc36c728d319e4fd39069b3e4cc51b4e09f956518cf384870a30d31b62acc127e1a64fccf71c3f4c492f2d625e57c4bca2a362ec878d318526a54d4b4e42d646c5f8cd272698bb69c0bf26e43ca30b494679a7e56c46c6d19e70aee14b2828d93312e42c334db0f11d32964b9467f8384ab1b628c08726e5587e8da728cd0ab11a5d8c94fc25e6d8d3304730929392ea3949ab3a58454cb09255b411a708db2a6324a0aba07b2a6504519b61b65b9fa7598a05f9d6648b10385ad51446939282584ba83695f1525a4cc9392a610f2dea988d5156d0b12964e4a996916b3062de6d88da96a2aba6289f8890c99821625d8f733c1e6928c90e66995a2d2528a394b2723cd350324798f133c43c518f736c69a4a9e85b84b9b67e851cb094b49452ca0aba2666b47f96e3f49e8d69412ec858d3394fb)
)
(br 123
(k 9 19 0x3ac19e19e48ca1ada294ce95d3842d4eb17230433c799a613a6da4a070b5a235592c20d350c97ada2a6504a192f10f2da6da7a1b60e123525574cd048c59d4722e5f89b0a33cc699c206f2fc1372da0daa9966649e634ceb043c9794a12f2a63994625c25e528976cc54cc79d6648951360c914a25e92966669b67e821e54cb319e0f2694d328266887865304468b5054ccf1b6609d68680a533c995043855313d2dac4827edf9531cc4d96328e2a638435a385412a62555d139312c2a4604cca58a5b66399632ccc945c1fc2fe3f99234c5d86f1b333e8785048112a34d8936cfd0a28d31fc5488d1fe6082dab18c922e3fcb30b1ada6d93103fc6791a7156d0fb385450b19532da254db0a297154cb19922d4669fa19e2de4fca09632963fd854352f3742fc468d319e1f46d8ce8951a65ecb89ba0d34c46d9633964fd6d0274e112a26d2310e12aa98f30ab1e669826ca09722ac6e8bf162678324d32fe33ca98a321e52d1709b21e6daba21e24645c22c8b8e62feb197e2462ac6445ac919564a9760d319a5383783e9672c61bc1f45f0e25d9ba26cdb3f42d62727e98954c5f89b2c614b34d5906d9a1504b59472b254d6d0b91123047f49b9a55ac304db2f65655d14b14b26c5faea14a5ac6d8a99a64fd43434d5)
(br 127
(br 117
(k 8 18 0xc11324fcc514327a4fcb70a194b63d3512edb8236b79435642dea2961296c78e5ae2d38928709e69b821a629e62f69294326aa38645251e60b7afeb08ad9e6a3812321a9b9ca2d42ccc91ad16a70a4a3042dc538e1182a191b56424a2fc3b45a96e648dd4f43cca1a964681ec9510d2da3ccad96128e5f85285c8b51da306564c52dc4182dcc51f650ca312e05aa7a2fc8d2ccc904cc4e90d2c25a52513f296ae9353145c9ca159266434b72366e851c9e9593cc4194b33d7709fac20cf4f4ba8db56cb18708db50c3946e96152d890cf0ae90d2de46cbf2ea19233d3d2dc6d85a4ad94b324708db27a29636d0d3cc21a628c950d41)
(k 9 20 0x19a19a28e7290d1e29291b0bb94718a7090d3123c41675149ea1e1ba6254b2f69786256718a2ac668979413851b28c3846693315625d0b03154526a5048d9c23244b8f11827d85194526a4cca38b184f5672b6879474bc694c4a96141162ae9250dd5149ea3613d2da5889513631450444972a1852814a3192e51d2f0fb2c4c136c11b2c4c514a0970fe59d250f119a434c125e1925049794618a4cc9a8c143c1e2a18c52ba5151b36c25e1d4c513642c5bc4b8b3a365f82354528e36c3a9823ecdd0cd12e25e878a33b4b310d14515d43c9988795928a2b2979466e8b10988e128cb517725e504fb10f2d228214125e4aa8a274dd3145c827ab0933374c9145304141574dd2664949e99a1662ac33846d5d5049a82ccdd1f69e87092350ce527e137584b789b95d146514b5a1e7696e2f64f4c48b109e93f2cc4d8fb0858aea7e4d49e9661524d8fb09b3c46da4a87851470d3f33e64c6da4ab586d9820ab3b4136728db494972961ca078a7a334a595621c2f63842e8b622e4b93636c630b79b75040b5374668e51e29eab61774f4aea622daac89e9252ba2c4ada7e0569ba9e9752b26b4588db514b346ccf14b12e28c282564a59da494a2a362820ab5753f3845041fc8d8a326a6254b36cf3)
)
(br 103
(br 117
(k 7 13 0x2a62a634cb70bfaa6918c494b246cb8608c517e46d770c514a17e5a8b90899da4d49e90d18a5b8ae9613040cbafe9197756421d5319d52c9ea4a0bcaba52c3e9da2e4172609594345643b54b314f34dc1da3056f2960459522dced33a4f45296921a7987299d18a1f627a5656f33ab68aca1a92a8e2826b42b86727a20c152294bf3cc8d85488352d3f)
(br 121
(k 6 11 0xa9076b3e4dc8b12e33412c4d84d84da8a80c2e44db3e458670789364ba7e28e33e9faf626e21c4d97b33e6983c5b32ee2dc3b4a2a5e34d1b)
(k 9 21 0x13636c7296d42c216504e513d28a769760f11cab191611359d7b17b1667d8708514b734e25c5f9b63c42c257cdd1e27da360dd1b67d8ed52c2164399323644c23654c8b28a1aa2b4bb0a29da899ef2de0b61535bc18d5f34c48c6997621a3347684f1823945c93611b4f5630e144dc72dc4b8c793d23657cb58396b7ab26245c5452be978a28d52ba56c4bce54c4514af96b4d40b34bc8598926ccf9134e4564c791352d970b09aa2b41a859a720ba94570cb790e28a8986dac697852ca29394d4e098914517636c7da5e42c91b261c34e4cf85d4a2b3ea99135ad6714523618aa58a294b54c0b546c5d8cd2cc418aea261595aca99a6768549591b7106315451394d42dc2086d26a4e4418c554ce10bf8a58c546cb317e20cf11cabba1e0a08ab3266c5391aa69869cd352c8782629e9a658d1b08103351b5dc4d96620c91859d773123541668d8b754c46c4da96698a595344ced07b1a627243c43ca5a5e27a8d9ca304db0a58c5116878d312e23634ca58c52d45043288126252c4c48da7a1a6869ca6e8394549a50d35055d25e4349a9c20b6a7252ced05b485ab258d394d4f145c64c5bc9a9b32dcb589a97519a26c548868ca9774bc434bd9aa7282052f272354dd0bfa4a2ea6a9e20d986356421d532dc2986cc9b0b75dd6b34c25eba8e10ae94b3b57716b38e4d82b9b7374bb43c918bd8879aa4bc10d564aea1e21ebd96f296768574ed27a6e89c8879aa4349a9c28989281362cd0f176ac8d39391765ed3d282728574b79ca6e89a9e285a6e0b494564d131f61f63946d86aa2ea597b51c2dccb863d3913d58492a6e4bc91815a2946e9c2bb8b71774dc4d9fb2ec10e2c52525e097176979ba0e12be5d9aa30464c978d53c4fb1972ee1362ee549f609caba1ec318f15dc574789f626cb346d3f)
)
)
(br 139
(k 9 17 0x1b9314448951ba4b87696b0c917216f2be7296236c9734c2a64b9160c5162878d30db1da43c7f25e518d39932ee50c6a85bc879373b46eaa616a708b10c99130be50cd32460d30fa21c3c9ba3849198a2e4db29c2c41ba628f129c5c8b7887b26354b59a68588d88d92e26614e67d1b2d6698668a72de19a15cdb1630db1daa191b75458ca5b7e3f8b68b692e4f451a5e1b637811b1822d59f2de69abe5fc9790e42cab01fcbf92f58c123324408ab26c970e66d852cd525e37414e54d0f35e5bcd33b44d41fd6f14b43cf12cc25e57cb7a820e51faa0a6628c9185a54116923446cb18d50ce11313cb187f37460abe1bcd78574baa82b79a615f2666d86d9376cca989993658d0f10f1062c6394b793134d0b2dc384354b713318751c6aad60fd46c4b88722667c3d8625330d533e8d9410f64bd6705049c8fe998d36fc1412728d8e621c8996328e2825643da665b821d592b667cb187e87b33e4d54b43cdb0f142cbf1411e215d2f65d4bf0bf36c46c4b9aa1fa5d52f52c708538b728e2ce0a767c5f10e51cbf34cf3)
(br 135
(k 9 18 0x25e0be29c314af90e2d62250b35416a645451c74e49e96e0c52be978b08fd04da7ac897b2dcc90514dd15f4fc870fd2d628a5649ca5e5f858cb595925ea28d0aa65b9c23c43845b9ca1c23145c8950a2ad64f45751b25e27a11b0f6b18b590e1cd45296b397e09a91243491ac625e398a293d12254cb391b21cb30a99233149a89a9662e4a310b1723049b18f246314af9b305fa16314a5ac644c970e11592be3043e8fb1ba9e8b195d4d49998703edc76444f4dd2265a5530c7ac626c1fca3176305450aca724f4998a9a8a3ec1fa5149e89cabe39b6610d2a66e8bf44db72dc354858c515910b16364470a8a57cb71452469a860a6631e26cd98aca5ea5b2e6d86e827a8697911a304598598c1096374d9aa6768fb1ca14526e1cd7709658c89899945374e12dc2ee9e95b1121533129e95913126e6a9ba32412a3f56b24a4e4e142c112304b116621626c488b91762a6518c121c2d6a293d09910ea988688712a58d6f2be5b86a857266cb9b6698538ae9451b1584a98c123604696625453aa6698c198a39436e60cd69892fc564d09a604e55360ca3314e12dc584574b68518b3494c1aee0ae60c898f60e126a18ab6a4a25d530a996eba992192322b08c12a6564584a99594e523026a385395bc374c8afea9870b1213d10e5855361c4b99736ceb)
(k 9 21 0x5b96f38472c4193329616d27a6cc609da10e1ec2dc3daee6b5250a92967e9923941412eeb09592dce13ac698b588708685f5843125b8831ec1952eab096ea09d66d83f4b49d69185ac6d9a60ba9e92dd0d3ad130d30be2d22d2c390e44c18a3844b9812eaad95908691a28a4f43850d15d693ac0e11a64687b28275af679838478a161da2661fa5656f17e8596e1612ba34c5646cc62a8e34ce12dc504ac9250999692ea6ccb70b796e26c518f6a389732421a2dcbf0929612fcc50a3a4a3f43f541324574ed48c382bfaa6758628898973541412b2ae9692fc314ac95331e1352ba468598c55dc315412fc4b992758304628b717238467c538be56c3f45650d08d314eb0608eb61c56c538eb67c872fcd33cd371470a31772ceb58b68fd51c8d9c21255acc911b3c421a4f41466e941574b724652c3f418a645612ba5182825ddad31e5f83d94160cb718351ce10fd07b16107b5dcbf0570b3286bba7a60cb705fa4a3b47e94348cc93ac124c08c509193d574b7072ca32fccd05198a0b38fb3423141b946bb95b10e5f89b141054aba2943155b2fc4d9d670856c5f10e51cd512e79a7e0b79fa5999f32e28a4f45b4af8d38b7515630a76cccf9ba0dd514baa9625c788b68aca7a2c63854503f966d997e10e2ac28e1612da314af9ad4fc870b0a7e314631460869ad5845e5672be9faee708f12fc28a4a90d1ca11b28ac387f384c982faf61c2304198b3116b796e0fd0e6518b71ba2cc6a94b1e26482cc3f4bf52cdb3ec1c257c8d97e26c3b4b744c2c66e8f10169514fd59c6289758c8997e28a5ecb79f60fd36cb71168582f887052cd55dc439132fc51cd9887236564e111314626cdb3cd2f)
)
)
)
)
)
)
)
(br 52
(br 80
(br 110
(k 9 19 0x6081fe4c98e2b431cb70c73053d00fe6da2e0d32ee30cb743c9fa720e122e638c146d5d05650f27e4bc8ba728682283d0a19472b2638272cb97f5b4615693044ca1a07596e1b64ca722a652ca085b8c74fd1b5744bc3125a49798e1d64fc97a8e27250448c9c86d139574c294e8b90f36c45cc304fd412a61694354736c10f434db2169796e7e98a216384618b7046dad0c761461b1210f7d46955938a9c81ee3845d8b75a5ad3aa17f2967d581614fd03890b31c7b93215330a56cb193f2d6c09596553d0c33b43141d6314d28ea5b88d06105bb4246854d0f3925a4b599d2fe0b750470a7eca981048c9c98e6d90f1862dcc530a7e8c096909eb024e4a0b0a6951b5740c492e54c12e54cb71c22acfd5a4acb2a05b98a7eaba0d298eae9328692a05d025c5b90f36c61b2a29630c5b917614859fa46c56ad24e40590c2e48c53f46698d086a969cafa564768c48ed31a3f4236388c29fa1e46143c9c52b4810fd25466a7a5283fc618cf6740f229c2ead215b264569476444e4978c1565c5143236fa8ed0644c71e297829d2f1ee7e8c15f459d8d01f6124bb18e978f75f415a1545284505bb8a2eb3ab487f84b8bb0f767456a5eac902322674e29392b6167644a08c51821fe3ec3fd4b4bc3047ea8ebe9522541fa2a4dc9395f4704b6b3a25e07f99e2dca996702b99e31d2f2b4a915b2fa9c8a9a86c8858d2f654282cead233a4abaa15b16ea09590644a091b31d2f2644bc10ec89521f61f531cff21e2288d897294ad12f2d260860c97967654fd02a46dafa7d83147e94a87a72c285648d2fa0db2a6b79fa3042a6e28ce8fd5a4ac87b8e165476a1e0fd16e304db1da33d3f57545)
(br 102
(k 9 18 0xa18cf1568695d03f8bf19e698a93cc05f25c539b614e618bf3f478860845c9b89b982798564cf1827149f94146d5d028cbd96d33dad2b648c1e6bd8a3246a08a0ababa830cef09f94e48c8789190f0fe639b612329c618bf3b4fd0c999e2465bc698919fa6d85f96909233c3fc6795a70a1a628166a0887ababa8282b48c54dc5050b39a1b6675a509f9373b446af21412d243cdb1daba9fa14608d1dad09812d27e8518f31e29c8518f11e63f4b4aea9e83cc25cfd36c6945f9c28692a0caad216925c3fa825650d0a59953f49ca7a5d43f49e8c13b4788ef2941863cca528e3fc9c86181ac7b29c439b6166698a59793843dc4fc7158139265458ca9b22b68c8af21fe36d3d2a45e4810ac8812463c4538a596b1a6564a993d26e3c50f18d3925e4a582ea6e778678bf0db3bc2fc679e69f86053f2b20bf4fc9b939137564c1b367bb8a0a58a721643c67b425e4e11a627e779592355d0918cba7e5dd5f28e28ea9818a46cb788133cef0db1a618a46ca32f679ab21793429f8609de1c23bd772be564a98409231e29babad687b854c9ca1e21e3f4f736c7f8a1947181574e143525)
(br 112
(k 9 20 0x5059d052da11a12727d58513933aca9815742b65749b8a5b02c2ad2504fd0559410b4a7e22e29c7b11a5f836c758da274b10488eb0f65f96e2de57c978c730cfd4f49505f8204368bf5a48906f17e17ea39d60db2fc5dd0f56c5b41b454a1e3ac1471cc5e4a92545e49791a5fa7e7ea8a1e60bc96743ca1a463cc51c4f4d2a2ead9fa9a8106678ff0a92fc698fd514146798ff0ad8b32fc879a69a95a1a631c1693f4ce8e634a549c52821953f42eaba4a87ea6a868878d31ee13728e3dc32a9f8cf2fc7988315d0812ba228210ea154b30574b30543a96e548574811122445481b4a933c2a87528c1149a81fc5187b33c4195219e3fc7b96628a3f45e55d204bb1230ef1025193308799e42c779762ccc30859666995a31a224518a90a93f49a8fa152644d683fa5747d53d2a4d697e34c409fa468878574a29894fc4dd5b1d65f8ad9a64a8878ff1b633c6989f8c097d1b634d4b5749aa1a928459432364e405fb42cd8db2966055d494a28979432da4949a8bc97d2da2b492a8a10d5a47696d6940c34dcb597e1254dcef09f8eb494b70b717e1b63bd251cd5d0d297d5741b54515b4d53928c56c9f9390f34d41862b4732ba8687f943143514eb2745bcae875a721a51cc4fd5d43428654d234d4c703d93911631d5d08a0ef116aea4a13948d352ecc5)
(br 103
(k 8 19 0xad9532be17d4e4eb24a8694a5d4a28ef0ac8aeabe20c3dcd68da2a4ef2b431c548b7bce6cca594715d2fa1393ccb18d321e28d0d36c1a532e248db27eae8ae9522ea11aae8d995327e51d2503695d1f532a5f57515d2fa58cd29752a689a6e4fc6da722ba5041bc6397d4e492952869d60a31a6ae8ae9522ba46da70d09c92f25f55d2969c9de2721252362365bda7574a5897af60a31b53915d2a4ef1390b13364fd5d06d234eb514c50c109c89faba614d69825d442d2f15228a246604beaba2ba624a9494c50fa4f4f108daea1855e4ac98208a2ea548d31825685185187595d21e514870ad2264887584314b3cc7f0350c2936568f2548a59450eb51cdb0a0a365bcef06d19538a1e646cf157428d6d11b0da2d646ca95145d03d2ea514ae89f8b722e8daf62ba28234cf310f4bd0d0759e69198a0789e610f1466145d2f68daba07a8682ee8daba205451944f4246608da16486881294ed)
(br 118
(k 8 17 0x8711a2dcc116f2cc2644398a1355dcc497505bd352b25b4f32d651489a8e5f8b595932606d31a5f8bb8c51fcf30ac95d3cceb13344d3702e8ae8ae8ba52c3990e1172345acd390e514bf304c880ce8da575590ba9a8c2a8a609121821d42fc8725cef0a32a6224868fd1532668da1e0e20253f454c9e93f574a092a0e61d48baea1e62280d43eaf2a285f90f4d407b254229352fc3ac9a9762e830a46cc995b4bc2fd175d41e65f8bb1d62eb220ea4d4a1a462ba1de2dc7315d27a2dc8918732e2dc312a593d2668b8a996b43c5b499a8e9a84b854d0f2dc2dc22a5e1b4224bf5d42b2778ba82eaf28788796ea298230a4345b94a0bf1362dc7b13217e6545190e0ef22e698294a71d659c1fc53a2e21d4b1452a629475a1ed384bc2b97e13628a4fd0f1822fc9a96e0a346c871cc29634cbf21e8683ad3f22e43d23314db)
(k 9 20 0xbf2b4186baa1a07f3049898a29648cba8d3051c4b94316e52a1a574fb0ff04898e2dcae9822c62da928b5aba4e53f10d29491848c3f86d27228c69a1a26a34c518a752c5049faba27234d253ccc51c90368c15b43ed352ba5f4a298a4f4a90328a515f2a69a83a9521061d4c70631523fa1e0a531c91a7e14a30d4705f2fa26c4e89a95d27a6398507310f31ca545c1d4a285d15324645ca3a6a28e25ea9a1a27eae96e04a1944b89104d4732463f86b0a3ad2868bb294bf0a293924626243452a8228a57c4d9634fcb70a5ab62946094345c34c5b8c30e648c8ba8e12f20c5587f22e2be51c20c4ca1e5e4858e606f0e628c951231fc419812ceb18358830992463f936638a283d8831749c91724626248cb4a8e4fca7314fd0b726a1b413ca7048c25ac63f895048d630f4830990a33ec858e644c7f87e9e66384c50f14e45cd32c4db054ca59231d4ae97d0aa152929ad0b192531e3a89b1b42a49d1252baa28575c535a2750d0a394b4345b925294db3dc2ba2b44385754b3f421cc3304302e4838ab228a5a43dd5d30a7e852c574a5af2514fd2729a84d4b49fa3dca508b94716e3d8574c121c34c28c5b8bb30452b4e03dba6294609352dc494871cc2dc3684d4b722e6095b4e4c536c1a6ad93f14a22cb1079982639de0a3a4a50c868f331423404597ea398a31cc31027e8b70a92ba3dca38a29251de2fc1d4929452a448c3dc75574c29fa13a868928a3939434a50b49452826159d1472de57d7d16f2be43c5b8c75742ba5b8574af94e778af94128a6383f9532be48c25491ad2a39fa169282564bf29614b5d46394324a7f90f2728698a6d851cfd28618e18e8695d3cc87818e369fa2dc262638ef21eae8698a321e869b6589d61762fc4d4c107d2944a8a91a61891b46083acc349451d45314f1)
)
)
)
)
)
(br 103
(br 162
(k 8 17 0x35a5746b4ac8eb1c23bc6b4ac9b1344bc82a468b2a1a2469391c25687d1251712b2468d68ba2ee4fcb390f1131b6565396555d1413721de34478af61a2709390b19756b45d152b698a4f43bc369390a0bb21b475aba2ce5e43e85b46286a1f44bcbab0a3c94116d2343ccf12a4614ae96d0d8b0a574c53840cb8f23150f10f28e6994113d2ba469520d8b0a5e5b9185504ba90256830a549593c4469790ef194c13b421e21e549413b4558b11e230464478b3a5285c50f176191764ceaee25c5dcd315b4fc2041f6569a236c33ad896d38a5c4a912e2e27b8858fb1ee78a5e30a564ae9131ee9c9ba1ad2f2564d10fb28e3cc7b851c5bad2644d15b4314528469a26e82dce12b20469a2d28dd3dc5ad3f574314ed09b2160769322c50f1e269843cf11a6518bb2ccd5)
(br 146
(k 8 18 0xcd0b6a7e8693d694511472a64f4f11590d68a9604b1ada6c4bc8564e509f94b3e262b5a27e1656d0b194608b384c514e2cccd0d0875ac23dcaea7e4dc9ca1a4f5a513f2de6049c87096d2b4564e519ac887590d2162ce3953f25e334c89532964f56909fada52c9c93d3c48d16d0ab1447888a15b2b214b15678868b7262899152ce83c440b3a29ccd0675d534454a1a4f43aa688c55740a73726690d1326046295d2344fc9e9e2d68ba15a564788345d513f56cac9530a351d6d07299a3ac9c96d27e51d9d0cd4f5950e4a7a304788cd0cd434a5)
(br 158
(k 8 17 0x21e11a504a3272408ef1750c899543cb387d1e45854101ad0f14e3ada116646829cbda36789521c12040f25f8b3181234a929415f3c477b0a2ea5486d3c2234c10d10fe8db0ca2ad95167166769392a413646c5b9020ae548ab2944b8ff1b10c59af1f6b09532b29796b2727b85ec5fa364e4f137432a5a4813aa175282768f71de3755d334166504a912e1e66085b8c13ac5a4558a536c5883ac60b4a814ac9c52ea688cd4345ecbb89714617b2a657cb71528791710f2c6858ef1170cb90e45ca92f61635042b44d8bf564a985d2dc6bcef46c10e45c458cd16e8dad60f12c4548dd15a2163aca54e4e5)
(k 9 18 0xd68878310ba16651d7b3c414a354569ca3c84bd632a626ec28cd14b675413224e4504668d518220456ac20b30af92367cd6b4a9f84dc598cd6948787915aac80ba385772c26297552ca98c599f2465ec3ad0097f4e48d9610ca19d26e7657b2beba9855042eea5844a7e17e2cc5d4c2af63854115919f2ce5d4c2a82226724ba959695393945d4a58cd0af94b36a1ee675a50745ac768fb06d3843445d182564c53ea468216878b8a96d293115f1ca9f95319416619434cc56947909f9a222ca5821e9b93f5acbf9ca3ec27e918b32f679ad26a89f90b2825ec2e2a588922621ea99312825ed1b0ed19a117234e530a9c80bd96676932698bb354dd57406d8c6709234fc7b9592a64c49c8cb9770b70f35dc3343c4a91462dcc530a9f93112f2be33428c4597719a2dcc515d615412b2282a99da08a4e45acbb95f07b8ed19ad28dd2d22cd3f0f74c48baba54cd51d551d6d06aad21e12f2d0a722a6b085ecdd2d21ba9fb6a0d5315c502397733e684ed2e2a08468a09c52265e5393944fc89b4a0588ad1e645cd325e22ebdab257c1ba624c8a72a993115f4fc574afa82c286990f2a632e5dc66a7e1461825b8d37145a54707d86e9633dd3f2b254c2d2eaa8e6a85dc7b941272ae92f2b254ca3b6a12f1f63ccb5854aee3dd3f05b8cd1fe9f8f751da50a093928c4b89927e1392dca913f27260b0ab6828c878eb4e41662b42b55b4e5911595a44dc4bb4a4c41612a4589d628d475d50d)
)
)
)
(br 119
(k 8 18 0x951ec3689c9d64d4c506511a37262a4a0a3176bc89f8bb26e43c3698a224ed02f25f952768768fd0b494e69c5b8bf17656c7b1411b45a4ae89d0b72964e49aa1e504eb3140fa50c528c51f6d2892ad260826a2245f93a609e26d8a2851cbf08d5147d8f15b43e860a6a1e63049293557412e3ec468a91ee5b95a2862b4a534416e4955d26a3b42c817e9f876a9622e7e8eb272ae8ae969216929353149e82945ba7a4d4ae9a27285dc7ead25843846d9916b41b629c4188715cad8bf07697e5c54b0cf9e61daa5a6e0b74dd532720872165f87d5055d06da7e54c1e69f9472fc3b5412863c56d0ed2862fd3d3344d4b6889182334ae8c502fcc124a628fd1252ba669e602d2538a33f4369d65b46098a14e4946099a6d81944698225c264893b4d3)
(br 123
(k 9 17 0x21a19424a26e7991716e0a51d6c88652966da1a254494a595a6882ea798b728605d194929828694534c7e86c4b316e1823442c21e45895343c9196e27aa1848cc7a827e9b610f2cc799a66681b69e99a294a29e20eb21e9e8584a996e3341532b2878eb14319a4fcfd36d3d1321413f419a3ecfd36c4cabaca81a21a2669b69e94a2e2574b68d312f3445b4b8982a283f42827e95328e6d96b286ca8a548c3025296d2ba15d3045fa8a7f9ba0eaac25f86e9b650c3f40b6b4a374b0a7e7e84dcfd2c2a0b2aae805f92a52dad33456ac20d119ab0ada0bc9a14fccd575250891792da7e8dd514e10b8ac254c368374375776741a2ea9c15e4b88b18db27eb6a8a5d42c45bc9f87d8a350d612b254c1942dd315d50d02dcb690d1b68786503797e2dcfd4fcac9450539164344fc4b8bf9763045b9a246817e2dd3f05fa7e91b4a3c84689b09c9715149887ea7e5b8a705da7e264ab12322e5f82fd45304dd574d5)
(br 127
(k 9 18 0x9a86098a2b40b34f4eb15a17e8694a2c425cb70b314a788bb15d2b24cca58b49851da17e2ac76a961f69f98a13717e5b8eb1691692349f93528e62a4a1765642d29e96e17e2ec5a5253152f08d93321a15926a7d98a504b7166a19ca0ae96d28ab495b15248c17c575252c246ceb2fc574b09450fb59c978b6854a8a5f96e26a3b4574929ca1232b4769025d8928b11452ec549350b74345a4e5344e10bd8928a32dd3f2362aca5827aac8aea825b95f1123144bcb68c5182768d11e63c4314729253843850b2fc314608b495d042d594dc9ea4a728918b1344394a5969282709766682e8b31ca12f514c105b9660548c15144d9612b62b69ba5e8794b2662ac5845150f5ac14a514628e11cc58ca596d0a95149e9564cc5ec998c892f18259c4ba8a59a365f82ba4ccbf0c497e9ea3650ceb374304688c53263c45385999a43c2ec608dd0dd19a1ba60abe125334728dd50c344304dd1ca4d86e8c125e49421e2fd691855046ea1a1d62da6e94b05a574a2b4e6285f9c2d681522751b21a3cc9297e1854345b54524a608bb03c4b58fe43c858872cc6e895334450731672ec35a628cd28c1468686ea7a494a2b1e0eb3145f897112304669252743745a43c93f182374c514507a1e46e9c2b18a18c142c5d0cd15203f9462c4538ab5a4d28539ba6286e9823a8a2872a7a33413d2fe0d19a6e84f5431363045fa1a5285d8d128e1f6345431433043c4f34d4db)
(br 139
(k 9 18 0x16d37412cc13b47e8ad16216270819ab687e94b574439ba294918f136ca710f03a92329cdb10f1b6608ad26c36c688dd0e522643c7896210d2c4ad25c0b11ba6689198a1bcdb1e219a729560a09392868d9b110d4ccdd0a348c5d49a98518217b2da282c29ba1ca988c157c5edaf058d5d262434c2975504a39535bcd309c9912666e8c126236d0f2dc43c18a3350f09e9826e8608d514b43cf106f32646cd88b194b30a5d446d6f1fc54d0f34ced2cc26266ced0d53c4708654fd28e5d49c9351aa3b4ac96e06c66d1b0c396951caead607ea665743f4728c51668d8ae8b318a434d35049a95b1ab2b629c728614fd1ca5d51b0fd2ea394dfa5ea585a46e90d1fa9994b51c2d297859ab6166a582b2978e617c59a369e9b65f89e96328250c4d53302ce5b993504fd26a69a160ab06888d1fa3845f18a354574ba99a1352f6cface5f86706d8d52de9a8354bf3f497116a5817e7e93d52ca08ed1e28d8305592d21da08111a2f88752ca093128e5f825c6a90d5a41353449714e6086090e26d6f34cf3)
(br 135
(k 9 22 0x27a25e166294539aa15925e645452724f4b73743f49f97e15d2164bc514a73744485149c94b4bcbf00f66aad237462a8a4e49996e7085150b3c41769791b10b20c25ec596324616617e3d80dd3c54559d2f42c1e26e4689252cc1ecbf1761e26e4379829a95f00dd8b2fc1e45d962334fd0978fd0f65f85298228c9b1930bb06620da72be05f166b3b1627246d136dc971832160fd27252d331ec4e83f48597e216344b125c4cc418732b65983042b8f1294998b326c378c49352164ccd98fe33846cb31fa26c5284d4b31ba26c32982cb85c48d96b31ea295d61c30459c928c51da3443c4c12a46683148d89a9aa5992a06b3b4629130670361acb3264272354dd0f13049193a1823746284e8b33543d862925384bb04ea4a3443b4c126c0fe5980fa3c9666943298a0f23449b28c1666a8d119a0ed2ccc11352be5d8a325c870598a2304645930b31e45652314525e4cd691632be9f82b8bb2662a6326a293f1e41ebee06e9695142726ea0954cc51b3226166d398767454c9ea1a2b2136a99633ed7f185372564d284bc7290b1f6ac8aeaa69e8ac8628f29a89e859aba26cb1a7ed78135394dbab29e9330c12b2a289995d2c69f97e19121a978b48fd1c2a285996927a4d55d2be2be2ccb495d4fd972dcdb0e11ba304086ab26e8c11661baa99da3ec26e6a9ca2a6724899c25b82dd4526e09bab2599ca4e41fa4954527270a160868e51da59854d1b1aa6e8c121c42c588354dd1822cc76a8a1663046eaa65b9b66989291b0950a90b25748698528a6e88998a39417e514a98a2ad2c19911ba34c4d513384b70575612724d4e118256523034c9a9663145d8a354c0bb11c2cd7f54c5f83855313d4fc5fb122725896e312cb88d85f96e65c9736ceb)
(br 151
(k 8 16 0x2ec2dcfd21a30a146e98e992e2ce20cbf145296d382d2518b33143f418a354734fc3f4b392e5f8b73ecdb10d1761414f428e25d3f16e7d9b67284f45391b36cf10a90dd17e5b828a4098f2ec1aa18c5886b56128a9288b0fd21ab3a7e24a514892fc1fa2ec631451765196e7d9c205ba8a6e9671e2768a383745f9da5b8f10e11e253a261ca34e61c5b858caf9ba1673746297e6d8d108907b38a6d9c2394bb1168582da28c468ed354b31a238427a0be6696705f24aada7e14637e3345dd255a4ac89752c6fc6698715959d1b2fcf3)
(k 9 21 0x2cc74cc89391c2c58730a76ccdd0e12ac3f486848c39aba5148699106d9829e9ba234eb086ada1253447e8eb1b6ae862a8279828cbf9c221abb8584dd0bf93924aae9613227096e1330e6439b32fe5ac5387581413ac730c62cd83574a28928fd58cb70306ae96e21db748cdb03348703f583356bb9251b64b81c248ca33561fd770eb1a258870a825baba10ead9e60a33846d8f30a324661cb58db1e69288b3ec34aba93513f2967089a9e2066ad21822a46689752cd108d13652cd514b19a224e106896e3345149ea962d24d98b28cf30e114516e3347e89b26a494f334c1fc4d8608971692b24da962c25b42f90d1fa998928b734c3cc9f8d362c2d6928e66d81e636c6e8ed5b492a7e918868b596134c5194b0668e152cf344c5146088b04f4db1c27e8c121ab48adaea16eac8374608d14f4ba8e1584322514ac9b638478a4a75a8e0e78f615c339c236cb58870d516e4fc5189193f384b5a8e02f9aa1aa669fa4d427a495771833569f9872f667ca33cc0ed2de334f321c399a61891e2b58b73063ed1b59c4c4b78728db1c27d9230aca7a4ccba97f3ac20c3f4730a72ce5ac8d9f63b42ba4f4b096e14e8d9d69fabe42cbf05d4bd8910fe7696e0494d6a6a624d11fa1462a4449c23543f49752c2b25756f0d388713651c9710d2babb85495930418262ab65f9a60b734426c629aa16916f24a5ad5d1251daad97e70a7e7981c21fdab2fcb7a462ec1fa5b836a54cafaba5b8c121a614dd0a92a663cb78bf34c314608a9017d0d234434a53445b9e62ba141434549fa4d4b08aea722ba3cca3a4a16124a6290d28226a898434bf644b7384eb06e8ba89cab2b78ac9411e2374504fd2fcd342d37)
)
)
)
)
)
)
)
)
(br 45
(br 66
(br 123
(br 126
(k 8 20 0x978ae90214614a2dc1025b85ba5e18c972cc2cc378532acc916a29c1411565988b324bf15d1665d85ac338a3116558fb13310606e8be2445c94618c244fb0a726c0c2519064a8418fb07926c8b2dc48c2dca59534bc2f8bf0de5d9aa282614d298f2c62862dc559aa324d30459563ec1643746b58b1454cc054998be20c575231253349514a2ba334812dc2ac2dc558e7ade2fca19ba698514b71365d9c210614b192bb89b2fc598d33cc17619d284b08a99632c2598a99166496e50c07f2cc5f992136699e675825e668b72cc4bc528a31aa25e5d85993f25e5b854c5899a2dc698fe2f8b793f25e538978a70dc08bafe4bcb333469848ca116620c9f96e1bc7314325e0dc4bcbf93f1a627e20cb70de39b6614b15d2daa099a17f312c794306557f5b4c49af4bcdd0b6b1e5c4c4b0a15629c488b34fc2daa0a46b181d44c86f162b787f063c528fe598bb0de6493f3acdb01d64b9b62ac69992334ef)
(br 146
(k 7 13 0x4689b14a33c5f8ac96e689e63bc2962942d45299e688b73ac1a222d592864fca285f8668b5286688ef5b40d13355967426e66aba7083bc5990d3126785a90d1d6624f334c50c708b9066985564a296d21a574b109f860a8a878e119a28aa58f14bcdb)
(k 9 19 0x54c87b2ab083a8954e44680cf504a9943316e2854dc530434d315d4504bd92f079a824bccf15d2c258d776543cc778799a246843c5f88d344a50a09532fe2ee5bc5dd3f50cb5819e5d8cd30e5bd612a65652f65405eda16956109fac2684a9b8a654d116f32acc8a5b1208a65581294694b6989159282978d8ad6c29ba27e52c1a22fcff04196e34ccf3745ac979433c42ea564a59e65845b9d65aa7a2c24c49b9592a61a5255392ea0da3446d82c4a33845049b9a6cf82985f8fb17636d3f2a64c49b94b43c2de48c6845b99e19e79a825657b3541a25ec699896d41b6335612d6d287993f36a4ccb185edd5342564b1953354043cb74fc69943355616956d0b589f88d28c5b97f17f13f2a64c4b743c5657b3555d02dc879aad282e8d32845a82fed996d54ca399e0b72866d8d31625985b95d1a69886d8b109b182689d6ba85642953933c7f8c116d3120bf972a989b2b25b9aa3cc75854c9993d2ce564b736c26ca09531ba1424f4c134d8543407d574b914e16e44c5745f2fc11a1f59d27e07991aceaba18b574789635b4d10b72863842825b9531e63255d25459c4fc6096e34cdb059c5b9a23ad911312ce34c4bc9f9671fe22d435c41c259cd50e14bd8507ccbb17e32a31ebb86888b2fe6a96e1aa6986bd2f37e22d435659d06a56f1e25aca1aa6b683245b81165b95362c438cf132b585b9b66a83447091a30a5b4d50d536d39574dd05b89d344ba9850da36c2dc448598bf11a2c8450b72041ab3445d8b34bc64a8612f345ed19d1663549c97b61459c4bc2ecd550d71374a50204b6a5e54c558832ec998bf0bf2d6648598810da6795a1aa16e2cd2f0689aa385431710678dd1e26a8d12eaa98b35b44685b4e12b4d696a16d32a5d4d10a19e62dc679d634c0e2b32654b730a5b52f3621b6574b69854e43fcb6a866ea7a3bd45)
)
)
(br 119
(k 9 19 0x14b3165e4ca96b514152ca8648b728ed68224cf3220cf1e6c88730ca688c90a330270a6a5683ac2e9710e64e452c6d88d9432e2d6a8a6293a0b594374c70aa61c219c4b97517ead82b4bba860f35bc87aa61774e4c88f356d355b45ec708a997746c4fccfad618530e6d9774e43ea508c934a9aaba26a2a46944fca9b5a5d49aaba2ba2c4789691b4272678e10b70ba384b49b63e81c2bb99e3cc6da961223846982ad5d28ea591a2da584d797918a3242a45d8a30af961384648c16b4cf0b1286688314cf1926982fca588d384698d10d3324b4aba5689a89f9926943c9690c11a25692a099075a8e648f11472c42969a982162314a5aba6d8324629432ba6d88d1e62c4d127525050d5f2d6296d6a6a322b09410475a4c2856d355d45a4a08928b167c1d633d415d44d48b8ff282a5aba728b58b709b8cf25e4e5530b49395dd4b0cf1465dd47494cd12f0b7236678a2a7e1e64e46457526a5141225685153f19a33c9b8d31e4608335772a64bcc90c11923348d11d790a9aea67c34c6d8c119a8d852c51a6a27eb68518791c2ae8aeaf6798a39532965152f2842ac5f8518bb1ec2a4558e504e51732e62c4394752ca31392ee67cbd9a667839857d410f66d8385772e25854b28a9f89c8cd25c33c468a92a66098a19a2da64c5b55b5d436c79a6a27e1924bc7b4d697152ccf5147d036cd3296608b6a7ea19da28251452d3524a3c4758649b61926883c46899e728324b69da2c4e099a34a32478834d3928abb94b01699a23492ad21ca9f8eb50c3cc1b62ec5b9922c456a4a394fb4f417625eb494727a5b851c518a594527ec88c2a722258b062a8e65c668c922e399b60cd2246d9a613d2a62c4b70b717e25c9c84b9926d8d33ac3b418552ced1626292f394fd)
(br 127
(br 121
(k 7 12 0x50c9705996a2dc6284f4cf156788ed1c216625cdb4fc1664f4cf1b60b495d384bf08726e6789752ca30b710e36cb38564cf296768a599a0b72ce3b46496a3346da7a13d5747d9672b21c236cb3a8a92a3611a564366a085a4e119e9b82a5411621ed470708c54943daee5f82ee678b1344768c92864b83142b87b24a20c4b97e6d85f80ea5a9922c46d92e2b29b9661c2314ac8b32dceb)
(br 161
(k 7 16 0xf625cb18b693d21a6e8e10e528c1a237464883058a1a6292e2ac31242c6e94158caf94e18a344648c145c1e2374a759c2da4d4928c119299a8e6d8334528e53c46e90d2cc4f43946493d57ca297f2d20fe3ec2c6565451ca494b693d29c324975dc1621623994e25d970608c92dca0936182a380793253d234589412cc2c42e464925182a388736ceb)
(k 9 21 0x5b856cac9ba3b5330fb1b6878769762b23346d93f0c5216ae84354726e42d750af9b317b1d6ae82a4ed102b68aea1aa081ca57d910e64350f1762d41ca3750f3b457c7293719e75a7a0dd1a23953d4fcb758427e548cd15d12a2ce9e90d3747d8869892f6728669832b2709462ba43419e9a99713642d0f0ae99e5a466a7a1a22fd330b38bb2be6955d2c24f53f28e0a131643487ac64cc0cf2c4bb0bb644b0a7e2da575450cf51ce113f2b251c728b714733c9e9f62d62ba9f95f1614cc9a87dab216742c58a8a0b59f69f94530e64d4736c28a5b49a93728e1561fc4d8b321e9e8cd16d28e5199e11a48cd10b598957ca29b678833c708c902a49d3246298919e5b8db15cbf8bb93f0708b72feac93f4dc21a998acb26a38f634a65c16e29c368b32b6628b5182345370cf51c32e648f108333d3d234eb4942ee59d5d06d89d1f63ad255b47680e1394629b61563844a8a714636ccd2eaae83345197733ced504ac81a23998a2d4b68cf18317e59cdd04196e2ac61cbf38465c74cc524a384b39b62ea564b39daa283748d0b508e394758735dc5a424a344668e628244aba2ea36d450b31d6adb2e0878dd2cc51b222243b4ba96a3c4758cd8f12fc588b90eb1626885f8f1334374e98cd36d6d16927e0b333c45c6e97ead8db2cec4a7a1c245c9e9892ce14e624b39b639e26c3199ea5a36236384b09411ca0d594642d6305bcb71631669b967564384b19872cea2a1e14528c55a960b4b0e3c53d14b1c2a296746cbf16d16e1592825b50d27e3449294538427a2fca599a2b23ec9f94b344e51825d8a38bb19a27a14ecb96d2a424a539c217617e5383199725d0b36d2f)
)
)
(br 139
(k 9 23 0xed1fa3246e8d111318228cc509996f1acab25c0da588d11231c26294e1461fa354a094706a8573865d4ed16236ca0a361ba135266988c11fa4f55f50c5194e69863ced017d6f25e7e87f08d87ea5ec596325cdb0769b643cf12cc166628e11422366c4999ba57c9187684690d374c28b10504589b62ac25b16193505635bc2a6b79820ded79311330ba9ca8d8d52de3047e8db1c2af9a62a613c54cb59311ccd98988c121c182394af95d3121ed3d10e6d96343c4d96e0c621e10e1cc632dc4f4d9a360afa8e9993d5ac3046e83927e99f46c342b697530a5a4b395f4cc46caf98733e69a824d443c59c528ae9fa8d95f4f425e3f98314e4cd4b0b690d1fa9994b51cdb2fc3c4609390972fc5b87eade1cc7090f03985b96b2a67e8d5374988c134d0b01b481142324b32462da2a45b8c918a18aa593528c4d48d88125c28c628b733427a26c4497b2628d85ba5e48ce518226a68852cb19466a8298b31561362a63550f33e518671410be12cb71592a670ccf9475ac2d6ac82cc72a7aa98ae9aa2ba5ecb49754c4a0a366989c8ed19f1ca4e4d30ce5bc3f8b792e09ea7251a968982dc6a96b18a6984bd3d2a687a1611b34c4b88d97e21a628c49393362da52d2f28e769b613927a36d0f2962362dcd30d32d44b82aca50ba6b4b38c0a621595ec449235744bd0d394dd02c485a720d34e4b091b54cad86a99f146a094b574504a3a1a0c9977565392d69a9c20d692f56451c9cada768b5867476ab29ca6a7899e0b117c598a309b0de1fc6d96f46c564bd98728251c2eec385f16967c56c6fd5d26a19a9e8fe1aa3f49752c1a63246da7a3f51b2fc504a98a302f97e5bcd32dcf3)
(br 135
(br 109
(k 8 20 0x2ea5fc49417e3947da5e1f65890b4f55913d2c657d5d0d6abe9a93306447daea574472d25bc1d6b795d2ea3ed7f54c60cac86292563c7d8a98731d6bfa8a25e15c5188595f05bd8f05bd8f5149c93f4bcfd0cf4d420c91a1625eafb1625ed9848d931464bc8dac626a8992e31e3060dd1b2d633c039b2a5c4b59faa29594bcbf0a51760572fca9ad619e2ec2b94617e34c51a3643ace1061cc42c5983846e90b5741c2bf84754c730a9961166d797f12c2fe11d531627584bc8597f515632dc1aa304d68eb5149f86ab121f646c51aa643b0e12315f26a8985892320c6e8fb0fb1066288d92f2cc9707e8c51f62cc9728cc38399231c22cc495591591c23acaea8a2be514fb2dd97)
(br 117
(k 7 15 0x13714e1e209e8a629ce3afe64c418d34943265fd370ce29cc1125326cb89e85c8c55dd1b33c1ad3122c4e12ea5f95f1753142c26e8b09252a4c906e89514ea9857ca994ed98bf34c06b1829e8950ac8e664aa62c4b32dc1da9c9310b14fd23)
(k 9 22 0x17726629c519c214b2b2709ca01b2f6649331ca42c1462a45656b25ea28e3aa67096e0bb9633544d8e52dcb301187310e6a8b70b72f659cc90629ba4fc2b254cbb933374b714e7097627a4dc204868590da22c584ca95b26e54ca5859c57514a916d3352f0dc902644598654a324616629c8d07a5484698a3353902a69b8b726d0d116608204598b765c27215ca910225d7746c54c5190b0b121631414c4694e1364385f8ca15a2fc8104da7e54d0d494322434b70694bdab25b8a92a65991308342d2f0ae95f296cb9530b318abba367284199d0c533a2cc86a4a0588a22b242d694f52f0a593d25ecb97746cd111317629c28c4496609faba5d4b72a652caf8c894b2a69a8aea16729aa16629c5b85388696e518970bdace4dc6a8b72ec46c204228890a917452a7a434e537427a294628cd2da9289b8672ce5dcd5191059cb194b35535224918768cd1ba4f4b6a724bca30598975dd1b09b916858648c51522cc4d4234b318a304bda6e4d9e216617b28a4090d2a44b84d8b32da3749e9e27d8ac99125e18f28c54a8a2260ae5185ac6b0b23143196e42c14cfb0a320c33aee1aa5385e4d10b2394668a90b18a7564ae89b1f65b97765c1022855933a4e44946285f89b15a3145b9ca1ca40889952ae89c9da16b564a98acaba868928a32a65ad354dce133c2c4608c9027254ced59c2ce9caee1ca9b94614c5dc670bf02b9533b472ace0cecb81aa2c5592a6ae872ad2226baa6eb586bccbaee8d99e57c059896255770bbab2b595f0359852de598cf14e375533b429cfb04345699e2eaa9a6e4cc2c246ccf4f46e93139410254d372722a62c46aa8a0d5564334c8aa66e9c25b80a6538c52a66795b1592a65146784c9aa6e9390cb99f5ace142cd3)
)
)
(br 151
(k 8 20 0xcd1a22e42ce58428a39aa66e81ca59b8e29cab2be5b8688b39973665b92e07096ec58a714559c3f4b30fd0fd0d28fd4f4e52dc732fc3545989518215c0494731169f878c3796b4fca351c1466b47e9452be9f8339691faa5aee708f10fd1aa6497e00f69f85730e5bc7351c5397e28cdb0db0db1365f92e0a3166c897b0c28fd28a5d91b354434e514314657ce11b65b9f60bf2dc4b817631a4a27e8685d8633742a69e8dd3c46d85151b14c2ec6d9667d99e28e14a5a47094e1631b6514bb2f617758ca30a2b2e2044b8db46c2beb191b39458cb791b384cf44c59c0e52944c9760892ed6729ccb83f4bb2dc1b6b389e96d28a5d99e1ba394fb116858788e12ce12ead8ac94517e59d1b0668fd2f62a4bf52c17e17d4714519e67d4b2361875b47e94b25c3782b49b0be52c8728c3427091b2ac5dc4d93717725cb314736cf3)
(br 155
(k 8 20 0x973625ece51aa5ac768869826783f42de548951422fcd318215251ca990d3741412fc395591b351c7304b34c5655338421a394c548cb709ca2632e6246981ed5919d4f4a5a4a0aca46312cd91a2c43149a8f660b261534949e886982584575c15fc2a6ac8b107f1722fcd32dccf3ac38449464ce51e23744599e0c12de6996e25c99a16152384868d10c51fa6684c8184b49a138443467969314bf17217e2a4c109e972314434ae93d2fcd13ac17c758d52cc2ba504ac8f3aa6759162ac102868a9040922384668284869252b27588698206121a6fd6f33c870588a121c5f0eb1aa33c2f90610d5046a95926cbf0eb0c5664f389b366458ab34c2043568985f52c1b8152bba966788728c19e3b55b2ba16712552ccf31452c5f9893547e89290d16b574e14fc1751daad99e354a98ac822ccf52caea6a1367e8cd2164b85d5690e11d632661cd30caa82b7aba2de16275897146ac82ea679d65fd532dcf3)
(k 9 18 0x14160d5d2ce57c2d201cd6f1522ccfd2c4c91ca37583028e5dc578445988b324af8e54f451c1eca085f1ca575231662ba51c5985f32e6e9b67583849e9913246d8d10c52ba48c6dace798398c38c521c30ec58872dc374728fd3843846d8d50bbb065bd6705fd77574b796752c5b4a08d556cf314e14116251456d250768c9575773ccaf838583396584384648e79e3584a295d2c62cc1fcf35dcb73ac2d67998f2be29cbb9f614b27e3c4b59aa16e28ce105dd4b38426a26cd525c14b4fce1136334a33cc159264438a2aee799a63744946a8d30d33cc16915c43afe3985bb166d87096f12e169354b09b61aa384568a334d1307316d27a5a4698ca87b0d2a662cde35843b44f5415d4b710d1da6085b4868f62cc4cc598e131236cb74940c5514528b52ea4f45988121ab48c88b49c235669ab621a5dc37ab2799d6a390b2fc1b10f226d6f3cc7d81e6a9ada3b40f69287696d2fe314868ac93528a4f52554cafade1da434adb2608d3045b9415841932de7989714a86862a8a395693ac24abf9932261532263ad351527983cc8b3554b01e21b88712e79a9648c6d9461a617cc58a35ec166cb85b4b4a4a4e460851d6d3145285dd255146a85dd3d2ce2ecdd09b17e29cbb8bb3841fc6e9b67d812e3596f0972fc1f6625b359c59cb732e43821c5297e2cc21c21c5728c4b91b5dc28ead95d26cf3177015d772fc2fc9b15d2dccb9e62ba43492a4620ceb4fccf)
)
)
)
)
)
)
)
(br 110
(br 162
(k 9 20 0x6386d9fe2d45b85b4db1a67b83dc5f4db32436c7b97631c3dc5bc63ab21feb396e10f28c5d9671ec1567b9130c93ec7f81fe7097b1e2bf96731c21e5bd592a60cc9850bc599ee3fc5490b20c65c4190f216c596e3882ec518899522cccf10b2dc33c5b8bb3dc6395a14a1147888586d2d44a8bf8b50ff2de59c89af62de59d0b2da639320951fe5b8ab0da2a48583ecc92ec1b4c28950b71c4c70a918e1fc7b8b736c76982978166bb8c738a66cb599e2dc6d8c18db2967f87f9cf2f6b38ae9671b69f8c79672a652d2f46c1767b85281fcc7afe27eb59ee0970fe304639ee46d2f28e05299231d2f0ae53830463a5e1462ba1e6d8978f61532ee8793f08130a5a4c88350b19672044a96d30a5742feb795d54cdb3dcbd96e19506a3241fc6494a26cf71a65585b82a836cf71f7019332ec3dceb0b715651cd30254ab3c62dcf71d62d6654ce99b36c4198e708b5887853ac60fa59cc71f697a167e8a993f1fe34a6742dea9b8a193664d296f655690a585d8c91f136cf72169798f06090b66436d8f3fd5950c1bc5d8235530f687828c638620f72643d88a1b43dc3d9162a48d859ccbaa6504fb226678cd8bb31a5b431c614b688a1b45499e9785042e97d61428c67b960b72942e8a92fa29658cfd2da59d2f09798f16ee39872ce5fd0f36d39)
(k 9 21 0x16f2960b520454b2a315411670c0aa625e45d4b5a58506d8c48c11993f54718f58d692d61a63ac7fab616f7144bcc13264e4b5ab20db1c46489793225e6089fad64e43847d9d30731c410e25c735fc5d05b9c5264569891592ce58cada723044e4d31d442c3d8ad1a62ec451391fa2b4608bb0c7ab2504b71893fc556146784e4c496e2b40555a4be812a5d8c7565393125b868cb798931c996946958d1631761b6cc8b70b5b022dd850b4b0a649fa14721e3dd99334a50694b714e2a4898eb06d31c668b794734ce10e11525ec8b91b0adb12d2889a72678ac85bac685846ca38cf16ec49fe1a54bd008c11fa4e4a1baa5a8c0856ab20fd08aa98ff50cb193f6553d0a9995624e28ad18250cb59da03852f18a2d425ea396e2b654d6b654c282a651c879b62de4fc6290f3244bc5b991385951532962d5853f460ad20c9b2a714fd16e5ad7d0b18a595b614c6a829c804ea5e33569302ce899654c28a1ad618a45d395650d03dc60a5eac9692664fca09630b31a6ad850c8d8c119a7f8d32162b66943ed2f38a1f69c99e0ad2fec299538427e4bc7b9c226454d0b3f434ca18c11763aced2d427e8d85b8ff50c1592c67f91727ea19970fb4e50d03990f36c669fa62ada27e1b61eca0a72038aa656d0f2de4fca094b2ce8d85ac9f94b30a7e818e7e9c25ed1b06097b1fa34c7508a235392541813265ad3d1171b61b6bfa824fc956544fc3848b97b46c22e36c558ea33c2289906699e3ac5b91a9c88b852cdb43c9f85b917324fd3155d)
)
(br 112
(br 154
(k 7 16 0xad8cf28c152678fb059ab26995a29434cb50a58296548a333c6995a25452a1e0a318e9e9473fc17631ccf3bd2509e95357414a879174e56b07f8b531c648fb17634c77a8621e30a1ec8795f24654ca39b63ecfd0a5aa634cf3)
(br 146
(k 9 24 0x2964bcc781b4d099d604c2ab65ac4e55f4f4a98468604e4818a735391e760577079a7285b32684cd0cc99ad283d93319e28c3348d8a5235d567428e5187b0b799a2059d6540cb9de36c798b31eea5859a6614620c799234dca999ad682fcbd8c73d22d45292a0f62cc678bb6b53d02fc778cf1b5ad32a022b5a668b52724095a2166b42049c96a18ad2afa1372fe26ec993934a46d3d39a674beb0a26e31c7596f2f654ca383ac5197ea5a1aac865cbba7e0b72ee2ad3f4cc755390bf16e36c678c71a642c9ca7a23650c1eecca7261486ab227e48c5bceaab2a384bd3f2721ee3ad432fab184fc7f89789e8fd614cc858a7e638ccaeee990d28ead8a3aa6b6860cccb4a6143326155b674c697d08d94b14a6683dc9b81b54b33ccd6b433cad102614beab2bc8332c78638d698d73441aee5e431c7bafab18568c69ad2da87852d851de9785bd6d51d531795ac1ec1ec5191a6142fcc28d314a324eaa7a35a61433c698bf1b42295aac831c7ea1e4fca3ab6a28668564cf30636c75a8a306ad8c38b72ee7d4d6aa60cf5dd4b0639231d63ec73cbf98b2f2d68324cf235770c72eeb5a7e11b4fca993d57c21c5b8518bb0b73acc519a778d096f21e3accc94b19d4f4314d09cf3163424f59d6b428c3689115234c2eeaca1a3f45dc33d233346b5532befa8ac95f2d635a5bb4a9b82b5592d617f39ed6aee1463cc5acd3234f7137302614868c9a9656c39abb83a88d3dd455f55d)
(k 9 19 0x5a4528b489b91718e9c8bb897a724185f53962cafb0a0acbea5f5852beea8a98ac9f935e50c5f58b0d37353965426e45c7b89793720c1a63ed3962cafb0a568b194b2b632a5a8a504ab4ab48ad9a12d62a658c9f836ce297e3254b5a585069aa652c5f87053756d390dc9ad0dae08c49952a6715395e4a085f85aa8257d7d3f41592b657d394022d257d890b1075abe5a4ad9471625f8d33f4b55b41a116f2fe4fd3d33aca89f95f2d21a14e4c9969655852555d0f721634c9c8b58b729616e6d8b58b68a32d65f8b58de5bc1a6588571064ccb701bcb75bc294c7a1e6d9ee19b3245f86d88599558cc74bc63c639770a09b61ee55aba56d3f0a512a56c25eb4ade64c5494b51cfd5143f44bcb597e13f2dc2d452cae9465f9e617e7782d4ff1de2dcbb07e92a0a52dcbb1466d83cc8b96e2fc879a607a4bc5d820cb595aa28a533ced0ed0fd0f69e89b8810e29021ecfd1da5a8ca94a05a53d254a38a53f5a533433a2b55d07a50c5d8b50ae8c72968d9470b70b714a878c1ade9c8ad5142ee5049baba124a199a6285685d82b23ecbb15448a5e1372ec3ac5d90f31cfd1e619e568899431fe3cccd0639fa2d25b97d694a51a125e2942fc6555d28212f6542942e97e07a5bad27e81fa39ad2c48654c71a625e1ecae96e3892a13f31c0e64e9d51765b8ad05648baba50ca38a30a352d9d3122b431c5f8ad334f33150d)
)
)
(br 109
(br 118
(k 7 19 0x16e7790f22e4bc9a83d8698ae830ae8a7ea095f1a6778bf21ec5859c7b0bf5048709786b43ca1ac628e54c879d61532de57c2f92f2dc4bc668b73bc5f8778c121c4bc5f96b51c7374c19e2ac21e45c751324b8873041821ed4526a5f8cd14a448518ef0b71e61e643cb310f3ac4d4cf2a4528ba8a526266b221e657c8792f2868688794722e50d23)
(br 102
(k 7 14 0x6ccb68d33cc5197d33a1e6ca84aa723045285a4ef0f62cc918c114a1fe51cf31431a6304f749425c314c714634c25e52c5894150c699ee86814c811922ac52816f4bcc9bb6c5859a2e0e67b92e0731824b9de0b4a96dc9471ee3bca70f721e4bcc712f2961661ac970be99512a4b9de14b6e4a718ed9848c5298e2cc32a28c2ea2e3dca758cfd)
(k 9 18 0x25c28cbb50caf82d252d7527a54ceab5a2be34cc094b714ae8d6a4a6080a9174c72463ac3d8a349410e5f40e69e95d15626652cbc95951c75494c12742acc28609922c54510d0c92a62e4929e63fc304ef4d43ac17686831ad28c7434c150c4f428ebe9692a68696e0da3250b28a1531e6638bb4d4a503dc3994725c438a33042865f4a28fa528a91a67882c6baa6a16328e9a95928203a87b49497122b68da16d1475f45d0918f642ca98c94d49d1c50b19629f95915352cbe8304488733bc79a6aae83d8a59e6494608999930564c73cd6f296a3859d5343c2ba6394b1468ba1a0a31671ed2501b56d4957518718e4fcb3a362da675430ce96d43cb3a72a298a05fc735bcc79ee1ee51c5b9de57c17d0f0319630c71cc2de43d532c61762cd4b3dc950da17e6148909297d2950d4bc21e574a293f2dc778518971d648d470c596343491a2e3d84487322e48d0b1351f60698fe28cf712f0c60ea5992e033216608ab31c5f8e610d1764b8a391706e5f8a707f1f62fc2989931ca50598a51de4b85297e29c6389626a0cc0a725c608ea17e29c4b94a9785286f102655412161ec5f09eabe3dcbe84e8a550443c8ba161ed6316f31e51c3795f27e3bc5f87b3acc90c71562dc25c638b70ef2965149a8fa3ac5d04bc9729611c8b90f1d48905a2864fc9aa460ef17e3982c6a2a7e684c2b2207b6445f0c728e2fceb13f28e5045391748cc92a40fe28c4b89f86f12e1fc3d8e63a82da7b95f27e2da778ea7582a92526a2cc538fa06d21a4b94a58857d1711b1460dd0f17e3bc32e32646d6743c59cbf04e55325c919310af9f69f98e51c65ca39393bc7311716728a52d0f58c57c5f9d31692be09a515414fc51c7b2a631e4fca39393bceb314fd)
)
)
(br 102
(k 7 13 0x16f1253dcbb892a8e679171750ba494bf1170b518223456c7b95328e26e51c7f98a57c69a4a678a53c417546ccf19d2fc54cd30ff50c2fc43850d4b2362a669aea7980f322d5d2da2a4c514a6085f85746285f2de34cbf3cc5d9fa7686488111a2542ba204b104cca5ad24b947324664d68cf8f71fc1e65dc7f52ca38a30564ba9ad1754b1ee9799e08d10e649829284dc3cc870a09372d6ae91a628953b4ef)
(k 9 23 0x3044398e2f8b7136b78114c12fc17c3f8a38434b12fcc5027a4696e31ca990f17e4e89193d1234fca585b87b2fc15d31c378d312e2fcf30bb9692c631ca99335141623aaea5b9ee7e862c5f9ad2ba17e43ca9116928fd314c93ac3146494728a1e660889016e62ba652c5749997e16ec8a4a14517e4ccb73f4699d6778ad83acb111a3bcc53c40f61cc598bb3fc2cd0f0ba8c527e7997e48c23628c7e85716f1932624696e8b811a8d8952dcb588743c11b2861ccba90e609de16e0b728e79a820491827988a5f9a67685bcb515a10e26cb78a931421cb4a8e10d0ba24a52aa61ec4348d1522a631c3d81161e87b564a995b15b4fc7f9471527982349b18e2fcc116e2a60a9a6e1ec8b15d31d5917e52d250638a91749ca8a62824623525314c93ac272494469d6324f70fb1d615b2bebe89cb2a1f47f17d17725e6553d08a548265632f62ed0b13925e42d450a39fe28c54c4f54b3ccb59394d44d44d4a9947147272ba9595b443c228f31220871621ec5d4955d0ae8b4a4a2e97b272a298a1462ba6944e54521c4dc9b0c11228b91a1024d44d57d09a97d25e31cc151449449545634a53c42de19f0da5145d52c698bf4d40f331c3188318234d252f63dcc90368ac9752962e88d4e404b8a328a2eaba164514a921c2da438bf3ac1b49149416f1a62eea5a72438914d43fd7b314ef0e990d2345d553145246434c0a1e27a9f825d5b2b254c19333ab39592a69a8a399726e54ca0aeaa580ca7598d4dd5d075891574b68a596a2953f0ae95b4fd6b3cc57c9893d28a21e574a58ef13d4fcaf95365c514778c55dc0d32d452a7a57462869a628ba3616d0ca2827785b9672ec598bba3632ebd8539ff32289a8a21a21a2cc899763c4a507995257c5b9172d52f3b4cf)
)
)
)
)
)
(br 38
(br 66
(br 95
(br 154
(k 8 21 0x858284db1c23d836d5d28a1d6a390b2dc51c9190f22e3b4778e508d16e699461d610d39e758e558c3ac85ade2b61d636c5197b564c08648ef1caaea7a1d6a382eed3a1e28c779471b6a5a4a10f24642c7d8db5647795f26656c3bc6da962daa383990b1ca384fd28abf8b893d2da58c36cfd16ec48728f10e51fe51c2ce6d94752dad27a1231ca36c7b66c5b486b1242d7514514543d6b0b1a1e42c43c89867a2ea595f14b1872f6b896d2dea380be234b699e8791321609713a879b6a29aa0cf0db0a333c59d856b43fcad8db6246aa9614559cae826d3728ead9a6051ab29b94709baba56c8d04695b4dd9b3acf30f1296296bb8b719d1da0599da6747d8f133c858db0b73ad591771d6564d2aba1b6a5a1e57c0bbb3a678ef28c7985dd0f2c636c858f3564ae95f45d39)
(br 106
(k 8 18 0xa5ad257c3cc858db070b3a44c4d8c50b72726990b10b2cc6d9ba0ce9c23ccbd8c5344b891a1e61772dcb588b3dc2d2cc97151c51c6d1661a61f651c5b8e626cdb3f42cc2f67990b1b64e86d6b414a679131b63cced51436cb1856cdb1eecc858c399b63dd7130a3224bc898a3ab634e4fd631eea2825d0f2261467986089936ced5b43cc7888988b90f34c2dc3989b185294db14b3cced16d334254528713947baea2661ee48c76a7e13f28c79ad25ac9c95f2c627e5a4b193925e3b5412b2079ad2a595f0f31ee5ec5b539565850b4a8e4e46986d8f71e634d4b5d50d)
(br 118
(k 9 17 0xae9452ea14b15d1520648f6d68d685f2c6bb9892dd3d0b51460518c12d5ad4fc9eadad28ad09f9e16b46c4f482cb5a9e830687a7a70d5d654266a38548f69caa08d695d305755840a92da2f88b09726ca317711a2968b9a648c1c25b42dcb68f6bb99b13f60c4ccc18cf57c919d618225c5b85736c14b45ca310e2dc4d8db3bc0b2394ef28aa0a721921452baa088d3221529e96e27e51c64a4634c878334a33bc1473ad410f6264db3f456c8b85749eab69b82fe1ecd2b5a19a3ac70aee4e55d4fc1d634c51aba06997b6755d362c29755042ba9fa8a2eaa38c294502b58528a5fc5f574ba8a09750c530a5fcba825d775055d2840fd694d697f282ae9753346256f52c28c45ca39a6b587e8514a39895dc6797b3163fca304b8cf17c25c8734d6716f05f3ac4b838486a9651577564f30baa961522d46689b0861364582ee668f622e2f88b09ea2e2dc9b28c34a2c6aca7a56c9c84b84bacea2845d6316e1584fd632cc584a295952c2dc548f11ccdb43c30e45ca094736c3988b97728e5188b44c43ca297b09b2da21e60cb70ae2eea39467f8519453bc14652d3f07094552c7f3cd2f)
(br 82
(k 8 18 0xf12d2324548ef1d62e23ac2965bc9c9a25e4549c23bc8d0da1de28c5485a59d1b98745a5753da688b10d12ea60a7a15b2b23ac929a25a8ad0ef10b1de9e99a17b2be3bd2f17519e3acc285b8a2c883fc679852ea5b8ef5a47b4b38cd1b6a09ca0813846881d6bd9a236c77a7a1de36c9d15aa28ce9673361472965659d15a978688a92f69c84e4b70b725e316b49fe0db2dceb10b7b45a54513925ec289c91b1b651485ace9e8c485927212f282549661b6b39ca6e8878ac9f62827f8db2723cc6082963acd11b6d282c257da5144a09ca9e86d8eb0b7b3a584e14950d)
(br 202
(k 9 19 0xd3272604b882d236d9d344588b91924e8648c533a569750a39d60b14fc9c9a213f344ac939152628708c52b56d0d31d621e59d1b0cda363856b1d930a9caba2d43cc2dc5890b25e302a38508509ee34c758b50b51161cc419624a89196d2b651d1715d28a31e5149ba824bc574a094728a1748d0eb2c4a9384778918b70f625c12e5b87b26c7584fc7596e26c3d9c26d82a4f32ee282918ef14136c1ee7256d51c1774fc1fd412a4e132451c45c859a65c9fa0419d63bc6d992264588c197728e13f25c46d171d627ea39b63bc5c8759a67e8ad0564ba95b3ccd12d53d14727a27a564f31ee5747e8494f32164f4c90a3879a7e15b28539494a084dc3d8591424aaba7099a28242c6248585758b6cc3fd674f416f1b67f93f504b386997b3129ea3611a5ac678db27e1fea0a8a1372dc458c28b398527a3acb70ae9612dcb31167b870a8e13d2cd171a616e858c487b1414fc58c99a2e51cdb3f433a7f8db051ac29e8cd09d3f52f3745a41c25b9231b61a7764352709a71deb08b18b31de7ea821fa674b5a6e5641f63ac779375043848b8db69539574ba94715927e51c7e87586da8e4fdad494e5)
(k 9 20 0x2c2564db1a234c18928458b0a494e128286826670961494cd13a10b3355d0e12c216934a8daba494e506d8b13944e90d0e524ad28991929e8708c513a2d5450ae8f71825c469b5a19238459ada14b3cc26e1a2a39462ba549c22c4608d34342f628eb69332045c55d15d3bc5ec272ad94b32251cf31623bcd12741472be52caca1a688e12d433a758c11de694569ad0c10b695b344f32d53d0b88a9086ac2574e11a6929fa1a633a1475b4b88820ff26e7590b564588b694b6b4d109299e3cc69828d253850d03cdd5344698e10eb0c19d63bc28ce14fc9c80e664aee5654b4955d3140f33441e6689d628e698332a395d28ce13149e8314f32741f61a22ccc55b41692b268b5a9e96a0de2dcfd51446c9c88b0f23844bc2c8d13220e119e42d9d1027d5592e217146c9c9a9575451fa272868d2a7a6e8b09392960605a51621c2d995f565f514b1feb4b3a3f42b41e99d10d1c2688b71fe2c5ad09f867a96fa81ad314a3152678ff16ed2aba7291a0a91a63785490d0a396d2b24f4c93ac678d310d3042d24f4f31de1e63850d345250cf1c26e83cd3d1823847e9452d4296ce8e12b20708cf52c9fbea6955d3943c469833c589a20a1304db1a616234ce14344e8688d32d428e584ac8e1494cd2821a63244fca599aae83ac6996a614928c94f416a1e2979d54f4609612ba6e8ac94127a754ba8598c395d2c46da4a1b63852f3943c45fc8d8d32d46d89d515ad11422c7992f1c26746e88359d2da3747ea8a2d421a272689690d121a5c454b3a0cf1a63c2688e1684d4abaeaa4a296574e50b71691b6978f31911922d419a234918f716a4cce1068a1a75ab22be2d46490b2c6684acada9284fca5bc2ae93d1ba0cd1626242c4792ba0b73445895d23478a4a728a09591592821b6a589516a9781b6a5a1a7996d0b54958503cc97ad257d0d3123fab695d282ba82d2ce9852e225458cb4aba62869a7a275456b45d)
)
)
)
)
)
(br 91
(br 119
(k 7 15 0x2b93d2161a2a286949f98a334678f22664f41fe728cf0eb1ca709f6b48bb96927e2e4608ed1d633c8d04b93f10f3acc518233ca10ed1fa4fcae8216a9a1e6692f0cd4f5370518f31f6678729c21da3f4db0a32663f4ae99a20c3948d0c78eb3147e9422ea3145687d9ca4f46d8e21da3f49ea6e42d4102364f4593347e9363ec7b854c950731367e8255251fa1ccc53ac5a44197b3ccc9)
(br 121
(k 7 15 0x145141102b49d619a2d47688334c33c3ac3acc5af26942e4668ad33cc79a62ba3f4a0a4616a2de7e9927b813d30a314baa82ae87bab227aa9891936b783f8a35fd170ba98f1595bc2462d44489722c4099e18a26ce13ac28e2245688333c0cf2725d475a82aeade69a6e2d21c2a092326e4d4505452861d627a50ca2962ac9fe27a19a869250a31fa3ac324b107e92518a758ca9a246aba0eb1c24dc20c599daae90d0ed615412865153f)
(br 117
(k 8 21 0xff16a1bcc18f654c5892a44c2ba6949e84dd7530aa089baa67693524a3063dc9e9fa1473b44fd5d00724d9131ec572ea9e85dd5928e50d3517f1692c246d0f2be5bca38f754c5892a16222627a7e8a32ea2665d5252841fab695d1ee4f4ba87ea6a494b32a43b2674bbab22a64a82ba7a27a14127a58499b2a7b89b26a7e902648a99472820b10fb0f2a09fe43d750929614dc7dab27289f8d69ee5643f4c59611669e93309e93f3f58513f1fe21aac9131ca629ba04fca393d654469353f4c921a5c8468c288d3741ee6149e9ba5988b0f6254589821ba0c52da4f49aaa6878a9abe51c48d3f05c942644b107e9452ba3745998aa09b61431c2324baaa663c9b9771af26e36d4713d2ea58489abe01acb7966254ed0b13847baa657c54ca299736d0f34c1822942b977282868a911a2c426c459da3245a8e50b107913709215c6b22c2c4a09b63ec46d133144349a8a52e4cf)
(br 123
(k 8 18 0x43421a5152f162609410caa7a1e4588d32a65049199a3f40624bd9a2b094a13f1e7362689e958458559654625ed1611a2165ad0c9981654a9baa2b2204a0b0a9e8aca1a0325412ee2dea99facaaba1a528c5993905199528e9795317114a2e9b615d234a08a51467fa8a6e8d28ca97b28aae85d04194634c6d9fa6b42824d8dd3340d1144830f22845a8fb1a69285fcf68b53449294a70865459c98ae22cec28262c29773ec6d89b1ba7e84a8d1028cdd3220f4d11a56155967434a26c9d6b5450db16128a4d89f9a2b69751310b53224c57527e2ea56585434d5)
(k 9 19 0x574a29974fc0b8a5eb3953514ae9ba13f3f499abe25e3744b96f2be6787e88693d375170bf9469184348303794a21a5748d2cc4d84186493521a394548cd2cc1468693676828d0d1da6a85749e9462a42044d9ca6e82c61188b89626a4fc3454526c28a2d46e9a222c8328ce101cc7e9894f49f9ba0978e51c26793314419e4d8ef9233147909784f12e7687e92327e628c12841c29795d15d54c5853f6bc470e10ca9a54e49993d0c50d669443a8ae3839b6631e564d393d27eb18b089282c9da3f49fa5e6240e6358cf54c9b5fc4d4ae9791665641fa6a92f514514af93f3124db2e6da1e0868fe4bca30ce46c06b2a4b394722e519da08694528e4ccc113d334ed133504919b68984f4b192f1ca8781669e9532468799e4cd0b03f49e8cf504a9a162be5ac6e8b12160375a112ab79696546146e95f26233ce515d30a57ce15041c2b79b331633d53058d311baaf9af50d1707e9635dc6d83227e97558cb5a8a5840bd5f04727a0e51da5bcb32d23046e8e112cd983b46d96626e5bc668db374730e121d5343c1892dab08fd5bc4cd5f19e1da89a8e6984383f9ca33421a6e835a364943142f8833841663f8ed394a308d2821ba394769463049b020d3728a87a167f830458c60c34559384679752162b26da8a1591a67086989b36d531ca0a29952cce389cb2e6e8699ca9ea1e032e9e9ba5dd591c239428d4508b54d0f0b68fd5142d654d4537472a369784f4dd2da4d486895145304598a910d2ba3844a8c926a4f45c946123494b08aea823449a82cd0f4f4e53fcfb)
)
)
)
)
(br 89
(br 123
(k 7 18 0xfe2961fc20883234f314535a5b49e9e227a8b8929621e26d9a228a36c4c8b13047e85a887923027e40875246ca92e284fd36c7899a09706d9531fceb6543ac3f8f11fa5a854cfd334c9066a7a5141432b29ea5e514668fd36c6088d1321612a6504ac83994a6153d054cdb12ecaaba649ba0c78fe21ca08991626d80fe7e9b621cc934c21a5146d9a2334698468a519a7884e4a2a7a34c8695d374cf)
(br 103
(k 9 21 0xa592f0ae95b14671d3f3cc6d90b0ae96f46cb59fe34c1461cf2dec5a6a2a42b23d8fe09a9e22a46692f1fdb352c27aad95d4fc13d2b2869da574929350a33544e46a95d3744d4b19591aa78a1e34c918788d51ba3cd0b13d27e3c4799fe9b83149a8514aeada1b4514a598a2729a9da2a65b4b49633c50f078a1e7d8f314b0aea36878fb4fc26a334234378510f27289a9aa152394dd09ea4a354f143c3c4ff0aea9642cf34dc27246d0f34d770494568db1ca3548714c23843a5e1ca3347b039478a4ad396b10b4bca58fe19d4949e99703544b0f687a6a36c3cccb9fe5eca316309f86287b43db321c3cc979f625e859160769465150f2d63ecd359c3541353c472a1e14a79aee5bc3c421e6e9aa3cd670dd1aa3342946e9ca36d2f19c07d9e22a466a967984c4c992f5ec9f89b10e1452d2799cf25e05496d3cc3cd0d21d3f0f35ec3cc9b6cc8b0b39e6918565ad27a674b397709b2ee9f9461e64bc26ca30ce6d83396b34c24a5acb38a32c29f9fea383aa9e9592ea11a7556d177136a99310a3092204668db4e415252c6d8fe33429658d0f28c45a5e0b194634d0f2de334389aa7689c85b5392d69a8dd3c517)
(k 8 17 0xa19350c91624bca59353f42de79852cfd4bcd50a59aa3046d9da10d2ba7e9ba1b61e69a9e242c64c8d8379fa3c43b46d90b1fcd30d51da4e41935149f9611a7236ae95312f52c51b160e531448c8ba6ab181953246e9fa3b4689024d8354791ba2941ec8589a9af354f103c44b9326a9da439b61aa3740c628d8b0d558c4d88587b1461335b4869aa439b67da1e2fe28cae91b13536625c5899736ceb056c9b95d19a6891b1fc11a2c4d125c5186e90f0a0992264588c50a3266514750c125e50d0b26a4b9670e196d28a9f825d614cd47027ea398a3ccfb1ba43c28c9994550450d0b21cdb0c90f32865648d83cc5655d3b421d2514a648e50d13745c815d564c94948d8f33148d0a18bd9433b4528dd3243246d98aa084343798a3cc688c92c4234c13acff)
)
)
(br 109
(k 9 20 0x18a3045c8608b93bc28a3f8fd2de978608f30c1172778d345c52c52c919413ac698182a593d43c69a2e2962b99e0375ad0869423c4a53052f282354f70c519a2e413f59cc519a1d65ca8e45c4bc0a1505953f421a6a9721fa3545c8eb21a589ee117314378f73bc1c234c6285920c21a508ef0a0a7246cc51928b81eca098a2c42c464a5ea38649ee6794614637443c3946aa7e2949186a90d2467b8ef0ef34c6797228a2821ed3f21e48c3eca095314134c879de45c28c5c9390a31d652c648dd3fc8b89c93f22e879366290e09ab22354d10ef07299a154388652c468891058887174768d55044bc7d8d5694c506a8870830b2d290b314990830e26e84fc8792f19e3c8d126c3349d0ad95d21a3b43ac7f8fb58c434768831c421e1c4eb2c4c51e22c620c1faca9ad2c4cd0ff374a109b0dd3fc4941852ba40b2a494fd0472469a8951a23543f47f98a58992064a4a688cd21a5283725749e8ba494a28868c5265ad0b68ef18a3d8993b41ba2295d1d41a29283c4453b48694a21e6a84a8c5122324b130497)
(br 81
(k 9 26 0x5c9ee26a224264468c53cc334ed3bc3ac6e8d522e8783583cd6714128e45ca9aea27eca94225e6e8d126a4943b46490f2723547989c9d6272384248a146c22628254d7f45c4945092f0c96ad4708b1591c2354978554343687d19526a3cd5d1ba9b87f84d4911fe1a23947f9c2bbace3589790d064a1e5485e11b1aa4e4688e512c51ceb0bda2e51c21e708ff59c6b14c0e543c9727e3fc2c652cbaa4a1252353925e35444cb192f1252ba4e4b1ab22b244d994346ea6e07b0ca758a59fea38574a98c928e4e4ed26a3547f89a8d53c472a2e4d84d87b0de25c12c7585ec6b1364682448d12e24a648f66887586a9371c23247b1b43ac4696722c830d32ba3b4a09370ba9532c2768a9a6a494236bb953282aea9628a3b4b6a5e7798a0ef0f60ba868ed0da5099a3dc234a504191a10d2ba5a4a29c224a9a89a9aa8786a93548c648a092f0ca46c3e8d51e60e51a29b87592e15c8b88b916418488928f35743e88b9475b41e446a1a1e6384cd04584e4bc44c138ff45c0a64bce525c431acc516912e448334b68668ca6287d112778928438ef0e14d4368553147888119210d384408f11de669425881ad3aa7255d4943253543c1c22250f12e48ca09ca13508d43d3923669808d574e1142928833fc50411b15c6f10e2347f9524d43425d50f08b9c25ed1b1174e4813b452c4091b27e1a620c2f9675ec918893cc5ec6153924612e8d8ff3740d6688409ba45c5486d3dc08110e768830da5082a4a086d28426aa5a6e34cc53bcad079a6a08b22e8d82a487132979da3345b49a92519a70858d0d1a60872a49b9d63347083844b19a3598a1391e69a8d519a35a9e90d1f44bc868d514a21e18a9b94716345c7b9164183b535152448929c10fa35451d350319673c4438a51d61f424a7a13924a759751aa3dd0d3443249e8f711a0be384469521b4ad0a90ca89914a54a7a316689ad139434dd2d4cf)
(k 9 19 0x4f47e98f5bcbb88983cc3791b2c44d4789922a66a8ed1822f8568b91fd17079a2e1723fa8e13d0b4aba304f345c3cc7f4dc3f499864a86af88d85dc63060a8646c4b10e1fa4ca2e0892964f4b90929626684495a304f30cd10e769de1021e277816a354868d63ecd10da2049a90b05699a779e60b51023951b0a5494162294d1142798ef3ac1aa46cc50eb21a5088d8cd21a354b901144b3bcc10324378ed12cef1ca569a61e21474d44d44ca7a5a90d02953d28a5a9353442945882f3046a8a589f8eb25c9788694b0fa384494eb51c1f470ace6283cc759634343dd450f3574b909c90d2d4dd0e1a7e6bcb786957f3ac6998b0548e11a53ad7f3dc8b85a47b85a90e7990f2c61da1e6629d61b125e0dcf31d65c90b1ba9b843c7d8879634bc26e18a9f92f6ccf321cc5ace358294cd28a3ac34c7d8eb23619a3b4e125e5a8708ed25e548548ed0c63cc858d33041ee2949a9aa3acb905d32a4d47290b13d21a529a21a66e8be18a3dc2824dccd1527990b066962264548b934c66ceb3bc8b034cf30de1e63045f2845280c117c97a1ecfa1621e12f22e87a16b18a089c9251e69b8f73ac14b3bc9a8f73cc4bc8b8e51aa374778f342c28e488c91326981ec4c96a2c42c4f33ac9720ccf08711a3547b876abe2d23043345093d3cc439de2a687819478877932114ed1921453bc458ba1163bc8d0779c23740f28788791b28e3582487931443d3139460822828272a363cca390269834481060a4a469ee568d50ba9393942b89299a14522e3bced21a3349293d3046494a075aea4dc8733e52c978a58eb12f27a494528dd4dcc90a58fe1b444ca593f1a69b95a1e260821e8d8d33249c846c698e52ea4d4812b43c4c145c0d35bca5aa64bd4719514a7b9521520a393d1a63dca09d61b4f325e868a515a334778a28cd354b933c9b)
)
)
)
)
)
(br 110
(k 9 20 0x2fa4c93907f8c4a5e50c99272228e11529e84fd3d0d1a0d4f4a581826253d1d5692820c14f4a0bea0bfa7ab1941296bea5e16a264d2863b123051b070afa1b60da708ea9c821a9c8c115a3a8811922ab0a2be694564a095f147694b72860b50c29788d8f718e28646c5b8c283d205a56243dc7584c8ac96ec2a722b53d2941ad5a4e48878eb4e460b0a694c50a52b619d30a6442ead2c4852ab22642a6a1a7aca825e6044fd6b7b45ed8902c8991825a8456942d497981286ea8a532a9e8c514b11b615413b42fad282dd412d26284f49fb2a5f5853f42824fc6089946c5f446a721862ce3c97d3f43dcaf93f060a7a3146793f2fa5051b02fe4fcb318a1b4e11320b31eea997d36c754e47eb0a14113f1e46698acaaba08596e2d45d0c7116528ed08b23612f19e858e131c30a639b62fa50c8d9a618e25cc58f11b650cb59860c71eebe84b9da6088a18e43c6645984c98e978aca863325a4fd0be98e14a6da7221630ca38f722c591390cf18634c7e9321a6304ed1b434c186264599463c45689d0bf9675ec858529c263a5e32a12f2dc294c7564c6a8609798e2d631c709eebe8bb95321630d853f48106799d1faca85b8c13b40cf3ec8586d98e3b52f1d617733c9788d16e16e609febe95204696e598c71b61772825b88d3f46081464f47b8db18aca9fa4e4aca1e1b633d3f57545)
(br 112
(br 126
(k 8 22 0x59c5dcf32363ac574af9452365b8db0618b70bc918bc9d616e30cdb0eb1b63889a992a390b2fc6149a82dca919517716a2554b28c2a43b45892a1662a4b53ac9a97e14666812a7596e6990b4dc0a3a7e46caf94b3ecbf19a30c2dea394b2367990b4bc0b552cc29351b65f8c319a42c11a2dc6696669a2e12f29642c6d95b2fc48cc316a33469a1e2ba3420db1629f94725eb69a52f24f52513d7545a836d0f51434236c26e4fc9c9c9614d49a5574bc8aead24a8878bf5144f454945274204cd0a930a4f4b565428a3c8551522da5a85a1a6494664a28418bf16e2a49513a33416ec296aca8ba28abe8654d2aba2a4b19391e643d3531c0e61fcb721e34a0b143d4512312f21e418a992f16234cdb0811524e8b56542a42d04a89d6545a887a8a2e8a2afa638548488792540e64a8b51365897e1252045a97d33464848c4cd2528a5f8c9234f7)
(br 146
(k 9 21 0x564434c71ee34c5a8ad90d5f4c69791ad4f431c3ccd34d43ac9fa8a05fc5711a5f8c328c2ccd305b8c74fc9a863a6e18328cef07a04914631ca9a6e4fceb314674c28a30fb1d69f9534355d0618f601b9894dca392f18643c2ba869d65f8db0c53bca319e0f314630d3d15a22c8d8eb19e43cb50eb0ad51c6d8cf34c21c978db19e7ba960f62cc5b82345750d2fc30c8715d13728e21ceb3bc3acbb9232dc0fe5b4c38671fe5f8ef2b4a311605725e2548788b1d65f8c316e5a83fcad98a3bc7587d13d2943acb5216638ae8953dc2dc638f734c730b71162fa4f4c709a9d51b44d4d28e6afaae851895234c50628c486d33ca316e5682b2cc93f21e1d4ea8da1f69a8952d42cc7b8eb11a254d34e454c9783505d26a9e8f30cf1b422417c6782285199e488084b31464490e1894f42e9021d426e4f4979663eca996e09a99e8788b1e63bc5b93330c33cd31925686785d0da3e83cc618b31a6b68515914f4ae9d92344a90d2a427e51ca98a99431d54cd5915b063a1e4dd594e454d8d043c9bb3a4a90d60420454a7a5e5950778f750c0ba19d771ee2160cf175772469b891a86ac8a5aa663433d790ce9537c4bc83dcb31de33d4b0f321e3bc678db2be9fabad68878204f367418e79a1a6345dd3d294cd)
(k 8 18 0x10d26a628628a51525b945019eb4946628a50c75152f02dc978db514678c7314528cd46c6141deae8cd31452ca526a79833c5f8d35140bf1cc704a94f425e548ed51434e64ca58f34f5d52d45284395d654ce85198a3343fc7782fc61a9622c699e69a95a0618da33c7696a28a62830c5f96f3cd350ca8878e652c1b5452ba2ba1b4ed31448c31cf34d4286638f72959d1c413a1b4a318e5bc5b8ad0a595a50d35079b3a5f4ed0618bf1a64d4ad2a466bb21462c4598b705d34c27e28cfb2163ac2fa2b8953cc46d170a92dc724ca9a516e57cc716d2fa57cd310f1f650cad98d2fa3cd350a321e42c758c71a6a296a19e36c5b8ae98e59c978518ad1f63cc77a6a628294c597d2ba9b99a9c8505850e497b3f269452d6961435a614b56553d18a0a096d0ea254a31161b630c9d1a6398a943589)
)
)
(br 109
(br 102
(k 7 14 0x21a5191b182174174fd0d69952363cc492720651ee3bc8118e7e8c12540ef0e6504918f643ced05192e7e8c304b87b0da3bcfd2c4c50b68c92cc31cc39472c462816630cfd0f6878999472c64fcc91a621a58b2a18e21c3d88a1532b66856d2f25745d1829286387690d1ec2e8929a531a5f49e87ba1a0da678c3304a5)
(k 9 21 0x146648b70f3192528a91a62ba0c728e7546d08a0731eee692a529ad30413f34e51d6d2727546d0872c60a3afa324a31e636a6a6941de2a44a8ba26225c3bc7b1929a93a03db5a9f96b2b254c9c97d0f34d55d0a926a1632da494a30a314a608da16e3049293a21e2829faba15343cb38b6a5e9ca8a6283fc8792f18a51856cae93931ca59e61e62dcd30a0a8e57c9c82dd3943ceb052a865b4f705293205d5d428c75a721464c98a5c857cfa8c9153132b692527ad68ae9395f42b661457cb18eb2966357d4f4a53050d0cc8ef342b69350fe2be56ca993f063a4aae84b87b25e4953d12518e51c77a6a3a86bc3a9474d46d0f71947d42cda50c728e3bd350ba3e8bf03d0ae90b25c7915d1463d89515d2a61863890b05e49b2c6518711d6639471432ba4e51713f13f48c7d96e05e15d4e4713bc7509f8a31de7587b0550418bf1c4859864b9320ef28245c9792e2fcc90750f62642883d891434c283a9521685f95f27248c4bcc709718e6149c8a393948d17069a8a52ca09393bd7d0398868730b23c826cb72745489509790b1e4278ea0f2152624750dc1622dc6489d1cc4b25c2885e4b790b1362ce54c4925c4e8f60730d64b86f10628c5b89b1474fc639d62e98a0c326218e1d65498a14b5d5a50d28624a83dcd2aea9e8a9a4a0ccaeadc9a53eaa287b93f5747509798a494a595d0ef1eea2afa609fa021c7109b12f31246d0f13221ca325c07b282518e621cef13f28a3ac3f475a825b98a04389146c4d8488a94bcc533c33c978f31fa5980eb21cc51fa515410eb1363d878a5e5f819161497246879430b718a44d2f1de618a505d4b71de518f30950da4c85b8bf1327597206e3bc978628fd1de09b2262da328f11141d4a91754352f25c14a9e9312ba8b828a87a5e5b86156d06510f2953d62428a3f50f0eb3aaa38a590f3bc28a8796ea986847e88696e1bd0f28e3bcc3304ed)
)
(br 102
(k 7 13 0x14b1746488128e6787f03f92e8b84097e1860972c4c512a13733c33dad07b19e4fc1cc618ad182d69922da654b10b125e2a45d06192a33acc867485ab2c085dd695e439a618f35d4c694a929de051d6d204a599e16331eb696233a634a527a788574629461521d96949501b4cf3cc4b9230108da5198a295750f30ca2d45d04dd5d2da628a530443c778c93f4ed)
(br 103
(k 9 19 0xa3897a8a1de564be9392d618e52c3c5232720f16b45d152929955744e43bd1b0918c71ded6a4a3246d03c5372ce0b7244788c129677aba08b5749c8310f45dc5b93f21ea291723418236826c4188b3045888d494c694a1de3247d01de9c9461464c8b714b2ba3bc9c9e662a6a4f427a13d22d5f28a42c27a5490b28a2e8b1043c638b16ccad85d49422c6385d3cd35135294f11a61353c4758b912526a3698a5a8408c10a914a2f6074368ae88a2a4c505d2d26489c8f31929a9de3dcad13d2a63dc5a82342e8a52fa2ba5f5594e45b8574bea7218a11652afe60851cac8a914126e57c154aeab29c98ace82fa9c98aba828c438bf21e4fc25d470ba31c5498a1943687d14a2d5253ad0d018aa09465149bac602dd592d53d0afa7aba8598655b41924b8b726ea993f2963142a4b68b6aa62dcaca8a878b194b45c1592b6a5946778ad8cfaa62b2234a09533ac1de62864cb518935a39aa9aea1deaca6a4c4a097d09b9162cc7fa7aa5852cb782a44598a75a6e59d5d15b30a52c28c48aba2953f3cc16716e3054526a879811455744dcf30b305a9461fcf34fd6b04bd4128a2d4a9038a1e4584bd413bc12e10e628b52a41828785f22c34c52c5057528cef65c59879817ca290e204a30f634c504ef1452cd770ba83596a548a518a152324ef2dc314528b501e8972d452a7a4c51746ced)
(k 8 19 0x6492a2b49aade13d2a62f88731e5b89c84e55345cc70468b7304bf0fd15b4d492a8e04a8ba2046183ccc551c6097e1fc54c30cfd16a5b95f21e09b93f2dc2342297e10e174c712a1fe548b6a66186418c597535a27eae8a92fa5b4c513d295250ae94749428e30d25162638bf18a7e992758d28650648c111a2b45a84d8fe1825f9e6699253dc2c47b85f85d1064e89514a12e1330e64b96e62814719ceb26a6183ccc513208d05e7e9d625cb907e89530c6298212a52c618f73244387e8c508d30444a2e699de1de28e7984395f10b22e3cc75962234c53c43f40f6ba86d0ca3141a556454aea264953fc2ba4a8c54fc21c4a93712e3f4328c12fc16e54d3d43c5bcaf91317711b54caf864c6091a5ba2e17552ca095d15b51c60810e624f352cba96b28e8b8574f32be759132fc08d2cc608eb2dc43a1e07e97e4487992e14b574a28c3304ef34ced)
)
)
)
)
)
)
(br 31
(br 66
(br 119
(k 9 20 0x9d2ba6b4788e106795234c4e8a53b414e5d4ceac25a427e43c698bf5849c95f2a6b6829d25574cd05f88d27e294cd1723ac28e3dcbb97e2ec5b99234cfd08d8bf25e399330c13cc698a30605ad10f574b4a4a3b436e768f15142969c90f2d69a8699fabb85385b976362334d313934e46c978768ad2dc7307f21e22c7b8d321db314512a19b69464969574494ae9850cf4d5ad032525334699fac587286d9fa75817b33c52aea768fd0648db3f476a6a0c89923b5b55145149a8fd2543946685d88596e6485753f1fa1b495494595e409b95a2dca31163dccf06db4a5a4c10548ad26c7b86f10e1823f48d8f72ac22c7b8c11621367590b2dcc909a93a2b4728cd3c445c7e8a997716242c7596e1a23343d946878fa1e613369c2825b8698cf32460a3619e2246d8e115d5ecf30f31b628c5f8bb4bced0a29da528384b696933c648609a62d23ac7094a2541626d93a9283dc9996e0bf26c558f71462ec538b736c5dc759a67e83055d28205d574af8b6aa651d2506d8895a49f8a53f4cd2843b4c28b68fd2f65a54726a141574c297751442c3d88d8a9a8a4d47985da4a708fd087a8a324998b0a8ed386dceb27e1fa33c6096e182c39174e40a754c1c4b12d2698c918f2ba1c4648fd505d736c4fca087696d0c12da6e4679372ba54d251fad699a0a134a3c4c10d32de6c4cf2d226a0bc438c92ba758929452b6bdaea15d33b13856ced24a54ca2a36216325610a2a162ec758758bb56da760c3f4a28514438e51fa558a71469f8bb4bcc507b99e324698f104cd5f332b69692a64e451d9d0731c254c46a8a069a8a5a4879b6282c1975574c500ba655453155d2543ac79a6a24a9e80cf1d65a4569929e8e1494a51250ff16eae93d21634ce502fc7b9d6648bb172394699fa7d83942dc7098a3f43f4db3ec5b49ea821b678857c494eb2dc6d9920a716e28c5d94736c4fce52ac34e628a334d43)
(br 123
(br 146
(k 7 16 0x15228e4e5230a92941233cc8697e17748c9b9662ecd11450ca2dcb90bf16e0b3aee5e4bf16e7099a14b28a344e13124f42044185d8b3344ad1723348699e19e2ccd31820434f0aba294f319e6886798212316e7e8d1384eb0d117217233c1fa5189716e1fa59a1e0e16b4ab0c13ec43cd32c43123856128a3f45147ea961c27da5e6d8a58db17e33c58cd31455b4f1)
(br 134
(k 7 14 0x15d12f19e684b08db0db16ea19472b254c5847e8ab1e62f63f4d296e1826d8264dd5655d35436cb09592943cc1fa52c699b62fc294cf1532965652f1fe6e8dc852b4a374c10d31fa2642ba3c9412e42c47e8ab16e5f9aac285ecb6b8a354a18688b91472866a8eb6442c6574d5312d28b692f0a19b6174cd28575)
(k 9 19 0x1a5754879532723041766889519e2c45849c90f34c254b08ac93f43cb705847997e5bc67a825657b354568689431592341b63247d96e5ec384f31850fa9caba2b23ec4ccb70fa4c4b58d30234cf5646d8694d51a51162cc8d575390bb05dab2cea5e2fe4bcb385b9530db4bc7fae2a19baa28a0995058c6d8daa08798db4fc5fd5305ba7e54d0f1635ecd515a11a54ca18c19712ee69c9c8c78d316e50c6daa66a863cd5166b1851c458d1234ad5156d16305f8cf1d52dd4134aae9435d465414e2ac698e11b42ec6da1e6a99a0f15eca18b70799311fcd3068aea3690f07521e294db1b312a54c7d967067ca294a334cf0c4aa66da722d6514469821c916f2c6ca9455b4585894bc1921fe36c978a358cb7b2a0b73aca506db965dcb6a8aa19ba9e83cc22cb70919855748109f8ce9933cd5d2c6584b33ac34cc28518ab0ab2fc4b85f8de28a081655412dc505170409370f24f48baba51c5294523452d2f324dd0598be32a1144bcc78ba28a28ac294a5d808e20c52d2f1fcab12f2ec17c970518a56fcc78970be296979666480e65194229628c2592e27e25c6f0fa589b628263ca997f21e0a758ca9a5e12f0a12acdb0979ba5dc7597628220cb70fa2b4c90c2aba5b4a38bb8eb514bf0a70fe1bc648bf0b711a2545f9ba699c22620b35dc9f94715d3cc235232a6759722ba12a09e9a1106649ba27e674e10b399d0a1325412a66daba1532823246dabab0836c79a7e54d712f22a658c142649a5166ae817c971156d654584a533417c5f85b8d317e398cc9a50f24fc2e5710cf95327e4dd231632f254cb757454c58c58c538dd63d452725758525428e3ccbf1b419f59ca394b30a5f84b94334d17063cb737429416d225452c2574b70d32c4194cd29cdb354fd)
)
)
(br 103
(br 117
(k 8 17 0x272628879ca434b09255fc394528bb03955d21a4f4b69534943fd1b1e64baee13d2624d436e5a58f54d0f2dc31254ca5a4a2263fd1b0a9a463fcb75bc63ca087dac652ca715928254c4355d2962a648c9a95d3142a658cad8adaea1b3315594342eaac9da52c294ac8ed1ca9ea720234bbaba628a509a9462945ba1aac8574b4ab2645530e552c31252a7a928768c114a1829e925175315614dc18246ca70bfa7a52c518f318a9b84f46d9463ccb74fc5141423143788d17e32464c45952192409e62dced14a0f32f6628798b15d49f9354347289e8b713d294d68d698a1c24fd6d05fab24fd0d49547)
(br 121
(k 7 12 0x434a297f08b59c67c1fc51a1a2ce91aba1fe19c1e24d92e27a9bab69f86a95d0c0975076af6c48d52a6a38528ad4dd350514bb9461fced0f1494ae952a584b8a918a5ec5749f96e296538a2a5e8d8645591365dc21a5187f2de21a205694dcd3)
(br 118
(k 8 16 0x13f29c5b96f12f0a628c234bb95311b1aa54d9f34c52c5185d5612d658cd36c458d7b45c9181922f9630f65187f10622c6d834c5dd3926aac9630bdbb66cc5757756c4f4ae97b1c21829aa96054b1234cb69662babcaa68b8628ad1761e2194628810c526ad7840b8e15b6245652f65c9b052d2f2724d8a526a5f92e1b32d64698916335415cc597754c9f96e13d4bcae975272334788728cd3542c6bb9ad3122eaa98d534d3743c0db304728b19452a6518b39531ca5dcbb4bc5b864c5594e26c5b83684f2c64bca321e2ecd509aa1e5156b06d92e29d1b44c234d894105ac2f966394b703147b28ca70a916e67c5194b45d1b0bb2b4296c4977304ff)
(k 9 22 0x31443d0d1a625e46c26e87813720450b5a5b50f0da56864a36928a51a615a6e4d28d30e48c543c69a4a2953508baba28a2d222d5d0f2145314b691a878459a66a8b19531592d6ae97b12f5049a94716728e4dc6a92f4fc4dcb08d534d0d05744695a9282c45fa4a4bd0d1b65489a9691aa4fc0570826e4688a9494ce95a2ba5049aa1a14a6aace24a2946a90d2821369f96e5d80ff59cbb1362dc5f91b15642c1465089b28e29cdb116929170d514a2ba54ca3a4a8699a7089f95314b46c14646a7218a6a81aa3146d96e10617c458a30ceb3a1e1523550b51413f152c29174bc58c5d93f11645c699aa8682ed6716e29c3164d92e51c2dc4b8a72ee17cd33ec27e5190f10f4f486829c5b9665045f94b33e0b32dca594625c1c23155d28252ccf99a8d85495a7f9ba0d327267cbdab22dea994128e48c9f82dd3727e878ff1412a62964fca097b46c34a4c9312ea4fca09aa04b8fe5ec8da2e4fd395742d256428b3a2c2564cf92f434564b31a51664bd3115315333e22443d7b46c9c92f294344244b115a4bdad4f40b7947564a593967433441aaca6e54c9c94b5748d09f92312f2b28795d1b334c8591a2360f4469b127ac8b5a27e10f2deacb3a4e4a99476552515d2ea10f1fe468c8a7a15343d5d49467d6b0b190b565394d4e50b312f2ce6285153911728e4fcd5236b6843c9f947246b6a4a26a26a5152529472843c7fa4a6684bc4496d2d64e5453744e4bd8d321610b2c4688a90c0a1e645353942da34d1b2726e8c14f4f1)
)
)
)
(br 127
(br 109
(k 8 15 0x1432cc7f0ae2ec172518788bf4946b462a363cca709993529650da725c50c60a2e21a13f28ab695f4949a8b68c53cc1669996f50d470dd0f34344d43953d2da3146e85a5472b64f49a90f4347b16d24a70b1212e2e4558494a926a5f87d8a926a314a19660ada7e928af9434f4a594514b26686b1e2966245649a945312928929821f63c54358c27425cc50a1334c92c4296668c519219516339466aba2da3353d1970e13154546c574869e6a083f95b17650c494a294b04f4a296f375632362eca5b4e5386294128a50c53b2e0dd5148693d1633265bd4359c0e528a548c51c228ab6a7e52d474bc0e669c5da7a514385252661ba274c109750d0b)
(k 9 19 0x72a864d4a2850ca3246648a29a205054524a64946394589c23040a321e4cc60ac21db2cc3387315628ca5a5e2d22da624ada7a4cc66c9796716ea294b46cdd1f613350452c9ea364d42ac9989aa7a2d628d47494434558a314a4f52f3944cc9b8b19332b65144cd47494514a58a3946978614b4a8a30eada367085754127a10f5acc10a295b43c6aca3946979da5f86c4b317e52c33427a334ae9676acc997b2362dd3f2966885187f2b20a293552ca32fce13cc5049f891a862ea4fca1a361235645f9b30f69285bc2848115209b90d3155928a28aaea4a2b2b091b2fc2825149997e5b9c21625c85049e97e1832fc1669e90d1b3315612dc21aaca866e8b182a45b9773ccbf0ae93d1ad282a19612dcdd14a2ee2947d8b735a9286e8ed31446c9e9611b416e66c438315251463368d8c1a86d391a2da50cbaa822862345292564451c5baf62da574b12ccc90bb9662366e8564dd1525b8b114e434c10a297e52c1e621a9297e52828e9297e52ca191b38417727462a4a46c9e8dd3241e61cc8797e5882f67991a0b49454f48d2943ec878c928658966689d62ce48c5754126a2da5148d925091a1a4949a945314e110d13a5c8508a72822825d4e52b252c9e99a0ad8f62ce3ec97a7e48ce112312e234b7344334c907298a25c4bcbb99214e2b252c70a5e668314e112e5687085399a5b9da3041912b20bad6a8a4d43453d312928c13acbb)
)
(br 139
(k 9 19 0x1233145c8508d10c1314246628d129c970e62661e23145392e1cc9b09894e0d51da53a360b119236c4c4a75044e55964c46c8711b14318246c7094e3f83a88b1bc3b446d310b9614314dd1825ad5f34c2461922d22829194e20c7f0be16929cad8c91e2979b651812e2f9b612e1bc25cdb3b44386d8b10b79b621ca71fc12e7eafe1ba2967e8c94bc6c4998355334d4f12cc5ac728d52a63842964f45c8f62966a8508f10d526a598b19623149736d0f01bab695d58c8d8574fd2662eab1ade2364ccc2abea08b7a460b35044685085f0c2a661fcdd12e262434c157cd786d84b8dd1da56470b160fd504d8ac654d6f34c0965aced1ca1fa1a6709632c4c48d50d787f3746096f54c4da1e5b8ad85095b0a08e6564ef96e1ec51d6b4cc9e85993352c60cd595b2c64cc56cd593352d0f072a8252c1cc59a7a8d87887e93d36c52cd51c20d511a6e93114126e9986a8fd51c5396e06a8be2e4631c251851d335acd32fc14325c698b72824e4db0dd0dd34c1a66e96e72850d353c470827a6993336c708f12fd0b08d8c114e4b82366a8cd2da50c8592e2b646c978a71fc3f57f09a95952d6f2cc4d83346aa962fe12e9789b36ca316f2dc1b61ec6a9fa1bf44c5749e8a95dca30aea964bc989752da5649c93d46cbf0859471825f85a4c299325c304a996eb793134cf3)
(br 151
(k 8 18 0x728439c214321cab0b485a58728c52d773847897e32452c5c87e97e1cc2cc20c9709c9910628fe25c4b0628b11723f95f58c832a617c1ba314d396758cbc8f128c6446e9392ce17cb329d1b36c26ca38728f129d130c50dd2ec788fb2f604b8b33f4bb1f65f88b42c57c7e90b192296514e10a58a33849e8e52fc15c33e44d6f06f2ecc99af2160c09932de4fd8b3f4af8c99ab36658c41a16b392e1912b2a284d9b356caf8a2a7e312a5b2e71cc39b64dd0f0599aa31452cc10f13447084b9870ce21cac96f0a2ace8d97e4fcf3)
(br 135
(k 9 23 0x858859c2324870a510e3065190b1ca4f40c4c9153384b70bb96e394bf0549332c63d8371332de13323628c5f07f13558c859b32cc4189ca26b38d391b2fc68ccf89b19f3ec99afe08322626da72461632163ec89acec98a30fb2262cc51533176bf81ec85b4e5fbee2c63d662ce79b3216c791b05999314654cfb266d395f79c6ccc487b21609b1ec42c3f8631467d889b462b258d3369c266d3abe2c628c8987b1bdc71531661bc5f8099946f5b4e20d9f2da57c5f13d28a4d49ca26db92e18369c42c3ec2cd33036d38572be4b8599361f63787f19c1f634e4344489518a7e96216628a6295f26a56469cc7a966a81baa2b4e85b2e61c2ec6cc3f89b2165989ca262a691899857176518a989296b1392d6a9a6a2d666db305daa66ccb18d9a96c481eb5d5a735e64d35354af864cb317e2ec6096b42d6713913518a3ec708bb54c166928c12d62fc5da161a721663d450bb146a993f3558721c19a3955927e050966399132c6ae95f16d0ce61434eb1a8a4fcd50b1a8a56472a161634fd891690918f2644b488e3e628cd98bb226bf8fb54cb736c086afe54c315392366e8c89591622fce10a92362c2306d389aabe5ec8d1626496e1ec176314e11922fd2307f24a28c314afa360e10b35fc2fe3588e15d531392c4b707093d26aa98bf162c39b67584d4e51c219a36654cb58cd226468570c11222e4d50af96b3b4c90aca8a3ac589c25b8b597e27a4dcd395b0b734e6e8bf1c2858374b496e11b35e598c10999665b8eb07596e378570ce1fc4715335e42cb59a717c56c9e815d4527a63cb72fc42cc48d50ae4cd9736cd3)
(k 9 18 0x366868f135461cb68fd2965bce1011a3da4a648116d39927e8b110d0ed0bb93a928fd366648e52dc2c25b99b1463f4e13ac2d23543196e6989a858492ada998d31fa08696d2cd410672be34c584a29692dcbf9fa5d460820c7b16e929d66d96b0182b797b5b43b5751611c2929d69185b85b8bcac25acd314652c21a5b8dd1ca28ceb44c08316626c4bab62eeac87e8d127a4343449e90d5bd693ac5a413c4947eb0e1fa4ba965189898f2de3ac2dc6a8b15ec3ace134cf306e8972dc12e2fc2a4869ba54cb71823f42ccb78a117e6988681023959d28e928fd2823b52303b1022a4b738413d1ed251fa0a92ba5bc731362cc2cc4b15f28ed996e0688b7565251fa50523324eb0e11351c234d6f0fd0fd15248c408bc8a094b574ac969384574ad93d344eb10d1852b25a4ae90d26a7086899a3542ba564ad9c22b256c9e9a2759461421a2204970fd3ac628c1092b7e0bb9d63596f574b58b79775650d34cbf0c91a65644f4ae9595bc7f3cc1823743c4d397b1ba384bf34d0b4dc384574d5185071166ae9455044945990d1ca0c918a2c55d2bec18608c88b12f657cc91ca9e8628ae8e528a3f491a822c4db3ac21a6456d27a10d177366918b1192688fd1d638448cdb574a186d95d5141923581926894619c4baee36d673cd3f)
)
)
)
)
)
)
)
(br 110
(br 162
(k 9 21 0x6990e1672b27f98e18ea393f0c93dc5f4e29690aa5b45282dec2a16216b199729654c0ff704c593158d6d185565a70678c31fe31cad16d12a4cb2228210e2e98f054947146678ff2b4e10bb18e614176568c7384f74bc3fcb394727e3dcb70c101bc649ee9787f2ec4b82ba1b4ab1327b98e0cc88114aa088d2a6254f72dc314638c12c62cc28c1cc3e95625c528b32a612e1cc37976304f70c59633dcb736c3dcc79a60db0db2d6c296d1c297863c4e8c736d5311a1ec35ea988d2dd0f06756f0db30abf9ee2ba2353f0f6758254d78b303992a26c4598e25d0f1d661814eb398e25c1c2ca85d11a87a167e8bb8db30656c12e3846399e0f66d8574b4913234a996e878a98b759c0be9fa538cf1c231cdb2262a659cfb4bc56c6096938a674b394b3fd1b0ce9d534a7141eecc99d322caad20c30e2bee63ca5b327f85d8c72a636c5b8e09fe7bab2a181932cca710e7d8c72260c316e3842eb8a1c23f45b830ca996eac94a0b75648d43c31c438d307098e2cc5299e0e1294b712a2ba58cb38c2aa60fd2ec638c14bcdb3dd39)
(k 9 20 0x3dc44cbb8e1322a38c7ac6b49392d60ed6047fab657d3d03849b8bb9ee7e870a361f643c6d9994e53d0649ee36d3f296ae84c8c12d6061b8acca7215f26e67539575590c492f2d256443d390389c257c85abae287091b1a62ddad15d21e4cc9f869989087057312504b70f62b4e108bade1a55645bcc1aba879869c816e6d8e143c385171fe8d831c649c242c6088599f21eafa5e3a84f49f9411fe33d1b25e768638f70c31a615930cb74e48d8388ad86daba9c91b0a425e4e5c10f725e2fe9cbee2187b4b5939704768ba1c94bcb5843c6daba58d3962d6d05b8e493722e4bcc34e50d0bfaa60f71c22e8b75a4619f5272574fd61415a264c70a393f5a443c1c24090b132638a90e11a642cab0b18be34cb710f2ec036c7f3dc4baba4088d15666830aa9a1e619fa01862ec409a519a7e9b63850d5a4aca5e4ab2a07a1333fc3fcb727e45c3fc7d90f0fb4fce2a5e2641974bca997f5b4c10cf22e9ca1a0a195336ca393f09732e42c7d8a74bc66ada0c756c4bd631a60db45ca393f18e09936cb75b5410618ea2acd2985192b49fa06d84a977186879171823a85b91a18e228994e42729f91746c43c9b93f1927eaba6283dc812722ce0c31d6a5ad2c284e4569c22d2c48638ac8c311a5b87b05bd5931c9969410246cb73ac28edc8790f7322cc9852822b6704366a995b2de5fcb5b0ac09fa02cad2cc99a2863845b9630c2963604fd27ecaa7a3b4674c0856d95043cfb09745c0fe25cdb3dc54c5d96e3ad9514b615693f4614d2a720fb1647b2b228256499434a5)
)
(br 102
(k 9 19 0x1593b4a34f48681ec3bced1442465f8919ee3bc8d07b859963654639b62ac31c559c23b4779027e812e23455092d4826e3dce11b65993f4f443cac8ab435390ef3041362a41ee3f8cf17e699e602cc9718e6d9021ec34cc91862c4fd05893915a254812fa7884a9de15234c204fd07ea82919daba804abaa8b8ef21e1b67b8ea9e63b5753827e87e8c10f30539631ecfd2be304db1a53853d0ac9431e6568db07b93d21e6d9fa4e414b36caf9fa5f5a5434a516d15d27e57cac95346c5d5430830da5d4f306511a27e4dcbdaba0f6575753042464fc54d0f36c698bf1e61b630c9c9de7e86988712e2fc8990f1fe1e62b431d433850d3142f2565671531524e461a6e1024bcc709ba1e28663a16021ca37c4d18a98c096d2ba4b8a595325e31da30ca93662c7f0d67e8b943cdb058a1e29c678bf46c564a19471ad5e428c6398d4f4ff15d2d648ca38a592336c19e48cb31762fcad1827b80d60dc9b9663f859c6da7e4bc4fc62a6e5a459d2331c1627b92e2b24dcb49fe11228e6391b1ee5f89194b33cf308590f3847b969064d3733ca99473cc609a62960a399210f674a530452c879a55dc1926399eac86793f2a650d6d0a51126447b8c50bd8f734a979830f735e695771a15d54b0a5b32254b7a864fc52d535a45647093f13f3243ccdb0baae83dca399e699de2d654ca384598a14733c588529ad30cae9de0d61ec2e8b114a6d851ccf1b630cd33c525)
(br 112
(br 126
(k 9 22 0x1466d836c4ea8a294f71d626614148c5fcb594a7b91723614724418933ea591a0a752c9526a5191b3cc858db03692328e929451b67597e0fb1b656cbf43c5887d9411d615a254bf31236ca98b12dc14b2fcfb23616e14a2dc379b64945f9ee0fe2dd0f2ec2dc2de7b80e64a9355bd1735e16e5f96657cad90f34c29c5d8db21617e34d172be48c8785996e3acc306d8d321e16d2bacc989494b39021b63f8879122de43c3fb6e15d2da4090d68448c3f8b34d434c758c357c28243c5f08b13f2be538bf48c08115c312cc950b69953125f4a29352041b64d8a3224056338558e622c36c399524a8ba0a72043f90d0538518734fc5f2540e622c2b2cc5506190f4d43dc2c48b1461bc5d09516613528a1bcb32041547f1d46d0af95b21e51ca995d27a38a9ca4a1e69a8fa30a2b6a2887a6a28a4d44a9524e8399231230d614158c4bd532ac2ac8b0c90be29cdb3dc504504db24654ceb23614526d0f17716251ca99e65283dc8789b1161fca52ecc7)
(k 9 21 0x3dc5b88b19227a1cc6347d31c3fc468598c91b63d8b72ec0919f62cc2ba4a1231fe3bd2528c61c9a9e65f87795621e3cc8b8ad9251527798627a5b81fd2527a0a90aa3fd2516d4bca333c0a29fe43d252fc1673ec8590f494cf1de2dcbb0ab1661cc2042046d19e5187f0bf2a42a4b70598ab1145ec5187320454976246459ee0fb2165982a52533cd32b418128a9e87331c950ef1fe4e859cff21e33c06d2bacf96714a87a720cf1762959d4bc5649ca8613a5b8ad00ef6654507a2c91a0b6a725189c87331c6d06d2b443c7582ee54ceb564ef06d36c0da5890b2a6638ad9592a6514bb5740a994622c5d11a62d5d255250a519e3cc1fe43d2319e5187f9769a98a063a7e33cc50ea52c091294bb13a2a4ad0628710ea9b8ad061ade3fc5f93515a1e83ac6997ea58a93cc6949a95d38a2b45496e38a1fe4fc978b195931d950ff28e9aa861761c94dc36ade0eb30a5dcbf28ea58629ed07ab683cc51a7e1f5a52fa63434c678eb27e54c6d8bb97d2a659c3f93f52d5d4950d03cc51b0a6944e8a906d137574c50f34d452b3a0bf18633ca913a2ec5b8d305d9de3cc69a86568b698d34a5e46953d624ed)
)
(br 103
(k 8 17 0x674c2ab25a49a98d3bc6d3046489b94709f9391756d1522b251c175534d416f3acbd8ef052982494f11b41fc2e8c12a43bc87a72a28518b91d63cc648798589e23bc54c419773ac5d5742b29b92f15d59ca38ef1472163ac5745ac8d939564979dea289c8f31de9a917234c50c6a6a2047d27a18a3dc31c698699e61f47b9b61471b64fc56c5d4ad85b8d35653727e9c84687f1163fc9f94716e116639e62a4c50fa24a694368f313924a6094a75a1a19252ca397b18a296106295250d3324494b10bd9a631c9f98a778929ee5689b93d28e5149f827a528c50c53225b54543c1634349717528a518b39768985154b17677a5e2dc16715351c77a965749ba6a15928e3fceb1461d69f98a1d63c49f94a79844c69832ea58974bc52cff1a64fca716ea28514a5982224a504c90f1a6a287fa824fcc546ced)
(br 105
(k 8 15 0xc9029654cc12b64a8f75bc5f9e63ac324758f30c914e2dd350c30a38f7304db0c13cc1ee36cc13bc750db11a1cc4c8778f311a6192a15f21e56cdb11a3bc3dc9b8ef11a614eb2c43047b88d2b62fc30c52c79982324ef0c33acb93f45646485f9e90eb43c8b9b622e0aca1a9b97e51cf307e9430518990ba5387310e6d8c93ac609de62817c4b8f716eb78c50c12fc3f430c648f7304ef2b456c6187992528a629e208697b3ccb597e1fcaf8a3a2646c2962bebb8ae18229c5b9931354c450c98b2a3148d16f54d171370469662547596e28a4382b95346d0f028c438db186d3861af6609913bced)
(br 118
(k 7 14 0xa38f30ca514186314f3132304329452367f830c468ea314b721e07b3ac1faa59e601ecc118a4b8c49532dcfd10e0c118a4b8a996e8da1e089504c4a7e15257c798f122630c6287997e02a5a721a608c51452be4fcacace4ba1e978af90f0a99825049f96e1823145b8bf51c539de17e2045987997221e1131064b8ef304598a70f32fc628f628652d2f45cdb)
(br 120
(k 4 5 0x2ec2fc9d18e09775c1f4a530425ca9)
(br 109
(k 9 22 0xa317657c6082a4758778f628651a4a03a8b73bc7ba4a6093a0eb0ba28cc95141e6648ef4d41f42ecaf8615693050d10d6342be0b7694afa1a60a7a10d31230cc11769a89ea8a1350afa7a5a45b935434a29822ecb91625288592f13a1ec52c751470ef18e7d95322e2a612e54cb1a8a878b783d8c343ca392f04a8f62ccbf2baa5b4e2be58cae85a52f186a58978eb13aa384e8b754d0d13f48c2fea58a98b49631762cc6cc9752d2f14b0832944c82143c919ee03513a574d19632be52d0f0ae94b4f49a94345c2c657ca5a5e538bf1de14e31d470af95b1b932621e4da8a694928311452ad9916d2d21644d9256b428ab38fb61456cca8ab4d5910bf27e43d2308315f18e58ca194b4bca387b1695045fa1a14b51c5f5630758b35141b48694aa09ee6484b8b718e27a8792309716e31d471b9199514c297d26a42c5d04bd3d2963a87595b514c287583050f17e3bc3bd4768d2526a07d17427a4fc750baca935156c88a093548c614f7324a90f70e60b4943514caada051514c8a7a434750a38ef56c59a6a3222744090d2d29280e23690d25c6394a07331c778a71f4b13f41a7272ba8a908794748c9c8dab683ac5d2741d6b7993058c9b33eb69854fc8b90f04fd5f0c756d6d123614a9854a825f5391532ea4cc9882a675adaa390f69cfd0b38b71f63ad3903ac4d8b7504879fa1ed3f17e0874e4a09de063a46a0a2eae89197d2ba182294ef1e69a85fcff10e0f6778a996718e3bc75a1e07e8da3d8990971d68797e35212f25d850c7294fb04b8c114a3ad0f0b750461428cfb1823bd2f4e5450638a32cea18d29930f31fab788989b2dc12a3056f36e1e6c39332fcb5a8e1f6978439390b1933326a09432727ea2e0eb14a304b68fb4e50f434c5)
(k 7 14 0x3dcb32461625b8ef0f603aaba3bc25d472dd451861942dd85021c418ef116618810ef1763d93a1743ea4a15d1de51cb718626e2a4418871163bc5b53315d17e3bca39fa9291a18650c779850ad94b3cc918c33f4a50a38fd28a43cbf1fe26e3fca38fd28646cef1762dcc5)
)
)
)
)
)
)
)
)
)
(br 24
(br 66
(br 119
(k 9 18 0x4e40cf1e652ad257c9ca4a24a6a4c196b2d256ce519126aa296103ad832968d84694610eb588d96e4e45d42ee2c54b2ea54c33d4146c1f4cfa72728c126a1a24d40cf18246b4a4d4c54955d14321e5c49996b272176296296518bb33c584a512f2a6608a08dc941314e514132575067897b0a5dd5307d11b182c297556d4510f0c11a552cc1aee0ec98a2a460b4a4686993754c16e1b64b98a18533c33cc511b33a709422ea9ba8227e5145b90f1a625c5d8a298264aba768ce8c5a822824e45b8296184449464dcbdb4a54c5ecc90c5504ed57414b142ae91a294ca961494cd0c90d11c260cb892f2342724690b1921f5f50978bb1a54fc21cc136c3165f8c53844fc699927687081e663c70aa6235b91e242c6498a9a84b8d3051aa6192469d630436c798e1216368789f51f52514328e54cca854d0f15334ca08879927699ab68304879da394588b91a23341a672834cb11823245d97b335430c296932442ce512a7da7a13f2661fc5d87b9925485d9620bf2dc3cc5885b9b63253f14a17e36d5b3342c44fcc787136c6498a0c53cc6d8668db1da448c934c1a62fc388c91ee6d82844d9333245196e75876969176234548a5394fd)
(br 123
(br 146
(k 7 15 0x4dc9188694a2dc02c4b74fcfd2fc2847e94a7085b848cbb1622465b8a5384cd0e121a6945c9ad16a4f4ae822cbb334cf1820b899a678b3182698798ae8a50fd14a7097e1e6114b30ff1a25d8b916e15d384cf1821e62dc679a6758434d11721720cf3345c9421945b4654cd644b109f94b28a8785c9f6979b627a5b4f1)
(k 9 20 0xd12c62fe6d8bf5b43ec3e828a6899d262468c16940f32e48d1a636c234d13255d0538b31fd324354c13444081aa17e0d5dc2dd2f66435585050cb31822fc55992b882cd712825fc50c978db54d6d0c930a12e16e648a715645c6d8c1354384229851aa2a5390d5282b0aba6e8ca8698b735433a4bcd56145046093906494628a43c5f9a605dca31a6a296ed2834c79a82bd8504d0ac64dc2fcd3162709aaae854cb75d49506894312f1aaf6850c6ab16cc89cb0a28635571374a512f2da3043441a6a9ada6a9ad1e65a826cba8da0d322e36cd52ea8799a25e0d52ee2a53f5841aa0dd152ca89f917355637554118151ca98354bf1410ca9b5504d50d545c48cb89b6b1836c3f8bf504798b92ccbc8b78db3265fc16e2acdd1d620c6d9a14fc2fcd532428227e6aa4619a354698b33cd3716f54c3254b032479b2a16e6a8db4fc2966aa620d52fc6da724dda55740bf08b2dcc93ac5e46496d14a70816622cb7156648d337452c2c65b8c9574b69aa162294488759a62cc32a294b30d32acc936d4505b8a3514ae86955d28a0b7514ae8bf324e10ae9921522ccbf22e6e82d4e10b5374649a60c92ba25eb1a8a2ee4bd4b13719262c36aa645cd5614fd0f31751822ecc91561823cccf0b695928a7996b2c2698714ff0bb1592c26791716a3fc64a5e25e33c8b8bf4e41562a4c911a609ba19e374b096d272192a18db16f17e698c133425e156598bf3741662fcc93ac1565d87514a2a6156a289794a648cd36cfd4f414136c689c52944bc79b4a0ab3747988d04fd8f10e2fdd52b26d44c5530db3424fd633542de16e9f87da86b088d6956d05b8b117e5ec16e4a8c137421e2dd3f694d557405897e304f334c34a34ccf1fe3047e9ba17e0bf28c48887156698d28872dc294711592825749b15d2e4d561428e4e43ed532961311467da866a86945096e326b685ba8652cdb0cf16e36ceb5d50d)
)
(br 103
(br 110
(k 7 16 0x8791310b1671b63c4858fb152ce8598d52b276a5e1671aa878d35ac34c29c4b8b72a6c297146c16e1b44bd8567539062a8254c4fc6d95328a05d8a35dcb8a1e3fc9f88952c5151346c34a7d4a291a28a76a7209b9c2518d33555d0d32f613f1764dca38a322645d7b1630b51ca6150f1f6af8b194542d2f1812f605a9da3351734c4ba369e8504a9ad258c5053f0fb2269c8384c530a11434cd55750d)
(br 134
(k 8 17 0x18a2dc54c5b85aab27682cc614a918a978574a94e454c698c517e608224a314a6a8e48528ae94626d3f0d354c9e9ca8789f8c12c256cac93148c2be58c989592829796110f1766a857c878c54bca38bd8d311a9c9ca8989f8162469ad4fca3a4a27e609fe1134e49a94128e3fcdb1532825e458d590588ab27e6aaba4d4674ae8a3b4a6e5253843041529f92f2b254c9a8d3384a39f61b916e13517e688ed18a284a31b93222dd3f185505390aca6e3229c8ff15951c51caea7e929d60ba96935a5c49e96f26a564aea6e48ca09473ac0c55dca0aba9f8ae95915b2b2c996f34cf3)
(br 158
(k 8 21 0x216979d911a6b4608859e634c34c5495f3ac21e5188797626c598db22e1a669443843c2d5891a645ca92f6598bb1368d85f8b31b6514ba83d4e421e45ca9058ca994e5dc8b845d752d45d9528d9421a67984382050f26c598b7a2e1752841562cc5aa2e6997b12e8d8f332417b31234ca117e29c3d88d1564587888d2a46d9827687595f2162a42cc0591362ba5e46ca91e6156609da52826e608a30a5aea564b50ff102529e69a8147604f14d4af90b1a607dab25d5351a6624eb0c107da6a624eb1352167994a928468d2a5e504604b088d8f3654929a657c34cdb1fe42c6645a9252ea7899a34a3c443c8b8b30b335a85a5e19a21e504558f12a42a4589a68d84d4b103d2a4598cd494e5)
(k 9 17 0x4e44d47597114b5a415c2fc81182aca4a0a718a296564d1152929613946a81e2384384798f134569314c8875ab24d42cc689910b3564709aaa2819f30ab38c0b5a3554b2a6564f32c621e315392d61520911d6354e533e182395ad1f42cea081445a8c16b454ac24e4c505d3da57c2b29b96b08b355350cfb5aa0b0a0f652cac96126a0a2584a39aa2c267d416757517909c92f2e23c9c96d446c979716442ee8d92f1941e2549351415c4cc854b223e82364bc657f4598d29991aa2cc7d5642367b4a09fe43c1666950f3da3cd2f0acbfa6085991335585141322ba88d8b313f2ce2364bc4d8a120459b0a1676146d8bfae2628b89753223eb5aa29da13f3ac3ac9f9e63849c8548b30bb9536143294233a5849c9c20b32346098a0c5166a59751371a64fc9197b3cc614329826483fd9d2be1e62363ac5b9fe4dcc528a615413b4159674f32723153503846991ad28eb2d24d52508d14b27242cc5067559234d113f08ba964c51b24ab482acc50ca18a5d4c29da1f541394344694a31a62be2c4ba9ca21e34cfb1133b452cb784da7e7984fcf31c245c72a826aaba0fa33a51ca5b4a154284c501a9951aa1945046098a76867d3f0c52f6a584e4c5504e55745743cc8b16612328c4b8c91a618a21c5ba1e6d86948d322224584810ca728f1494cd)
)
)
)
(br 127
(k 9 22 0x2ce644979332b2a29ba43492935097a8a435411412663746893539414e5b88d8ae96e1665898a051abaa082a4830972cc39832452ac65194b15697859d45167574a593d46c26c16ea291a2364bcc9304dd05b8529ba5992313d42cd114b23628c5b9253ec4cc9b891a4a52c61c4dc928ac969514b6a1e97825e2d2b3a8a52c8b9ba39492a3670846cb68c1374f10ae97512ea08a28a2a1e1592ce4c5452f652ca39469784b923156334c13b4bf0c52f650c564b709ea3619a10d24ab49452ce46caea7e598ae9592dcd10b494a48cad8b72de04d946aea7e1fce13cc6cc9f886a8617527eaea36494185434ae94526a5f8b69632ba565251622da4d46296a584a191b0ae876a8a504c197e5b9c22e42b2282ba9da1591023cced5b419d2cc549932362b246cc196e768a0aeaae8ba87991b2cc52a7a1592349e89faba9299215d26e5f8c18a099b14e5f93d46c52c28a5b9473254337428a52c8d046966254c91626083e8a59453145b4ac95d4344f46e4e114a325252c224a5b49e8dd2c6a189989e8a196253a363042fc314228dd32410e2fc8d2ea528799432c4b3344eb04b88d2dc294b691b24a09791b1453f314e112516e29c2dcae91b26617e929ca4f4cd10d2ea16d494434e50b15753f26a25ea593d3443349f9920979ca628a51920c514eb695d2ea668708c91752da669592dced18213527e4f525182759761521d6648bb0eb2d22d2368384b894158cada8a0ba30485836a4aae869c70b5a7147d26a6285045d0b90bf12e9791b2869e9ca17e1c22ec31edc8a53047b14329661ca3a5e0adb22b1887966588978f35050d0a295f2da5f8c90731c2628a290f1ca43478a5e18a50c9787b097992a384bc4b9922b8a728c10b142a28ba1d4c137421ccf8439461ba21cc50c124a2ed0b1c20ab25c5d8ce27a494a7334db)
(br 139
(k 9 16 0x1331463444cc8d9933145c82acc119a0dd314e50cd2da344f11924b825c86a661315b486ac62ba3f51b2d60ed4ccaf899a3611a28c608d298546ca71fc0ed305391fa27a3f4d29790f12664ba360a75044e55964d6f34c10e6a8c91623841723d91b1aa0a51e2608c90e52c49736d0f05f25e28c3f8538971823146a84688d9935bcd78564871aa54d0f34ced0548cd36c528973741fc699e2598294fd12e28412eb695d37428d230a39fa3b49a88d15d1824d44d4ae9414c4c2abe2f6d787e86e90d1c9322b6985504574868b126aac9535bcd315d2da4d4d688695d2daa98db43cb715d1da5b49a85b49a90d1faa387e90d5044ba664f430407b574fd1829e9632668783747f12e4bd4b1391822ccba96d0d998b3f53d46c2d2a39590b135a0fd18c6da8251cb708996e3c47094615d50461cc2a961ca3753d46cd32fc394878b69754cc3940e52dcc9a824e4fd26a2d63953d34d0b0a592e2966d8868db33e1b6538fe1e23257f06955d27abb859d6914acf8b484358518a3b49a9c226a4f4d11fc3549715d2625649c8b68db4f51b2fc07f56c43569384b38d519a2ba4e49ea36bd8b70972260d11fc4b96626c3548b16eb7842d5928e036c469775a53d2e24d45dd5d52ca089a8ed5645a5472fc62c5388b06a9823f4326c296925c5f16930a3f84b8c12dd6f34cf3)
(br 135
(k 9 22 0x86a7e1aa384649ba28a4f45a45b42a4a59fa34a52caca1a979c20aca1a708fd27a7297e1fa29430656497a8a18b514bbaa66e8e52dc0fe9f876a7a2e41fa9e8aea7e52cbb1e22fe314a290b0cf885a5e366afbbe33ebf89a9592ba5fb4225e1626290b26ad784cc85bbe2b2d7b260a354d231331761c46cccf98a1630f620c60a7a54c99a162463053559c2ec3189b052982324588bb1aa3d84d8d52ce51874cc52be8db8e14614646d8b16127289b6e4b8858b325e2c6c78728cd18a316314b325c4d86f0528b30dc7f19c1a25889b1922cc25e788ed21a194c104b0be2ccd50c52be8db2e0b896b5152f31ec38d98d52160508f646ced304c98a9a4618a18248d350bb31254ce12be27a584b58c142d6715b02b8cd28c5d91b54c608728a91763050b0859451465993514a6ab0e438ae8c10ed0ed2baa98a99ba9c86e8fd4bc5f8768dd4cccb8ae96321632a564b595d64c2f258c3f93328c60ad2a28d689797f5b46fc58aba514af96315d2be6246a92f65d3f2dcdb0bb8e51ba3842ee374ed1c2a28bbabe0c11ba768769ca21c648e154cb70598b74dc7e93527a0cd2dc9e9ba324374929393850b0b10a99452723b4b3182439970dd0dd514574a2aa64d4b736cd315d2364e42da929922365144e460d3f139514dd1ca029d53314b09465642c66b4c1aee6245897e0ae2fcd313544ce115315f4fc15d60cba98a929925b84d96f26a57c2ba37553153162a29350b34fcb715b08727a4d4b0aa62c5870b1182cb9b62ea574494e49910648db4955d2be9f8a995d1ba9c93148ceb)
(br 151
(k 8 20 0xfd28a5d464cb497916d2ea514c9ac62961026e8831565994e1da4f4a292e13f3f45f83047eb262fc3753f5143b5752dc21a7e824a234ca8495611fa57d6d28a9f8394fd15924a8694a5f9c23c4384dd07e8c5384c915f0e53f45a56d0fd52c166628b917e539b60db2da5f92e06d58f34a6150d2ec28c5d9923941411fa4e4dd2ec18aa2a36708db2dcfb15b28e1451227696e2d253a2617e334b68b716730e21c4b96f13d1411ba5389736c5b97622d0b13716d1da3f4d50fd172344629b609710d1fab4a8e5144347e8ed12ea59672b228e1c2564768d519a56d4b2f62d261c9b226518668fd15959d1b2fcf3)
(br 155
(k 8 19 0x4349e8b490d2b24d45dcadaba708cd1da3544ba9630656c27aad93615d2b6708fe2b6338970e11a25ba7e0575a72fe645233f49c858cb095d48c6485715928e3da4a1fa0fe1fa648a5272919461fa152204528a5a1a2d45644355d494565353846087098a2b256cae9a27982d4574ed1412be51c505913f4c90afaba3b44090d2821da43559384564b09ba5b8648ae8c91da16a5b9e64b80a910231472aba2c25752526a7097e15d1da5f9ba3043cc6e93d344a73ac272708c90c90c48c526a25d4b1352ba7597e79a260acabe5bc5f96e1592bab78c483b5770b79daa090e09aab6574eb0c61da4b8439824686150d32a314928fd2c451cac96e14b2b2869aa5f9e62ac15f574c79352dd1334c1fa2b2b78708dd0a93cc408ae8fd2dcbf34d0b)
(k 9 20 0x28a6cc7e8ae8b31fa63ca2a82166254062a362cc4a97f24a648e507e939166519baae858abec182f27e8a51ca918b196d18a2ccdd36ceb0fd21a64416260470992396688282518be668db5743448d9450d1384235b359cf307290e2c46a8928c1aba5b8a70a71452c22c26457709299221c3f4b4af230e59b065b9d61b7125645610c91ba24a584bfad2aea460c95dc6a82ba5dca738464a4630e5acdb3ec1770e10455dceb21c3f4628d6941162708cd1a20eb504db2dc36e3556d1d3356bb92eae85746694521c6aab67982dd0d26a27e708f10b68fd1825d4c917f1613125645896e709d61452dc318a334c654192758b48eb5fc69834c999d65b9fa5d46083ac9a96d0c93f47b16e2c52516d2963f49f8d3354db0e12d2b5838464864ad2758304929d66da460db9a53926456d27a27a504b8a963223b44956d514baab6183322b682da604eb36cfd31232216ad299d3aa7153d06a8a35b475a1a21a52d755a45ec588b71c228ca58d31aa28a5fcb69ab5dd590e18bb8d528d3f5acf30668d51c225d4b0d536c5e417543462ada624709353cceb145266584d344d470147384a34fd2310e5ac648b796e3c412e3066ad3f30e5eccf9467989f96b16e3cc5d9b61e613d26a5bcca9253ccb590e1e6c587334c3f4ae8f316e60c7da36375671352de5d41754c47ea667d9231c51334d49e97518275848ca72ce2ba51d6b03f5252ba6da361b62da574d89392c25b8b695d14e8d9d69fabe42cbf)
)
)
)
)
)
)
)
)
(br 126
(br 119
(k 7 14 0x1862dc7b851c69cb707522452ca99ee6082dc730a52b63ada70eb2b69c98a10658820cc11d630c5d8a70a71ec30475936204c936c30cc709518a324768db14b2a63dc6d895186608588c11921b6204a38c930ceb11269829cc91b60c1574ba96d494ca85748d1024a86198a294cd)
(br 123
(k 8 17 0x2620952dc698bb17e3341d4c903f96645c798b51762c62dea3887aa66382a6c29761fcc917d27a6694a1022345485988d1462d45488b2fc36659d470c48da6856331c574cd4fc0bb8b12fcbcaba51d2519261523384266a094708d15604bc732ee59aa651c9b9a50b722e48d6331c52c614be941294bb0a7334e10b73aa664ae8558b30fe52875324dd0a50a5374a98654be98958ca38918dd54cc70a2a8251ca98529532ecb71660dd12aa994134c34c528bb2c451c1fcb304187f4fc6ea8a294c90a514e6683a85bb660c71663a8ab0dea981cc753661b31d42a8fe6485b8bb18e16ea994a609b62861a654cd08b7875324ba9332dc2cc1b4c710614a22c469920bf2c4a083f91a699e618e3244fca50ca5d41a6a28a50a5324b10514ba8b718ebf8fe1bd5336ceb)
(br 117
(k 7 13 0x1e616f24a4e5632d2574b702a4db1a63025a4b79920baad2bc8a91925b83843892a1b4868ce5fa8e2f25a4a5816e36c459c2314bf1723046ea7e538a98c328a07f16e20d6f2be2fcc90baade57d7913912316e3cc398b30a5324b12ee17e54a7e63856c9f86f2a6798d680ba1e96214a1c232525234f32fc5042ba4a8a93cc6495f28e3d8c89752dd37)
(k 9 24 0x8916e26e639470951623146186096e5f82cc52ca909b12a4d45a94622e4fd1b2fc1b4294c917e57c918af9534dc0bc9812d29b93f67d5b2ee51c549e646cc70978c92be638bf24651cc3059a5e54cbb05fa7e51ca996e27211630d4543c2965f8c30bb2dc17e2dc5dad2879470ae89515d5142ba5148d2a42c4b514a5fa7e7d812a2d5172ccaf94721e699c20ba07b16a254a30b69414bcaf8bf16d4fcc721e29c2cc539a67099a06f25e56ca311727e1394949a9450da28a52a1e2ac5143ea82638b301361fc5714e5298e5f85990f34c2949a9761360da5387f05127e5b87101cc510da29c8303698e4a8ba14e0398e22dc7f13663891294c509f8a73141fc398ad93f14ab190b043d632163998a638a388934c26a3e97658830c9798e18e9f89a95d27a52d170a514527e26cb743c42c514859532dc5d018c289991fc4a8148611ec858bb294bf30428c528ad8a527e51c2949f88326c4fcba923204c706098e18e52a2e31487812f3045d90d0c11eca51fcbf324146b195d2be51c9188b8b6a163249194731c236b695d4fc56c9193127e8799a6d8b185b8c55b4a990f26e61458d3d06f1922dc59d2f514136638b18b30b38a358cc746c54cb6841a8a1532baa296e59d0f14516e43caea7e51c32a5f4c096d141314c745c28257d2f0cd08331d172460bb58c2f93342ca736c28a57cc72ce1672d2286b7945136638514c743d0b2461632b654ca192f27263a2e51cc30c29532d25d8a32960a31826184bd452dd0f28e1a55bcaf8a99672621b664d3d03a9869ca1e638504c74fcfb042cdb1c223457cc345c18e2ace14dc2a6618a70fe878574c2ace57c6d94528e28a8796e699ba12f52c2cc608b72a66988b8d31860d3514648e127e5b93714e87923061d632969796722e43c57c8788b96e69a361b634c52c45c978a3a7e518d32fc34cb73cced)
)
)
)
(br 146
(k 9 20 0x1e65a46995d36c468369d50eb11a43c6782c4bb97e33d3f2a617e5f54b57457c6493328651d6d26a614e108d2e419e469823024e41fe3ac77b32a2835aba9451649a8097ac6518f32166d8ea31e34c778f32c46d12f2a56d036dc52f20da5e53535a1629baa61e618219e384779e69b967036cb118651a1ea58d697941aa2828cb14fc16e2e87aae810e26cf133c5f8368cf38428e5f9d62ba5a4be9cd0da0873ac5d8c91a610e678ba0874d4b125e778324574f31fe2dceb0ae8da708c12548d052ca324633c34c639e66d8c11472ee30c469d607a6944fc2fd4b176ae9353850d3141b63dc628f16643dc759c21e2385350ff10e5f42049a8c133c3dc5d9c24684d57d1723847d0dc8cf3925f4469822e4514e16343ac798154f30f66344e5453845c846851c4b9f66d8f719e6149a9829e82966dad256470a1a528a2969040a6a2c45f55f2d29e87155b13f28ac285105d97d614288a518e0ba0f630c5114a1ea7a30e3146183cc4585f14a5f88318a26c618c70f46d1591f14f42a56d1f4e10a918a19e0da43cc318d422a99c27590d03ac7b9e6708b71826996a09f94b14b5649c9c209c98e21ce136c5c8679a687818e48c978cf5649e9c27f8679de18e63456d7509b9391eeb78d323652c73ca305ec8598eb78a36543bd7516f34248dad02d08a655a556414acc8b791b564c69754f44fc2b27099254c788ef1a6b684a91b1a62ee59ccf99e26e438679de3dcbdaba7980b517628c811528793d09b9a1286ac96d3fc29cd19b60c31fe5188b3cce10ff1b6788a59750cf05190f674d1aeeac89f92f5b4ae9de3d819e5748d19d2949c9de14a36cf1304cd)
(br 141
(k 8 15 0x1632fa27e649c511719e36da510f22e33d850c0866baa50ca9963314c685a9632b6565a50c1312c284fca08878ef1774fc30a778cf504e298ace89f8ef2966083bc87b0636c564e28c152da55740a9b3e58ccf19136c28ceb504ac9330ef50d753b438430a3051734c6d8cf11718e4bc192609396147f8cf3743846d831cf698d2fa389ba528768c114a66854ce134a19e6096a12f22e54c75865136678bb1b62fc638678a189b3b47999abaa7a1d6384bb96725e1de33a708d35b4182d697d5741de678d30679467091a0eb1a65b4ae939182468a995d71433c2b6ce8469827f8d35f4dd0c91c231c6d81362cc4b8e2639ba5280ef1526286d33c27e4b8b736c36c7f9ba3a62dcb39a621e4f46e9121ba34d7b30425e32e8799e36d753b417b38a304cf3b4698e12d545)
(br 121
(k 8 16 0xe10d69c8a518218e33d750d2862ce4b0aa59c233c4b8f12ea334b5028eb79393145b94331c50ca09ee18a28d4b05d43d27262818a9b98f56c2ea9baa6564cf3ac2d23359516a6146289c9592fc679a618934a1e85294b334549c286832a1d4628cf34cba8648c519e6d8629850e270a1a32a1b6ba89f98a668ef5742b6a094328e59cac8614c4937282ad9794fc0c99a6c284b9896953d2f25654b0518a93145f4ca931664c09932d60ef141384bdb0a1c2d283ac6794b1de2dd3722e2da9f98ace81ad6948d2a662982ae85f4a98668cf18aa093d2b2a58ac95d3ad753b451c4dc3b55928654ded04f4ac8bf304d31c25a8acb4a6343826099d3aa5e417b6257956ca9845c9b9d521ad6877aa6aca961892a60ed1ec9e859cac9da294c30c098b39a76aa667a962464dc6498eba862a721a65fc4e56f0a331a5bccf070a965bcef57535)
(br 91
(k 8 20 0xb500c72667fab2ce93f37476a8a19d5b4b4959434246708ef1da32469a6a0ac8ff2ce51c448f7514dd1de2941532b2575a7514628a53b45a8a9a1a077a8a574ed4d43b46e9592da4349aa86608384c6ad2286b69852fa4d5890ed07598a574a28a51433b4db15333d750db11a0b52a4314a290f36c8b8ef1fe7680f725c399022545485184b9a52deac96707f8f720cbf8c51b6638a96742b2614951b62a4c1514dd05a4ac937282ce85a9826e8c49a50ff5bce11da2a68793f07b8bf21e6daea86a5e11a05ecc327e3048b8eac287d97d11a62814ac295d12a234f704a985564b596d2ba87a8a6e8be88d4d421e3acdb1ee34cac8c78a50fb2a6574c526e694dd43539)
(k 9 21 0x8d0ef5754533c54cdb0db06d9862fd0f22e22e2fc514a39a64dc649de3fc314a28a98b3a8a6050f27e679233b451c43c7f9da3dd0d0634f143c9f8fb1ee34cb50e28a52ea7693321a6683244fc7531c2a4698db3dcdd1750d2ade9e9351460648c114a8693d26a6d8f11450618c75159d08d3049e9ba0c1374cd05b4c50dd5149ab3a624e108d1460eb28cc33b4ff060a7a18e868b38db5153f0d31da31c48ce11ba8b838aa28c1374528374609b6294588d3434669ee13328ab6810e514d33049f8e13b4669de19a0c36742d4c1374768e10c31722d4609d60ff0cd28cdb45c0c152c649da778f6a1822e43d5d0ef5f4cf1f62ba33cbe8fb36c56c679c207791a3841686d33c6d96710f2a621e46982a28618c10c31822f6305852541b6878c131419e468609eea29ba28a5281bcbe93f33c175314cf304314529b645c7b8618f722e33cdd434304384dd14a434cd4e42fa6b46d077ada6d8e10648e131c678c30c31b631c5643dd7d11a614c90e2992c787b8db18e59b3a0f733c7d8db1869c8ac80f64b8c718a6d8ba234c13743747096a30a5285a4e11820c31543fc950ea05d5143aa720ea2346181d4fb1eec28648c311aa298218e5a9ba1ba3845a99a2953d15328e2965182962559d1827f9ba33c2d4528cf06e8c138a655432da6d9ee1fe17456c6e8cf3143a9c2868282564a2ac651828d3d2ea314314709755150f04f4a59450c559c9743cc38bf28e29cdb09896d36d170bf0c1334674dd3fc5b40c15654b514ef3b52f)
)
)
)
)
)
)
(br 17
(br 66
(br 119
(br 123
(k 5 9 0xcd2f2b08d2aba9295313f26619264c4c9a62945584b9b6334fd)
(br 112
(k 7 15 0x19e2ec518ae91b15d2dc4944955d0a134a11643ada1f4a315a16e4dcbb3141ec2ba5b8bb3ac9d14a29646c0a626c8d25e9f8a533418a1461465b9375753f0da1466c4cf15f28227e3ea5051b5758513f2b63144e8bb514529da2c20cf21c8b9532822822c4a99372dc4fd6b06689b91a9f9534949caba728ad82eeae93952cb599e19228c929393ad35)
(br 156
(k 7 15 0xb116e1762dcafa7e56c3144cca58bb3049f89f9a756cdb0b113f2dc5d8ad9b66880fd25c3693f314ed1a242ce50b793313d305172be13d304ab0c13cc18a28497162ad82b95b36cd309298a4f426ced07692527a56d1b1762b69f85dced24a4f54b28c28246caf9532de52d97052cf117e5190b15620c5daee2964f4aea2ecf9b10bbab654cae93d04092e2dced514cf0588b7574b693d05e4190e2574c536ceb)
(br 189
(k 6 12 0x10b14716e7981ecd996e2842dcfb11b16e799360f34fc2d29996e17e528798b1344ad9461253fc63caf9a74bc4fdb314542cbb13f22e56cab1250fd51c78c5196e7587989b9823acd3)
(br 57
(k 7 19 0x629a726e648fd3ac8d92f22e39466869c7e8c10fd4bd4722e6d8439da5f8236439b65182fcdb0c91ca758314bc94358436c9f94357c43c9b9436243ac284db505330d10a9a1e504db04d8bf32436cc53ac570a2a1e3050b2dc4bc8583acc913d28a28d0f1425b8bf0668fd1d63453719c314609692c2344db2ec584ae9853a65a48586d0b918246c5d9b628e6495607693d2ac6d9823acd3)
(k 9 18 0x7292a3441da5149ab3a14726d250ed28a4d47e82d2ce8ceaba6b49b495791643cc9784106d90f1a64388d8fd3ac9519a1fa5c8608eb0ae18c6787b1162ec531351ca3b4758cd3b23f46531419a3c8650a51161e63acb71b62ecc9062946788296678b928c33cbb2ac7d06cd1b182ae82a46090e27464ada2364bd450f34d4528ba99a3f40c93ac5d9b6047314cf1a61fe36cf1054d69664d695d3352528434c34cab0ce09e9d66496e2ed430a1ada5043c43b55b5140d698af0a8a5055d1452ba143182254c56e478a6a4f434c3fc678db1332dceb4941a29e8f12942b66d8d31da7e8a095d1fa4945299a27a514a38d30d354c5bc67cafa36514cf1830ed5045bc2de21c971b669aa657d85033c66a7aaeb260db17633d9f0609763ccff56c192ae89e99e33e69aee1332dc5f854c5ba4a2a69a98a29428e2dcc91a67e9d6238ae94509b54c1174f4a2a3634ccf0ff19e1825155d64c1762dc3b4a30ba67b0a0a354ca50cf9a646c4ccbb146ad8a19350bf4949e8b094a0db16e648d33f4eb05f8b7146ae8a9a8abb80ad386145a4afb3a648d316927a5d4d10b11a2b69ad13504391719e688d326e50d3d13a728799171b6394fd026cb72f21f4a18a14947299a07d2f2284a299e7683286d8bf26a114979421f6674fa935254768ad036c4392e648eb34c4d42ec518798b72a4649da6782c49d15a7884d49e99e7281763c469a86928ce82dcff19e9e935394d10584b4a4a56c76ada50466ca0aea0b111a505434f4cd11c0cf15a34c68a4a27a26ccd0b093d25e679ca0cf52cb79333b54706494127a9f9432ee192758cf076ada4942e4688e53ec39476a86b083ad1b21e28d532dc34c33c6d8bb96962c33c6994250d8f0a511b33c699920d31926b5355e5171251fa6b4c283f492a965d5350cf4f53701591)
)
)
)
)
)
(br 95
(br 123
(k 8 15 0xb69c29fac218f385630671e6a581c2324fd0b526651d610b71fa92b5a24a51c4e95d0e11a67e82dd3f2ce4cca393128a6eb2a1173f4788e12943840fe598ab5ac2947e8c90833843f4a29567988abb82a4ae9ba434435391632ba2da5145a8a53843843854514a64858c70895654cd0ae9920fe5c5233ac384d33f42da678d3137384f35042b44e95d0398831561a68b88b38458cc93f43cc7ea1a58821e9faba1372963cd5d5ec28e504b75d4c482dd3f2ee16e1b4bd90f574b195928eb68575410b14dca594734c17b28c8792a2c4e117b2de4e48b99505bb4a4dc6486497716ea0917574334bb98521a45d630ab2de655470ab52cfd0518b90e65b8cf0b5828c41aeeb39632dc5ad470e11562744d9e64a85acb719eb6831e144b70de18c4d9ba274d1514d5)
(br 121
(k 8 18 0x3066cd3f1fe5ec858cf2de34c1469f83845584bcc4866bb6b79b32eed5870af613d5dca34fc2dc5b50d27a29427a6d9fa758a297534d6905a4a34fd6b51c33e13d21ab49854dc67858a8e5dcd308693527a2c53716e5dc2c44957751ceb045d6d1172dc69a7a16ea28d546d591d50fd19a9e8d52ea0c8a8edfa8a102174529774941451aca39c228e688d513533c36c6493519e4b8a38cf19c26e63c6b2de33ca389b90e698d596f27e8dace1a636c19a2c4c55d46a8335b328e694bd8d34944947fa8a1f74dc6a9174d55952c74c6085d1410c55640de2fb3e75867ceb61c28275ade2fe24a434bfaee1a66955926a2ee3425fceb3854b16f07e8c51c29bb5652c1aa2acd587f5dc6789b28c1c2c39392ce8d81fcb78cf4dc384e5870aee5b9d69f806b3849aa6e7597b2de16e25cb3a367f8598c112e5d420c4389b16b4c44b9af34c5fd1b45d5d)
(br 117
(k 9 18 0xdb694694ca95231644cb18d31831b6598fb4f42745993d434192a387295f5057514121e5dc9b93f5741fe15c678ce36c18a648990695594dca594538426669d4736c678f627e58ca295d27a0ff18a2ccc90e51525c44599e34c8d0c919e21a574e1166bb80cf4fd0d13a4dd6127ac496e928628728c927a514a39fe07b4dc4dd4733c4fc43492a8e21e1594953701ac238debba7e0f1a7eb0a8e3d8a39cb312ba8a396121e5d4768ff60cb728c16e9f9332963fc5b46b57551c4f4ba9894dc5b44509199b0f6678db19221a5282947b115253045dc43415d19eac96e34c435890b71ba3b4e15dd370c896e9f8694e79894dd9b13f2c2c181c24cc6996e9babe34a1caae9352da3744fced48c2dcdb4e40a30ed28a6457917758ce10bb9522ccc90731666d8c198f61cb717f1ad21a1929ea7e60413d2dcdb1c234abfade08a5c44a8e521a4f56909e96d2dcbfabe0528f6b0a96a382eee598f3c6504a3822c599929e96e66c192d699f10d504a3a469b9fa16f2825b95f14128a57d3f15d28214160d3f61d1b)
(br 125
(k 8 16 0x14b1565045b8a90b72664d4a39a22965642dc9790f5d4ca93510f574d512f0e62465ac858ff23618b2ec39a5e2c648c8b0bda5e4fca359c42c7f84fd6d5fc5dc59d3f1a6b58b5a7246c2d47284fd772825a50d2da9790e14a14b28a97a7ec382c65ac7f8d35dc6a96751406e51a8257c28c86a5e5b8728869454fcb69230b72da3f5330b72960732ad3f28c69a8e70834e2cd63296338395592ba2cc28e6142b8cf18d4b1252da3f462a7e19e3fcd3ac64b83044b8fd51c879cf1691612b257c9b30a58cb74cc58d230608fd1451451aab683da7a15d3f51c438e610e26c9e8b5a8e57cd336c4d42c6a289fa7246c4e8a3a4ab681662644b89133cb51ca32469a7a2b4f1)
(br 105
(k 7 16 0x10d1613b46796e1fa4f4ac8b742c518f184c8366c593118ce51853846da8219e38446ab22ba8584cc679b627acda362be236acad62d62dcdf9468b8bb8b121636c3666782ba6aad6584e12724f46e82345096e28ced0b71461ca8da2e1ca354439b642d590b71ba23433c6ccb596e36ce10b71aa36ced5150f0b49131c25b8a313530e1daba96928ab58399fa49547)
(k 9 19 0x4e46fc5591713516e9b83349b9aaa594728cb7857c7b1372ee9797646c1673f46282824e8e621c599332dc2ce2dc7338405da8ab394b2c67e8c50fd034a409ca304731ac58c572dd2f19e8d82dd691ba25d47246078a8215c9a9330fd1caa585993346c9707e8a91ac6dcbf88db0e305331cd1736c0ad2ba408ce95d2a5250ae9a51629ca6a2b2574cd0645252ba9f9354342cc06b5dd1713625ca30684bb92e45d6d0c93152f0b30c644cb710d304ed16d26a5744fc9aa1a6880f651917116708b335421c26cb714b6242a4c508d9391aaae94515d59c628528a9434e137422c6a8244768a55dc4bc358be22ca324622e52d1b2261da4d9ca15908b52ca3236788294fd1e21630e55653d0a95145753f2dc2d69a8b58730f628ac79fa2966b4cd8b13842c65a49f9fa6252f59c1769798910ec381ca5b96d1c2ac93304f0e64cd4b45cdb43c4dc6a88b25e58c4e45488b106a294114512f4f4599e2059c5b92358c998ce878b583845a4a08ce2ccfd4bc439766da160a316d21a99a8212e1671cab198928d3d0971765b4b781366e8971a25a8bb0bb1e251a8a2deb08b193d2ea42d370708b49ca5d84f53716e25ca3504a38b497b06d98a5ec76a8a1ca3b57552d2f0a39ba48c858ab1762d648ccf1a228e4cc859b613312ea296d26a7898210b43c5a96933e4cca38568c5112295450bb1665a53d1471c2514db1473c525058c598e15ecb4aba0b3262b68f11b6394c4a7a494ac9331872ce3fe36d3d52c2dc2cc4b8b192f2dcdd06e9c2b384b96736d4546cff)
)
)
)
)
)
(br 103
(br 110
(k 8 16 0x27e46c9893943c6a88d8e09852361a26a9c22fe1aa9b83b50f27e9c8f7694a30354bfb5a564669c2b48528b532a6945a49fb66166768b4864d6f27e58cb713718558c7d93f57c85a5e0ed34caf98911a9c89f88b8871362dcb4b120b345cd31311364bd7f46d3d1392fe1593dc468ed4bc1136bc7d841344d50bb8b7674574f70b704d8fb674d11b6978528b535428c5b92f1b68d9c20e11b4ae89c9526288786155d1529c9932365bca39a60db1062d45ba5e85a8a2a650454d6f30258c5053f069ab256d3906ab925ac43c28d3956466aba8684bc668f72cc26c5993918a3dca9076a5e2cc8110f05d3dc7fa1a1aa4bc7b8cd4c4724ca827ee2a1ab093107b9aaae86155d33a694b0a7257cac8c0aa632a9e8354f72ee54c9e92f2c6a289fa8ebf8548bb145226518d31631fe34cb71412a6574a29391aa7b836cac92f1ee4f4b31168b94717d6d)
(br 118
(k 9 20 0xa99453028793f19706b25c2a4b727e0458be9e93145d1b087ada22c44cbb1822dc58c518cd1826da5e1351a65a8a90be15218cb73cc04d5171b42288b0eb28e869232841e2a99526083351b1fe36cab12f0ae28c7f91b1d65d8508c90a9a1e514648c63ccb726c09e9413225488b0da48d990c1435751531e69a80d4a90da4d54509a84521a508508872a421e9b9761b622c7296e2ac46c8b8b71e64bcc926c7d0978972eccb94722e28c22c5196e3245580db2ec608b743c28d134bc18cf3284830c11411aa2acb71372a428a8793f11746c2a46d9e616e3852f284890d312f2365849c89b8c95743045587110e3850d1b428c9b8519a626e759161562dca982c90d4bc31ea3a826d8194a08f1122518ab3943ac5181bc558c165cb194213644d0f1165498a0d32268785d8892d413917ca302d53959c5b8afa265d82351728e6988b9471a64d952046a72b381ad6728c5584713625e08216aba9462ad170f351c810878656449789a91a48ca09ca56897834d1b1aa4bc6288d90d27219a46872a5e354b715d1b6cb897ace0814bc6aa6e8794703f87b1166682360f6a9aee58d0f06e5184d8d336d1711748c5042dca09771462d48ba367f83354b0c5a8e1fe9f9461fe2dd1b3ccb3)
(br 134
(k 8 17 0x879822723540a511a5989b4fca9828cb48ad1a626cb74f50f24613625e8792336c156978d544c4fc11a6b53f28e929fe72897843d592de9285a56f50454d3528e0a31368793709b48c558979f69f9c22ba54ccf94114616e34428ca39af26e4d9aa7b828c6aa7e3dc56c5656f04db3e28c5a9ee699e618a15914a9b93f28c338f717716a314153314c88bb4dc9f94728c6d8b91ee92809c8998a3843145c8fe5c4b703dd5327e58c5dd5b4e4c10bb16a2dc6286089b16e315af0be2c63ed7f5844dc7b8a08d31823dc9b0c52dc2c4973cceb)
(k 9 21 0x2d60b49e234c9a8fb52cb889fabe51cac8ac99114b314eb0294d1102ac9c2928564a591b27e4e452d69494b09ca2963ccb89aa0d1384b48f31e21d610f28c5b9a21593c4b3314565351590d16442e8e1355450b315215928a09b176a29a21b4e11a69287f89c9812d6514e14d412332246a4a614ba8652d2504e52b41c28d9391e64fc3cc4e4eb29632470a6a0b488b11a879462ac698709ee1ee798b335452cac86d87d1d64d4c91e11664683cc8d1b6d296949448c35a3445488d494629c224a699171ee568858a59c227e919391d60bf9aa315590a9a3658492a962a6988b5a7eb48548c511313933aac91ad286a875a722cc42d23504e55742dc3f93928267cb488792f044881395692e24fc7d452a9651c394799232a612f3dc8d8f352c18a2b4558b53847ba7e146a39716b41b31b6d688d1ca3dd0f054d0f1fe708f3089694a32d2aea4a0da28c878b3354cd04fc811a2d68d68b92343c47b966079a5e9f9592a61a6a382c46d28e3840a83ed2f226468a397717454a8a62810b565392a618a36caea4a878f31fe2dea3a6a27e4bc8590f1ee2e42f89f87d8bb9eea289ca6a3cc26cf10be6887b93528e8b828e7894628e5895925e574b335446c698c98b10514ac97628c811529285186d314e11ee568368b303dce11e61ec468f14fca9947494cd5b43dc1829a8b73127582cd251562ce264fb2d60b327eb6a364bc8589f94b3cc16e2ccf31527b8c10798a31829a95f13942c494a92844d48597234c15f344a2b1656c988fb1423045b9d65a84d87b9b60a321611a34c458db21650b3234a2345a995204448655991821b49b3c4cd0a094a2a41911acb11522ec789a21351329299725e1628d89a89925e46c89272599ca05aa7e5bca59a235a12534caf93514ac88813949c8334c9296294f72b53d)
)
)
)
(br 91
(br 127
(k 8 19 0x564c50cd204a28a9145344e10a504dc631fc5192e097a82564c52ac4fd2339404a8ba5ec628b316a3045496d514ae8c8a7a6e8514b5087a7a514999ba2ecd10a095d31468899a6a12e3753d394fb01562d53d1465152f0409462b9ba7b8548950b195226cb08b33b426cb50bb8f62c4264b08bd92350cae93f282728b331410d0d626cc19891624a98a7084f4b6b2a28a504b6a862ba2c260c95166628c18c546cdd17511a2c4c13ac1451ee5ecd11461414fce103dd3f3244b9d6ae9430eb14328a4dcb1564f3)
(br 121
(k 6 13 0x139564a095334c4d8304759a6166a09eeb782a6b79eea383ce42cd31eec5ace2d20b48eb564a39a6b7a6e1925d4b783ac668fe7bafe28a6446690d27a1ee3143246d8cd5043447591aae851cae90d344d98db59d3f)
(br 125
(k 8 18 0x7e9452a615d54ceb16230428250d230eb166c198f2a6b79771593063ac34ccb89b1465dd6b2622729a8708db1ca3753310b2eeb196106d90b58d3d0bb88b2de216224b36bc1ec470c61db136459771d6bfaa687816a3f497116b79b32eeb385dd972625fca993357c3acbf86098f2ce6bc7f51c366bd8f70a19531728689513a3f4316a284aa1a28a689ba28e599aa10f434e50649ad0dd35aaca8a2ce315412be51c3dd531452de3dd433848583dca336d2f)
(br 117
(k 8 17 0x384e58b331e3f8bfaa61912ea44c7f48c54ca083744d9da9c89eac2af86284b125162644e15bc2842b2514dd070a262de57cd32461789e931272bf85658b18a1615749c8c52eaa998f4dc6b08d0f628c02785718a518db6fce98d65bd532464d8146255531623f9831b659a1e2ea494b48fd51c06e9410de25d6f17c3742b8b143cdb07e98f54c2ba7ea461bc878b5324f703842f9af32eae95f60c3041ec585470b35dcaf9923953d02ba7ea82649ee0e528a35e7ea8243c43c7b36d3f)
(k 9 20 0x1a2504a289f8bb15a334c90a096b2a64e55d12f13622c294d15142ec083142ca9faa082ba5859530aa0afe63c879531a528a9799213d43cb78559131061bcb7a821532b29c97b2c697a2e6e848c8988314103eafe59c04b1bcae97f274b18be6e8c928c9509790d1fa43c20887254bb0dd2ce0bc3588706f44c2391613f5b4898cb9754344fcb7aba6881a26e8fd4bc919366a8c28aea7e14116663d8b3662c65b4176b39ab5152f3740d6a095613f3f499abe16f06b27a7ea361aa489470a08d5375331468b82ba668a14fcc285fc2ecfd4f41aa614fd5b42fe3f5854343f55d0ce943166bf96751458c37a666e9ee06e9da9794744c06f3dcfd2d251caf86a97f1229fa462462ecb48af9694cc2a65993f1c21423143885090e0873dc9996626623b8e17221db30629a75149eac60aca8a4fc9ea5e624a99361631421ec4b8d62729196944d7f163058c7b9392d29796f4f4708b11aa4d5590c498f4f4aea7e17f1acb4aa6d789f95f26625ea2b2e879b61fa1533546693d1ca878bb020d4121e7ea5e85842ca094345c6241663f5c754cc782ba1fa5b56330e318b198736c55a82272ac89caa68b8ae872ab254d1b06d8e52a67ea16b79771452d25dc45c6dade44d471590f18b11aa318ab5bc30a6e8ae9595bd0b2269b83b464aee45c3b42543f8469da3dcb30b35a4608b096d2662169e9baac8b1835476ab2b586a9b642d4516f10e0f72cc6088e0f721c2f0c11669b83753718235aa68780d52f63f56f2661fcdd0d508d8fe4cce54c51728e2a64c50f57cd3)
)
)
)
)
(br 127
(k 8 17 0x25e6489b1526e84f4c499328a59c979a216a45c66a362b6bd8649ee28cf31ca1ba3043144fc18a5986b46ca1a8221e46c51ca31ec2669289b42c87060afe338528ab0d114506e60a86156af935051c3d8ea4d4a08b1434c525cdb03ccb125c4d84dc4b87927a114c91a236c25c3b45a9922c4628db3cc27a648d11b6b08c48c51b68d8c10798fe7b96675833468a1a2b648c3442b643ada1ad1ecbbaba9f9350a515a31433a8a92821d2546c2ac468918266ac91a42c2cd2f4dcbb8673143eca5883246689ca18a59c6697714127a9b8c13b40c934e3da4a758db0991da142394cd192344324689893ac608db25c28a708973dcbb)
(k 9 17 0x28a438a29922965649c94538425e6ea161aa374708c91da6992315b2722361ac2b82b946305530b31a6304b58bb42c42c998ed0549ba384859761c234c9a946b380aeb793317644d7f07dafe3167e8dd2be2f85d8aca66d79230a323634248da72be2b65152f07e9622949a89b15d970609a23245d8b30bb28c294668b311b0f64bcd99767e95f59c9736c32e46caf9b67584b83542ccdb25cd311638415c4397613312e0d521c7e8be6d8eb0db2cc36c709569f8254688dd18c6485d8b136c79803e28c87354334609b64d830a6daa67e8e14bc1360c154c6a90e6d80c63049b36c438529c29784395348d0f01524fcfd3246a8b928c1e66a8db1ba2b4519a622c4bc3a8dd1822e4699563783cc0a54bcab10e6e8b10409927596609b3cc879a63847f3dc0bf98f1fc5592f3f4dd03c4b11fa4b8588871aa19d9318b1368d8768dd1ca46c2364d56726e2ad6f1ee384df8fe2824e43754357c2b228c6a8f72cc3847b936879a642c2963347f0ed5fc52d6f1ee02e4508b117c67c6f25c4dade699e627a52c354ad94626658c0fd2cc2c4a114a3045f5bc2365888d956af82b651867236a5860a7a878628b3ade226ada5e4b832a588c12fe4b89ea1e2863f52f0b112f2ac878a31bcf736d17)
)
)
)
)
)
(br 110
(br 155
(k 6 11 0x7f8f704a8cf1854f4e104b9130b79869e96e1c2919d62be52d0d0cf3dd3909e985384858ff2fa139384609ee21e3fced4bc02111a5ba2e2ba19518aae98e858971921a12be324b73ac48c378ab3dcfd)
(br 179
(k 8 16 0xa9ad24bcacb5a3b4a095d27205ecb79f61f63c50b19e9789796b3fc0b731e7ea82114f75f416e2ecfb1a60a34bc458a933c8d11b25e5eca19daa284f49f8ff46c6186d8ff4bc3126d8e10d330d3921a3a833c8785ed1b286638679161b63eca393f21e7e87e85da861fcb588b3dc50cf10fd19e4ba8a3b417718e5ed393123022d2255b9312684fd614272a2afa3353d18d1693f50d29425e46c549395f410b2debe8e114513257ded18262476a5e1f621e69a361c234c5b9174e44e50d0a5ad25f4fd614b514713217631c2650b0638db674e15145eced27a0a9ade7b80b75749eaded387b45c216a295343c36d3f0aea82514a393f64c3ec8b831c87a8a4f50b4bcfd12f28e58d8913f06b25e45c6990f3f4c4ad60fd16e18631d9d5a4675591912b2a293d50d95)
(br 47
(br 191
(k 8 15 0x978c151cb59632be9e87b93f2964e55d0635532c6b69692b25f458caf97d4f4b50be8f495f2fa9eb4a564a518927230433c609394341fc4b8990f71c29c8ad2365289e87596a7689e9693f4ae828cdb1d63dc7d90d1d44e44c8c1216694af98911b16e4e55d1da2ba7e83049f8fd574fb25585153282216be83b4b18f12664fcb55b4a396b2b21ee36cc2abaca87b8ff0c72d4cf88b1b612f5f4a996b2961477156907b8e0b2aa197b564811990ff08b3dd4311a186bd8564b6b3236ce11142b26387f12e1febe89c99e1fe468ed1b4674e29431432f6ac9a532a6349514b2a64fc8795207eaa661cb5ba25ec5ed5916d1fa52cacafa1c23f59516d3b5850db1fa4e41b6324fd27233cf708da8266d3f57545)
(br 263
(k 8 16 0x57ca99592d2634fe84f46693f2f6af8bea961daac828e52d692d657c3049c8995653d13f574956942d2a989e96b564aeb2a0714c48fd18922e9c987694565954f476b3275428e635692b22649c97d434a512f1822ee4fc7f8c98cf0b72eca5a5e0bb3dc7f8c727ea18a99fa0f7564b6a72cc8be8ff2a4282b797727e5ac858cf575450ff1412be1b62555d2965151b0c48e15bcdf99f0db0f630c678a543c67cc7a2e4fd3905a5592c657d3d067b1642c7f8db16ea2a5e0b796e7b843d3d28a4fcc71891864b9fa2961d69c8b48b53f460a1ac28a584bc6098d69454c51c459533f5955a42d63329cb4a654ecab212f2b2714caa7a51ca0afa1392be52c7b93f6955d0305cd27a18f734caab2cc8acafa6a4c68a90f719eaea8a3122c654c22e36c755744fd4546c564a99412963daa2a5e14a16e2b5e713a25ed29892f69c8a294b27e4bc4bcf70f72dcfd615af)
(k 9 18 0x39e7b41eea3b8a0c36b5895a4b595f16b272aca7a15943c9f8b72d63dd5d1412a616e30cc48d306d4e460a7a21e2dc36c5ba725ad5d21a2a60e2978afb122d2b58aca721b616e9c96b574624ed169272574fd0f721e25c7f9f64ab0a0cd16954c2655916f446ae92aca8cf11727e57cac8c48c10ff1320bb3dc7fa5e3ecc48c10754e58532a9e82d2a99592dc4bc679323049ca1a14b3844c8879867e96a028ef896f0e2b49892be332acb4a16e46c2b25ba7221e5a4fd15ac28ac8c728651c9fb2a9e88d8db18e3f57d1da2722ec31cfd0d298d5a4aca868694a17733c6083d9b63f485861cbba727b96b2860a59ee6491b21e3b4858304b736c2ec5b86d21636c5199e97863d592367f93f05ba5e64cb58cf51d451172a602ee978c151c5aad21fe63d632be1825ac9cab2d2845d6928254caf843cb1a5e2d2b5ab2c28acb2a9e812e3dd2f2d646ca3a7a1faa0afa1b931e296ce8d3664e29a519933aca8b195334e1ee7e9392d66758505d87b96e42cbda5e25e33d3912f0ff3dc63a86ac98d04088d1fa42d2f28e5ad7d51415312f11718ea19fa16eceb2a2962dd85182b49392fa0b7614265955650d13f13943c16f34d1721e3dc9510f27e45cc2b2a2ee4fd45575af)
)
)
(br 191
(k 9 18 0x6b43227b5ad07b9db33ee2bd2b4a7a1ee1d63ec6da7e52c9caba1c52a6b69591395f457c7697d4f4b517d17d01faad94b5dca3b3239a714f4ad25f53d694a50e296a0db0da66454ada7e87d89d27e52c2be1556d6950d11b21e38a5dd3f0cf52c9caba6289f94114b16d0b72945657d4e44e4c143422e3dcbea7250433d4b574272ad9530ab1b630d4b3f43ac36c5b86947e95f15a5285505526cc716a1ee46c7589b2ec7319e25e3fcb598619e3fc58ca9a5e2d24fd6b1590ea5f5391812ba7e89c8a9b12264bd90b18938a7e8b259a7ac28264a98ed27e51d6d1635f4ac89f9634f41eea993328e43c9f8a0ab61b66144fc8b8c73155d3f43dc199314d0adab1862a82565436543dc2ec7b9b622c7f83d88b2d43fc3f4db116cf87f8970b6afa174f70e0afa1922e98e368ac8234e2969332e096b272b68638f75ec1fe4fcca98e0c1664f750c450b195b2dabe863ccd85b8ba4f5c55a439a1fe3dd9d0ceb82caa865ecbeab24083f4bdb8a50c1fea197b56468da532a6349505b4b5afa7f93f21e5484a97b1c22dc384ad05d89736c648c33f49c8568c52f6ac85b47e933336504f72363ac5b4b59febe82ece12f667456c9f92f1ee1b6b19faca8678ad16e16e609dac28648cf32a1c554c6d8bb8c311a7e93943c19e2dce11773dd3f57545)
(br 215
(k 8 18 0x31246c60b5a09956cd6816ed6b120ea234c15a4304e296b272ac8b59664a85a5891320db664c69894e4a56941a6714991696240b32dc69ab29c88d8978f722eac982c28b196b65425ee684bc9cb3a1476748d3ea12f6749cb9a655990950a396ece8c15a416e3dcce9324e48d8c16145058d5142721fe42c6d93958d2f22e22eb791b14556ca396b2bebe83fd2f0adb025f45a94546c515433b458c1021ed6b49516ad2ad21535a58527250427acc8a994b27e2c67bb0aa28ad9472bebe9fa147043c7d98e3dd951536145b9fa305692722de58c9cafa139614b5995286ac8ad94b272564b343406db4e5dcfd0b7674c996b0628ea234bba728784e57733c34d5f27e0673f45b8c13dd5d)
(k 9 20 0x36c30a979932d62a429687a72a2828d391323049f96b5742dc399231a63ac2728795d27e639fa1ee20c2045a84c8c28b562460a7a16e26460a8a978698eb1fe71436c43d5d3141d64c87f982a2a361b61b454845c7511aae8e28a516f25e6d8a9515390518eb1767b8d30978572de6394736c8583787f43c15663a2e14a618a389790f31eb19771d65b88b8b71864b9fa1822ec978990bda364e45152f05d3f4c508d1543dc5b8618eb2364085b90b1866396a0fd25e6d9171d426436cfd2d64e4a514c31c2a87501849ca5e6395d1821ecb5864a362287b87318c3dc30cc71b40e23051b1c24e47e8c92a41542281ec389fa2642294a46c8126dc113925e0f73042a84bcca9ee3ac8790b3f438446a72a288d93925e3f4b50668eb1b67e94a5982ecb705a96d6946294525e4c8cd97716d16e6b44aa5e574c1033c979472bed29954f58910f09718e14569c9190267cdb05ba1e54cafa167e8ca97d2da514aead69886d8810408a915931a6243044198922eb492a26c4e4c494ad29954f427e638c096d3dcfd0ac85d89b1b67ba5e3fc9fa8aa183dc5b89914b3052f0db18e25cc99fa1d62dc14a6d9ee33d390a30b5ad21d45a9fa2dc3ad391824d83acc50d31d63dda504bc7fa8eb4959654c6a862cd0d)
)
)
)
)
)
(br 109
(br 102
(k 8 16 0x971de51c106978890f60ef34c399430f63dc8707b0952947692e60843c9713119e4fc8704fc7b25d3346c0979c2b398728e3bc6549749433d0d1da0f625c20c438970ca7690d3144a94615321c3dc598a91824b89fb1a46c51c2f9171de6983bd2512a314a33cc25c1391924fd2518a708f128cc707b0b10830f23d8c143c294c91251922c4b306b11b1e64180ae29a5e4fc9b12e282694bc8c928cc70978f320c4d8a50c91624b9ee0f6204588c93bcfd)
(br 118
(k 8 17 0x3992e2962dd2f05b9deaf85191b11b31458cac8c33045149ea5e2c65ac8d860a5e4cc38e574b19fa304978eb514b743c9f85b85ba5e14b28a978a596b25e61a1e2a643ca08d33222dcef65c25e77854caea1e3bc758a2a7e5bb0e02a4fd304ba8cf25e4b84b8d32fc5bace26650ca28146ae9455043da7e59caf859d1b18615d0f21c16d3f43acf32fc44d2f0eb27e5ac9799e27e514528cf14656cef51c17e7e91b2862ba46c2cc5f8cf1636254b09751ca18f629657c789434bd17)
(k 9 20 0x758af92f21e51c2886b0de59c438f618e518ae8732464d43ac438f728e2ac7530410f25c518ab304f10e28e28ba4d46992a18231c5d9351a657c1ec798f7274c912513a588a192f01e9e669497839b124a8aea4a2ece143431c4b8cc8c690f4d4ac9451f42d61b431d0b30a4d4c11c29e85d8694b70b194b31ad2a864d4c11620bb2dc799c28694a03d1645483c96917d2a54504188e16d494bf0a29062544898e07b0929292f0c928c9722e3685bcd49e70e258d7516351427250ca31823cc6d4d41462dd0f08b95f1b46390f4d49f82ec4d4a343c9fa8aae828e3d95b1d650c6b47d9822e860a7224630479a6a2461b47587b4940ff28c7990e6489292e4e84b8cf16e43c50c9c8c131c51c6092f21e518d30a59fe2dc52cbf19e43c9c9d60cf4bc5745da4a7085194b0a5a8e758d33cd0d3140b49a83288794b4d45d03ec993ea7152f2161ec5747b8972ec9513512a1ec9d0d318e6184c84e8950bb146418518991e44896e1828b80e21cc9920c0d4368f2638398650e263c973141a716e4b8c089a92e1b4c12ce2cd0f10f4fca389185759f1662dcc145c3ac69c7d98234cef052c954bc1995d3dc750d39170ef1c44343c9322dc970ef17e5d80cc358571e44b98e1761cc1c43d8730764d45a50d25c25e3e98e0bb12e3d90b2fcc12943dc1eea59473bc8785b89717e3d90b1860f61a70eb1de3892e3a98a548810418ab31c31ca31312de1d69c85fa4606b43ca39171de3884d87163c972c40a9a360ea5187b43c50c3dabe0a5a1ead86b10d2ed2f07b4fc12f514a1b4e0f6265913bc6992e51c28a518550d60518e63ac750751f43321b4c28e2264a525cf70eb13602e90243454a4a1547d1f11069a84b89b21a528d331c28e4b8bb2ce5f9920f728e4bc48d0f10f1bc9f96e1525749e93505b90628c5892a0bb25e254549064e817cab21e5289a81f4571121e4a513a4d98e18e2ec5b8638b1254bf384fd)
)
)
(br 112
(br 126
(k 8 20 0x2945a4a59d648c1465a4b78a594116e58caf92316951ceb2fc2dcbb19a04a9d65b8ab34c85a6e1d650412a5b94701fcd991a1d64aaba2d25b54716a7997e2ce0aea38ab3ec66a7e05dace51ca597e30c52cf3216978146a597e30c0b711a5997e57cd32168b82949f94b2fc6185f9a6878a08672862fc2c678db30c9714d095f4bc56ca09532be9b80fe294ab146bb8649867986853d17e2de57c5fa8e4fceb09b17e2ec61a1e28e43c369a663843ca31f617e558b307d0fe6485f97634c5146695d0b195d31c5f92a588b482acbf52d890aeb2a2ba12a4cc4196ea2a820a095618d632d652d2f0668528c719abf8fe14a48d0f0d998e3352f54cf7)
(br 146
(k 9 25 0x514398a92964d49c854ca18cf31c2a6515ad30616f664c2ab24087fa6a19e2fc7b9632a41743ccc71ee1cc6d5b41d642c7f8f75f4614e687b8c7102d68ba1591667f95b4d53d0cf0408ae1ec6785528c0890ce3d9f63cc6787b9360532b61545d28c1165f8ff1ee154b32a427e33c4fca31165f89a89105a1c42a9665a85483896a5b819c59d2f3ec18d204673fc2050f1de0a933c559ee0e23bcb72ec1122ec4d4a924622d0f16e51c7985d9de6185985503d0aa574a93240cd8ae7b90b2ccad9a656834cb71661fc7b8ff0a9324778ea1c32ec3688121e27a1b4a595221e5189a83d87a1465487998e1524d4b71089025d96a3247d0598c918633c810a28519125f88b0552cc43cc3192548408a90514ff2f21c481116338ef2ec6991a0da0eb1a6d68ada6a9e92a16e17e3cc5b8953dc2cc0eb1ec6d0ba5f96a22c17e409371ee0ae5b8ef1165d8ac83d33a4f43685f5392467998e324a508b14b06d0fe2dceb19e22ca31a317e3ac5288b2ec5a84dc33a9babaac8a995f4bcc70a313710e2dc564c7574953142c6ea84dd6f2f607a21d4b56451cadb4a5f4c68c98d319e3acbe98527e60ca984fcbf52d5d4342163fd6730e34c7789793d3dc3bc9ea8e0c915948c9f98e52c31c978bf3dcc68d33cc4fc778cf18e8d87f8d3052d592a68791b1fe51ccf1792da5753f02da408a921a58cae99e8794756ca305190d1768791b033c5fa6e50d592da7f8d7986236798ef1eccd)
(k 9 20 0x2d252cae89e97f2b25aca29692ba5b8638ff1ee79816e45c7b8f34f4ca8adb8a5a8a506d1932fe1a6a19915a4c28a90ef0c93fc8d9431a676a8a28aae88b98a3343343a85d88b19e1b4c506297e2dc699e650d0d0ff1de1a679a6a5682664394716e314ad28619352c639434d466bb207121e3bd5d05f8b70e6b495d34a868cd19915b19e0ac9d656d6f07597ea59e6159655434341d61fc8b8c71de79aba6283ac50cbb0669764cc8788b1226343695a3cd0d0ad3b4a51230a31a631cf34d410e31c31c5ba1e33c33d2f08718ea198a4f54567427e4cca99432d42b62dc979532be2b662cafb4a39a54d952865aa7a31422e3fc9fb2a0a31f639856cff21e3ecbb4bc32a638d315279a1ac48204368a2952678529f62b6778c29432b6226c68f32fa046c6d614c498d2946157d0c296f4dc6149b9432a6c593f1d5735954f434ac286d16d43c858eb514b50ae94b43c978798a30cf43c56cef4d4c5033c513422959533539)
)
)
(br 102
(k 8 17 0x18f07f3dc27a4948d2fc2d4b3821d932d22053728e678928bf05190b2d46088d1471a60830fe2acc51366388b10f1ad28e2356d2052533c529e215b32430cc51692fa3cca50639864a8a58c10cf8c733c0732f64a99233c2ec678c3294c1564b68afa7e0813fa3142e92f1ee54c7ea6e15332469a864fc3cc678b118654d4b5a5250c512a137564a993927e17525574ef15d14325e628558b32ce2961fcbd8d33cc254a196d095314a35d428c798650812d45d027e4dcef2a6ae84dc7b2ba368a9314529820a387f2de4fc699e65f90f0bb2da30cef3f4ed)
(br 105
(k 8 16 0x2be051ca3314bf21e61821e9298a2d45b91b33c1628b825c639825b8ab08d21c304f70648ad2dc7b8c716a3147f010ea5947234c115a1412d65bd5d10d182ac8a58a951cc52fc26a434b508727252ca38a9314cf3cc4e463cbb96b33c25cc928e13933c4e4f31860c33041825f88a2c4ad1929a811a1b42e98a67828cc3192758678c9305250ab22e5146192a26a0c72e44b8c13cc0673acc50c7304c30970970eac897b1ee3ac6085d324fd3bc35e8b93328e51454ca28a921a878618468c328cef027a5f9462dd1728e2ac6186182b3bc759fa31e05d574ac9472fc2a43285496a634a399e0c108752cac9472fcb795345c17e52c5d09a99e0ca4bb225ecef3cc5bcaf83cc9715328a609de10e16a8b95f33c234b715b0b75142dc7796754c99a1e8d821cef2623ad433b428e798ef18f2860452166798218e2fcf302e8b133c51cf349428e1d66099e42d453140872fc204cf3cc8d9433b4f1)
(k 9 21 0x236a2b46d39929285db220ba5f47da723dc15a929622e469c272318835142969c89ca8a518970ab1062723ed4531c1162e9520bb9172fa9ca9631d3531416e528b5056d6d174564a591a07b2642ea5653912e518a39822dc4dca385648331cf343422ca9314162674ad8c121e2dc9894127e15312e694ba90f28c5f94b27e9298a1f55d04b88b08b1f6638a93154505b94a2d53d0b709e93f2dc4b93721e31c6b2962fc2fc419460ef27e164549330bb9022a47d2dc6186393f1463bc5fa4a1ee1f46503d8b31de2c4b71863a9fa0ef4dc4ccac8ef2ba5b84f4c894b4dca3863d3f5142fc589de7e91a16e714ca8379772a62a8a925427a4697d30a0c331c778379ee7e94a2ea1cc5b9470bf02fc5bab256d9d2ba25c9509722c4dc4b9529281e69b89192e5f8b73f4c5324eb0878f74f49f89c89e9394955f0f31828583fc8da7a548a984ca162a54507f95b4945194505193d43c7f9822962969b9e69a8186b6a6a26a27e51cacada2e83bc4da4a1621ec28c6090e154758baae8929ad26a0aa26c438a913f5745d514c514b25e1462464e48b4d424a4d48712551d450a59828b91a26a26abe86292530a265450b1125514afb1a529e20a31452ea44ca918a13a4a96e1fe57ca38fd25c4fc9b80baa0a6e51caf8651667e97e1972dd0f1590b7116a298127e5742cc8981124d99743caf93f1de4b82a4629462ec9f8ff1913bc59aee14616a548519665b8574e998a2945a85986514a9e93145d1b0409462ec2cc434a29771461643688125ce38a588b65cb39370b32dd0f05d88b18a4b9771662dd1b05193743ca5a2e19152c9f9de9784d462a9607792ea596767cc682ccb533e8d8c0859ccfa6a2d462a965749f94618a18a548b73acf333ced)
)
)
)
)
)
)
(br 66
(br 119
(br 118
(k 9 19 0xcd0cd2242ac6d9454fc6745ed5d0ca4d4b689133c5285d40e2548a51e464b0a3220bf17c2fcb733c608d31925685d4cd1a6324950324cf14a4d8668668d3192ad93f254a28b226a15d21ea293518234c6691a0ad5149ab2226a5ec7e985047316a29921aaf205199f2f6568b71410bb52d1b1412da9799e2942fc4d4a29752a6a592f30426c438a58fd2d6254d33241fa3cc678d32fc1cc2f9762962daa992f304529b605d9928d8574bf26a36c5b9e670851ca9ada4bc3f495182294bc8b6aea504cd2843cc10ea58bf28c6ccdb1a62ec2c20cd1b63fd1b2d63cdd308796e146798ad38426ecf9a54e55d0c95b450464a8a9f822ca91222ac7282e86d26a2ac5f94605d272439a66780e221cdb2ba508d3069a6a60c9791a334d29820a3574b694516d28a978c11fa10e33c698ada8a54da717512a15634c870793353925cc50b590f2729a9412e21927e86243258156c4bd5f2a65053d13d28e2eaa08c5aa6b68645532e21523154121e1562dc4b8bb325451f4584558c10a388717629cc134c5294113f52d43)
(br 126
(k 8 17 0x26a61436818c5f08b9a762cbf0fa26c9709d34ea38559ee31669c1c4910b695d2dcc99390da69cc295b1ccc502dc319766485c8c913d29427eb88952dcf304f50f63c1e5790b128414a4b89b324db334324bc8c51b626a062d532b6c7962264f30799421645d88318a11709e67c5f11c7b9922ac5a41846689517e2f9b60bb3246d8fb1564d92e19a1bc6d8751322ac8934c5840792d2588a334c5f94103d97e2da584ae9852be11cbf92e6485d9ee6d8b902ba5082b8a12fc3e93d1ccc916217e2826d8953145196e758e5)
(k 9 19 0x16b6a4c58708bbb163445ad795141a61e2324d10d31b5ad0314649e6344708438e12169cab62de4cc87abe1462ee52d436b5352b46546897930a0bb9470facead21b154d856b41d61f4d6af25c4344ad4d49d1832ea4bc2de2dd852d234ebb8978e6385530ad0ba0b260c8d56c15a5dd430a1ade43d531330e121636d391e6ada6a5856d07f946326698b70798ff16ec19a72a65dd1b085b5a54cb89820d3b2a6d99f1c25dd6b02e87536cbba720a58ad3cc398e1272f083ccc1324d2a6aae8644d11c2324a509c9752e2af8798d30d118a678db5a45dc266438db1929f867a8e43c34c878a2a36162b7aa62ee5bc97ad218b3149c95358451c5a49a8d398727e27ea39923c44d47d92f304589b60c92fc798b13449d5b43246885d0da09d4fc588688e160c3254b1ee3c25691a14b3241e6698678e1234ad1a2255f50678f31b6f0843c75aa6649a54d55d067a8e3129f85dc9ba1e3ac176a2a3661c10e568eb5bd531453125d54b13f1923ec369531912b5610879332eeb6b3a13516e34c42cc51b65082dc4b9d92ec6986995a6489f86da96d2aba0eb27e6487934a1e23046895a4ab5a92818ab496b234ca9471916b427250cc1abe52c54ca5b5a2be50cd6aea9a816e5acbf0b721ec1a7e5d49a89a9171fea58384679372165ba82162282baa72ae9ca21e3fc5b96904dc699e633c6dad25acb89470d30b732427e5b84715a10f17ed08db28e52da55e419e3848d315ad06490f2d29f833cbbb5a2354b272aea4a0b499221e26c6d92f2d6af99528e18ab0a7e32a9c85dd5f50c5dca3aa6b699a04a8ad324789ad4940ad2aca08f133ce50b133415a648d30b69a20f11a6b4b8a1d45294132a668c994b4d4344699caa187986086d8bb16e648ad05d8eb324798f133c69a4a16e34ce53ed3d)
)
)
(br 123
(br 126
(br 106
(k 8 17 0x25d2f1a63cc4d87997e2a65049996e02ee919321f62e4398d31bc5597e0bb8be335232a643cbb0b1b4a32a6d5412d654cb75745acb18989431916b5710e10bb93f2dd910f2bca8a392694644d28c79ba5ad45272575852542965f8b714a038a8252d5d30a4aa2e0a9a1e4bcb70ab16717e5d8d31cccf82fca998b48ca392f1e62f82fe5b89922e52ca397e4bc9b22c1e62ac6f21e0950deae96d0b0ad619c4595610d28e5196b45c192ae9472967997e3681f413a3797607d12a4e98f2dcdd0a310662c698a092f3345d837469ac65e45f29c123282374448be4bcb726cdb)
(k 9 20 0x7f1632ba5fa824bc5bcdaaa62821b4418258998a521e63c7f45c9783344ba5e14cab08d02cc730aa358fb0971523ec518be15241b2a041aa6ca9ad614b704196e4bc4b843c37aba408b32ec654458bb15608d08a398ab2cc668a2985294bf3242043e88315a22c14128c5b5471066cc4d8952a45ac33a5e4234a128233952091284504a928cab0bb94620c5049b0c7ac25047d95d2a45896e15d2c2918a315645851947296615172fc2342ba584a096d2fc9787f1025599a0dd2dc28622cdd1bc66822cab2fc57454c55a8a4bc812ece10c9a8223411a6e86d156708c934c3249c9450a5b4213f574a294b0d62f89b2fc54cc78bf2ee26c989a67983ec13d614ce9025087d1162c65845bcc7aa65996e192264528b12fe18f2a44a860cb328e22cb09925b8b92fc62c528316b896d0bb9472a6358548beca9852dcc90325235bc5f9766e81c2a9ade2fcd305885bc9f9661665f99234d5d02dd7f0b35bcc91c2a99e675858c264b33742a65056f31e0a294358ca59ba97820cb712e2cd0f2ec2847d962022eb1a822c42baba5b42c45288a63cbcb2a2ba4bd2534a6680deca85d0ea2c4a10b19421f40811e6359421532c6978f320c7f2ac69843c979ba5d832a614a10b12945f0964b8515532824bc17c2c9460be0e6ca9522ac28a5c4b09411cca512f36631e758ab25cb3324db)
)
(br 146
(k 8 17 0x2f62d52325e4dc5742356d2fc564ae96e0810da5f8a189197eb68a505497ece80da5097eae9c22ba52c2dc514b69a22a4ae9c22e438427e514e15b4a593d2d40a35646bd45384c493d0fa2b4a521a678bd8b697e2dc22c2345597e0b148cb705591a36843cb7224344a53845842ad5d1166799a0b515a434cf166698528b690d14a6785d8368625632356d0fa574e13ac1a22a45b99e66cc10f317e2da678679a67885c833486ab25c4a296d0fa99aae9620d697f0ca64452a7e5150f16128aa58f14bcdb)
(br 162
(k 9 21 0x13f141192ae82f8970da29c6791a1363e81a69889899ea996b0c5ad63cd3f5b40face93f01b46091aceaba1714fca98f12c6b69a219d2dc3ed431c20c2afe27e3056b2dca98f3060ad63ccc95749504bc9b172b685b96716350d3f36c11a3540c92de5b86d1c26a86a8678b71aae091a6887048d2059d16f3667b464b2a0d55dc9c8688d54bc78dc56644c4b38d30c91aa3fc60a86b8859ca987097b5fcd50508c93845997b4bc9cb0a131286b89412fe2d62cc36c68a5e50d535b42da3248d0b585192a22c26c4ab1620cb70bf05fb6e2657f2ac344558b733c27e5b8d336cd501b5852da2ce6d9aa166344558d51af1167091a9caba6e83448d0fa09786a154149a22cc2288128625e1a2a1bda14b6741c25b8453549c97b61459c4bc6aa86b89ba528234a996e3fc3163c59d0da2f6c28a1ae22c6b6a5e1926082accf116294c2a72568176254598ff4bded18232a5c4c28cc86e8fb172c28d12ee31eb1ada6a8b899130a5b4ad35a5a85b4ca9753442b2a197516e33ceb16b34c0e2b32654b730a5b52f0d334a574b69854e4332648979b65b5433753d)
(k 9 22 0x58d410950d69b93118311a584bb8f34fc2724685d33c24636d3f26e0bf1364dc6d12a36d410d11162ecc90988bf19ea085fa6e69b3e0e10459465b8cf1f636d3f26254c9b94b43c0b397548c4c4f32fc0da91ade2c667a825657b05b8ab28250c25e6d4d0a8250d6316f51cac898aa66a8799613ac6d819e4bd47584b190f1a64dc34cbd98328ea583acb50b1285590cf1825b45b433ccf8eb644334c8942d0aa6ba82d636c5ba8269427eda9a543c2dcacaf66a97557436c1a6b6aa64fc33c5184b8f32fc558b790f2ba694ac96e1c4574a094b26cd56150d027eea9aa0b73547fb4ab084c85a8b72fe6aa8604d9aa5bd3f30ea39592a60d51a654d392662dea093f296c28504a990f65419e519372a652c564648db5fc4fcac94b43c0bb16ebf8cf504a5af66a81d5850950951592dc5fa1e0e12ec4d8db67c368c13553919511a21e24643c5ba7e6a8cfaa61aa54c568c91fe9b864a82b5aba6e850cc10654679d6a993f0d152cac9e616d2ea6482352f182679e216d4fc51d890b6ac65bcc497b504a9804511a649fe36d630a999236d6f0b70a53245d99b1b69fa86304c280956b46556d4fc2c62ed952ee67d4330e5ecb7ac217f3865bcbda7ec4862ca32dea39850a530a6542dcbf8c93325ed6f564a9a5e0529e932a97989584aead638a38ab698934a31250cc29c534a5288d4e4dd06944bd592c24081e6698fe504bdaba3459502ea7999e69825c559a64bcc92862280979412f65996e2ad953741e63f90f34c7502f6ae96d3cc6eb2a4682d4408d12c26e94a15918f04094aac96e54c69a1e6d99a0cf2c2334234d12942a6564f32d451cc48d0aa6ba9854353d)
)
)
)
(br 127
(br 121
(k 8 17 0x9e83c466ad268a8e4dcae8669da598ab12518a6d89e96e52c36c65c86867ab62ac56c4d9b6b694316e19a4946daba0bf1b69a8ed52c9715d1c216751cae94136c28a21aae93538406b59ca933c3849a98936d4b28c6746d8ba8e126e5050d1431b63253d1751621755149a8ed0d126a9e97e17b324589750872ea6296626a494869b6ad87693d12e21a5d49ead2a589b93f0bb97ea589724605fa967689f9374942ee76a7a648324bd8c53b4708db27a435415742965fca70b49255b44349298a50d470cf1923853713d041574c0886a965157702d4c51a250d0d27a274b1564eb06d8d11c21a2469753da2b4564b394b3b5450bf2b2b682e97b1d638427e384a09922aca59daae8a599a0b493f2ea5156d16e5a8c919a36d3d09e97b2d2ae8fb16d5642b625cc91f659d454951b)
(br 161
(k 8 17 0x6e941264608b514a2c45c89e8dd162688b69c214221a358b1083314394928d10a29ba74c7098a2e4a736c32e4cc4d56f25d0b0514dd264468b514a2e44f46e9a23840a08c94cc418fea38324434a5304971452823ec5c94e6d8304dd2d28b936135394438b11c21ba4a84fc6e87d9411ba868434dd69c5045a4759411ba539c2628434b69f65c869c7f3064cca38e1324db28c1729e851a1a0974fc448c12c4978434588c14cd472ac3943c47289f96b3343c46ea36c88a30e5132294a09121ba868324259832345881469e99228e58cdb504eb2cc12e9293510d1ca6e92318207f514c904a8e546c3f89792325cd10b3ac62742ceb196128ce10655612b257d3d15912aa297509b2d45645089b1669284e90d1a55d4769411ba1231ba3b486ab2584c49751624a8589412ccc507298a5c8ba88d162609d6334b7)
(br 151
(k 8 17 0x608a356418ce52c25045b4b790f3842b63961eca32162ad630b1a1626cb796d02cd0b18a5b4dd06d2d2314e1514989610b32169b85d53756d0f10d12e17543425cc1a8a518ab52c2ce584a595b374624e51e28d97e2f63143149516d2040418f62d25b4a097ec2a1a15b4fd2528a24a5145050d2a4e10bf24a434ad94b27e688504ad8a5ab22b2baa1a27e9287d90b2822fc51a7a728c12ec1464d8d398a0f12fcd78bb0a2ac6585a742c0fb5853d24a3a62cd4508d8bb30aa2b4e18aa594e1664fc8d94128a28c53b2e0dd24a4f5452c23121c25da820c51c2a293d4fd670a293d3123845156d4fc5154b51cdb)
(br 146
(k 9 17 0x5b4ae8c90ce2e40b11ccb498a2e44490d28c25ca398234a22456c8684a94643c55ac64cc334b581025d99a59d6116736cad812ad6aee2c459cd69832355d4fc16e2fdad156575350cf1a2674644adada11a314d2abaa285f96f0a321a9fa8e708518b30e132e16685a1e0c56945b9692be5d859c878ab1f636dad0d68db306d2aba1b3575694fc6b4598ce8e12be5f8b4a7e9982355d2c69a83c83c9914d43a8fb2d29e8bb8db2de4fd4739433c648b1a6e4fc63d450e54f4ae8754ae9ad694868e5b2e15b60cc885a89d5654526a2c29f8998a30e58e15bcc097b28aac9832b6a382d2b699732467a7a4684d414e60da7514515975bc0c957499ab29b88d9974fc35a4f486ab216172c51ada4dd4705319eadb360a765c1ca2cc6891a6b5a515d2c628cc89595149a8a28bf30628d47053b069f816e5a9922949a8e54f57715b06755b3453d0e119e4dd47624eb0baa7a2fc5b44dc758db4f55b0b6a7e28c7597551c4f43145299e0eb2345689b14a688db514f1)
(k 9 17 0x33c1475145b95937476a6609b16ea28ed43c19a7697634a0be768cd2b236c1b652cc5216ae8869472be564ae937216ba81c4ffb4a60c8596b13d2da3845eced2de10d394294bb9da5d818a375b32ccb787310d48ceb504282b79812f6af8152b69da434caa660bd9763b45d4eb574574b49672c69ea6e21a2827555d05990d33c33ce51d61666ea7a27a435674fc0e53aa3ada52da42d3d564b758433459c3246e99a2c46d82f851b5a334c28ed504ad8b39414c55d2b20bb1567085dce13754b1890cf94b146678cd505750ac9925d4b68cf0b107593a4a9c215d2fcbb8bbb0618aa599b17b59cdd16332e3840bf2a4708c5504b39ba294db05999217728cad95d296564cf1762ce708ba94b2ce409daa282f6678bb19aa09590db16659c6e8ab1f62d23865a4599b633465cbd95f19abaa82564694ac9772821773856952d5d266728758dd0b0b1e2942b99d5dc3b46891a0d0941654ba8a09ca2e4688db19aae86e8ed1b6a285589b1d6adb2e0d13c4b0817c2d4558a333d4116f66cbb8679ad344dd0b0959336504bb99e768688f1334334db5b42dc43ca096933c17ea585a8bf56cdd0d116e33ceb043d5b29665ccf16e3aced16136d894f51b)
)
)
)
)
(br 139
(br 121
(k 8 18 0x2d2384a723628254c0b35a4fd1434354b4bc06a9faad9ab25c3f8db5fc574234c48fd0b526a708be2b65a40da7e90d1522d49a9c25081c2628d5574ba99a0db1fa2f8ed1aa2783822f93567d670649b64d46a92e14b574989592721a230466a7a8d97e0922263d8ab0b4a265189c93d46d7b16e1b606094229cdb1a23345592e0a59fa1a253b161424d99f46c2966a9162824e4b75bc5eca59471770c293517cd798f1bf106608c7912a589b13126ea086090d2161a5574b496b272bb89b56410e3f56951cbf0c4953282574c988699d5a49704b2b229cc109530a3049b086ad26147f0d510d2d23b4608589851fc9721c04899f2e58518229c4188b10eb38de0c12d2868ed16a29c4f4ac94762cb75bcd3)
(br 103
(k 9 19 0xa99612b64c4a39410b4aa6694ac8d2a7206f16314e2fcb7216699235055d04da1e11b2c4a09a625e34c9ca16162265ad4f417b52cae9234e49ea6a2ba2b2574ad99d2a69e93915929654c5d454d5d1892b2a59352724d813515c4c8be5489a8c51b440aee32e6249aac65189ca460ca86d2048d12f28417cb18b19365185b49a8be2361b851896294b50aea7a3145b99a26a4e4a98cd354b316b2ee2c626ccf91b52c3665dc2f8632d646ab2296a3867ca318203f9922cc388570d64d83896d5dd1b16ea99a61aa5ac519630d552d133b434c8789e89ea969c92f0a717e8d8166878284c116e5f8f6296979473b4db14b2ba2b45b818a4d8b343d1b0da1aa16636ca5a362dcd312e14b34c8988994a5a89c8548ad19a1565296712f4c53d15d434e537408d142375392c2354ad8518c51aaa08458bf1aaa5aba1aa2ba5fc97a8251d0d0ae83b5592c6575772da355392d69a9c20698c556451c9cada768b585b42d4ed565394d4f1)
(br 133
(k 6 13 0x5049e96e3544e4ae8af8c94f4ad94336c43c5c8c98ab1aa2822b462c8798515d4f42c9ba5b96b34ce50a1a6a78834ca73841a658c999a736c9c8d51c23c4bf)
(k 9 19 0xf11566846e9231a22da5748d9233145c84cc9b1ba2542643889114224620c4d9466285f10d0b194e284cd2263c4b108d8a3136374629233f4c91a20a105646c979da6092e18a48c518d117218a2ac5186f0be4b90e15d504574baa7219a2d425d7710e4c40bebb9314d48693d0f11dabaa860a754c999410db27a5d49889992e27a262baacea188b1bcb583246da8628651ca305d5ab57d1b03791b10e614e513112e304ed1ba36c708224a31ba19c2c4468ed50c60b1e538fe18a26c44cb1a721bab084b9fa0674e47e8fe1533b4ac8b11b60e9b167e93325d1b0648db06d92a53a8213936d5964d6f34c2d62e47b2363541e2608689632c49713118228c4c4314609da3846a94e69a1e02fade28c3147f14b14697850c97b162de4bc6a9364b9b61aa2b651c1823150f1ba9792e25e3546e94e11a10e1fc21c99a36b79af1590872346a95343cd33b41a69a89c86dada2729aade296879e25985a458cb495d27a7ea360fd1aab6985064cfd5b4ba985505330c28fe2c6979462825bd2316d0e51fa33569166614394b10dd2342da4f4c287f37454c469822a62c6236bd9333953157c5edaf098abe0ca95d36c3f418c559ba4c4e562c2ba6e9c2a08b08fd51c2ac394b1564385530b1068459b2aae975505635bcd30598dd3b4728b131235416f57cae8b14f4999b614e13737461cb32de3988754d0f2dc59c5b8f11da4d458cb495b18751c5086e897182614b49592dc1ba5a427a8eb5a664f425e4e5592b658c99a1e0b11823c47f1aa25c1fc5395b2ea97a960aeac65a461453a964ccfd2b212f1ccc586247eb166cce510e9ea361fa3846a86d8989ca2ba614e15041cc4391a0b126e9984d53351caead615d5042ceaea965ac1ca6d99b2d69ea360c61da37881132102788b596e384a334cbf)
)
)
)
(br 135
(br 117
(k 9 19 0x1911b66545dd5d10d16317557c5bd832dc0dd3123d96e6da7a2baa98a98a9a7a5753715352c15926a8689905197e26ced0c79530ed5dca33143382b69ba1a106789826785185989534c4d8ae8d32fc6084a98a0bf14654ca914a26c608b918a44c4099e5b8a98a995933d230a72a65dc9b8a987696d102ac9132dce10c51460dd0f23855313f624b736d390d30a28d36b44695926a11a2ee305354f417e688991522a62345496a2e460a1a394146a59532ea14cc533c03599d3453d159434cf2942da3857f0f628a4d4a31a6153294628628b528c3d99e64860ca319208d21ac18732ea628b318234c7282e5530960f66244dcbf8c514ea9862aee5199e5b86445dcc1aba9f8b7ab22b2574a9a729182a6bf8c4a7e5b82744d55d21aa993f61ccb9b69281ec58a8a56c9f86988310e6cc3daee06991a25d5927e65cbbb361ad2725dccba7e56489b060a92ba10e9e99e382648575a72fe7083129e95d33c6e85dd5d3853954c4fc6e8e52a6af8af84fc51913384b196e13d146a98b161c5159736d1b)
(br 109
(br 91
(k 8 14 0x588e121616d1971425890b564c48588dd57d3d03342fce5564394858ba97f57d630dd1630e6d79695853d30e9788587ea7a9a876a6606298b614e59750e09fab4b1e4d43f49292f5c41aa4bced5646143b4cf0f27841126a9ba17e65d69575450d789b4bc6a8258d5574574af9891364bd9718f2d637e0dd5d2be2be6247090edba7e0fb2de67859b0a13533c9789c9451ca2fe7e833cb3645851e425e768529c20e644d7f28444c5990d1f66e82163589b16628d7f48c3f4384ff94213d5745656f2e2654979bad78ae92f5a553)
(k 9 26 0x14c899c21631068d842c8d9b32c61cd450e15652f07326658c7d8f65f86f10d1da25e6e8c528c2c26549296d27a5652f14b2b263c8593364c565d939626672d5f2461a32663ed631332c6cf899a2627291afe12f17c1b842d2f20c999136bc33ca282b2261454bc372b2052caca5ec596318cfb2fc16616f63c54d2f76c28cfb3f4b18518cf2c69a8419230d58bb514b18834bd0b2be1331aa3eca3106cf820d2f1760acb1b662be4d51359c4ccc99632463f663c859332ded783049b1661f62cc99ac644d7f0b09452b297889a361ecbf12314612f28a54cbb27e12ca59932462cc57d1b146c5812d2f056d988598926ab18af93544d677dc5c452ca98a326c898b695d2c628ca99f615f564a5a6629654c979132361ec63caf90b4cd6779c18c5989b0c98d62be4180f17e0a1274328bf26c4e5131ec58c8995f06333d1b07e8be26ca371c59c8d81bcd38b32da5191b2be2f89e94526a4e5136dc97066a4a4bc69c9788318931e1ac58c8da5e2cc371a71cc6797e0b30c12944b15f2462c65988317c898528b326c9719c18a0ce1ecbf176318a9a460d50ac4d8672165983d8d528c4e44e46096b4d4af858c2edb352cafb121392cc5d8669465ac3129e94546c60aa609d33a5acaea6a6242a6514998bb264488d59466995f3541e23854527a3050b59c87097946142344182508fb1ba528c90f124a3249b0d128c06e48c8322626cc505652f14646c9f94b06ec59630ac95b4bc9b2cc9765c04fc59b66ca96b5152f31e36658c49469892ad626a6083ca362ec384a354c34c3ec3b4d326aa288d8a3176315530fb4fcd50294e127a395250a51ba56c5d9aa3050b21d87)
)
(br 105
(k 8 16 0x1351c23ec6e8c119236659cb59590c4a723541763041364095a17e54a723556b0b38872ee9c94614e65d1b3b454cb79630ad514574768cd15222d3910d3548d9c2029bce6cd372362a62a6d99614f4989ca6782b645881564a993d57c0dd1822ccd50b321a4686cc7304b234c48634f42c654a8a0c29663747319aa99da1aa7d86785dcb58ad33c5d5534dc99854c9296133d3d1ba4c4e51611770d55ad4504a8511422c5594e42d29b98f19137467aa67096e09e9452dcfd02d62dd2574d591534d4998fd0ac9532dc29a7a728ae8fd0fd514999393850b)
(br 103
(br 114
(k 8 17 0x4348d2a60dd4347688d4bc2a49a8b749452cf10a996e4d4d507b0568a70de66d3706f1ec5f0b70e126a5396b21c2ba9a8e10a72dc628965186287b16e19c0e12963152f12c2dc9a8f626eb595328c2ee4bd3717c8308d1aa1da4f4aca5e2a65b81eccd95329c3145986321c54cb728c8b13f262918b48a595f574ba9590c51c2a98a986710e2ee146ac95d2a65ba7a8d8236708c5574ba93d26a898ae845a6e4bc2cc564408a54bc92a7a8582b45990d18a9b8a713127a8d82991b2d6cb88d8ed2dc9b)
(br 120
(k 8 14 0x13f2a614e1da3545fa6a26c29cc50b696a2944d8b699211a54cbb98a688669391624bc8116734a4f431452a4a5494615317b4f428d4b69c56ca5b2e142bba3609c99d4d4d693d19a6083e8831ba6746297519a97858c6e9166aa161162c6096b39b70be46ccb82443e96a3742f8f63180fa508d514a3748b18a2983046292e29c9b3ec3741da9a97519a3749e96d28c33858d6d0fa3146689a94a9281c4629da1592a6768cb9775b5353544f4cb8a746cb3)
(k 9 23 0x9b25e14b335a50b72daa2b5a0bb2845b85d8a311a56aba0538bf18a5aada5748b0a2a5e2fcce95d2a52515d1390b6a4a3255d20445a6a2d24942da5845b95d28c34a26d612b65da7e302a99354342be5dc5495d4f444cc0aa61462ec66a7e10e26c9b8314b52cc669131461663682ce9fac256c695852f25d49b8baaa652c5e545204654d284fcbb57cad95326e52c59c3689918aa295238a56cc29752be30aac95326e86a5e0c50c54344346283685d18a5a8b38bf0d629c8d2a426c5f9025184343c83c8be548244518532d44690224628cbb97e1523e8830811162a49b2ec434248a518a564668510ba902434b532259a721a117cbc87d0da3140b52656d18a598548591025e4bb13f15932e9795f2a6334a704d97622c648ad18a4b81ac538b32a4b746c26a65c538b726e4d8ad84d8a122cbb0bb136549827685dc8dad25e44d85656718a5142ee57d3f2b654ca2ada28a5b59d494654b48a9176ae8ae8aeada6749ca6a2ba16d2ba518bb4fca9935434d1033ab4aba5144590d0f218a21c8d10d22416e6888b2fca309aa1a528234d126a1f4a707d0da5a8cd08b10e2945b91318a29c4d42c87d18a2d4448b719a1c4b33b4d508302ce5dca3106359a21b454b3a3142268d846a7205d9a2469aaae8ac93f19a54c5a43559118aa2ada0d54fc4bd5343410222d671661aa9b88696e31214e1ac59967204868b728c31416e3548b2ec4348125c28c28c6a8b722c628b302fada8696a0f64dc4bc48d672ee12f59ca316d2f68991b16e29c28c8b097a6e4d8ae3366d41aca72ce4dc812a4ed3740e12dc65c5b916244630a616e1f42dca525c4d81c217c634bc1ba46caf8c6bb84bd6d2164b8b70dd14cbb04396a4349c8491765985285996a52cae85a89114e709aa304fb)
)
)
(k 7 13 0xa292f24a4f4494a29392962d429ca3216708495612b24f4e51531ba1521463045d2f6648ac860a5e21c518e53540375dc5656b25ea286298b2eea99c25b89f90b06295f3245693910d13925e434dd14b2be5153f384870868a51453125b4ae8a9a1657cdd21cd50514929c2264608c50953552f2a653817c858a535497012f21c4dafe6e8c62b24f4a32dcbb)
)
)
)
)
(br 151
(br 133
(k 6 12 0x394106a29392825b41fa5f89299e5b42b25a45158729cb78b7374fb0678a74f47e9ca5d86e8cd1ca494b6858cfd1c22c66e858cfd03729c898972fc678504fd2dcbb00bf59d452867e8cf1ca5dade6d8f3)
(k 9 20 0x628cd17213a3144e4529666e858ccb9fa558f10584af9535b4584509672a69e8c59b307eace29cb8ac6a29ba0c987f2dea0b8e29ccb9565b8388afac61762f87e8c52cc7dcb38fd2be65cb70b36cc971af12e2ec384371630fd2f25b83f4b6b0e4b8be05f3f4b30fd31257c4f47e9452dc732fc145204c785910e6e84a8e53543f452c35aa28fd141435670a91ca3f4a70928b38b53f4868e54fd4706b4b68fd34a39a7e2b2a5aee28a4fc24a24a3f56d0d2ada86a7ea384fc7b29ca33847897e0c514a3f4e11aa648598b484f0de2cc5c94605149e96d4fc7302393d70ca5966a38a72fcdb0599b6052c5f136319b65f92e1522ec46c549932f65185146150d145192688872ec16654d452da3451b0b7a1a729aa16d1fa28662c504c52ec09c3d916318c38ac94146ca33846d96e7d8598a30a32be16629cdd0e52ac5f96e25c16d4fca599d4946a85853f43428a5bcb4a3652c36662ca297617626c3f8872a4630bb2a6869ba1ba4943748d9534f4f114b36c2ac2a46296a4345d8db2ccfb33c61c05b4a9514dd17e7696e51c3845a4e51e21c23c59329c27ab18bd95f2ec8d8b39371592b6504c496d28ab185b9375ec1452eaa095927a29c5b97758ca30b68c5136394970cba82538b72ee8d9da163434b791b32a7099e8982de4381e23847e9455a4bf1c32cc558db1fd472ce152494a28489451c25ec1c25148731624abbad256cbf52c0ad93659cbf51c494a299f0be1fa51c9f9872b65fa9613644c2f90e5182da564ed28a438bf13d59c7ea361255a4788db1da54c3b4a296f10d28a36c5045fab69fada52c12a52cd50d532426cdb3f4a192e0fb16d1daac878aa65051b0bd8d11c24e8a516a2b418a385593b409d674d11c236d251253f54b29cf3)
)
(br 155
(br 133
(k 6 10 0x30a5d4acade1225bc9c8ba9b3226bd99e2fc2ceb585bd251aa678fd38464c9a9e22de15d19a4f4872fc22ccf3cc56533)
(br 121
(k 9 23 0x15b2d53519a2a42ba4f4d11da3f42ba549592d2708768ae9693847e99a03694a2d4589c23f4628c90a110e5489a87e8df97126aaea964e4a094705f15d494d293d0a54d5591ec21a294e119e135434629a22a48313527a3247e9667597e13d1423155b28210d5a5471a35642b654c76b12314282ae952678a09664d856cac9c25a4ab076b0a6ccb48b795d08313617d593ac8b0615392d207b1527eaba31431e5654b28e5050d14b4d4e10baa1a0eb3855d1b14f4d119a3543546686aaba4f42b28693527a04d8fe62aba7599e1660be314598fe21a4d90e51811a9285f20c36a4348d0ed21a4095926c10209cbb941142758890be518630a115b3143f8570810b256c304b39523583aca910c06b2d43f9823190e03590e11c41a9605f28c2d2574eb0be458b495d26c4389e0588991523590e16a2c4548b922c56cae95926d6f0ac8814342badf95928eb78ae8ed52c7f33cd30b49c23445a4cd1aa3b48693d2e2504b385dcbf96b3846886885fd77136709d60bb8fed58cf96b56ca357452c52c669675749e99e9f8344eb06a82fcd111667a96296564a995d16675a6a2de3ac3ac248c122c4086c4bb8d61da3549b1d65f8cf89a9d32b6c78be6993f0b4967354294cd0d5324fd25c5a4102ae9693ac4d4758fd11a51825c8134c52ca39521a625cd50acaba13559d3d34430a2a46296a1aa2d42de5a8f12042de48952698698d125c31427aa598124aa99691970beae9d606a9a634475aba1a65693d28ccf29c2eab48a08e10e10d11d69e867ace9f864ccf34c1d648d415bd5d09e869b265bc92962ac8b485487f1026797f54cb7)
(k 9 19 0x7085ece5354768c116e5d84f12e0a597b3953905309e6a9460bf0daab227ab098521a6e96e30a608fd1392b217f33a69d5d0868e512a57525564495611610bba4a58458ab235aa098f2dc2c25babe21a5847ea8e5f8135434aea460a1574a98592dd2504955d2fc6e8ed4e4c5147272689c217b57457d3d0c50a32746b54715d28e2749e8c89595dcb715d54d2507b18a0dc4586f1665fc504a993f166282548810a913f62ca39532be9e96e7e9920c539452c5f9da0b926c538b89b320c1922d5590e4b1667472a7a29a4a15d2b2868aca7a05a59d2355928e52c58dad2a61f4193564a591a18acb9355744d4c4a7a92946046aba728314729b30f65dd5928e366a9a4a4f4898ed2dc0a511a2d53d1622fc89a1a27a7889e95d21a928869132dcc103b4b75746085dcc54943053d584cf3ac1753543853904f5accf0af97519e6a89eac24e4b709c8b095378d5f2de0e527aa984f5534943944088b1725b853182678928564d4abe62457d7717754c6796ee582547285c8a733cc79872dc284676cc2dcbf3acd3)
)
)
(br 103
(k 9 18 0x1e609b39e5dcc59e6a281b618926a5b4b576c8704b92554ca08d526cf35bc5046a8928d526c6e9f66983b4e51821453b4928d133a2ea146bc94531256c3c4312c59daa98ce9aa9a8366538bf21cbb9a62a4f30768cd28ac59b615a0baa6a789611b69e8d51ba7da9605bd8b3cd4b0b384187f26cf334c91af621a3941da3d8b71cab78a32961593fa2fe564c4ada76818a768b55d4a58a9ab69a8284c110219362c5096a2953d14b6743d225cb79235a4a0a1a798ce8c52a618b18a3ed535b40be3ec698e1564c483855926a5146253d54d6f0b098914a3953d52d253ac17e65cb70a329c2585ac9c91b4f45b4c514a2d6a28d511b2d60d55ad6715d52cdd0b6859c7f2a5251aa1450fe3389b2ec2baa5a367082c5251ba6d9f614110d27ab494b08b15d1b652c9e96671ccfb2e1456cc4b8a359c36cae9672dc8701fcb4a1a4e55d28e2ba5a49ea962ba8daee28213d28ab4a8e2dcae93679824a65d235fc08d0f69294e5191b15d3cc14b24a46ca728c3388315d3cd770324a31b64f4a595b494514a595b3cd470a295d27a3d86494124aa384b1b6147494a08869ca2c46d95d48c4f4ae9e65b9d69f90b)
(br 95
(br 133
(k 0 0 0x0)
(br 159
(k 9 22 0xb685fd772d651c8d8a32ace10e534478828e559c2344c90b498528a58c35aa3ada5757f02c46ab8618d472ceb582dc63c9c9662f9331892be1bc60caf9b32dc730e521c1ba4942942dcfd2a4728e670a366d85d97728e2d619c1465ddad29c2ba19ca72d65bd6728e708a399239e59cdb48c768b690d1b616d3ae468c11da1ad2d2a38bb13619c53a4614e1daa38f6050a8e61cfd272494db5fc1ad57cc197f2c2ae8c4a4a1924346052551c21c4e4c89ad385770db02feb690d51cbbb5a64436d3d584a28bf8b09393842faba1ca5e439561272af84e56d27a3125044f577584a2b9e3984958928235abbac60ceadaaf94524a5a41fa3b4708f678c6455f19524a6dac29985dcc9064abac18e50a3a826d9665b84e4e10ed07e9693247b51c0c91edad0bb9929186b5d363c19248cc8ac2a3864a7a1250ed4e55d60cb728c0731410e670b062da5755f2dc53a36758508c89a50c1b4abfa1a16d3446da7a65413d3447096ea2811a2c4eb60cb583844385b97f3ad411aac3817c2fe709d6c19ab5dd5d05dc8705f25d5d177312a396f52c14b51cd5aee30625c8759c28a439891aa0e16241dab6a823554756cf3)
(k 8 18 0x9a89d10d26a729aa1694cca59c20ed03d98a275250296d3ac257ca912e7e9922c46549e8998c52ea0acaee4ea4a28a2c2549333f4c91ca5b81cd7f07e90d584ac9252dce13ac28a3b46a96e18c519a626652c928c48d7a6634cc105b94b3547e8d35a414e5147b1a62660f62dea0ac2564b49452dc0c91ccfd166bf87293d21aba89e88330428a4cc7b16e929d66d96b00b73f4314c15bcc097b5b43b57507e992625253ad230b69aa69c3b4b70434dd4cc4b9b65bca58bc88693d2dceb44c5146747687e9255b4d597505b93d1fa435c306bcdb3f4314c3a1a5d4575a42c4d59252eeac9d603f486b8621a2bad224aac9d6bd825ca2af234ac09711895d41b6344668d32ea9e8102bfb7ea2ad22ee3843384c44b9a643ace0eb494768cd1c234c34a92aee3555952c27a3540c5674eb12e34d4521ab487589e90d24a588cd1aaac9675bcf3)
)
)
(k 7 14 0x1fa6a879c598fd574a2a821251666490d1ca017d1b2fe494c91ca17f3145fcc93855d1390c91ca58abec18608e999737e2c43961ed61162a3859aee57cc91ca9e89c83c83c89b3f472a4615d2720330ae5398a51d411826e9b6758514db1a2334c890d27a0919d66482f89b3845dcd99a205f32ea09b619d3ad3d5745046886891b3841adb359cf3)
)
)
)
)
)
)
)
)
)
(br 110
(br 162
(br 156
(k 7 10 0x6186d15236c59c4b8db33cfb18e44c2a630c564b68453842eb8a0e114e33c5bab2468b58629b61143147eb720c717f36cb75642b4cf2950f02298e09b1c2638b333c5282c96e254574b19670694b7564b596d4bc6155336cf7)
(br 161
(k 6 10 0x54c5b46fd9d34a19954cb793f3365adc519d193664d296f655690fb0ca9a50da638c11f532a3263adc5296cc9fe19d3fd670318a518e39a64a5e08a31ce08c13fc4bcdb3dd59)
(k 9 21 0x306564b382ec5498517430cb543c31c5ba8e4fc2546d8d33dc64cb78ca9911e210b1f62e8a36146157d1c1152b7ace05db864189d18a0b79ee31c5290214ac287092a5bab20a32ce8796f1ec3322355930a5f54b0e105f46d1e2314e396731cff1f644c2ec4b8f13dc1c943cb7ab254c10f2de7d8cb9ee408b3b0a1c53246192a38a54b1607b8aa25c5a83d20425cb33aa2cec28a920c254c52dc16e59d0f22642c2dcff1ec7109717603997621c5985f2d41e42ecf71fe2742eca320c8108331c31c5b4cf1f65488996316642c204fb16d2f665cf7186c583847b89733c33cc7186368638a93c4ad0fb1fe02cb4a638a30619025a8952dc2548d0cc9852d43c45989b2b263a160d492ac298a0ff102615ed2a6b69321ee2641747b9b61ee30c6d0710711b4c71c510b3faac9a931a6149507f8db31e225992a4c14bc36cad82a6548bba7a2ba7154b226678bb98f3062a6c89132dc54cdb43c54c5bace05996e6494b0cbaa658ccf15344c304678e114e6d8c74bc4f4978db12f3044f55b0cb9525ed670cf52cff46c0408fb2ba5b8ab14a22cc93dc2ce5b8b312a3144b82c66152f2dc25ee48de29462cab1162cc4a9ee5d83244fd772d666cf70f751c28ebfaa61855bc5da5e6382ed672a62545993f12e31d1b0538972ec5742a4c92dc16e7b98e8782f8b318a2dc51ca998e16d2babf96b05fd9534eb19472da5acbea5e1924bd9b0bf8e614a2cc5f54cf70c596314e2c663a5e8d87342ec648c5614aeb2a1922dcb18ba0c925c54cc729459c2f8f6879b61530fe264559ee2ee8788d34c5fc36ca98ae98f0815047f11a1bcf70caaba2353f0f675854cbb29615d2d2ca8b5969294468368c292ac883ee6d84a96e29d9511a70a1e51c7598616e0db38a6a55d2dad38bbb261b659c3fad616f05697631d95372c285bcd596e1fc538975f405d644b721e0c9b0aca94134e5f4c758d2f42cfd)
)
)
(br 174
(k 8 15 0x4dcaf93f06d9371ee5056f0c398636c2f66183f98754cb715a878a0a7e9c82729e8db2ce8796f296504af93f46c57c9f836c7bb32684c996b27e52cc29fa27e09d14670845d595ec7500e23aa1e21e8b97f30cbbb4a1852647088a22e46a7207eaa68785b8db45d1b25405dda743cbf9853029e86853d4dc22ed3845c81132bf8bfa6ea086da7e4ab2a27e0db43c709172f68d82829f89b977186878ea33c3844513222e19a678b72353910f10f52c2dd3727e26e2dcc93f4c5)
(br 182
(k 9 15 0xbe8af9430d308598e5b8b58b7a8e25cc31d4be9fa25e45c678e1152435391820a31d6618d31167689f8678cd434a38ed22609c8fd4359756c44c8daa60fb4e55904bcc714e408a396e3dd697144e428e43cc31c23a89c88a2a4868869da1fa4bc898e3ab651ca9969715d502d4e4886956978979632be54d1b13f19e4bc3dc86ab258d3917b0ba384fd063a7e6049984e4bda7aac8704c0ade505532c62fb8e25e4f4af94113d54cb1afe2a65a4b183693216a608af8c12fe2a9391fa53b0a18e2b25a456c50ca08b758cb490b6242a64c871266f696b0698c722e334978f73848589911725e43cc33f4b565422e1bc54d0f1414fcdb0538ab36c0ea3698e97822e3d9b643c6999a14e2ec758c715654857cac9fe3f46990f0db27275857cac9fe3f48786d9d64d89f96b27218e7e89f90f10f4bcb58679174e49b65c0fd654c2ac628251c9cabe2864e559226286a9afe868754a18c10cf22c312439525a836d3f286565a53b4c5)
(k 9 22 0x2e85a87507da5e3dc8b93f2542eb9a25e43c5bc879b628e4fcb18c721e0a51927b91727ea1854d4127e51cd29630bac4856ca3a5e43d93734fd0a993f3f59109f9fa0c5274668a516f19a314fd51d9d65460ad214b31a16a1d45bad23052f1810709374bc8b8ab19230c1b630c9754c174618e118a2d5ad52c25ea58b74fcfd61422ea995b4e42c69785bc66459dc11c13aaec9a9322b1858cc756cfd65418e7eb8a614b591b07b92f19ea596b2be9cafa12f3225a8cd14b1325ecb195306d9d645c7ba72c282d462a72b5943013a978cd5a4c0b3a26450d6b655590ff286564609da059ad2186acb5a3b4be8ad86252f2864c9391145645f4f8b121c217cfd2042364e57d2a46cc4c9a515f21610b7047098d2d256a5e19e1c2618b7154236be9a515b5a4bb8b4ad6c4856cc71ee2d42a8a930410f56431d5b0e113a21ec0c1a1b47516734a5657d4e4604fa9fac28d694b2250645ed0e25ed2f6b559097824b9a52c8d8a58618db51c709fad69e90b71921c46d982b48c49593b44bc4bc7d56b3045a5890dc9c931234df54e417f54d8131657cfa9fa3b5852546642d463ab24fc8d8ad95f6240550b72d559664c69892fa9c80f4e0a8e56c56c59163604a5851d6918156c952be7e8678c71532dc3dc9f91b3124c8c4818e5ec7596eac95b69438475a0d2d4c6a7203853923622bda5685dcd09932de5fcb5b0257cfd614a51972b660ca397d31a57cb4852da712f282c9836c9f8ea5f5391fac2baa1994e4b59430733223dc708309fa115690cc9311d4c58451c2c48ed31a1fa30ca08a0abe5ac3049c9d356ca98788953da30434cbda72acb0a2721c457d8d012eb483cab23885f5994e4b7132d28cc9413f4664cd295c50a995b34a615812fa12aac8b3836d893dc758ff50cb193f6553d)
)
)
)
(br 112
(br 154
(k 7 16 0x6982da5a99e878a50575590b1ab28b8b11662a4cf0a98a933cfb2b456c6389513a778b68a716e15333c9c97b26658c15933c6995a2555d02ec518a92b4cf1b6a5a1e15a1cc2ec63a7a51c999fe17617716e5d99e3144a8c70c7294ef4942a64f55d15f0b695d18a678a543c8b97d4e56b069a2e18e36ca59fe2ee77a8617e3244f45bc5f96630cd30a543c50d230b32467d9fa0c32a6a5826e6156f1de6188914a48c9c98e34cf3)
(br 146
(br 174
(k 8 18 0x684ad9870c734a5dceb2d65f831ceb246b78d310d33c54cbb8cd18a2ec5bcd319e858bb9830a315a614d281a9c912234c63a6e25475ab21a110ee698531a5e435a6795b1d66153754c30a568db19f2546b4bc98a56545033dad5dc1ad73ccf1d6a98db52d0f13727aaf8b395f16e33ce39372d618e3ec758638cf14e6042dacc97973c7597f6b577123192684af96b05d95f2465accf43c5b44d91b0fe21c488a93cc2da324c0afe7591a19a5e49c9629f8124eb075b421448d1f133c1e8338c71b4564b586716e19e1b4a30a32965495a09b99e5dc7f12a669de1232341fc48c1b4b12b5590ce9662c4d2ad610233c342408ef2ec54891873cbfa465ac5b97e7e85594b3ea2467e82cd233cccd5dcf70bb97f2cea595b1854e45dcc28eb1af1d6614f75157d)
(k 9 21 0x2ce7b8ef0f72ce16f3fd5f2b634aa388d1c92942ee36cbe8beac6a58b793f51cb5842ca933a3a6c28ff56d814f4a98cc816648c7b12328c21e7354b2360a57c539664cd1990a394b664cd102d287b8d301a1547c4e6846a9646ccd07b1460e2144068552342e92aeab3a0955bc519330f61393165bccd102ceb2a2961e60d42967991b14e3fc7b96602c94643c408f752ca991b33c5bd23335ad046cf48a53345a92a18119e2e8bb6b53d00ea34cb31de33c6d6b4ca808a668b56b49c902568369ad0d69472964e46d2d4734d690218ad2afa0da0c0bda755630f74e4d2a7a734ce97d6140833fc698eb06d19ab7a6e5eca98caa8e19a1773ac1e8cd28e5ecbf52d0d5642ee17636cfb0bf17629c8d0b733d3f05d8db1de31c5ba7e9989f9833aa9c836c5b8cf4fc638d32169e857d332de056a1e3dd994e44e58521aac89f92302d475b32b79d556547097a7e4e41ee9f8890ff1ee75a865f5630588f331c17e61c6d88598e87a7215f31cbba7a2bea3ab61231a63ad4754d6d0a92c63dc52c1837d59956d9d30a0c1ab652cfd694c697d0a59330f66682cc6795a07b90f236a599e6689bb4ad68810b5614beab2bc8bb93f2b64e4be8feaf204a6142b62245d0ca5486b4b6a662285983390228c43ca933c2fc33ca30a310642c4d87d966548da21605490267a1e6184fc678812a4c915b34cad0be843d6d224a90f7045092ec8a31f12a4811992fa204d69fa468598eb2b662c2442a4c5939655852543dc63c8592f19154cadada19938a5643b2ccb5a30c810f722c6980845d1021d4a92b40d3296c2b2230a34c4aab29e96a31a0f70ce5d8eb0f2c28c70b72b21b631cfd11a2c833cb311636c638da19d16e6145693d5643c90218e36c6492a087a7254ca58b390f2ecfd15aea94a17628cd6851c638dabe836ada1de5689531545)
)
(br 134
(k 8 16 0x2b228ca584dcc73cc15b19e62ad22ba2ba1c4a0ad22de1c418e9baba2d23fc38a96629a50bf18ec29e61a50f454862a5e5b85d8669e65281ed6929624b3a2a65049f9470a39532b633cc512a518a90adb4a34c549e6c48618b71a60da11a21c488c33cc5b843ccd33cc50550c0959654cd1e65295a2c652c342674d4b2aae941028e54dcf326605cd33acaad22960668eb51ca9b2a635690bb19aa087595b1f6be94a1d62ec52d692fac29fa17627ee299d06399108758d6927a2c6b68b72a625e58d5965543)
(k 9 20 0x654e285d82fdc51866240f64a82d6b4a9a9612f192a58c74fd6905f9a528e56c9506381c47f11636b0a52830c5f92a56ca382fc7ba96c2ad25040368d3312638c3614e68ea3023021faa59632bec28c0ab2755ad09c85648d8c74e4678da3f5852941fe14ae6b0219e62ce6ab2ca96a9e82b6a596f6246153932a0b56142d5413f57d00daac95b2be9ca0115f2d2c48638eb2460a722e5f8f62dc4bc3acc71a6408ca85d13d0f356ca9b0a549fa5aada09f90250417ed09393029e99d2d221e33657cb4a7a2ee31d3f06990236d4b6944fcaf96909caa64fcb4b2ac292aae86446d05f9fe3dc979915a4c28a919514a73436a72052afe112b5aee0a512a5f82ed6363cb796b04192a5896e2de2acbb8eb1a663d530a096e50c2dc698fe282379b616e29c5d86384e96e1622ec5f9b64485a4bb04d8db42c378b731ca506f2eeada1e14a64c176b394b3ec0a52ec5496e5dd1b02ecbf186b3a160ea13642c8d94a5dc5998e1922ee639ee9785b8ae96f1b64bc1e9ee46c5ac87861c5197e979f62fe50ceb0531c12d669460d6f25e7b91b1d663a7e09f95222c28ceb1b65f8b70eb34c306bf96f17e4f4c7040ade17ea59eea39faa2852c1e4548ceb0a1fa625956042d45bd5b16346cb5afa15aaca7a3122c64cc2fcfd0ca7144bc4fd5b2b254c625416143f4512d56d0ad077b0a27e3bc712360f31a636c5597e1a65b8c33f4955741063bc2fcff0cf46ca18d32b42ee8793f28e29c34ca59d67ea8a7686983026853d352ae9fa04087f1ee0d56d2d27e83f58b1062b53d2d427a25476b2a5281523d81442caba4a8a53f5a53340f445cb519d15a1de5daba16710e3ac6785d98e8d8ae96e1772b2d687792f234b6a8603a68c5b8a995d2968784eade59c97a7206d28c5d8b71fe2946795aa286799509250c9797d334c5)
)
)
)
(br 109
(br 118
(k 8 16 0x2dc3d9fa33c3ac5f8fd0ac93d26a678fd52cf32862a630c1a650c7ea6a514515472baa588d95b2863f4a3a8228234c0b76154146ca1abe77802e98aceaba3f444862a8aa083acbf48cc4a7e28a54c336624b38f60e62ec668c119e59c5baa68d818a6bd7f2361ed5314b5744f55f0c331254cb715f29656c9f94565c574a9b0e0f631254c418b30f646c9759cfd43c33e3148d859cb1982614fd52c296608954f452c5b8ef50c0609faa59434d4b68518d321e0f67ea7ac484f55b2be5759b45c2de2ceba96d0d2aeaaf9630d993644ce38bf2c6ad9590608c317633c6292e65cc38615912b265cb7514514515674fd0f0a18ef21eba8ac8ef0779ad54cacb0a51d45262a58a584e8a298712eb194b46cb39130c53cd410af9434f443d453c52f)
(br 102
(k 8 16 0x798799463040d3192588ab10e7987b146868a904084b8bae284090d5f4fd02e4f31822a8a90b340a0f72cc7796318eca9fa4a8434a30b4a5e52cd695d33a798868f730431cc385753d1a6ca8651925f41a9fad28192cc9951821665e4b18c109706a14e2985d0f62241924b8530ba2cb32205752fa7e82b64bc878ba14cfd0fd2965f5a52be8694a28228ca58d307f0c114630c85a1e0532c44d82994a6384e52f0fe4fca702f3bcfd31408343c9f98e2ba7b843cc714b216979471633dc4bcef12f29c5d0f71fe34ca3827e4b8fe7789f94731c3245a54b18e978a3aa67983f50f0660639e69f87ea1e29c7f8ef2c454ca58639e629c7f8f11de97877986518918cf1fe3bc53887ace3024ccac94b51c51c878d628ed18b91ec0e651cef0418c30c24a87b8da434a530525)
(br 120
(k 4 7 0x56c5d8bf13527a574c103e9825284f497156548d3)
(br 126
(br 96
(k 8 17 0xdc52c294bf45c51c26d0f1de03aa96be98913a8b92e07597ea39632ba4fc3ec87a8a294b703f85d0e6638a382be4b8b762cb184b8bf16e2f8ba0972fc52d1718e3992a0ef18e12e45c5b8c71cc750c528a2da515c51455f45d2a42da1b4638ea264c29123026ccaf96328651c51c8ba9686a5e0b71674bc28c5f43c0d62250f31c09b5bc9798ea380ba2f82e89626c3992e2dc449dea9816e2f92f45c2ea5a4b1a7a34ea5945246878878de07d8e6a38a3abe2743792f21e1acc71de618638b71a71532dc6385a45d0ea44a1e27a8b92342c2fe67c5998f0423a8d69992baa298512a0fe3bca50c90c294532462d0f54c4d96304f2fe1ad61492ad209b166368975154b4bcf7)
(br 198
(k 0 0 0x0)
(br 88
(k 8 16 0x28a0d425c3f99114e9e93521a32a574b681d1541d418e3464b87b514929022469a93a1861cc155350258731064b8ab14630c2982982ac538ba48d6d21a034c5f5156d1861a8a32043d9351d46d0a29350ba6382a85d3dc538fa12e15407325c2b84b1fc1c4399061f42987b1b44d50d29426c778a70bf0f615c4a90d041a1e51c8b89790f154c311b27e3242ce6e486a5e46c4ca1e51c5b8e631e3247d90b22e4d92e07169c6990d08327211ca39de2dc9f9d614712f16e58d0f2163984a90d3a60e220d3f2c67598e0c30ba0b441820c971cc4d8da0c743c758c31362dd0d28cc5)
(k 9 22 0x1794708e4d8179064b85a54121a75895012f1f62de255790bc972fc73025cb74bc9f88597e4d8f60da558918169514b71971f65187143c9f92e51c2dd17025d23244a71de2a64bc4b90b12f2ba694b190b26cc704bab6698698b718e758ea09d0e63d8618eb1171ec29c869223a85a2461648684bc859361cc4e8369462ec7b15616e4a8918710ba1cc28a8793f2dc56caea2e087aa66949b2c64bc858eb31c778ea288619d905fadac2891ba20e64a86391743411721e6192e26c51ceb07317628c7b6941de4fceb63c4bc619170f618e75ac612f21e4b8950f68593215629c4d8298731363f83a84bc859235a4bca11392744790c58b215c0e81ac711549503da1663c63c8592a1e8514b49395e450c3da161d510618ea9b322d24e585175494be8e23692e0e23bc504c727e7589c85e4fb22e3bc858246baa82388b725c9103997e69c9c82552f18e878d39de5d88b8a59430eb51d690b1afaa0a1a5283ac515692ceb795f09706391b29432a822de61a2e2be12e0fe3cc2982c9365298e978a09d32469f80b30e61752f2360da68ca31d49710d0264b34bc8d92e3e87b06294642c4c87b1fd0f09a8fa2946188d84eac61691754b4bc574c72be51c2c68ba4625e48d3f29c25e5a4a080fa2fb4e5d92e51c2d24b8bb0c8ad21fca5186539de1d60ba1942a8fa0731d65984b9454bc7509718e12e3f94a7b8528918630ae1cc248ad81fda71cc868b695d2ce57d7d0c34bc7b25c48c7998e274bf3240e60dc4d91714e3d845c4ba1e2ba9f9a704ba1e98887a461de758ea1461ec7791717e18a1471ed5b1661de31ceb0c721e51b4e04d98a25e13617d5b1d63a92e09fb323ac7514e4087d17409d6547b14609e92525c751744d47d01526a10b222a650c9f94148c3b2684978ea614f7324a9)
)
)
)
(k 9 17 0x5b8c4b5a2620d3735c50aa2e86956f2d643c9282a67b8ff5d42a92514b69425cbb50c31d5f3240a9286638eb04bb4e59ca38f621e29c638a5a863aca349438a1cc9190d1853321b45487baba0f74f57d1562665e4aca8e3aa4a174c12744fc2fe4bc53b4e59c3bd471ec69c51cad8ea608b1514286868639253cc7f82fcc13bd350a39395f46485d95f14334a614c12fa5049ca1a14716e25c27ea19d632e7b82b657cb1a5e17661b4a296e2a1a60a7a1e643431a778c721e608bb4d428e36a8a13d26a60857c0eb22e308f6d292526a60941434b916252857d472720590f42a8a904babe12ead9592a63aa6653913f51c6d5b41a91532b6f390e58d750778c928c5b4c11b479a6a0eb46c928bc8bf18e42cc10ef4e4192398d3a4a28e608e09c933269c1631925192e5bc6d17d2a49a8ba2c69cadaa2856ca583d43c6b431cb14fcbe81861cc6d3bc79a6a16e42c16e9289aa722650f2ce1256b4ca8991829fa8aae8246518f3494664bc89527227eae89cafa0a33bc5f4f321e9a8ba0978ba5182fa5a45d1ed2516e2d25b4cc95d07b216be935304304ada72a293a0ff50c9c859d4316e6149790f24651851cb69632ba0e6a992e2dc6398234c2967f8a096e2965f90f19e16e9c9d6087106d593912f2dec98a09393ac5189caba1d628d4b0c134cf3434c5)
)
)
)
)
(br 102
(k 9 18 0x3f8ab0f72a6193434568f70ba5a822c54a6e928458a9314cf033d992deba89516f4947ea8e16f12a4ba2e0a392a5f46291a09c99e56cb52ba254812fc19e408b690b2d44a88d054ca392f3cc28e4687bb9658c6996615d10e2acc513663854c6e53928eb690267a4a294f10e29925f40965898a0618f35a5752942f26192a0bb4fcc997702f61ccba92a6485d8c3294c10c719767ccf0c78f3051ba66459f21e35ad2a96bbab20144811fc6099e19e304c31629c80a31e6ca92a0aacc9a518a54c7ea6e1332de648d350c9f8468fd0f318f4bc18a798b11922ec32ecc89532261aeece8d09535d54b5a5251370c33144a81775649f8fe588a593f3242ea4aae9de2ba2864bcc50cf10e45c878679de59c4f43423f85309246c4ba960a625cd33cc27a574951521f4b68116618ab1b4c528d75028c8d99e19eb69415d42c6518f3574328438812d45d014a4b85d15d16d33e9f94611a699e65f8a721e0c3574b68c93bcfd045c146439deae8bd9c51e24dc1fc459562346d152628a5304ed)
(br 103
(br 118
(k 9 20 0x4f4a290d234a98c31590da18a2dc45a8a434c0a1e27a9f86841b4eb26aac9410a08a93acbdab654c18ad6953051d75302bc862ce6aeaa995b33e1531869b8ff565352625f4a08ba8c99162ea9b8b31fe9ea9605d00bca908722cc53acc6a6e31ab3aba2da14b2ce28c48aba5b4c514a9f9e618216a51457c97145136549761450c521aa0ac65180bb57cb505a99714e59c5babe655754f41952d4624b6aea9eaa64fca58c516d2ce116628a996ea2a1e2c652d170cf9774fc406aca967982942a6518bb514a0a964fcef4bc27a514a90a08a9a8a2d4799529795f0629527f8a28c5112458b795f1a67784f4a28c4aeaad887ac62264fd5f14b27a5d55d2a6cb821ebf8468ef4bc9fa8a1452a6d3852ca09450f2438912a43ac8b0af95d504ac93f5ecc5054ac618aa993f2b257c6996a1e22d4a529c5b45a8a506d12f0ef56444991765455dc0ad15c28d751532be5a952146628a515d14a5996e0f654c54cbbaba0d295225cb514a9e93145d1b)
(k 9 23 0x57c85afa36877a6a4f4c1056ca9ada5a45f40da1fc878ff2655f1622be4e4ba88a1744e5950bea723050b0408a32969291b08a654a94f4f10d690b1252a4f1514698a393905156d43c56ca3857cc0a7a5b50f24627a5f4b69633ed250b6a1e9c8a99391812faa59e678a6a5a842c9a93d3048d1921995644bc3695f0b1b5a9f953272b684fcba92f5b46495225e075a3634d7d24a17224a3049c9d62e8759921824e4a506092527221652afa788daa281369284e428d251e6b68ba272529e20bba72c98b6821c5d34d6f29677a6a1de4e45a4638b597d3c435aa994b0f65b49f9d607a2acef17422e518c10438ba52cef09b8ba79a6a06091b272bb93f3bc878564b593f21e2e8bea4a78a8aae8574b496d3c4574cf812537564eb14703d14a2e81b5592969c9de2b22de1a7304698a31744bd7b0874e4ef12f35a4949c826c5d574f151443c7d8a39e614534c52ca33bd350698eaa969ca2e4698a09b2a440854867c6394619f34cbf08b9772fa9ca969a8bd94a08731c3cc6395234cbd9920970ba929620a5946438a508d8619a65bd4569c3ec618914e430c7faf60c334c5189c8f352d35314ef0418a5494f72b43044693516a1365bc5495331427a5a4a50a3941674c48a915d19d0d99973cc51ab29b93f4e444cd69821e65b98a1532621954dcbea722dcc55d4153043b66aca6e628bf1fe3dc9f8ac93f51d253ad0d)
)
(k 9 22 0x5645aa2e3141023243f92a2b4564a583245a8be08d4346290e21629c5d45cc1043a2e448dfab6b78648469822d43f9253dc5bd4709512e10e1142968691a608ad09b2620912344d9826297e21a11a2dc2dca98469822f9fa1faa387e8fe12a57c6098643c146a38a389288d0963f452c54a8e5f9e657c8798a1e60b74dc7f8a31332fc8798602dc5d4f45188728e7f93721e22c7b13754c2045fcb7a4a1529f82c53f2cc4940d66187d1452822e82dd452c54713757c9f98e14717c3286f0a9963204ae81a93d3723a96e7b8bf3f415221cff0b7152574bf11643c2ba2fd3728e0b74fd450b4855204dc9ee7e91a0ff154564a398b27e4ccb70f32a4950b311631cbe9850378c331c7b9fa5282a4ff27e51c43c9f9470acb3a26e4fd5d254574b695292858c8b16e7e98a649d604b9772d2614b11ee7e8618a98c32b4c10a59591926091a3fa5c826a619825044b845917186588ab2540c11627e8c930c43a8a15a14e28c568c910e60a4a0fd30c10e0dc48a6a608c912e6285b83149996e18e2dc5f98652c514999ee7e806717e28ca5a8e204649fa619a626631c18a5f8952dc5d822cc51c32962dc5f93a3f4c303f547192619a69285b82344e97d565253fceb3bc3bc17e2e9473cc3cc30c77a4a28ea298a788ba8fd2be31456ca094b0514a912a5ba8605f58caf8ac9632ea59a367f84f44a96e2eca5a7e09551ca094b2ba18a9f93703d88b27e628651667e97e27e5145995343c1d663d6f2be44c23625d5f0fe2862365d44dadea98a995f1143246291a2de2be1fc8d2dd1703055f45d47028c43a962825d421d4756cb68bbab21faae9e65ac2dd1308d0ae90e51c4d9e635e5ba2e5f81743cc186cf93328aac97521c234bf30415d28a5d4c121d5b079a961cc4c8304f321c973bc5145b90d1530ae5146195b3f43042cc4a96e16e4393346d0f34ced)
)
)
)
)
)
)
)
)
)
)
)
)
)
)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1.result
