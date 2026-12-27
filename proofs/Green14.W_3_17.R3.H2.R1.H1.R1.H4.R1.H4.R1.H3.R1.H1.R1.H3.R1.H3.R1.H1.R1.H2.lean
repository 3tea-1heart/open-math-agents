import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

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
    ClosedState 279 (0x8000032001100000000000000000000000000000000, 0x49c00e04000000000000000000000000000000) :=
(br 123
(br 146
(br 106
(k 8 15 0xa19e2c68d996b066b1e5ad3b199654a58c99792de66c29671aeea185e96f2dd690d10bc86f0f2a185e5913842f2c89a6ceab218d5a4bd9cd17b3445eac20c25dcc785e96733427c6d8d111a788c78690c79591dc63dc9304264788d31b6565670bd332bca7206093adf99f2f216e272334e35dd430c88d23045a8e699a3c5475b407ade8b7b3a2b45fcc78608692ce50cce8698db16a788d618f2c650c645674e431c698db3c59f0c68ceb1e50c9b5bc1127359134256ada9a8a18732762da50cbca7218f26d6f02d97aa58b698f2c66685a4ea83d37a2d4bd05c8b12f4cd272da8688b79396347a4b794b674da8cd1556519d2ce26ae88568bd172bc89f8cf30426c26cc127419b5b4b396f2fe9a97b16d34cbc9773c4594cc96d26e5845fc69b3ae689b89daf2584b694b5a55d)
(br 112
(k 9 17 0x69afa6342f25cc9bb425ac5bc57afaae8408684ad5745e82d47f1a6be8bc9a13225f59d56451ca18cf0bd2ba50da15b41a22f4b9bc62bcbc82f468afa26a3445eb3aac83445e8a30cd3025f4db51c2bd7315ab68b595908d05fbc636cbd0d32b57d5745b4c39911352da36659cc39735757d0ae99726a3f8d10a6acbea5883c25fd47061d672356b574ca935744b085cc21d591672feae841ac2d98574ac9611063fb921cf3fab08604e0afaae8d20a10da6355d32a4a81462ccd997e34c5b4ae99e568c70ae85089511415a718b31edc50ba66814259b560cd2cd7f036869284429465e8166b3973574322ceab20bd1462b5475b48d68467461cbd97f574ca98d2c2fc8b3833e478cf51c7f5355b4b9879c7f3022c5592c204e58f07a508478b334cbd0a12957d36d9b17d08d2860af20cb31465685e4ad16234408315ebc95218d15ae09463f82f2479523adb315d2c24a812a5794ace81a44a95e684398a31265080f65794a2b415eae9612540dcce926296349665f8ac9352da5a82bc0bc3496328cbf01ec4995e28cbf1422d4b32f42bc508a33421465e88316a638c88a10a193911a57856966b69811af5845b55d33577)
(k 9 20 0x162be9812ea78a6a2dc2da688a102cd351424fd6d1627896a34c26ccd9470b10b691a26cc134ccd15a065c9a94326c134b31a44c863cf12d20de2ba1449dafa114a39365889f30415e4f8c11626886097d1425c821d9b2862bc31c5d1432040b0b36b68d3114c116e32a33aa393f0af32aa18a39712042e8b71ec5a4ae82daee91e214450a11717745d2c42dc4d8358734a9162da9a61422e4b48af2fea196d2bab299a2ce2d23c43c8cf93f1c12842bc508851e47899aa181e4a190f334b718d1e23e854afa16517f5f44e9822e2564d14d4a509b16e2ccb88529912d215d5a430942b28528a593b65c229712fa1061bc598668552ba50aca60827ca10b29426698e03a8cd27c5b9822cc539a60c220cb48e497308a5f49b1c62ba1024288f1825980c25a4a1304d314e0c127cc766c26cbf9690b895d1e4024a113f276594b8ad2669627e9b65dc284b98b70ceb365e49f9655b4594d7a6a1362642d2574b691a5d4a1028c5b8d6d0af21391acaeaca15d05fb36a39392849f17910e28e4fa86698508ae85094717e4f9a61ecc72ee11a5f4b49cd15e1465b4d31bf2ee594bf93f15ea19a208126c428b907e96d27e4d49b1941462a57514a63c4c8fd1351fabe81cc8f14ee59973ae136d183481d8c21cc548548fe19e6686385d5792a4810c0aea5e55d322b285b49b16619a575651145f45f4812ba1361365988711e29d9b0b31147945bb4658c7b01dcbc93631cb1aea07f2c64eccd27228d8f2c4a109b16670c51d8f02cec7a7250c6b167575650cf31ecf85b4bcaba8782849b0cf2ba5990f2c4d336cbd)
)
)
(br 154
(br 106
(k 9 16 0x3326a46c4645db146ce8c49632de37659d39322c68734da8d98956a48d16a0b6c889cac65e8c49914c45ec2e89d1993243c8274af36633ccf99d644274b181e49d644648b521471c0d25b8bd19287864afe398624b18a736c2bcc70f333c69827c678af262c785f06086964c2d531352b189d26cf10539b63364d8c119f0cf17e4d8cf88f34cbbb1e1653365dd9d3256f0af1c93366d42e9891a43221b67893a17e61c69b1e352b1ace11a0a73c446ace6081e223509b125dc9d50d395b40675672b4d315ecf9db1b619e2d45b93631e3257717717715e648c88c917e7e8358ad3225ea9618e16a2bc2f9361a926cbd3c5750594b1b1abf97b2ea59c11a33e664c95fcb59770588af26c5e8d31672fc3f2684e688d634ba95ab78bf96f0af5d54b01ac57827634bf97526c2bcda94e78b3a06b13ade9650f12725bc594bda8659ce48bf96f322e6b1a17f5bcb59b50d65dc2d6789770d1b3eb79a16343ae5bd8d724eab3a5d41e1234568f12756d1a42133cecc9755b44e4b787893917ada96d63406b3aa5d5d109b4dc4e9e21c664b3a60ab22fe264578c12da0c10c1674bf15e4e86d87998e2f65d4564c4afe4c430ef3ada4d85e8b798e24ca73c4624ba83c45188b3762f8ad5fc988685bb5b5cd026edf8eebf85acbd9771775fd9d6a4989650cf9876a57519d19f5fd993255d)
(br 126
(k 7 13 0x17511e18ec885d4a19671927985f97a6986acbf9532ba332b29425c42c6bfafa17d26c538878d4942b28dab2219f2847b0d309d284b10cf95d285532f43025bc57b3e0336d5650b3332ae97114e649b617e3b64399f2761c159cbf8892bc33e594a10ca6d8b138c0ee654be97f1925dd5d32254ce1)
(k 9 23 0x152688f130256419e604f11a23e82ccf3060498aea734e30c13acc90c118e27c5782bcf333cf10798c93c4578553456d0b69a24e8624f30b69672feb78e3296608312678c71a2798b13c57d1c216d4e40d621d8f304ae859cb6b1e5744f81632343f89323c4f96f5b42cc39ace6084787f166a19a60812a62385516a274468a529c344c903e982574af08f0be28c66cc894326cc706527213931e2345193614626c4f84f98269b7e2cc3526755d16d272609622ba1a660aa66785fd651675f459c33c51828ca15fd6519d0a319eb3962e58b1b3e0ac9656745958d5fcb786cde55f55d048b360678992846b0cab2ada33e3caa9b220a123c5fc9b10f11e2bcb30b318d2ea4e4ae9812842ccc959443c6485bd7d18ecd8f605b5c12eacf95d28459aa616323c1a75d4f12ccb1304162f788f1b514243865ca117526d9f27614e23d6f0850b62cc648b12bd4336c0f46043586bd630cc302b1aa62c63d8e393b136ae9425b819e2fc6891a0f4648be9b914e324c10d314e9bb3a09b34c578db192a19d60ce95d19d604b69422bc5fc36d6d5f5391b52ba54cdc9911b62bcb7384bd05f8af14a0af2cc8d0c793727c469a67980d32fec0aea32619564ce49326040da72591302baada1c9326b6b9a4ec604654c097539ab68704cab02b397f574e31462bcc90c71912da6484196e0c716656431c59ade18ecf90663cbf9e609f11a5fcf3684579a204ecc11522444291a3c65a9a2324cf17a3225f4ae8b685b8bf9b316d5dcbf1b333ca10cf8a9634e49536441ec9d8bfaeebeb421e62f4598d12de28628415cb30f61424eca35dc17e328a11a4af0c6ab2654328bf95d325f9384ad)
)
)
(br 126
(br 186
(k 8 17 0xc90ea9712d423d7d584b996d19d03b9d638cceada5cca10bf97b574b09732debc86d8d55a438cc085f8db3024d823cb92d23026d8e30479a62fcc93ac0bd5a4649b63547585a4d51d66acbf05eb6a204c495d1aa87b662fe74d7752c5fc6994b0598cd794a38c736c718d52cea98654cd94b5c43cc5eaee3542eeda8af1713322f4815942bc5c97111e09b13e68cbd1e6698cd1952a66d8b29773556f0d50d519a5a5990bd5c57f02cec89792a5db3323fa5e56f0758e354d812d2cfa860777d4698b714b0a52846997f3345c82fccd1a636c6514b35451cb894b5a45aa625acb182f46ab1e5f42fa324a99a638c6aaba5a537)
(br 178
(k 8 18 0x11eda9d633452c6096738c2f4194c10d26a84d0609c63547d09f9926448b83b3745746bcce88f19136a5b4ce8bf324eb0ae8812d66498d37417e609c6060b526755d3222f4d526417b4fc76ceb0aa648f317910e718c68bc99d574d520c163192638851aa2fe60831ca114e5eb26167322b898d2fe669690d49af5fcbcaba1421a62fe5b4ce8a528429c652f4334b38c73746aa722c25e55302e2dab5e4fcc496f64470c9f96f59d3b1710b6979654b4a7e0b890e9f82cc876cc2f4eb5fc3ae5a43497172d6f50c31eda8a9312574b88326bc8aa2f4d5b522a61690ca4d97a0c126c538d51bc2d22cd792ce87b66a59b60574cd634db15d3cc5886f1722ba6a87597a33a1f43245eb2228436c798c917ab3a7617a5fc1bc5e8c91aa38c6b0649b638c8150caf)
(k 9 21 0x3823683cdc150ca38374bf8e62bc664a1ade1266698216f2726e8791a434c5bc66ad2644bd093051d7b1d161da1071665f10af1c52da4c587214bc8b497a1362dc5f8a72f234859cb096d61c4c5777d4c48b38e69772a6bc9897555d1c92de51c33451d6f6645e85bcbd97f51c4dc9fad60bf3cc6e8e35dcc483c8dd0591ba64baaaeb3a0af32438413ea184fa7e649391725485c89f992b8826e5f9c22cc21c599b611a5b42cc9b9ba668b90af11a0aa2cc9b93f27c4ec478b327ebb9533255d13109916e1ed29c5f9922e498aba6ab2a1a10c716e34c6d947674a11692b45ccc086d9673cab499a18927e51ce113227c2dcc48b32a66d9ba09f1a65a4989e63acb917915e3046d42d69b8db376ce8a9a6217a774e2af2b48bc97f33a33a625697342fc2d8711162fe27cc115e2dcdd354950a11a9276334dd22e3844e4644b49432f47144e49d9372c2478745892ee1c634c5e8b71b69db3a1bb26e6e8caad2b38a99895e55d3558d0dd1aa0a93cc648d57345e8b89c51aa2de354668b32f49895e5a8a50c4baa2f45c8578a58da2f5690a5ad2374a3ae21025fc5ca721424ec8b88b8e120c334b78b3a76578992d4035334754b496d2e25a8669a63acf30a90a92d4d09c21ba4ecdb6557d)
)
)
(br 186
(k 4 8 0x1891792c259cd31892b2325372a60665b931)
(k 9 21 0x2626744dca393119b2a64fcd0ada34cc490a2c22b2625372a64fce113b0b0967625af2e65b8c384ec9c90f61cb4ace2ceb7931366584bb83c87559f0d243d8718210f19e2fcad0c9916588e993729c2b215c5899e61c9b6cd790b4834cf116965434cdd11a755376741469b8ceb2a2dd7f067dd54dc9c94b16eb38d99d709b7541e26991a2dd7962444c684d7b3a1a932a4d8bc99d2ce754f11952358919219d1e2b39af34608d15e3c4388c916eb3b5256415e2dc3eb3a59c64ac2312325794ec5e531060af21bac497752c1ba4d8da8c91e2bca8ebd878811a3491e4e85fc8f2f661dbb19f3246741a6cfb0e5bc26d8974c5a53f02bd9d0b7325473760bf9fd2f64da8e5acc4b8a3e8609690df97f61cdd97b51d790c11925e5532ce1a632a4e8469895e539179199305315b41f414e28cbf15a19e57af22743aa6d4692764dc22cd082749d9372bc4dc088d111222ca5b4247b3a1934dcf394b1b54ecddace0f19bb3ba1e44ab6a67d7706909d1e5a138abcad216e2f414629c28caf4dc3885793ab39ba709aa5f433ccc9872ce33a5fc2e44ecc115ebc969624648d48c3af25fc5e59d2626ec64af613b226b38b39535b45b49c93b296ce89c9a617f6e5430c10cf4e4c88a59392de0732f4ca8699b6598c09776ec6a84283696f152dc8cd3254319506d8b719e9cace0db4e4fcb3a11a6a953036d3f32add8d5192a1ada2c63023343256f50c63c264d7b023353f0eb8d515e5e8cf52d7b1ac31a598af09f8af3465bd433220a5634518604c14fca59666d84e430885296598b533c4e4a58cf63c15eb394b33a4fcd50b531ab1b122c23125fcb3b2627e2f6b099a5bca984fc5eb265fc2f56f1920b336ccd50c2cec989fa865194b2042a4bf89b2da5c4649171950572de678cb82132473c7f56f2fea996e1b60af36daf2fe3462cd6f192a184d9aa9880af6a53b302bd97f05fd3927e33cb36255d37565)
)
)
)
)
(br 103
(br 133
(br 159
(k 6 13 0xe318a2dc0f4608669e211a708dd354b2aba64459cbc96515f2d25e4c4866d595fcb3865c4d95919aed8bf96771c31caf5959d2f6059b866acb49815fca798d3121aa74c21d67272b2b66728b9)
(br 154
(k 9 16 0x478a106089718e5683596a182674d556415a578c917215e6ab2215a1ac3246ab3a2cd750850d630c22c548d353d6714f15b3547905795a33a59c478cb1426090e2da1f427c5d4a9175564cb0da16209727ca302c55b31eb3819f1f59d82d75304bd0a133e59c2c428ccb2f4850c696d59cac91a0624c69822c44cadab38658b68c11f4be86a4b69965eaea12231a3e86d11a765592d42f4a50b6ab2024ada1c3574ea96d675593143044688f5f45f46294a2fa5e8658b6946c8a72166162304bd0ad98d64456c87aea3ce5fc58ace2ea59cc15b43c8314ceaea312b3aba1a22c46386d0850ee1e9c9182ac9aa788be852864ce4b3a23c9b14212e28ceb9960d32de26c5fc518cb244368b114abea725e8c536c36ebf99135e19603c95a32d755f40bd2b57d1e22cd5d59c2f467cc49675741a6624ad08b1a6928af5f4b11650bfa7232d7d14f2ce5cd5d31a6d85cc788af234de98d5645f40da2f4db162565af16b35605622cbd98f6cc5d4acae6598a78c32e658ccf82babe95a264718ed96332db359c7f1730b11a66ec2f46d8b10fa1955bd7d5d43d0b797f322beaca5641a231458afa2895d15906d97a344cb15d18f2f4d53c428cdd8b3aba146b28db8b981e9aa78ab246b3a0518d516238cf111a59d5d05e8d31e225cae96f5d57d19f4e41522f4cb2ba4e56556ce5)
(k 9 19 0xb706757f31a1e238579564d50ad035456afed981166fd9331ad9af21623146fc598cd0915a4719aa37456b3aac9ca0be9793942fe634bcab26245e9aa304c317f18243ace2ce324d481fc5995e19a2b4d316b2f264cbf8871862bca3564575610c7ace066b2ace9b31a2c886ccc98975f466822434885102668990cd2c45fcc53725f59d56417f5a4beab21815a45fd7d59d5d39417d33a3088512e2fe5c4be8bfaf2aeab208514e3059d0852fe5999a71a4a15e30c2a4c12ba3245f45a8ad879574654adad2728d50d498932a6a9e2ba833432662ab2788e10d11622b25e4b50b515e31c508568b10a12fa5185198e34c5aab2708654b698d2ba508b516d38ccd0d51a2c88284cd2ba14631cc517a6da4a1dd6bce0973062afa2fab9b660479622f46d8a35f59d0ce8b52c46daf219f1c1312bfb666a40bf8cb15abeb66cf8a35e4564bd995312ceaba16b574ca8cd322ad9ca0d799d564bc9ca06695e5e4b549417f5f4e536d654e4366ac85085f46a9713a6cd96f356604d098d1a15e559574564478a16454f)
)
)
(br 121
(br 154
(k 9 20 0x65463d9f1063ac32256b421e267cb78835ac1e43b59105a8c1152769e2b886444b99f5d5812720c52b43150d564284152789da1443e8e695aae821c4dceb1b6628f10b38638c52a46d8c13c42dab38cf9b31d6ba94b2d416627ca9172c8826c4389f0be128755d126e27d751913ca2cc8b58f5b4a13b43c46cca79da1973acb796d31eba83fa6bd673b4c7b3e16d27276b2215a2ea574ed1752d54b08515a1a625c4f8eb3b4bf02fca10a127c5c8b33b4db114314c88f114414656837ab69392e25a8ba8b39755b4519427687643696a344f12045c4c88ad0ad5d4a562463c2fc28d8f1b63256d0f09da5f4e484c8b319f14252c599da4dc9f1d5302284648792b55d6fc0ed16a6f57131ab38c6a722e2c085acb698f28c3f8d32fa09d8af33a62828d3b29e76aba15b28d6d59dbf0d31d612e604b8b1e2e2e882f8970e305670c5985f42518a2bc8b05f9da2d4629a615e4b90e16a3b4009461fd3049c9711e23b462882b3b1205c9da32456ada076ade3c5895c59102ce2ccbf90e628ad6242b4578a516a1e23ac3fae698a7d43c4a515d2b45a8de8ad645895c49ca964682e8cb98f2de5fc34c22c6383e9462eace1a63ac574758baa58ce9755641752e26655d0415b457324c50ce982083214d114b022ace698eb3148d03d11a3262625c58d3021e4ce9913ca13e31559434a50c498a304c69752b237256464ada5aaca32619d366c9ace5bc6dcbf29615e76cad93136619d63d9f5d49c82cce699f23468418a26c5b166518baa9678aba09b07670c578b328c38ada18a13e568b33221661342e86d18a5b4f10b51e231c20caf0f40fa314f116a5b4c1564d5)
(k 9 21 0x1750af16926e2b4469462d20832444c85d166d998e628588a717226e4e49f0a715e17c5698e698468b4af253d6d01e8b62cc608bf1b52e65b4ad9792764c4a397529678af618a07f71464cc532a3345e4d55b46255d0759793143556d1952cabdab20a510a688cd1079cd26cd5644594668d50ae979624b699721c6244b59c32ab386ab2218a324e882c4d318a6aab20bd8af332b39592f216227cc4afa33e565cd192628e69aaae8bf8ce97965cbd8bf8be8d8b0233a3056f19acb8574c0ba25bcbcb1215e28c354518cd2f2324270d311622af6b386984b9521ac754b7b12c8aca9d8354c996b5b4ae8bc98131a69ccd96b59cac8c48fe36ae483555917d19f2cec48d5574624624bcb665c42fed9ab2b2a76a782f2cb99b31e6056539214a34d8d0851aa2fe6046695d0cd634152668d511a625915953b4c4ba82b4a13223447444c8a91a2ca8a5028466b8a5f433559314312e2991214564b514a588669690f21935a4c50e22d4d50f2b121aa2159103b98a294b123547085069b662146a8d9ad2366b8ace5d4058aba5bceb3144f8315c516a6981cd65d8d32a5d4d3355594dd0d06a9671b6b084e45485bca136c53d6719a6289cb3627219521c2face334a79472d4434228cd3556d0851bf0be96d59cc52f652c8d1712fa4f8568a599f2ce65452cf1315890910ba334608990f2784d5574366ae8574d51d6a39375d4ed)
)
(br 135
(br 165
(k 8 18 0xf11c11c25fc1866fc75a6a57c32ce14942be92acabe89a89a9b31d6be8bcaca3666d89a9c2628175971310b1186658ac9a94e426230c9c925644eb1b69a97a24a17d3669289a9d6135312659e24c4c55746045f5351812fa344674c097d4d42bcc5384ad0e31c26686197d1cf564b286d8c332e32db30af16275830ced95d09b32e2fdb32b42b46a4c52b24c9650e8aba0eb6cd6515e0792b45e9866587a19d048af265cc56ccac8675932f61896cd672622be6257f5740b38fabe8bd6cd651a42f63666a443b12ae9310bd18ab2ab6728594ac9db0af6cce48c14d43941ac658659ca61abe26a0b10f25786926228cadaba6283b63059d4d480d5f38c3665a55d15d4d4e1354624af8c508b14659cd52e20c78b3394cb1aab28ad8cb2be5fc62863c598e332d655f4dd0c88a316a0c4ae2b39829a8be9352ea57c5e4b38c36cd5d1aa4e4ed)
(br 152
(k 6 13 0x15d3225942ce32e588b397e60816230d732da5a8b29920b72f5913ac6a8db0df8c35b45d4bd11a5746a86ab2236cf10bd11a0872de604bd07f2dec68618d517a604e6b3a17a78aea11a7355d39535)
(br 157
(k 6 13 0xdb32a0605796ccce9ca374354e12faac876ae20c9af2585bb1aa3666746aab2ae82f476b2217a384568789aa19d1aa2ccf105d1aa30ce15fd591915f4aea6a03b2de868c91822d46282b96f1972f6bc9ca37565)
(br 159
(k 7 13 0x189654af857c6557f2ced986a885724ceab21aa27cc48d98d533a3ac71b2ab4865439462ace5e5890e5564af8c49592be6aaba1da3342ba0d9baa2bc78b86b3b1262837276ace564b501a4658b3564668a32bc608ed3556d0e50a738c1e23955f16e66c7096d0e133a6ab220af2c65889f36cb3a4a1ca5b43057b05710d166674e50af95e354e36443125e4b597b38c6288759d65)
(br 180
(k 0 0 0x0)
(br 154
(k 9 20 0xc11daa9ada2c4186144ed1e20c49dab78519e2628bd96f2cc8686a9816742a6594ae8d56cc2ba788508f138c21ced30c3566bcf121ab1afeba87185f832b123547898a3128699d07098a3b464cc697a6db922da30cbe8eb1892fe594dd9b61b31c6ba962cb8b59ab32e6ccb89930c93763557b0f11c32de37270d93396e3864cda9652ea634d0b5e1e2354708e5674272718f11aa31aa996615e86b6631a32ece96d1c62b4c10b521ab8afeac82f4789623847683ac7735ea983c4c50fe2fa624304ce9d61b3314ce9ca588ed0768c130275856b66a98e88ae96f17a58c2f4f11da628304519da508b330c58cd99aaba815a5094658c648b50674852f4508b53c43c4db0a98e1434eb0f10f10b6ce9caacae60b5b5eed8af18616f2d612266573564ca97d2da162284528bd17f2e65ecb330c4e5892ca2b25d4d567421a428991e22ca54c618f12f4624928548852cce507897a214b6a7215e5d42fc589ca5681f4b131e2cc619aad986a80f44f8b12f4528ad1aa3850d05e9e2354b37240850fa688c92942c4789651865eae21a6794ce8a30a35d49c8d51b65c4ed6445ac215b30a92b410e2b4c12bc21c17a575d131254ca31c60fa659e21926985981e9c61ac7bca30e3304d50bd31210e324e318a6d8704bab12366a99651961626a9ca07f54cce9d118f354e1027cc112611a2ccad146c49da3660e31ca15db3146c4872aca0f131416a718c51b63946d0e1106868598db2f4af12c67428cce8b6a4a32cf10a31667ecd50ce8b12bce51893b45f0bf16232c65c32c8b17f28c574469c31251c2508718d7aa6498cb74432e4f8a306708628c9319629dbb1c42fe6cdc3116116608d31464385fccbb860d99ca354768cebd9666186a8495531862346aada03a5e8c48bd5f43127a4625b95b4b89da36c24a1fc76aea7283556d1da5f4e158d67)
(k 7 17 0x366788e10a108130215e15e6e58f1860ad30ccdafa54d6717f2da2e6ca9812fa1363e99d564e116d2fa345910c52da19a709b60b35f4bc8d50d7ab25a9c631e6346356b0beadab38af8d16445b4db3c52508d0a33c46a9ba1aa0a905713ebe879314529b61523b66cc2f4c3314528349b3355670d5644ed0598cb374608cd3a22ce6a97906b3ad65)
)
)
)
)
)
)
(br 139
(k 9 20 0x598ed18a2d4b28594dd322728708bc9ca13558ced28c0c36cd672ea33aac82d9cd2621e45e57d1675a55d21a26a27253c2344fa6a26567051a6aba8be8a798a2e29a97552c53cca97514f16b4d4ba8be272625632fced059cb12fa2cd351ca334869c20bf3b47294b374ad03225d4f15b59d0b3ad226a53cb689b1665e45bcb694b2f24c59d3c4e4aba594868a58bf21a594dd03b95e32252c669361674d4b293128ece851d9d22415aae90d0ad1464c4a3b3a5f9ca0c890d5b4b095d28c0d2b69612ba5f8518d989b4d4b1aea1365ec9a97552c5d4ae99a769aa2724d45a82bca79632b46ccce97e7296e1aa5f4284bd19a135574ba852c9a94e67ca303554b574ba8cfa8e4e49a97e29e5d4cd3b4c10ed1ca37428c394af32c19b17a32c6d4ca947574ed21a6282f2aeb12728a515d28e2dc9896d5d469032d0d384ba8cd14726a15d26c62a727296233a56d6536c1891622ba6a8c14d413e698b68bea387455d2da9c8c712ecf8b295d15907917e1822b4a11aa3926bccb744624b28d516d14216a65962c78434b117f1964f9929aa9e2da574468ad0973546e8588cd6ec5997930ce3)
(br 109
(k 9 20 0x2da5f4b98beb1254c324b1898aa6314304b12f44f80f85743e8a95f45e98a1820765e82844c87d32e478d22f219885594324b68ae1a60bc93629db352ca387d1c265c31535050a8e23cbcada6355313e928b98628152628b726abeaca2fa4f9534942a6cb8a9a6a5e94a0c517a9a94f0c566c34d5313e14a0a126a5a48518e0852c44392e628b90fa0bf25c5a4852f4b718916e314b68ae9622ca57450a7654c5954f0c52ea9881c56f0c2215353050d01e4c52f20da47afa644244a98b118a08f434791a65b82a4a98d2928be8be843a1a2f4b724a5f9ca33a2945f4c515d2a62946e47894b5d46e535304ed09a8a53b4494cd1ba1422c410e08a54d352be8694a2a41b4f1015d6cc488fa56ccb2a459c312bca9e21ca996e125434ae8912c4e50c10a12a4ed02ca9d91e4c4509526692e0a93946095d2da0d58fe9299a3745b4ed4fc1b4099195350b490a5b8a11c214a3ca1a2ca17d1f47894a2c4e5065aca18f5955f06532ab68e11892dcdd04ba4a6695e26a26a729251252bca781f44d50d1523b4a5304272728a510d1423754f1932bcb731ce3)
(br 117
(br 118
(k 6 12 0x3156d2ba2949a86909b32c1712f45ca6a29472b2206b27c61831e5a991182c486285a982644c34d4352645352fea98348bf4dd7502846598a19472aba13e30c6095d2ea9aa9605e97908b17a6297eb6862aba52d39)
(br 114
(k 8 15 0xbcab25d4c515e11a4c82fe5f48d6fcba96e092a96564358ac902468c31965e8428594ac87931447a7238c689620fa0b12b247aca2f45645faba1522f426a4296213214a2bc21c99594e885785f15d11a4789b2c459486aa6ac8ce96526eba96e14b2a4578b4b3630c1365eaa6928575350bd15e2a45aa961e4434ce8a52fccb0f4594c495328e4dc4943664d4b7272b286588f14a618628b716aa9ab21752a65b8b51524e4791250cb17a618ba99111eb298928c11eae9912ca2765b9622982bc52ca918ab29591650675b337ab282650d6343157d17aac96e28e4dc54d655d428cc497d031458965675691325f4b72eaae85e9812b22b25e4ceaba6453905f4b498a2dd971c20770d32dc57ab215d2a457a962b25a45b8c32fdb349469)
(br 134
(k 9 19 0x692760d25e8e107090a2a45b5732625885e96e0b1314708299714d4a98c0a7e2be2bc5095315d0aea6e4d45a4b795d36646b7e10a1e4eaaca0b57155319d584c50a998a294e12dc1350f45a88d2dc2fa5bcb89992d4674851d933a2155d31499564574b685f8bd674384aea764c42ba62aa6cf832e57c8b2fa2ca162a997d13e5ea6a0b522c54c4dd7133ab78a98bf1370b5214508c72c49717d2a6ae856434971366a997a5baea1752b29a93b27e18a2f4b70b114218466c4b9891755942855d11a62826a4295d2c4469c216268b3a1753142ba6296e344708d20c532a644cfb2634430846aba6057128c5ccb69c937e4d4b889f0b490a5c45f45bc66cca91a594a9942628d995318a7244f96a3662d4b693534454ce15641529a96d11a099152428bf2e210a2844c87a5e8469533859102d5b31465c43499751c64462a6a27c5c9655d52508515251c9893b0b513e294770774d43a2625812ba3381a6e28c55b417a2bd6d4d4276beaba5885f8612ba314c98a928c372574be8b09b72d4b4a8e3ea5a5310b68b79812c44f96a5f5355d4c1)
(k 9 17 0x594c12722dc28c5b4ac94b17edf8c79373a22fa65962322b28b793714661b3a2761753c4cb1bf2a65ba622ea0f2b225ccc0965674704ce9755f46347d4d45b8a99c22ca2dc5388319611ace8b6ae22fa2e44297513f5b459428ca585183d0ec8d0a394b182b793726c5b8b28c334d9d1ac14b1462fc6d0b79651b49934c5b8a995917eb68b78a92964dd752845c451c9aaea26a6754b1f4bd4942f2b68e104e4d35f47082f4a141eb6ab205b97a5f5475d417a698e152c17d172b9aea52c53cb691e0bf5b45e85ccbd0b113e30d6d5d4a5a629a96a0a5b6670423c5485ab82618da0ac9996cc6d2eab28624b7ae6674cf8c329e52cb2a6a2fa2b25a4a596513b0d2bea4a2fa214565352ca4591a1322141b35d499196214871b352c234a59461525f85657d7045f4b88a7aca5d4a98be97b30d352f471c478c10468459862f5392a653c37e54d732e29a97956411e9289936626a5b8428a9304565712fc09219554cfaa4a2dc3c4c133a9a8ce8c151d755b4c50624c52c4648788235932e25ecc5564604629cd5d4a586ec7110e4dd7d0b69425e46ece88c92f2628675372f22f20bd0ac594bc93b5f46398ad9854db333a70854d7f2f2b68b99814d55905fcbcab2b68f097d3845cd3528c2f26bccfb6653cc08e126a5fd4b17f2964d4302cd9355b5754955d)
)
)
)
(br 186
(k 8 18 0xae97b15266cc10873b4668549ca2f22c4cb861abe928ae9aa0b113e2d52515a3542b4af34c10e17cb11aa5b85687714232c57878c86822c7d30456b3e15a438970b51e2394ae95e58832c5b8c11e2438608f12bc3b4588be9823c59f6241cabe8dca1a575650ac92e574d51f51f55b43b46a8ad106e88508796ec354b30ed15a439869a80c74d4ad05fd3525d0d1a63c431a575351a6434e519a438bf83b48b4d4d5986a983ea608b71aa3350d05782f887324729621d12b49f15d21ab282bcad30c574d54d5310c8aa665c27c668e515d354cd878b125783b4c12f60a91425795a354c34dc3b463cad8bf95e1595fcc34d4cb82ba989a94d57b17f2f619a3b43b43f8bd95e25e0330d5f0d534d4b)
(br 165
(k 8 15 0x5fd5f2f66245ed5b1da56834d892f257c2bcac8d35ecd508505690a768618cb6f4528b50508c915260827cc92be54c3a2f09cd166c495a39a3c4e55746a9390aeafe0c907ae88b55c4bdab29a870872b3a304b894f1b52fe56c729795742b4dd19a3b57d0619ba4d42fa674579ca2be6e99633460810d7b3122f6624af17953cd559431e21d7d067d5d5fcc795b2d2594304cb8e11a6beb3a0af99b5757f2c22bab2b5e18f4d4699662b630430439452b3aaf9975e525)
(br 102
(k 7 14 0x5742a4699ca0c967c28e6990e30c9f94f05943688131eaf92e0a92cc4f9a69d8539972d615e674ae8c7b3e4356d1bf2a6594aeabe21a574e12152503f8a92ba15e618b1394708a51532d45a470827ca99a63859515f302aea4a0b127251d252fa2d56d2b45b4e08ae972394448594ae96d6340b3564b0a1a5757b34c674ac96108b1a68695d384d50d79476746988f0b8b5e6eca90a9a4a0af2a4af8989a6b2a1a3b46344697b354c1)
(br 172
(k 8 16 0x23433a358b318e344578e12b44d44d4ad0589714d4d116d3244d464aca5a82dca513b15f25c4c8852d44d45b85896a578ae8b534c2c4a98c73850d0b72a62142dcbd9535749c82145a96e32d653741969a9e236e36e68492b660bc97d574c689caca3025e50d6cc0c0b66cd9792b45a8b1704d30d32fe0869625b8ad2bc61af608d3ea7155d1375f461abe059cbdb42568f1234de87647f635351b53a26fc1bf4dcc6979574be90d2ca6989d8af16230d5f0568f12c46044b8f12ba618dcaca9ab3a7285745895e1165e4d306b16230c9704b85b046a6a0f27095e2d57f0cea1a214b28ceababc8389795ec16e2d57f26a34cbdb921e8468851a61a659425d253949c8d26a8b68c307d2fa3452509a9a25695d0c696d1acbc997354c1)
(br 179
(k 9 17 0x11634c4d49c9aa66c4d43f88b13e21a366728dd2c2b28d5336a78b295d1da09f2b45b8bd89f2f26a9a60e1ba29a8d516e34c974ec16e21498aca32c708b2aba2b49a807a56cbf9ba5a55d070a765b50d1652ba9a9aa3c4af0dd15d08b374cb06915e5681c24d4af5744b9aa6186bcbe9651f463c9c861b763256d0608c94d4bc8c489f9353056d04697d31a608c95943264d49723c2d4990b29c931a4fc5495e65a1a57418e9a95a1935b418253d6d4d4b495d35415e53cb71aa0af29e5ba1a1a6568868d215ead9ca588609390fe15c3846a9a62e21a69a96516e15c0c89892c5c936e9a95d2f25f4b2b6666d4f0bdb860a70d527c3f838a72258931951ca375a134d3b05aa724dc264b68d525cc32fc624b682bcad2720f13049c8638af18256b12116618b12a61525f4c09b7435350be9534d46e8ed2940a91962dcbf8cd8d353d895741661b45696b62431256d7d574a9a6a72825c5481544bbaa4682a90a312ae9820fe3449d9960aa574c9034d972fe64cb739433abea7232e5b434c4296e32cdd59487)
(k 9 17 0x2dc3e88512231c368ad0a392e2a44685692532470a1a19d5a49a8d9aca434e50b296925cb68b6a726a88699115a4c45acb88d55749c83047093b0bfbc657547272928a50579c234c4f9aa09d906ae93915234ce55e4196b6853d6d4945b4d51ca1e25c45c58103050d5b456afa9ab1e0ad1522d52514a10d0b55b4c10c72b431d5d4d4c967c32234c5bad243428e2b49ca4a6d56d1aa15f5a4e51930c13c41e3312c8b2633a644f15c49ca6a17f434c68a92da1894d593595d709a95a24a1b4b506497d3229a89a8658c12d56d43425cf38b33543255d72421a9d8870ad1aacf82345aa4a644529651aa39451d310e51429c9372bc51c6a8434358ee5e4bfb3e2853f0284bea6a5a99115a5941429a947434ae8568b7394c76ec434928385352ca15a2c5251aa2da4953934c22d3f1221252a4970972be4346249faca4d426abea7272812512e30ca951c9cada0d522c494aeb4615d6ad3b05e4716acb5a72af80b1304729164383556d63d3512519624a5a9c20cb0d60ad8918626a4e48b1fc35622caf96b5e43123556d276c7a7e12515a355470728851aaae8aead29d85b58f1717446aa6a69814a4b89291654992cf86cc24a4d5814ec9b9b727215b5749284f8b11aa21d3567cd36ecbf)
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
(br 135
(br 117
(k 9 19 0x4ec9882dc519b652cc515f3fa2967f4c11e718a4c4b70989522fc578c50bf18a4c48996e304c914b3224fc98b1e2a664d635945d4be87d29602c45b32c64b220b132d750b736c5382e4518bf2dc28c324bf0a713e589962c66182dd9110e2fcd316f16e6da625e85e828d730bd5b43b996304698b69bb0589752c66ed7d2dc2ca2c57d304db060a9ea598a9a85f8439ba44c628628a905f4773561e81364bb22328b54d466c4f8c89622fd3b27e6580fc98a9626a34ca9aea608594a998a1ab4ec9a9532c42144e9532e454cbd02e4d5afa9a9822de6d54b05728cdb0a518a4eca58ac817eceae6c897d4d4e14342fc5784d49d1ba4ecc3027535276564899df5bc4997a1352fac88ae85f86b4ec372cea6aac861caea6aba96e72828cb48a965c2fa63cd12ee594718ae8bd15e64af60bd16a6190d1022fe24ca999b2ee38d5d2c27082f4c521a33a4345e9cd372ac82f4c91960d630c53ab2b98ba8c106b14e19262ae65f861ccd810ace8c12fc579ab2a6b98d62e630c21b2e6d94b0689772e2394c697d27412665cc9152b685b4c91f471c539af2f42fc24c1f8e8ae634c6d97a17321ce898f3850d6453517716d32e6acb286046d97d5954b171302ac8648e11ca6bd914d54f06287d1c238d792c22fa2fa5a86997aac834c6897ac885b4dd8a51acdb4e45b40fcbd1c20d627cdb4fd2510d0788c32e6ba94b4d49f93b13509a8d60a5314bcade6d94b4e4ed)
(br 105
(br 152
(k 6 14 0x2ba6341b356c6daba3f432d6532e06598d645650db2ceaea9e729751912ba354644468214b7b222d57508d574e54d42f46d8c321a2ba7e9ba5b453c7295d15d15d4d4d519a2ba29e644b686b10e9a99244ce3)
(br 154
(k 9 22 0x16f16f3822c4649422bc5f8c38ae84c8a9162354568cb186d998742c214ae8fe5bce50c097b5643255d1592fa63d6f384264b88708c91b53545f88f6cc1627e8e521c579c61813626e5b53b4216618c91aa6242b2624ba9aa216688ba9bd324e30db9fa7342ce1856f312215752b27281d574cdb85fadebb8c09360a121c648a31aa619895d49c9da0dbb6a8698d07d5b5434deb265bce1644604c98951815d4b893915d0be8c9574e10ed0fe728db04797a354574c39ca8582e2588ed3f4634ba989354658af38d676a4564728ed0ed29c684d397b189326db8708c90e119243b663c23844395e7184397d08738c2f8c30872fa72a162f630d6f1590e51aa324708ed04d9ab5d47095a784c4ade2be6dc6d8869c63362d6e99b35d5810619da38dc91b51772de5ad592e2c99396459d0c49fa38c31e32471aee26c192768e530cc4aea4e464d7168c5bc624db1c61a35bc508c6989302043a165bc6d9ca38c70afa3256757436a6a4e30c5395650649fa1ca5e97115a705910649912b45a8d50b11aa708db1b33955953c5742fcad1aa15a21aac9671aa578b399118f2c6568d5684af82b4990ae65453c6194621c10a5196f1aa5757519b10254c66cc316331e31f018d08b18871864e4a30ee53ba6186b7ace7686195321a09f6e44d8c11662de26ca13b4859b61670692ea6a8f2384768654469da384bf0ba9da4948738d6d)
(k 8 20 0x16f085395790bd9da38561434b4835456d133b456ce89c210e72861cdd97d366ad99336c1aa2dc628ed44d790be9caacaba0b356ccb82ccc48509866d9fab284a84a88b30cc88b7062989336654c797d5b4b2840ac21aabc83c97d64417e2bd5b2fab39b62ba5f40db30c56ada584bc8b69590af63c28d7d59d251590be98959cac95e24a5655f2d422c5e895167574d517d2ba6e9c21c22b22f258a4a2644f96522e374494bc8fd2da3827355d354e303b8a316a6540c3315671b6654c89522042ce6297ab686285f5d51aab39950a93355d3b5391792b25947695d54c5e4b89610c50bc9bb355131b631237476b921793955957410e5e55d1fa5a42f4588609b6628b55f45643550d3ae3147eacaa7975)
)
)
(br 113
(br 152
(k 7 15 0x1f71a3322619fa2f21e2af99b2e2ae8a90c88cb991089604a58f15d4b2878aba5b4c30ad0ba95a608f116d2d4c9032e608ad2d464aea5b4ae9aa0af4347e83f581574b896d36d350728c915a9a95d1aa2d2574bc8d53f54f)
(br 159
(k 8 16 0x2da2ba234d51621267090b0ad2ba5c4a705dcb48b13125e4334598bf594fd354b69251950cd5b46e8d50cd594c90b48b1312868c4ada70b221aa0cc9935dcc69792d66a8f15740bd91a579aa33412a32c5695e70a1a05a8ad31a6a8b142ce55641aa4f8aeb4e2fc574f78bf1a72cdb31af19627c594b68c964c624c3b66a78c48b59653f4f785acfd12a5ecc493e189434f79c257ace015c631c242dd716d2ca5e5bf31e18f11def2bc1bb30eb695f31e0ae63d7f0b2baeb395e1da2fe5792e31e5fcbf6cc5b4b89b910256476c976ac2dab39651426bc76cbf16d2ca61cbfb562ca5659353cdb)
(br 156
(k 8 19 0x33610a4d55d16d26ab294b5fc6659117d16a5b5612b608b5b4c0b4e0b93561dc9f366172655a75ec5f43356d2cacb85657719a374768fd0db1c23b46aaba26a57489aca06ab7652cfd17d0fa7090b5845955b32e0ad4d41a23350b1b63b57d2c2c8b5e31a2eebe88717e17710e7e90b2bab09970bb8c097d3f5613123766cc6ac5c96166d6d0b161ccb966e989a8564708db0fa92836cfd1a26a8dd05a8c15646da6ab686eabae08708c117d494ae8858b11c2668644b297d334fd0a53b41663f5653759d1e919116a1c2be8db1da9a8be99113e6243c45c9da135196619891da5aada5741822d58d2da3b47e9612ba6a875c1ba4d48722ebf9532cc2d5d1595670294c11622d4ad1fa13538478aba5942da36cc898165452d653340cd2cc61aca6e9421fa36c3f4708852ca574d50a596a2546a95d3b579)
(br 195
(k 0 0 0x0)
(br 167
(k 7 14 0x2ca1ca27c768b119a2fa609fa152cb9b62f26a8c90649592fa928d538417f2cedc9b629c5c8ed1c239a2b259cc496d2ba6a8ae97d3847686a8b12e21656e5d136c710ed2b23445b47684d1ca21a688b936c574578db1fa7090e1c930215ad78a1564162608d51965ac4face0e50cb76c5b0e66acdb42c16a148b890a32c508604bb93e2fdaf32535)
(k 9 20 0x574be864aca2fa5a8ae86a4bb9b55748697d494810d1ad22ee30d7904357f565752e25f4768d18f68815fd5d0ce977495651a33422caceac21da5959157c1e35a4c09912f29297b15f575c11650ba97d56444cc8acaafb2e2ca36c2be2bd5d354769756241ca3048717d19d3021a561093142ae86097137ab29862ba7685744a9866a85e4c8aca3a6ae85957930c354ed5dcfd0db04a98636c658c09992be92aba1fa30465cc91b6b29521770c9494c4aba5f43f4b538410e45ca918257c1e22bcb8999574734ae9d963435457a1aac82d4618fd5c4be8cd9713126655d52c2f663cd49996acc68be8f1142d08279bb31a86aea2ea724c99952b21950b911a7eb023542e4688c91da3c5713722e2182c0aca1aa2c4609b91923c5596d40b95f4fd0708c92b4788728e13f46aaba37aacb821ca2ba5c8e104f95d30ccb0af1ca2d476989355a959c3443c571372624be8608afb7232478ab209e3a242c6ab425dd7517f0af5d43f5650db9aa2c46891a3042ca728e10e0b02608ad5f42b2608569c2508ac96b324304f159d9d0618c9376ba8d4a965dda315f06abdeb382966846d8a91e24face57cc30be1b6e3b2e1b61962a4c316232652cd51a23241665c8ad0c09d330ce52ee1b93946a95e0c33956b0cb3c5750fd1a2434648ed5c43541cac09952fe097116eb98113ec69cd2b414a6a8e1196868f1565911932ba30c78859cb515a3b45745a9aa3c85a8549c2264658b912e3246a86a8a91722ccaf1825f8499750d10bf8b3604c99821a13ea625672a4ad0b34948690e19710a608cb03c95e6a9b6b6a6a169092af2ae8c898f5955f3820c35d4574d524a59468cdb3f4708296598db12e439770d9b5e6182cce51e22a5910c995d1e2ac8db5b41752da568db304788e51fa17f35e4594b30d674d553)
)
)
)
)
)
(br 133
(k 9 20 0x64c19a25cb498a15e2dcd536c708354354e5564b382fe0d44b969314fd1932b26cce51460cb1665794f354db16b08f3266d96eae82a466cc992e1acc49b605990e5fc64db329e6dace17932c19625dd719d14435865b12c8865ace72aca2c612e6741496326cb38b31912ba50826ca792e057142c395e274c90e09ab5f46489b166284c10d7aea2cc2b42dcba96715e704599b615a575590528bd2baef9460b715e144db2ce5659d32c2fa6d97205bd756e4db314e51750c95741752ba658d21b6ce8aeb0e729aa2ba6882f4644d53025f4ae94639409731258ca3355750519aaac84e8bd15e588b38ba8b31d701e658a32f4528658bd12e0ee6bcb316d2ea2f4ae95e6a9b678a6a0ae9792bc314da91e6d86685097d14a65ab22d46a81422f4870ee38e4f8cb15d0d6284af17f102734794628b717a33a70ada2da17a574c55f4b0b921422f45b4d5644db3f42b26a8b68b68acaba6a9b532a294be9b6314669e29c8314cd1aa11e2bcb9865466a4a2540bd376be8a1312dc98a7e8ae9aa594db1593c42ba2b42bc5c98928ce51a22c43da564c493a15e10d5d043bae5c4bd0ce93a57475cdf97a728a136c0d515e2fe6487317a598951360bd594a106b142b9850ace2eab19b67ea6a374c3)
(br 109
(br 173
(k 7 18 0x594c48768cd8d98c110eba8574e0b36be8d50be99d322cdaca17d02b92e205656cd8f3f433627d7d1813526447298f13eb28b2aea4c59716114f1e218a7eaba0ce6a82d2284c517e304fd0e53546e8a3594304728f15d4594af62419b574b0afa18ac49c2a596d04f9951aab699d2961672ba654c514a2da6a9136240bd135e10bf3744d8af595391611d51ca32c519a35743959515d3544f8624fd5953b)
(br 213
(k 9 24 0x1a24b8831131862e46e84b892a721dc9893b2fc7f0e529e71c898b28d53826249a8c32260fe5f88994f32c9717f29e1dd1716eb783745f8b71723b8d788f26a54ca78bf2261662fd3b2146b0c10619fa0b11869a9e24b8e589a8a919a6190d3120791926456d31a5f4928c8a6a31230d651b326253d4b09a986dd85f85e98658c57aea7e8594fd37416d754fd0fd4d452d75146304ed09ab22374e50a98cb4d4728b68c315e53d253c43f46e90d0c32a69298d2ca3941862bd4b5d6211fc0fd71d352964c45941da4ba071039963f8434d4a99861973fa324b8a6a5953b13944c594bc96d53d6f0b697126a1aa4d4b286aaf232459b2272c4d49dafa2beb18bec4232a494be935272dd898aea7e8166688c316d2ea6a8ed4d4f11350b79ed4d5752b2728d6268bc97505b95364c59939139326272255912bc4b9c92ea7e8ef953326334e505b4d51ca2da30ced2fa9a8a93c44e49a96d19a2da2ca5a49899a1bb5b4b99654e45e4b2b6e2faa584c56d2e6e48a5aea7e8629653741393156d35e296ba9793b43349d93126a2264edb73944ec3f470a6a54c6cc5794f52d0d16d26a5d4a597205eafa3b53515218232c669255b46e9e23f82dc928fe4d4c994b06b0cd0fe2ca9c95e2961e49a96d53c5a53b1352962ca9dafa16e64d633f44ec5b53921a624a59c22ea494be8bd19a37419a608911462846e8bd5b4f10bc3be5e4fd2da0474d47ec0e0fd1da2c4a118a2c65f8c617f4ecb18c357c3f4494578c16dc53cbf8ed52c44d39076942494728dd3c45c8fe21864cfd04d4b2a9e4ecfd1e24b8899592e65f4b69310a793f5b5c90a79130ec5cb6e26a44c6193b3c45f4b294f52c7f65c5f4564a79894d464423ddb29e44c98ada13b2dc6a8fd12a305651352fe7bcb69135d56f6e452c52cac96132a4e57d0e52f256489aca2cab6821dbb0e117265cb2a9653c9fa4a0584cb8e53f4769862bd4b5d481)
(br 203
(k 9 18 0xd249452ccb09f94f58c8f33614b30c5d4d51462e40cb1fa4b8a31aa9a8bca76ef892a7ed382a458b124c4618c48184e55949aa9619220498b9213527661ab2df8a58a32c64ed8f03c4a5b7e5184f1dc0d232c5198a2cc294b489aaea608b91b90ce31226c58ca315c204c493157c09b4d4b493f1a753c9d9fa1a3494f125cb107bc971692fea59360b88c14d4fd2da9893f0c697d5c45f5692daa7b362b23f42cc0681e8f12c65e8598b19ef2be478c532d350b49fa3747296d4c415f5c5354ecc30af9bf5fca58412868cd52d6932a30233457c2b8a325ce514b1cac78dd5947f0e505732a2c6728e14d44d4b28375593944d4e14ec1aa7e8e50395af2f2c8aca9f96e0a91820cb4d4c34946a8dd09ab8210d17d7054b27eb489ab2a0c14d41dd654ecfd0608574d4ed27c08f66c0b35c4ba9733f4731912ea1922cc26c7366dc307292e76c394b70b927cf7b269a8ce95926a1ca57cc7aca0ae7bd7552c4d4bc8ce9c332a30cbeab25953b5bc66cd38b11352da12e61a4a2621c4d51ba19d18f14f5949d97a27c6a80acc514b3de69c9b1aa5886cc9db466492e14f5fc29e6ccc9a96b498213a26a26c97276619fa0bc9865945e4d52f43f4b112a0851325889d146629ca38443)
(br 53
(k 8 17 0x13b23c4d4be9823341535cd5d07932654d6d2fa13b2a62764d5635fc4ed872fa66c2a65bb26dd8494b68dca7217e53cbfb6ef98cd97f15e4edc30d5192c997d644fd1350578c35b4a796314a2c62bd5f12a2ba66a4a09f1669a9aa788a985f54f4d44c49ab2244c575593944d40e8b2ae48c08c14d4b386296526a5f487262e38c896726a4c4c306aa6aa78584c8b269d9fa2763467bc9d9934d4e55bc142618af1874ec26a9d9ef5bc3540b76ecbe9cb3862bd7f01f88e09ce1b361c7725730e8b8e7bc6053526253c9dade7e82bd25135354f11cc5bc5bcc49c304d49cb22b7b8e44c6fd4f68cc3c16081cafb465fdc73de4c4a79fa3949d8860608f16d4be89a8b76545b47eb42bf97358dfb)
(br 43
(k 8 17 0x17f31e3249885f8618cd1927e84196e3989f94f2765cca306691e2dc5c853cd997376ccb16c195624a9ada4d413157535312b98b697326a63ca7afa1892fa6290d585c90ed58c2cac08a7afa3824d4a99895fc24a3157d2cac7a960274ce9b3192bfaba584bc9c23c413566ca99c2b69a72c610d4d46eae6ac84ecb996332c5ba263124d41691cd4b04e9fa9c97e17e1ccb70fd1c152c9891e2ca0c93f4274d51592dd353461353f46a96552d4f0294be9c333a628728a586247376c4d8a793957498b365f9fa2e48704c59b13a634ca859c4c54b2e65f88f76cfd1aa09abb6a584332c17e4d88f28417e3996e61913043b225e4c78575890e5384b28e49914d5934ed6f)
(br 33
(k 7 14 0x3742f4618c13f4304f11ca4d85d49b18a54c0ee1a768c9b196e38594d3b461367459b53c5fcc32767e8ba8294baa6a5e8659aa78871ca797a4ec528c30af9652f4cb0bd354e525c2da508dd2fa0c51925889b043b8e29672c52d7d53c9d98230cfd0769822c4f127c34e70d3531e18921c4f98f52c1714d4b289f52d0b9c366cbf)
(br 243
(k 8 17 0x2ca54c9dafe61cbe83991716e13f5e4ef91e05ba6a5657308e5f94f76c17f23caf22653ca980fd11c5baba6dc78a6a2ca7dd3f29e4ec737cc6bcbf8bf22e1665bb8619b376578bf823b365ccbc9864fc9d94f28c1864c49fada5a4b29131735656318f2be17ebf94f52c59471d4b2621915954f2760c91912623c9cb09714f5fccaafa7e8618588c32a65e8cb1aa654f10871912b2c987f395351950d52ceae97d29605e27433a72d713246a89c8d53c45f4c12b29a87e8d50fe72b820e5272655c115d2b29a9c203b59b346595391cc59ce391364ca994f262b68d398f57d6f)
(k 9 22 0x898ae8f12faca80b37244a9fa3991335466cefaca167322e38c8b5e5fc644645c768ccd8c89671d10ee2b23249b71d930b605e8c925c3245bb2a7e8e613608f69cc9aa6355ef05f8b71cc4796730d351910635591cd575d1192c983049b1aa32d9b53c62466c6a8dc9910f27e8b3975395354c4322e382fc736bcc78b09910b731e5884b87296e6a87eaca27d934ec3940792fa7e8f15c46741790d565350d4b026443f4c0a6a1ca67461b1231eafaca3de2fcc482f5d54b09aace5fcd18f787716ea9913061b5e63d3b19b2264e44393b16c66c0b297e439173f447bb62dc314b282dc599fa9a98644c9885fc76a6aa793b1cc2e2564cea6a2d254d652eaa58d994b2e663c3747e863c598d2cd852ccd9ba1ca708c1624386c785b0e60e6379621661ccc311c70c519b937652c6a486ae61facd84e14b0eec797330e1b8d99bb0b1b5e13b6cca99393d6bf94b0c917d314728b366c1c24d8bc9b329ea582b19616da311c58cdd99d2de68e0716318654caf94b146d382383f3361b8238331351fa3854b04728c2cc395b330e1823bac61391e1871c32a666cbe8a9b0e238b7a6ad7830da377c68ccda9e4f852c9893b2c6c797e29661c9f93b14b2760fd3344286558c52ced89a96558d5f23c05b2a67e9356bc9f1632fc670c52ca574324bf8bfaca304ac96d4d44d4648c10c52fe5f96315ea78a32620c50b123c3d96526c2967e8f119a374c308f2f257a728b8594725633220bf2747e8cb30c57a6a073274388af2f244d3914f4fcb76fc7f)
)
)
)
)
)
)
)
(k 9 22 0x2621924c5670c91aa5754b04093b2c66199a17a44c52c9da1a2264fd6d0b71626684349cada56c0546e857cc48dd1a4a70f25bc1e95b574d510d07a56c6a94a2ba16cbc97d2b214637a3f57d2c21cf28d5d52c5f54f0bbada5e4ae9674fd251910bcaeed08529251aa578c50fa97d2b2355bb2269cb2a15d302bf813abe8c95746aace0e995ecd8d55b42de5cda12bec88288c90c31fc298434588fe29caf565353845c97507118a15f674d398623c11c1862397e152378c897d1524b858cbf19a4ec4594f2dc20c4e8cd2621e408f13abba6a26c5e89a98f384bf0c88c34d40762f54b3f42f4c525c5b8334acaee9f8bca76ce92613a33ab38898146294bf674e11a330d4b27653c30c9d823cc3674674e119d2dd970ce91edf8ae0b3494ef9312b20d2b282eacea9618d275594d414a44d4b1891774d4c31352ee5e834935384bf15907a5b8b28ac96ea78cb935226342564bf19a9dade0692cace82ccbca9613a28c1d8b3674574aca76618ac99d3765d4c496e2bc531f52b25745653b15d4d417e28c770de24c44c7b2f44c8644cd2b2624b29752dc17e5655d1fa1312fcb385696313a51a6a618fe004352c9730c708f212e59d4f19a44c9d8b765c17e59d351322dc44cdd8b74ec7f6cc0aeaee5942babb9aa7e8c5312a5823c579775f4929c24ed5b39414629cbd14b4942745698644c668a5828c4b87915b17ab598aae830cb1aea19d2c6bab1a04e4e85cc9337e5bd5d0538c305e94e24c2b8d251ada0498a728c5897a0bb8c3644a32b24eb920b32c42b8796cc3443d4d4d50690f60f69a8ae851a6a4ecc303c8ba95d28d3515e56cd53940f21dc508a917a628e5374f1)
)
)
)
)
)
(br 139
(br 113
(br 99
(k 7 14 0x8685096a44c2dc649ba12632ced0868ed50ccd10d1531ab0ed54d7728e1ca61aea0c8aee5ed3534651c5a5435642b450ccb192668d19ab36d5f0a18d58d31da568589962f84349a88e18634850daf0be79893086a864e4cb27c77c7f67c374c896d1421923845c8e50e096a2e56d15d12eada6a0c92b4528569ca2d531070a1a3b472a8e5f81966d9594d42dce51135943223c5712c257444cc8acae88b695d5e41429a95d3254f)
(br 105
(k 8 18 0x354b299117706a8b695aaf97536663c3f9038a936e604bf64409f2c424cdd84b2ba5f95a3059f0b71932b4728cf8bf16ab6ab20d50e51c22dc870e65f89f59c29c5b89f0b713e3c5670ed1c235432c728b721cbf0a116a4355953d351913425b40d53356d61cba832abb97527daf0668658cd3b46a8b127d9f31e16a12e868ed16e3f859cac96d4342c41e2b3ae25dc59cbbab29a85bacaa7a860afb2235ea1aee1fcd98264659750c9354ae93ecfaa61912b2bb86ea261912c259967161322439792265f85b8fe1422a661d433665e55f4e428635466ada19f5b467c5faf22f6afaba39547)
(k 9 21 0x182354a994f1960c313e5aa6a0c11963554f50c196cf88f2f244c2ca5b4a90e52dd3929e2ee0618b309c43aeabf865b1e53c3446a8c367c2d45fd0d166ac8618cd97f53cdb4d4304ba9591e219f564b51aa10e53ccd179395436ac1da5f830c4397e9a810caf8d196e5fa8e0874d4a393e10ea186f5712ca574bea9ee18898a18389795946696d2fa3b4ae8649e73227253553c2b45a8f11da32c6a8cd27c2a4a784f8e550c06b324798d527d3567c2865b49aa9e5dc2fb1ec9822665a1a16629c434a788f13e1963b85690a649652d45c816a284ad1e6648b91967685a90d2ba594dd0c309a90adb9932726a8374648d52f60bf9da324ad8ad21d352fc61851d0d2ba3546194323c0c92fc6585aab29a94353cc103cd6d2f6366afa8e0648d567cb293e23cd98c350c21cafa7216550d4f3342be898bc8cb11e6188729e17b234355351522ba2b4cb29e2be2cabca725f9ca45844d5f09a96519a26a76982a78a7857d1329e4d4438798be4b99624c19aa78a38588cd1daa785f25c31e898608cb53cb529c6ccb30568b51923954f159366af8d52dc5b05f18620c44c598c331e17c9700794367ce782ea18ccd21cbc9164f832c6a91319a5388709a8a9304688cb1aa4b86a8cd27c3946a96ea78ce17f1864785f22621c3b430c6a8c910e0b16ccc14d4384768d551cbf0c91861e6668d51222d49f09a95d32444cc116d334182355352fd4f0b68db2ea36627d434344e4ed06d9771861aa4f8ee175350be0c119539e24cb54d43b5472fc1929a9651e21425a8cd1da3554f0c88c8b4621abf9c34d45fcd1a8e30e564d98c32eea1abe4b8e61da19a16a334bf0bf1665095a0c32a4729323660c94d59f22653c6198213e7987685b16617713e9a9922dc26a57cc136c61811a9a8cf97750c5dca7aca54cc10b51e62dc608cf93154cc94341e65946da865b44e4609da6680acb72862d4568b919a16ce525c7f)
)
)
(br 121
(br 154
(k 9 21 0x31c59831ced1e210e629b616b5bcd99a634434c6dba20bf31c0b65686ac93132629a61672fc59834c53cc7146508dc95d1e4b898a3f4529b60604d09b634d75284c10c716614e2bcc513a294f105197f32a604a1322708c88f134469026cbf0cd9462fc63a9e17ecf85c95e6d8f10c794f33e7f56d17d29e67c63aba7085f99110e5f4cf8970bf31cd11ec71cbf89b29e28418e67d710cf97e2ccc8ada6885d4578f11a23087714616f59c152768c516a438a30a2e89a64f8518b88c52fc5b97d0c485f85eb896d1d30cf9af15ecd9c3296b7851b5679c52cb39917448702bc35ade79d6716cd3035e3c895322cd843ada699924680ce5794f1925ad6717f312192b38b997ecf87858914e6d4c997b52c14e63c2195e53ccf859d392ba272cf97e166322649b6b6815ed7ab628cbf98f0af6accf8b396d5bd753543de63d4f33a30e2de79cc50a72de60ace05a98d2bca7ace6a84c4d55d41665bc3989b29e6a8a96446ac59cba89b31479c598af2e4c881c5b93222ccd536c6a45a9bd33a2da33663d4f59c6a4a7b2268aca0c88f11a4d10bf8d13145aaca38559)
(k 9 20 0x19f17e2cc8d754ca83526fc66b5ec39932de2fcbd8789955fd470a715e6557711339ab287899f04f8bf5e4649a61792eeb49c25ed4b0c51792b6714b4b125954f2d64c45d4eb9671b6152335bf35e67c5e49f2fe0c918a67cbf2de29c18aae83795d594d352c3222a5650a52ca0b957464d6516a69a96a785a86b2de52c4a99107f16f18e67c4d98a6da720c7aeab699d075574528b694b2c22f20bf67c4d98a6db12235470e6aba594c88578c717e5fc2d4b4aea7254706686f13ecc89550ca7827c598a75754b354179284bf87d67c0b6b2a5087d67c574be96f59d3917731e59c378db50ca794b384fd05a859d993153929e51cb886d8cb1924c4a19a105c8c71e2324a90b229eb898a18a50c4e8c904398a3c4a7ace44cb509f17e13e228c726253cd55b414214b3846d8d35f451cc92fc14f52c9c9a62cc6593e31c296598971a614e2cc4b8c73c453cc935472417e8999f51cb39316555d1af2c263cb7863d6d15d354b896151c5fd435d4ed05dd5d3141bf31e344a7356698c795b1bc5845a97519a36c7f17731e54b665941612caea89f1651a4c39a61ff5dccf9aa7e85e45187f2fc2fa595bf126334af2b65bd7b0bbaba5846a9c21b6334b394b034caf24daf0acb562d2325bf67c386356c69c12bc37b1e07f6acdfafea1834462ada35459cc4aca1c12d2665772e2604584c796918f5dccdafa31e31ea1acaa5a9e18231c668df99f192698ed1b62ee634b2a9e988628b488998a7085a97d3442ba3f8af05195eba8d116a294b105fb2a0af574a596131452cbf96f3448d0cf98e26c6d8624b999f1dc312ba96f2e6585af38e2f6538cfb660de704b68a363caf2fe1c911a4b95d2962ba5b4cd2fcd551d0d)
)
(br 137
(k 7 16 0x2c4c51523853939457cd5574868b3aca3b43b53129e1c237e1e214e6a8e11cabc961574c88574d59da5a472aea1aab28628d506d4c48db1da6aaf22deb0aba5f42da5844f9daba8769caa386083547094e1fd5d2caa782f26bcbb9952c259cb59aa1892eebc8bf3955d09717b5e5654e41aa2fd6d4c4d3)
(br 101
(k 9 18 0x53c31e2ee4997e2ee63d5f1d11aaa7bce2ee14653ba609f52ca999514616a4d4bf09f335bf1c70cd0bf69c639755dc0ba31cbaaee6249f0bcaee31d536ac2ce9a9532721714d4bea961395dccf94b29e66ade7685b4578ae82bab2bb85187715e58a6a1772da8695d2de52c9a9aa7081225e8c70c7674578438c73845bade1351a4af8c716e2ca5e9260cf88917a2d4bf15d53ca99260f2334438c75bced3667281aaa797d33630caf9fa0d51023858f0bf66cb995e12e72c26c70caf11ecd89ab460e11ca2b25b5353de142cf95ec9872a620af2fa2fe7b466cd795ec9852b469aa9e10e336a799f04797a2a4a79ca3b41ba7295ea5ade09734629e2bca710c66c66c33ade67d4b7ec4d4528cd98f0a1902c99c31ef32638664d3529eb79fa136728c16fc21c3729a87eaca5b54f11e30c654b68d52ca322654b6a6a0eecf9310e552c3954f2bc2bca7886d58db9cf15e5bc23c5f4ba9b92bdab0bf2de0e1394af52c644bf82ba728d51714d4b292ea5a9e0e54d5310af29633ab60e11ca2b25c54f13629e624cd8572b64389d3769a8e899f3de0d52bca74e4a198e03b49731ea78724e5a9e4787295ead866c61a6a0d553c379893b4a728cdb)
(br 99
(k 8 17 0x7894e53c4f8c88b510d26a5749c9bb3946a8509e226a3c4a7166588c88498a74d4314bc99151c4d472a725f84c8ad0ad1322dce521a07f1665b9c2ac8538b785ea8e54c26cbba867689a94312651c6acbf395751651c13563b453c478af1ca382654b994e15d6fcad97e1f42be2bcc33122c43565e99d594a13f45185d4b7965124b68b28c564cd508f14f18620cb9ade26cb74d43463544d8d59a3326b791e1a63847e86a8e523c2995e1a60d52ea5a4fd2bc2ea5ccfd26c5194e67c10e57c588508a52bc5e59f3f46a97ea383f4afa8e53ccfa86034c398af1427e8c12fc6ccd199b23c0a158cbf11e2f25794e2f22841425f8fe28c576fc3225b48f173426744c52f267d6f4e4db)
(br 97
(k 9 19 0x2f96e1ab574519651aa2ce0f2c8a724c433eb18874d42f6aea8e5f850c7f0d61aa57450c9c9fabc85747e8ae70c710b721caf13108759c272aeaf2b7826a624d513250c5b92e17e69823c4b8bd5fca315e17f0af5bcad8862de1ca354bf12a314508ad8970d65bc5099f4d5ab0bf12a3541fcaf8bf0b996f1dcca95e9a8e658c1ca2f46a8952fc59d6f0a12bc324324b1ace9a9a60c514214257b8615e15e10ca16ac5e45783c94239818a438c95b4bc9a6a38bc9b319d142c38ba9651c11ca1dcd39676056f35e0a12be4b97d1bf35eb397e167574beb3e14e1aa5f9a6a58538d350cfd36c34c34cb72862b40a513a3944a8a14e4af2860439914e4b096d28e50de71612ca09f1fc498a110e9c94314edd8b68a12cab19a67e9ba1fa03255d3f53528e11e7294b2bca18508772dc2fe9a99f192518b69390be9ca354b7ace12a5082bce51aaa582fcad17a3f416e2bdbf3a629cb78d559d350578b75b54334ce105988713229c7f15e58ca18a30b387523c579aa1820a715a5786093e6a9a6334314dd09729650c6e81bf4e46a93112e4d567574d3394f1)
(br 95
(k 9 17 0xb90b49355f4228771ab59459c649621656acb395226a4e9fa1893f5391c2062b124d4c11aa0c48b11aa3db3e1cc5954b18f53c71c9a9672fe63c704bc8b299b5f42853553d5b15f38e0a15b4be979296cfa8e16516926d4b386539fa0e18e394b6acfd5f4b38b70b716235547394970b39aa2ba6fccf8b2a721ca294b2afa284b38594c0b7e73c76d7333e9a94f3f433e1ab1fc53a7253c5f5353f4e12bc384728356bb9ca354bd82bdbf1ca35453ace1aab0aba1ca2bcbbaea0bb8d51a44a9ca3046d8af5940b95e4b39ca2c25a83b46d88d162628b39592d43b4d55b45ec5acbdace584bc9775741ab1acbd2c63541a4dd06a95e5dcb19ca305654e43b46d8e11ca072977302ddb4e1cd5d03f9b63956553c21c5e859aee15e58828445967336f3880c51926e986449cada27dbf3b40975b4ae9da6a858cbe9fa3b42b835563336539b60ae05f56328c458af1b62ddbf10e3663b5d359c1da5698a72a6a2ba5945745b8d51b7302574ed1b69aa6219a374549811792f6654cd9615742c25b4c55f45e40ad6244f8d55b4b09daba8df8b72fa644e551cd3)
(br 91
(k 7 13 0xb29352ba5f45f4aeb76334b186845b2fa1c4d982f95919a579632b4594869a237210e5c8af1631464d8699bf2de2bc5bce193629cb184d97114ea786a975376a39fa6d815eb295d29e58cd31360b32c66986a8d351ca79fa6e816d3229aabe5bc26a5095e588b7947354a989a9470d31ca3158936ce1)
(br 89
(k 8 14 0x14b0992de13e6084f8b7aea28e29cb7aba6a8b399a14b354dd3c40be539a70ae27c2da9a94b16d334b3ade76852c4d46a94e6aca395e26a10d26a4a8b394b3547e95eb79c214a594ba94327251c539631950b69aa9a98f06ab1e15d1dccaa6a3569c9fa31e624e12bc01dcfd4d473dab1ac17a3567e9954d470ab651caf6bc1fc03b91e6a9e23f4c092e29c2c64b86b4e4a19475fc296478608fd1aa5787e8354af14e70cd39ab4d4988438af52ddb5bcdb)
(br 87
(k 8 18 0x2de4d8704b4b7226ccd0e08ca04cc89691912fa17551d6926cbd0b13042c417351cd526a6549b11e648be8b48beb2a594cd06934c588c92843366ccbd05717a17a9c86444e486936314b109711ab38953f42f40eaa19364c81146b126234ad04c8ad15c289ab0ad0b15e4388b95bc0d6aea8e6a8b29352ba5f41aca396f26c2c4574b9254db34ce510d3442ba2b4bd0a38c11aa53c9c9b6324fd1266e8ca8e517a344649890a18d139450cbe8a11ca5a8348451629a84d50d12a28428614d77334ad0a5ade286a385a88699a539aa699c202f9392f4ae94611a29c2545882b5793765eaba6a84d8a71620a7136b683245e8c48ea4daba6a9b613134ccd04397a57456853c56aba6a83549a97a5f4669b672812add8c519a3055d374f1)
(k 9 18 0x5e89d152384588cd0f2314274c93f4788b90ae943272182588d54d46685d4b2afa175102348c78bcacabe97a11e668a7871286588c90f231235467ca1a9e29e1143788321cc50be8b2b1e77cc3a965fce18b29753820bd7ac6a8c12fa9a8f78b11aa33452c8f4e56f08f2fe71ccfa8e4d9fa1424e411e53cfd3141eccd026d3518a479820be9750d239658d35304a16246a9da0479fa4e4a19472f41fa5889913a2fa594a9314e525c087152274bd18a324fd1654e41652d24d5b919a324fd1890d66c4d51020b28c51621e4668c91fc2ca26a5956f52d4f2fe7e8f126c35476ac64b94e0bf93529d9b1aa28e4789c9ab76c1365395b71c1aa6253558c1623548f0594c491e9aac609b5b4a594776ce3b7e1da354c79652da26a5b46284d4c6a8656cb28fe478870d51c25b5ab09ab7e354b294ea78bf9ab29ecf94613628c4c84d867d7929e59d5d3546685bca78c526c4985954b1352c4b914b2c626a2ce53d5d2c4ad050c7f126a79461592ba588a194f314448ae9724c818cef99d19a29e5e8b95bc57547354e509b2ee59c1ac26c772ce3f8c4874d5d322bb8d553c0d1adefba961d352c6f38eaf84d49894f2be56829628cad5dca997a2f9da2ca314588628d60ee53c0c1594628d553c5487e06953c7f5bca39b61da36c708bb98d2da4d4d52ca05a8c5234a99da31e6e4b29b61922cab48f12c4708fe1c23b41aa2d4569da38478a9e2f80b51aab39fb3227689a9623845f4db53c6f0dd9912ea4d4ed1ba3845d4c89bb5ec26a3b49b2c6624b2b1e10e54c468768b11c2bb94768d5f1f719166c644d3aa61c23b4ca9651535d57714b16d1169a96553d6f29c19f2ce53d5d2da6a8cd16d28654c6bd470871921920975e4b098a4d55d15d2721e57d2eaa5824c950c91e43ae1844692a1e54f19f0be2de5390eb385b4b518a2ea608d533415c3f94728ced02642e895314ca9da2966ecd52b2334dd27cd3)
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
(br 155
(br 133
(k 9 21 0x67d5f0cf93e1dc354334638d3186322564d5674322354cd05aafe6ad592cc2baac8b4aea31e6aaf257a4a0599822ea574d514257a6a0c511a5897d15a1626cc34caf31c4e49904e4c72c4b38cd2ea5e8598d51322c41aa2bd6906915ebe86997a264c7574574ac8ce96209b24a1366a8438b52f56f0698b321c5195e63a6a0cd2ba2b8688a321c5ed5f0ad2ba2de16f5f4b4aba3484b8b52f45785ecae99f23d5f31cc30568d51622d25f55d0c31aa2c5352bce339412a2c4c71aa26c67cc505889531c5e96608b0decf8b327eb3831c599ca3545a4b095d1aa66857d7d0beaba2849a8ae8a15a4b11aacf85a4334ae9aa27c63cd7962578675352ba1ac5757967d750ba99a4fd6738cfd0ca9d5187166698e35a40cd34c5ccc715aac86f4af5845acaf8e308f19263aba928698332344518da574c715aac85eb2259c71afa2f20ce9a657ab22d22cc63aba72832a509c634c2be2bcbc8d538c4d838caf126334479a6cf8beb2210e2fad09b759cfd3840bd007eb7b7e1bc49a2607e66cca98d564c70ac9d731cb30b31264fd6757406f2be63aba63431cb48a72f57505bc5795f574c730cd5044c579aaae8b515a34cd105a59d2b6639673347182f4438b104c8ad15e5987b1361626fca30569a626c3d97a63817a2b56f15e57cc730c2b4e3574e53c41fa2265644589b354354c50bd394312635672b2604b8a7e15a3149f0d5352afaba6e84d81dcb308f26d6f3662bc2bca79a60d332e5ccbdade5fcc30af1a653c14f5acbfab22feb3a6a2feba8a51592ea2b4b50ae95e53cba9aa0ac95ed782dafe53d2538c3946a9350e31aab3834d6f2feba8cd3f42de38cbf94f2e63545fcb79a11aab38c519a44d5d374b7)
(br 121
(k 9 21 0x15d1910b598aaea1a17d34cb38d11c69a86545ab021263f476ace26ac88812ea2ea5747e9320b7a1ab49792c2095784b485acd594662aba7081690b3a76be91a10a7098aae9a238d891ab0e11bf2fa629ab1421aceb0fe0c097f2faae879c574345a9c217d314598d5a1a688cd28d9b00ee869a638475aba1a6ba9620b398f24cb7a1a29e4e4772ea018d696255d2ea2ea0d656d5d4d4a31894fcd506917d312708a79ab17e56cb79aa17e56c518628a526a2646919f29e0950f1575895bc2fd35355bf05f85f9aa5bc3f75c5898e0aeb1233e7e97519d2fa9aade16b59cc88cfaea698759d34fc081d89314aca1a3f42fcc89594d4312b7aea3498e10d5f4ba81fc08a698e1132344bf31466aba5890e1a619b1622f8d21bc6a93f1351a65d47e8e31aa2ba34c6a98f2ea17569cc79fa1429ab4617f4d50f99f19563df717d17d2b638c50a6aed97e4b876d351c63343046a9fa15b71cc789aa761a30d23f4571a324c21b3e33ed59a60e69f82fa628b321a9a86293935431ead9ab34c669460d32eab48791e23b46687f054847184b49c613514633e34cbf322a792607617c29e4d4fd38ca110d3d61fccb8a944cc727c1aa89828d5909f44d4f06989f5642ce44cc51892ce25c699aaae86ccd3152c68ae9da18f16f384528d14357d064a1a0b7a7638c50b36354b997f56437e51863cd318ed98872e6b3a6a10a2546a93517f10eb39fa1893ad752fca70b518a16f31a645892fa44c0cd714eaafa674caab28685bd3b05198a3340b1624c53851309f5655d0e319aba8698c52ea17d574c89756241a662471ace469bf4d4b7)
(br 137
(k 7 17 0x17aaf85713e61caf3540ae57cd53845ec7088509f05acac92a1dcb71892d66bcbfabe27caf17e6a97538c57c2c45782b56f1396fcc31c22d6654bd82b56f3de2deaf95e6a82f6b7986639a6728598a11c6304628d53b418e17e5e98a394608469da75aba03855d3548d06a885394b110e27c354ed17a374314c115e3ac15f384eb2dc2c46a89f31d0d)
(br 105
(k 8 13 0xac8c323c5bcb119726a434bd8af9a12ea62461ade1fa4348f2dc3122c4b753c2ba2f4649fa2dc29cb79862eac495e10e15c9c8644cf8ae322c49c2204644ba9322dc284b10c899f1ac4a8359625e83747694e67c24a1ba5bb4667d6f30cbf0af2fa1592cc2c95349415a54d5d4d417e335692c25642dc565791662762dc27c5b95eb3aba16967c2bd673f49a8578cd2baba9aa2ea31c5a8d519a6485749a85c53519f2eaaeb1229e4f8ae9aa4e4bf3b4e3)
(k 9 19 0x1ca1a2385250e14340c92fc5b8c74953503247096e28c6098a57c15caf8e139407a2bc8d02bd6f675c12a615d16ebf81bf574c52fc4794e17ed589c95ed982dd6f29ecba4a0bd12a648192ce95d5bcb185aae247833aca8bd39ab998a9a8d981ec5084692a5f9c22bca984a95d2a62f4468c72dd0d56426a24a70b361c2a9818e628714d98c7574c91c27e8c12c457c9a8b116f26a2de9295e6189a8e521a494a305e8c337457cc90564b8b360aedf98939668cc793603947b2c461ae64ece5abeb78ae9cf2be3242c4c4aded597ecf8ce95d0ce8c35bc5b97a3b43f46384d4509693f4b1023c2f9267e8bd54c618a98c33b4c95d40548e52fd7d0548b54d5752ba7e867d352c25684d45281a59f5d4bf3046e82c25757d2ea7e99a0bf13e928af85f9352849d89314e568c130c2fcb105c4bf050b4e564604c72b53503059f18631cad5d4528b519a3742f2568cd07731d2532431c17e5646698e928dd0c73b41892fc929faae8851252b29a8ad38416b3f55d24a0cfaf26cc8b57c708ba84b8c1575351254fcd51251aa4d411a575251ca15d57cd514f18d2e2638eb4d5591351fa1926393f59c16a648e51fa355752dc15d1522cd3506b2dc9c95f3945fc4698215a5a85b95f374394cd0b70ac95d6ccb5af217e5985f95f5ed250e50334b39753f4ad93e2d6624ba96e5643666ed7f2d65ecbaabeae85645748d57c564b749431abf8cd8855d4c495d4d4d50429891861865b84a8b33555d0f788731e598b149415a3555d4d4e12bce3)
)
)
)
)
(br 159
(br 133
(k 8 15 0x584b397900f4b1136cf8cd179564624da97959cf10c12ce36cb705b9621710a12d26398a6d82d2734c731471aba18931e6d9aa16a0d56555d384fd0638cb3145a8d50c496736cac8cb1953125dc09b314db1463356d19f0fb96b61cd51c709a74ccf98ab398eae9ba1b630415e322668c39711bd2f4c70dc942194c1192314db03259506cc6132a314a13225b94f36d670c88650f2324db354fd0ae86244095d22c65ace6386ccc9b762c629c4d98e6d8c4b2215217cbb84a96a1b612c3b9810be5dc6695d31ce3375651650f225ca799314626c5e56305e95925cce86d9ba1aa2f4cd27233e5642b4788d9ad2b3aba638bb8b12ce36c3f8bb99f31ce316916a32636e3fb1a39a644cd0c8b1228cdd0cdace53cbfaba066b224b8639893742f45b9771ba5fd5d674cb15d1963266d88d16a2ba6395e18e18e17ca7ace0c725c54b222bc36c2dc4696959d5d3f4e5)
(br 121
(k 9 17 0x35651c3985b55917e36cb396b31cc5136059cb32f25fad27082847197e16936c5a84e46696a6746297e18a2fcd50c529e39ae8863992058aee69cc49aabcabacf815d65452b122c4a12dc2ba2f66a9c61951aac4b2eb38708c919a355910598c11b6334e31923545f82d2da8a933266831cdb64c2eeccb6e19a36c6b312c8aca7e81e97916a3044e83244e9262baa394615d51ceb0d5ae65b417ef59975e43356906698a1aa584e156450c34ea799f65c2c4b283f29e71ace0d564c548e1644c70cd0cd67cac8628b697e564c89c23f82a46086715d152324c7344294638669670cd31cc538487067ccd2b2bb9653123446accb9473540d232270ccd0e659cfd1361770e67e8cfa133461ccd9ada718d1854a8e24cd12fc970c88b53447587f1c616d1fa498eb1c65f93e16a5941665ed7718e27c5899a079314a1819624d9f2ce7e97b1470de63c9b18a5f9aa03a574654ac96d284648366625955a4ac83484f57410a334c51aab697e7082b8931967595e2ca159594bb99236e21cb48c91952d41acc50ad14a2145aab2724d118d2fe59c5a99a17e5dc588a5384384eb0bb9d13125e4acb2a214b68688eb595912dd0d0e999d1893146a866cc9574bf0ce8c50ca942b697e6d8b68e3078b125c4c759c3546383546297eb6961434ed)
(k 9 16 0x5098a434708e51922ba272574dd16234477c479921dc2ee6241daba18a2d4609255b4bca8e5f8181434bc9c24e4bf16209c97e92ada17e31d6514316d33a3c5251c93f458992c8816e17e648d6204dd0384b76ccafaba2ee5956d05f8c7196675810b15750d5645a47e8ad1912d22c26695965410257cb521ab68c497716719a42aba0a39622045b867caf9915dcbf5b432abbac25752505b8ad1524a82b4c7294574c10548eb2fc18e2e4758a51c25fb3e92827cbbb2a494b296a0c895d33e25d255dc7dcaeaca02b9c929e67c308f69298e668bb95d2da0b39592dc60bc231c6695d594dd32415d15a16d0d2bc598e516a1ca2bc2baacad22da304b5086982649621ca59c5a44689315d2d23745746eab22d8574b3c0e27c318e22c4af254166324970db8612724182ca4a8b164c9c8b657b221912c2af95910a0b4961434e133431ac78c496632a585793927e8644fd17757c57ccd59411a66866982b685b9651fa5b460a722ce19f5dc22cac96d57caf03192a728384b339a324af99a07324cc1574bf3541fc5b4c716d0d52be3949c8e69a12be21a6aada5fb3e16b2fc3954f2e24ed673b4e31811e22ca2946292529c2b87eb561ab57492a8e2ca31c3c8b90a131429cbd03f457594e502baca27cdd2dc2dc928a118a2f2314cd83795f1732dc2dc876ac6b0ae1795746ad6d51cbf04ba4a64c1910fe2bce5182b29fa5b43f47097f3567355d14203aaca2946a8e653c1aa389652bc729ba2ba3f4b88cd1da322595251251435b42bc634810aa575656ec3f42bce51dabc8c931c18f2be57b862ca9d8575db2fe57c730594a90494b2a9e7e8ed25d8f06e31c5b95f6acbf38cdb)
)
)
(br 133
(k 0 0 0x0)
(br 163
(br 121
(k 9 19 0x7896967cc5159384af0be0ba16d28c9b0518922c46398a1462b252c3396631ce10bca766997b2fc6fc5086a8a52865d45f05dd951aa708ac8d5314384a92bc15232ab79c23f808d0ba7155d1b516231c1eafa708be9a21733aca59b6628294e11b62e4688708d11b6564c56540935b4ca9a25a82c4c513638c75aea17b136ae8d597b5bc5d54b16f18a638b78399364b9aa5fa1a07f14219550cd98d56bd0d32e0428b55b46457b2ea1c225cd5434bf3345d46a84482e4b16bc4a9733ee29caf0d510e378708fe2de354cd0ba9952bc6a9b61425f45a42f25a8650cd3142d26095b19a6aada2d25b46297f1aa1aabc86a9a310a64aba16abeb3e21a2a4b88c49771aaaea9632a224bf96f2e619f2f25ec62458b1e718b98c936c126ce9aaed86f5d4bf3f457458416a644990a936c6d46698ab6836c5b5f5284649772fa3c252ccf8cf977324c5574324bf8bc96d31e2da5857776c37aea16f19ab685ecc9312ae9aa5f9da0ae9592c5af083083166d7ade1d65ec5185e464aea7e97e0869c2345950b497d305751752d42fc2fd753158918912e324718fd234b7)
(br 137
(k 7 13 0x3d9d627c5dc08ab695d31413e6996a7688694a2c46481366d8e3434c715d18e3140c75dcc385e8bf5e4b0aba15d0f2768f117a2bd6d34c3343942bc7696d1c55f1c213e699c66a83887090a2ea3948690e29c4b8af02a4b51aa3156d0604d08816fcb7966ae9a631cad075a1a1d65ccaf2da06d858831aee70a1a758d3075a1a354e32fcb7)
(br 109
(k 8 15 0xba9ab1ca1731a63c4618ee17336a5d4fd29c9295e0dd26c3040ea324fd20c6e9422de494a715e4f8d585889d5cc4356d02848919233e5eaba21a1362dcc558498867cb15e45d4be9695cc1da2dcc52e607930c588b75d4e48ae8ca5c56d3f41ab2e6c496d13b10a5898a0418870f4b48b976d7530432ab098133a5e4b897307e979574b898f704302cd9731822e6b8ada9297e1a302b30c398929db2bcfd03c90a4942bcd506ab7e68c735b406aadad193b25cddabe24a2946e9c22dc2fa2846e94376c5b9250c9b2e49450cc98e50b14946191ecf8d78a198913ec995b07291e29d9b2bc15ee196d34630c39abe33657cbf31ce3)
(br 105
(k 7 16 0xc6df91e46893162928dd1791a1166ae8ae9792c263d252da33e56cb693e6a97e0cf979574b08ba8d55b4bf3b4648768438a11da5e85798a1863b4e50b798632a4fa4a0bd1ca3152556429c4f9822c40d63848d13e18f2f49902f4babfa43862b1e5c4574928bb96f31e6cc92a960bd63cb7aea5ed7906197a27c768e1392b09fa2da51852cc5179146ba9825f9d62de15e718a30b69aa5d421cb08bdaf27597e3340e53ad25644b7)
(br 91
(k 7 13 0x5fcc8b465dced8928ae8dd15d3955909f192ba98e15d5dcb99890aeb5e5ccc9ab2095324254bd96d5642ea50989136efade0dd30d5f0648dd2544d93e0508be7e90d2c457cd98ce979574bd821a574c56756d0bdb32d398116d6844947290d6541fa648e517a435752fc2de27c2da648e12fd250588bf2da57ce1434394dd644eb)
(k 9 22 0x3f43f4cd2be14b57c17cfd35429c1cc2f9fa58839471010d7910e52d9f2fe7e86a88f10e2cd2530c1e73348d1526482c2a5b1e08957421cbcada81c1321dc4b35464841a073843942d472b463555f67c3986a95f1521aa4c8b10c6152648e10e524a2c4574b68cd384876cc262334fd11e2c44c8729aa1ca0588b51525c5793a2cf9fa1666a97b1dc16d0d6d1abe66cbd9261753f4a130c8b0498c350cc480e24391e17c2daa1986cf8cb85e48b13e334e1b3e7e81795d4fd2ba5f40732f63b91e2a4a1a4a61abe2ba1b32f661abe27c669da2da2b43f4af8ba96d1ca349da5f8f18bf0ee68408b126294bf67cfd0574b13829298957ce131c3f4334cd9893840ad574c49ca3740be95a65466bb629c5f42fa568cd235bf0cf88f2b4c316a928dd3842344942b86cd2530c49b3e5d4fd0fd10d161494e12943f4992fc4f89295d0aca4a2d4e1172264334548ac9692ba7098e5883c441a4a374c116d15d32a6245756d234214a595d3847e9aa5781dc719da39415927c57992286618e14945b4ae8c502f89f1622bce317a0588ea294b49422e4c95d4fd062aba2f263c574574ba98f66cbbaf65e85e8be95d152bd8a130c2ee336469713244f8628b530d6d15d0a51421cc538835dc4a8693845c4314ed12518f3ea2be769715b4cab664c430c459eb0c96cce5afe2fa3b4bc95d0574c36cd7f36edd8b486255d3023b56d66c16a2945c98617a574e52d217a5c476992ba8618e11920c5312bb8c91bf5ec18acd98933ebfaba2ea5f44299d19d604d9ac24c54b3f40fd2843f4b898a25476931324868be90d2964c4dd264392384ae8c92e26757b2da5185a8a504698a6e81149d14a374769922c4c12fceb)
)
)
)
)
)
(k 9 17 0x64a6a434728e12fa6259f15d1ca3145e90d0e132e2c4729ab50d591ab0cfb5e29cc890d376324b1a6a5f8c68648d5594c886a8668d52ee5656d0d11aa564669915954313118a2842e42545a89f34c7088695d0ed21a2b571745670b3afa2849d0d53242e4688c91e21722b4a18d519b3256d2cac88604c88d570434c708d528d594d4f306e8e55945955d09f0c99ab18a305d1192b782fcfd24a2b84f877086afa644fd172538b78cd99f56c5746fd652e22ce6fc53b6656dd116733e6446250994256c9d1651aa649e69a869876d350a919ab28d365c5a47293524a05c93e2dd97594b69d626a5b46a84c5915956f50cdb1253123121da7887690d5b40f6b388f574ac8769ab27d352622b22dc79aee0c11ba6acdb594076952c89cd3021da78a6a35639492ab20e559ce68a12eeae9610fd0e51726dacae889a97d24a7443f45a8e52d2b389a9251ca1ca5add167c6acb48b51baac8e22ba594c8872a86565791712ee64416a49466bc6b695d159594b08b68dd19a5099271913)
)
)
)
)
)
)
)
)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2.result
