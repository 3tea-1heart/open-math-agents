import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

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
    ClosedState 279 (0x30001100000020000000000000000000000000, 0x8000049c00e04000000000000000000000000000000) ∧
    ClosedState 279 (0x2030001100000000000000000000000000000000, 0x8000049c00e04000020000000000000000000000000) :=
⟨(br 123
(br 165
(br 105
(k 8 17 0x559fa4f45690d1750bd16a4347e95650d770870558b7912374bd5dc459aa2a63f46a92659c5f94f02b49a92e50825ca10be0ee2853527a5e8b1135162448b28bba6aa1863c40aea4f4cd153162334df1662d44e4a19ba09708b50d4f17712e5f8dd3551714316f04153cfd24a4f41022b4b518f162668a91aabb83663b8992fca796f0cd344549821fa3246a83346a8fd5bc731771922f8458d11aa2846090e4b87e93519a3544d46a8cd53d3105dca78b12e4fd26a344928a92ba2de2fd0d3acf3)
(br 126
(br 121
(k 7 14 0x13f294498ae863c9314a548590b92057703fafe2e4870b51822fd4f13f26217e5fc9f8ee53c1b931e4d4b553c8b354b78bf86088f5bc9f8614929654fc2e237ab483aac22157f2e63fb8e0e65bc3703b650982182294cd21c5f366152304c28508a910a2044e992a79b60a9294408b31260409724b8599422662ccb114a2745f82155d2de584b283788f54ca93242862cce690d2eab885fb665a8508c916a1262c4b3304eb)
(br 139
(k 7 17 0x4cd0f59cb785a4bf26c63c87041b2614aa1a9e0a731e4d4bd5dc0624b314a3b93d0832e6b4ace3989b30614a2cc9985cc932664db1e2e6684d19ef5bc2c414a4d4b2b26498312309822ba5942cb0ac185093528aa1a9e6d8c19532e61c70ee3989b19229d0f31e0a930a6d967286a78a29852fc12e5287911230a4e8b51b66a8ab3742f250c4392e08650c999422ee5f8b11732ca63cb7870593286a79b6778588c2aa62ccdf)
(k 9 23 0x7586e8ad5bc5e4e09de21a6f9b307b17a1bcd512609eaca10f11252a8254859442966294a10b314a5382cc3b969594ae9750b396514a5d5691660695953f15d7245949a8b3b025a59d0b2859585294ae84ead2a79536cca102d2a796f27e27e4887525cb18a92846f04d8f6594266478a12c61dca50284612c6b28c1a82574bfa7e0656843488f18331e4b892985275690b1941284b343cbd0b3041ad25fc3b831e60d6927e928a510a5099a5882a46f0ca2c64fc3289710666c9b0be0de6ccb39bf11ea789a8434989855a41ed672bacd86e5351352944d5856246cc3305e4c49b9184691814f453cd68835a4c2833594614c98d09852d2cb8931670de5bd63366a9942608878d38830de1dcb114e6a83b6b78ebb464b8c193f24c1531fc971be3046a82cc9718f2a676cef5bc9f90e18f4fc6d4a194a14aa283e8a52cc1ef23c4189d2c4575532ca5bcc158c43c528df0598a913a878e621db31933465fc2ca438ae9652c21f49f9431845e4dcafec18594b09264cd8f53cc914f0be21c1d417c8513f0ea4e96608104e5299a28a1d4c10a787d35659c6ac852a6b28262d3a1e4fc0ed4f30a529526e9b632658c704b4ade33a5cd7f0312bcbaeb297f4fcf789899313f24c9984093131264c1c12ea6146a8c61dd9321a6bd7f06a891614b293d4fc3ae594c987e122c49662e62cd6f58c081262624b79a323c2629f9af1bd6312e1184c4614b293d4fcb78b358c370e33123549985c4d79db27a65c65d8324c504b34fcb790ec784c487b1e0718b371cae90e26d7f2decd84b86f05a4989666bcc986f58d8f336d98bf86d8342e09313266dafe1bd6307f1de5e8d50379b635473366a99562fe5bc4fc5f9332ac64cef2ea17a1752443c8b52e65744284b8892f4ab35577)
)
)
(br 119
(k 7 14 0x344b145c5dd5319e17f0ae6d8eb0bcb623ad531534cc7053d2c213d36d432f4978578a52e609d0af18225d694cc71b1e1692ca50a9e4fc3a6e39b32869782f4a115620c688f133d250b29b621e5282d2998a512e38d8f14353c9fa4a5dc63d2f2f654ccd)
(br 154
(k 9 20 0x9e89e8c12750f1674ccdb1e61656942ca6d8bf95663cbb9171be4b8bea62142a989d17f12616536d0f2a6688b143416238c6898256813d1d63d9652a6528b13441e63663ad3d1532b4d133c8b96a26637c8781fc879b63449d2ea153156718a99172f66f95a15333cb28528c10be4c4a18b29e67185f498aea50ceb2d4c914f27a1436249e96a2fc0fa5d51307b24ccf0c954c5fc50cc9312163336b398329e36e16626c975d4bf859c931669ca1e12e21e1e853c7356362433c59d395945bc67aa6508b2a86784da9222a6999b65e80cf624b7867ac6be818533d6735654d890cf0fe2a460ababa82ea609b65dd432f498854ccf0b186797abab1218933c7f9434c4b53c453c1dc13a588af17a6db0a21e14f1225ec7717e79a6210d61459d312ba28a34e25c5ea1e3c4db5fc21e5bc674f7afe6d9562f25d4a7965139077312b396561517031afebb822cbbade4c41c6559455fd53043cce9a25749895a17b13649848a261a25c4b516754cbd33cd5)
(k 9 19 0x1bc53b661ba57ae627e2cab4b0610d172514ae9aa5d46fa2e0af1be64c102b2ac24c4dd0a2931374ae9aa6785950d2ba3c41d65d50d2ba498bfa8a7f8b3963161262bd8284529823243626443ba1e4e47586cd611d66944bd735ecdd0d884bd735ec9c9ba5e85cd6112e5aaca0f3272b293316a668648bb9315ed750cd9632ca33cbb8b51d6ba8374cf4e40b39bab08df33c8baf69e86e97f1e62ee65c868dd3ac87aba0b54f4ae8ad15d1a23c4f317a05e8d119a87aca33660c58aba4ccdb494a905a4b088f26cbb97a0a52a459cb517303d03d59c5989e89790242a1e3666057b1d62ce35e9796a10a0fa60c89b7a1b6142694a57345a863c9fb4a352bd8eb37a5a59d26d653745d4166b09baae82d4788b113668826c2a4f11724e9b631e176214548b524c2d2508b99832664b8850b19426c4585332a4db1a25ecbd494494ba869569574989aac48b49771d60e30d50aa1b9d5102b486f8e3056ad26a8bd152ba85d4bd0e26746a89d12438c798bd34a2747f2666481972deb293136d692f6182594e32661752f4eb2845dc5884bc8bad22e6989aa1aa718bb9593acb512f2f60529662bcdb07f8db6f4d28c12f4648d508b9aa2f4b55a4264354408bd5a46487f6acdd06e9fe0d11526e8eb081142434488d2674304758d996a7994a0ff2943accd9411c6304b515a0fe6e9921b33ac264b51e25e86241e95a4d11022a5773fc3c4bd071aca6492602d2bb9896ccb29fe6e8df45c5cc2f5752de2d25bc16f2f4a1245651413662ca604d89bac49b69e85a85a84c4c883ab89771a11ad324529a2568204a11651651712cab390233a60cb29167f8ac8c1b56595170af25e6a85cd592e2594db3740d15dcff2fe45c5946d9ba9ea8a0a2294b2869569173594a293d068ad24fc599e2798688d525c5e8a102b23c5734bccd967306b48a7a66514db49543)
)
)
)
)
(br 160
(br 162
(k 8 18 0x19d0b71a530a9899d0b892eb3ada04b93a58c98ada09d2ce6d85598e4c49c96eae84e84b84b8891722c464867a725baba3e858c3e99d22e978d088b1feb58989aa17b5bcae9b52e61924c4d50b89db2de2cd7b4bc5cc4b95d0d22ba6aa725b86acb98b32646a85952f2d6354b3ae20c6a7eb59390c91326aabab69ba04b9751754c45d1ba6a9a63bc29e22e428452d22fa45cd399d2d65290257438836ce488514a409d50850d2ae9421d60d4b68b30409d61847d1ba2d633e5bcbd8af022b921669f9b633a5ada1574c886846e97f5756d06e97759cd7ae24282e2e99ba3ac408b38eb5fc5c56b17d2d2ce93a19d0b49be33ae4b3e5ac5905d4db2d654c9dace73459ae2529922441025d84fd6735e284df0758fa2155d2c45a4b293916d07911e4b8b12e64c5710e49ba5dc59c31c41a7e10a989622255d354fd)
(br 134
(k 9 19 0x30664c17a2e4d19b62bd7f0ff22ebb81b64b8b49313242dc799a6b886e8c71225a4bba5eb78bb8192989774bcb8adebd8d285e96a21438c7e96f59459c30a5e86f5bc38c7e8d0ada9f84fd773661e6bfa660d534a5bc4d9432956909f9695fc5b4c78d339eb79437849706e93a2f425c6485a49f96f324669fa19d3245bcbf9b63ada530a52826cb68df1b634d852145dcb48b886113f2ee4888519a1565e8c93f45bc6e9a626cd50a18f30d3204c7ade1fa5b53f2665ab3e1171523fc36cb789d152648cf1d61ba3acb796aca88519327e5a44cc5b4d0a7ec69c51330cfa7ec696919ace83b6b6a7e5a41faea8cd4e4b7b2a6a86747e5a91d631ab68fd39a9facab985bc8516f36c5a8a91a616f614be98d0b508a1d5950b55a4dd0dd0dd16a4cc429366ab12b085ec589a50b115266b621b67e86685e8b0992548b48a112e4f45e8c950c2a49cb6a59418e23cb79390638ab284cd16206fb26cf9733246e9b67e94a1925945e8ea33e16b3b26e8ff0970a3374679b6b290a2da584408850a5152b78cd06d4a9374cf131106649332d4276b08db2d632a594988b296b5b52f165063d0f192529311ba6d8c4ad62ca5ccbb8dd2624fd3b3f41b65944c44b9a11b63749b0dd18d2f2d626225e4c46e9060b51c4974ed431771ba5acd33556316d2ee1aabf8d58b386963c3f85d99e22e33cdf5a46e45ad8f30a45c2ac6347f5fd330bf8cf3546cccf98d1a6c2a721d636c3e266d9530ab886d8cf1a56f54c0b31922ac4e8826e8a91622e41a645c37cc91ba102bf8db3f4b589933ab28594993921026689d1622a4d28b921416d32a7e97f33a1925b53f19e5884b8b793634cb917b15645c993555d)
(br 158
(k 8 19 0x6cccb864c66aeecc84bd7533a5e87982d4649ba3345ea5eb7850c9726212f12f665753ac2fa1f4ca99e26ca19e20b39b332e5ad752ca50c6952f36c6984bc67aea6c4eb2f45b4b586c4a91027f8bd14a2142d4f2931143262d8aca6e837c2e6a196d36c5baea1521244297a668b28a5041aca1d6ba85494a6485d4a510a17f50d653345a9fab18479e519b326a1814a2d58f74c16568d6f2d2a186545eac65bc5d56959dfd1c50b558cb4bd20c89ba1772ce5e8fd5d45ccb558c1d45aad2ea8b28b917a1322f45796a5a5ad58434cb68a516d1b633d750b5066b322f455aea0dd2845a8b3262c283ad751a56f54c1b6428798ea33ab2845c6d973167675752ca5e85e93a1fe5fc6ccb9ad6194b08b5aca6e816f2feca9d637cc902de20cd09d6429927985fcc936c3282ce429660e2ce8a95940af2cc66437c5797f654a10ca6485bc8536cdd3f55d)
(br 126
(k 9 19 0xbd96f14a53c2a457aca2664fcd0963024873374758bb8eb11e2ccaf0450ba1e5a15742cecf8cfbaa5ac5099d2943c6548a505990a5b8ab1be2de2ac3acb72bd650de9632de5282ee5fd532863a8a53ad750509d65a45bcb334cc90bf8ba96d5c4c90a61fc558e32d42ca5d45a82cd752ba50d5314f19d594aea767585744089d5a49f9be5885b8b29ba14a6f99a2ca286594d327e0bf98f2de508a50caba8b52ca674a193b3acbd04b8312f4579710fa3242fe59cbd171324518a71560a3272a1967374b4aca11e59cb481a8648b16d46eac60cfad2da96f2c6a78b48a109f96f2c6548d499933a5a4813742ce2cc50a7e674b497a2c42d25aded325650ab11228425c778b3a1e5bcbd0bd166548b103309702f97a5c59367cb59924c57529454cb79672c62c4668b99991715bc64cb59672de3bcb98c1a9e9f877cb329e50c6cca1ae6b1aca0518af342599922245481bc5ba7e6d44496208e13f15e594c92cc3e8d485484b8af19d724c9654a119a144349ba33a6a4bd5748536c0a9594cd0ab1a60ae833594a79d6648ea2741b61b615e2fe75bb268469992ae89f96f13f36c69aca4285c4299d638cb53cc36c5c5532c21674fc58931098a7e375635b43246d8b88ce8b3ae2b98b214a4baca33a0bf15621c20c895a4214cea6203e88519a559b61dc458bf4fcb10970b38a3724dd2ee27e58992ae81a89d19d2ea488ce8b1aba5d454c4391e449432f4d5)
(k 8 18 0x9717f5c46cd3b0bf98317f2e660d6d4fc8b86793b1db4fcbb91717a27e6396ece8b48c71130cf27e3e84790f31a20cdb22e175224bd0ab31cb70224b75a467af6d783797b12610f36c5fcc72dc79a6217e31d670ceace2de5dc798c74c44b9a62ce2f6bf8518b31d6335610648bd59c558f88716742ce2ced997f6ac6259d7942a4656143926d47d0c93925b8989a66a85fd431a605490a2d42a4cd1bea18d36c4324d502e2ca9ad6f4cc836d612fe3558d50c69898adab78b38b986950c1524cac6bd8b082e6ce9af5857b4fc3623899d1aab48b696317f22e3fc5e9ad332a18548549466b47583d1996f5b54e42d62d62146a96e388a91a6aeaca6e8ef)
)
)
)
)
(br 135
(br 167
(k 9 22 0x1b65e85a4bd4946a86d933272564cd1693f44d47ea8a1932665a47897a334ae8c99632d238cfd60417a4d4b49453547f8db33645dab17730a2e2b597d19a05bb266d8d33f53b0b706d99b64cbb9172c64cc698e33f43c45dcd50bd5acd588b9fa9a8b5a8a2fa274cd9770cd17a2745b9fe928b09b332e5749c8594ff0eb2dc99a4a27614a2c4594c91826d860c638db574d522e7e8594b75141b6294718d52eee08929d65944e4c48fd6ad351f457459469a4a5145f4a28ae83e95d12d8116b06aaba30a76e081f4d514511e7f87f8b736c4e5176ac374b08b1a4a22e36cb18e33f469ad21181a45717d2dc8b8b885a47d36c8bb1217a2d25158d1fa1351fa6cd63594c0a4a0b49bab283ba6a24a4d4fd071b6ea2ad60d52ba9a8d31fa5dcc08acb569c86ad782d4d522e3fccd85a47897a3246695d1fac08bb89cad65f46681a4b89aa324699fa9d8b58cd97749438cfd075a6a515650d528a3f46d99b22ed589a8b519a0db64cbb8d33f53b13907596e9289b034aca494fd0e31aa2d6bb89c9d69a9451f5af16413b5a458b0a2d49c81b65ea726bc7ea6a272ae8cd1ba2ba30a634b69355ac3f57f5143565a5891695ad650b596313312eee8571692b25296536c758d3494a107b2d25946985a44b96b3542d69f96936c609173f45945dcfd0d52ca2745aad64e5450591422a4568b51920d1355770ff1b660a6a17a75af230666c4d4b598513928a1bc64d6b6e5ef0db2ba514322bc9592da0fd19a374db162355b93029c89a9651ba64cbd9815acb0a2e2ca0c996313a549b6929452f609c94a274db1c69a9feb389a8dd2ba5ec1aa4d4b49451452d2dc86e985604db0be96f306574db4ecbb9fa3fd31)
(br 162
(k 9 21 0x993745a85d33c374c9156165392174cd9ba2e4d69b60fa674688688a12dab2810a345a51665bd730204428b3097345a56bc2eaca039b5e2cc99165214caac65b52f0990d25742e6d7aca9c8d685509707a2b258c2c6d792e6e89115a6896d1391975fc5cdc11775b55d18327631c15a244898fa15aae9a2165790b192e2743244baba4786e86eac65748b9754c4d509993f16323c1224baf24c4d51631aa4cc598509972ca4c46ab2a33a2e9ba6d82b2132b196d4bc459ba7596e16a2dc284b182ba50b5eb28b2ada1022c66656d4c4cd9ba35a7893603d8b11f4cf0558fa5ace316f2ee5b4eb13a1772ce4b822eb3afe58cb593a0cf59cb1ada1635b4b299d4c42fe789a519219e6956b574d50d118e16a6446798511759c5bcae9634c4d52b5350af2ba2cc518972ca0d8962b196509faca4b98235a5c49a83d8851122e55d1a516f36caeac619d575311831b94cc3b8214de9622d24c4af12e6d96b2eeb39aa0b38b35dcb29920f614a1022cca1182b29b62ca5741dc0fa579b6b3931354dd0578690b48dd28c9895d12e2ca58c91354609b6719fa15d2c4558eb1ba2ce3742eebaa626a9a60b13044d434cc90c92e4fd1ad494ef)
(br 172
(k 8 17 0x1e521a674b386d967494bf8574869ba36c3746a9655b41423746a96b0dd1aa5dd6d1565bade0dd45cd31253bc594bb8ff1a6355674e46142ca274d299f5ccb79ba3542c61c15bc9c97b2c62de58cbd9652ccdd16f3acb70f88b310a5ecb7ae6b6a7a9786d96719b2ee354fe83acbb8cf2f4688d517719e55b220bd1e259afe05097a304db1a619e78867869355670678d52ce4358f07797a2b5811a55956b4e53506dace5ccbb85b9aa3753318f06e8eb65c698ef5ccc28674cf18230a26a6d8d343434cdd16f5743746099d2de5e5655ac31e869651deb08b18f10bd9631c54f4dd1d63548696e97a762f64bcbb96b2661972f6d784ec976745945b4d55745949782093b1066a8eb43425e594dd1d69e96e16b2c2b197f0f11febd841ada28c999363bd3f)
(k 9 20 0x1a50db1d659b2634c89836c5189a9c634c6646cd891a638d6566d671776046ccb48698fd1e2bbae62621fa5946dae61ed630a10b11166a8bd1de1715cc6a9850dd2d23064bade6d87586ed853a210a355795bc4349a89a9aabba720868d31fa6a9653744485dccb9ba4346a88f6156b03f577172c28458db1773f4699aab0a76182344b283fd6516a6786ea7a4945586049d93d374db06a9734341a55fcb488f435770a73fcb18325653ac6d8688d52ee3fc75a4a1ba67486a7a5b85a8b70b72d637e58c4c99e4f4dd12527a6d93616a0cf3745aaca2ce9e92510d684494b29c620c434d09252e658cd50c94cd7b0bf97336c648dd05949316b6dc999ba1731ba4c8b73ac25cd54340b99ba334855946ab3ab685b820cc70ee22c20d3b3543343046499b2d63d83259b17926c9daca2e22dc614ab354db05ad891aa6d9652ee719fa17933a5cc9e9b67786e8548ef1fa21a3d8599311fa3346910d2c4850d487f0d26e8cd0ce9bab58ef059cb9b365acc185acd397f6bcb9ac63069d9b67eaca2d226c5b8f11a52e6162d4967306774db0284db2f45699e9286845e8c71044185e8b119a28cdb1611fa1b6b58694d08821a223c835dc1a732e9d97336cd0ac65b82d217e435735dcb75b4d55753f)
)
)
)
(br 120
(k 9 19 0x5ac4bd751b635a4bc17a6757725ec2834a9f969182a196aac8a196d302077ade5eaea2da50cb516d58d530bd0bb97f2de54d9b5d4b4aba9e836cb4a7e3129d89c93b262a784b8dd262699aa1a20c899268a8626c2ba5099d26209b2644985d2ee2aca9ada3364e4db071571265433742626e8ad17f29eae89f96f17f2d6a79635b42a65dd6d06b47114f7542ceb4b3a3aa1d5a12b42ce4bc3a95a9f98d112322694569ba688154dd05b455754ad5c5433540ad6cc6149726210e2acdd354d31dea282a4ab1a2143152a78ae9a22d26989d3cc6341623456927e2869ca9e0eead22a53f14659d5d0605432daa785a477a7e59d5d334db0558f625c2da9f93b6745757906d96b53c69cb593b12eb18ce8635dd43031c895a4d335451453c689362a47799e928988a9aea2c4c498d16f66c66d3d05d4b38a7aba5bd9b15d2de599b614329e3440feac966cd9fe14354cd305d5c354cb78b333cbd07f8ce8b59432a65bcb19661dd16c3f9826d97a37c9d0db0c12ee3cd5d19e58d250bd1530aea762ac975dc17f54c4e9635b428cbaaba9884d9b508b5b45e99e6a85e9310db30a5dc798b78678a34e4bf97a4c54f04cd8912e5dd6d2d43245896d1e6a293d5f535)
(br 180
(br 105
(k 7 13 0x2de1a42d5653740ab1d45b9fa4946889e8988c10eab2844a4a668608811a22a66696a798304989170c12eaa29fa494b100cabaa86778b517e4cca797a0df5d41de22c408b31bea282c4eb18231e598ea7e89e9451765a863cb794f3ac8697a6485c82e54f332a188f133434488494912f423c418798fd2d6a29751454cc17a3f54f2dea191228a53ca99c51432dc649331455d5310498572ec568bd374d5)
(br 95
(k 8 16 0x19e0b11929f94f0d1334569e60d108b24a1342d56d3546ea8a28a998678bd1fe33e5fd174f41e63555d2b2584a7a763425b499a7e3425acc788f09d2622f42c9af142a793d0d55758926c1ec3cd2535a066a1a6ad772c663c9d9aa2d44342945aa7a5d4998b5a76ac85c46cd6714292a9e19a09d5dc9893b3555d04797f2d65d4d51022ba688dd514b70325a11aa20d3f0355453025bc668295a14fc9e8eb3ccc70b3b6653c7591618334653c798dd515170d52f4fd05b9173f49e82849d94f2f468a4a4c4ef)
(br 90
(k 8 20 0x1612a613d2ea979710fe4ed4316e5944fc50c419754f4b29c60a50fa7192f34aa28b08bd3ac274568a986957532a5c543434d5075a862ee9e93f3f44cc36e53c832665b8fd03e96e29e2866949793b2daac8e20379a25c5432247e9aa0cb9774bc3f9062bccf37415ea18cf060a869e94f14327a7e8434449aa2f4679bac985b45ba1a0973f4eb19e28617a33c971fa6eb020ad1852e2869653549e8609453ac30a355711567e85090d17a2ca5fcb09530869314bc832dc2ca979450ba097999595892c25285948696e4ecb59aa12e5ea863f4dd5bc372b685fcb784b8650f22952f50c2dd3f43475850d754f41d64ed4327a7e8438a796f4bc4bc9f9531435146246d471594286869651e4372a29126a8c786305949e9023545290d4bc8333c0b65b8a513629e5097a6e9761021562953d2ca3f4cd)
(br 110
(k 9 19 0x2ba0ad33c3ea8a594514d50528d55149fb3a17f33c6aa6243415c579332ce434a78694b7a8a434ae8750a515e1d4d8aca13b27eae94f21a6a899aa6b58d28cd04094a5bc688d2868ade17b5bcb35641aad2ac6a282ca988a16954f2a62c62ccb29314f486a5e5b84fcb39aa2cc354bda1a2ce9eac2050a8a6786952f0bbaba6942ea8a0fa2f5652c25b8fe16113154c4f44bc59931182b290d36c75038a9e27e8693d294574869aac483553f26653c5cc3d95d4f42de7146a99d4bc0babe8c92a62acdf5156d0a98b19a51926a81a43aa9796f5ccc0b2a0efae660466b2a625a55845dc6a83359534ab0b3a5283a8d88608ea5e879189182434a102e2d283537a2059d1e46683d04087ac494a0972e23c8c935565068959714c48c49b117ab28c14f4b68654b296e3245ccd518208110e22c8b9533246d80d2c89a2224d514f1164fda3040a5e36cb3a764b8c197f15e362304598d13245c4f685643193a1c4d29ed112689aa5d81aa324b71b64ecb39a22ceb8ade33a3245c468917182b289d99154cdf5154306484ed6f2cea98be9dd5dd450810ba29e54c9d8c11d4228655942cea996521a5dc598a794527e27e097824b988350c66545594204b0b1254cdb2940eaae8835652eea29532ac29e5fc5793d27e5281f4a51666746690d59454c4ea8a0b28ae1eca9a8a1d4c92dc2ce5acb2a8a584a79530bfaca5141bea29773254345c286578b70fa2ca58c9f953434274514b2a8614a594d68fa15e5c49fa1a6486649d30a4495d354fd)
(k 9 20 0xe30df1a30d15dca992f2940f2d28c15954313f5b438216d4f1021ec336294b12a60ea2bca78a55953b0b097f204a995604ba8a6055345c2cc2a62bc2bc7b182508ae9652ea588ea0ae8615142e9822281f458985304538a31542ca54ca1194594a98695b50ca604b299d5c42289f8b139a594a9b0a19f2fe37c57a868694a14a28a50cb118516b51553274db0a50b11425cc4095d2ca57854ca51024b8164a50b7b3a69545274f32ee2867043793f0af1625d432647971332164a514f2c24e9b6778458a118214f27e4594a2740ea514af0c2a9e58821c1d4815bc9faca08a2ca3a89d14abba760a7a8a595432c25d55304ea8a0812844e8ea5b9d67e86885b4552d64e8674d13725bc3b9712b42eaa98ba9932de568a543425e518af055372176b58c1baa52aca2e62e64e8309460aa5ccbf9164fc1b6228b925c4fc5c8975740aa22c5c497514aea2e27e2ac5bd532ba869fa0ae8fa21a5b45fd5d2b47e92e2c45747e97615d25c28859274b735434a5296504bb464bd7506d86daea5b54314353c1b6b2a7e7e8b2aba03f92e2cab789d50c594fd434bd)
)
)
)
)
(br 110
(br 185
(br 169
(k 6 11 0x4ec439131d6b28b290d614ac89e98509d91336663d675953906915656433cb7a72c083256f16f2729787f07eb0a6d82cc9896e67a8a2c245c434988db90d26267afe1a13f436d395bd5d)
(br 174
(k 7 15 0xa11664c4272b68d31fac28988d227236c7f87e9310fd655775144e4159352d2a8a6341d5392dc5ac5b9832ee51430464a763269e93922e7e8d313b5ec51486ae2b285ad3f0b3a7e434b704fc9d2dcb3a8a4c49d97b13b28a434989a63f4d5)
(k 9 22 0x1af6946797f0c731a3acbb9665b96716504b2ce16a678c90c736e4ccd52dd0d13b31271c1db39225b124cd0d26c63c4bc7f83fc64a1a2dd3b35e59c59aca4cd7b0378ab16e5ad6505aa1a6a8db3f42ca2fd9d0b51aa3fc3fcbb9bf1655adb70c94cd0d5b45dc3f4bdace9e87f84fcb39460b7132ea98d2de15c578db36645c648294c726628c5a9aaca89796f27e0eb3660be979671a20894a2de15c579b322e5aa7a2de4fcfd58412f654b39332f6b0ae22ee19f4bc694cfaee5ad3f27231260d6f0d529c0bfa1a5aa5e0b5434d558d6d052906312324bb8ff3b632a6adaf1761b666a5e18d34a978ff5fc1b73557705b8dc992625a54bc2656b18d1d63061d628ca5085324833fc16c32ad2946634c9897ac66da7e36e45d7b0ed9d12766559d06f14e3342627f96a27ebd87f8db1913626e57f6352f07e9b637264982b785b49f96336c6aa72b2a8625e0a516a9782152f6946a8979b732665cbfacaa18d30d32861a536c5e8d531ccf8eb4e40c8a7a5945ba5eb19931d69d8bbb020a1a7a3352f2cabd89e97f272b79335644e41f51af5f498971694b70529fe36d431313eab6a5e097a866a49dae26143e9aa0db35e3065dc6a836c853fc57a8602059d214d19af6952f272cc84f5a536e6c44f46aa720d5805a932268931068da535298827ee6b4a5b5430a19cd6957f1433f5715941b66dd9d2864f427e33c7fc0236e2eb32b586bd2f2fe052b3a4e4d1102bb81c9664705ab2c65bd2f2046756513d614a104b9772ca4296f2cc36c7f86d8ca96e4ec3da354e69d9655a517f2ed2f06a96e3fd7750c6bca1af634d590b593b1b667c33ab29fe5bd432f61651aa5b8b29b67e8d359d45)
)
)
(k 7 15 0xb78c28c6aca9c8d32662ce4c45bc7e98902d4a935a9796f4c4b3acaa789c9771632cce08d30d359d3d0c49772ca9d82ce3aa761f54f32a4c55d16729e5946e4ce9b115d5940a12de4093126460d9d1711a25684e89737a59a5e0cb92e2b4a54e4b7036ca14bcb699d17b2da57565036d632ca97a624d82deb395d36c558b794f2babb85996e2bab29fa34d45)
)
(k 9 15 0x142142304599920ca1d49a83cd311666495a4f4928564ad2724f50d13d24a26a58c9993124aa784f4569e62ed452d4564a793d262668228eb0ae5649e97a1671429a9312b22de9e8324559fa1a4b28b516ea2a2e04f475931276ae85aa8a5f83f45b9d621a5149e9823356f3cc5e85bca98b7a8a4b9431172762fd3135430a2c5392664f4ef12f03ad3f5dd612ce27e5d4b18eab720c150c6996ab28bb92f2deac85d42b9d6a982765b4db5947785bc9faca5dc5943053b2c675a860c29822acbfa7a50cd0aa67e8ba9650d31de36c162509674ec27ab797f2f2a985848334233a61430a1f53b2c6b29b69f9faae83ac69a8659c98831ebb96725c5987995d1262de33aaea762762cd6305bade5fd533ac16654d6f2fe0971bcc7a7e6d9faa28b285a94a0528614bc5896f50c2dea19533f4999b634d0d0a29333f4b68d31651d951425cce8539b61e6459fa08695d20d3b2c65ba7e2662daa295d0c63f48baee086ac621a2d56550c16ea2aa657469a621452b2ce85eda5594ba84fcb7aca5d4c28b8867567614bba8a54cfd294d532573)
)
)
)
)
)
)
(br 179
(br 111
(br 165
(br 139
(k 8 20 0xa2902574c4b6628caf1451460cd0f23248f0608dd312d78eed998628a162698dd19289844c6d85798620db367c18a3f41ca7e93525c8998622606c549ba30439452945226b48274fd1c228ab483c9ba419d306d93530c5a5132cc18c6e88988667cd319f226514b297554d6f17e6fc0833254306334c518448dd54c3d8385411621da374a2aa61893b4709691ba3da260696cc3d8b3162578c99fe5d836630d352b4b28649455749e830cd98c543ce50c4a263fced10f28a2ca514c5374cf0ff34e1896bcefb662cc519db0705bd70c366be9912e22cac2b4e2fa6056f0e519a34e66cb79fa2ca66d453026cd7506eafa6840ead99b63fc9ab122d257d1b30d5b)
(k 9 18 0x631753b41712ea4946696566c5955f50c5985a47695d6256336c1da3147f2d250c1da2623b49170c6056919d2facf8b2a86af94530c2b4668dd2ca4f4728668ed08358cdb13e1252ea3f9652d2514c354c28cb48dd32e57c2ea6bc9899265cc48cb95221a3742bac28a52fa1929a9753b4b2abe4f8af9622be324598d33843843c49a8dd1fc718624df9351fcbd87286e96526a3f9692f671abe6182a42a62c4bd9929a95a26aae86295317528a2cca10a302053563d45324ed1ca28a5ec3955f1da1da59454aba6e99e8982b5251ba76c708c53f60c50d25946ea26d987b0c48c52f63851366c15d1fa6e5891620fd06f314b314632e6243d92ec7ac666c28cc999b53cdb0a29ba5d42b5351b64f825c1baae8b2a6a678b11353851310636d5f0314649fa0f8b4e7e9356ccb1835e604a2b0a685a72c6cb819c3f4728de28a5d56369d6f36c718669e313d075d9d6cccf9133b666cf3b0a13e624dd2d2cb87293d08126a568409ba678674e51ba324375130530fe669c6af986878709c10ed624625350e13124d59b0a0aea18a614e10c52c49a834263cadafa3c476a6a5746eb12b18b28dd27a0b2bce21a4d4b2b36198434c91e26d8b28a297b3744f4a29e23194e10ed581ba514631311ba6ac3363d6f50c1c236c624b28dd29c630868dd17c45b3606d8c9162988cda7e2ca6e94e6ad430a29b61da3746db122c5631412ca1e26d8988dd1fc7728c2caaf86e96528aa18614ae860aca6eb121829a86e8ed1452caa184f8fe19e0cca93125ec9ab36718668c49b319e6283f9b34d4a183c49121e1da43cf38dd1fca1abe1464d4628a28519da648cd0a33747730cff)
)
(br 160
(br 137
(k 8 15 0xc530c40885060dcf33eaf8152c498a294beac618357cb1af64e47d4ceaba86833a5746193931442a1a66867433d39332aeaca5d42f665c25c57992294a918632658c3246189725e36d9705d1623747f1751b62c4ae8ad21e538428872da43c4e9761521b6264878975742a4528b3374cf314132192ec8979af67478af658c30a528db1622e4788c964c4b97542c2b4988b1166374d35143065ac34c4b96d13a3845c8dd61467dd557418acd8d32be067b86b68d358d7514a2ea0b25c4ae98a1c64ecd3514ed)
(br 127
(k 8 17 0xcd2a46285a44c9ba3b4baa86143314668629753b450c2d8af18a18a2a4a31434bc314d08c3334294548c50ccdd66c2c66f50d1724f42ea314873b4514528a91851122a44108514a5146ad9d26428caf0a310e629ba378b293d1e42a4314b19432ca8684c9724f45d4b28c7334514ed0cd95a2cc1464c8cd314326348428692645295215227d0b16527aa19ba4186e87f1652ea7194357c33a51838c5b0cb90b28c3744e98638d9d0438de9da8a1b136a30c4095d3756516d0bf99d57420c9d314529654341852cae19ba9e8ce9a1286314ba9da1653aa5d4e3286af99205995a174678548c5375452be0b32b42ccc528657c4e9da2ba5d4caa7a788ae8ae89d2cc574cf0ad29457cb28ae8538c333c5298a15b64c295633850d19a1752d2668f14f50f)
(br 139
(k 8 17 0x67cdb3423246eaba326584a56541c23746995d435852725d458436c8799f35a3742eaba5d4c515b1692b66488797b33e352528b319e628186bdbc66844392f375450ed9860c9b2a7e96d5a485c70c7e97b7245fd5b03267eb2a13a62b8ece89c87297d2fe5d4fd15b2febd8c9872afeb4b660dd2d21c35f4cf17e618d367d5d2860aead24e4c89ca674b685b49ead2baabe2ea64c5d569272a9b562ea2c42e8ce94327a5fcc28d98dea8a3157529427a1ca3157521a10d315852943785d4b6b3e6785d6841cab496f2ea1753f54536db90fd2be13d584ba95f21e146cfad21fa39442cd31ba43c34c67b3ea28a29a11ba33d391691ba2ccad9835bd8f0a2b0638c8583f46eb26574b790e15d56cbd8cf3b65bcaf16f28a15b28abd9972dabe83958519a56cdb30d65)
(k 9 19 0x15ad99630c532458c0c514625ca7b060c51cdb30de384432d6eb81ca2946296632e60d0b946b199f63c6cc0b35bcadb1e1c2d5ac697839abe6d8c9828a5bd9336d4f27c03a92e629756149899f2c62c65d5ab1c23060471b665cc51524bade12f35657c9712f58c7f03944c4cd57c9738cc315d27a06d9ca2150d2ba21a9eac627a18a2949e92e6199e1835ecc9863ade0cd314342ca97d17ec29655742ba25c669b615225c5f43d93f12e6d84ec22971152988d30f65885bc6e9861ecc91b333a2fe162ceaba5c56d3141952c2ea9b558cb488129432452871a7e1a956c9fabab28675990ceae2b4834c4b98a18a52a62ba9fa07320c25c399b630cba86d8a915a5282a4428a536ce107b26209125c53ca51752a498854ae27e827c528b21065493a15231c5295a1925f49887b19eae98a1d713e33d7b10e10e9f8e394f19915231d631636cc2fa0248130d2f19b1a6c983984094a146618294fc9525f9fa6ea8a0c95746d8cd0b499aba8b4975294332aeaca2ba31c54b0a9e80de514a310629c5694a30c28ccf0a910e17d2b42e84d30a274668b493b1752fab1a7a528529321b52946289913a6145c8a930c0de0765295a314cf25c20c3f4b295f27a52852932314264528970970de519866e828cdd1522fa678ae9b6788d33950b)
)
)
)
(br 135
(br 167
(k 7 14 0xb58684788c51a2083514b78c529458cae9451ca4c8204a71a258b4e28a28a305830c51926993e57d0b1693842d23049895a26a2946098a24a4e8b28a296518e519ba334ff0514ff098b4e4bac60c51524ba260a298a2a47292e09d4d4a2982c18396cb96f3fcd996b07acd998a2192ec9832628a898864f83144319a7f95f31cdb)
(br 158
(k 8 19 0x1b32de5ec1ca294ad193494614569255f50b0cf2c69a8d30beb6636658d8f0374c0a7264cb78e33fccf86ecbda5eb19520be3fccf8549851ca5b4ba8654c7972beac616d6e5e142c7e8d356c1fe30db32c65d412e228c10a5312688688752fa5d4cd022989614dd0478c72b2528cf18672a1607345cfd11734d690c19b93fccf9631860685a7172beac617d3758306d8a932456c678653952532617d395750dd18f19e72ad2858d98a921630c4bc619ba24a4e9655b410b152394a513e2c46d8c96e442cd689f16936d8f0c91bab29fa1922644f9a6a2961036ce51fe615890ff35ac1aba22e42c3749a8cd3fcbd869cad9fe42c7301424b84599e38dc33b6eb8b902e4e524ab49396ac74c859175ecc30d88c331e6ad692f6575831b334d5f)
(br 154
(k 7 17 0x1625689d0f26447890d1310ff0b29931f434a26b68c301bcff0e6588bf0589ad36667a261622fc518629664c4c32b44c45fc2fa64464b3aba96b0c9322c988986916242c61b1a5694a1323266293a056afa1e8651e27281666d8e616f614989867ea8a0f62ea858ff0a31b61ec1ca858c93f5b9186b180cf3c59d1925f498a8aae95f)
(k 9 25 0x750588ea38467a4a294335650b29fe6e8fd1b31752de34c1ca628d344cc2870c371a6d999f5f46cd5b3260fd0ee648c28c3374374f10898b11c330cf0b3267c374d35f56b17d19b216384bc97d2da7f8645936cc13e4bc6d98a5b51360c1c366c2c4e304b1ba6983767c1fa384518c519e5886d9af0e799135eef9e32de69d251af1b35f5751c11c66bd9342c37434e5bd0b294588b79b63852f58c3c46d8c508926229c8b9462cc2cc1fce890b14e519ba38cff0b68c533c978629b634d1363c2ead9844db32b634d7d32630a1fe44d9360ccf87f9ad0c112e33c324ad3145282082cc591526293a132384568f139445c2c6979fe146858cf37417d18a858db67c36d633f58f7541fe1046986b56d1a6ba8f12b412e10460a164e82a4509692e24e825ccfafa2161667fb1eb687f9132b4c50e11a60d328c9781cd7d67436cf142ce503490a19e3244fada2de63cd996342c699ba058a16398b182eabeac66bd0b63c60d9b0c28b11cd1713e7eb8e06188a186788509c234cad15214a18658811436c81294e115206d88a2a4a50c325cc93f433c4f92f1121744bc6185297e0d2549061a67d44102b57d6145f4a93c4dd039869186294dd0b11922942e9fa2264bc568c31fa1fe30c97afa5b4bc9526282a45c8c542cd685484b9462fcc316938418a678a518322e61851a1656842cb915217d2d28594a18a678fa15a788858a91a6314dd395b90a313e0be679171831467f8c3030d995acb799342c698192ce8648a5374be8c32a4c517d10b18a34cdd3940b321656cdb0dd1628b8e630cfd595450d399b35a1920c933c5998a1fa728899bab2a8a4c4b498157412e6d8929fe38cba8d357cb084349295f1fc30ce10e134c19d2745699238417d24a42c831b6148f139467cd98c31634bcc99ba1ca374d351559)
)
)
)
(br 120
(k 9 17 0xed0ed50c54835ae18b32b52526a0fe304598549ba2747684bc41a8a53cc50988c310653cc54d57d03b87f10e2c5451da4d43666286fcb35ecc486789d4d42b4c35f5af12503aa4aa183049f0be86f2c441966374c55a42c4514dd1da4d427c5998a2de60c870b126a13e76859a4a19e27cdd29d9b0c5058a4a3749e93550c6744949aa725a4bd986af81d46198a146164b896d07f8c32a4ad2ba0b593233cb48c365433c20460986be9baa28d68618cf5f4afa7a1630ce1dca914e12e27a5484f4dd2b4c313d36ce50648c3162304152b18c333c33db935e274c54d50b0e509728c9e8c11864d4374ad1922c4e306084f98a30ca98db5b415e3244f9fe54c1fcdb1432b66186498a9289c8b4a7eae84e4a198636c979ca15d30c7295325e6e8be9592a650c69a7a8d82fab58b32c49889705697d25cc906e4c51a6a295f12f53c5753b3b44e825cc52a61da13a628ae9526190b0afaba6d9ca28a4ec9781162189d314af98628a57d0b37513)
(br 175
(k 8 15 0x5940c144d891da9d94f17b4e41fcaea3621660d3f0a130a2047f83aa174a1314cf09d12e29ce514ab4859471b8e67c61459429c62a86529fe27ca987f9431c67698e19d18ab496510b13b5749c9867e85889793d24a8591b10645c6191306295327e2950d02d8a542ca991b4941d442897a7a6ead221621aa19530ed2ba8d8fe21630654ca1975052aea8bad22769f9fa6483660e66cce3186d5a7a0b1186564e367c5743a65753d38ca793f13f18ec1a162b64fc9894f46cbf0fd0ba98527c176284872a68b9da44c9d83156912e1da3f8fd324394ad9c212e3742c470ad24c45a4d597b53c8995342cd3)
(br 105
(k 6 13 0xa9aea15221cc50ba99a8b827d0b22e22e4ec85ad22d65d4b493d21a2153110b13e214c13244c810ed0a1616f2b4668859cab482fa7e8cd45cb593b2cce109e96b3366251729e4eced11728a4ecdd)
(br 95
(k 6 12 0x61a2e2ca27a19d20d450835bca5186858ed0e11ba1451fa5292512530c374618fd10419d5148120c14527a4e8649fab187e9866d8adaea85827a728fd56c28a32458b065d85198342c7193145d69)
(k 9 21 0x25d8f30ab69710872da294b893a2b427ea18a50c315a6281b627c9727433a1f4972950b0c52fa8da4a07f9b315a9d93f4955d0419fe06db0a574971a285a7a175262295431852ea9e8a1a2e44d0d0a505c93e63c9714e19d31e2c5452a615d2b6c1a7a8b9fa19e1fc648a90c92b227c2fa4ed4527a528528c50de3243d09f63c18a10d8f1044ca163b451433d6945c4bcc797d22e8d82c6a293b18e62828d4529e6ac9e9062c231c53c8342c10e25d4527645cfd0a319227c6781fa52a1630c28c618a533c8d98a1864ec7e95e0fd6144bccf143326ce906b4bae07fa864fd0d072985564ada7a0c28c3192d987f42cce9fa05d614bd8a18fd18aca83f50b2a652a8a1170a542c8da8a25e5fd590fd2ca1ca2a42c67e8a32f65ac8d8d9a5e4187e8a92bd451634ec9e8629a733a5fd5975d7d6e4312418a9a8a2da31230d5d28a294c509e8c56d454d451caa18514c33f453c4bc4c8835146dd651131f5025c8d93230450b0a5c52f2caa294f0c4a269d98a051a8a53cff14545ca915b3f57d70c4fc32a43889aa6226858dc89daf65c4c198f4bd4507f88b992a193f30a868ac8c91faae89786749798a5941ca2a52f5ec21cdb82b57b12e97a1616342c649faa280f21fd1312f3b4c53123f53904bc85a8a5ecc515212e7ea76beb5e27605193e6287f05d14e28c15e4fb2aa29fe45c54cfd0830c53250b085a7632a28d4530c42c7281e434a263fcc533c4fc42c628fd514c68a193f30a3f50d29433cbd8ff31a67c236d49b12b221644c408c31830ba18a89ade46d9d0b333e32e8d8a363d452c2226594c1a9e56c44cb797b15228a5ed0b0a32f67ea76beb3607fa7269c8da8a654b282caa290d3fc8b9522b67e8978394549b12b641a8a28a9da1619513b515431ca2da858648790a294a3250b3f569644dd)
)
)
)
)
)
)
)
(br 127
(br 121
(k 8 15 0x5498a4f42d25f85993d24a28a529922d256d2338414a8694328a4d4db1c616a16a2ee63c2aa1a1b348cbd9daba89eaca0c13b457a8a1da21c1b3624619da0f66896a1863043489f1a2788788b91b657a6a091434a285690d2d42d4cd2a415b2f6b497f17b4d4b295e514768cd38417f13e86923384c552c2b638c769923c422c2d8cf21c2bc20c50a8216a2bc71a465ccb70c2a963b49287696a3143342d4d11c23b5230ed18a788ce0860b54346da822ca16a9e8c52baa58f11cd3f01820f2538b3314669da2a46d9e215227a31419a499435045b9353b4b496a0b516e53c494b2a86418f10b793f314a18a516f2b6929c22b653c53c3ca86384ed0831e21435bced19b3853548c3844d57b2fcc7)
(br 118
(k 9 19 0x1591f9336684c2828da13aa614aeaeaa08514439b3186e19e21752baa094f48c48c2daa0891b5e66cb9a7e5ec282b684f82c98e28c504bb5152f1410c929e4fd5d5843c4be8ae89198e2da6d5632dea095b5d412f18eb9a8a2faa7a361866ccae98903fb66504c4aea46d4b3140d897ab08c92b25053d2463c43364fcf1246b68bb8d98cd9b31fc5dca313930416ab88bd14252a9624658d6f05a99148c2d56331c3c45297146d751f514b5047549199b2eab698a21a5d46045197548d950c71ad2e2b985c4c7146c88d685dc788c379cb7ae2a5a8aa18b982847f15d15d192564b6941214a361428c067a96409465688908114b2eca151418552ca092328ca51232965fca08be8c2a8252c48ca084f8b0a82428690f2ae9463622b5453140c528d410b5b0a6552324427e6494115d2fa504a5820c81514a314a48c37491b2a4e8428a533428a528c513948c315411452fcc738418e5d46290d2d422c2f66cca2ae65d91b3242de4e4628b520c31c4593d5042f48684f04392f2645985e95a294c75cc0b331d73274dd17e5b89f9992ba5ecbe94b21a27e504a58bf27ac28ae82463f9ab30ca086cca19231fd7703f9773125ab02a58c7236baabe17f366638619312b613e30cc109f3145d420451aee102cd8366bab72605891892e2988c32d54b0cf1124c414621c571862625e9e2c88186ba98952c312a597650834e5a85a9c630c186ba946a58719b32decd8c72fc1771fca283f8c35d54b13131c5d8518c72fd730c7ac63022d4172304910c4b02644bb946185624cd9771865aaeaa593b29e0f11ad0c0af2ba97f2d429c674bab6e2627ecdf9c31fca352c63a869180c896a3c83397e6186cc91aea50d77176a58c757d35)
(br 113
(k 9 18 0x56ca0b0a664b0a1e4fc2e4b094352c5845d485a1e57ca59a232a5d457c6d4549952c4b50ba8a32a4296a196b106162af9752d42865a8bb1525299227e4eca59b52861d72fe5a4bcabe16a175432b6ba9820f61952d62995b2945acb690a70a1a2724fca58a593f3246342fc8790a86aca03457542c54a1e0b550c70a962be9f852850c5494aca8c995b2ee48c9faca14b2866083f90f48d75434cd169057d4b27aba87d2ca2150d5740a5b12634c08fe1a53d14b27abe99d1892d627e52c2dd392d686b0a1414fcb190f27aca843d3d15e0ada1a21d392f65a4b1b0a27acaada0428872bc608a96155d0dda7209e8db2a4668c12823f8668af3125a97b15d3ae51a7e17b2be10636c578c95ad3f27a31257c6195d1c29c98f43c181585890c33aebd82bca32f62d54352d6537413f3254316e42c574386214a9165574859930c99b9386429461e917e36c2642b9465495d27d0f2820cc9528797b35e9f82d8ae9651655b470a1e2da2a42645b28c4396317d3826acb2a969c85c42e96552c9fa866ea8a2960af2722b4a713d21a2b4a51128792302c4ad43c1165697e0ad43d2308685d43cb185947d15a30d4b1465a98224614a48c578cf15228d3938535)
(br 92
(k 0 0 0x0)
(br 120
(k 8 20 0x4389a9231661fc9f0bf30d250872d42964389fa7a4bc5f97a1621a916230cada6a65c8582e94b57d3d2821624f5390858b12723e82e97f4f5452d628a5bc9f8bb9893ea548ad8a315e5dc87a6a21e2ccc34942bc4390f14653c152928548faa284896d10a2cd3510f1462e98a2c65cc5189196230c2be58d0f15f52cb795d4f417e0a11543e90f29628cb11932c6bb8c34d5392d65e99e2ea2d4af9430ca9869299a087962598c90a1a3643cad982182174caa7e16b2be296564afb0a4285d5311d40875d40b621c7f304ad8cf52c58c858b30c113a2cd3943c50c24c4390b304c74d4bd08507f0ba65525334a29b62365ac17a2155b2965487505fd5958cad8aca7e5ad0b0ac981264548bd50c3025f55b2b25b5952be189092304c5272ae80c379c98b2a13e30d7d42c30a2050b6cc30cc797327eb582b4a913e344408c32d6bd8ce9f55b44bc6198a2f65ccfab2613b5ecbe96d5fc9c943514dd)
(br 186
(k 0 0 0x0)
(br 109
(k 9 18 0x5a53d26a51415b31d3f2ba31497862a8a52c9a90d43c14a56c5845799e868cd27aa082cc52a4a5144fca28a52966290d0a327457992087ab65a4bd21a183434af2fc312a096b2364ec6c4584b6a1e5053d05e9c242caf8859632b62a4a595f2143845185a4af8fe384858c71463a8a917aae8a093b435850b69852fab193b2de52c878a094b14b29ed9857d4b19353d1b15f2e65056b0a34ed5d31458cb793b2964e432618eb1b2aa195f050d69146b097d28243ca584e4b4ab652cafb0a0c7584d990f2b6caa7a5282e69f93914352cd591b0b990aea952304654cd09f1862cc52c2958309333c2147f13d3564f8b32a456c8d95d0c352c9f95e13e224bf8a13050f087a7e46c0fe87b021063049c90b57418f214aeb12a5946042d93146505bd19a9f857ca1a366253914126250cb9ade0a32d6504c5216ae98e312326a795f2b232aa193b1434e4aeb1ab2832e43d730d158ca909895e43c6196318221663ade17164c9f89f90a4ec15e54ade10a5bd6916952d4307096d5f42a45d14a214644ce854b620a928628c93192608beadab286f4a94bc61a363265c4b9828c578c16e4cd85187727c6197343c21e51842ccda1ec997331d6b17d2ca1c114652879199284e10af3fa46ca595250d39514dd)
(br 110
(br 162
(k 9 18 0xf699d09e98e5c4a91ed28c16e6c428d9d2e29f97b2149d81a98d27ab789f963216177216638af13ec996f5a41746acb797b2e2645651773c6b4a960a31825ec4c4af052b0687ad22e66e4c894136231aed876d7321ee1824c3b8c7382b98d997343dab0c2b2a774be8c29435cc628be973345630b2ae6bd8b18428a343db72a433a5ec9f9b966c2bc4fce085790f3459718e35270cd58633c669d7b0638de85ae613f1bc63cb299d5b46acb4af6c1831d0b2dab18689b917132a5ccc1ad2a182fcaf30d6f4bc2cca19713ea18e2a4a52fa03a0af764850ba10a06ece9b11e450d4b03728d7705494a2863b21753d146bbb7a2ee286b88a1a96575d115d35243ca59910b997d2966ad99322ce83242e9523145ab62305650b18b690a2f65b4e1b7a54a5e2da52cc346c5c4bb9730a510a33e42d7319b15d595930594cd8af64cb990a19ca318638615e28d931864fa1e0a364c14ac18a31972164f99b43cbe97331c5742fc6389f5f57b5ac2ba3c8da95d594a08e19832de9785294614666c979b31832ee6ccb1afa2c6a094b0bb89f52c97959282634aeb8270833a549a95f431c5191b14ac894b5ec372784e484f8a926470afa5956d0bd9b32c6be86390670c5f96e50d39)
(br 178
(k 9 18 0x7f3046383849797a1fc2f4c11925186396e17e1c4538b31921145b8c72a43340e22cc4fcaea1654a1e152189584a194ac6850c6dd2f173312b0a7e4e456c5b94f2868d8a187719ea596a09f1fca59df23621c46c43a5e5c4a30a10508932dcb531c8301d44f8ce92f6dd6f2f6574c71432fa4e4a7a362b24bc98857471216ad94f43c0b621cc7b12272bd85a86108328d4352c570708ca1662864f89199e2dca90c33045cc8d94211b2965cc8508a12f23642baa141674d9865182ae99210a4e4214a11823a846cb799d2961e41e9396f418e9c99a2c2c688509c98956c6ccc4a968784492f19e5c4a329427a28c9c94a1fc294b719e5a95e0a5af64288d87925e5485848da7e0f2a592f43c52cd88a598121e5ec2b91b1fcb892f28c60821d3f29e638b993112f15e8d828d4b2a460baa1433323329fae652c5848794f2fa52d1b186304cd0791422a4b50a5b3a27eb59892fe3055d3142da634b098113d4e53f043a7e56c6dca1b1a604bf94f46c35630cc4a725cc98941276bd89c83f98627aa18d9af6a58a59395755f)
(k 9 21 0x618a352d612b66249893b16921e294a5b6a15932e57d3f19350458c518c352c4bc519615ac504ad8b72b252d396145642c29f9396158d0cd3265fcc496913f0de8c516a3256f01394a2d53f04158d431636cd610a92d6ad85a54312f5ed596545dcc782d264cb193f50c20ae62fc5a49cb36b090f2825f45acb0939286ac82d2604b550c34a9602dec78a550c7090b366b09595cccd8ea99350456d7d6545ac9c8e10b7afa66c9c9891c225eb4ab62d2a08709b352d852be9e84e4c9a8227e64cbdab253c25e2c65a4c09932d64e53d56c27e9e969564af94f6144fcc493d33aca8ad9590b193f724c98cd504c55b428c598c117727216133e648bd18243842cb59731823f9463a8cd97327a4ecbd842c5b89f9c26cc855842b6bb8c346d95066aee624518b4a9618258d4f01e4a794b5ec31db3312d68548c1216624a793b5f45f58517a33a2c6d9b2ab085b85ea3665498afe0d79736545ea7e5ec2bebd9414ed6b3155d)
)
)
(k 8 16 0x2f2a189a8a52f4628cd169434c48644509634fc6e5392fa0b11465f4ad18a275452962be1256444bd6918a25e64cb08e22d25cc5088a274312b092558d3f43458c33c3ca729aa1e1932fa296c284bd632c2ca9b52ca8684359d5741ec528a1961654b299a4026253d5041461e4ca9652b2b08b19732825b4b2a5e0fe2e651a763aa28cb2a9627e294b2a860b9ac25b4ada7e5f44ed5f29e16528d4349409d294929465a53d0146b9a4a52cad14a0c29e89d514c91412963060f453d2f0a327aa294a12f07a529455a45a48788d92514ab1ab6052ae692858ca515231d0d1b510a494b299a3d815ab9a4a4344584949a95a2c6529466797e1b32822de4fd89614c69950b794b3154336a32ab5817a508790cd56cbea7253ca189d8b18af9a16056d2c29fa4a189584da9950628bd15e2cc64a764e5255741b94e44e563564af831cdca72ad89caba52c2441e4beb3a6ccadafe2de52d434d523)
)
)
)
)
)
)
)
)
(br 135
(br 120
(br 154
(k 8 19 0xdb0a64b8552464e95d022cb3123274c7afe2ba63cd597b6ccbd07d2da5a8bb8cf2ba10217c398c30d59bd0bd7f4f28fa31414ce55f430ded1a96b41b661b3a17a2ee629731b32be66c2f4728c538ed0b3aaeaea2e63246d81aa71d9d18ad0839458aee57c91b02aea4a18663c05f2f46299e30c4e84e9b6bea72a5835462ada274ae8614db4e48596b53c2d66a8a918236c2e63264c56d3547d07d5f427c5784c5b9354588c33141744c8db1aa728ac8bbad6314d0973272aea8a3622e69289f1ca33a494c33363366d861afe17718627d7557c0b366cb998119e57cbd24a1a24eaba5653d)
(k 9 18 0x192a58db2b24fcb99aa15e2b4e55740e32d57d0729755f4c310a27c6d8215753253d0db29e2b430c1442ea4a668bd0618e34f46696a37423c4b89313a30c539ca1732965a53d2140ae334ba89d24acd9410af95d4f4a0916a8a61836c918b5494bf96b3243866ccbaa7a5acae92533c5d4af95d2f56d0b68b529e2b5251cac481ca2d44958913eaf98617357cae8e533d7b1fc56ca596d2be5744bcaf844d9d1865f4bb8a0ad6ae9ca0b699e2fa6d97b2be9e9792e20ba5f55d2663025ecaf879cb999d394394ad5754b29e928345251862f22fa9e95d2d627a619ca12525e6189f2b433cc78c7a5e5fcdd514a90246578c352d5d2e24bcb69390ce971274569ad06781c44ea4624c648b319ea082c45689d2bc39a7eceaba6a86cc1342e97357458d6d33c978c315aa283c89f94b33c6182bc692c625e27cd5186a29ba33437412c5d0b999d574a083aa8a618519132f4e53142be5a4c0aba5040db1864c5950991b66a9ba0db18627cdd0a916a72afa091132224619ca5680d26e8d513edc99d2e60811b63146a8e54cc718f8ae6cf86a9735756b0cf02e9ba4fb2618a354408729ad1025696d5d545028afa32a5f5591632b239569056c679ca65563504af8b1a7e2e60a913ebe973374b48ad09915a72a8a06385999e5a8ad6642d4ad9a26145cd5d0b989f126af9412ba5e8388990ba36c5e9caba8be92f3062ea5cd5f2b2574a2b3a0bd2baa09452b6c9823c5f84358c32a56ca097d58ca318617a2faad95d2bebaafe9e860d4553d0b)
)
(br 112
(br 159
(k 9 21 0x1651ca3795f06e9415745756d01bcfd48c4fa1a2c692b9219b71c42cafb3e58d5b05e44e9633f4929b615d3f50b51460c2166d8c558d2f14515b5940a2ad2324c8b4228a998c55dc3144794f1bc514c193e8584787338e1c614c4953327c5dd0b57c0911522c4e32bcb199e0a30e65ad7738e30233cb692528ab1a5e2da574a085ad772be5cc7f02c25289d18a3c9417245348c770c52662ecbd87f0a298327d0b0ad8de06527c8599a1755f0b5aee71cb1a5e05b486b725cd773dee495f48c2bcb199e138328b28f22fc2fc4fa1615e2fd2306f10d1fa35472838c509261ec4589f14dc90929b65dc5750b51458ccd98356cc70a2ae6152b1a5e1b8ae95f2ca2ba434b68b09732ba4e8b695d42cac9637245acc190b0fd24a5955f2c6ad82c67e92536cbb8aea16a2824a2898958cb9a5e0ad42c9192f010c70ccf946b585325e4f8978c617938caf92f33c2746487f48caf019eb59c618cc19232bc9787f12c216bb92f15e39842cc1b4224c72462a4633c99ac63b88e30642c6bd6b2be24a1893755d1895b4acb921232be58d6d1df2965650d12317e58cbca4adc8af835a6bcd08d2aeb92b98e394f59442c6d8c08afad691828d814cc214928c558c272679af5cc5aca7977216b28fe18d15e64db92ba5cd4519c324c09652b210b0d2e487f15eaf89f0af2e6324b199e30671ced8d0ac65652f0c19ef2bcb183546e9252bccf34e2ba6295f48ca7)
(br 167
(k 7 14 0xdc87f3661fa27c728ad1c43726ad453025750b13a17d5146155d5a40af216bb96b2d25f54530257428c1b628d99322a2aca6e8b486057d31a4d4532ca1392d63727f4c8a2d3f456a0d0a1635850a92725bcb4afa1836d565514a51252c25a4dc8e5069cdd9b1326e08e5604b5a6a50523)
(br 160
(k 7 13 0x74c9796336a32667cbf9832de6256116136a56c6285856924656c6796b3957d16125e5bcaf8b0a96c28b58b18bb9232b66a9fa2b56d02bde32b49996d0621642faad8a52d27e85a4d695a0f67e97d39462a8a1775146195b594246ca8588a316b19a2b4af16b0472bc9d2be6a86a8cf51407113a2883c8a333cd528a6284e4cf1121fa858c95955d)
(br 156
(k 8 15 0x17f0aca6a314312ad8bb94b28d252fe91814512c717d4a503889f1525685698a67846cc2b1e0a517a11489acaa58b9ab215a33652c6d85288b15a2a469b1e22a8a08988ab2ba25742ca1e4a115a34409f614638c79a259545294710a5b0a3145b4aea8a4e9ba1024d424a1e4a51ba0a515a2a4dd514b289aabe33c15aa296556ca588a28ae8809f2bc518c7294b28d13749a8614b6a8a2c49195f3f4716e4091bc6519fa1ba1bad8a8a03518a1f4cf5e4ae95906ea8a2f4b69612be5646295d1454d463d232757d)
(k 9 23 0x3946e8751aa1b65dc4f8c359418a6795f2fa0cf674c902bc6aaba679ab59525165028cdb22e579ba39445d5b0b9a2e3246d94a5e51b0ceb0abf8b28c496537467434bae1653745f464a4a678c7afe6ac5f43287907a72ac218f15f5f5612ee64c2f45f8a718931e19d48d5f33627c15ace986c285298f354fd0fd2c2614246728cf17736667cd530ace88dae6aead206f0ba2845889d06389d146cd85f15d332b28478bf42c60c5f8a345d5b3f42bc4495a1fa2b64e8d10bb91211cad39416b3f4ae89d1e4d50ad2ba16222e3d89f07b5dc36c57472b3a858c33f41461bc85b4224cd55a46280de6dca30c92fc418698d52ee20d170a12bc64c4197715e4f8419650fe1653244e95e2fcdb15d15e619fa32633ebe9651b70ba3140dc4f9b6cc8be8c9b721b75f4aeb2a5fcc7b42b586d8c72c62bcbb8d50af30d1b3745dcb297d30605a58317c42c22b8ed088b88f20c38c4193e32628caf3f41913262a50b1c766cb4841aca7e8614b49fa429b633e6cce38c50fd36cb2afe06458542c5889f1a15dcfd31a9285dcb999f17d6b294294b280e88563c372284684c90a313ebe98f15e568c50c92e65f55d4942da24593176394548ce9735756b33d4516f19e03c9b91465ccbb185214354b2aba0a3214db37472ad61aa8d8324114a12ba5f4ad1aa92ab209d2dac1810ac197316d58cdd1ca5485b415a6b5b331a5b5b760c215732ec32a6b563186b7a5e24a0ad39442cfd1aa0a92ee67433ece9735acbf8c5236be8d506a976215593742ee7446a89f45c6dab60d137472925052d7716f42d9d3666457d2943268dad2a2a662fa6441445bce51933365f472aba918a517d2ca17d65cc999d192ae99e19d2fa574c0af2bf8644fd2d60d08d52eec28c9aca7e96b2942fa5b4aead667a8a0dcb265756b56535)
)
)
)
)
(br 114
(br 103
(k 8 17 0x2c258cb29692be8695d19325e09e19c8b8971662a4b7ab619f42cb297b584374a0aba1c31bb6dcbd90b5d4ae8a957d3d02cd692ba8596f56485c2ba584a09522d6858719735dc4b18a34248c6d8dc95d42c6285494eb182a4529b63145195e9f83669e9132f257417abe834941574c55d457d6116315e928be95f173574b0952a59059058b34bcc996b0409523545280ae35471ac64b8c31660ea160b318628d0b1fc0a912c58cc33262cd0b5bc0911a45d4be9320e8264928de36c2eade62a8a10a1812f211315e29461bee644bcaea17d2f2baafe1ea965746e55916f0e32c6354858c30b1b1e45c858c35bc6c5bd5d4aea8a5ad35)
(br 106
(k 8 17 0x5cb2622e07916a4b8a314e859692b45bc3896b26a4e95d0c29912e4784ba9852946149d0c797206a52ad20ce94a23c790f4fd0ad1175bc4995d34c15a5fd692c2594ae88b88baca57c28c322ad8a317e38d235dc12e2cc79146069172c49652fcc308f2ee30d6314e7e86a4b53223ba1fad69b51913aaceaf207916abaa8a0b314e2d4fd594aea6aa585681e45396b2b50b13503a4e9692ba34d59091a1a5740f2668b517a514b495d42c594ae96b0bd16658c5f8af36c574a59c948cfd4fc16a34d452d2564af93510b0e26156553c594ae825c28c9117aba83d2b6296296adaca514ae9fa1752ba918b334d41)
(br 97
(k 9 18 0x16a42c669690919175f4d38ebabe1fac49651d713336c9184c8d0ac2628644114598f2528c50a514e568bd3f45bcc49b9322594a901e87938e9186ed7d37abba6ace8929351fa57c2469a833abe8b55dc299857dc999315d4336c48ceabeb0b9216569cbc9bb15f29c5f9ab26632e4cc6685f4b29357ddbd1bd5e43f44b8bf2e5751f715e26a9991314ec484492316629d256cd4b1732be6cc6747e95f5a436648c6e98a2a45dcb29852e65a43f4dd15ecb8366b48dd57ca71c6a587e96b2ea988719974d55d14b2162fc1667e92f2160fd1fc97ac2216af92e071166a596f14b2be29657c85aea9e90d30a655b92ba1df52cae8b092f2cc574baa16b2a8219d1324b8c19661325280e25f8a70d393a4b94a2ba568c293105f262528752a4295f10a9204152be8dc9ab2828b9650a712ec1ade097294b59727e83567e8990b51726846da4a1faba89e9464b8d09331325d476d2f1465396b42c33a6e8ad2ba594bb84e8af086374690988a93f475314322bb9310ad5d45756b4d54503022ba4a5fcb08494972ba2b4b5a8a85892a6a4cd59)
(br 109
(k 9 21 0x17d2ba374594aea824cc9f94f0378e659813a2248592e59448832a825e8dd3f40b195d29e8592e27415d4f49f94f1fa4b86f244bd0aea7a5049962425c7109d11e4cc53c99a16af80f43297a9a85a4be8b328c4982ccf790d036684910ba4b81cca786e9664b9320d228c9d05992219456c132399662824e94f25cbd3144f41cccf94f3f4b5825c7333ead85325e0c19c30dd296d992e398ae8bea8a52d9f0dd32289b3a33e1bc8986514f45c052a42945e89eb022462cc4e899314af9351412a4d59721322044882c64b8992f4a305f0ae3566cc9996b53c8984b89927a4fd9d00a5484d43a86f1264b9660ae57cb90ce3f87e9411064d448858ca28b095f25e4b88f42c19f34e57d0b29e274973f43724ba6a528c510b28262453c9702b92f2945eb021ba75d5d19a5185d53113248c4949ea162ba9a972638ba8ae889374a093315d1655849e94524a4bca90651ba2661dd5f1323f85f4b284095d5046e9522d24fcb298918f0a928a4e92e529fa0991524b8654d4af0a594f5944fd5d28231e9e88b85f33e58c53ca088bb7663c1ed632941125295e0d25049d15d2625a49989113a14a2754127e5e9fa4d4bf)
(k 9 23 0x32e12e35a5956f17e12e2fc54ab61351ecb2926a595916b24aa7865c3faea2b653d6530a575410cd2ba1a15d45dcb1afa63ca08b497757cae85aafe9e858ca098f56cb295f2d69793326a2c675cbb8cd27a4bd3f0a08573f46696b53c244669810de0c18a3514c09352de5045714520c27a419b71775952f1db57c674af8c99652bea0935141655750afa7a25ea0ac24b82ea3d912274b300a6b1b2633497a822c6ac9652664d42be9e9654fc5d4c196307964c5d52f514a70ba969282718b304baea605632c22c25045ad5b28a518605634bc8f04cca32c229cfd2d6a794a2c2604668979630ce95f1c9366a0a7aba85d5953b6674c9a8a4d4a792e0d9a7a5157518119a9794e1722a48f05f5a12be2d2334af9412baba8334f429c929465ac58cafa5e4cc9a93f16b53cbd24c5cc4e99d07a0f2568b50b19832e65ad45374604584dd4f42c625d755040afab62cc329774f4c8aea53cb5857d3d2829797a4ca1628a5642798119a1c664c64c518ad19aba98113d302b496f16153c970a2b264cc4bdb328253c8f15f26a5748d8d317918a1775d4c997317e29c2b852a6628cfd236a595916f2d21b53f46990b5d4aea8203146928c538bf3f4b59b353c3665ccaca7a9797a2bd17)
)
)
)
)
(br 113
(br 100
(k 7 15 0x18510233268aea46c15a5754503059d09f5f44c4518c152cad1915b4af8af9b90c358ccaa7a575754d422c60822c319991a25845491b4f4b5294574ba8b285489f2eaafac234d0d0868ad4d44b853caea6a1748697642c2b45290d28c699aa0294399652a45da8a146a7ad625c608b290b13d57d610bbabe45c6a8c346cdd)
(br 106
(k 8 17 0x5042d2ba9612caa5a1a14b0bb5059d5741ec2bc3393e22c14a2444795e6d8c33561062bcdd850497244448504912ec27c458a5176588b51c42bc2bcdd9b622c5b17528a59452c22962191435b915d5a45ac919721865aaf213e2ea57828c5d93e25d45296c79633f40ad5d4c29892f25954b29e2da30d450c293929e634b29fa2b28681b95a058c7d1fa44916434b51a21755147e97217228b723b67a433c9883c95a2e45aaf219e36233cd5a9657cacb1ec8a6a0891ba4f84f9312d2375170ba95b1322e457a825649a94f48cd316d2d657457430c9719a6d85753f3450b)
(k 9 21 0x5a53d28a2ee6699f18253c34429ccd0c08afac253cbe854a827e96505a9a26141027ea82ba93501ccfd19d64cc7152a294a16a14a668dd2c24984f4dd2642be7e8adaea574a28b59452c2a793e8584f8b508125c52c21a19c7e9622b48b13d1422b4a910d44cc109ca6a2a4194ad3446ec2ca38abe07917e389fa58c514608b542cdd11714b5e417b5d55f2ba5650b0a92162d4baac666986146284514a930a14213e2bca90a90b615d53c61a16296c7aca15e28c2142a952ca8226c7aca1ec6189c93e182284b28c33f40673f4ce9522d664cc113285a8a6e8594329455f463d6914212e27c514b094b29e30cb29633f461463d6518f0e29eb1213f3f4b28b2a9e32621454a8a8584fc9caca4f55f374a51452be4f458d4b4d42be528852725b49a8b28c352c28c5783f5854e4dd4343f4548852c42bc305352da0a294a5495f2166e9a218f2c67e90b0a790d5e49e8a5b1e2ba30d0b5946e4ad97d19f1792bcb1a7e4cc585416544f4cb85055f2ba56ca59792c67e86094142d753345c9b615f15f2a4b190b3445ec163344ad52c0d12b5395653508b8ad0ad2da68a6a42d452ba0855d45953f3025745496d09fabe2a5310a92ea57d390c12c69a941434574b290b2ee19d07f372c7ada1935dc61a16a28af82d98f2f6b29592165749eac228a16c29456cb095d28ae88528b56eca90b557d39374cf)
)
)
(br 105
(k 0 0 0x0)
(br 106
(k 8 20 0x25c038a8a53c57272f683131a2b64fd0d045c61a8a56ca78aeb88638c25281c44f92e1330bf45c85a8a13e9f94b21413e3c8fa6481cc4597e2e61613aa1a4a2b0a52818c9f324918f24e85954b2725a802d614c69652945a8b25748905e8b325c2d8cb98e06f14145caf8c19652be39b8e2d2057abac9a8a4c49c94b356d98afb3e58cc7ab618309f15e60d9304488a4ba8a0c92f2ce97357458d6115d4c41925d4b194a4c5351452ba9c85188917a2c43b89f52c25c4789f15e28c5149cb06192b297153c23c398c700e94a4b86193eb7814a2749c8e6d999f29658d5b15c64cc19630324379664b8911462c45f85198ea280f448a8a574ad8dd4c43723c8599929a84e89192e2fd4f42c294579350624345d4314da99d2da25d710489625e8ad93116286a8227e32825cba94a0b64f8b116612e5183988f08513a4b95e6482945992e1661c45f93a27c25ca31126ea666d8b9)
(br 109
(br 177
(k 6 12 0x13a13a13b4e1dc2b6548ae18627467c0ce54b66378ef854a16305d70cba963049e8c4b72d39ab23c02f43f1cd0b2b64784309a8d995d2b6c49412845489d20c0e6a79412b615b7858928cc70bd1921ed8f)
(br 167
(k 7 11 0x2ca5a4d995d1a752cb798148c27e574c094627245cb7b56c18c08b28715e44e8d9945192274570a2b725aca084facaf3969356306594249ab5bd9305e4b6b726bd830d399760cd9afa356af85b4629396e5891ab13130aaf8ee0bd14a60585162334988dd15d33)
(k 9 23 0xad9465cc57c1121d4a9052a8a1dca098a0c228cbd42c14ac197314214403d6f3245145e8c918a5cc9d02e660c3f5149aa16504b325c69ccd95f1fc46cb98eba665f827c3a90a13956caf94a2b61fd650631462ccb2a8a19b0971524fa8a584ae95b27e0c9902428652ba5d452a82594c90a296927e428a9302574b10399731669e933052b2a194b2a822ba56cafa7e5e4cd09987f4fc2a5453042e62b95f3a66ac28d3376caf0b295f336399ab3220c92cc0b375c8baba294b49752be39a82064d95504baab69993126a141302599832722ca504b48284b32e66482bca11122ca549baae839abe9e831d0b3362cc5945995e0812bc4b8d68734cc2bc4bae615e599922c414a324508a925c478853142a4c151443e23c69c7f2ccb98bf07717e23d3352db314522e2ba0b696b17c9f11ea293f42cad8514ad856ca598231e42cbd17c9704b32a5fc6704b9822b6548de1412723382ba961ba644a08711920a28aec9a164b9460d5a232be4b8963d8198af89618f2be2592e28c77145145296d395f23c10cbf4cc19c218c70f629810aa298925c56d5f6cc32e56d9320c31ead9932be4fc494ad9b552d23042c4189666c9192e31c51ae62f205149f88656c4b25c338608ee23c5fa665cc296c995b48c371450a0b1e66d5b13f2be56c325413129997314148caf67c0a1725752722d2614988dd5743022ca312c0bb667dc30c28b29ba9e9696cc6857317f27a45c5959b0e0b4eb9ade05fcd9b7ad395f13e3f9172de5cdab04e8be989585a706134ed989889f1ba6155f4cd4b0971222a45286902849d0ea17c9717119d1420b44eb0a528548c514a5999214a2cc6296221620c0fe194c90d25cc9d0c915e274a10a51732743f9026e84187f08612e488a93054505d5970fe918a5ad22c257dab09ea96dc8cb9b35946d465cbfaca3285282949709a1a42c98a19545504c3)
)
)
(k 8 17 0x15c538af09d1330e64b94f29615e25c9997e8b8e08f609d15a2a497146342214afa7a0ee5f86f4429852de2a467cb498567467d6b326a29612be16620c5f8c713357d3f1612ca5154f2950b05f4c894664d450a30d25843b969246a793d0549714ccce8c50b6a663e8918be57c28c9e8b3246579924f82fe6ac51ac22c65cd690c0b0a9e8b98a35954b0ad5749984354b2ba9c8d0814a274649024b84e8a12ba4f4b493e14a4584f9390e6574af1e419225c4093e5184cc4192e22cbf514c3)
)
)
)
)
)
)
)
(br 151
(k 9 19 0x17539e0ed1c2b995f2ec2047292e2be578548ed2a6324b48e15bc3c4a2878ac63243c4af36c1ca708b097d1bd514768a298a2ca272a29c22c65bd6d2d26e827e5b539374c09692eaaf8579923c51b0619131732be53d1b1466da2e1765949281fcbb5142ec514bf2bedb82e6a296d2ca6e8a29412fcaf98e2e611720cd08c50bf31d4524ab78cd85fa8a2c6a08b2abe9f8e489e8334975a4adac61593d650ca092e5ec634c29695cccd86bcb997613a314548764d3906568c2932b1a8a36eb29ba173514619432c61832e6a285b983504a18c297d58c13206eb98529b6a28b1a866399b3756f027ab19591b65fcdd5a4b2a7e18e2ca5dcc1a7e5d55f39419e29c6aa8a1624f4c70c51aa132102618cf1aa6e8728d098e569f10c68dd33d3b0d515a42828a5dc5e8a630c654c698169c9702f4931864b94e040985374668bd1524b97e1cc33c5f4bf28c3ae2fcdb16263a7ab18618d506345358c6199e27c4c42c46aa2650cc75bc192a296b06eb225a46153d58c3945a4c8a8aa1a7e78a161c20b7ad2869251b605998ab79aa64821ab4941384bf16a28a2b46693d3c45bc6695b29e15228a3545995b5bd41053c6a8d15ec5490b5145bc85a7a2f6929e26382a4af25c4346690b1b615225ca183b897302b49921b6334116629daa083b457a8a33442cb98af4f4f14fcf3)
(br 159
(br 141
(k 6 11 0x2bccf96904190e2bd5f34e6d8b50498a70b4a4a3126156d4cc1bc5789f38d5f0af98924cb78a766cbf057ce32fc4fb0616abb8374588c917eaf9db053abe2be579b653cb7)
(br 133
(k 9 17 0x1c67e96b0b19fa595230fd4cc0d5104999c21527194616514a514e10f1354bb14514366c9983546f1b61049997e2d464427a79879b0650c1b63096f5159b06e56b2b5af3c426616c2cc498f366dc717e67cb1a822d678c2ca6e8f150cc193357c57cb69631ca0e52d62c42fcd5674b1aba0c53946a8326eb8e51467e9b638d6548cc70574b095f3f52305752316660cfd2c6a0875cb4a8614336cc18c1abe7e9ba0a550436d5f2467186a8918e33f4bf14527a78818e6a93d3c4649413cc97133011a466394306ad5d2be314dc9fa2d257d3d0f117ea2b3e14531c14614c4b9b6384788f317e43b8e05292325c999fa1fa3056516b5154f2764f87886db3613d2caa18fd13eaf858cfd2ca918324918db0a958c999fa19b5745296527ab08f12fca714f24635448d5f0cf96b31a6e8d51e25a476d5f5745ad6d15f4f4a28f333c33a6e8b30831b628ab18531662c6c9933504574638b503f4970fe31c3a8b53754138c33a1e4970fe6bc1e5450fd19359421d5d19a30664cb192ea08a096a728f30ae9b6354a78a0ac617707f1faa7aca574e51831b964ce348cb7)
(k 9 16 0xceaba15d5acb8b6a2c2ca94b14b3263f4634b48c71b964c4e47ea96bb86057717716ec994b76c1fa0fd724e12be57b8e16b302ae95f0fd19ea5b3e32e15ee18b097e2dd3b6ec18e27616a31c71624dd05b8b52962c4638e2868cd1da2be1b6728b71da35470abae8857ca5961434674afada1aaae94f16d2bac087e95d21a5dd6516515f43476a76bc8326294af29e6d8b11ef29e3f411e57897354b71892c252caf84b29e678b60ea594b48b53243144b8bc95d13a1c2578724e1191344504ed10c82c1e44b8a164c930a519a1823356538d230c29453b4718a90a91fa1bc5788718a9196a0d51822bc5a8b15146685aa7a28a92856d5d28a10e27ced19a628a93c42945697b0c92668694519a0ed10c28a575bb2d2644918d3a96718324a58de5ac43ab61525c4ad9614ccfd0bbb425a4a28db0e31aa1dcbc864969514b795b10e578a295d19a5046d92331c434c09254cce12fc2d2a78ed1410e11da45a762463245a864d231922fce1034e4baee53d413b49307e8b550464857816cb93f45aa4671828a7ac5f8e119aa0aee564a7a665b8528ad16a5143c4918ae90d2da4383c4872963394f0514ca879574f12bcc50ed15e5dcb70649452a49733cf3)
)
)
(br 139
(br 105
(br 87
(k 7 15 0x434bb9923542dc6a99a0c529c99a621c152c53ccf98d2b24e44354b5bd230a793d16a66912029966508c90b32b4b486510a334868d507e9952145bcbb94b1629a8cd0538a31dc599aa919c203488519a2cc9f0a128a439c225c6a899374224438685312d61d4919aa2642664393d2dce5)
(br 95
(k 8 17 0x18f336a594515c66cd78e61e35ed4f07329e3cdab18f26299879d4b2d257c9186ec38a8257c684bc83425d43724c4fbce6fc518a752c69c0ed4b2bed58448b90772d262437262305335dc28ae896923652c3ccc11ba57c7373c1e6a08aea8a06a9e6cea9609352ca286aa3615a354fd3747e4d09712b22e2a793d0d0a363cd4519d57c335755a453ca29414c43cc2d676a8a5d45a8a2a1621a3f4b130429e7e96b2ea91b3e15f2eaae8798e5504ac94f03b4bb5d54505d474d4519a21ced1ab1da5a4f38cd3cc930e5132354a705713e24cbb52c2ee6acd988752ca28d59b32ee798b08fd374514e59c69981ab394932665b8bd46c97)
(br 79
(k 8 17 0x13d17d2d648d750fd614a28919aa2d65649198acf82057910e0cd18acfafa2d2ac96b0a595d67d2319f6fd770c50c254cb48d119a2e26aa9e1ab29e28ccf99b1e633e5bd5325c4d4c48a10428be649822a659852c988b3314ba93d1130f32ea5ad9f33633e44d6f51428a25cc53024c54f5f41c4438cd1aa29c27a508629755f4649820c954c0f24893319221dab3364b88d93d28698abe0a333e2454b14b4e4b78648a154d233b435415a2647927a296515131452cc514873b4669ba1333749a8790c995a264ed16205d354768dd21c11248cb10d23b48599a04392e144d51a2489c619d19a354a28ed21c3890b0852ca4cc16e2a46a8f221d4508528a6ec3c88717a769ba14b19cb78832cce1)
(k 9 18 0x728f31523c8a70a999b2163cc9716233667ca721c3985149c95d2c2cd90b44c12c89821d332262463745697b2266054b79c13c0f8a5b1ee78614e1132324049bc6bb9531c62790e29689b3e10e4cc7e8bb83667297243877354858174ad1ca374bd0ed1fa6492e0b49314cc872f612ed99132dd5f17737663c918ddb26296644b48a28a2a96dc9651b913231593246e784d5932960ad64cbd932296af93118af383cea596964c3ce498f310c37b3e2a61395149a8fd6e44c84c8f35956f0d984f24c4388112354c50c3c8a302e9351223f4b797228c870966a90b17d1ca5a4518fd2de374bd1351da6492e16939ed08991ab57c236d59c33664b8d0b263269196ea78998349531c2324588ae9aacf81c493216354898ce13335629c4cd351aa768538930ad3b4e525c102258648b11bc3b4334ba93d266374bd1aa4b85d59326654cf19231dc324408bd1750c93cca994e4585b4a099242c6a9060fd3b65c878ced2cc0b11da609311bacf92329c870e612e3b4ae94514b5d5135bc13319c8712e2ea42c91ade44cb70931420ed1aaa286aa6a193286a293563c5a58129c29c2090b25c096338aeb3e0ed24c8592e2dd5f16f1260dc1da374218b75bc54d0b25c8353c5f)
)
)
)
(br 141
(k 7 14 0x15c4992e5bccf8e115e1732961bcf799f5bc2caa1abe16950c9893327226667d452be28aa595e2d263c67d4315ea79ba16e0dccf9450a70b4a8ac19333f42bce12fc2fa64ca59732be4cc57d4329e4f428a15e9e94a2ccb13f4c90b51ca1f31d710e36d6953c33425c2796e0d2594a92fcdd14329e614728a194f5944e55d57ce3)
(br 165
(k 8 25 0xa296519a13e07b1065f89f2de4b9333f45bc3b8a715e274d58b29452d5350af16648cc50a915e3346293319213519a354af2fc15ec286148ce102849f22c26a4f96f25ca79da16f19c4d4bf13e2de2fc548cd25cd108f1ab18666c4cd9f017c39821c5e93a294c356c2ea0dd1925288913aeab560c1515c14cc324e79a731e6cca73f456c499452669a86183f4c31e6ad9ab2665497e1ca2a4398de03799f3f42b18a4d4e7ade35e26657cb79863cc8f0d9a8667c2864e4437ec64c933565bd4f25c3b667ce783a6cf8be1cc61abe1b330c8f25c6715d135434668a90ad93357ccb86ea862469a9ca19d2c28696528a4d4668e5384af0cf8a192e6ad4f14319a394af28cdb0d519a3845486292316a5789a92e898be9792c22c2374e11da28a1452ba4d5932465bd4f0a29ba579b60bea8a2f4b52f25743240e25e5351924b83e99d2ec2ee51af6768db5d4cf)
(k 9 17 0xdd2b614f13e38472a820de42c629bad78f390629e4f45749c94f3de78c899c6af82d6719932864fb3e16905e4b0a9ec196b3c6278b594f67ce31265f85a4a0a266785482fd3114a56c514a08c9384f32bc48cb48a78a08b5326729131453850b0489451830a098330c354a0966145282e79924b8c18de2ba6749a98135267d7305d4692ca5c54127256d233f40b730cc997326a4b86f22615d2b65d541272919ca6d8b98e11852ea594628c90b725d411352d426a5954f2c2564ada467995eb7844dc30a08a2a9ec197e2bca303346292e57c6bc4796f2bead9fa39416f584af96d504ac8ca8acadaa182bc67cb792ea08c3514dd04c5412a42faa2ab65642be5641c2a0a8a6e8c14e4c097e15f18256c9a81bc478bf505453f4c905ec53b8eaf8ad9452d65f98f0a2a860c95d4c2abe3b49a92e1432d227daf0548e521aa097e38e2ec25abee78bb86e86f27c478ce0869ba2d45f95957d9f38c2d2a28514e3504afa260dd15f5041b65042ecbf375452a62e66a82fcdd2e657ce13f45f45a9453949aa162862fc30a868b50c916a6a8cd0668b518a3555b3f5413cd33)
)
)
)
(k 8 17 0x16d64cae93507e8c116a4941456ed7b5dc4f86085bd93514aead2698be8aea6266c2b4669815a427c5893533654cb49827882e53524a1844c4c9ad2575231312d23f4b6a82798798971a64d47295d44c28c989450919413cd6f594d5816e6e8a517e3341baaf9da718604ae97d2ca6e8594ae9baaf9b68d8c48e11ca5bcae8ae9450be8bd4d54b2829c8a2ad6494574395252d68589a85759b26a336cb8b71f45686a9355ec624bd9251255145686aabaa58ed3cccf)
)
)
)
)
)
)
(br 91
(br 151
(br 135
(k 9 22 0x3065a4b0863ac65653f0bb1895bc618cf27ea09390548bb18a5689d5145ccb78af16f1b32ee52879d6f2d24b81e47113a989861266781c72de3357515a5ecc34c563039874cc3166bbade2fe34ac285856919ed5821a63466986b7969594262b2aeaaf860c5496f5dcb4931169262668322b298f4c459a7a585635040e6e396913d3465cd5f3022ca1655fd412c2b1a7635633c5dc9e867ac2b98b330610b2beb293d19eb1a7e36e65cb098521a11b21a5bd7313b2365bcb32c69e84f459ac69fab21731910f29e9312a4b78644ed84f57723cb784b98a858e158c2ee58c7d36e2cc5cd6f565453942ec5045cd3f434a288911333c5a430614a25cc343541056a1a2ee2bd3f58457d630599c75a45a90d1634fd590cd122ba85857715e928b996f03e96f42d632caa29ca6a8ac9392765141694353d18a4c44c4aca8a2769f8af8b4ab24eca287b2626185649fae64ecb310b3561312de3354128a49416f57c9113a9eb8eb19ca6d80cf394715945945dc579cab09631b72d61b732e5fce55bcb193f56430629c732c6b686655918658c628b78b305fdb71f42e63eadeb296326204cadeb2969314e551406394227573186ac8c52c257d390294991a2ac80bcb19d50795a55f4c4b0a7a6e9711590e193927eac9633749285a8bd18f2ccb0a7a18a063adeb98b307d0ba4e438e735731262cca917310a6946c4b8a624e4b50412bc62aca2de085306d78b318abbac66ea8a504ff1c1033a24cc92c6989c157c599592f40e08c930a65c8117a9eabe0852cc2cd3d564dd18a05299d0914c4b08b32b29e9864fc2ee4fc24d3d58ccf3942cc618c1afe56430c728bf96d38e4ecb32b25a56f04c445b06498b32b29f8628b79796c43845a8e50e5315c72eab1a8a0385a5392b1a8a5842c65b4b4965166625772f660d3f494eb)
(br 160
(k 8 22 0x1611de36c85913236b9b5e50c0dd5ccc88d50d097542c6288323644c6a8eb1c2a286d9dad7ac637e36c77ad606bce558c9f8db1de858975fc126758db57c0d0ac672a163ad6f05bd6305fade4e56515e6e858ca18af3753d16f27e2ed0d1732c62fced06191e5fca78b69c113d6745bd4357c5fcce8b1ac250cc296516318353d456bc0fe618a287f284bf3ac35eb199e39e39e758c712e1db57ca294f46c6acb09454fcef0b19da2be05eaeab19da374b49393ad135dc4e4af9430b28324ed5d55f28a5a4a7a362862e63846ad6131c3854523616a7686182ca5d4c298d30da33562865d4b69852ca1cc64b06af8bf3ac678db098aca36d0b5bc2622046185b4ed0c1a6250c5d4c34f55f0c71922846e9450b6d783183f9864e4bf3ac02cce51fd8f34633cb49af46cdb216b1b8e2364fcd287fade0e527a778af0ed44cb7abe216a188da9ecb850ca79ca18e6d8af94529e8d8e79453bd17)
(br 175
(k 8 18 0xb28a51aa2d4bb2362bc0c49029896a09750c2ea42a6228425c989c12d4c913a2c2618ce94a384624a188526233a50c8d84c4b099d2864299230d650a19315bc4996d2d4dd0136429925e98a2ea27a2842626498a5d45284f4ba942312a18b6a625a8509312fcbd0898dd0eac28a517e4f8ba85a97a639990564cea866657530a4ec593b431209e3b5430fa2ea98a7a0ba9894f53118650c62aca18627433a9e89d0e64797e2622fc629ba729d609894f27eb28ed46cdb22e0934fc8d81769f87524a5e91b15a3147699231cef)
(k 9 25 0x3b8e10ed32e4c4599fe45c8582a51b27e778d50b19ca0a530c7083f9832f4eb13d28a27e46c4e8c53bc5f4284ce8ce8ba584970c32fc30ab692513a6296513f2de6dc32265d431532c6a792e2fcbd0b196117e5ea7a758d53240fa2746e46dcc18c35f5251432ea5e8b19132c29e86197e7596ab4828ae38e62bcb18b282d4548af65cb0a7e2ee71cc72f646c1522365789f98e5eda52dea283f9bf14e5bc8dac60af21a5b4d0ade386b1ab27f858d392f65151322e35e03796f5949ea86183346b7a8a638515652d6564b093d2ec31d7b42c18336636c8b9135fc2ca7fae6a287f8c19d69d8d286685cd6f19a638648ab2bd650812e21891b718ed78de17f2ee6492eb29d613f5950b1b645d4303ac89afea2931165312a18694ff655631892de5cd53075ae25dc989b519931263ca98bf9af332b191b5954f050cff1c2c48711aac696109729e5bc16656838459bdad899d1aaa2b0a0b18cbadea194f0815150b16f46c759ca1aab68b2831c668af3fc2fecc98d58c6d9171d65ed4302e642afe614c6b8a1fe568638bb1d62f4a15641ab694c69a150d614f42ee1774fcbd863885594594af50cac9fe44ca9a1ab4828651428aac94331ccb9fe36c8bade4e4514858ff58c5dd1b16f54c0a75dc20d973fd3f03a8d531c4b8bb0214c9142295b708990a579d6085189344ff2d42144e8b51d61fe70a8a1aac68b79456143556d031c579fe3ad4330a4c450a7a0858eb2944e8ad1e4e5050d612b27f9132a686ad2c885d9972f646c5bc9893918646cff1d60548816c50b2f62cc75c1530397131cff2261262ecc19d62e60c5614b68bf3ac6790b1ca36d6f0c71b676ac61735bc7596905fd45322758ff15a42d635642165d89719116f2f6ac8bf3ac31436230d4517e758ed1b63fd634ec1565ccb32165942043acb35642a5314f458d6118510263c085b46d8ac6b289c945145594c50c1963514b48ed4c54f5f4dd)
)
)
)
(br 159
(br 187
(br 158
(k 7 13 0xa299d2161ca418a28970e11c65587597e2ca0af1eceb0eb46c778f30eb2c5733240b29fea18a126238c830e32bc5f831eec96b3120a750d613fd733742ca6e8ed30a4942caa183197e30a648b53ac2ecce9ab03c8e12c65f8c916a759c617b16c758fd1da2fcef57c17ace9c11622e45a90d1730792cc869311632c25fd0b3945143f97f0fd4c45fca13743ac859733bd0f)
(k 9 19 0xca945324879fa2b45a857cfd384174ca8a5344384d50918eb57cb5a1a17958ce9870a660869ca2d56116519d74cdc8b53f4434f35a4394708999d63cc394679deb983acfab5658c15d3ad251aa1d672872a9e0d557563684394b19069185749c891aca2d4eb0e509738c395731d677abe0b99d61fa77abe4165c4bca9e1ca1ca384798e32463465eceb434b8ac23462c63cda733aa2b222e65ac2cad29451795742c258db719d51442d3934a5ad9168c3cc624eb2825cc3950f63c2d46a8ae96f6743cced28ad5bae0bd3f4584e528a2da5159115d2be988574af8a53f45e94228230ab08f32ba86b922625bc3b4728dd322494eb216282264f31d358c13a57c7199114e7590b48c3ac161694c09456acae9261cc74cd5ac687b765f83cd5d0578c548caf8c916a43cfd0649c643c70a4a10f2822d464abe10f1c6a08c95750d0244b48fd16a27d2338c859aa0ef3b45a8758548fd2be4ccab29e5c44945a55d2e6a28af9dabc84e4ed3925c5d305cda15740d44c9652849986acef1c1356394eb57d9d10b1c63bc79a620e313a29caf9d64cc87a1a5fb060c5266085272a19612ba72a1619d4942e55d2ca1725750b3546e51b1652ba3f49c82887b14a23cab08693a58dc938450c06150cb5aca16642c2cd0d584569393745ccc1aba2c615687a4a7f89182ad232ca494e10cb8bf24d732827988594110b2fcef05b5413bc799da6683ad4511b3542ac2acff12e38c5697f1d6354dd0d52fc3bc6e8e51321de4185d93910646d8310d1ca515e30bc9aae69a50ceb06e996903c983394588eb2cc2bab596158c3953343c10e3b95d17e30a57419a634aeaca61462b3a3226ac9918516a314ad2c28683742ec588bf5a45a9c642cd5038d9d2725295d10f1d65f90d3952306a8ce9394356d1ca584605852362726055d57d59)
)
(br 211
(k 9 21 0x86850ceb1fa9e89eab23540e11da3243b4e53ac929c658c6a97e1fe3ac7696a2665acc98628cd0a91452e239a164cd63066a6618c419364ec594858c48b0a9e0fd2feb2a8a565910b29cd58c9dabe1592cab199d1444f44f5590b196b594aca8adc8c299d21a0db77cceaca60cbc8ce965574ac8b1a7a0d260cce97ed288596a728ff0c50a615d1a4509590e52fc931252ba4ec731a11423146da8a19e1421b6b282844e9b6c4850962315631fc51486a6617e649c204f4e542c64864abe498494728fd53c85b0617f584a28b12165acaf9594ccef0325832be9e8c197e2c4eb43c46c236584cd1df4f565098a7a2fc9f1b635416664cc19b62c29e86693d15917e3a69e8e218a648c1966262625635940cd3aed7aca4c458c1b6315656bcceac205d3f54519d276ae8ae9614f45fa1617e5ecaf86d8e14ec5acff27a3aca793e16336c9d8c91c26aa1e6e86294318d57c2765f8cd5742ba4195f15f163376ae9b633457cc4b223f86057f036d251bac486296242cca8b19aa191384718eb6056d7243921fa1aab698160caf96b1835fd5d286ce8624589d61fa7181fad29916acdb0db334c08574af9fa6eae20af9d6275ad16a354858ca8629ba3cccd0c290495f6ac42d9d3f43852536d610eb18518a3245a962374728708e3354b8ab29187093305b55d2c6594eb314624ae8f343438cd506a98958c434ceac22daae8798ed1652363cd310a9674869060b510a5750d28a4c8719632d646d5f2fc07fb5e67565262314709ba3cc778d51ca1fe3bced17f31a60c7796533a2c29d8c69feae87086e9fe3cd0d33541)
(br 99
(k 9 20 0xd5010e6ed5f2b27f9835943fc9f1c62be6d8d51bf3063fd0b3742b2728a28b299a564e11b62c62bd0b0dd0b54e49290b3fd0f0bda9e1264cd5f2c60afa7246ccd3fc858b28a29651dab197333ac1a821c6264c189c8e124a354798e521666838c3fa9e494af96336c306a18f32da3065bd0d565230d503355f2c2b289f13342c674ef9b638c57c6d8d546c57c9e9d60d22ec668d51b6b99ba069334c489f16249450c4f8b13ac2b265c933cc2ba684628cd15e728fd1628582ca7e95d42cdb0831d671a460b299a36ce12162d69186a8b104c93d394514db42c5fd3358c162564a2a6648c4195e0dd2c66693d3123064f8b11762f6859fe878514e10e13145a8d50878f348c644bf97b42cb59830c889d3fcc18ef57c3847f9711dab199a15d2c62ba728ed8a65150b2661ca58c769c66da82eb8758db09996365c578ef0ac96139460cef42c14558c2993342cb994f36c58ccead610b65cff43c1c64188b0eb5bc5742c2b199a36c395596bc2ca564b8ade33ab591e10b3025ccc194f594b6829ea19caacb2e91812e858b8a465add730616b2c2728e11fe3b56329e3b65ccc18a28ed58c1aab1b2e53cdb0c1aba0833f46aac653cb1506070ad1aa3347e91b2d64f421658cb696f162ac8c199a36c3acaca860cd24aa78eb2c61fe3aca79635659748c3346d8574cd1b691ae615927acb89e8b18af1feae94542c998bb43c3148688316a3545ccbf98329e58ccd15d0cb9c6b194f36d417dc3f462838d5f2c65752316a1fa51477a1e0cba1657c2c6cb8b0a662ece11063bd0f0afb2e394858831973cd2316a02d462aca4989f3fc58499a166e99a2c6514a18b19c64cc58ca18495331c6af8f315f2c69198365cdb0af8bb1c642cdd1631662ed0f4f5e7)
(br 235
(k 9 18 0x18f53caf8eb2ba60cb18394af18f53cae96336c2d2494ae9435b4caa7a0df85f2ac478e30a63bcff0b997e7594f1b61fe3f4918eb10f0af3fc778eb33c17e708dd1fa3ad831231bab786e8eb2ec36c3acdd1c23443f46ea46718d22d617f374cea7a36c374b597e1af1fac194f2fe87a8ab28708db0fd38c674eb0ef1c23ad0f0c88d2378ce8bb2844946899d2fc24c2a92518a648708db1c63ac2bca114c1333f45699231436c678eb43d450e32d4b10728fd15e266a784cc6f2c46e8bf1b6878ed05d99348ce32c66a871860d4333a5acbf9331766e89997e28a5aca7a1e1631fa728b19b638d2342c17f306649fa32a4949d15a2da344b50859fa2d54518a1c642cd51c930650d0d08314242d5d0c98d55c4869396b4574a19bf31e3064cca1a9e09995e5b51b286af877a762d225d6315617f2660ce928cf58c578e4965356a793b43c53c356a795f27658c9748cdb0ff2462ba798ef08318a06743c5747eb922ace11aa3942d4ed1e63bc9314f33a50c43c314dd1565a55d42c23658cb4ada50ca790d4cccd0c50574669ba4350f2469c83ad6528a57d431e6ac86d8ef1d60e10dd33d652de348648b52c43fc7990f27c286b18af0dd3fd0b4f597)
(br 243
(k 8 16 0x2fc299d62be7f87f99a1fe558db0c1abe5cc668668ff43c3fd230548584a757c999d65f8db1ec1b62cc99a1e58c60c5fd3b15d6552316b31a2a45791b1fa3ac31e708b30ff1d69e8db43c3cc7f8e51d691848c799833ac389632fd651a42fe60d0f17e2d65fd2311b1422fc3fcef0b538c48cdb0b518a7593b57c38ce4ac621a48cb18b550c18327a758e33244ecc798343d452c40f227615e669c23746da1e2fc36d1b10e58cd50a19562fc878b4aba48d0b0b896d37660cc093b57c2745a8eb58c60c2a50f2d2504b7a8a0c95ccaf84e53b504b4aba2761ba1bac18ed3fc778b2a861fe286858ed58c2162c6604b993b38442cef43c306bf9392363fcdd574cd12315f24643863c679233068790b286b186ed5f286578879232be3cc92a766d8e598f075899216c196343c574b1ae63062862c5632da27d5f4f597)
(br 251
(k 9 18 0x3b4ff1d60c48b12caaf94514a3b4678f33ac394fa94553cbf1652be06b55f3fc758f69e82be758f65f87e8bf19d57cb10e342c57cd53242862868599a21625d3d0ab6245f8a19d627a17e46c5a4cd5955f1593546d9ba16560c32450cdd3fc8d8b10dd33413357ca29651ccbf1b63062fcf35cc2766257317363cb58126b5b26ac86dabe176a793343c53c17e348ab60c57c3cd83376668594c996f53caf83fac66d8718b18eb16a728858b53741aa70875a8686ab29184e8275692be504c916a1d66748696548c3fc798f9848d43326b298d24a2462d49992560d4f18318d2d26e8b9a1eae827287bb64ec7798357c3f49c8ff24ab18a090f2461fe4ed5f05894143d636eccd05bcb6a9ea095f2c60b295d5cd5f2161fa42d6316353c9da1e1432be58c970e4ac63fa466d8718c99234e4d29692be21a3ac1d6b2a4657d4305aa4679ab22c60af374ab1652c60ff1b6a19893757310b31e624aca1e2ba564b996d0b158d5f4f597)
(br 259
(k 8 19 0x1fe63cb0aca2bac196b32e1d65f83bcd10c52ba759632c46a8c18ae93b3ac0df9d365d3d594ff1aa6e8bf96b042daf3229d8eb60c42c9cb2e0fd2c28589f197394594d5060db718a2ac932e64ccb184f9ba708ef3341452b24359109f284e11d6588495631363ac5ccff4f4514b994f2660a29656e4ce9812e65758316363cacb2e2c65753b0cbae658ccf36c5fa1e173574b09591595ac5ac306d08d5b12ae85fd5d29e584a1993565c90cd165276b7959326276bf8bf9bb5ad9d0972c62fcab03f8db1e5335650c1aca3ad430a1b1a2f46e96d0bf9833cc5fd434355965d23036d733065fd5d0e52e622cd58ae9c15fc5b58910b1c69cac61af594a296d53d41)
(br 203
(k 8 16 0x18a1c615f2ba674fd3acc90578448a52a4e110d3ad0f0549c238c314eb48c60c7e8eb14f3cc8696a1711234947298a704bc811b3225ccff37479acaa18b2843cb49fe4ece11aa394768ef57c594728dd18f3065b50b1653fc76ac62d25fc2e658c449c242c42cef43c46c7e862a166eaba668df98f07e9e69d85b499a36494a193b57c30664c79a82a784bac60594419fa495830e11fa312575bb57c3947e8b363d631732ca574af078d632be7ea7628a0b2b066ecd59fa85993276a7a1e0b896f6aca1925326a795f2761893264ecc18d524a57d0f58d2336c0b32c63c8b51c22bd0f1c62c69182ca6e8d543c91a7237e2ca3ad8318343430630675aca9195f50c16a919e6ac818350cdd2ac08d9ba7f90b15ec197b2c687850c1fe63d43514b6aca041aca7fac6625731831fe3bcc495d0b158cac96d57d3d)
(k 9 17 0x1d619e798ef4f5650a28b518a7587e9de588d5086aca0ef12e2ad654f44f50b0d10c52ba2044e8b527a7585a9c6588d513312e53c38c99ad629e77863dab266859832c60b2a8ac19d65fad21b52ba2d4579895942d44e8cd0bf8e64ccab0a516a0ab50ccd1fa286a2b5e2ec60cb192e1fa5fa1628a4ec7f9d61ab1d328629d3d1d6b28bf1b6355733741fe558db033d0d1ca2947797e2ac5a8db13d16a334ff1ec0cd29c75a7a5646d8b28574b2b02564eb2c65f8d20fd3ac4e83ac778c5674c916a5882bcdb3555f0678733e6b98858530c6c18c190b1de2cc1763f4d52ca42ccd1450a2b0624ce12c41fcdb4ec27ab984954560c599d6173126668509620cd2b25ad652166e83495f11e5643d8b13acff093266a7a1e3226341768790b1e66683ad632fc50caf84b96f53cb19b60bd1ba6356517f575591731df594384728f33340f6d596336c434356a1acaac83946e8f33346db7e0eb29e58dad1ab2c66db121fa10d284c89693842ca7e8c53acb1008d593946d8e315d2d67ea163f83947e8f33343221a957cb2ae65fceb2d65f83deb797f6acc99b62d242c394bfad62fec985fd5d5bc5fc759934346b46aabeac8b59ab326ddb3a12536c868bf0668bf3742c66d8c50e118a5890b28464aba0dd0dd2855d2869c8b78e19af33a57ca7abaacb9210b2ba728dd1431ca3350d1fa12e36d632ad23)
)
)
)
)
)
)
)
)
(br 135
(br 167
(k 9 19 0x1ca2ba4e49299a3f4246144448dd334e10918a520cb1058d651fa2b82deb295d3025c4fd1b94952313b5a413a2b9ba6d8b2a263ac2de08925c4e8912f5232c62a44d4ae962141694b199a4cc2746986146a9fa5156906a8fd4d45752548c4d4a2913294e10cd0c61cc9986b4ac989594b495d48c594ae9691444d4584d59776bc9715d604e507297e2c4899d6478295352ba514929af0965a45949294526a1251256bcfd1234d4bd02cad992e724488e12f4a50579fa1fc4289d2c45c9b616948cd30725973f4494e13bc514eb1692ba4e4a29ba50813a39b061de9996304e9fa28a729ba1c215cd78c993325d6905c4791227e94a0c992e624be9fa4d4ae93b48c394a085a49caba394b29ba0e51de5a50b2c64b8a515d1b63bcb93345746685287315d334489b63bcb11d613957431d351d6515133145147e9170cd2b2145272c187e9454ccb196936c8992e1812ba17f36cb89fa2e53516b35658c6d95d1fa7296948c3848d8e52c275af20c297a3749a85e8c56045bc39a766d8ae945282374d51a626a57417ad686e89135a1aac19b6b2854b020db3744e95d15a3f47939448cff04ccfd18a6d9de0dd18a2d4698ef3f4728d50d51deb299a0cd1526d9623ad31)
(br 162
(k 9 20 0x3847953d02f36cfd0bf4e43f46e84c50b0edae64d83750b9fa618282294fd0e659a766d82ccfd16a314b101667e97d2d272b3a37498a7ab78b4880c7327630cdb0fd2c43f4729312f2baad644c065cad494c985e5355d56f27614a5a56b3945e4e10d53240bf384ad27a5081cc478bf27a19e25d793945096a185284bf96f1761fe30a70a72354dd56460c9e93117722e69cc1b3a1c92b2d38eb27a1af5a5831feb985f8778b10e12845fc8f5640c197365c3db66398b995e30cdb5ac8983ac6eae6354bc82e6599b60cead2b7a7a7e8778e11ba1d6374d6a72bb865c5f9133743d9692eeb5a76ae83244ea7a3146381e49a9aa284588528b314262842d0f8e65fcc70c5166184911526d89e9a60992cc644b78c2af2c689d0d35f46e95d0a52621aa5ac4c9252824e82a4b31c1294fd2ba19e63cc2afa19e1e85f47d31eb48264c32166e9b619730cb28cf2169e85e57505dca0a62b79792ba374fd1a65f9ca0b34f45f9fe0c32ee6e8e518f1626282fc9918a9297f0314b11f4528e527aba9d61123ac6d8a50e088114a5f8529621ba6d9420e533c758fd5e43acc538563)
(br 160
(k 9 19 0x32e5bc65d3b0c51aa0c529418a2957126c574409312accd1220cd27a5295235e284629310628d22ad7f31d630d50b890d355c704edc748c598a53142cd8f22eb081793b0fe58c1122745895d3545d4ae98a31d3157c26215c3f8c55d4548be8c5584af838e30daf04b96b186d7b2235a6353158c2ad610a51525846299ab285bc6ab0a594594cd0d51c92665a4db5850d06d5ad5fcc2819e6d9a72eeb09974ecbaaba16f085b262b5635a42ccb2aba32e36c67867ba60db17ab18335a51915bcc9aca9895d5d42ee18336d3111eb1a363ae5dc0feb78ab2d286ac29e85e8a91774ec3565944d1774f41fa4cd750cd594aea62b185a44795633d612fce51fe19a60c5bcbfa462246786a96b1850b48db625612de594a516f15e6783556f0bfaba5bcdcad691a1a2ca2d23548915d08315e6aa462c258cb294a7e857cb191b19a23ca5246152678ae8a512314a8697e729c21b630c3a8a52ca5dc334e503347ea62af9772de23c5d4ce9869e836cc5584395333bc0b35d48516a294b085f88998a2f50d05eaca4345dcae93b2be0feb08bb99333d3d394eb)
(k 9 19 0x7097b5bd652be0cf34a708eb166928898b119a344698db4346a8b496332e5acbc8298d7afe5bc1ca6b56f272ce9ba2f23842f2728e12cab58728b532a595612728681131d4dd61417e44c1d539375650bf2f46284e4dd33430a61965060d932c66d8cd65cbb9ca11337431467a725a4728db3542e664caf86e97358c21ab99832ccdb0571830ee2e50d334fd2f22ee434478728dd354169374c51de2ee374599ca177166729aa668354fd17133a6e8792d26d9135855d4ec18a678511de3ac60d6b1fa2c606356b2b45a8f2728db2ba3bc758274289c23ac3c8d516a9cab29a8728ef02cc399635bcdb19a7e9794c449477a6636e58c5a8c18ba85758c9d8b18988a13249cabe5e8b19732fe5849d8b793b1772fe65cc32165990d1610b969419ebb9893065949d90b2feb4aba39633ab48988af3662e61d75956333c14a2e4574ad4c46950d19a61aea11e92abe728d996f0b4a62434ae98642c599fa07293b5a56f13b58c2d258ce51630b194a2a4589fa988cf57c46c92899564509b616f3125a49c9fa704173654850fd5955d0ff5641395ccb493b574575612cc2145bd1b2fe0792ba2a4e516a5b55f4c4dd09b2ee4ecaf8eb0758d18ae6cc859861ca3ac9323c1b6324728c357c13a619fa46d313bd3d)
)
)
)
(br 119
(k 8 16 0x5d4568fd1b6628bd1da1da13139463a362bc286b782e4348893b5770fd5a4cd0306418734c479973286b7a7a10e1cc718a90c5334579b60db6145d4fd28a584b4a6627a514629d64b84cc54d352ba5041f54515f1167e9d61452867595e15e18ab48cf05cc43a4a4e95d2be16f2be4ea6a07b25cbd3ad5909989a8b7aea4cd530baa82af94f3f428a1bc3d85055f23c499353acc515a58817ab48fd12517a75857ceb4d4a2b3a13a63caf93517a3b5431691da515314f4c904c4e50a936c3147295e047ade2dea1a369ea820af4f57b0bb97f3b40b6b791b32e9e98e5581fa98a8224a3f4d1a9e2824f4a7ade0fd38c5bcbbae607eade57c9d30ceb1391691695e54f0fd5043f47291729e515314ccbf)
(br 127
(k 9 21 0xf657cc907b19238d230d242c0ab31cae8cf166768e350443430ced2d221c28ab48e323610e578b315d18a3b49d9d653caf8758af50cc904385d50d2ba628bd3ac4d4314429251e4e11c6918b28b18bba8aa18afa722e616567456963195515432c253c2d53931c5ac21a3a8852be9c8b993951416a514429d65ed432bc326605430b18b2b02a196f29e638ba6eab205156931c548af3742c630c5a8b317a7582d4eb3cc514ed0549db22ea196b2de16928a58d432de8d8166b08ae684bf9d613620c4395e0c731258c758af50cb58758bd564a107596f50cb5a626eae62de0caae6b7ac25d4326684419ba38c708ed58c1852625957337486abaa08284dd1e61c20599061ccb9ade4c4216b49391652e616d6f50c0c1ad2a1b26db9ba6380d4528bf9412e6a184c9426eac602d4549060a9594528d2a195d3742dea18bbac610aae8e1504688ed46cab05045598e33ced1a22d61772d24ec7350c458b5a626e807927221d0d17a769692d470816f585a52ca3beb4a8616a9895d374274768bd2ba649d61da31c7582add710e294b482d4812e6272244c33ad4358d5f4f42ea29e514a08b3314eb1412462bc759c6056a4a1d6504a1a1a9193d384b10af16f2b25749d89ca4a9193d054a8630c9d95915a2d25fc2e616a29462a86b7aca2caaf95929e638294c08b32ca63a7a18e4f55d0da8b531d39034ab4983595432be564ae94f2762ba9caf60812ca5a8a518ab186285cd43062a82b195f272574a7aca16f504aea7a8d9ba0b29390af24a2ace15bd233cc1125a9da66857ca79ba14114a8685a85a88b57cb99da1422ea27ced32457c5089e93b29e27653c571cc53cbba4627cbd0bd1525a4ae8a50854e42d4a2a626e9d6334bf)
(k 9 19 0xe536cae8ac835ea09064ccd3865ca09c654cd593357cdb46c644988769655045284956f26a575233cc384768dd2ca0e148ca29351a62d4b13ac2ca514dd16a25c698d52462463cd3544c54cbd8f31d646c4d4ae94515f1452ca6e8d51da2f5af07f13525c8f16b2723b4ae96928abc89a98a89846ce3142324858f30c53acb108d94539435e3151b18d28a549ba48c1ba5296f1ca579b6678728b48768a523c3b4a1262758728bd22c2c65ec5084b38c49a365f8728dd0e30b593d3746f106106a08a7a861694f49c9b329eaf9762fe50cc994f1b62bc5ecd59612a6055b26a293953d4105ec98a9e5fce32164f4a09ab5f4b986cce4981156a7a461694f49c8aea9eaf98e05154f15e50857a866e85953d1ba3b4c494f34e98848cb48b48b122648ca1169246a193153c262a790b32e50caf2e6c99a62821662c42ac58a7a0ab28459a820ed2cc5386f514d317601b0dd434e12f227a5e4669ca4c448c648a08d792e224d33ccaf09aa462942846693134d4f12326c618cf0699591ba334e516219a284448d13cd0b0a094223cb9835ea0b26a789b1db1cc314f30728e607325cc31e6578375ab0b660c398c757c31c30a5b4b0bb67bd4116d2ca14a3ccbfa6a4c43fa5c4629793f49753d2336d6f1d333a0b9ac2869392ea2da7eabe0728e14347686d9baafa864d457c6e9695642fca1a8a1621a6af96f54d330fd1aa0a7a8a7294325c16f2bd3d17e6e86699d0d229e5f94527a3b53103f55d2b2b79662e60d518a4cc53a824e4acabe2d209715e1cddb1865c5412b2b78b294353c12e4e55f29e5f9b633c3266bc3946e8dbaf65f8b10ed5654f26660c0e55049caba2d431c998bf374564ed57ce346d17)
)
)
)
)
)
(br 139
(br 165
(br 121
(k 9 18 0x54c54ca13044bcb30fd48c27ce11232a448cd50ed0b31de27a54cb79695d46294266853cfd28a4d454ced2d416a8689d19a4f454cb08ba98130a514cfade145574b097e05fb064f84f8b919ab79aa1aa284b787311e6d9fa1fa548ae8c907e8811f42c891142768a91a22860ed14abb8a09db5bcfd33e669de093356438c898527a56cacade9a92e1b33bcbb94316f1821522847093e2fc4ba1a16f2eab09fa05bd8556cfd1522865aa8a1593bc5658f2de9aa6617e05089799d214be8a55a58519a0b49ab12250a1ab28b7a6a514629c21de6044cc1423249d27a2fa4f4a52ca4cce126a8694536c4344e8cd03b2e65ec5ca6a0a51223b9ab2462ccc5043459ad29194526a709aa21a4d4b52bc1da344668a95dc192344ad1722a4354539222c299a1a10a3b4668b226a324548b909f1da669420ef5dd4307693d27c4b8bf0b52e67cc1deb789f2ee9980a6cf93e538bf01f24c870cd16f31e71c5f8b0b3e8684581747510a2b49f15d26a7789999a12618cbf28425ccf8ef31ea18be06f5bc21c5897e50c730ed26a0fd122d38ab1726283b4a732ea1a9e608b28b91772de6cc1045f89f53cfd0d5aba30aacb3e2fa1fab29751775756905397e5bc5796a9185a8acaee48cb48c286096a2b42289e9da4d4a1224d3)
(br 119
(br 161
(k 6 10 0x2d221cbd1352ca3f4594cfabe28ab49420c12ee7e8d693d1faa287ead264b0609a9c2334769421da2944b99234cbb0b10ed67c3255f2c25a533)
(br 98
(k 8 14 0x14660c41854cd59a620c998a321c578c29450b88a93f5651c2334514559da4d4a50ed2ea4d41dc66c5d9ab122698768872e6a981c443b065192ebb86189128a43c2bd330ab1da4d4a311b25e21cbb9333662bc9756c36ca985d8cf92e25e514999392e43b553284558f60ab28c5c9530698a32a6508ab21c00e27c5d94610e27c558a334d4f15e2c428cff3042c211b3ce67d7317954d7706753c18c478ab30ca311603386f53ca33665cca992e324cf)
(k 9 16 0x3f56f0c337c5183b4a333c2ee1866786e1fe278304529464cd9f1be5f84f8b10e51c2334a50bb33c7902b8db60cb786794654c9992e1865cc17ccf0e6418bb95b0fd19a60820c518db2f44f92e8784f8a99b32f43b466d772ac514b134c2ac31e594bf18925e25e2ac6498628a7fb3aad8be8a519d594ba872a8ab4813517cbd1da4b85147e93517ca55dc2a44e8d310f17a2441d45e8e525c275690712944d7343242363f4355dc394a2ad2da828c6497a3b4cf16433c2bd7309f15e2eead9bf03492f29e728c11da6794619e25cb7aa61792d26d8d113d13e668e516526a7081495d26a5e49c8652f50f0cd1c25147ea821822ea7e8a2b3a33c5e4b993d2941829e97a1fae087e9331be9a99233e10617a1b64d45290687820cfd17a4d4c960c3042ac879ca3347687e90f4d5730b4aea1ca6ad452caa98324c4a6a5045bccea8a5a49ca66d78fa19e43c998a31531864d42d26d92e09997d1ecb28c336cc11352c4fd0d32e47086985d4c117656ca30c333c5c81821569aade4cc871353242be998c30b28ca1d4528c217d25c6189d5a4519b67e92f2f44cca99cd33a5e45186951b2f63f45ec7e8a35d55d04bcc99756142cab253cad96f2baa287e9331932665c8a299e28c28cdf4d4ed0b48c12b6ba8552722147695d030da929e1f5e50a567565334a10879c15dc36c5594630ca985d83b8bb4cc186bb98f15651a6a18620c51857c4b98f2e2324c99614cc2b96f36cbb9fa26614a61828cb797a558cf1530cf28c5787325ce5056cb288514a509fa3944cc508f226628c973348f)
)
)
(br 111
(br 183
(k 8 17 0x2ca5ecb48ad8c319a21a39466ad21ba614ad84b8b376c1666d8b91622a4294558dd334c33f406e8cd6bc86aca57c58569306619d31c140e624cb9352cd0f60418a509b115634c3344e4b0a1a1869eaf60a119a1c23150d27a618b343c34c598c0975372674b08d7aca0aa706031a17cc6142997160cc33f5a9056d752ca4e4a10b2a1a4d57b06e90d30c59a1e5a55907eaf2272584169674d598634ca99fa3b58516914232e435854f59f1792d23f4ba87eaa617d2b26e4c356c5d4979832b6c78b483f5692ea7859159545)
(br 173
(k 8 18 0x2b22f6d9861860cc3594768b36bc1c121cc533a7ec578bd8418ab0ee21cfd10d244c310f186294a30db0fd26a27c3b986598674978b32eac18ab7ccf78cd9893ee36c3f4fb8cf1ba6189e93528ae08baa1ad181bf3f45942ba36435833de2acd38b371d930ba9651592f6df82f86290e9798668cf9bb6175624978d58fd28a28a5d47e8a55a4c308764c1d4528cd0cd2bc1fa619ba17519c4195643cb36cd971db1562f6c982b44bb8ec18508dd0be59b1e30236c198ed0c0b8e6bcff1c72bc372a089b1fed99590729654344893527a0a10f627a6e88f154fd30d5f)
(br 103
(k 6 9 0x898a3186ae9451653a62ba56575326cb861a5e0c623c7f82c84711ec98284629ba8986e8c521e2acb363c2d2374b293d65d53)
(br 93
(k 7 17 0xc927a394b89b92b259443cbd94644c60d5315f16205852f3b48315e2c47fb061a650c6315f54cc109f05188360c589652943195364c3240c654cc99c2192a183248331e7e95f29472ad216944cc18632a643c7b0729c23fc891450b493d50c898629af54cc9374384318b125e60cb3)
(br 43
(k 9 18 0xe884489f3366bd612ca54cd3846db325e0fd27a648e110d12e314e51612ba4bca3674b28ac90f17e25d8f112c28d984353d14521a605792c26159f2ca3ea6b497abe21e2fc4489763d690d1b3e574d78224e515d70451559674675a72ca4bc3fd8f3742bc619660b1384274699ca334186b491315f2ca54c89830cfd1ca334a99135a5af21e34e2ea5958328644c594b4aa62f85a4b290f60ca991364ca5062943294434a19020ce9fa4f4a19455a4ac95319d574c91da6e8cd9b310d1fab48dd1561fa3346ccdd60c6cc89aa659b2e2ca69ca98e089714619d382af96530c584519653fc25cd793517c2845f8971ec44b0a13d2ba514c2b3e13d21ad98fd57c67d8f5a46449e95d0c29865c4a295d674b28b493d28a594ff31e6e8b306690d19336630cfd0c950c69ad216529553043cc36742249e90d30267d69226af8c2aba302185674c7ad254c3027eaba594dd0d9953156618baa2659b2ef38be9652ba16939e2ccae9b321e375971fe33a3025745c56928d9f60cd385a4b2b2ea98c09650971ba7e8ff2265ec87abee989e9351420ab5959721e2ca394314619972be594fd0d7986879ba68463cb297128657c5f52f0da8e53669e95d2cacbad2153342565971ba14a375692cdbf)
(k 8 17 0x36c970cd1621ba5f9161ba4484589e32e2f8770a2b4e57ccf8f62f65e4cb8af1fe15e12e224608bf30c5846e96962497b660f665c6db264181ec4b9366cc708608dd30c15f22c4198617cff0cc71cd985a4ce9712b258462bbe33a19d584ac98ae3b3e09720cb4abe0c30de22c868becb8a638e6cc43c5fabe0be64cd9b2e3185a464d6565c30d5f0913fc294a2b3ea18b098507e93d2944489719a28a6e986a984bc4f8669ba1dc4b9862bcb314322637434c26db3226b486690f2d2ac8504589fa1592c2529c250c594709351fa5a42363749f50c3184b9464d8b314134e18c97b660ee0ee43db315d2c22366256967c14ab2a5e618375592ba2c23946689b12f33e514728dd50cc7ad211218a648bf28caf0c91ba1891c2b48a321ecf9fec18ba8c191343472860d0d2ca3347289204e4ba8ced98cb87b116c198687823c553565a4fd57c43)
)
)
)
)
)
(br 118
(k 9 19 0x1421dc538c48be4b86e87e94505e9391a53518a057579284fd28a3d828cc53549753c0bd3f4919331aa4babe12e3752f0be83f4c126a4bca121a4b97e0dd0608b55dc9186921c4d94e0d256467c538509433f4998b557c0a767cbb9ab5bd5317c2a618deb2fa11218a4346453325d5f1bc0d24b8918d51ba394354973142f4539422e25154353c54c918b338e6bc5187e9611ab27aba857cfd2669a85d459b56a28a317c0c22f2d58a327a0a31662ed85302a9aee5843706ad5f13d67c57d712de584fd15d5145dd33146438514251fa2f2488a19ba22491936051829192374c514250c7153c9f0ad246354668c10b21ba2d460a1a1fa27a4d55f2e653cac9425f9a609b2464b8cf86925e5199e17d16aaf9590bb1772bebd89aa8a21a5a8c519aba8488b518ab08cf860ac257d430c12be50c668a18cd3124f44d95f2d51b0b0a4663c509891592babb867d231562fc9f28cff02be5bd8516a868e527a2ccd30d50d22be4b8999ab1466bc9f12311225cbf1cf2de25c5dcaea6a1423045a97d314cf5d513)
(br 127
(k 7 16 0x274a50a52d2668528c505194a5743d93d2cab0a1a0a32b42465197b50d3514318aa28b294513911b33a2acb49af2f6b28708c3514a1054aca504574b2a8a2f4c515f4342a45a8878b531410f2bc67ca975c5a8c2ad28695d27ab082acbb95f2d44f457853c8b1772bd69594bd864d4f16563cbd97716533a57a8a11686a866e814ab0a1a4d4ad8cf28a0a12d2b295d06195e4e50d16118620cc511b5142bc67ca7a8aa19ba6d975)
(br 114
(br 105
(k 6 11 0x11626c558990c99392e4488a308e156a192e17763c890224409fa29e5bc911462fc972f40bd2be7e94348ce1)
(br 137
(k 6 10 0xbf3be2ac5aaca2caa28cea7a17b6742ba48c5ab265484b8af314bcaea11e5e45ed5d1c26a8374558a967561)
(k 9 20 0x498a346c9994a152224af07e8671365294e14f28c1fa50d5f33e1bc979261365cca72de2ba5a4ba8cd1892de6bce99b33261cc8f13925e64d0d09796f5f4ae9450a328ac299319a6283344ead2a1a824b82ca5e8b7ae628c9720c0c318a2a4399faaf94506294525c14525d6550d4f16f2d297861a6626630a8695e6e83f54f0a786f1652f2548c533ac1830c244d5312af8a334e34ea7ab615b33a7e87eb3e5a4a7ade4b8528cd15250ccf93914657a4623618662425cbd2ba2e45f0921fa384978d51722750d11e5f860c9181b2a42a4d79352bc5c805d1b6399fad789a95e6a85484db5e33a9a97a3842f46e94e26a2de604b09353720fa5dc61985594fd0ba9932f66cd5b32eae8ba99a26a4e84bc6687912ebb97b0daaea5853309a97b30cd995f68c5dd930aeabe1c2274618793f4c4a46ce8b795f3de14a4cc91b6625e579770c98a35dc384af6ec46cce897275d30529c2624b795f06757d3126049eab614f5f427577312b495d3f497b824786957332e5940f22756927a57454b3a31e67436cdd07131e2756916931e5595b5841aa23cbb9fac98618931b605fb065cd8505fae6bb8c308f56ce1061aca54a5e03787335461abe0a716a6a8ad3f5754341aa2f4514559727e86d936181674a29932ea0ad1c42e4568bd3f4975a40c32de7e8aeb124baee15e6244796f2ee2ca334594b4848aea5e97707931e6a92ead8ae87086f17ace8ae8a7acac985e8d55d457a46bc82e44892f1b336c4d8499561264d4c325c264374c33262aca715e2ea28c6d94f15d2ca2ea5bd7930c57a46384c543c17a6d8a30a32a4bd8564ae96f2ee879394d448ce10c7956374918519362825145d4c4ae65bc5dc57ab62ee5152f0c315e1756143cc5053ccfaba548a50bf2f428cb28c305cda15dd5d15d5d4b084897a87af216953c4d91e67953)
)
)
(br 112
(k 8 20 0xa5166166284a314e09aa9e294fd21a67d231ba0912c2c294306189e1a4588d112228d6510d5742866ea7a33a214a1a8a19d146b299a4d4af08695e5f85d8d99231864786f05758505291e5e5653f4294bca8a374302b285957318697a1a3096117d28a4345ccce94529c6ac9f183266097a1a2b8832665f8998de17715caf9832664f8bb889246479762ba48836cdd2f22b41855cc61a5e64d0d2bc5942b2b99794bccd5a45dcad82318a53c2ca5ccb0a1a3349a95e1854bccf97e2364780aec28a50ad99d5dc8f0d52ba539fa4e453d3548c1522946a8cd13a4786744e9fa334a1224a343c1650fa878208db2462ccaf10f2c23155d1232ecdd06895a3743e9aa4d49e99e54c3f4a284f88715e6e93506eb3a4f4594aca8a4d5430fd434bc815aa2ade6ccc78568cd1aa579660af96f1692c257cbf3f5852fa2ba6ad3548cd30dd1222a49a8c514f2ca0b33545e9651ba4f56134d13)
(k 9 24 0x5705d2663149f17e2ca3145a8cd13e15d7053d17e6188d8539c304621c598730c301e18632476ce99e330663c4f1525e49b1df7bc624b0b3e2f92e19b3121ec1849e8832821eda925c30a3149718546d9f3660a51524b81546292e3068d89e0a91024b97a6182b6c18be39abe126312224a30aeafa0f6b489ab125041065482a460aca4d4a16bc13537ac49392841356248d942114c116533464af20a50de3b856c378ae5198a2e22f257cfd8518dd60d651932be9aa864ba9e18a32413518ae795f1066cc63cb79a70ee4da4650c5986ac69c53b4678ca2ade6192e0a72dea788716c0c35bc9719c64c8d8c992639809757db31dc12eadb5699826c99bb639233612ec9ab62466fccb88929c49a9e30ca323c4cc69caf98616c56c5a44cd5f30c4710d08e398b798f1852075bcc31691cdaf1a718f6bc26cb093d2d2514c313371c5843a9452826259f0c788571d5f17c3560bd64d696bc518284bd19a32454af205728cc553c5942cacb9bf35609761437eb2bceada9e30c4cccdabe3565a43ced19ab30c599335bc8f19f34e26cad8b48c2b3e63daf0e61361732825294567caf8be09e96917a61ade2bead91e33867ca08c917c62862a9e13657ca791e37857d973265bc2ca504c4b2657cb7a9e26a37416f5f4ba94a5146294f504326a798f2deb285e8f64b8ee8783d81e8498ca4388913a4d44285282be8688f2949a92e12e5084e97a214c914108694a4b8a1244588e0830ab64f4a90b1041aca2c4a53126082743c94a594609ba5f9b601dc7925ca516629c2945f93a2d44480c513c5e92ea7829c1466294353c2cc4925c6f03b8c918f1d41cd9325c26c29cada9e4cca305bc8925c5599a47857cc19736cc5185189d14a25d4f33e0a525c6689117a28cc343c23c8697e6d8b935469953)
)
)
)
)
)
)
)
(br 145
(k 8 17 0xae94f28256435457ce11e62be7294f50c4d45a4cfa860af50cd30ba98f50d610579a6a095d0aeb3e5fc67aa61a61b350c609913f44d46997f0769b67e9615754f64c17d2ca7e97f1893265d42acd39755ccb29852feae82e27e8c30e8b26b98e131e6dac218519a25cf31b62ed5b5041a63ccbfa263f4172574c71ab1ca2bcae8973f4bf9b69a87997f5643f43fa5fcfd0629b6b996557434c6d8cf9ca385594e44e457c4e4cd26253cac8c296269aa6b7817f3f4b0b3a5a456c588e519a5756f04b8e11ca5a4be9faa7a821fa0e58972ba5e4fd36d6f2d69a95915d16b1ba2f46d8cd1a619d0f269535385594e50f)
(br 160
(br 174
(k 9 17 0x1b32da5ecbb86fafe18a878684628d51923745ecd09b35dc1be13cc95fd9d2cac186f8bb99d21a3cd851c5594434989ca1ca734b2afe9e86cd8909d376bf862459427583376bf9be3fc57b2603849d1cc4d8ff376bf85e8d5624b0a1e6d89c9891315d4c681fa334439b62d26f8c760cbd8b49c6bf84f4dd65c3747e821e699c6384d506997b2266e98ace81247e8db3745fcc197b2ea989775940bf98531a6d8d317e6e836ce54c4bba3613d2266eaf6b9abe1fe05099a2c43f4b492e6f8af05dd6d724b8abe618a28a29af2fb0199f27a614bbb0635e76cbb8a29fec98354970970de649e61751925156d30a698335a10db27a16136da12ea6bc5d5317243cc684d79310f367cdb07e9b63bcb10c51cad6898aea1664c53d2ac26266c72a7aadae60db1fe2fe3fcdda7a5d4ab17f5c41db5fcdb515655bc17746cef2fe33c5d4648c35bc46c272624c29456846497567c38c798dd1a651464c799925d57719f11e33e5dcb995f4f45dcf2aead99136ac584ba825c649de8d99371d53)
(br 162
(k 7 14 0x6e86e9fa0dd30c779ad1cac89311ad5b4704da9ab34a226c983550f1a611e8dae21773f42266e8cf3156d11b3ca1ba989af59419336c831e634d6f53c9986f81be599c2204628d5191394779fa2d26144096216d3f43746a8f34c438477933284bf0c18d2b1e081332d2afe08f63ca78998c75fd931935bcfd1930b95fcb79be2fe2bcb79e66dab62e25fc314b10b5192c18394d5b5e6142ccbbada5fd7522637553)
(br 158
(k 8 16 0x395755dc598dd1931771421de37cab33abaaca2ea5cc5a8e5072aea0dd64d775956950c7945e9ad0e115234cb2a1a21a5b5735bc30a1bc648890d31ca36c6197a988718e55dc50cce8bf866aea594584e530a6f83347e9de1b62f45c8cd3945d86adb31b338ec196d2626f837d3134c5d4c496138d0f063db35fcc492f382584c28324619be2f4698e31c22eeb2b3abdad20e514a5950f1165ec6f98302d2878db4bc7e85aaea61b5663c36c77ae61fa584869a6b7abe1c665c5b5311422bc68457b1e594e99730af1c238c6fb3a31e5ccc997f38e2162f42e437c599ba2f58512f31212e5cd0d262374e516ad985999d19a2f662421e579ab1b65edb363dbd0878df32e57d855b56904897b1fa2d4c30b530a6e47096616a7983cc614e10e1435952623bc72ae60c6169374b08db1deb98e563d6f56c2cc294c49755bd53)
(k 9 19 0x5792f2be2fc6b4668bf2264bc50cbf95f37d690bd97757cc98bba869c83fcc712e214272af99a2be4c52f5bc2b69994333e54c1b6ad9ad5bc9c82cc2c253cdb162548bd5bc56d7b0b31ba9c98a5a416616656c891226d8d30ad9b6b88dd3543546496a18364c53c1b6d78c537459ade1babd9772b65a5650db2fe0ca99336c5f99116a998b68c9b2a694c785298f6ecc88b55bc5956956c1a6778e11b62deb2a9ebe85c45e88116a355612a6028466b4a6d8ce97f2c25b4df57cb996519354d690df2665bca98f32cc0bfb3a314a1abe54c314449a6778d55dd753f41462fcbd98356ca79691732be5a44ccb79ab54c5a46d9b32be5dd4318aba8bd8bbade3621b6204dd2eeaf8d79832d24bd4f0ab25e31e6b44bccd1baafa6214f3262bc6f9b62d232a1a6bbaea2eec895613128ce2af64bd4313132626223d6956d653940db1feb2a8617f2c26149896d2caaf8b692f56c57c89aa66f8708df143334899a637609130c79a5e2c45b4ca86f36cc7818ee4ada5f4c29315cc31c6f8ff1faaf8b9aca34c3fa6d825cdb594654c931e2d469ac22fe384698b11e65cd535bc63c60cd599f16176c356c19db4bc5949896d1a666860cd5a5e3f4b08d35bd5f0399651952dac9b065bd5b43c50c65c43c728f34bd5b02b6ceb6676ccfb0aaf8b995f0c32b633c30667c878ee65cdf2e63cd2f0878f356cb15bd7b06a9c2394374b89fa61457cc99770972de3265bcdb5cd611e617d2e604095e5ccfd18ac995f2d21b9376f7ade6d86d8e12c419336cfd1e61732dec98f35b4b499aad8799ab54d3306d96f3664bc2de374db19e3cd7306d92f3145eb3ab081aa6eada6855f4e50d)
)
)
)
(br 135
(br 167
(k 7 17 0x1ba62862ada1775b5ab2ba2f25bc5a46a91b1c6374d7ae217ebb8608b597d35e5e4e11de34c3f43e9aa2d46e85886d8dd2a4c56e41caad96918206a8c15e5833141ca7e8dd6bd65514c0836ac891e2846445f8ef2b20b79fa6d8e318ac292e1b62de3945bc4e9c238c8f0b29fa3bc568e3284384c52941af3f4629812726d8d106d8fa719829a8d583745e8b78dd335651655751b06d8d32163fc77a8a39464c36d6f2d2335655ad31)
(br 162
(k 8 18 0x2fe7e8618ff36c36c598bbb06978728bb9fa3bc69a7a0e164c5989e9751ca374d317f34a42d835644c4c8993352b68c98d2afe4bc4bd595a45dc1ba4c4ff60c7e8cbaea1ba12f1b626c699ba23d851d12ee63472af2acad616b2b4728dd4cc272564c9afe33e4f4ac8acb06ce8ac832e6a98d32acf95913160d9d5acea9c75743f4858694ae99b2d2b59652da0df3f464ce55d427d7d674372589753145f4ca9592ba5a49e991236e0865ce789f28cd2846ca360c574779332fc46d3d2b25ac395755dc3941023bcfd18a2f2ae9623065acba8dd2fdaf099b226ec9e9830c189316638d651aa1466ed772b28d84cc588a32b2578ff64c7bcf389b08b3fced9775ad8f0429650e11de71933166bb8354649db16b2c4bb9653f42666cd9d38e374e11de3987086e98a7f89b5fc384bb89b5bd5b)
(k 9 22 0x17312f384698b35941be4d8cd1a62f50d0e49863fc648ed8c91feb986f8d31651ca326479deac8324184548b299a324db3f48d8c19651fa1e4e091b3121be2950d3941691666d8c93f4334e0a366e8382b988f36676d9d3bc1664c4594728dd3f42caae95205e9ca294ba97b30ace9de3984c46e8a15cc9b15d1c626cff5fc18359425d0b3de66c1fa25d0b336d98e60c19b67e8ba88f3bc6e91b2bdb70729de374b0872b123f4173336ca90a394b2aba19d34a8d97d5ec0bd14a669853bc988376d998334285931394394fd1422cc86aeabb89886f9660604a33f48d86d96657815ce51de37cd98db1564d8ff5a46ccbb8af5ed8f0fd3362c477814a6f9527f9775bd5b04dab6047969156adb3a0be2f4479525bce54bc66ce89a92de1fa395770db0e538cb2ad2085272608c70c137c4e45a9652a44d8d30669867e8c286fb6638cac9b60ed88b3a64b8df13c668ce92f19a2e4db3950d08585d57d1262ea334a52d22c2ac852b66619ca1b319a729a216f2d25b4d99866d868cd994a2c45c8cd1826f82e8991521525dcac99a272376bb959152869c138c8f15d0af6ccb68648cd07e97b2725d4a50ea594c30b920cdf1a62d419234d753122d49c9c650810a304d318632421a608bb2ba081142cc95d21a669c60af3bc869b63fc294649be15a2d46d86f17a72aea0e514e618ff1be5cd7f0528931b6388df4bd310df3825745745e9a14e49797f0a52d225e6f86fafe2d4aea626eabe9e93302843e8b1304bd15f182718df19d15a7080ce982634e31a236c6f86445aa622f46d9ca18237c6d8bd435750bb8e55d4ae9faaf9594f535)
)
)
(br 175
(k 9 24 0x1131851a68688d8df594ae8988618fd10d67c60c71870b3e156698dd3946ccd89832624bd852ca6f8b28e51654c431c6f96b2c23f4dd06fa5e584674b09fa6481da7e9a65847292f2d56f0698b52de86869b3a1f58d1311fa12f1fa625a503f46394a2f5a56742ec72b1e11e4c5d52fc1cad29ba34c2627296a1be1bed999f0e3324366b58fd34d8519d25e5dd650ad99221a4c4d308f3bd6f5ec192778e310d19214260cfd37c60c8698e2165a8674b28df4c47285ea1a69837c778e5262698b55bd750af169189352614e50ca594df0719be638ce8ba99d6142f5691ca2d65a5312ca6983b5752d63f4b49922d66eaba9e86a90d0cd0c119a718e51daba877962998988bfaf60b118e2d5750d5aeabb96d2b2b7a6a1ca3542244b86a99a604ab0728fd5d46918231e694648604d98db5a42c434cc91ca3b46daea868fd0668d54c4708db1da3f418a6d959374385695b4564c09831da1da394719835dc5dda11b69aa6606e90d6acc6a7a1fa1713f471992ba8e50c094ab29be0fd36cbb9692622d236c728ed262ba85a8c08e51fab49775951b50c366a98ed076a66244c68cd5649e8728b69754cc509126ec2ee1455921a21a5e87699a2869e8b13043b4668e521a02959d1d3595775ec294df4f4bf14311230431a5b43c8bf19a9993d17619a8d9c642c434558891da698719aa3f431c4b8aca1634ce52d41c736cbf9775b4b287298d2ba5b499ab254c704e296534250d3d3753905f4608dd4e41a6374bba725fcc0ababd8334c696925eb28bba725ec59438cc699a2c46d959574594fd46d4f)
(br 185
(k 8 15 0xbd8c3394dd1823b45a4ac9610598ed182ac9a61fe594ac9613753d11b18e37472d6f0db4e52f262077ab22ba4359f26269ad64cc5bc0972169c977564d34d43f477877af62d48d8a310b8ff5bc2d45a5651815dd1b2f66e831c77a365fab60fd1c23b533058a7a3f51b09e96932e5792f17b18314e3b51b3fc859ba2ea15e1ca3bd77564d307f8bba36b488daf64bc8587285ad9d38479879d773bcd35954311b09e9260e54c4c49752723bd6f34d53)
(br 180
(k 9 19 0x14a28c23653d6f36c16f6e4c7a8a31e5ad3d37c0bb14a77a7a5e93303847e94a5d53d0654ac94a6fa864cd0d02cd935bca18574b7943266434af3cca988d933216719aa1be2ca979931653f44bc898db0bdab2c2ad621637c2de639b6ad86156b0c7b8e189615972fead8b58c991b2feada8a2b6604b59455747bc5156f2b6b28668bb1c131c46cfd1be42cb34f45ac2fe42cb6a7aad885aba9888581024c471312b29fe2ca36caf13d32a5b4a281fedb9ab5fd6525e28a4bd6b37c31c0e330d5937c19ab29452da7faf61be5ecbf97746c2f697ac2a182ca335432264c4342d596d4bcdf10b3123847eade28a8daa6055aca5154312f2862bd7b1652da6bc97a365bc326b298919a4bc85a62a78a9a666e82b4b690d26642ce31fa046ca116518e605434f4669fe4cc898a19331c6858fd19e6e96a36e20cb78b1020cfd0e15ac579625d457513514ac85bc7797554d332c21ca02f4a28e520d9d342604c2ad6ae8614e28c133a2f56b21a1c25991b564b0a7a1750c15657b09ead65d4acb3e1752da514d5b3ea98ac8102668c95ecdb8aca36d786495316b584c0b3e27a2d6b29451ca77aeea1825d4531e16d322a19312c4684cd2b244d4f34c664688dd19f17b1b6bf985574b0863ccf97f4f4ce90d25eac8be88db1e11663c7191e1b6508718c4af63cc11e75d7b63c3f477a369e8c78bfaf62fe6bd1b4c43bc5091b1be97ab64cc31e59428c898f31c6478d30db285450ad2ba5953153cbf)
(k 8 16 0x1e639470a8ab28c99792da30433a9c91b3269eab25843bc7683b49915e2724b9422b2628a29351e63353153c09c96f17e22459aee768e55653306d83f4b69b926234ad88688e56456f594998bd90b0b798e4ccdb56d450514bf99d1c25b56f4e4314859774bcadab2584226574c509ca262fd4509c8db5147e97f28446d2f1650d319a36d1b326624bf92f4c54f0df0bb9970e35ec3945f9c3362c08e146c16a61ade28a2d485966ad8326b7ab65ecc0ad64e42ca5dcb697b2fe4bce0adeac9614f4dd)
)
)
)
)
)
)
)
(br 99
(br 167
(br 178
(k 9 24 0x514e184bad230644cb4b3623625d4106d8cd3cc7f8eb48c36cbb9230dd24689a1e092a46226daa6a3062b2daa7e5143f5692be34c2f47e843cdb226a096925e0db3f470a7e514384af9353fc8117d17a3f4dd9910d598336c58860cc8b2e91a7e5a497b120f348caf90f1232b29f94557433644c979b64bb5e1e648c6a8df1d61fe27c6f8cb871a6a919412be4bdab0db0e13fc799b72be4bd6912f2be48d53065dab4fca295d19327e438b49232bedd89295f0919b67e8d31aab18b21bb17e294c89fa25e504cd16a2c66a8bd23c4d4b78d30c495d3fc4c8bd1c25045a8d52be34c919130d33cc7790e1fa5acc488d9131def389195f6ec44c4fd2328257dd116c18936cafa1e1b13128d95d3fc6a8d30c4a5e7591358c14a3fc608e143c6e9be62bca0b59611fa82cc49c227e5f4b48cb8a32d24f830535624db1fe878798d517a43cd31972d65dc1527e87eaba9fa462feaf92f5e4189644409fe37c978cd2b238c7587f8ef23625e634bbad2a08f314134c3545dccd1b64bcc1abe1c63cc698589d61893cc75ade91a8611b2d60f22fc979ad0a1102c4854875304ff3749a8388b918a72872aba02d4a9136314dd3fc728991de5e843cbd3544d46a9e633531)
(br 192
(k 8 19 0x7285288798a394db18d3cc76979079afa9c94310f2c65ac898b5b060b1b4a50c6299b60c89ae20fd48d912661ad306b197157c6346d9e20ed37ab797f564336b5afa0ad1deaf87f8e143d394d43146d8919432a64bc3c45e8d3314ed0768bd1c237c758ff226629ba18a3f5850be90f2be608899d62c665d234d56d05a4bb98a6e81832b6878ed1be6d9771fe3ccc54c41a49186d8ed4c4e5034d932f67985683a8bd15a509fa2eebfa6aae81e25495f0fe46c7e9b62b621e5595f3843c4f31ad0ad1e22f46686f9722ba2f56927c3f4ae935156588708f10bf3ad7728419a548e11fa0bd1c23f49f0a35dca116443c79814acb99a3049f07e8cd1e26d9625dc394bd058a46272ad8d33848f01be4f9a32666d95f1fe5dd0f1e25646998a16f1715a49a95948c384d30f31b65a4b89e2a1836c26c7797eb495f4bd25)
(br 227
(k 9 20 0x24a5ecc697d564b48fd28a0978fd376b495949417a37c7ea4a2d56d0cf92f35a6bc9c9594945a99a3742d228ce11b6a28b697d28a6bc515534d4a10d284b8eb4e428248cdb25e334ed5b417a1e67ea72be8be8cd5642856907e97a2724bca94945dce0866ca097d60c898b5a5ec29ad0a32a6cc8be90f3823062826d8f32a56d2d2a2843ca29b62d4aca6a6285a8f10be2040df2c56d1b64bc9c959494204dd03cc6a96224a6d9835b4fd19b1d62d4699234d42eeb48a93224d54550c67c67cbd35a2d4c28d52821c135abe8798ef634c88d68c51de6c443cb49fac2a8a21e5f5354c448cb08136a09b635419aa099b2be769335b47286d95949448cbbaba30630644cdb2ee3fd450f11a648c5aa6a4bc5c41febf99325e2be504b6b064d843c97afe494cb97b67c26a7f8b12d6090d52b25dc97878923634c28cf959574a083b4c51faa28564789914947ea6ad789a96928225ea295d07f9235a46983aced26a48cf11451ca62497833e4b9b648cfd5043fcb5315c10b495d57c16964cc19a72be4d4fd24a1c92b2c995334e57d1b2266d92f0db16a6149a92548c2ee4bcd99835149a9fe508b198d2fe4fcb483f48d9b65dc7f92f51448cbf8db1fe46c6aaba0c89b657cfd2fe1faa295d4d5310c199b2a648c409da35448c48d5f2a6565251594d43fc6456951458d2f50dab)
(br 234
(k 8 15 0x3c4b4933126f789f54c58cb4a460931468d9253fc5e49a95d57c246335912c657d431232ba17148c6dac657c9789793f1632c2878494ac9614fd2307fa8aa095f3141916246253f2825156d28432658caf9595b49a91b266515431913126153169c5b42be5e535574b194516d26a5a897923615b70fd2c21fe3152526a2463c4a091325ec2aee0390f21c4b51aa3126649c8568752f4c52865e42be50c50d235b4be9310bd1632f6628d5504fd16d2861da294568628453747eb0a1dad68878f10ff1c250cdd0f33f456952a28508ad1822245b41858916a1deb497a2ee6f4608551c21143c889312548b692f39237aacb0a928529a20c528648d6d1632b65ecafaf21a6a29594d5b9)
(br 241
(k 9 20 0x46c34cd796954c4f90f0872864952303755d6249194119a24aac9fe1aa694ac8bcada4d4aeabe16d16d2b258c5149f7042feb896f4c50f0a1b362fc624c19592c25bc98a1e7f8b786456d624ac89f95d5c464cb7af22f25656115d4c4a1a461b61632de9a94348d530704b094348d6d28a1435b4ff5044d4ae8a1b1a46c99abed3869d0f16f504286ac887b125045f9fe60c69cb489f54c5b4b495d26a1b64fd250c4adea1a46fb82c687b221c369d5313524a24ab493f2ba918ff09299a574cf8bf57c43ce1953282c1bce1635152f056cc989aac691b4e12309cb48876fc1b6c499b0aeb124d493163286b7850d231fcff0d310648cd7aa615d26a4987190f48c4d4ff57c97b6e2464c42be574b48c5494bc97f2c2ac8af90f1aa3fd8322628a97aee17a50c628b7963382695851aa27217d3cc5e96a2fa04b87743cdb2f4c51aa27e23cbc969262c29fa35a4bc36c5e99f25eb486d8a931437c6d92f50c314d79434e42da6685eca12d22d4bd1432fa688d29af615594943f4898354fd2f2282768ad1ba2265b49c9b11fa628d3a62c286154121e1feb4b5a097afa6284bcc52866e86f95a0b6a1e504c52865e4db1912823f4f3143384a95145141d64c5bb1bec886dafa09996f23c2f47e942314db15635e294629fe4c50f0ac95369cd301e6898ff5bd792b29189c97b2c660d5f4d5b9)
(br 248
(k 8 16 0x5bc2d2575892b27f8a193548c15d2c6bf9b6584b495917f644bdabe226645531454bc5bc35e66c698937bd5313e26a514e19af28666c70ccdb667f8a08929592da9a8b4a86918b69352baafb2e06da463846a9251da46c35ad2925286b1ada0246d29415b4c54fc99b0a1592fe3f4a1ade57cb1a6a1fa3b46e95f2829884bd41322a2b4e28a5749a84d4b0a462b2af92f23c5ecd79692ba5149a9422c2394ae93524a6289aa62bb8286798374a917a6285e9430bd19a629da3826947eb0a02a88a769aab686ecb492f5dcc982f47eadac486fb2217718a8799117757d390cd1771be6456d5642f45a4fd6152516f0bd0cc97e44cb516f2723bcbdb7ab68fd4d40c51aa7e86a9bac297716f1c15b54116d282c88c292f2a65dd69515b9)
(br 255
(k 9 19 0x21e6dabe26a514ff15f54c5e4c495f48c46c514b784ccb790e24d537bc9189185a5936ccff092ad25755f65c614bd9454bc2fe38250d6d2fa9c9790afaf636cc99534cc346615a51be38a6146a9433f56907fad656d4517d26a2a63b5450c29fa2725a5250b54d45b4b497d5142f6d09ad2fa706093145f49a8ed1fa514332b697d0b54d45f5453147d1251ba4d4a086d8e09833fd452842f65ac928dd1da5f5592d250421c7fa8ad78438ff27e46c9996919143e3fd455e42469a8bca8aa1b2e17f1c131a5eca1ada5f53915f1e654d331594fc5b4bd97d25ea28e18ff3deb7c0e09c9791232f276b2eb6865cfd5f45bd350564bea724fcb4b7e9286d97d2d2a285b4d99892d228a5894165cff1454bdf704bcd7afa54d392662be4946ead21694bc43d6b2a656d450b69791795a55319333eb58bcb065f44fd2313357c57cb59413067fb2ef3b721fa4c47f8b69712ba38cb095f2a63fd830fd1aa5749299a193494d79792c25fd592261695152f050c62a72d29890c56146a8c18bf16b4bd450d518a21ec18a0b2230aaf9fa15917e50c518b4a5ed28508c521d256e577)
(br 220
(k 8 16 0x2ee6bc714bb8b530ab49410bc9a53cc1792049317a50ced048c759fa5e8de8c12a4c50db05e98a204ed3741a4769791a26a8a08cc9a51393f5c1142c2ada2d263437476afa18a2b4354be9d93b41c136d0f18a284b49fa0e114a44cc51da354229bac28bb98528234c3622b5692da614dd0a09b63b4568b91627e90215a12f3145f9433742d6628dd2825f4789b615a3f4f3143384a95145dc69d912662c6c297d35a1771deb4a5e0db1e634cfd1aa2b54506ecd695f5dd6d4e41a69985a8ad19a9cab20d31fab49450bd19aacb5e133272514be9591452d2d7a1e15a334798db1aa7885dd6d35e918fa12f0db514a935a1fa1f4bd3142d2698978d51b6788b69772b291a8692817a3b46a8c5564c485e92516a3146aada1b6be9e201f5793f43f4bd1aa3126286a8bd4c4db1852fa7086f8a52627fa1e24a17d6dd391532fa60d632f6af8c48c52de50c32244d6f5e43cd5948d35)
(k 9 21 0x3c414146cdb12643def13e2d22de2c5893de21c21d2513550d231af38666c624cdb6648c515413fc624d29591992f2b68b197f4d4aeabe018a9fada564a2b8217e4d579052963514b7a62193514b78e366d0f09f95d2de1bc92b362fc514988dd43cff0db54c1b621eb7a6a0db36641aba1aab687598a32236cb18625c11429fa4a1855e4acac224a1912c56f50d230246628b53b46a8ff5b43f4b897f306a2a8226a624928bf8d524a6255d2364cd5f69c37c929430c28fe963515531fea081aad289f69c28a419b312624ab19fe878d98d99fe3556918910e2ba5b43ad410db4d5a716f0c4b4e9fa4a0eb5b49a96950d237dc27c28aa089f3767f8a09352baaf81b360c2e56343cdb13518328632292962355230c999148d5316328aa089a92517f31a67d5d2364cd5f69de70a09635152f0b7a1e5a414664d9b1892fc5150f3fc26a4984949aa66574b19b6af89a96924a564b094348c5a45e4b7a461b6afaa61e257ca2a5edb8928fd266514988af97f15d5847fb061da3146a95d0a1376314d7a4a6684ccb48c5494bf892ac2ac891a260a11ba8789295915958489a46505851454bd77)
)
)
)
)
)
)
)
)
(br 159
(br 203
(k 9 22 0x2c4aca1e0a5125272af8b12b2878df2ac43843c779265dd4105a8fd236504558ef57ced0e11e214a0e124ccd57c434afab26a8529651e22b21333855f43c9f13d1da494b2858c8046fab228c66a862ca57451a360cd5dcc28c52ca46c50d8957c2ba59458c7696f31257d434f4314a35cc2caa195d27cdd13d0228b1515592be4e4c296d2ba1622652512527cc49e213d1466e8334519ba9c81624988913e668a349478a1e0dd644768ae90d335413fc0bca8ab295931215d6240e620cb11aa92abe6fd6326656cb999b0355a55b4dc9792e65a4af81f9a7312b18af60c0ae851ac62bc6f60cd39fabf85bcc98cd5945a54513e3c43c44fa4a504ff1be07914a3841bcb19faaf95b1632ba595832fe7183fc9287fb064982c59f38c998afa8630637d45057c93165162504bc9fe2bd731c6189375835751b36c1a2728b48cd9691ba6daba1593746696d27a6f9450ad8c298933a5e55f18a528ad97f17f2dec9827c4ba1e6e4afb060aeb4e60cdfa1e6bc625690930e65055f062a1e312af9af3756336c3b65a4bb8d51ca5059d684fd09e9ca1fa5649e8ef43c294594e55040cd2b2ae9b93945a96d1aa78a720d5abe6045c46295f05292e0fdd51a2b287556513a7e9ba1be5bc71a8a1dd0e2ac8c1abe2e2755453c54342c18a64454a4a36c7693d2861da1626153d56415b33ee29263fc2d4c69da2ba17f30a5598a6d86d8ff595413cc6fcc48e51c22da858b6a720e33c4216b197336cc18162708d51ca36c71a4a69ccd16d35a674b28b699a9cabe1c238c6d8c88e324a1733746a8e51c66684c8dd28c20cb998336d650a90f333451a1aa18395431e65b4314634c095f50d0d56523)
(br 211
(br 145
(k 8 16 0x1a518a36cc282c4e11e236d250879fa36cd510b21e3fd6b1891ba33264cb7a4a1e66a87696f6143746a87690b332d299518d4945dcb5b0ace8c28f335ec086945097e3566d836cc50791e26a8e560c2be92b02bcaba1ba3b4718eb10b36d4318339a3c4509811aa0eb4946a86a8878db4955f3065ac495815b46b46a8db216c8ac6087ada7e86a9851831621e66ab3aaea822ee1256ad5f1a51bb33ac68b91b564c57d81334384af8529c63743566a8d5a4a5fb2217718a708ff1da5184396324a57cdb584326654314718d51cace857cbba86585c9434604614f357559)
(k 9 18 0x3bc3f47690d0db494b28e50e61da759c613d42d6310b3540934bc5d9d627a2944f4e542c4f4768cd3fc6a96a05696a3953d0d51caa28d78eb4940d51ca8584f4ff17a77aba514a185ec7297f3149e83b53d1ca36d431deacb3609796a9e8c51aa39430ab58d557428637c4c8db3fd2557cf10e515b2b2a28d5062aba4f45ed59286cd84bcbba1621c5f8ff16d0b295d36cb5a163fc36c7f96b4f5631651c23944f8b696514e9e92f2b20c4aca9e8e536c75a8619a8d824c5f9c21bc4f46693e5642fced10b13e594db38c99abe6e8529611450ad99f5b4ae99a2c4f31852fe5857704199a7f83b4709e65152f0b1ada56cb093357c67c2fe668b15747e85dc60d5b20d6d12e19a5ed6113357c3467f8fd2943cd450c53559d1a50ed2d4c68a51fa354728b58f3162a283f4af8d55b5636e44bc216d1abe322322858d53065285152f3222c6af9fe5ad655043847884f8634c09612ba2c5c92b270abe2be2c6594af9593852f19f3260c53840f4789aad089e9812822c257c68aca514a50fd071aba57d9d15f2dac09655ad0b0b696b2fe564aeb3e2f26045c871cefabe16d595452c217251a162be595e705c9892c249b562badf8b296105e55f5c5251ca71ac61360e37dcb09b9322216d787e8e109d6364c189495632fe564afa660c897f515633de5658336c25e0a518ab0ac62b2bd9832365acaf9ba06244724d6316b60caf9b618a28c575c916330697925071514e13fd0f)
)
(br 235
(br 178
(k 9 22 0x3f41fa4e4b117e758cd05289335a6e95925e3bc7282fc43c438cd3942626e8bf37c7785dcb1a7a334c19c65285f8e348d5f1231a237c779591043f46681bca325e4f46695d394294ef2bc37c1314bcc188717e204ac9ba1ba21c5fa7a2864e4b51723046294a4c857c6f9ba38c9f09194106694a48d5f123314e51fa5ea1628216a24679c5bd4326c5498903cb4a5ccb783b8a12d266983146564c50cd14627c4388d92f2725295e2864c4694439392c642ccd57cdd0548af14a57cdd34418a57cdd37c779fe0668e51ba29486b068786e9c62cc16b19a4e58313917697a1e564c508718a50c75ae635e43460c9798aa084392f2fc306ad8879562fc58cb9868c9338621eb1973286558c1ab6528588b1a4a4f4ff57ce10bfb4a574b78b18d78e51bc71d9b15b3064ba8228660d5f17e2d62da38cc9afe6accd8d790b60cafa1e16f30658d0b1c6918c1a361830be58cb49c71835bc2c6d79c757c574b796d5ccdd04bca518a6ea827f9b618a2fc17e7e82f45a93233458c66abe859ca2be2bc2a852858d2f31457a1e708bb95f46c73caf87e8791ba8591b36cd5)
(br 220
(k 8 16 0x2d6b698924a5e41ab4f5892de60cbd9af31a2c668cb79836141ba3ac7192f0eb25e7696a0ff1c636c6f96217a4f92f494216708668bd36c788ed3556d0d692f634c189790b1894941b62f90b3556d16934a989855e55f0768d532ab684bd0d615411851aa12f1fe708ed1c63ac79a1a21e728c48709ca2d4c281e257cff1e63b4b55b53d04bd0f2be5ed6d0db1ca3ac6aad292ab61852dab58bc9d51526158316b2ee4bc1aa36c999af5ac43d9316950c7ea163ac0a137476a5e64c929feb1a8a30a1ca67429450cb55a4d287790b18d3945dcc68e515a5a8b59836155f0e31ba3945e8ef43d3d1aa1aa34257d430d526c0b1334b78bb354e14343065ecad99d08f615690d0aee1ba2b56b1de3850f51559)
(br 185
(k 7 16 0x60c8715e12548c9e945052ac25744c4ad9432be5853d1462b632a24ccd2de5152f3744c4349410dd4bced1452da494ae9e218518a5b4dd1e205f3754524a6d9fe15b1da4f58908b3f44bc58ada306bb8c98b692e22c498499fe5ddcf08b7ac1daa08f128abd9433cc3cc508af96127a3f4385451ca3b4bf1fe18a344f13bc28657c789253fc18a6155f1e25887893d3cc9187995f2fceb)
(br 227
(k 9 17 0x1e646c43ca09d30b31eb21691adeb085dc77ac226cd199f5a4a28615230869d330a3ad23282bbaba10b21ab0b3650c131286c49592ee858eb07ea163ad2358c584df837b3613d5850b2c6bd8b781da6a8cf98ac4ada49436c8693d57450caeae234613d2dac4a1a74d7704bda3434d79712eec697b57c1b6979931e632670d9b1a3266af97b56c42c6156b3125c4a197f0c9ad65c55b2f61365ec5b559286346aead2584564bf9430d19432f67f8d55a4dd0dd1ca354929451452da78b221fe4bc8584f4b69452ba858859febb8ad8db1c64cc97afe13d42c7f95b5ed0f02dac497b56cb59772fe628b08ed1e6c2856c879fa26cd51c9514514d68b59b63555d504322238584c888ebb83c55d0d55b47294142c4d86da8621a26ca1ab22de2ba5850b1c6b5a462f60d55b47297730a5ed0b1253fc3bced1d604956d3f4635616acb5a461a331ab69852dee18508528db4f48696d24a7186d90b4cc3143c52527a5dd4357d9d)
(br 234
(k 9 17 0x565af12f19a5044952367c282694b4aba1fe8d9b128a564a1b062365759b1712ba5b42167f98316d504c88d78db48d6364c2c2a09591591612b2dfb4a1ba2fcdf1e2bd824a6d8f36fc3bcd78fd33ecd826cff1e64949e8ef4bd5b0858c49833141b67e8ed3556d0b1322634979712d25ed251832da4953d092b123548dabaaf857c91af26a424a565792c25a897923282c28494b092f38415e9195f3f45150b2625f8332d198357ccd969282778624a0993574ac8acad2fbaee18a48c7e9892721aa6ec13e3555d6943ad4128a6456d05e8879aaaeae20ff306ae9250df89b0c4bea374c528aa09915b41fab898558419f35ec19593364bc7fa1e21ac8af25a55b1af50c15d5e5590c498a6346aada06a8d6af249b46614b89c30b69252fcc29af0c55c52318950d9f16d0ee3549e8a51cac1abe33264c0c53c4a1b3637460cac96d286918ef8ef64448d612821bb60c9194357e070859cd48c515410a1a4643d592c21ab2163ac933d638c42d2340650d5f67c346cd8dd15d48c16262a825c437491ac257d855dc42c798ed3223c47f9af1771775b49eac250ca284f59f26270c42c589c64cd5f5ed9d)
(br 241
(k 9 17 0x929895e55d27a56ca18a18478dd16325e56daf16ce185646d8c1b3e2397b1632dea18fd20c67cb196f2ee4b89790b0b117a3543890b3c4b50c19e64bc4bca2a165fad230646c64d7717b3b667c3bd7758412e2fd611be3ad6312f30aada820b8a5eb18b0aee60c42c77ab256d0f036d8919f5056305058967d77161216ac94348c31a5c45dcc69616946aada1610eb262bd97768cad9a910b5b53d0d527a46d5d0c4a463fc6a92f4955f08590e4bcbb8eb0c49a92eeae93d16b51415e3fc9ea163bd5928625e33427a515db33e3fd0b286b49e217e5fca182cc5ed9f42c5bcbd9fe5dc6aad26e8758dd1e213d35e2fd9f42c19a6e9fe4946aabe15f13e8592f15d36c38c4985ec9f42c9795f67c15e8583f3364bddb15f5dc60cbb97b2be7fa1e1fe42c6e8bd0cd3b46d82be499fe3f4a51832ee3fcada8a1e643caf9aaa086d83be62b3ebb879ab242ca183945e8d52165f9c3376564668c4a86af8498578e542cbb8ed15938d6b48d9d)
(br 248
(k 9 19 0xfd6256d086b123be5c5950b69893fc5a487a5e35e85ac633e5c4cdaf612f27a1c25fa1abbac20f15a491a860bbb0a5c52f2da1c236d25286a286445a5633469796d0a2ad248cb19712daa191b16d585590cfa013765dc60c768db3d6c29af352c48869d3494c98e49af3266a4dd9255bc62461492a46b18494bbad29e8b198930a67cbb8bbad2b0aba2c60f13cc6e90f6fc2d2869254bc39e798c29fe564cfb36ad858cbb961694ac85a5897142d4d29ad2e25dccc9910bf3556d0b8b125bcbd9774941aa4f589236aeabe17132ab09693062d24e4988bb8c2977312caac22d2af8afab286830a5dc3cd7f3c50b0799412c45e9fa57c5acb79a919f36c216df993564564374788ed12ea096921e2ecb7afe32a36d613141695650b1da36c3f5230db57ce557448c878dd06d9b53425dd410c1a165dc769416955d17f5a4a19590ef3be694bbabe0b35fc798224588a099a6d8918bf3ccfd0a09693cd0d0a08bf3ccaf9da6a83c2c195b1935fd5d1772de5ed690fd645955b439460c72abe1691667284d9b63fd0f17725e564769e29e821e7f8f32d248d77169246b78919c32de4cc71abe1e2a187887f8d526c7eab6928bd985322654b4838a6e8d5504d28bb97f5a55d0979771c63cc6aad243d595159d)
(br 255
(k 8 16 0x17b2de2fcae9832b2799230ad97b1dc3c4ef3be7f85a53d2ba5b4778b0849bbe3bc929feaf864c919bb286b7824abc96d68d5f336ed83c4a09def78ac898a1619b584d899374c74d5f19311b564a0beebb85dce517f32238c50a8a3b4b690d0a51c6354b690d37442cb6a1e48c5b43bc728d560c1ba1a279a1632660dcf5dc10b1deb49e63744f5933061255b4c2a46b786d879aee3ac3cc5990f0f35a4a0a162d2b7afeae83fd0f2d221e7784f5a91aa2d6a287192f326ed8799d6bf83c47f9e62cc998599333756f56c0e52fd770f31c636d2328243c779bf5843ac494ff052a7a3fc928ed3bc6c57757d9d)
(br 262
(k 9 22 0x13d2daac8db08314a36c2da645432ee46d592deb483fc70a5e3f4d68db0db5c4c195943c918b6a8235e16621691897ad2b78c496f282c98625c92d2cf94310b1e6bd8d29692821e643c8597e3bd77584624508791ba35472925177584c28c497730639460d851855146aa8212530ac49933c4354a292533e2c2bbad2ae8798dd21e1e61e6a0a5e564b884bd9572d5b0624c510f2166aada189306634e54f45e46a93d236ae8bb8ff24692abe0ada163ccf105f8f32240aa6555d2c46e9fa2867690d0fd1de0b8bea3756d0f299512e5ddd90cd3755d504788bb86dada919431772d65ec1dc6a8ef43c91ac2216ac8d283b92f5b55f3142b237d0d1b610b3ccbd95f1366a857d5d1de76b0a4f41aa21636cc19772b2d29692be3a291aba1e224cd68bd1b63b53d21a72832ab09792d250cafa1a0ef2f6878af9cd1b6b4a7a5286b46aaee5bc11e878df1de38c7fabe1aa3147eab692867d6b1fe4f4c8867c7fa1e5058306287e9aaa08f12f22ee5ac9e8db5a55d021e859e26a8e51de315595159d)
(br 206
(k 9 18 0x57d692722461ca5fac20ed1e6a090f04bdaf374344f317a3b5612860ed48c7fabe18a50d591ca0bf2b6564f33550d0cd2161822a4589b62f435a654ff17f36c36cbd37458479a1a14648c6d8cd3b4282588bd1ba17716b2ccb489342c9195f3c47682c4ac98a2b2334498bf42cf33542ee8583c46ea163066da1e0ad99a858db5a421a3345fb06af86d97908f2f2858eb48ce5574654b095934a28c48c6dad257c3343b52f1625647705bcf32161e52312e3c48791e3bc051504799695757f0858c265416687afe06dade4e8bd1627e8629412462462fcfd3cc17e79a1a0bf3ccaf9da6aada21636c7283b4e33063955f077ad2564508c189b36c7fa1e0ad35a0be5e8b31b6858ed3c53d066dad17a355770b49e664c91ade0e51b6919c32de4cc5ace357c48d430d51fe3cc3544bcc515278871abeada4a0cd8ff5e50f3225b466d6916d0f33554107eb361e2d28dd07990f354d6a8216b1fe74d9f27a36d695740d515a3150b1fe3bd9317e38c50864d0b1c6354dd0e525e3bd0f56545)
(k 9 16 0xb48e4b2234aad8af9892eeb0a7a3146a84f856d0d1da36cd5216b68c19891ca64d5d0b49231aab195d37a246b689e9a32da3057749415950cbb92525e78897977374326bb9832b25b4ada1ea28294e519a2cc8685293d2b22c6334a29bf4bc644315611af56cdb18d35e5743556d57cdd0c290d294a287291b3344597e06e95f1ca7ea162c24f91b15f1ca4f4a29b61aa3846da5e0c2a7a6e8db28a7fa1e2da6142e2d78ed0fd5bc334acaee31aafac21b625c5f87eb26584ac9e62daa1a4604f5631e6a2a5e28aa18515435b4c48624768cd3cd5d3c46910b1d62b658cd296943c5a8ad95d64c1b66e8b50dd17e858ef5849e82bac1abe19f57cdb46c4352f06eabe3227886e8b51aab6a8610f4bc36d5f2ee3fc5a52316a9297a18519325e798fd56c5b543062adaaf8a1ab20e1286ac8978f3336ad876cbb959694b6abe9e877c608db2f264cc52b646d5d11b06bcff1b6385634bc5654351456cbb9450f32f25152f494a1)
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
(br 243
(k 9 19 0x584979433fc718978dd16336c5ac35ead8b5af6798bd95b4ccb195616b33e36c97b5e5ecad96320c6445acad885ac697b8616b614c88798a35fc5857b66d4104390b5ac4359b1a321a9797e1fe5bc42cb6ab65ec2d65050b58cf101b6a09e6df82d2709433cc778dd4bc70d6b5cc34658d0b049ae6342b19bd17268d2f13e3fd0f0b2b461a12cac899f5ac37ec899f5cc504b588590eb1a4616330a56d9f0df96b67d730b197367d07af62ca5ac1b64995b2d6b99c366c28646c7595b2c6cf875ade5cc58dbb092b02634df8759235cdab0eb386cd8858eb13ebd82e16a3546290d10b1fe668d68ff2465ecddade1625c8ed16b236434bf16f1da9e8eeaf82ace528a2fc5a4af9851ca514a510b21a3ac57cb08ab28a15627c3da5e879c208595f15670a1e5042ba859e246cd50cd2de1aaae85f945504789e61e22fc7ac2ca574f8a163f45cac62ecb993343c2161fcaf1064cca09731e27982646e8f142c504f310671ad616550c674b095d2da628b694330619a4989f20c51433acdaba788435612ba2cab1a82161286b78b957c57c858d19f727a6e9831e217ce3a1e7f82e6b68668dd17eae9455047896304cc9794a2d4628e51267585f9de0cd694c29feaf9da3be71c2c2495bb33ed58c0be629c3b4bb10b58c1d62bcfd05595e709632be2ba8597e15d2fcd89631e650d830cd2160fe7590e24a4e48687e8b9ad64e43c4b6a4aae94315d31a3ad630d10b928675aca588728ae925384768b59392863b4709253fca348d77)
(br 251
(k 9 23 0x166bf8d5ade58d2f0ac89f37e79ad61af386d19ab33e1e670d5b3fc574b89451bf67ce58654b28cfadaad8d087294542d634bc574bdb5aa08c98b335a0156df8791525bc669ab3744f4f14bc3c45894167cff56c78d4305bd651e2504928c9a8a7f9b60cf93d56c5dad6ae84bcff46c759635cc2b67e9cb2f65fc070aca4f4b6ab6b99a31a12ca5c5630b35652f06db261266fc37e179b627ae59452bab99fe878ac8b28931c60c4aba858f35b56b2860db35aaeae616d2ba5950b2e63ad6348c05f8cd1251aa5e59d6942fc58b0a605230409253343fa42cbca463fc654c497968cc0b3e4f42dac4b065acbfad21623843065f9e646c34a629251c27f8c98bb27a87ae62fe60c3847699a2fc1622fcf335472a82ae842c558ff43ca097316b3063fc67c55a821c6878374ff21e2fcb5ae6aea8a2e6a1828664cae8cd5cc9e9fe2fc4bc9e96b43c58cbf983504326c18c18a338ea19631856ed2359438e6fc788bf7fc3543265a56b39a4bc9c89cb4a858ef43c3846146e56d1465a56b1651ca9c85e56550d2356577)
(br 259
(br 187
(k 8 16 0x53849b567f81849e8b942c14e7689797e21a50cb53ac594929de13d3566e9feaf830a3bccea7a3959b2da05acd53ccc1a163fc758ef0ef5cd5d06a4ff5cd631ab27a6143bd2557cf114510b28a2c2979c22642c258d0b2665589f0a11e258cbd0cd1461e4384bf1e26a85945e5612728589f25eac8c99653365cd6b049b5610b375931e27fa1e28a1e6394d50f319f57cb08a2a5e58ced16525e67d6b14533e6ac2ca58dab4bcff50431a574a09652fcb19830b9aba58ccd0d514a5942f41fa42d5d3545283c8dd19ab087e8eb306b297e1ab4355918417e23ceb216286718669da5c8ae83487f56424a758e32fce50af0c995d2b2859ca10b71c5f9df156494e10859ba7f8ed28c2fc7590b2b23541326e9251aa3b4a329d23)
(k 9 21 0x25e31259459453a5e7f8c49d616130a5cd9f28a2e638d5d2c6594584ae97f2c6d683ac5aac258d910cfae656c42d630b5b5ebfa5ea08cd92f2fcac85b54527a4bc5ec9e8a2afe56cb6ab23025ccc497f1c6ae9633c42f666cb197f42c5fc5389b15e9789f066c97acab99fe878c48b6aca10b28c72ad616b33e8589314eb1a4614333a2d6c09852b6cf86d92f15b37ecfae633e6fd7b19f2b642ce1b36af84349e89eac2514624b7aca574ff1d613d1da7f89ea1638c2ca3081f462b566d88d90b4bc2ba859ca564312a19852f69e9baaf8f30ff1311fa7690b1aa38c6fce502ccb99fe18a7099a322624b697310b4c442dad18a6d82da7fae6979baa08b689312f24ab98b3159356a184f55f35e858e312f3ac2a4628858c52daac9e6788af9631631fedf8928d52ca36cac8c216a3b4718db2e40db614a1a163ace510b0dd1dab996310636ca348c2de29c71a465ac504f325e37c42c7992f4c4bf05c19f2b636cab3cc3350b25e24a514799bf12f50427a858ef17156caeb3678851475b3625e5ad412d43363c4f319142c979332fc2ba19a35e66cdb17e4bd4142c759ba15b126798f11333bc75ae613333658cbfa1678c3c41266dae65fd2f43c56433e33aaea1632671ad60f31d628d612ba67d7306d9af42c75ac69186e26613357c4fa1e37c7185f9de13e2864cd5f1632b66047e9e3286cf9930872be2cd9b42c2ca3c4acb367985850b050cc297167c5f57c4d96319f10eb981fa8590ec999b48c97)
)
(br 267
(k 9 19 0x12f0f3302cd993092989028c9eb366e8b5584584a0b967f8585bf3cc4f4cd86d8ed1de0db1dad7b12b0876a823c6b69451fb1d136c77aca97ae61fe3c5430f31652ba858a715b1e62b6b99434bd7f0b314615b504f30515592ca1fcff07f6fd9b0ac96166d0b5ec2ca85885ab23b5630a530a5948692f32219b514b68c29892da1da4f57325ead81b66ed9b33e5059d35e1b6b9aba58cf10788ed1f332679ab637c499331de558768869aa3943550b1c65a8f99a313d0832da73d7319b32621cb356c519430bf92f19aa0a164cc719bab58604b28c142cc88f31bb38c2c2c899f0cd1b6dfae610b14edfac6918624d2b0a5747459d0b590d322b699d1cb50cc098510b56d9f07f9b64bc25e1bc919766fcad96b67d7313d16b15b0b9a7a5d9fe1d134a4992313e7596367c5a45c85aa7a438928d51ca4f4b28634ff1da48ccc891a1eb999a5645649190d2fda313d13d0e32c692b3e5945649890d2fd7b0871d61db2d6604932b6b99c311b50d9b57c1c45f838c4c96528a8795f2943c4b1087a72764b29693845e8af8574f12ca3950b2366a8bf83a6ae9aa5b45153d3c4f30e982f37e42d0f15f3466fc3f90b374788f31d610b0fe28cdd09e94524a7888e50468d5f77c1612b228cb298a14a579ba34475866941302574ac9e25382b52528a504ef3fc0379e25950b66c1767f8f32fe4cd730dda162167792f43d6b12f1d613d2bab99e204717e5cceb1563461dcc285f3fc4c4719deaf83cc778e32fc574b196133460cb19454bd413b4564ca9252c61ca38c7995d59460c438a31d6b98ac9630798e3146ef8c15943b485b024785a4e11e638c585591463b8b289290b2ca38cdc99a5643b4a329c494ae83ac41aba58cac838da32c676d5f5e45b4708fd2be8687e925284bf48d77)
(br 275
(k 9 25 0xdf872cdf9fe16b6bd2f1e6b48b595b1892165eca19e2cd8978988b32ba2b6574294c4aca514dd3fc758f35cc42c7295d1c63ac19a4f4ff1d607f94a36c8d89f335430eaa16b18b1b7e4cc3b46d9c66eabe1ca51497842d5f1c63ac7f8514ff1d6b99ba1892da57cd19fe25e758e31e6418978f2a0857ce51453c413d2de3a85f2b2334dd15b2b257ced3fc3b51b0a19fe17c929d638c4bcac93d05cac2514b2a827996a12568cc982cc4395af784db7e37e19d5743356542c798e35ac6ec3946e9591622950b1c636c75abe16221c598f31d636d73062a16b1a461c61ab48c99abe34648d630ff0a748d731b60718b313658d0b2e6dfb2607b13e858ff5ed0f0eb1e637c9790f036ce357c4f8f321e4bd312fc17b35667c4d9592363bd5f1da3ac9302992f2363c4778eb24c3f077a5e378778df21cdf87095f2663bc769562be5ec64cbf8adabe644e194117ed08b293d28a5285755f17e0de4bcbf9632be87ab285833a6690f18aaf93125e24a46ce59bf0d78e646d2f5cc518b338615f3c5433fc1c356cb79ba57c778bf1c61a533a5ecd7abe2fcc9a16b58594cd25e25e4f45a4bdab27889797e79843c559c242c2bce31e62d664cb18dfadeac8b99932d62c6859462be5fa463b8a10788933de5ccf307894113e79ad61452e2cd96d2ba34236c674cfad6a090f42c5acb9826c438a35ac9f48c2da21eae88799b4f50b0b1a163ac71a460db504b49732464f4f36fc3717f16321668cc98bf9652b2cdbde72c66cb792327c97)
(br 187
(k 9 19 0x5842855f6842acaf8c1a5e879411ba30a314a289e94519a574e50aea7a514f10dd8ef28a64497a1e1ba5f8f15ad0b12f46c15f2d2394a294a8589f1e250415e2646e8f142ca08835ace312f3ac3ba2fc6695f25e25e2aca295d3850f28215d42cf102eda32fe5ccdf93343d6b2366a876d5d10217e204a2a822033e657883266504b9ad6133584a50ad2162a4629e27984bc50a1a3345bc66886ac258c5bd4510d57450c1dc931bf1fc6a41994eb9858cae96d334574a3504dd12f3ac33e628cd3cc778b98494cd27a60d5d3c42ca574dd0b09892626e8f14f4c28688b54955f0bb306494a2874cc18e108e5ec27b07abe0bc930be16124c71c992be859ba3442be6e9633c50f3fc4bcc18eb16d0cd0d52fd5d2c6a08a19e20dd4f45f9bf097b4a2f25f9de16a13d2945a97e16a669c60cd694c29feaf9da2be24a74cb1b3e272c185b5b942c11cf315f2ba718a18b0be602f584af90d6ecb1b8e08a27c0feb09433cc8791e1ba494788ed16542cb48e329c32266c625bb4342d5790cf97a3443f4e31ab3843ac719ca3562ecd55743f4ae8d55943ac4c88358c434478a10b51c2719251aaaf8709652ba3750b2fc1fcb294305f9c2344788e542c1c45087f3ac870928d55b49c8b49251e233a3c4d50f16155d19f504a18504b49c23ad6305c93918a758d51c6b29620c995d42ce509306aaba58c62a16708ed08318a574768ae9c2494ff28d230cd37e3ac71860d433222163545fc9e9e66140d53cd0b574758ef66cf10d52da3bc3345a9451ca35486ad2374bf1ab18a354c28728ad356584ce9854f4754718e5434aeabe0bf1aa5e55d28607f3cc6e8e31613ad0d05794a2fc868e33952306745fd793c43345894538c288674979c128a529ca858bf89f2364bc43561272708584709ca2f4ef43d59)
(br 75
(k 7 13 0x33648c282284599432e63f95b2160fd42d0fa464381ca5e8a52b230a9e8bf42c46c14342ddb24a2c653b3e1e25cc87b3613328685ade6d81ca538a50988be879b65645f91b35417e779231aa76abe10e35621ccd9a357cc996f15b5fc9f)
(br 27
(k 7 13 0x17b13e56c5382b4988871de32267d411e25ccf35ac28a5c59b2c65b4ae858cb2ad60e3374558bf27d4121e85817a1550b1c6b586d87590eb9833e718a35ac9f48c1ca21eae88799b4f50b0ae8aead658d0b2e63ac71a461b62845a8f12464f4f36fc2c6858db2363bcb48515413cca18504f31deb9858ccd9712de8595b24a1633b4eb1de78868cf195958ccd97f0e11e229d7343d2f)
(k 9 24 0x514df8e18db08337eb58f35a45acad85758921650cbd9e2cd826ca1836c1994a514ae8b7989594dd3fc758f35cc2b4c28c51da1ca1ca9e93342c394e31d606629c398cd99f27a2de27ccd50c2b285ac64cc3b46d9c66e83fcc50ff5944f8e51aa41abe1ca3349787f9652c60832be7f83955f42ccd028d0b236124668fa6b4629b610b58ccd85b4ff5cd2f3744bc795042ca4f4e52b22da78837e978b99434f4669ba2da50cac95f3b4ff0ed1a28d866ca2a7a4947692f3ac7184bd5b28a5944bcac93d3c4f32d42e2594cd2ba09f1e2859b62da3ccb0ab20788e16456f15d0e5322b2a162de798e35ac50cd19bf16515d42ccd1622d668ce31d63566dabe1ba494788ed1e61fa758db5cc1ab2c262a16b1a461a342c7f92f1a32b2918db026c3c9391fa85b7e07b20ccd9fec983741f4e13fc918999b6b9885853a460fd42caf92f36d6303d89f42c7faf68785bc5396348c1fcbd9e62463cce31be43c0a52ca35499a163ad5f1e621657c9f10b1e697a625f843c7b058ccf89b2b2afa1e3b4718eb24c1467095f2663bc7695602b6498a90d1ac2669ba3b4778f128a9784f425e6eb4ab09452bae5ae62b6c99431fb1932e64bc929562e6e59435bc5cc51af633a21c62931125236b985aa86af9fe1fe6fc68c7f89eaf64bcbfa1e37e6445f8b1a5ea08b295d0bf0558a616c19943266438624c526650c9b1fed185f92f2b2d787e8bf5ed5f42c3b45185984bc9eab6b995f1466e85a473d732be1fcdd2d4778bf1c60a3162378ce97b35eaf8d797f2fd0b5ac19a4bc768bf5044bc9e9593c4f31a30ff1e615e71ad658c18ac990d5bc18a2ace11e633e71962163644ac96b21651821def2be5fa463b8a1)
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
(br 158
(k 8 17 0x1251fa2ee1bc979632be528514b18af8afb82718450c2ac61ccdf26a528f128426a3e867caf94138cc98729351a23e84bae6528334a51e250b3a26a3bc182b183f45d4cd57ce31990fd58ca292f3747794a98838d250d357c37c7189b15e5293e0be99334651ab624c152668f11de9887894255856ce51e22c4b302955f43426254850a160af2c6af9c666860cd395f2deb18af0ab2c22ba675690572de2daafab602290d5a4c094a9899a7e8f107e96325e4d458c2f847a164d47e9131364b8434989365594a12658c8599a728594a915e0730627e94a2b614aaf9652ba46d31374db13926a1892ba858ba86ecae8691f50b6745dd35262728a90b51ca6e8d30518cd674989de5e80732950d16614a57c8599a3c4df26214226a5e89d14a434db06245490b7055b139564b195f09796f56cae95f4c4514c0875197216594b1961294b3374ff)
(br 160
(k 9 17 0x2c66d89f37c56c728b19c2978708708b53fc2c6bf9332de6dac22daafa1a2462da69c1bcd3b2e21669d7f2eeb184099f2e215a1b63556d2fe98870aeeaf85bcb4a465dcafab67e865cb4a165fc6452f2ee3fc3fd5b5141694bcb78cd42caf846c56c970ba9369198a07d3f43350d26217a2445198a729b61614340b1434db3f4b685898a2ccd51a63fc1b6868b10a51562044f8b13f4334858c5394df05fcaf8cd394db1627185a4bb8c558ca28b4889272ae862a36708ef5942d4354988812f4668c28b698525eb4820cb7b0a5b55b0718e157d3327230a5fcb596f5950d0399ad5b43857716f4c46446d4598c996f645750e31aa3856d58cfd1310708a958cb6b226145b55b515b90ad98a57c1853124cd5b2be529652ba708624e138c1c65a4ba94a0b494abf85d4b48932955f36c1652d2ad95d36cbd0b493956caf9c27e85fc4eab6584ba8ae89357c18ab58ae9691a6af92f0c299556c8996932e919333842ea25cc5166789aa11b56cae81be6d8ef56cbb8ff1c22ccc51e21c21a513a7e9b64bcd55159d)
(br 154
(k 7 15 0x2d60989ca304db1fe2ee6a8fa1825dc2e6ceade7e8bf96b18227442c7f95a1af382434c0ad61231b6f88d35cc36d7f0f117a354708ef5bd3956417e1ca3c45a96d2fabaa1632e35458ad65fc75cb98d68b996d42d6f1a165cdb1773847fac62e65fc5987f8d51832c65cc7096b1febb87f966a2aba19d21a3b8db0e35fd5f)
(br 162
(k 9 20 0xb13c46982e85f9fa7292f02444c9e234c6e9aa16b68c698dd02bab64cc1ba5a4b296b5dcd3b461ca15aad972529460af28c9f0728ef56c0e568c4f8d315ead946165146314e51beb195626238c928b59ba34c7797e1c10aa314f11de1723c4609be5885d4354f1162ac8ef1be3745fade0b9985374569693541911f462ac66dc2cd6f0ad3c4559ca0a558cb59be97a16058ab6cf9b909d1baac8bf0dd306b2858cfd0ba27414a7e89d16b374a10e55e462a1618a5581ec9d07127227c629ba979c209b2c64cc89bae09715637b8e17560c674b2ad64cc2ba71c352c1b3ece86757d7055b0fd0fd354b2899a1666d6f0fd1ca1524b85bcfd3041462bd6b1aa46cdd1bd9705705e56b65cc1ac6f78be97510b5bc2da5e4adb2e5956b27c64ced9b333e17342cf08bc9ab2e6cbac618a29460931594acb4e0df56c578cd9835bc5c8c196f1a158cac96569c5ac28c99ab62d656cb79391715b56575d7f17f1a5216b7805eeb84717969cb7a165b470ac633a6dcd3ab2979b6099182174df1c232e2041f4979320552a4498a327c2d64c89f42c7085ccae95b2644bc9f1c2629ba12f0a60932a45986d8a332a6293218a1a49f102384dd274199674c886dab658c5c4992726e8b11823442cace939384a50b683517e27c529ba344ad065d6333a6f8d11c29282e24c9972da314dd2d4ff)
(k 8 17 0x13a2f417938478aee604cd0f12c43c57502e64087d334d29c238c598df5646d8ac826d5b37c698d51c6868694868d56545ccd2b0a75c4959d03a9c22f46a8eb9b6b69fa3a205ab32344cd17aad870ade32628cbf8db173564dd0509c238c6e8db2fe7eaca1734bc2cd591770b35646da4a0dd384614b79b6354fd0628fd36cbb9731aa86ac20fd0a103cb3e6d96f1e2928b50db0f26a92f5b471c998cfa4a4bda50bd21a355751992eab283445eb3a09199a36dc12848686a9ba5fd5957c1970489422c47897a6297532a3063546eacaad837836c4992360d5b0e11e242d775cc56c56c42cac9135dccbae6b588699d57d5d)
)
)
)
)
(br 151
(br 160
(k 8 18 0xba8a503a9c23ac7897a19a5685f59530a10b1bd286b78a92942c25ec7094a6682849888129420cff37c19a528a34e56509d19ab69ba0b69431d646c3c5630af14ab29fe2f4dd1e65a81fe5499a2d4c51aa0b495b58c15ea18ad8ab1bab197b5950b04b8f1156859be2d246cef1d6728306cf9d65acb982fd831852e6b0ade2ea1735d4bdabe8d83cc62ade3bc2053956c0c5286ba82f462aeadc9d65cc6d8315ad3327fac676836c3a8b51622f46aac64e4bd875ce11be1fd30ab99a32862fd6f27218a2ac5f9890dd156cf96b58c2de58d73262b282656f1632da624b097b3b4669392d25a9fe06a92e5956f15b12e67d393cd0d0bd9ba37c5cced1aa2e66d836c568a1374b4a161ba70854898ae63556d0728d51423e836c99112322224408991b6be8e28992fe8449c96f284dd59545)
(k 9 20 0xb78a550c18a9c898a7a2c6a19d624a6a91b0314ed3ac7f8b182e6528858e158dc70b9b8e42cb51b929dc116516516a16f1dcbf91b2722feb4ab67f8ed2165981c2b1a165fc6dabe1d60b4b4a655892ca7f8db216216594b48db2deafa629e83b4eb1135ccb48df54c2b2634e50ea9ca2be5ccb199a285652da0b9942b18b6875d613462b5633345482e68699a1950b3284bb9bd19ab4aca58d6f3fc0ea8cd5949e94a21c16f0ccff27d691da6f8c196f2da2ca708b79da75a862f60a706e27cb79fe16f204c29c236c102191594a92de7f8b196f42c89ae65081526656516d14a42c14ab898ab19fe1a337a24c4c9528d91316f15660cb19be3ac17358cff36c2e675d6d2b2314ed5f5453743ac728dd10b14a2d4af8275692be1fe44c8596a395311732bece8384f323644c8f15f58486a7a1da4340e15bcf308f58caf870ae64353d1ba5e55910b1de354728e12da2b41da42cb2afa6ea8a5f857ca9a721824e43acbd15a4c41b65e91e1a236c5887f8eb1de5e8ed5d41a2858374768eb58d432a62861a285abe5a82f4478afac65642b2b1a86858ed3953d0314c11babd8be8a15bc099645433ac37c0728d218a37d3942d7d3520a9374a12ac5882a4a11ca6d8d51da1433b4548c516275ac63bc1da6cceb2263bd535142d23447595b3fc6d8d5494f1)
)
(br 111
(k 8 15 0xb1965434a28b188699a3b4a29562d656c9886256f1654c53d066aca5bcb68bfa8a4c41d452a7ab48a28528c53342ccb095d28658c20d654f54137413d146a29ba4949a8142245452825889f314f10594b1a167e90d0594a52c63ac3aa1a7f8594fd27a58c7689e8e52366d92e085a7a434a510d6141d5651ca55814327a9295a282629fe36c858559ca7885f49c87258526250d3d143564a52a627a0ff2944c53d594ac8b29596141f4e52365587193e13e2869e9da6e8139334b18c11ba504a5132718eb0e65fabe10b156a08b794326a314f11533b4ef)
(br 175
(k 8 19 0x728bc8e52fc262439332a630a4f4ab02ac872fa564bd18a2b4d313326a5e4bf3b45a4b28788bf4f49992542c2ea869250b48e29392ca589593ac1e2b796316a928db0cd1892de46c66aca564dd030b125dc669daa18434b514a5949292356c5a4594dd1da988c18eb0708ed1e21623b977172b7878ac636d432f656d352ba2de2fc9c85f8cd1432c66d939434314c2aba262334ae8c53b42fc66aeaa083b48685acd193129441b3ab7820c5aaead585ab3e2722d41d6ba93503f8f660dab1891c23ac77aca24aceadea184c40bd1e298942335432c24956f5cc43467486a72584b99261c22846d89294a3565ccb298537450ceb075a8636c708fa2e45d4b69da17317e759411b6384b2a1ab1a7a7f8d5)
(br 127
(br 191
(k 8 16 0xea1b65d4c515a2e41424f43a9c23bccd0cd0cd314ed03021856931a6d82e99ab28b6ab22d658c174ae95b2c66d85a5435654514503eaba16f5ad4536c654ae8315ad594cd504384858714c4aca724768b2a8aa18a1a629e8595410adb3a6bd451411d44d9434e4dd1750c994550c9c82ad432629e85599a6e850d3d2722eaa08cd3b4162628cd3ccb50b18cd3b437410e27cc53b5450f32d658ccea7a060ab2574b19da2f462a6a1594d44d59d4e40ed5653d38a2c6ba8c50cd9731ab6b468ab2a28b986dac65bd3550cf10a0ade5ec2d4f301bad494a70ac60e1216b19464d4bf)
(br 203
(k 8 16 0x1455bcc08c08cd5654313d5ac67458cb31912e65ac315255142f458d4524a9a8ad8ac94526ab799d2c69c8c081daa293527ab196b5cc6acb9ade66d433c413d1b637479ade5ed5b14546c375592ba18a9a8166c999b3463cd592ba9cafa2b25bc2d619d15a668a35dc9ea866e95d12556c3142d4d11b60a350c9e86bd93286b791b375455a45a4be8b11b60f32e62956f4f44f4b68bbaeab186d9755145dcce9392ea36c77aca1c218a36cdd1125155d5041d6a18f11ba0791627589c9bab2815ab7ab25cd3518558c3846e8ed0ed2eab7ab62c65d45bd6550523)
(br 207
(k 7 12 0x1c25090d0768c53c54516f16b514b09ba1691bab7a622ee28c768b18efad29e9452b20c11baa2820cd796f13d24ab9aee6ad633c54319d15921a6757d0929455dd9b3029c8b78345252eaad86bd2558c6e95d10d50c98a4618a1ab2e6b78cea727450d0b58b9ac2b7a7a5d45dc5dc585734345ccbaada3ae5dd3d02eab7a869e8c56e56316d0db17e3b55b51416f5ccb096b3142de76aea356a299d57541)
(br 211
(k 7 13 0x2b4c496f4f4ac9610ef0b35745ec494baade326574b9ad6a285ad4558c5d44d8ef27a5b5593c4574b58574b99895bcf14c417a574acade58c2de6295d1773b54524a9a8b18a306daca58c29ccd5bcb5828ac897758cf150c0b55bcb291b28ac882d4b596114a5956f2362de59478aba9e8314eb0a517e76aeaa0819ab7ac25ac372b7aea50c314c29775749295b2b24d523)
(br 215
(k 7 16 0x16f10b1752ba5955b48c7885d4758434589d6335651c2b79591652e60ca9735bcb193936ab299a564dd16f3c5430c99ba2c4bba620eb8db38eb796556c2f26056f644be810e989775943c5591b6a1a6a042c875642b4bf0c52c4f113917e46ca19baa28163434a2b225f8ae8ed3343b5750dd0e12ca5297536c5943b5755dd41)
(br 219
(k 7 13 0x4f4177614b69735acb09ba16619d2d6b78629932165ad6351418a3bd45564f1070cbeabab5a622c69a8b58c4ade0ef74ce099d3c5390b9b0642c74c5f0ab2e628ca717719d2e666ade18117564c419731d62e61dcefac6bb9e2a18858b2878ad20589d6375655bd430b11ba9885dcaca865cd352c657523)
(k 9 18 0x4c467498841931514314f33124943bd390773565c5433c44e42c6594a750cdd15b16550d231630ef286d585f95d2ea9190b0ed2b65a5b92ca5ec21aad96d1451a45096566d410c4a7a564b08a296521a6753919d18a5e4be89a9755642fcb78ac89ab22bdab6085946c9ad62164f49a93958cf109e8ef3aecd8eb2c6a181ba3b55950c3c477b560539561ec37427a166cd4358c2caa196346c374989352fd7315d33a4345b4858c51c213d5acdd514988b18ac8c689d60cb18d98565452cac9a165bcdd50d690ba9352ca575630dd64c758ce9612ca624435692dea1a462725bc6556328a2de515650b49d5584ad91b2ba1c2b1a7a16337276aeaa0aee28a3c46e8b4aca48c5954315d1dea08919412d256db916f07895666d5b19b13135666cb299d4f5452860645652da4f4dd50c98858a8ab48668b299d4f431a3c59b5d4518b7907906eb8b1b56a085bcd59633c4b48b79ab17b2eab1a825f8b19410b2b263ad4348d7779c2164e491b265043c4b09411ba5acb283345196d27a6e8f31de3c5690c9aca3c42b285ae6a2a862465ecb09d62b25055b13d2f6374919416ac28a59827a4d4f316670d5b2ba15b4f4575393757d036d6527a3c5431434c475ca19255156910b312494a1860c85a866eae619138675d65143386d58b29cb2eed1821ab09452b6e5ae6a083cc759834f49a94515d4349897e16524a668bf2ba1c24d5592b691ade1734f4a0829cc18cd3754346dc70574e9aee584dd03ad251deb79633c45746296516334a59438e6696610d36cc53ceb096b0b09655bc8d95d2c6315775045848d9255642de5ed6b2369883c5252824f415b48c52adece979141435390508ada465f5394d5bf)
)
)
)
)
)
)
(k 7 16 0x10b5141433946285749c8c52d6584a196f5dca99da558768cd18a4ccf30ba9ca85a822862d2a989eaf615919a72ade2fa31458a8a78813d2acfd304689250ba9fa1626098a15650418a559412b4ed0438a32b254cab2f4d3)
)
)
)
)
)
)
)
(br 187
(br 135
(br 75
(br 119
(k 5 12 0x15a494b0856946ce9af2f2728c5125334262ad93b27e53c9c97a27634415a2fd2538cc9)
(br 117
(k 8 18 0x4f49a84f5351466896a13d25e44ca926a26a5188697e2bce50990a5aba548772da434c50af8208a096671ca93942fc3aa1a2845c8f103d13a434b510d1426e86e84e8754bc9a81d4dd28cc530c4949a8cf27c434928b914b30c47830ce5044d7d2b2b0a1aaf89288699e3953510d3742a4c529452c9c94127a4344f56d17921a1fd5f0a324a44c8698a07b24a24d4b276296565394d431414b282b198a5e4a30bca6a5b45097e6197a04ea6a5b4bf16a314518b49652ba18a9a9410518a952d2505fa6a28d392f5230ae8bd29e928285254f44bcdd0dd15b2c25d53d28253d6d0b69613747106797925e56cb2a4a5fcba94f2765042e26152f18625e4ec578c32a4baa8a628b08cea7a46cae97557c19d574b795952c3149eac653cb88598b518a515754d4c9)
(br 120
(k 8 17 0x18616a3941ba27d3d1a239492986af830c7f2ac918918cf1ba2ea5756d2f40d11665aa7a5744e8bd28a648d512316330c648a295d282ba8a2a5e2763751319a6285b53d0cf0cf4f43c8bf24630d25008f58d7d57d3d28a979520fa2b45f87285a8ad19a988b34f4ac8276ae9aa16a9e8e34e42eab193927e5a4ac83746299e2c65ccb78c33946a8314e55a5454bd0b14f2c62c65f92518128ac897504e99d354284bf146ac8ae857cbd16aba9594f535)
(br 113
(k 8 16 0xb29632baa591321a28252c9e95d6246843f95934631e4945697921aadada07f296505130af1e55f092ac60ab3946889f066a5a6a1833ae46ccd2261ca3743f4af99a13e39454a261ca1046e8bf0a91e4710cd1692be98b06a587e8afa964d4a29594cc075394668b5312a59455e427a728b521a3742be5499ab198615d19d1725f87915f15266886af2a5a4602d57933a9296121a3756d16121a4f4d297516a16a92abe15a4345a852d0d35ebfa6a6485848d85d27c52c6688685d17e1712e44499a4f9fa28c1463e9310b186f1263b9394353515d0bc8792ac5a82e4930f65f8a31867e86745585c8ab1e54b57c669ca344d51750b29422f2558c33349a8ba99237428ca793d1926bc508ae8c34c42d48f2a42ea30cfd28a4d4648dd1645d4294cd13233c648dd0fd07d3741d45a92514a669523b8ba8b094526a2f260d4f2ea518cd047b3a30d3d3950b)
(k 9 21 0x18a0669e87b4eca58598d085f14a4cc9f94f60c2a452854a621dc59a7a326674b099a2fd0b0a31665bc2b93327c13e5954b2be584ae8c504fa962fd0d13d2c25998614b27c448b31466a8548c51a707f2b65199d17e7e851afe0599fa57c5fcc552cacaea16f30623c334366675a55d4b7b561a35bcaebb62ca4c492ac6af89e90d16a2bc1e40f2528bd1463499d1567e83bacb9835742ad6525e548378830ae952244498ea2ca4c98aa581754c53d226af8ba94b58c33a3c8cbafaaea6a18a5a42a5652ea5744f4b2ac2296574fd1a106aca54f4b289e13a3c8cd57d411631a127aaf8c5062b12ae9350731467ea762ba2ca5745c8b313a7e9630fd132628ae9754d54512526a584ba945564c30b50baa1a44d630b65e41795f45295a17d13c2e96a2bc7113105fac68689892f13249852d79262518bc92f2c24ed132a42965184b0b29ba2b4868bd4bc57513083174c503e9565643f8c508335e58c52c559454c462aea9a99e2c22fa374528258a51fa30c5c946a281af58d912e6a295f2c256d2f12f3342ca979891fa9d9350618bd28c3c8558bd09d14a398a310632647b3a0992ea558bd2cd3d0bc96128c66a9e8585a87925e29e15d2ca675233061565289d1e4b984e9313265cc731661722745298615b63c3e8ad94f28abc8ba9a116c599462965042baa595b29e505232fcfd2b218f28a564a30b19652d2a2a5e3345e459a760faa7a1602fc3ca462622ccc3156a58644795160703ea96514ac8a3156678558bf2b231a275452d535354e5)
)
)
)
)
(br 43
(br 51
(k 9 18 0x5093e224408a921616932a28c5894217f52c9d8b14346281ec4488117a5a4529422fe15652a1a5f8588a08552a46a8d10a119a4085187e9412ca8d85528a204a514117f1a22a59d1251fc3f46aa8a4491e0a59412b2ce9455a4ca86119d0cbb3aaf9452945593e24a3748684946e942518c514b16264c5195e679c2067a4a27c3e95a2745e8c519a296868574b2969312a595913928a28d7f17e0a327c5fa9e4f4dd3fc48c708709421fe498668830751264482c4bf1ec434cf093374a90e117e2e46a8514a5b2e0d3214bf63c14634cd514f334678e15e41423745695e28c548e24f82da6199a1866e90b19e296724e114b06698633c334e1695e30cf12642c588e163c8105159729e4f8a30b521a3345194527a479a27183349a9862be18a4f4af93e2a4859ba15e28a4d4929522c44f84f98a6781c928c589026186915227c3e8850bf3746697a11e33c18a4e8af19a4f9aa28a1aa5148f2f253cd13c40831469898648c4c4548fd2ac708ac94b1fa2750d0b513a1461466046694a0b513a9a912618618a5384294698c31c25e4ab0aeaca674294e113a1a752cc348c3c49e8792468591e03493a5e45853b30c28c3d9c2246858fe0dd131224c30bf1ec11e28c669861f4a50e10f62943e9560710ca4283a91e1f4519aa2f223c62a1657820ca515e262314a333ce50bd0e10e103c93e67b2e1c25c45a8af13a24a3f97e868578fa0c326a1fcd11350fe7285f8b13848f09d97a6986193b16233c7f8bd314eb)
(k 9 19 0x2fd4b324a293d27642c2145acdd14634c5a852cfd12634c9a9390cd1313f4af9350af95e334518fd52c9c93e6a85793531e17e23ca942c29616c5a9ba2946a84309f2963745c93d2bccf38c5e84789f14614a42ccd02147919a578bd13e29657c514a5a5e29eb5a6211b52c2ca9796b514c50afa724c50d3749a821a57883374cf3fc27a4bc9c9fe26a3142f8dd0c526a4f9aa38c2bc38ca924a3545e89f2f2314cf3c409e94f2a45a8a549453d353242a4dd21a296192504a5a5e434c505f92f0fe28cff14b25e6297a34c9d84f8af1e26bc58d0d13b5e46299e7582bca791e5e462853c559fa34c868a294129e4783d8a5132579aa0a31a65593b25e42c6287f2f41524343e83e8fe07f44c4f2ac5799e7283d89d9590f6144470bd13a7589293e33c6e42ba7ea7644c978e526a13aac8918579fa3954104e9123ac52a8a09d3ac528a2b265e4ac8d1b661ca898bc9b348c322335a36bd4f23c594d28ae8e54ec9a84eab209f3f45e8e55046e4408b49b95e448cac9836bd4f0ab4cc7d0ff1451ca4952f0a31e4588cd31417e48c66ac22da3f458caf8bf19ab0a8215d15e7e9832c2ad9250b196f5052f16112627d3326a5650d38438c4e4e12960e517e708d32ac34d6b27614a04f326704e54f44ec9e93114a668bf42cef)
)
(br 35
(br 59
(k 9 20 0x5f89e87332485834c9a9131460ac962578cd57c6493e2820bf2bc699aa3052309f1450fa2d4529ba35421ad98a92d63c6a595e6786e8cf16233457a16718bd09f8a90ba2fd0d071ca51825487f3344345a89f3245944fcac99a2da4fcaca5e2fc98865c9c8c2ac642cb6a5e5654504f993314c897f31257d4b0b28a52a4624eca6242cafa7a6e9fe2d6334588a3091af2c187eb922fa434b28868fd0b793e2fcdd0f633d5d4ec5949ca5e4cc60d350790a25f46eab213e33c17e44d6b0bf19ab0889a5e8689995f3f5410cd2b23143f43f4b08b0ab2869d30378c90f2ae8b1315c90b1a1a97a7e17e5649788f19e3146e8a5514e10bf35e5e45ccb30910fa27c9796d3144c45985fa6a314bd05793a2b467828c5885d3141753527c28c8593b13b4d4bd3546686751b2724ec314858a95142d2979932729e9ba05f99e26a8596a27c669c6788a58b797e28c12f17e6e8f124a4f45a82e8bf2f4a90bd4d417a9798a7f93b1231452ba27e574a2a4a54867d2f314699353240fa5e8dd1592764950d18a7084957907d1062bcb514a1a12a4578b526a14a494e14346299e75828256c5297e44cac93508991ea5a4607b22647a5e4ec17e2cc568a348c3852f28a4ecd509ebe614a2f459a5e14a51a1610b2462fc630de1461bce12bc13c1c21b86f46c0371a4a91223544c8a538c52c8d92f2cc2b43c4a914a5f8af33ce50698a35149c870abe1d619a2fce13069d815e3948f19a314a52f22e638cc18bf1ec3353142cef)
(k 9 22 0x6182cd7f38213567459a7a5e80bf2842e9029e9af2f234459842ca31f41f44f96d0831265998a15b42c54817e28d594e49d93d2be9a8296488a94d55d175314bd33c42ccd14527a19e8d8bd21615927260dc72626bca28629852d2a583065493971cb0a7a5fc5f9fe6e823c668bf0cf2cc38aba1621c49f1a211e2bc4fabe4942fc24c4899e705353540a307f4f4c327c5f90b3f46985b4bd9524d4654a293d06e8c14f4ac97917b5a54b09311e3456330c2fc334ff2c45186887893e05d284494f121a2962c4af2a43442046896a4353533c2c461834c9127c518cf1a26a89a84999a37419e2c44094623cd128a859c619e3fc6183fc33c3f9a2868dd17aaf89e8cf2b2514d7886abe0bd21a678a332a9c833d4b2ba3fd254d43fc10a6797a15e5998a34ceb0831aa28c354a502a43186f19a28cbd48ca2876c75abe22624a5d4c4b66a59590c51faa089e8a3514c30788c328c5e8af8c34f50b23c2d61862a4a3226478fe03c93523c5189a8bd16a2b4548a31fcc30c31aa3d97e0e318a1fc4089da6a26aa59461225985990a0ca17e29656ca316648952296314af1a126a34e2e8548f22964ed1317511346ca3078952434e324c1a4a296f2365299e7282fd3f282564898b986299e5a54b1912ba2fc89b460cfad669c8d83e88f18a28d612feae8b095f5b49983555d2be9c83ea6a2c257caea821895749ca961ca4355904349333c2c46695e2fc3d0a518a2fe868a6e4821a2fc5a47297f48c7faba5bc30c7facaa58b2ad65b40d2aba9296f1faa596b4d433c7f86e923574b6a724cc30623c4f8cf2d2a5abe246b085ac9995f296868919faa08b497f19e1fc72ab2ce82be2bc758bf33c0f48d9592ca7296952ca0b661591469f88315e1521062bce533c7586e8fd0cf1ba28ca90a59832bc9993e5082bca523c394588dd14a3acc5514e1)
)
(br 27
(br 51
(k 9 18 0x434e12bc5683846995e6e8434a113a758b516615a788b793329e7287289f1721aa788ff0af0a533c6a8ff31421a628fe1fe5486a90d24a2a4729c204e986728e109d27cfd0fd09f354628e10ae9d638c8d8e13fc3847281785f0ee1fc708a924c38c9f33c5d52c374718a91ca14a4d4cf0dd42c2626e9fe0758e35d53515218f26a2a531142434cf0a519e4c50b1753d0548af1fa275231d633c354788fd27c1fe30cbd0e31c24f85e9632ac1a22a45e95627d3f1823ac3f4558eb1c25291e1c23f4758123394911825589f38c5d56f09f8615846194b4cc3ac9d0b19330c67086e9863f8cf4341830fe4ccc30c348ce513e2c6678d30728d51722b4ab0c630c2146a93e7184e8e319e1fcdd4c418633c5289f384608bd1a61c21fc579d617a789425f85484c44497952cc30ba172224d521610d2ba6a92510b2940fe27471a1a2d2508890529564795e19548c5288920c27e574a5a1a629c20c32d6294699562247185d5231aa12c628c323c1121fce11a65f9ca18a2949e852d0d0fa15e629c216552c9e93b30c859ba09e93a24d0b24a1fcf13343045a8b58a9394628f10c537411e72853ce3266698c51ba3c4d51d61352a4448ad0561ba3953318a7089a8d5052ce51d69a8c15d4156728a916627cc533d13)
(br 227
(k 7 18 0x4bc898cd1d646c5585595b38c4bcac9130fa70814c8913209a8c53946aac664c7089ea367ec930e527ab983948d82ace56744d50d4f4e313d1c24eca093144c44cb333c19e3849890b38c2cc55a3623697855855a166695e1262644884956127ac4824cd509910a67aba1c233c6095a1c2b982ac4f8a93c46987e97525e33ce50c921671a625f84c50b1c2314ef)
(k 9 23 0x2665d4ad87295b1a6294b30b51ca478b087f27234c9aa1a1c62d46e8558c53943946a838ccf1fe9a891b2e2e85cb121aa3fd7b04f8dd354649fa3bd4b047a1614a7f8cf10b19227c1de395751fa988858ff3a6478648e54345d0529c63747f8b699e42c794f43144f8e31e214a5647f83e88f18a4e85b38459824c4e8b31ca34c788b92ac9d9aa13a27e49a1666834c758dd32434c7293b1ba3c4d51333841ca43475a6a3845499e8985e84bcc524cb18b30b791b33c197514869394bcac8e0a7a2fcff0f11668581cc608b513e2bc78a5e629ba2721fc9e90b3343142cd353541312fd232764f46690b3f4698428b59ba2d427a58ca59524d4ff17b2721a6558a58ada72919aa0dd14a548b51e22bccf13d19a4e50b38c1565f8898cd0d32fcd51234ec5792f05299a25e47a1607f38c898152979592263f83324c5bc8d9662fc5799e7285f84353d2963142c646c934bc5f9fe4ec38c3f8c501552552ca0a464ec9799205b2f4729af13d2725bc9d9354346299e75824ca913e04e9123acbc8a7b42208a523c23c9795e20c9989c9331f42824192f2c66845793326a5650d165282494b693928a14a504cd314e10ab2962625f8cd0eb1c23353b098b065cc71a1677c0e15627c7f8ef0ff1d60bb38c758e523c1a4488d31ba0ab10a728bb1ba3c4d50ef42c648ff4c40bd1927e9351a6385232761323044e9561c27fa1a5f898872a161f45990d0e31ba7fa7a0931aa8589f04995a27427c7d18a23c288a508694a5f46e86321623c5911270820cac95b29e4e4e11ba2ccff0891fe788728ff1de5c8c1334126c187090b1e2395730e158d2f1751e23ac3946989f176374789aa3241565e8891222b4e144c27)
)
)
(br 19
(br 59
(k 9 19 0x2ea1646985f913296478f11d63741cc4946e93b25e314399d657c494979e234c558434dd38cc91351a6588296518918b32c49798a2462ac4989d8ab28c2e8bf4d42bc56c3789334c1e2498af4d4e502ad5b126518478ab2fcfd0fd2361ccdd05195616a2e4558bb48c2c45595e0ca1622fca284c8cd34ca588a4d46487127ce33542f438c9791312526a44d331f44185d8d31d644c9a92f276868528dd3143244e8b10719631a66687311b44c97abe192194194b10ac4bcc523c08128c3d91e13e6282ac9d8630f63753f2828685650d2c40e68688f4bcaf0c91c60c91622081fce52bc8f0b08af5049793527e1612ad332b28697e7082f4ac91e0fa384528b318a07328c9791e728978bf9750e55642e8cd25e6a9e20a519a578294a319a729c63744d423ca29c23745e49893f1ba7197e858518b30ba3341741fcae946334c50b317a5ac5a8cd1128595f0c504bca2992144cea4a18a6e89ca6a51827ce08dd4fca099a12f16332666a7e4d50d3842f44c93d2be42cf107f0ba0c54bc18a9293d26a218918fe5187097e75811e668a527a929311ba4d4304668da95d122de860b128684fca09453849a93e719fe1693263c4a30733345f8b10cd38c0563145788328c668bf3842965e89d15a31458871afe5845f8fd324ef)
(k 9 21 0x2da318d32fc56c69851849a96479ca1ca7884f9ba2663ac2cc2d6b29593940fe3944e91e1cceb0b5102394e34d429658ccd18227a2ca5a54b3942bc5f9ba7e8598418ad3946e8bd13e62986058a464eccf8eb0cd24c830561232acd18588deaf8394eb14a2f4c50ab0c327e2945e98a272afba66fc17a0c65892616228cc303948348c208c52ac7f1c6040b06558d315930c285230d31fc2ace30274a130c378c50ea2945594128c434b12bc162868a30b12846cca59630af1622b4c30f60e548cab1fc2046e9c613f14a2c4ab1c69997e2262fc46cb58c514a18aa2ad227e4cd951332823745785598a5193e70857d410ca1564f86288328c224d337e4cc4ec4f827d31166628713c413eaf8a32667e8a585d4448513349a8d31221c49f0b5344e309f99d48c244319351a2384ab1860b548c558c3594e51a72b638cdd0b30f156c3f5331c61c61d438ce11e26682743887b10a4f87095f344789625783844e95621a4f9391ba3c40f62ace507127ce30e50e53f55b2fcd50494a2942708f1048af2314e50668fa688b30e31ca19a528c34f43c4689622ba4f4629451811e25d430c599c14f4e51fa0c128ce314538414a2d4619ca34c718e11aaac8718fd30224a3f4a29c25891e0ad946558e11620f11c2184a3162478fe09297a674e10e138c6e83c49296523c6e9a25fa1605f9d627d3504794f3ac7f18a3344f50b14f14b314af861a162fcdd0630ab13e5182043195e1bc4fb0674c5150b384284608668ab11e244374a3384216669862c4216588cd182224488ad3443849a8911d62bc9f38cff)
)
(br 51
(br 112
(k 9 22 0xcf2de6045181ec61a464d4bf0dda4a4eca08dd93b2e69c99a27657c8d94144c6ed590c513928c868fd2d2a5828cbd19a2827d45789f17e15f4fc6796244c2bcaf96b5642ca9f98116b2faaea762c65853326a24a0fd2444eafea5a1a06a4942bca307eacab48ca93e33c52942106106104cf13e4cc7d02bcfd1ca2b258d250a597a2a48682a54b57c434af6042de6a9354ed230af1ca28846c9315e5bc8594a4787285799e294c52ac0eb57456452a6a4796d0e50f25046e96d16b4d4c50678cd214628a52845b4a095d05cd7f574b69fa091aba5fd3b26617e33d3f2b2b0a1ae48508cf0fa1fa75c0a52ac8f17e728374a10fa3145f99e0b99ca3747e99146cbead2a58478a118a5e4b485e54b5954f0af9fa314aea82d985f89f1a223c5e4ac87e93970424aae8fd06293e2ad6528c4ccbc85591e19a579ca0a15745686889f374cf1dd31e294be8b29fab48564d51fa4e4b48aeabebfa9658444cc18cd17e21a2fc3f8af1ca918899834d53b018aaead657c584b4a6652d0d1332be17d4cca52467ea82ce86a8eb0579464947e8b109c8fd2b45297e0fd2bc9993e5082fcfd13a1744191e0dd28c728eb31545)
(br 117
(k 7 13 0x9193e7f85e99e30c30a5d47f85788f3442747f4346e8e517aaf8594c33121862055f2da2daae886ab25140fa5e8b311e435390868cf52cae833c518bf0e630d4b2f47f94f495350cf1fe0cf2762e4a32f433c5e8b328a589133144e4d3)
(k 9 19 0xbf11214b26628c9f17e6190b0b10a30b1284cd17919a494569a23744982fca90b21fa374811a21a247852cbc99a344448dd27cc304f47d3443449aa1a0bf5145185188120c579ba678668af12634c2d49ca6a2f2134c78dc972224488589392623740c8ad1126985ca6a2661225794b1c49f21627e52c4489f12221627ca3344d538c5e82fd0d16a0b511227c5696268824a9f95b282574a7ada5d49e89297942ccd14514517b52c7905ec9f2369f8c3272668a78a598a2d64c4a2a16624a314521a5f84e56d1894c48595f3a65853d374ff12515a27c61859842c919462fd352f41f415942c7d28c5f85089e92628c5d1af2f2588588930b12a42444f8fa0fa27c5d2da62856d0b15216352c9e95f2d69a83f8a592219454aba07d122ba98a5e99e12530c8599a04d454a7a5149299e26a4f4b10a5a7a6196a216669c60cf17a628b695f21674c98a7a514dd09f94f276146a2a161ba1462744f8af1755ad5d314928ae95f065cb9abace98f52ca785fc5196b674b9ab29a9aa788518c509294b27471c918dd1125198619a528274418fd1a6519aa2b6494ce9750a91a6668a30528b7a62af86ccba9654d54b2825142d43c8bd13a28cfd049a96166a298a618a78a59fa2969a824cb513a2bd5f09a96552cac94530c33a698a59fa559aa1452b6564a32ea11229461a7a8591e01522746918cbd0baade56ca548c4d42742444789d3f4d52ac574a294b0a5945276ae85eaca2f2aca6a12326a4f4a2922266528a313a7e9865f8619132de584208929452d6788af01222a54b2ad5d2b21fc644bf95d5149d96b4d42f69e94b0549650715d4bfa964ed1357c346518af0ab2de28cb30a35e50b028c690baa585746944cc533ce5)
)
)
(br 227
(k 9 19 0x15b2c65cc2769c94133497b460cf16c1587309e0cdbf09915627c578a5a46a79330cd12f31e16ceb0a5374728778518fe1aa384378c917a2a49f06e8c11e27f8d51925789a14b28c28cef15615228c778e127c330c90e11e2374bd0da8552b6b29412da192295452a41de858bd1c272b720e515a2f53d09e1aa5892f1392765051333c99b3a07094a304759de0cd384789231822766e93e0a2a5e5d4a59353ac2f4f119a29660c52d2f12f13ea29ba7f815e8d96f4bccf3141732fe46cb54f4ae8c50519fe0b8a8a7f94b2be979ba4d46686792f2fe1cc8d9aa3f46989e8cd2ba2944f8d528a0cd2bc574a59aa7e82ba58d3d28a354cf46ce303f49a97e6a95f2764bc3f827a5589ea762fd630be15f5d48d93b44c5799e728a094529646c7e9de98812f2ba9f83fab21734bcaca8a7f9ba4d49285790b19e6a8fd1a625e44c579ca0a29b33fc4fa5e4eceb2665981763187f0eb27c394b18b333c04c4a52bcd518c6483309f15e2643f99e1ece30cf0fe38c52caf1a65585f8e618327e318331d62c2504e10cd09e60c988bf374a59fedf85d8758e327c0b6678d32ac60c6dc9fa4633c5592f2bc1d6608c918a3844bcdd3fc6f02c25f95b384ab4cd0d)
(br 243
(k 9 18 0x4f88914b27a28c3999242c2ec518850810e65a84f9ba2960b65587b1261612ea7e95f26a52c9f3540c12d44344f9ba3f8430af9625799e13f1529886eb3a859c62f4434152ad95d28ab6866a1657c2be9f93117e53ca294b1314f4dd26a7f857d3d2965142cd2505d0f224cc516d2ea33a67c67935276ae859a8a0cf3145fa4a6a8cd062a7219e4f46aa366e832446d312f25a8cd38cf107e8dc8fd23cab0a58bf53c5d44b0b5a9e89a464ec0fd2aca30f6334af0c515b2ba4cc9a97528a53c8f42c1972be4d53d296558932d62fc5799e7284f4ff19e3243748693e1ba2d4868ad93d29e5e89f93d33d6d17919e4f47f94f0a594f2f486a72346baa6a1fe1fea585197a4ec6798a14f192919a67586a827c5497e5e8aea2633414144ca7abe19d4949aa663e8675a128211353c9fabe19a18c2fc7b2bc8f1dd0a65946a96b0fd2d617eb0a8213b574b1ab62da5853326a266156584bf99a2fcb5a7e8682945d93e394374528e533411467962629c214f38415b28c5f9c234cab0c51621f4648fd4ec988588a319a34674c8f06694a6293142cef)
(br 259
(k 9 19 0x2964f88697e3349e90b09f17628c428b59ba2d41a65582fd4b48c2ba4e5412b24d467cada8a52c9f3542a45f85f89f1563f84317b2965799e15927a35447a724c49a96316b5150b38c5e85194b10d30433e5755b27a27aa094b3342fc669592be16f0bf985315634bc5f9595142fe28c5352c4c4d7a9e15258cac96131242c42d312be9e9ba7f84c8bf35e5e45989c95d2da628989352c62cc6297a23628a33cc526a13a2969a8ad2cc56d0b13b067a964eca78bf4d4bd35466846d4b2b253c9d85652f0c54e54512f27257c85a7a6e827a2a4b533c858cd38cf10ba96f26a9887b15623c3f4698a794525e478378cd25e1ecaf35428a574a32ea4bc9e82aca30a5334af42c03b2ac2d84317ed1855843056378af33ce516f2ba2fc17ace90d05a8bd126434a58a31bc1824794168ca795217e58c5bc3f8e352ca7a6a28a52ca798a7f93b04f8af2a415e5496614a2d48f1754d46989798a64816cbd1ca6bc2a49a8c14346299e7582f49f1262ac1fe5e9251ca3f52319e0a50cd1053925e0a9162274891d62954507b1d61c53b2823461bca089191353d5f0cd0fd13a2c46692f18c3d95e478b292f15f1ca9d9352b211b2f6afa9e504998fa1454bc3c8b10a5334c50c998325e2cab1a821aa314b285f9133069daba4cc9a959434e10eb09cabe1564ec8f2f228a3acc53841c6588cd14656c2ac73276276478b5b5e314bc93142cef)
(k 9 23 0x12f0ba6bc5984f95d2da628b18b318a5e824ccf1450294c5514ac8f115e56c9ca5e52c216a294613e28c42cf115e5b4afa7a7f9ba02f94a4f4ff33419a5748f19e24a5149a93e2164d4bd3547e8d30b19622166693329628a52c7e88d8fd4f4594ba8d51fa6e5912da988334ff19e0d326a6a8dd34a1c46493ece82c5bb1561972c4488bb34a4f89315f26a2a4ff0430fe24ccf06993e64a1a0b6131294c92163548f38c14a2cd0b22607119a6a9232bc18c5982cc852945a88312224c17c488b31fc218af33ce50549ba4342da5a83e9ba314c90ff15e314a50b344c159296498b31467f97a21a21a9a8c533ceb04eccd16250497abe2da998b287f0bf9f54fccd2b62c6979131cb1aa5ac97ab22c664c6996f0e69d856c9f4cc9aa1a5144ec97813c7f25e74d3f0c91fea094515e478b1828ca2ac620cb9a5e14a6698a708588cd14633a1047d18a1565ac7e85896d04989d4945e8fd1f59d14b6bc52c5918a6493102f8b11463359d35e56c6293142cef)
)
)
)
)
)
)
)
)
)
(br 127
(br 59
(br 141
(k 7 12 0x15d2965f4b9946334ed0ed19a574549c2494334568504a594f3143155f27a2966349ea867689f8eb19e929e218a14b0baae2a0a8657c629da12f35e789d65a8b095d29e2c653c9f853d7d36e4e4b1a8a978315651da514c4a9608518d6756533414eb68c4a622c67094b4f4dd)
(br 117
(k 8 15 0x4949f14615d314314ed0bd27a28611ced18a0f28696aa5852ced28a38452c518ed16a6290d50424a97859a7a28c19133aa19394d4ae827ced2baa2858d431de9ea96788ce8a298a272a590d2c26e84e96d1e20bd3c41526145e89d294c921a9e85483c85d50d4b1ba296324e58a2986374a35cc3c4768dd27253c514314ed2ba2f43b50d1baa585487787551452cad9a92fa7699f0a795b3c5254bdaf0c516a3246e8628c10bd2729a95d15d0f2768dd52c296a194f06495913aa196129e9285e8c913aae89f94b2ba768dd28d230ae8ed17a238274529691c2928ed09247826aba9a92fe3cc24a96564b69411413850d1253bcbf)
(k 9 19 0x10b070ad225ea095625e50c33a434dd27a325615cc5a4d883c5255eca1abe12f374a18f31e23bc7685aa7a5754b0a194134638c65cdf8b107625e2d8f15cdf306e926d5824cb0b56af82c47948c05d25e1e4b51821debe8ac9396fc5d4cd3b42f4568b51da5cc7999e09cabe624a196a3042eaaf943334e306acb49455ccc4a5e48cdd52c50c334e31a32b22c55f0704a1bce6fced0f333c2d45d4cd38c6ea96bd8599230dd52d6f1fc3246685a86199a3f830d2f31225e57c5ac614aeac2628978cd27a59a7e6e8af8628a92be6e8d095f324919c23c5630e3165374a28788989ba57d3d02ace148c648b50c53c4b10dd24a3c52f1732be6686e8e32be39830650cab384334e30a099a5149f92f374192708e31ba4bc6f1452624d48697e1af11e435392ba12538d3f57d7b0e319a3c46e8334aea829f86e8cd5cc3752364c12f4349299210d2c456a463345f8c1841b2648cdd055b262c4cf1251ba48ca19e217e13e2fccd3bd6f00d258a1a08550c4785f8b5434cd38c173186629894bcdd52caf0e997e19aa19d70b092f37418a649c23bc2ca57476956a08b287f282059baa6743fac25acdd1613b477ae61ba3b4aca469f817550c6293f5644095d3b43b43bccd38c306514c53a66249c9baa58668156b99413245f89f93548ce116528a25e584c527a6e8f158ca3)
)
)
(br 43
(k 9 17 0x384668f11ba0dd19ea597a2465981865492313e3c86e8b517a2cca317e7583ac9c92f52c52d7309f2fcbb0aea962ec5f90d1a227d9f068a861ba27d4b46c5645197324616a3146e8bf15d24a4c49aaf6af92f1431d657d1b16916a08515a315450dd3aca9050a1a2d464902a595e17e33418c549ba33c48ce10e116a48cf30b512334a4285f54b1ec374991792fc1e49d0598b64f9d63062cc50c2494527a5a4dd16a3cc30c2e857c8131252cb509d0b25e4bf3ac730b194a3ac768f10629d638476a462ccbb0c31661bcaf9430ed52d1b5bc30c678f31833846e8595432ea6cc31450cdd102a283196a1ba19e384768bd6ccb98fea58a18e11e61ba384a28a952c730a726a50c272708a90dd314e4a960e13cd7364c16914a5f8cf384286a586f17e27cdd2be0ed1c21866ea961bc2bd5f1fd7b0e11dab182042c43f97a508388cd13e12627c7f18a2f4ed0cf34414552cb095f294b48b4a467089193138cbb0b4870a825f878961286b99230918dd3847887f09e87f3747889193d28a768449c6a1833ced30638d7552c374594674b2a865d54b5eca305c90227c588d11352be0b10baaf9a218c0fa9a8632f4b509a9432d4588a197a78853c5387f1c6a187d3743c45e879925384374712fc13a374bd314eb13d0bd2da57c6289f3b4668d10c52be758a285e94a33caf9253842be574708678a32a54b19a15e5fc204a74f40fe5197a344dd46c67)
(br 35
(k 9 19 0x1c20e11ba5489116a5a479183132384789622d2272214af8ad2d4cd19b2b2092ac668cedabe5cccdb3e2863b4b98f14bc28a5e4344cfb225cd6906e8ed50cc49751e69ea963f8668bf0810b12841e4c91230c65f9c21e22c4cf0bf16a204689c61c233cf30548c31e4668bf374af040aea31418a3d96a18aa09231ba1da3c4294d49ba1522bcbaa1a3142c95913e1e2598f209aabe2bc6296a50417a4d5632f22cc514c53c44d5232c43463cc3896313a16c5143daf2b799f15e5f9d60b51a22f53d075a4a3b478ae648c1da508e30fe13e3847952c284788b5334192548d10e32f667c9f2fcbb0498ba1e42a42d4790ba6e87699e17a2a4cd1b93441ba3c9251b9334f105a8dd1e4eb46c374708709021c24f8375452ca5d4614ba8ba0a51026e8ed0c51e20f14d4768759c664d750c53cc5d33c1c24086e8a516a5489f14326a2eafe05d236b29750dd57450c62a8ab4a9605d3ac3849a8bd0ab1027683cc719a22a45e96aa585a8758ed13e70a820759732049894313f1d633cd12d456813cb513e7684c5752f4f10af0af27c3c4af8ba0ba989ba0ad1da1d64d4bd3c43b5411430ba6e8821e23b463cb51ba3ca7a14219e5a54b24617a0a5a86514d10a72f4b52822ea4d52318a7584f486a9648cf308696a384568c138c674759430c32c62c675a6a2f2ae8b6a8a4944e8ad18a2a44f9e25882b4ae97329c67cb18b1abe5ccbd85d5431c25742beb28ad2725d53d1a570462a963f857d432724f41ccc9a7e0b29c23146ead20a550c6296aa58574568c3374528f35ecaf09293927a52ce116a0fe314ed1c65d86e8ed1c28d99a0c138c21aa59c23c46e8708f113a3b4bb0928ed1ba2c45e8913840cc719254d4eb2fc67)
(br 27
(k 9 18 0x688dd46c11e5995e2822f45494638c7586e8ed0e11da3cc4f4eb0d117a314b50b53745d0dd1c218a38433cdd26a2d4a91d333e46c9f1e4374789433a61265a99a05a92f1ba1e4a924c3b46e98612f1866e93d2863349a8648a13846328d4b0cf95213d2ca5754b4fc27aa5ade2d2574152a58f21431cca33ac1e25e8c913e18c3d9b32ec330a593d3ac648e117d2ca182b695d0c5584dd19a27e5644bd4b2f428c5289fa821ec668348eb0ccb31790b51e25e4cd0dd174599a2b983f8eb0758bb5fc1756952c5a45a8c30fe2eccd0dd0fa384668b50aea7e564a59752f43244c96651a4609918a6e8ed1c21661cc67cc28315692d54b2c63f8768e116c19a6e87919e13e2cced46cab0cd1ba2f43c4769763ac5797e0e31c23acaf1220c3126a58ba95653820ce12fc15ea581ece12ac798296668a32ace31d627e3ac38c3f95e28cdd0c526a7882bc494a350c9aa461e25f93e041a1a15a4354b38417e28ce148c5c8b518231405d52c7f0c51065186693d17e579ba0668c2709e627a49452cc51ba1d4f12a448cb1876a7e5cc0be9462d4ed5d40eb19e9aaea788a921a3846e8ae96546d4b09a9e23b4858e11ba9e8418eb2165f852c5f9c25d47899a5e81f4f10dd1e2a584f4a190d52d750b4a462d42e652c9ea865fc9c91b3741fcf31250fe52cf13341d63cc8f135434bf34467)
(br 19
(k 9 15 0x5097f334af0e115e30c5291e14b384bf13d17e48ca58f114a12335e4f43354b2be3f8bf3b428c4787f1761465a5230ed16929429657c5b334488509463acbf3841431862d4509463f9ba4083c423cb51ba9e84e88f16a2962d4a53340554d48596a3cc7087f0b51c6559620eb4d43ace117642cbf3444f41463345d8fe76833451a46708919d61466e85195b2165f97a27e1c656c2eca10fe1463ccc552c50c3f8c53fe6e8798ab0fe7881fcbfa9646c5db5e0a78fea193548c1e628ce12fc9f0a58dd1e22d4eb25e3345cc2097605e9c2314858de16ca314b09e870ad2a58a189f1a28d8ba3ac1e2758e12c427267ca1a96668858bd0c61ba30d4b14b2865ccb1a4624646ccd97b1d6599463f84356912523650c4ca7a6541ba3c5730b652d2f0b518a3443ac609c6384b10978fe67c3b46296a6683b4c91ba2645a83143f8993749285a9d63b4bd04c9ba2f46328d3f17e0869c23c45a8e32043c4408a516a324324b103850d52cbf34450cb32bca7)
(br 11
(k 9 19 0x9e94b2d4789d6296504ba94614b58c7197624628a2864bcba95d28ab485a8989c69e8618e328d4b2162462d4718519731c6a597b2ec27a28ced0a325e6e92546c0de33eaf92365c719d63f86e8ae96931e564f1059b26a08769251a91324bc669ba1620ccf116ab9831486aca4f45a8f11695754b1852ba05a9022a4ea8f29e9591621c2928788ed1ba46ccd57c2c231492ad22c4259950b2941374d08990a93ac204349da51a469f8c186eabe1ba66d4b1232be1454f491891ad2a58fe0fe16627ced14125e334dd46c57c434aea46312a59d61da38433476a465dade0b315216cdd24a1ba33c3846f2460dd1844f4cf2a43c4811e43246896215218a214528a93742ccf116a668678789025195e1831cc79827a5b4429528695e4c4384632165f850c629d62bc19a3f82f47f18a0b9314be87927ced0c115e2a46689886895e5a88338c294518cf38413d294499a214e5e8c53ad4b0869c2314758ed13d0b519a5d4ed20426228c7f2362bc9f50427c568932964d4156668b129628c9a9c217a21a5a9250f27583f8e11a23acf305e86132a3f8eb1430bb1fc2794643452c2a93e76a4613d2f40a94947d0baa629e8a598a2be42c52d3518a5e99e02ad432e65a87d1752f456a7a68824d43216668574ac9af29657c7f05197a9a8c5051a6a3149f3b4f10af15a3141741845a45d50cc4867a72a599504fad25742944fa7e4e45a54b23666851442cf1106408c51520fe38c9f28c624a595f21617a2a4578c496d272584a709a20c4484f8bea1a7a6e85e8ed19a2c62ec578630e11da7591e1412b24d4a59c20dd16c5a95286838c868bd5d479a6208f58cb79311c63750b2fc67)
(br 51
(k 9 20 0x9a88117a2869e8c50f227a2f4c09da09d1fc14620c4497a314694cd02bd696744f49aa865fd0d3843045c8d10b29822d29e99a7185ec519423341c21fc669425e90d1430e23841726087b3142ec629424f9da1391465e8c118a1634f4ed28a7582b4a290d34466827a9a85d1631c6a19a214e5e9d62ca2a4a29e63141fc9a85e5b92042c90d18a7696aa589f93d04f45284319e578b995f2969f8bb434a29c23ac50c58ca5abe3340f65593e76a8213524a5e83c8b114632a929c21b52ca589253444945199a21a1bb1fc5490b28664ccd1435643854b07f4d41a25a87924a759c616d3340a55a4af296708d103fa86694c496d24a759e615f29c32a3f99a0ea2946194114b50c2794602b47928d3527ced48c1732969a81f49cb823acb99312869e89d2d45680fe588eb2fe9a84d47f50c2ec51a162865fc9898a5e8cd0a58ba99a19e5e8a31fc17a3fa6a13528c7114b314ed0304ed24a9a8c527c13f26a58a4a52c262ba92518628c58a7a051a8a4d4b12966285196b2365e95202ad432d4568ba97a9e89281fd2550c8599a689e221a4e45949f054b3a2b433ab28e13123c45d05d1b133a3045489f15eb28ed1694354316521a9ca962ca574514c194b2ca20c8128210660cc495207f2463c471a9e5fc9f28c0fa14a548c310227d650594caa86b795d0cf8fe2bc5289f4fca596b2fe4e50d3341529c8b994b1a22f42f8c48a12be2f42f4a91a2538178a72bc52c5793ea184fba6143236ec8519b532ac4a629e9ba17921a48ca58334929e6bd9c224a2d4869c611e788dd048d2519a2a44f85911e434e116a3c4504719230e127c869da5d8a08dd0f11c61e23b4709425e56329e1ba5ec3b57552ca308f0b203d4347684297a374e104f9da374713acbf)
(k 9 19 0xbd0a609eabe5a862a96374208f13ac1743c87b1c65d8a5838543216408a928c2cc978b102c45d0b53342f0de1ba3b471854a8a6353d0c119a3081652d55f1e26e8409c631470ad20f1336978b10b5335951cc50466862a9648c274d116a3c448caf9da5d867878a7a27a314769852ba6254b0c528a589d60709020c513a979bab98668979da205410ed2d42ca6e8ed48c264628ed2baa59469f8648cd0b528a16ce599b0e12ac3046f374654ed14316634a74c2fca596932a91891ac630c60c2b166378508c51662989185306889f5f4cf92517e218f630668c4f541033a4085e30d833a6a583c8c337434a708c30e23cc57d793a65f8e675866852d4318a7683185e98a1bc549ba16275a361423240bf1a4a116a758af9da15f384654ed1d6b18e795f1c23c49a8ed48c59976b786e8c50f11a25885889f3344bcaf8ae9e22863ccc497552c32458ced163296718f11665d82d4dd1da8d8588dd0ba75a7a24a4bcba86e8f21045d4cd1842f4628dd28a1d64bc6086e99a8687894b1ba0a63cc2d94b27c3c46e97acf87592f1e22c4810cd1625aad2075b36b095d2c61ba25e8d8f11d6b99236541ba2593f1c62821da58cc916ab983b53f14126ab1a462ca5d4a186e8ba97a2a4c318918d4b28c7f0a116a099374708cf1e45f82b46e8c509933c428f21ba214bf13d2c424a708b11ba669520548a513a868ad384649020b53341c4758c92c41c248d0d2fcd10b51e23ac678b78eb01e3789e8dd13a518214dd13a208cd06697628d232ccaf)
)
)
)
)
)
)
)
(br 119
(br 59
(k 9 21 0xad1731c652ce51722f45d4d792f12f57c67819ac193e1ec67a9667c334ae8a32969f867ade768a58b91da7987286bcae93912e7687299e8d8728bd1fa3b53f0af27e25d6f0c51fa1fc1cc4c4ad8729c61fc9f9463262ea7192e0a2a865693a197362d28bc99d08abe98276837e7e8c13265f437e3f9467697a2c41fc1823f8973b4579e60628fe608e50a925ccf52c46c578970a99fa5ec578c352d5f2ac16c60969071a9609d11e27c61a9613ab98b13047f04ea7e7e89e84f89314a4d4bd162274294c50a5a8a0e352caf93e768a59fa5d8a28b9145294628a28a787352c24cbb16f0f352cfd3b43b4b49c64b892856a7a578b69252e652c306978871065cca593a2eaae815967525274a50ae89d52d350a50ce91e50d4b0b494ab9a7a2a650ca793f27616960c4997d4bc296a1a7a36e9a97a28624c6188f10e0c630d4b3f4eb32419ab793f0568a952c7184949f0e624ccd17a044b0610c3f8c152ca31250e524a50c9a95eb78314bd3acc312f10a0a9a7a4bd25274574bd1c6648608a911b2c49a83283f98d09f3ac4ba6a5e852ca91767299e7889896510e3ac9a827c5588721427c4b97a7e84b89f10e564c502e93d1264b95a14b2fa0cd2f462a8210a6487927c1e42f8932b4182314b9aa65193b14b1121829e8608ad17c51956081112558448c12f4488449262645190e7687e9621921d46083049f1262a4cd1432b4112264ab15a334ed0214b119a52cfd1da14b27c43982629e66984eceb2de57c09aaf8f14fc14a1c4c31e6a582965bd2526a5e8679ca0c1494cd1da274e684942293510a5e85d13ac28822d22caaf9355b4574ac95f0fd1e633d4b2de34c574c48fd28a208c1a9e1ca2945bc698be14634c798cf53c4d0af90a4d56d16439419e728cd1fa5fc3b4528af19a7992f52c1da42d831c65d8b58a5b0619a2946154b3cd3f1835bc132428b117a394d34c4bf)
(br 43
(k 9 22 0x1412d6324a181121ec319426684489d3c4678668668f605b4949a8ab2245295e18672a9619a0531422647b066a96394892bc528e60c91e6a597364c0ed2743f9ca1fa668af1923c467a3615e2f44bca980a6a99fa588a18318931f4bd1860c530caf32433e6490614a5f9d61313346282249e97a3940e50e64497a558c53b45a4a299215e759a60c928216914cd1abe276d7aa62fca185482b611c9883c95b294fd2aca99b3039956b992f3b4b482ea769653f4928494812b23b4cd3cc0e9953514e538c7999ea5852cac9e65cc7195e0ad0574a29b938cab3b4b481da324e309f334373cc53ccf52c192a296919a2bcf164c1720ea214fd26a2f4ab19354c1567e9452a6438a2ab20ed87550c569fa2f498a7a0e51564ec9e95317d64c18a5595352cfd13d2de505610629fa9c8a995963452cd38a9aea4e5453b41722bc5090a2b45f85d4a295a768d10931da669e6698628fd1da1533064fa9612621d3d0a997666876a5e15a3f4224cc8a298d17d2a67e8e5614ed1a25587e8d10438fe52c52c669fa7697a2e667a360d31c620c9f18a15321c9e9261435a4eb9a31830c22e54512523623d3d4bc0a514b64cbd18a418e51c6679d64b97b)
(br 35
(k 9 21 0x4fc61860d5d15a3f54509f9465d4ed07f2d256ca983f9e630c0c36dccf8f395a1f45e8ed27e51854ca31e63f99e1c718627462a4a3f4eb0798a54949a95ea583f42d8e119e8d8af1d6af828d3f2de2bc16f3b47e8e50bc2d95b0a19250ed6c497b0651837e7697530a608fd2b63f8708769311fc729c60a52746087d2bd4b13f0708a52bc768fd52c39460cc10b62bd1b57cab06086093118a3fa961825184e93d0c1494a29d60ba27c8d824aa5aba5b48d9460499d69a93f2f454c2f54b132344e533c0fe9f8a342cf10398a98e31da4bd1b3047e824cfd27a2945e89f95f0b15bc2c4932b64e8274b114227c7f17d1254bcc13ac0c52743f89f3ac988c10c5294ad8ad07f3f4af3243344e8910fd1ca3c4989260e63cc988608ed1e63f46689d52c7f0669e630d6f0731e638c3cd4b186578388a503087f19e21452a4a3f4719427597e06295627ced2a62c47985584c8a10ab13e6c4ed0bd1da648fe1da719821423045e87e93e2bceb34c1f417d4f4ae8be9612ca574a32a624ca90bf294e50e52de03d9ca558a152c5f5411a25685157525e0373365195352c295413140fa628ad2ba1d617d4954527eac8678549d646d2f07195a2747597e0fa2d257ca515a9e82ba75a4a2b4a2a6a0931a62b53d17e7e9920ba4bc9a81f4478654f43ad353c414a1953d5045f8494174228a55a4208eb4f43ad351fa0d14fc8da5e0e65bcbf324bd19a282624be9452ea2822826985d54135e6455346c0872826995633ca9ade2824bc9e9452b29f8bc98f0a61321b356c3fafa38cab0608ab38c3d9b30a3036a999e4bd4b018ad593b1569f8c197319254d1b0533b6a59fa25e2ec9f85589f19e54d4b2455f3b415933468a7e0f58e3304509da49468827ce31021343f87e94266a962ea10224c7699aa087e9922de2b45f94b14127a2eaa59da13e24ccd34cf30bf1451ca9f8a342c97)
(br 27
(k 9 19 0x14a67c2fc71834cfd26a1324d4528832ea0d79316ac5d504ed54c9f0791e23343ac768cd4ec7b0be96d27a7586488313e13e519da978628569fa0fd1324c434cc509ea5898a7a7684c46297952c9f8d328c979560a5a829793b0c52a65585593b19a698bf0d32d23ac9d92f17e6497a12528266cada364fc5f83b46288f27e55b2609f9caa08688c91da1d63787f52c789c61e23ce25824a3e93d15a294688ed52c78956b981fc2645097528d4b1ab2e66bd4113d3c55333c1921da324209fa2bc1da294a13354b0fd19a56476a7e15e2fcc9ae619aa083a8ad19a699e627e28c5d8bf2fa5cd0b01d95328c71852d2f1c64ecb79da3cca18a295d2a63347e83ccfd4fc5796f15d1fa7589a95305699e618b909a99e5e89798307330ced0ed1867e82faae8bd1867e8928a567ccd0f32bc4947e9d6a58669410ba2945e8314baa4a3aca099e3856928416f28676a360ed28d3f0ed18a2f44e85281784493e4d43f9da2f4224c328c28c28c4196f3b4718c33941e64e87d2bd4b2ac3f46085fcc52861fa2825ccc56142f468b727581a2a58f64c47e89718206354ca18c33ac7f03194b54c7999e38cc90379590fe15a71a9667c1d6395352d6b785e85798a2b47199214526a518c3075a6a5e85e8991a27299e27e30c5e8a342cf10c30b619a18c988cf07e9f73cc6792e18657a9635607f18c2d897356798508f11cc418978f32d698a7e12514a3f4719427597e18a27a668628a30a118a5586ac4513e609da07927cc90648c13b4e334c87)
(br 19
(k 9 18 0x2f90a13b27a50c6954530428a769123f83f836195112aeab63365047e8bf0a992f1fc578574c0849a7650cfd15328692b3e648e50325732be628e53840ec2fc698fe5e9d607e8c32ac789460eb314528e51314f46695e07e92f01ca31a618a5d4528c915a3cc6695ead8294ad89e1da384cf81da27b061789297525e418f128c69bce1e634ca19e33560c9156629430a227c7698617d2d2594816fc54c698c936650c7986285f28661b3e07330c1d8ab2bc7f0c31da3344944f4cd0ad394af38d4b0a31c634c13c54ceb1463c493216c98306a594612616cc91e206288a55824d312a62747592f324708fe052c9ca82cf956126264568a513a6483f8c93844f0698eb324af46c27a504ab25e2fc0b113a499d62767e87093b2bc6099223619a2454115d30aa585b052cab504a33b41fa52c731267982785b15e0d8334ed2d612f5cca099215650c79a963c45f8fe28a2fc51a169f875834c8d8eb21c21c98a7aa9834c9f8eb21c930a19fa2b53b0fd2fc1ab3ac9fa4a4f456a5e05fb562453f13e1755049c93f46c38c41a961a919a64464a3664ca587b54c28a4fd411922eca5a5e0cd17e9f9934eced09a8fd0d330632ec9857c8738c279533b54b13518a2962eaa298d3b559047a4a3f49889888f3b53d14118a4fc4c946558498699561433ad3b0eb0a19d64fcc0a7a9787597e13b3f46483252f14129eafa3612f19aa08bf4fc325930ba8c50fe5592f52ced2f40769fa2bc66a9632e698a62862eaad8a09734fc34d9368cf30c942c97)
(br 11
(k 9 22 0x3e84486511e54cbd06511e5294515a2e428cd493b3142baa597315a2ec2a6a598a0c554d750fd296af89cb3e30652cb98e31469f816d535bced0811262e4769e604e8a546c3f89f3045cca59a90930fe274689620bd52c9f08f18a00e3e94a75818a2b4c31e6a58fd0b657850ceb09d024c9f0e65e8a915e23ceb4942e24f52511e2e4a50b499e5684e8ad51417d1f49288f3acc50a5824c7d11eba9433aca2a6a11e2ea5849797676823ca1a7a13ea58f33f49732419f2364c43e8c5304728fe2d23f4438688b915a3145e8b995330638ced1531c6728cf52c18a704ed19e071a96769ca0ed19ea5b9ea08324e31e64bca1b3e4b8b98a18c505926217c7f52c2965cc7d071a965cced17a5a48592e5181c2728c50faa58fd2bc5cc2bc1753b5831e64b83cc9715e718cf52d93076982394a08505752b250c3cc4955329e50d4b25c04e9c242c871cc7995eb797b2ac1629f8a328a2acbd80873ad25274568ce93130a1d69a97a6485bca919330a19428c439ca2a652c9888f2de9a97a25e4fca580389728cc533c18a3f87315a0fe15a7195e13a2f4eb30cf10970498971324397a025c852ac4fa962a44c9590ca628ad02ac9723c314650a185f11e4f8a313260833428a32982439122b4ed16209eaca2a4cd0930fe628ad3ccd30789ca2943123f4971e2da8a293509757c578a29e2ce857c8526ab68334698f352c34caf0be5bc9f81cc51a9614b294f31a65bc974c4bf)
(br 67
(br 105
(k 7 18 0xeb0eb4d4284ba83a8851fc2f4558b124cfd03f8933f49a9590af17a7593131446c0070e64489312e1fcbd0973244c4c50612fa60956264314a30d200ca3089133e6089718a55836156718a58fe27a67c5bd41326b593e0c9182514ab17e9d9da05c8a125c851820fe1424999a0a1304498c93b40a11fcc1314f3)
(k 9 19 0x1f4e52f45149d98a2e4214d794517515f19ea598a2ba2e4cc9b131a5153133e25e33c9d8cd4fcb79da15e2b4f328609713f2ba5d4ed1fa518ae8e127e668af07e9690fe6686695eb783f42e98a2145e87d14a33ceb0c10ba0a7a4aae98a2744086294a0c30fa7591b0e625c4e84bccf28cbd1691461745299a07325c3f8759867e80c3314fd0c328d5d06155d3f575011461b0a6094f2de5747ea8a768a98c31530c530ca315e3f53552ca105d4ed272574b78ba95f25c57a360fd3b53f0ad8e30fe0fe9f9461823f42d813f2dec19fa179451cc1fa33aba9c664c6297325c1c650ccf89f3047f062ab650c7184b94327c3f9467680e337e4f4ed1fc689820c114a3b4fd25cf30182768ad13a27b063145647699f102164988c51fcc30928c514a3cc9d2ba1f4af52cab05d462a8257c4f92e1420c620cbd09729404f0bc30c309bf27a3f8cf52c30d5f3b4718798a29da57c7ea7e6082989d09d153286a58835bc10a1f4bd1842745b09d2965cca185b4fc2845289e17a17a4ed6f12530c278e60499fa5889f1863c87e83e8a12f4618fe2c20fa284bd02f0fe5f4fd3043f4278ba84bd43276928fd07d4f4bd25ceb0eb16913b3ac3e98a0eb494a507f2b47e95e64828a9a88113528a3147f0c126227a961691fca28e62621bc609352fa564a309289d314608b107f27a5e9453ac2d223d2526a5143045889317a758e33241822144b8fa1741620c55d5142844b82eaaea9651a6a2be54c328a597312e1d6b797f2d69a97a17a17a61993132344e533c30c394c296d28a9f8a342cf10204f31c62647894202d85f284f31064b84b8a512505b0fe6689d1fa5095e2762ca6696d0668fd1da264f307eb062ca19a3b4f31fc731a705299a514788e6499429f81862e630cbd10a295251fa38ca11ca7587282f4668fe2bd4b07ea9e5ad3f4c4bf)
)
(k 9 19 0x1311429f8a28c1aba35eba8c187157c13b60da515f4bd3f09f5bd410c52625ccbc8568a11021bc1e49157c1bd3b34c5141227188318f1a62855325e4f8978f6a58294bb1314f43b45283d8eb05354d4b0a1abe4c53d27c3acbf08f03cad25bd432622fd3b05156d0d5a4a4e9d60fa9e8ad0c197676a5e648214569fa3146149a97d1325140f274ce32a6ba8398d33140be1ec399fa1242d8661a65f44f06991e13c989454f4ed13518a67c314e384f3b5590c198a18aa99411a64fca325e55846c9f99a4f43344192f52c20cc79750629565e45092f52ca315d26a5d49e8cd1466984985b25e4ecbf12509f0fd3b420ceb1254ec27a75a5e2e83f89f1264c4bf324bd0f11d60f21d62d2514a50bd3c59d2629e854d1b50434e3ce14d1b24c5d8eb4bc54ca79251d61d654c4898a15d28a294568a298a8d8ed2eaa0892b3e4fcc99460b98e317a9f8a52849897e04f4f44f4b494154c5fade0759c65cddb0e319f3a6118433665cc6f0f19c65cde70ab0f66cd4f52ccf03b466965504b99594fc0a13b49e85d4b91752b6204528ab3b4209fa2bc2d22bc9f335db0769250fe3e87e8c94c4668a6a5824c5090a3045f8ed0fd2864f4ad0532d21fc4999a699e619a2fc514b4a7e28d0b)
)
)
)
)
)
)
)
(br 151
(k 9 17 0x2962a40891fce11652e63c4b494b1dcbf0f127c05728ab488692552ca08869452825cc773845bc3c4c51c26a95e0f12a4578aca864b81652a4c952c78830c31abe494b51c21922c42cc3b93a628cf8773120a620c9715b0fe619ba16a18a6e8e13944e458d4114b27653d250ed2822bc5e9ca0b2a96928e527a5483b49ea82b68a59c213934627cc314b58c25c5e93b33a9e9651a30629756bce096a72abe678b695f09e96d1c29284e9ca09f57c708e53b48f0b20ed57c928bd0fe15f1fca292513e192514a925ca12fceb0b48d52fccf973078a4a704bf84349295e708cf0988a5434d51daa585954b1525b49729c57cc1816f30c970b658d411e20ed30d5f33d1b04bac65ec14a2f4b48e5674eb03b4beac60b192e5097d1aaba96933d412722de9d82ec7597b57c9c8679c23155916553c236728a3152384a71e6898af85297e2de50d2528a2ca0bb14653ad22fcdd0a70a294e6e8bf5cc27a50d632de4fc59450c29d4558c57d3f1635bc2bea1a7a6e8a195e728689730e625cf305d03a94e2bce504b8bb33c5f95253c2eace98534656cac85d8e51a20bd25c6e8e533c25c278e609d92e6794615b2ea2eca2a62284bf58c286614ce8e55646155f4fd3d3c50b)
(k 9 16 0x729792a49897b1c212664c5758915d57c2846e9c2a58d78d52c45b4708a12f2ac81f4b52ba2942b2479da2846b4ac94b5e41592d2f592e0bd18292a96c985a497097146284bf0fa3145895968c2d2c89af16257d533ac0375ab46d4b272ae83554b18a6bd6503eab25f4bf9712ba594afa6a89813e768ad16a3f80eb314528ad52d252a413e628b515a354af3cc3943b8588a32bc2bd6f42c35629627c971567e82d4af8e51fc15f27c3d92e7e9da2a41252b4508a5204214529521761fc773841ba3f8c1324584418769c61522846e8a515d2da434708a13b4588b08fd2ba674494a11a91424356f2f42da6748506615d2e67e8e1494718a1325230394a796148cb48868dd2bce11652c2afa767582ca54a9657c5642caaf9412961652f25754b2d29296158c314a0892a965180de5fabe3c4a094b16928220ca58ee296339c609d8c524a4380619c1925195f18a8dae67599e1975cca0865d9b2825cc3b54b1d66285cc4ba4a434a90ae9612ca5154114524ab483b447b565bc75a4639684cd12e60c62bc0c10dcb58ee718eb06ace31265bc9727c999fa29624a4e89715a2945a9450528c115a2d4a09c67e87189f1022d448ca5334a90a5885334548d513e0ee17915a3f99a3ac410668a520454829464af21c64081ba1a3b82969290d5bcc187721caf2667097e7981a29e9452fc718fd0cf03cd691666aaba18a38c6a943514f113d394336b59610d51fa5f9ba1634e42ec9987e8d538c788dd2fd5f0fd0588ab14a7e9c63752342d3f)
)
)
)
)
(br 203
(br 67
(br 151
(k 9 21 0x4f45b492a163fc15942d5f19e50c5a4afaa656dab04f4c95a58108591357cb595b5d45aca999d51457c2d2515592a6153314f12be6f8728a294137c33c6e9e2858648dd09e96d31e4955b2ca4eca2ae637a79d431e21ba6f9fe2b6564789e6b782cc519c2354768569be1be7783342d4b693d16d33e32a4f4b299a19ab7ad2ad8a3020468ae6d29db2dea28adab27f8cf051b066f9ba34a37c33a768d52163946f8f30b48c51c23cc769fe26c678df4355b5045bcf11830912d2324ef57d3f13d0ef36e9f8df1691e2a98a28b4981594e097953c2de4e4dd19a3b41ba22cc52a66f8b48ab142324ef56c39416d504a79da54c729be4fc77abe8d8be96d19f28a54ca1a4a16f2f45a9434f413650cb505910233c5a9da2da4e4c513d3955f0a1986294628af9431452ca314c908528657ce12bc2daad9b32b25fcbe93b2de3065bd433fcdd0a298a50c4f553033cb54f4628dd57cf13ac126d18628e130ca989f8970c32a62a6758ab1531e22a6648ab18330d69020c619d61425197a3356549414239433cc52b43147293aa28ac864a8a769de13a2ca344729ba578a70b29ba294688b119e38456caf9da31454c3f8cd1ca3b461850ab6779be434594628e104898a1c4594929c22fa7595e33c5a4ef15921a769e62ca514a983254519a3b4ef46d4b)
(br 127
(k 9 20 0x2362d22caa0ac6057b7e1ba7190b5a4a0a861455a4a081bab4b260dd282b298158cf396b17556cdf15e2ba166ad9eb46cab0b28a333eb195b13d19350caf0c98c9594b195b1634eccf9d6b9850cdf1e25cc1beb4a36cd89d8779455045a86086d9663cc314cf3c40c520d6b3745ccb4a8616a2ba608571622866e83146eab20f35653d0baab2a29433c4515693ac3849a816a759e2504f334664ca19160acae69d86358c28a7acac93d5ac9a8a0ac63ae70d433366f8624a0aba063106f1ab62ca505432728dade02ea4d46eadeb2a8602f4628b15cccfab2b7a767584e4eb1ba38485ac621aa095b48c2863aca33361453ac9188b6dc5785d475ae627a3c4f32862ac919635bc56cb79be2de16f684dea862e60ab4f49cadeada36c78a086e8f11b6a185d5410649822242cad79baa1848b066f82826e86e99e3f89158c1392f46e8b521a9e8b49590ac9625a8dd18916a9e8ed50c2c49e95d4ec314a18a19392d427258a469a9d61752b658d4124a015e6eaca6dad25d4758ed50d1b57c4d4ae875ca2ad22caa09230408ad312b486e8ed2daa084949ab5e614b48dd57cdf58c1a4a089aa461453c4b48b6945504df64c564e196314150ccdade1ba0a2a86574dd24a2f4db0bd2c418a6e8c12b666a36a784e50d1da0625bf2233cec196f18157d651da15960caf96f43460cb7a8aa19930c095d60cc794f0b356c50c66abe8d8b2a7209b2be306ce836c519b127a6456330619a674b7b2aa1aca2cac4ae66e89c9430cd18a9294506796a24a628ad17a334b102d45689d1de58a4a3b5890515592e257d432da574c4a161da0c53ccc98b3574a284194553c9f3c414637c8318a5641be3bd2518a434b10c1a865747899327cc90a294f162c88f31da15d4e4cd0a295f18a3357332637c799b6a08385592c61e22da334e11d692810d18ac196f50caf9d6b282de5cd43312b29ba146434ed48d3f)
(br 119
(br 167
(k 9 20 0x34c8d93b15e5649c8768971851e6a58f1304216788c28f352dbd0f303043c8ba6d90b25cb5ad21a6306a58f164c1b62ca799420a33b4d3069983266af9530fd36c8592ead813e266509b626a798ab52c3f4a2a825282cac18f350464c0eeb297f3cd4b1e29f81353ccd9993106a594257c728a59593c46499e16f5046983f4db52c36c64ad215d36c768768b134c789820bd52c594a2a8252867d41165282a58f14fc326504a11e2324cf86c302a594105089727e6d8d31a92d236c64aba2d2b89fa03a52d4507692e5a4708cf3942ba5bcb2a9657d358242ac0fd284f3346cd9d70f36cc0df24a509455a4acb1e2bac1899abe14667831237c668c513e6d8cf2849716f2664fc304a293517a6d852cc533cf1099ab23b4ae8fd0b1181574d69535a4c90564c1494798ed0518fd3b45892512e6288928a698b79690c51caa2a82e084fc67a4a3b452c78a6a1fa4954505e9711566246248592e5ad6905a4fd5f45596528a19f36c858c925c3256d56c5043cd4b1e29f8518e51da6798a2c814a3046796f52c304679e2928ed0ab2725653528a5043cc36c54cdf15e33cc907e92e325410bd09733cf13147d1450594fd60c4cd8f15d2de594b493f3cc14666ca133d4b09994b614b48cf57c52c7289d17a334f1052caf9da514c134d79)
(k 9 21 0x458a527a759751e646c9984d46d8cd54c23d3d0c52ea5ad4510b2725ac5d4cf564f109296b216a299b16b1e69ead22b22f4ba93d2d61fa19a9e8c118a7989e945276769a61450db25c9eab614536c6693d5a4528cf50476c758c28b9a8a4d49e9650bd1fa4f4eb0c571d5352c3949e86dad261456c2f4998c31da7e85c87186d8c317a7e8bc8c2ab24e53330454cceb4205caea9a8619faad8618c2881494528b10db2f470ad2a59420e667c38cad8c30ed30438e7192e1da164730831c657a9614a2826d95b1da5cc9ca365585942d95349415336c61a962a65bcad8731866f9fa1c650476a361825a4ad8970fd34e46d532829999214b27a928e509ead24b827466a4a2f42a699a6a314c13c4504236a98314f130d4b33c33ca98c90324c32a6a593927625cba9fa17a23d3d1ca7584cc54cfd52c9d94127a17510a32472ab613e2acc509e93e609da69abe19d38c3c42a66d89f2822727692e6dd33092a965649e8d984fa66769a60cf2b65a54130205719ea98e352c56d390d9a96dba361fa394eb0e30fd26a4e5331a6578648c116938c5a48daa63846d9be28a54c2e63cca98be33a36c7992eb4852c9eabe514798698db2963155361426aaf8ab2e613927ac49e33cd5b0b98c61455cd4b33c2b256cd315b3cca9a760b68fd18a92aa64ec8d9750ac94b54ccf0a1384eb5bd8f16928a5ac9d95306498670c7589e94554d4b0c0a6a574759692b215d1d6a59592d24ec9e992af89d95315352c09156cc29692b2a5abe5584ccb4abe18a4b9930c31c628ccf1d678854d6f0f32be2764cc519533145bc9e8e5614970578cd5bc890a333c3f43f53327a52d9d5057f06fd6533e564f31791623ad832be02f4a1156629b62942babf86fb1233cb8867ca3614529da14b19a628fd11e728c190b276a2a8213d2f45890b12517a6d9e21e64ec4ec57cc18932663cd2513b1be7e9620a114a2bcfd1be3b5413253f)
)
(k 9 22 0x29428caf9da3946e85a8d52d629618a1fca29ba728508e5385131e218a185231231791ca5b51b38c1352ba788dd24625d6315e858be99b1aa5a4a08494ad9692cabe86aaba2ba76a9679818a2858f2d63244b99e60c325531b61e2374515411451432d6a0aca1e22daa0b5685858cbc89763c718a5913336336a188336c55837569282a9a360fd1ba16dc315b34654ca79812ba698928493023f5630a0ad2294504cf1bad583246d92e2823b4a518237458cc28a53a638c5d46d9da3946e99e06e8cd594a0a96ad8366b4aba504adaa61652bab18d328254d4f15b18a334ae8dd1ca9c813a2b5255a476a868d85a4574dd1da4f41b13b4c12d229489ccf192baa966dc282324cf5ac282768e546d13060c61982768fd1623140b1142314c313e7e8408573b4c90459433b49e8811a27883249c93e314594629866e9d6af86d8e32861baa986d8708c51b66ad9b19b28a69d4b44c374cda1636263418a3954b5a45942daa094f3b466a360c294b29e4f5135a4dd1352362c646d696841bab2ab63f433ca98c318a2b627c768a518a648648c318a4e4a196527a6e850ced18a789d642d5f5fc5144d4b2ad654c6d8b493d26aaf86e8ae9353c46acb2943504304789411ba24aa1abe858cd89c94154c5a454cb1a822c69c8d0a8656d5f46c27a768c509f18a5749e84089f3b4c902ea4d49f286608a73b4a99e219952c30d3d2866e9d6b79be15d29609138e31abe67d7314b64c2d4788c78b51923c44fa4a18a3c4afa36759231aa0db31456853ccfa9632475891ada5045a9da35448ca0a1a4f43c46a93679825cd528a4f4af8a31ba48d0b19330633c16310227ca13f47284795610257c728ad18a564dd0b49455646d9e28581986316333ceb37d3f)
)
)
)
(br 181
(k 0 0 0x0)
(br 59
(br 83
(k 9 19 0x4e5132b22c4858db08b1d67987591b21636cc50a0ade3c438cb50b5186af8dd1731ba53c53d2328c2be768db163272514a7866abe6ea361ba53c2e8b193b29e5187896a06eab253c3fb6e18ab7a46759fe0d542c8d864458a8216a5955f0ed48c2d4a293d1da3c5430a31c24f4668f14941da3495f1628d9fe07927a2d56513e52ceb4fc6986d83950b0ed1c6678db09d14a1fc7e9920fe27c858fd3755f0db27e32458c1f8b199e36cc9a164b8858ed2de699be16625c2bca78132629ca6e8ab1e26d8788a08f146c2de514c923633a789be5ed1327e13f2f6314b7939374a18df16a0db2bc1ba3c4af5cd590564dd1e29f95653cff0c91e253c504afa7e37c4ba160c29e22ac4b8a952cf34bc9984bd3f2de2e61c29d93316d4fd5928209d216b99412f65a4bf96f57430638c99a7e5a45652357c2a4af98325e48d4b05128a1c242cd50b519251427cd538c7e8e50648df42c978729aa4b84d47d1be38427642c7d3943946f95a113394bd33c27e53c7e9c252c78a461c63347e8669e22f4c10b51912ea2469297a276729d61fa3342f47e9451391fa9196919e708709aa34c33c6a8bd19a788679be0611aa4b88599e4ece505eaca1a4eb0d57906e85142c498a78dd276514ff246282ba99f0499232826786e8df32437c9f1aa1d651a9612333c568579c234c33cdf1fa5884b8ff1ba3845299a2e22a47296f1652da5055f0df1caa5a5e628a28b517a12f146574b19593fc859ba14a6689190b35427c6a9fa34c33c9798305149fa5e5d5592ba859ca31e1413fcc194558c978d9a966f8eb2cc4bc75858ccd25e25eaca7e4cc9a8ac96f1be3ad390c92c6564668b19593949f8fd1a63ad3d16f2664e49f8cf13b58c5bcb1acaa082c47e97f4fcac8394df1d69e939276ae8374718d5162918729564bd4b4350f)
(br 119
(k 9 18 0xdf36cac89995352c9d8cf9251be4ec75a5e28a2b257d3b15e9f89d8cf1d6b784ed8f43c153304768f325e3e8cf0afa9629ed693b0d996f52c52d5954c52c7593f5942b45ea1619f2d23ac9f93b494164ed4bcc909d9b6514728cf17a788d98ab2b219a304c29b61c6514a793b2ca42cc943c3acd31331e22ac8784d4bd1523345285a4c499336c8592f19e3ea9e37215697b3e1e243d3b1a61927586abc8648698c91e25e8ab0e519a548135565252be6494a2b2b68d992f0eb1fa2f43ad2f13e42cc905eaca27c38cc91253264e49d93f42d0f12528a14633ce53c43b4669455047d0ba945504bc82f8df4bc2caaf837c734bdb315b1165646690f2de64c69a760f31cc4fd3b71c324eb0d59d0a99b613e24ccd25e13310b43c514b7a826d86d9b315633d4b10b2d2594bf95356442c6d99a12654c515a74bd4f0858c924c0a99fa4949a94a3055f36c5643f4db2ac36c858ab27e978e61454bcac8574db43c69a760b494b4bcc93ac334af3144cc64ca98d31e64cc9b0a98d31c6af92f6cc26643cf792f1c628cdb1e639887a760db156af95e3ac8f)
(br 135
(k 9 20 0x27a28213d63cb195d2f22264f42f45a8c55d5652826780faafa269782f4479634f4a793519e2b628cb993d2de57ca0aea0298e628c9ea766cd2f42ce50e5028c97a8a53c9f9ca12f1e228d4527e4e4ae9668582b4ae89d1e42cc479e21265190d4d42443992f0e2629aa30a2cc9a8598a7a6a6a8a78d54941669e8d53342ac5184d4bd19abc8af92f2462ac8f21a2265788587f2cc2645989b13a2824bcab14126a4bc9d97a629ca6d86d9452164bc9e819eb298a2cc27a9da167290d37453caf8a594f2164ecaf97a14b1a30de53cbfa76eb8d98e1a7653c57abe63c64cbf8b786f48c2b64d8af2de4ed8f2bea0850463c81112274bc97a17a1e44499a2bc11c4ed0d11e608d21061a41e8a593d08f53cc11ca2ea629410af97a2bc816240e6ad96f2be53d0b0afa762bca793e6d8ad98f0a296f33ead95d2be4d456cb995f1235bd3b0af326a79b62b657d7512313e63d4b19a6a81b65bc37bae9d819abe1a44ecaf93e1452ba57ca79b652cd50db29e4f50b374fd0334fd1521b68595e1cc898858b907d2165a84fca58fa6a86d99a15f67cd990b3f5791831452f24fd0b6bc0af52c678cd226af8294fd07f1faa59351826d8a591348d0d15f0de48c8f38c44c0de528811328588593e12560c858a331e1bc52d2f13e05298a4190d3044f4a5860a6a3f4b336c1b328252d1357cc78db2163143146d90664c7199e6f8a5827d4b29e919832764bc09319ea59594bc5bd3b24612f1525e8a51ba2cc9f324eb)
(k 8 15 0x1ca54c7592321644c0c31322944fab60ed17a4f4f10c352ccf3ac1d66790d166898a59e62071bc61a16978e30858e54bc6e8ed0b194b1523c9c646d3f0f12d221a6485a4d7a36a0862a8a2dea185483c4928dd5156954c2ea514c30de0dd2a44d8cf3ac6d94352c0dd14a3c9863346d85d4a996f2c64d4a5a1a5e5131692c6163394929223750b14327a7eabe2822d22b28595f29644cc910b4bc768979932c652c8988f33c3148d8f118244cdb53c0dd4f4a08a319a8592f4fcdf)
)
)
)
(br 51
(br 119
(k 7 17 0x519ca314668ad96f27e0a31f4a08a127e6697a19a051ad21949a8fa4ecbd0cd2bc38c329822be4ec8f0a28e64ecc50a508f2f438caf28a1460fd2945e8e62ba514b7a7662a820a33345e9e26d8af93f034c49b3e29699abe4f8c293f13e28cdb09fa825bd3b3b446c7594b33c27a3b5410a134cf3)
(br 135
(br 75
(br 117
(k 5 10 0x624898934f43c89f16517227c434c313a9a827c470ba5e8619132766289b)
(k 9 23 0x2f416a4d4a14f4928c50f216f26a53d0b19e0d1abe60cb9a964f4c302bc7118a678629231363069a96f2b261859a1621630d4515f50575070d5f2b2514c32465057f0ab02ca5a59d57d4b27a5bcc331e8d9ca1132ca2bce505a49aabe48ce530c5e9a20389ca3c87294b2c653ca319a14653cba8575392cc3c4ba97a858c535427aba91b152514928cd0af95d4d48682b6ce94b2825e87114a346668c55d412330c6aa965149f8fbab692869c2f98f52c9f86194127eafa36729b60d993f27a514db394394c304d8d22f5391aa42cdd05185d0f25d55b2e65bca795f10218a2cc1e459a7a2965198618f2464eca79465e84f4615652d205e4c35958331e0c530d5f6cc30cc4b3ea596d26618357c9996f504306afa7e4ec3043146093f152b2a8a08f1661f4a908f1a72ccbd09128a50460cb9a7e5a4c557416531e2ccbd16f3125a4a5982378314d9aca42ca2941276d18315414cd5b36c60c1665c8a530ca789194b18653c9d98f28c0b352c3893527430cc519a57456c2ac5195b23c3e8c517a2bc9109d966449b66a86688127a35e14b594c521a6b4624af0812cc4cc9ea166d8ae95f2de53ca593e062aca5ccafa960ea3155d30c274528a31126a9ba7e8a78578730a089f56ca59652a4b193536c35453d7904f8e511e3555b67450a160db56ca58c78baa16b191333c0b4a173f5791564d4e4b0648c2a49a8db58c999867183149e89d1723754b0548a518aa599a5648984343327a4d4a08728b90a52a4790a93355f0504af94a56ca90614c519a5298614a314c1052cc1986504ad94a4e8315630b1a8a56417cb18628231bd4b69cad9666d80c22e4b495960c89a960a093d182c182991334676d4b11661abe56ca793e0c13342c61cdd72be27cdb2acc789e94b1521b3296564a0a2620c31486986af98f33c314548f11823349a9591630c32844fa7a13e204b7a7215227d4f42cdf)
)
(k 9 20 0x4489f969272708f10d5374608eb27a2fe4f4a287088985d462a2608657b66b283adb358cb7a962c6634b78589c2ac8296504258c6b18729251414f4ac8758f246c93054a7a4d4589411aa46d1357ccf0eb27e1d626ca7852cdf1c2355131a61692c4a59134cd5f27c1fa334e11be2c69f8c10389be1aa788e518a2267099e558898eb0dd11223658c39a7e3ac931821c246c408394e11e29f8c12ad83071da109113a758dd10230a10d650fd18a625690e15654b07919a1441b8a0b12b18448f11c230410c869ba17a758869251e2704508dd4f421ab4a661c2395351a51821ba2f4629d69c8434e51c2a0abe15e3044f491112679860929755144953d58c2c69e9330df19e9c8dd57c598ae84cd5f2fe5ec3846a8e358cfd15f4e53f07889ab02588a319a0cd3745293f314b287e93f5e54f42c5bc6a8b32ca38c758dd05fc51a6a5e89d15a312708e319a0e14d4d51ba1692be92871aea8684e55f051b0ab48e31ba7e84d44d9d638d6552c2723f475abe3c53f28215f1e2928fd2f2a7a4613d146618d508b06e86f102ae891a6a162a2a7215e13e6685794f2ca519fa708af8b293d29e7e9ca29e564869450708c328cdd3ad3b)
)
(k 8 16 0x26a3ac9716348cac946070a4a7591b05d3cd4b10b2363ac574f32c42a5131592961ca2a5132161da1bcf33142967591b09c98a8990b7dc46c4e48d9593c4b48354c7a263ad4b24614b4d4769e6bc88d9136bc296678b11c22ac3ad830dd0c11ba6989294530234c2a56325d0b14b14b5d452cd31e236c67430c6792214b33c6d8b64b81b653922113050a264b9226795b0cf0db25d690c33743fa3628614ece9252ba6043f539092ad23f56342c2a64f8f10f118a4b8204c3374eb57c44c2ea3c54b1a63749a8768cd2262c454ca19b61692442d92e8d8fd57c0a9abe7e86e8b6669130f136d0b5bcdf0579b638425c514b48c53c404925ccd0971429e89f3750b0dd3ac1561b628c972be48d0b0a315e57ccfa362be4ec709233ac52cf333d3f)
)
)
(br 43
(br 83
(br 151
(k 7 14 0x226af8a315f54c5645a5731691e23cd43072a263cd4f0471566faf60dd564a18f11be14537c78a262b279ade2a63c4a083c5532f65e4e0a9e2d22d55f46c16625c5a8cf1da798df52c076ccf1e2898931baaf83eae69e838472ab29d8b48cf504614b49830a91e2b9a8a1ca384518d0ae62d228ccf52d0f)
(k 9 25 0x9a9450e55f4ae86d9da2165e8a5854a4644c6d90b0eb3ccc511b24a3cca10b10a2a3663c75a962ba788c924626a3b4f35e450478870a723022d26156313966c55a1622636c66d4b1568d838458ccea161b30e267a36b48fd57c33c6d91b15611327a50d691faafade1da374eb37c9986a93d0cd18527cac9352724f4a513d25c52c9e9ba3ac28418a0f22742793d19a5649a94157ce51a219a7192e19a394a508689d52c4353d0c5514eb04e8c952ca293d374c308995927a02f8d552c9e9ca1c25e8d12955f04c8d53946892e64cab0574aca7a78c55a2630c1be8982f4ae93d44c284e30bc902224c3366cd81f4e52ad4b018abab925c455a82514a59b358c0c2aca624e526a1a51306958c2b4508c530c0853143e9ca558ba92518658c58c61a1a9e84f458ac621a35470a26a08718314796853957ccf0518cf0a95145d5590a11e29eac619d4f4999391baafa1619a3546e83c4ad13a354b28cd0e14346e84d4e11c67e8725633022acceafea583f48b15238c789655052317f1ca42c758858eb5e44947e828d355e4c0a462d2192c084b8a519a858eb1251fa91b82a78434c31aa1460fa294668ae96537491a721462c4919fa7084f4fd2f233ce50dd17a28ceb4ed0f11b2824ec37c2bcc316a3cd6f13d3ac53c758ae9895bc5b0acaf64eca799f2c63ac1ba758db05d1b6798c328658c8dade37838426c449433c4564dd2bc07d6316f46c50c7899f3ad731631ba18664c1c29293515a315635140a5435635049c81be629d6294668dd53c33c6890d19a19a28cb29ba9da1e0dd204458759691433743ac37cdd1753d0e31c237c2f45289c94f2864f4b51c229e2d4c50c51e433a9e8c53c4eb0f11d637c62ad25889c8ba92529eb499aaf878870850cb514a314a79d6588a099a1392823b56329e50ca348cff)
)
(br 135
(br 134
(k 7 16 0x18f5a430cd9acaa58a5a664d456cb7a7a4ec56c9daba2d24f4ae95919e5049d92f0ad8793f4629b60b93f4ac963354e527206daba2bea59332727e95937433657ca5a261cc5585049a9b333d630d3ac644cdb0ba98919aaf8d996336cc337c5748995f1232fe2ac6187f1fa2a54b1414cc9a8afa7271866cd99734f4718a32c64ec91852ca330ceb)
(br 188
(k 8 21 0x1b92cab18cd87289297a18a0fccd5946a803f30c36c5e9aab4b666a46159f3f4185594718eb30c30a6855f18a6a8928d533c5a4ce9b666c38a618db185325812e6ae85c8b518a19b1cab49b630a314d519e2d23ace88d563d4552c58cc29731de0c29234946a97f57d4b5645fc7e83f4e31b315913a6752339433cc99be3bc2ea5e89d09d37ceb52d350eb2de5ccaf8f14bc2d2a59594cc17a3347e8e31de3554b2ba9c8b195d1d64d4778e54ec3f4a28aeaca2beb48d393942c75852cfd48c3066d90b246ea8fab024ed4f)
(br 98
(k 8 16 0x28a858c3116282366282cfab61855943995b18f0e630d6915d5fd4b1692de306b298153c514a795d4ecdb00e95d36c518b91162f4d50a113e2a49791319a78814658ca542c2948993e15d2be52d132c667814a2a49ab3ac294128a58cc30528ad9521d54526a0a2b0a61a963ce69c2487553cdb0a094530c978b199e459be17f3125f4d6aba2b6b285fd652ba18613a8229697826ccf31e24c2ca549b630c3a96351452d3506d8bd56caf96f25e58d3b0139b62f54f15e7284bc66ccf1caa584bd65126a294f27648c52c9d98675814553c9d8832965a5830f7ab65a49a94b5cc53c9336c2d2494db334ef)
(k 9 19 0x30232658cb79812b24f50b15927a5588597f3725bd9b1592ba58c5750b30c4f45e98119aaf857cac93552c9c94148c48c3f4db2c63bc75a764bc2824d4cd8392a7b26d39b64ec9782ace513e4cc9c9351252726682ba7e8b2952a588595d2365d54126a6d82a4a593538c36d1333c5bc66867a7258c89a762e626c54893226978fad78af93b2fe28c36ca59c619f57c85a662764ccbf94b64c29681c688e52ad2317f2e6504a5813c14a549b6728114ab13e668d10db1ca494bd0931c664822cfd3555b0a519244c3f4728cd0fd354978978cd42cab0d52b44f4a58e52f569038c3caca27ca912f15e6490b13b3545e9ba0dd15f27652ce544c52c8595f2267197333c3746786789325e4e4bd2767587e89aa964e4a0a463e88586d8c32464bd4b04e9b64bc61a8a19a9d8858bd0549ca3747e8cd0c92f54b1352ba9d83c4448d1097b32549b642d451f4a08b2ce82ba52caf8e330c1fa6193e4bcdd1721fa458a90174519fa4bcdd3242be56cdd33c1528586e99e081374c30b928c14a20454986669be16a2bc0ea6e9864d44e82ea4a334569e219a4cc27430a5a4fd2940df52cfd334c301a9fa13e24c9199a1d4a90cd38c14515eae82a87552cad94f1527e92f374494a794526a2a4f136c0d251853c4e9752ba3246193314f2ba9a832a822ca9d9fa6d8dd2f41526d816c4e8cf94f4949a9b65e8b907e8504fd2f44e9b657cc93bca1)
)
)
)
(k 9 17 0x3ac3ad4b01fc9c98a6bcbc9d65fcb7ab215d17a374b68c546cdb0c89391e2b1a161d63945053944c226b49410628a926a8995919b52ccf3061e21452a4b48af46cdb0db19a558a297d24a2a4c08928fd286b78a08e558d0b0718cf3242a60cc248eb33d130a9a968d8758b93b415227d4b27a46c1fc9a93d06689986334334ab05d5413349e9132c685abe6f8f30c51923947883c9531da33e0c28a917a399faaf9562a638ccf19b3cd4b15f2162b67999a34e26654c79936216cf863cfd2bc9d9b63264ecaf94131e13b34c7984ed6f54c8f4f430a514e38c52f2a999b15e4ec52c99abebf87895f11b2dea081fabf9691be314db0e333c55a9614a1b624c8598a6687e83145e8ed36c558cf52c788cd2b2bca9e778514c183b46d98a2a4afade6f869d130a5aa65bcdb15618a28c2a472a26678628f12bc4da361521fc5f4dd1da2cc2ccc50f116a08f296a994644c4199e1ba2d44f92519e579d61432962a4af1d679830656d3d5a4a28728f11652864e4a09beb7a1629e19a514728ed1e6a58a293d32423cf106494b54cdf1251e24f452c9e97a394eb3bd2f)
)
)
(br 35
(br 83
(br 151
(k 8 17 0xd1ade5ec34a87a7e02cda15bcbf9b343c788baae617b43d8510f4fd5905150f18a7c55910f0af1e27f8cd9be3cd6f23605ecc19fe71cb370cb9a7eb484e4dd5041e22ca5cd3f3fc604789653066f8baade3cd430c1a7e0c29753024e5c32d26185d5c327ec18708e55cd0f08796f4f421ecfa828986f91346d5f0598cf14a1652a4bd1aa3665cc5189f18633ce10c7965384dd067867a8ab49593c46fa1e15f594769b60fa16a2a460a1a19e769e6a58af8af8f146c15f37c5aa26b7876a963cd53)
(br 127
(k 8 20 0x50cae94114116a43c6e8349d6af84f8bd1e63b4990b311e4345a4a0ac61ba29486aca33a434a18a19255a55f0dd32a4d4708c92ca4946288596aac8598a52463ac788c55d4790af0d10b50f28680bc8c3435d94e4a1abe5e8a110d48c2c62cc5aa7a514f118a758758af18a70819e5a49aabe1a25796a294569c61d679857ca184089f1a256a4a166629be5882726e9230b518a9fab22ea48c62aca0ed21a67c45ac6a081be6e886a82b48c10be46c22cd1973141216cf91b4fc91abe2f643c6e89297567d5d3343742ca5149291b4fc7f06e8caa4a9f95e2c619eaf8f137cdb)
(k 9 22 0x17324c9d99b2462c6929d60a32469ca1636c15e6d8eb46c58ca586499e1ca38ced84f4a1971182b49851fab19e742c11352ccf19a32412eb487f36d1b15f1b62c62c671cab3361831b6b19c757d0b4fc10d33c258dd57ceb37c52c0f11928994357c19ec4b1e05b06618c9299ea983355f2acdf27634d6f0a91d65a4728899aa3249e8c898f19b564cf97b15d2b25fcd98b985ea262bc1ca898af6cd8f52c14527acd8e11aa395133262ccf1ade2ca504684ba8e578c615b358c5041e458b3e068c636cd6333a2c671a9617516a2f53d18a3949a8d523689abe6781c68999f1d6a5810d66cf19a737c6a8e144d6f052da3336499c309618c1e23ad7544c99abe4f837ce11aa182b486f27a5fd830868e20bc59875ae604988169cac9652d209d3ac31b7e27a564b493ea5870837312b1b061d65f4408d999d302b4875aca19d21a728c119e284674eb1ba9e89e8fd3425fc89a6a4cc69cc897927a5fd5913d2f234ad0a7218538c728cf1c2a0abe6183064e4d5564a283f49293d2844fd7913f3145e8d158c564ae93d5cc5049eabe858af83acb497a274568d11632b25a4e11c633444cd51751c25fc6a8e34346e8b49391c6374fd05e90d1ba758e35954b0b29690fd1c2b1a965653f2829185643755d2be9c8574bf99119a6e95f1652c657d3d3f44f46691339460cc88792de1c22f5592be75a76878f3)
)
)
(br 135
(br 103
(k 8 15 0x24a0a14f44e49da1a1869a97a0e25a85e8a53240ec8698a12620c28cba89f94546d790990ba4bcc533a25e17557c4da7a4eca0a1a0711fc2d87672827697a1628c9a90d354494d78ce95226426cc514a434579b60653149e99d102434dd09a8e51aa5e8af1521394d46e8850a92d49294214158c1e4c36bc2d4979591aa2f57918a7889e8b18331b68988595b25e52ca308118a18a3f9862de0eca58a316c132628e5102294569066f8434ae95f2eab19132b25149a9390a31b6ad82d46a8fa2c6568d79ba145374a152ce3)
(k 9 21 0x9cb98c18b1b465cc1b8855942966cc4d9a35944fd592b615226c62ac6c79ef0df0ed8df594850b49352feb2b46af8af84d9630d0ac6af87e85163d4b2662ca5753516338e16376c99abe2da56cb1b1e9fb120fd18aa58a284958cad82bc6299f3f48d8549beafa826d82965ccaf8a536c73067486b922155f1664d4af1a712cd50595732fe5bcc784fcdb57cfd2729d84eca29d60d1abe9e95928a13b2962bced9135949e9452d2346af9593946cccf9132be6f9b60f157cd54bc34e07eaca4d96352cac8afa6a4eca09b6276648259aa9184c89f93b14a568af18a2c64947e935066545114b893d26a608ad92f27e5189995e6d8998b520433a5d44ed2f39433a58c50a7a4d49f9b619f26a6d9fa374bd16f2b62e65bd2f2cd0b0d09af246b1891a824cc28a4f4e09af18ac197f09b18ab196f246a587ea765647c46acbf8b28bfad2374759a130ad18608cd10230a728ac9ba3ad6f0b29230c55a4db6254b0b48eb4345a5c118567436c374a12fa1b667c8f6253d16d3461aac496f0df1c635472b0a2ded0a8216f4f4bf9394ed5f092ac64ec60c9196f52c3126c4ba9be2ea5cc6f99d4f42ea9e99d4d4998d09234e44f4c2a824ecf1abef7830a5a4b7a7a1ca35478a82af8aca8a2fe564d18d19792ead9854b06a582b2b7b8660d3b169169395734bcc309daba1b61166acc1a7a354b4abe3261c135635451b4e61a9627ab784d4ae90b5bc1429eabe15ead9e22b257470ccf9db1066ad5f32660c16957cc1986a595b37c354858858db2bc8986a8fd06fa96b498628ce30bd15f374ad8b79352be4ecc93ac9f)
)
(k 8 16 0x28c91a1636c1e45494b3cc8d83343c4e51831e26d86685b27d0b0618fe2447285d14314a394769b6334494628928c519a2d8528ab15d4f47289e94327e6d9fa1e248a1621a58cba8dc96f2c65fd3d0910549863f88b0b633d4b26a8982ca4f4dd1524d46298644c314ed0ba21a679d6af9be0d52bc1ca374a18c530c528f30b49452b27886753d18a3955f0bd03144f0babe8bd2d54b33ceb0ac99e52d3f0af152634db16f0788c91ca514eb33d1b07291b05a53d324eb28267a2600fa278ad19ab79ca27c598b79e636caf146858594b693d28a6181caa08b2a9654c9e94530c30c2d99ed98a1867c92a86af98f2b628c28acfb068584e86e8a930c1866e8d129462828cc33b4314cf3ac2d24f55916919ea998328213d1d646cacad25bca998157d1337d2f)
)
)
(br 27
(br 83
(k 9 19 0x50a963c45a9d60d528c9ea1636c8d8284ac92328c27ca0a9612342c7991b36c2d51307894b3ac8d90b0a913e395130f336cc50ae965236a58768d517a789235e54f05a4a08a31b6b199b42c7585594b19a36c33c728a59b627c6998a0628a366c4b99e60c46c7894b36c559421b632436c9f2a62ac858a29e234d7918f13e3ad4353c236678ab0a795685afe2960cf44d9b156282a998f5bcdf15d15d2829f8eb06da868d8649895bc1cc50c630b48c61fc75ade2de1983226e543594ae92516a324a0a7eb98cf8431b658c2e66e8ed0793c4732820e327c688b31753343c4db37c1fc36d4118633462a36558b183ad594e429e928dd1da21aaca7e286505752de2ca5b4b49732de66a467f9330dd15a4943850d10b3941c158c58cb363c1c2c487592e9184f89d15a37467986a583fcac9234fc998385391fa9d94109190b494be8e50ff1526284b8c11febca9e09748d4b3343ac6f8e50cf03f9ba7f90b2760993945eb3a3722d4cd2cc58c9d91e1a619e30cdd1be5083126790b0af4ec7faba23650485ac624aac84e47e96623c3316f29666b8218337c9d8c31a63f41fa619ca86a7a0ae8baab23256f0ac95a6258f0e11cab996333cc18758e321a9194f27689a1e1fe1435eca99be01e24b9beaca262b2799535bc2daa9a360a51aa25c7685499e798df52c1395ec709450a13e25bcbd9a1272b9ab217f2e6aca765045ccc18971a13460e26199ea5a1e2860d13746691b5cc4b870a1e0789fea1ab223637d4b4fd2f)
(br 135
(k 9 25 0x33c618788eb07f395351360e51be4e47d11e1ca598dd42c5e44793b3bc2f22cc4e9ca354718eb0fd1d62ca5044f97a324688ce90d35430ce348c30c2e8930791bac783945d1aa38d2333d4b0b98b371c5b46289d1bab185cceb8b1b0a36630c71a463665cc719ba17d0f2c287e9ba7283756313667aca17d31216560dd70c327cc79fa2bc31ee393631e77ad2a581652ea705852d2c1a9634eb98e3b3642cb7aba0fd1b32c6495d70e563c374cf5944f8d5060cb4acaeb89f19eae87e867a1627c0de7eaca0d51bc4fa0960cc7a8aad8859632daac85155b21669c1c692ab2998398c33364ccb18d399b091af25cce513e2c667a969a815e5bc49b1ea596d2ba1526458326658c0a59692f4244d56745bd8f3267eab6a08999932e60fd266c197367c5946aac646d3f1c115b494c1831525062a4a3797909c4945bc39525315c70e7a96306999ab27c2a468c12c99b066acfd1e2395a702f25b4fd6ada72d2c9820c39439b4e1f8182d3b264f9be2ca2ca6299b46d4f16f00c2ad98375c3f29e29e4fb269d9b612613c0de69c731266d8a295d4ec6783c4cf0b797318256cfd1e21fa6e8bd36c1a4a089f17433c790c2aba0e6ada76508394548fd36c3c90b276598c999b36656c858ada7647813a304ae8e53f4db19e16331e6d9be3ac3266da7686a7a0b793f29e2965649f94f276b287e1364ed8f0fd29e67cba84b27a4ec9f0a793e63c63d1b2eaa09b61522bc598718e51665589c8fd2f452a16159216346aeade60cb993b30c49460c6d9fa6a99a2b22ca574acade28a565730d397528a5656f2e62cab19b336c312505632e630d830395352ca58d4b28253d23276898314b4ade60c9f9730679730bd142325693146ac728c319e54a965b40e55cd0b31e4fca597f5641e210b18a24c139ca6d8cf5cc1b31cd0b60c6f8eb56d2f)
(k 9 15 0x1135a4a194106094115e8d9b605c8a928c89992146728a19411e269cdb42c13e63d0b1b6558758df13924a8584da362725bc6f90b56438c3552352c1bad399314b4e454ca0a368982469286f2de859130c546cdb33c69cc186d8628cd504b4a1606d9362a4a59e63146f8518f327a36d0b09b46ccf4fc36cce8c52763ac0c0bce71d5367c9d8eb27c678574b48cdade13e629b62365586da762664950b08d90b3262d2a994638ccf038ccf52c394f116927669af2a78a0892a9e66ce3872a161b69d828d411e252ccf4fcef03141b3ac218ac95329614b1ca54969093314b69d667826c5495e6d8ac8eb33e8983ac7288b3145782bceb26d1b0ad8728f35bcaf146858ac96d2ca5a4a79413062de60c9f830cdd1e2ada1652c152648b90c9294628d119e3b4eb09b46cdf1b319a324494b28ab0678c949476b3e394395b31832b65a441a9ea58f105187315642d830cf94f32476aa66f8ad9592969f852d8313e33ceb3bd2f)
)
)
(br 19
(br 83
(br 151
(k 7 16 0x788374868de66c789fe53c0f13fcb2a8660c315734fcaf89d92e33e3fcdb0e544c3941a5314e5302334648f136c53cff46c3749c8a28e12720b9a8a708e54ec9fab21734f4a093b0cf3069f89333e44c3951b57d0f067c374c319e6ccaf070b06306619651695ccc50c18e6afa1ea581c2354af1253c45a89752cf3)
(k 9 20 0x9c94b1163cc6dc71a361ca7583ad3513642c6d9130afaf28d87590b1b622cc525c1c63cc898e51b63e8dd2bc2c46685131233c5d50b2460f11c2b19130c51893844f9d61b958c6296506f13e614718598409ba7e8e1025ca3244b498ac19860ad63cb19e70759a363d652ba36667c898eb31448cb49632ba7099ea5869cdf87596333d4b13d42c91ae628a216a094b4cc2c41c218d6310d3ac8982c4d51d63747083199a394930919aa1c6384b12ac2ac499b31d667c5787297544ccf1131d64fa962da21ac28f10cd3943c47299ea08508d31fa4346749c9d63753d57c494bf8e50c119a4d4c0b82182372518cd0cd1ca6296542c324858c11d6bc852d251fa1412caa598a1fa6057948d4f13929e10b3755d0ae9c266857d39564898ae95f4f42c64f4fd19a728ac95d29e75a76878494788b296a75851a161a327a2c4389263265ed0b09e90b2467e83246aabe33d2558c1924ccd197312558d5f37e1c23c49f19ecf83846299e24a9187093e7586a8314fd27285a9e0c52be709590cd39475a768782c468a1613b32642ca318f27657ca59c66795e0c546cdb4fc284a18b508b1363145980652153d21a284bd038a6a26cb514a314eb10d16650c919a21922943e8c115a71887941156708f32c41d658c9d86e9414fc6f09d95e276cf8648b12829fae61652723b492a7e9183755d2b242c4d4858e323637470ac6236bf89f8dd5cc3753b43c2d46e8ed10f16a324788dd1da5e8718e11ba45a9e518384aea1e0b622c51a46125384ab16a4f450c929e216550cae9ba1434fcba9da18a8d99a0fe0fe6689107f0dd2829f9461ba29466866a3664caf36cff)
)
(br 119
(k 8 19 0x15b34e398ada762bcdb15b276858768a088d8f11a911b2ead9a96504731361fa579b64e49d8a5ab242c07315ea593b169504db216668296ad8eb10f33eb988f6753d57c17a4ccdb15633c52cf30db3148585055f1e61e685b3e1f736c8595e07e8bd1e6e181b36d3b4fc324ac8f115f4169d81daa98db0de4d9b31caa581cdb346c2e44f45197a394eb4bc52c2baa58d32b24cd7d1251daaf897ad20c999ea5828c3997f15646d0f18314627d4b0fd504db0b4a3652d2f06d89d27c858a537224c788b9334c50a32a636c6683146a43047143caf9691926d9533f4858ae95f2969c92f5e54f)
(k 9 23 0xb5135494eb14b46cd78c50629793ad592162961af57c6295346d130b68c546cdb052cc91e629e54c314f113d1daaf8af8c5076a599e7582be53ca29d63942bc3f9b614a2d4d18c322ccf46c85a5e4cc1e68591b11b13631438c7892f42c1b64d90b2967999e9f82e9af2f20a14f4bd18a24a22614a3884c891314cf06299e495350cf18a4ecc30b1a7a28cad8cf86f4bc1631bcab15e4d45ea4a13d58ca093b30ca7a16728af8c30bd16a9a84d43fabe30ce53444bcac8f10b528cb68cd09d93f29e728669668589798a6a84d53d10b17a1545993535453c6aa4a24a354cd04c98a1fc9d9350598fe3543890b18a378f69251aa4d485a9e729b62be1866288d830c99314e513f42cdd0db0db39452cb18db1fc57ca7a4616a5146e94132427e52caf29e5645a9aa30c22630cb1a96574684899250e62bc9cabe11e284bc93953d350db13e35ea794119a4fc1cc578c34e50b38c0e62169e94f2be52cc915d1732baa59862660330d2a593d2822be69d330349412f46e8c91bc505ef1cc1cc8d83483494227435eb294ad38624bd08f1ba324609463782f4a11692955f0c527d4f0ce9af59427c64cab1666255d16513e5c4b9a8a9d8c285fd5f0de27d332e62665995e1852d2275832fe0bd33e50aba4cc5753b30cdb01563989f27653c618af2440e64789310a1f4328832945e89a88f2743482745e9a31cc9d94f224db19a2e4d50ab049a9e2169d9464f406f2f4559222cc5789d14a6d820491a965a4c33941aa6cd0b24610b4d423c4536c5584cc304868891423789f36caf16530ce33f41463f8930711420a32f4728fe2964eca290d1166299e0a5a5e48ca793b31433a9eabe0fe9a82e47f1662843893e64821a2f4a34d4628a5a5e619d6878d3)
)
)
(br 83
(br 151
(k 8 19 0x67421e75d6951415939478a1e36c2e66e86e8f10c530c87ab27f89e9e32ca68cdf5bc8d81c25ed0f2e6615594e4060b4a7f9ba394b78df0bd9fe1ca87897346ac8f14fc15e6e862a7e1ca28a26d591aa15e314869c287a761ca6949c8b79bea08694c0ad23c43fc6d832a2a466ae66e90b5953f169166594c19be1735a437434a7e37d6f50c3069f84fc9c93d5cc38421aa093d3024e5c30732d2ed98617539427eed8f13749343c1c33b628478a1e5bd3d0b4b3ea0a2627e5b49c8df2268dabe28a33633c6d41ccab37d7b0a32f27051b53c1ba32478a3621a57c788648f146cdf54c54c2bc314594a930c6a8f09b31695cc518c319e708619692be43410230c64aca514e13742fa1baa2ad2564f11be87836653ce55943b54536d4b1691e2504a783156919e1f46843846a89716ab4953182868305690fab28ed52cf3)
(br 135
(br 167
(k 7 14 0x1ef17a929452ba3f4b112352c3fc6f9462ba6693b07899219a7f8a094b0eb2c44d5132f412557c9d926458708a5923226b493e394c505887f2265e88b19327c18d624aca4a574a093b15d4d4a2b82508648c113e28a5a44fd6542c7584e5353fc3c5231391ca3f5810e54ed79)
(k 9 23 0x7d11e5bc17ab282ea8999e334649be34c7e8e54341831a6395255a5c108d8cd5a41aa6c4c4ad20d55a4ba9890891667eb1e21ab2860d6564c91ac617533c42d691febd846cc31231e25d47293d58d6f504b98c795f4cc44cd19631652dab7a6a10d1a524a284c4b423753d4e42c6a09812f64e53b0669fa24a19ab4838ccfa4a678e516d4f55f4fc1a4858d50718e167c3c4ff1d6588af87891b3fccd03e8df1923c472b3a13f6748f0549fe42c42ccf10b394b30e54353d0eb1be3742cac19a12fe5cd3f2de5f5390b9b26684af8eb4d428c669752264f472867d6919e4fcbdb3aa087e8b119e34e3fcdd19a44c9e89e9ca21a2f46e9d69daba09eacab989e87faca44c4e47fb1eb78628dd24a385832164cc60c34e63d732e25bc589fa19360c9eafe9d89d8dc8a11660ff22d796442c43150b03a1fa5e53b60c2e6b68ad0c33f57509913b7053d226b1a8a1c20850c648d3f276518cd2be32613e0e14d46e97a334a10e119a478d50c28b51aa334f10c33746996616a1fe6e8d31c63550d4e458caf90b15f30a42d3937c2be709331aa38c758b196f1a6a284f8b19d63953d4942da758d31aa37c5ccd08cd422af93328abaab21a237c6e8b493f0de494e08e51be4e4bf9c20ad2944b8dd1594fccf8af2266a8494e326626c898eb1134f46a93e1d6354604ba9732ca2c6b4b121441bcf39a5192204615651b958cacb4e0de18dbf0fd19a17a294b4889394334d5068982788e110d3743142f5753ad5f0c4ad20fd2cc4790d4f49f30c4f4ba8548c5166b78e19a3372bf8b989e8e544c44caf06fa260c657b660e526a5e9d60c51a46a8c49417056363c2f437c718e11ba508758e503c94139437c9f2b4214bd165374c516309ea2668c4f5630e512618db30e53ad691f55f33c26a8983e88f09c95235466abe19a629c20a305d494bd16913e1845657f1c28689d3ac58c28c4e97d4d4669e2191594dd48d4b)
)
(k 9 19 0x859131e619f38d1b1d626a3b446c2d4eb13942c8f25c514c093b5bc57844ca31162a62c4eb0ac92322633ea59d646c6dade09cab2a99411aa42c971131ca5798a03956528aa5a3642c758c793b4e43b46a89a95e79af20a1192678db1891b603b4a152c5b0c6324cf57c33c33a9e94f1db50c9cabe5fc3345a4728db25c11e3158f34c12e2756930a3f55f0cd08f57d7f58c23c6297914526a374cf5ecc9a161b624a3b47285289736d5f089b36282a98244768d233a2b46ea822c49cabe67a360c49da788d31920b115322650cdb57cd38b288993957ccf46d6f1530c533c27a314ed3c46e9d66f8af9a7050c71b862c650cab14366d8f34e1c64f8c18c19891b6b1abe858eb05a89e9e248c2baa593d494eb1aa2966f8db09e97f37c4f4598a328248d3942c15e314db1d657c4da3667a7e2360f13061fd7b53c7581e25656960cbd9414fc574c4ade2de53c38c608514b793d50cdd0b12d56917b28a15d13f15ee19810eb3cd9b5bc5ec75a863663ccc1a9e34e624c0ac67885bd432c653c9fa823783841662d9433c4564dd2bcb18b7864d653745bced0d3adeae8c9a8a8d850c3fade0b7aca30d43374eb00cd1a543375651651baae831466abaa0a7eb986e86d8c31624f54316516550c19e788e14953f05893d0fe3846da4ab18668ed0db3c4434528c10fe6489e8cd374df0669e22d42bc669ba3b51b0a1a7a3147684fc5d49ca6a5a4b293d2c4b50a19894f4619ba75abe1c636c334708ed1cc2c4f10731c29283b54113d3753902d90d0feb484fd0d0cd166769455042cc6d9e219a26cdd37c16a314f113d374174ed19a8d95606222c50c9c94f2c4db886833d252c53f0b49623f850c7f092668788e12b20bd10b374708ed4fd431632b29c9752fe51a467f933)
)
)
(br 135
(br 106
(k 8 21 0x10d16a14b27e5050d0db574e50b53741b6ae9e215d1e4388af16a1c65182f44e9ca6d82248f1452ba598cf14678a6a0b914a24cc329e13323c4f856d231262be56d3335e27c56ca5a1a15f096cf89d5e44cc8f2ac23c6190d2bc2bc4e8892cc06f11ea08690ca4497a6d86187295d4eca795b28c6685a8ab15e28c27e488af19a224db1162b628c6694b1862d50d0af18622c8f38c2e256c5194b2cc5289d16a224dd3f420756466b5e11e28d9d0c197329e4cc30c8f2bc519b614633430cdb5e44d49c94f2f40cd3f4ba8f1272ad84989d17526a4fce51baac8d39392eaae9668581143890d2ba6d97512210d36c599462f45c85e92f3c4c5)
(br 133
(k 8 18 0x2822d29e8b48c315b29e718df19d2ca5049993f09f99d1bcc799356c38e7dd3f2d24ccd3abe2ba57cad96909997a5a44936238e57a9e6d84f84fca79b629e57de169c79033e9f9451bcc78eb98f4ed5b15d2b6a79460b4b3a704c9ab632656cb4ae62d2afa7a7e95903945198556cb1a8a15a5bd590db1fa60c51a6a4cc2baad8af91e2ccb1a7aba8c29232ba5bc58cae94f1de15e1ccc79631ab53cdb5142ea58cb996f5155919a0ef18a6bd4f2c699864d8315f326479732c633a2d2af9732c650a7a9285e8ef1fa0961cc6182055b28cdf03993f28c53c618a5334e34e416928a5088f4f42ea57d3d15f5ccb793b1694fc5ccc1a8a1af5cc2ea56c73156598d991eac9ca27a0fa9c94537d2f)
(br 103
(k 8 20 0x15d2b45e9ca2946e8226e188b12658c394db1d69e838a764fc38d39434214194408c929437cad07f2d45e94227215aa5af20ab36c9e8c349415e6e8ad17a15f2f4eb0568d20ece535e0688d24ece528abc80f11a4bd1af2946193b282728b22ea16f2c65051318628cad95915f4e4df0ad9592f45c9d6869361393742b49b0c315a2f492b3a1c65646f94127e868a2af2b68a28e51562e6789250b29ca494e304bcb28af514dd1252f45a94228a4945a8898fad785e8b293f24a5149d9cabc889858d5f4f49c9250ad9be97a1a5488687596a2f2728bd13d28a52c5793b27c050b3a5e491acaa593b62457c5089ea1a4ecc34d452c9796328230c594a095b29630c9f044ca95050d11617a1fc6195b25e5144590d276758b794b2c621aa09b625e56c30d4b37452c514a59862961952f06f504558af3944bcaf95d3c4c5)
(br 97
(k 9 20 0x21a61472b866acb78eb1ba23c6acc19b32da2de47ad221a5d44f4c291324630a60491abe1853f4604a9185315830eb5cd6519f366072b661f8ceb3eaf837c558213f58318a086b66495e70fe5cc4da5e306c4ad2a58312b4a4a1d6614b497f43457c869ba12557cc184355f3453d58c674d48c19230d497f3669185c97f61475abea596d0bd13a4f5634d42e4b4a6630a4bcb99231a10869d63753d246af96d4e43528699d11e67c1d6bc8b30eaaca604cf9fa3140b9604b298961471d691d6af8af8c934660cbeafea5818169d8352d731a135e615630c29b6b78a58eb2be9a9395741665cc6e98957428c688eb4e4bf9634ec3faaf8b32464ecb781922e466abe372c19632deb4864b0a6f8b295d27657c3349d95e58ce50cea7a7885b4c28c957cc196338d410664bc86e8c5595831af5cc9782e6f3b063156952c9985a46f97516d4bd650fd132aeade1fa1853067eaba9d86bcdcb064ed6351425eb793305e56f39449486a7a21a6749e89f2f23f93309b4e43953b04bcdd6143ac9c96a5d47157c39421a75c4ea969198317f272af93b1252ea2f49f4d559)
(br 100
(k 8 18 0xdd0fd1c62cc33a69cc99993025bcfd24ab6838c850fd2bcd1baa1be689b61db346126378d1abe7e8d10a50a60ccdf10d38cab13d21a36c62945071a9e2bc9e8eb1469282d8df64c36ce882ca4cda70926d8a353c578df3f49f1b329e27c718d11e213e75a4619d0af754f7aca27acd8ef4ec04b10226c5790a2a45e89d03e8931427e94a15b02910abf89d95f13ece9fa46cba98a0f237c2de5fcfd2950d36c71a820c513651860cb78de898af91b2d25bc9d8b7983126a28928dd52c44c5993e758315132966d89e9453c52f)
(br 109
(br 151
(k 5 10 0x2ccb795f13d2b2515130cfab6514b48419a357c57d1315e564e50614a10a12a447a7a514f1)
(k 9 22 0x1bd5b16d57c48c60caf9a31366cc730be2bd4b14b5642be5d4d9a965bcb996d2ba9a85991318f68c2cc852e6226b7a8a1660e624ddb10a9f8af8af96f2ba6bcbcb4ea781b381c518e31bd5b2e65bca79e714f0df14b19d56c9fc0e3141fa4280e6f46f346c1858d4b29e91832260d932feeba7633a314bf86f9790baa1a314f3ac66056913d37458d230bfb8e37d5b17f4d468d4f16333a9f8bfa76af87184507626c4944ec34b3a5e4a914f2f258cbd07ebb629658cdf2cc628a29bd23658ca78719634fcc28de1fa37c3145ea4a1086453b36653c166b786f37c778e30cc4fd5f69c27a27a5496d18a564a293f58c39ea583f95b28c9b071d3f2967195ec7aca3263442fe558248ea2045085757d2d2284a797a7e8e38b19b315ea5862a9e4f42444c8c11caa2a361565c46086088a9283ceb499324671d4b5d43345e98f21a5d45986f93614b33e53c9993b2f411e5e9561c65cc9995e7e87e89d1a23c472a6a1b10cd0462f5dd57c2f46f14563cef1a5ad13d29653c1ed75e0727e1a29e94f2075b58313f1c753d232761be5e4b18c0a9653c9dabe2fa3744fcc998513d2764fcb314a2fe6088ad386cc5796352ce396d27ac789f98319f3064f55f18331e57c578fba7ead9632664d43745e8b295d1730fd56c732d2d986e95e1cab18c0b3ea58ae8575c12f2d3a9e4ec696242a42584ea9e0de16caf133096514326b78a32be9d8628dd2d218451a9e0cd38c2d8c1166579fa028da720c3fa9e29e898b337c1c4898fd18a67d7527c1c6b29751662ac5485fd0d2ea284a504e89f3f4ce87114237c1522b652c4f95f674fd29437c28ca5122868528ef264c5033a2445098a21464d6556cba86cdd7276ae94f1b133a624baabe7e93d2f4194a29e22ba16638256ca90bd26c6294575c53cadbde2765bd8f0a91262cac1abe1665797539541)
)
(k 5 12 0xa31261751a4e519b44c6697f0a34e47e84993e504688f1)
)
)
)
)
)
)
(br 119
(k 9 19 0x1b33064cd4f053c2c8d25a4730fd19a3b4e3266af9b60c12665a45e8eb57d530c181cdc7136af94f36c6f15f0719b62ad4f15e3ac5e93e33e53c21854c9d086a28565453b52f12f0e66cc334af3cc13f28ca112f53c7599e0eb60c558558a50be2bcdb2760832dea593b29e3c86d8ac9335a4c189991b57c3ac6ccae8eb2d2afa96a9867492abe32638d4f0db3220cc5a54f4fc6453b0a59fa9a87e9731832dea5a8a15b1c65bc79a96ba9595944cca296f1e61b6baa161522e41743986f9531d69293a17d514a504d87329ea58afa7e07337cc52b42e660d4b27e5e81fcdf3b52f15f0fd17a1d69789f216cea7a648978db13f29e518cd2ea29416d1c6af8afab60733154f36c5bcae9da1832766d8b28c52d2af9a74fc69c4f9e67e8629531c614f314569462a45786d8a313b4fcfd514624be92f16f42c28ccf15e72863d6f2be6753d5040ad3244ea5e25e678bd0a79be1d6679460bd21633c478a36753d19a12f26c9d8af29e2f46694536cf10c90ed18a2f4498cd27aaf80e67e8ed1225649eabe5589e8cd2729d81faaf8ed52c6753d06294f3b49f5bc4f47e8cd2960ed2849f3ccd3)
(k 9 19 0x13534e75824ccd9d63549c91b52c85818a5b5412ca296d3a3642cdb0eb56454c504a5b4e4e5130a293944c1413151b15e5bcdb2b2e3844cac8cda96679830a094b31e50d1b36c1da6d8cd2ac2da5e4be93930218279dab27c6798f34e145504b4ac68585952519e244374c30e536276863543282182769b633419a356a18c19432da9ead24e45a56342c5d46e53d1c654ca78b483b4679221fd7552cdb96306f14a324768e51b68da260a90961ba52ce30fe618a585ca7a434cf06299e899d6af83b4db19a05b2961fca999e60c504789a736d131852d21856c4b4a9618d36276852d1337466a363f55f052c9e87f30c8988699eaf9d6bf828653ca98e53f47894526a6d8c6850d415a4cd0b4aa642c6d8a993d2d2afa261da33c8999b34e2ca272c696957d1b054d4b1e26782a53d06f52cc33ad6f37c7985bce19932be60cdb06d87e99aa086d9e209f75d6942c768a589e8519234e50b0db296798314a599b53c4da3667a7e0b32da4f44894519a6189e96d31a514ed29e1ba3c4628459866782743a95215f374c31691ba5286e8b3314314599da0c5514ac8bd27a19d4f472abe5a428a595a73a654c1d8bd0b6a599e7583b49e94530c3c54f15333cdb0af94f28a3146d8e546c4f4b49d615327ab48f13062d23c54f16527aaf846d5f504df44c0d5abe60cad8d9c4eb48a18e524ab78cd94333e53d4537c37d3f42c4fca59e61223aca781d4eb226629431db1e23cc50cad9be85849489ade2b237ca197351450c59a7e2b27991b0f328aa587996a1e626c5982d99e75c0e19b5bca782ca729455bc286afb56858f31131b68d8678f33ade72bd2f)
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
(br 211
(br 67
(br 83
(k 9 21 0x15d1c628c26c45a365bc374b28d127636c2628593b34c36d4b0db2361420db314568b14c485827ca59da2fcc10a1226679221ba7e85894b1023c46e8bf3ad5f13b1b6384c98cf0fe5147e8788bf1ba75ade6f818ccfa96296a18a18a5941216d08a5a46b1858850ca367d1b05da9646cc68a18b19431c67591b176cfabe2c61434f54b0ed46c7f14b123161286a58bb0dd1625951b6dd4f0a29da344514dd14319e798e115f306584a58099431432c4a0a4658c24657c78a6a3141589b14c4345049b1c22caa18c53cc336788a11ba1e22c5430de599d626250c3147ad4b1ba2ca5845aa8609ea76a196157ceb2c63981e2374eb2c69e9230f32461cc4b0c51ba48d951fc0fe2d4ed0e60d26e89e9a33c660ceb1b68d81a4408b33b46089f17a13e648cd1a214b48c5993d06618aa089f3c448c398b3192514e12ed6f063ca0b4264c18a508c90c5374a31c6a581fc6e8490dd1a23c4eb58d5f37cff0b524a15d1da9188693d52c48d5f0b29ba334648e11da0dd1a23856552c18ab69951ba91a8627a514f10f11d6929fe0cd8de1daa595f3fd1b0519fe48cdb12309e96157c919fe8581fa2d4929d637476a4636c8d8930e65f84947e8bf1d652d630624ff52c859466fa7e1ba2c6768a08375411c23c46f1431c218aa28c4aea1bab2a9623652c384b696561498ae62fcff19e067abe6fa2613f1be5d55f0899be2ecbf2e6858164869da3544c5430811cc709e697933)
(k 9 20 0xaf8e52f22da44cdb1e28d84c55d24a5b49a9c642c16d2b27894b3cc3ccfd18a50caf86acbf2b252ca1a460a5306354788bb2c6374bf42d3f0dd2de50417e728bb1ba5bd5f1361ba0bf2844f8d113a1415d41425d4b54f45289f1a23881da5aa62674e51baaf82be9e9652f4928bc8a12fc9b0a59da54ca28e5314eb0f127e52cf32860cf0dd5156329e18a494b793f39479a1697852ccf17e5bc2046d8bf42c2a6bf8bf1252a6d898d46c2fcfd07e8ea5d428256d7f3145f9d61465bca2854d451220cf244a29da2be44c419b68d85289f2ba36d0b53c57cb78cf0e513e3f94505fabe2944d8c51a275867a260b29866e9250c5186294e513e85a5e306072a82528db42d3f37c51427a50cbd17e759330e32e63ac2ea4f45f9d646c9f84f97d0ae5d43225bcc0a6a495534cc97992af89785f9fa2629e8e313f28a4ccb7824d3f4eced0a994546cd295d33e5bc9f99e2de4cd0b066a7e2e4f3286a084fc9791b04f93b25e5e8c53aca29333242629e93f28a4947299e26a49453cbf12228ca29b678826a504bd0273155315f18aac8a08b0a763364f8a33b41825086697250cf334cef)
)
(br 181
(k 0 0 0x0)
(br 59
(br 83
(k 9 20 0x6d91325c458a58bf22675844ccf1b62166986d97e52c36ca58fa2163c5790cf0cf24413e2fc9116236d1b0492e28584f8b1a163047f0b8ac67eabe6f857c918f119e8594b2360f1246679d6062a828589f19e52c2f61ccb1a16af9be9f850c3ad633c46745051b28a6e8c905e8ed19a1e49f85131431428a6228a3349ea8613f2fe8693128a27e33cc516550cc907b2ca3c4588e32d438cb28ce93d17f0fe26c9f9b3435610d9a8230d1b3754b0669da36c6f83c8cd11b2c23f9ba1da3149114b1625d437c608dd1fcc90e31da3a66e858a365aabe2962b26e86e9e21411e203ea5afe4fca31bc16a3743c8c352c16aa58e10fe588186868e11dab097528d2311b14b2be46c3190b1e69887589a8f31ba18d4b2be8697e7f810c298b333c4f8a512e2c45f82ca7296f2da6295f17e37c789b607f1be3c47698918a50c9893f52c72c52d3f1bc384bf3fc09157c4b8cf37c26ca29b63851301aa334970529ba4f4df4c40a61ca6192525ccf06f8d54c4bf58c2c62fd410d0ac650d5f4fd0b0f117e25c549e697933)
(k 9 19 0x16a1fd315b4bc9d636c8981aa9897958d0b14515217e564898b28ed27a29e52c58cc4a82628648bd5b52f3ac2fc89a6a1e26d811e0b518a2f4c4afa789d558d2f24a64d0b1e667844d1b21608d96333d1309296f3950b4bc69abe38c0d51ba3f4bf42c5049194b13b2165f9833cc8da7e2ca4f4c69450628ed56c679d60ad9d636c67ac654d6d22605b5453749e82a4dd27a3954158d0b15303f8eb2a69794b33c9d87b1b660c898374488a3161324394a2913092679251b6b1a16a7844cc90a0aa6768cf29636c372276ad9652b2be81ba628ed3062cceb1632b68588597ea0824a628ed3accf94552d2f5bc27633ceb17936689afe27a3946d89e9225743b414a3147917e488db46c434768db21633d130cf2c624a3350b1ba46d8d0cf67c2a6b79faaf81fa1fa528cf504afa163b4a5a7e6f850c3c8db216b787990b1434f45185153f2e65d52f09790b19ea296f286a7a82282052975504ed13336cfd06fa7a1045e922af89793d2163945681d646c9f8ba9e97a334518929b6788514729e227653d5f11b1d628c7195f1e69897e15f0960bf57c93276768f334cef)
)
(br 51
(br 83
(br 135
(k 9 20 0x2467e8cf10b1fea29350ff0bd1faa0a7a1935d46296330648d4b0c49a5734d08fd0b318a33c72a962969e90b58419e5844da964f55906f9fe564b09b91651653fd63071ac6c780c6ae9613fc30c1fed093118d633666783f4b090d2eaa58b1a6a56523037d31246a0a16bf842c618ff342a09590b097f63cc1a96bd81651fa355d3216c7a8a34a6243c49a8e13fc30c6296333c7ec7f9833824c58f52d7314b27a19d52cac94128a7289e941296564f11c214b2c28981ca899410963197b78c5cdcb33c314688b093d374a08314668b158c4f9be282709fe0dd584a08f126a564aea46b7835437da158cb285fda15645846f8655611fad0aba0d52cabfa8a1a158cbd9452b2c783ac7eac62ca5bd450ff162ae9133153b0a0a16584a59594cc1e2668eb12507961458c9193133c33d6105d46a8fd48cdfb8637ed18aeac6bf8274c33954b0614708eb1be86a96898394fd1c250492a662c6266bf8e54d433c728764c2b8658d7f5642ba668bf96244d3b0bd014a389862f485aea1fce51a258442cfd03899d3f6ba89d3ac1e23447299e1cc7f9be3753d57c42c7e8b092521a708918cf354504494413ac1fcce94b2b2574e505289f1ca668759621fe394bf98352cc514b2365fc6a9232167885b49e8fd58c91abe2be28caca669f8e0828cb10f6504ff1aa18ac183fc4eb824f8b198127e7243e86a8b119a4fcc542c3f523091b02988bf86f9fa574a28e55e419a628ff13e2622c4899812ba52d5f59458428cfd2be5fc6853f4ed4f)
(k 8 18 0x46c46ce30ae94b1c27694526a494eb0eb2de798b092542c2be2be9189f0c50c5494cf3ac6d8af85fa463c4a1a162be8da7e11357c4b8dd0385131e234c6eabe4ec9f1132c44c458d5f1a24d4408a51c22be3c53f42c53c0912854157c1e4589e2374cf0f136cdf05a9da38453c9f96f14158cf1143374334514868a314558cb298a1be38cbd8eb5d40c2869d3030c6d94627e9eacaa18504b19465151b0e337cdd0758a34d4d98a299d27aa19e21625bc668b09635d4b285498a5aa962ba14b4fc4f4eb13d27e494f109e9d63b48d96a2f62d4759bab183747696a1da3f8a591b14b58ceb50c06ea7aa58fe3acc357c3426e8d10cf946244db1c22ec28626cbd1a2314eb13d1891b659458a362ed6f0eb1b6afae60730f6ba84d886afe5d4af9d614a27cbb0988eb5d4a30dd1425e46d8eb0e28d97e1da3345f8dd12519a28cf113f2da296a192557c2fe18451a96baa467f933)
)
(k 9 22 0x11b1d6af8a91c624a858a30db0f142c10c3994b3067991b1631c653ccf4fc52c58ca9852a2627c152508831e26795b13d24a2fd0b57ca287688d94521667a9e2be4fc698db3f41a23155f3acdf0728c519a09f5bcba93f28a4cc519da29e678669e6a08db0cd0519332f4669b61d64d49294518a28ccf3c41224cd5f2763ccd33bc5047585653313a0314df1cc9d9db2c628a2a4afa262cd6f27e0e64ec4ec2f9fa1467792614671aca2be1612bacf963366a585bd5d4ec58cc19332be9fb122be52c9f36c2b26e5832c63126957327626c60ca2a6619d4eca59410c1a96504a298a05e8562fc6694127aae86259d52c825653f42ba595452b25056d5bc1634f4ac94174c2c2704614d19313945cb8e13afb8c487dd9d6144c4dd4f40fd2b2585c32c6e388f4ec5c5415bc37c68ce515cbf86d9414cd5f30c2963069f95f0692e21caa29415bc262afa6621a224dd1c67e83f4aea7636624cb1a9638d350f1172629aa18f52c63d410df5140d558d7f4d463c8998a12344c61ade2261131d622d751c4548ba92558cb7827ae19e3346bfa961ca4f489a82af836ce318a12d3f33c0815145e98924ab19611f72ca71c599750e676c999633264949d8cd2c25056f02ba284c30e6e19db06faeab1a7a2ba58d3b266af93f42c2ca4ecd50a50963343545e96328d0b53d0f)
)
(br 43
(br 83
(k 9 24 0x33c6e91b0cf1c27588594b3f452c4584b96a0c51e64c54b0c52f2898b13ac282b09452365186e9b315d2c68593b1b61d66cc6da960dd3acc6abe6f8508eb10b1b66f88d8858db37c79a625f94353c998bd8cf30a3ac898b08df1233f4728c9acab18b1aba15f63c7295d2cab7858ce51d61d60e26ccb189d3945f4b09632bebf8ce946618186c28eb57c9f1c11461466056124a57458cae97133abfa460c337467407a62aca7285e9612ba9299ea5852c788e10ba96152ce50ceac26eabe60cb190b24a998918b18ad0bd1c658d5f18548c58d7f33c4fa6a17f4d44d8af97f1862be186bf8a66cce15641944941b317a1a575312afa62089b6668caeabe296bd97f1465cd9d02157b116ba82bab2aea604b0ac6868898afac672d6f0298691c444c4d992cd99e24cc183f44c4479ca3c46e8eb57c674d9b066185d417b33cf11be3f5634c4cea169e85fc2fe7e93d5f4b7a820bf96f27ae4a82b087eb3a0b1ac2299b30d237d5909e9fa64cb0aba9d8b7826a2da62aea5fd632dec782a56f16d18a44d832c6618bfa760df1c231472ac685a8a1d6302728b189306fa6217f4c4dd28c66a160c242c9f09a97d24ab196f131605230b0aba9da9e8785ecc52be05f89737c6a8e1504af8af8973c51316a02f5632b267a7a51430a678a918a7283d8b18af8634f4ac8b1a8a52c314a333cdf14516329644ccf09daca5b4869ba70a1e06498a5b51b36c18f53cdf21e5d4af89e86788117a36c6aa62b1a1612e6cc33d4f3cd2f)
(br 135
(k 9 22 0x649c31d62f45d8bf99e42c68ce985f1deb787590b18633c6f8988df1c6bf92558c4f4b08b2b3a1ca27a584eb07f1ca3545e8a925e478644b0bbe2f86a4ed96331e9eafeaf8918b29610a9674e526c6244795f07288e14647ac24c4b997f3146146057f31e30663d651db48cd98d9abe7ea960fd2e6604c4a9619d5fc6686184f0ba5fcc69894f55f0ceaca60cafadeae85bcdb17f2462c6aea9614b24c5fc4f99e48c6aabe42d351df3ee5fc1d6b196f4f430a5cc3557f52d3515d5b477ab215936c3f4dd4cc1234344345e8e54f46aac61faa585fd63266af8d995d31a61457cbf8c50d55b5631711fa354314eb1deb78628a91faa5aca18f57cf0897b060e52161c42758cae9337540cf33e3ad7526263499abe1754f46aac65bdb91a325e44ce799f0e319e3554b266cea8207587e8eb30c1b6628e544d652b2b793304bc419132a4409be3442945492536c6a86d85e4cf42c629ca25e30ceb58c574729351faa5a8a04f5611fae499d30c5e8d51b66045bcb092f1deac81ba3ad6f2feb296351430c17330c5e9b657c9e8a33f436c6a8ef216b0aba9d85949306f91b3129899330a28a3f45156d125565b90dd30a1cad797918935a5fcc1a62b29b619a27c1fa988bd18a6d9aa0999811b94c5832be7e8b2ac24950b16f2c649436c649312f2c0a461831935bcdb0ae9b65e8d54ed4f)
(k 8 22 0x5753d42c1869e867a96186479d60c533d131130a319a858898f652c9d84f9da28a274a59b61d6504bf945098979594b686e86d98aa2a362366a85954b2da5e56109185748f38d4b494cf53c0a93ac928491ca3f4c316f2c64ed0b057d3146c52d611422ba6bc5e8a149416f2c657ca5132858db37d4f2fc7986e9251da27c0628e51ecf1afa0f1a9ebe8a62de898b19461da315531450cc459253accf1aa0cf2da8d9b629650cf30678d50f128272ac685844c2a9ba2b646cb798a57c5bc7f02a54f10618a519d62828999e36c24a3946dac65bd0b37d2f2660f329e6482f4f136c2e6678db2763cd3d19a11b53cb997e13b19233c5f98321650c79ade2ea99a821e6324d3064a7a39462866d6f1922f4fd0cd4cc85abe0b9a7a53ca08b9a8a8d99f4bcef)
)
)
(br 35
(br 83
(br 151
(k 8 21 0xa299e2946313e32417d2ea6755f2b29e9450b318a12c3e85f0c50992764f4930de1ba2ea5953113a409452b26183c8cf27e528265d513a564bd1aa72807b74c9e863146678b158cc189f1666f85bd0d24a2b25b54504152c2944589f17a3946798a0e54fc678c32e6af9c2878a98bf9731926296d13f57cdb1632b2282594cda7e05fcc298aa295937470a1e14527ab199b3064fcdf1853ae5141c24586e8f143d7f2caa59fe0389ca192394c29b337d0f3420678db4c5730e5595631750e998337c788e158cb9a822deac8275312b29d878aa61733b45a8d51b63945ecac9852a678a8a8981be9eabe05e88533c6d8df3423453d1cab184f563072a82518b33069f943087a7e50c4b9730df1e23846d89f9ca5cd635150b1b318613c1da388e625cf3)
(br 135
(k 9 19 0x179860e2274708df3fc5985d5450eb4f4a08a293d1d607f18a758cd1ba618504a29e228a6e9667fade189282d099358c1e23ac3acc31825146e8fd4f4296564a28d22c43c4374c51fa1d6709861ed7f60c0ff1d6584b1afe6e54b17f2c2ac97348c85837e42cdf58cbc9812f65cc6a8d097b564246a0ac21614349e9852ca0e55845f8b11611fa9eaba1aa585590d2b063547ea8ab7a762b242d33052d9358c52ce31662c65fcbd97306e2c22b267d4b7ec3a677cb8ac607298a2844093118d4b78c16524af3a96354c4b6667833d612b20e52c2494cf58c2c2a5af603d9ca3c4c48d527a67ae64cc9308999e113346679c152c9993e2ca5fc12cbf962c183c4508df19a3147283f5311caa2ac65850b07e8d530aa592526a9183856328a5653b63c2f64d8e31d3346624bfac63ac18f266314fd58c27a2fd615ed0b1631aac1849478ac62c25fceb48c574bd96518f14b5ed610c52f68d9fe17f33a3ceb195d584a28668e11ca7ea769f827c6199a1c65cc99935564ba866c2ea49ae66cc495634f4ac9331f7266216b199b4fc30a5ec7598658cd9a76cf8374689310df17ac28ceac267879cdfb8658cd19335fc3542c62747930c0f4cf3942627f99f2c60ff38c9307136658c4e9869e8c793ea58a089f2760d5434b285a8bd0b53946f8788df3241c4bd9869e95907150491aea1d633c2ead0a7a48c3e9d32f2b091b44d5f)
(k 8 19 0xa33f457d610a333ca1a1652c57c494afa4627c24c5194107948cb18b1a4a679d617b286af8db3068d8ac88589f19ea094b04899e1fc6d8bd84c53b27eb1830471bae3986daa68584f8e30c533ceb11b0cf12e42c910cf26a314eb44d5f054c48864a266783c464a2668c6e93eafade6f8a596318637c4d49186f8ba90d28ab1886ac228a309650df33d4b0dd1be192ba8a193529678a7a0b31823c45e9433ac688e11be5885e44e9633ac3847897646cbf07f3262d49199ab78614d093124633c2c24f4ed13d384bb1beb7b1e27a5fc58c2629e9415bcbc84f4b2adea197f2c275850cb09d6398668bf33e4951b0eb18238c9197629630a28638d4b1769e8a59b63f838cd08db58cdf57c19aa08b091b16d302a1abe0f157cdb3062ba2863ac508911e22d53d0df33d4b12519a91a7e7f933)
)
)
(br 135
(k 9 26 0x68c42a5e4941866d9b30c498627ce30e9ac63bc9303bcbd4c50b163089a62e39df33c5d82f44f8c94c4eb19f3664bc898fb9e743438ceb176c2aea0eb30c30a8ac89986e38ef5bc3ac9e9892163f4624e51aa3bc2ea334d998638c89abe1fa8d8af8a521a37c858c519a16d2ea988b33c457c868cd18671857cc782733c918c33956350404f33e6ccc697f3129eabe15f19e9e97d246b7aba25e2c64bcf889f2deaf8ef5645fc1b66ad650db66d750c99b62be494bf99eb1867ade42d3526621a3f49e89eac61614f4b192f1de5fd5f30226a3bd5904f56f3f43949eac26cd5d4ec0df1bab68e51de3f48593531eb78c9a7613b5f46e9b30c51ba3ce5bcc18934bc314c31b6b685d53d24a36c09ce542c63cc193b1b69aac61a11921cc9eade36c9daba0cf1b69a8c325eaca8a1331de3949e84b136d599b3464bc4949e8dd1895b4b08b682a4db494e358c0f158c59b562ec999a3276bf89d9632b2c1a7e0fe68c63cd19c615f20c1b07309c199330274fd60c999590fd3123ad6f058da304c53d1cabe9a12b2b7b8e0e34f46d8eb23c3f8d0bbe2de77de70d09b3644b0b565fc3e238cdb1ba99abe6186d857cc19866f8eb0d593a728f60c49524d462ac61ec284c49a330c93133071cc119a3755f18a28cc327c57c126af84998a728eb4bc2b25746d9ca344718af9d69184d47b1250c53946898627c6e89a88136c0a91145989d36cfd2f46bc2f46e9424c45949e9610c3246bfabe16357cbfa6a0793943f8832fe6299e21a5fc30c598619227e86189131424d353554b)
(k 9 19 0x9d8db0f633c27658ca08dd2fc7894342c3561e26798326c3994b3cc8d83345f8f142c6d94b02fc9119a634c3192296678a59b62c63345f8db42c30c6790b44c4f46d8bf3f419e30d3d0cf1daa5862a260a930cbf3ad5f37c26c518be9ca1525646484f4394929752c652ca930d5b045ab67689b0494b6945274519863f8548d105d0ca5e817e428fe26ced0baabea985aa96314315450c528a504199ca14b624b6a4a679d62266d8504b6a7e52ca19e6175302678db27e102a296f16511e4f4928a327e728f342c2fcd786792219ea2828a6e99231452857cc318a2cced0c327a679d635e36c67a261ba4949e93f0729911b6b1a8a859be97868c68c9e93f36c24cbf57cb78f30585532829984f42faa62f42fd0b0f633d6f2fe4bc19238c4953357ccd89995f5053f67c5049a89119e23697b660bf1e6b792f0c197f2dea08768fd1b6afa7e0913c5934ec13e09eafa7a2fc2de3c4bfa7a2fc5199e24c282a295f4bceb15334cef)
)
)
(br 27
(br 83
(br 151
(k 8 14 0x17e46cb78ff16f17e1e64fcce8c5584a182fd0b06fa62898ff58c2c6a2965236a789f94f66d4108594127a50cc093f0a12fd6304c5635154f2a6788b78a083949742c7fac60db3144d8ff46d73058cb996528cdd26221a9f8679e60c193236ca337c1ba594514e51be62a36a58208cf932314264244c503a96524cc314a2f45150b2b2728d50342a294b2b2678548433247fac61ccdf17911e434628614b0b429d9411634fce104c4bc9ef42cb9a8a52c929593c50f)
(k 9 18 0x25d4b2de44c44ca30ed2c2494eb09b17e8d8a59430b9a9658c3ad233123347b02f4c5312a594330cb28aea160bb1ec5f97367c5043d91b0fe2ec1d6de9a130a0f322c6299e4c54b14b48c3848d8d092352ccd0c3116186398458c65f84c54b36d6f16317128a584ae8375435954b17914652c9891b2fd4f3fc69833c3d8cd2a4688db0b2b366cc478758f613538c6682646488f0fe549465bcff3061452de7f9b654d4b1792fc4ecd337c37c679632b22163ad9b02fcdf42c42c7599ea08ff0df1a33ac719830c48a91c250c86aca2ca2cab1a7a16158cc29831e2ae9fea587590b0929d626c6d8d52166786690d2ba494ff48d3f1612b2185574b09fe3423427f93158c30cb9961166342b199e1c71d63fc605632c2a597348c4f50b07f9232b2514858c558c66a76296998529590fd1aa684708648fd30d3b0e11d62c24f53b27c0c32fc3f87918a758cd0630e62cc294cd37c52c5f93d2da564a29ba1452946e9c27f856545059b7a4c54b2822c62b2598c33fccf0aeac23f43fcb08cf52c3f54148d6f09892321a4ec2827f8cf14542d3d14527a89ac61ca1aa77da12ea314ceac24cc3fcb2858513166b796309f1d6c18bf96148c99a9614b33cb68e10b799eb28678d22964f8709aa4cc9dab2c7838c59ac257463d63306306624859fe2c638cc187e96142c43450a465f87f89d97f574cd0b18eb33c27ab09fea585ec9b1aa2c270ab29f89d8fd1230509832169291b1fae08918ff4c46107eb0226a334a29fe2c62ec6693342c9dafe17f42ce553d0f)
)
(k 9 20 0xb688d9590ed24aa58bf3ac58c8d9c644c28d0b05494b13b1365f9e60dd1e63c4bf42c0e66da369f83345f9831e28594b0519132964f852828a5194a44c9f14526478a162825149a9da14144c7895929667828ca591333ce50cf11e6889294b36d4f37c2ca504788dd13d3b4eb1b61be8d87894b3cc514ad94f06e8ed1b32f4eb14f44c2a4f35043cd735b428a18958cba96f5042f54b3acb9853cb29592de6e94144c13e3946da9e6f98a0c513e6f85283156527a164729be3cd412e617317e2b47285a8bd1ca9eac67882e236cdd1aa2f433ce52da49563302a7a1650d2f085ac62fe718fd0728eb0b6a5e44d632764cc9fa1a0758a95b4718df58c9d8e53129e89f9fa2de1d64f47290b58c58d3f595412e60cf2161ca3152f1af3f56f16f4ec2da4d56f276bf93f072a5e36c1d6978931e236c314c35b46a86e8df1b6314478d524a64cba89f9ca858b698f2fe9aac6a285f93b1611e25b49eac60c95841a4584d68fe6d87e993514a083f485a76669750419fa58c6496d1894d467a7ab783349e98627e91afeae86789313e3744d98f25e2ba9186e858cae952729b619e1366d87f2f46a83946785e3ac5848f0e519e574c4afe628918e313e37c58cdb4d40dd27a3959d1835956f2fe24cc786193e2fe585233f54b0bd1352da5e4629aa0fd5bc998d5038ada12cbc8314bc838ada594fd60cb096f2c62266fb5614a4944956d2ba1ab66d450d596f3267eaca35461165165312b196107f5bce536c1aa4982b0fe4f832627d8336c5e8d54ec37c7189f0b895d2ca584309e12a44e8c19e13941ca5284e0c560c9f36c5f4b295d1ca494cd42d4f12f27e60ca786d9832461caa78354648cf1e291afe4ed355650f)
)
(br 19
(br 83
(br 151
(k 8 17 0x14552c4b8bf1732da58caf8bf1be324789b61633069f91b17604c5d54346e89d342514a32fea585d846dbf1852eca094b1e23fae62fcff06084b9ba2fc5142ca409be2f53158c504b69653360e558c1fd4357d3f42c2f66f8c197b0baa82af94f46c42c7084887296aaf8395312f2b982045e8e52a6989e2b1a2628a334ac94b0c51862be58d0b39442ca28cd2966a80e56850b58ca5858d3d2b24eca5abe6f80e54c43e8a15d55f27e5149294b18a564f10bb0820c319e4954b28a5b4b998a1ba33cb991357ce143c1e22d54f3663fc54c7f1c225cf3)
(br 135
(k 9 20 0x37445a8a2cc868a28cf4c44356126a1ca05ea62858fd5053d161564624b18e12b2494919611613147ea960b18acb3a5958330cc787b0c0aba5c4709612c67f858d4b48c48c70b662463f8a0a16bf819ec79d91e231ed0a825644f47f837cb09fe63d7f306a5af628a56449469ba65e4704c48709fe33c7ec7f9c1262c7a96b98db8fd1452b22656318a5753b1612b252d3309f10d1fa588eb07f9c62ea6cc584eb48c574b2ac6a582ea86a96898788dd13e38485a6618524a58ccf0cf1febfa6a0ce9bf5fd2330a6844fab20e227c688dd1fa37c2623acb113e05a8ad4c45085a8e5435752c23899e0bd382b1849b3e858cf868cc92ba374e32c6334ff4f44f4c49592c244d3b57c57cc998319e0d09fa5850b2be1e29185f58c48dc706299e17a57d233ac2be192b1a167bc759831cc28cca95d27a195334cf98327a9291b3fc2be594ae99a2bac18afab21c25fa769f8928cd28a6047e8c088b13e394c51452b227e30aae95913ec09421fa42c3f49f1ca6e4a2a6226a4cc8d93f2ba51472af20c53fc7298309899a60c5fa1627d650c1aca2c23f4c987e99aae95f4ed4f)
(k 8 18 0x11b21624a75879916cf83ac89871a363788b1132b22990b25c26a514f10bf50442c9d9a61b6a588996324a46c36c9d8631623843b44b8a133c859221311ba858fe3f427c5f8b110d18a25ccf3ad5f1631251fa3ad5f1b33061ed4b63c3143c4648dd57c5f83849f045abe25ccf17e7583743055f58ccfa16bf9be21a33c0971467e9612fc7894342c57c4942095f48c3b49f05916a2c69299e75838ccf3068d85f8afa1646cdf4fc50436e31486aca21ac295d236a58a186f0a1a96c1b362c652cae92548c0e6928a1a362f63ac6114b2c62c26153f4f41d69f92523667abe29614b27e48d4323651852c8da7e67a9e2461621c245a962d43c48597618a8d8a59fb14b2c6296a18de2868d85197623c26ca18bf22d9f5fc4d43f81fca1192374a31c636e324588cd1b6af9be7f933)
)
)
(br 135
(k 9 23 0x2fe4bc91ac64fc514bca9e1260b1a7a52d7f33c19e24ce51e26a89d94f36c25e27cc90a78e31be5089f2766d8cf1fd5f06191311e3ac0feae95f14abfa965149993b13b4fc36c3953b28248c6aa9e62889837c3f8e358c9983f83fa4aa783465297f4c438d8557cdb0af9b64f853cdb14f2f453cd548c06dac6bf9be9d8bf85aac63544f8eb33d3503821bc932466d86d86f38c1832fe38d652da574db6cc36c7f0e59a31c648cdb0d51b65fccd57d4f01b953d832663069f97a2ccdb1cc2be2ecb9aba4fd3b0aea964ecc33f425e4946f8b09ba27e6d8bd1793956312f17e36caeae61731cc1cc8f0b1a7a23c97a76af827eb286d8bd5b44c58d30217a36c5faba4ccfd2c62c6b085f9631c639466a4a1b936cb08f166c6acb192557d4f42c4ec4793117e2fe1cc16d2ca495a5125514c69812bac18ac9614cce5899b6626627da30565b92fac19cb1336cd9f09295d1c6c19a366c06a608c506913e51b26a7830a4c5332baa793d57c515731930c51cc53c3986924c4f87f4ecdb0cf93b57c9f85858527e4c54f42cef)
(k 8 17 0x6d84796342c33c6d98d46c7e8629d61d644cc193b1632ba3350b0c52966d83ad5f18a4d4d98df06296d28a4d4eb1be5181bd1b36c52ca293544c394ae96124a5150b33d4f1252c235e4c54b07189b4c51b10b2fe264768af9b630cdf2fc998394e793b3065f85f8f12868586d8bf2961cc9d9e619e26d1b06695f17e36c78a166fa7e14658c5f96d020c4999eaf854ca594524a20ccf26c394a09452962f4c53ac0ed26ccf1a11b6a286051b31513078a7e52cf32861ba36cca98127e0dd1b6355635146bc9293f39479a1614546c3750b0928e51b63b56316d0cf50478a8a52d4f07b2260f68595f1165f9be97826637c9f9b67e8eb25e0ae93f28a9e99228c3ac9f99e24a514db3c4514af8eb266b987695f0b29734bd4515f5d47e95d26616d1e642d3f2665d4cd075aba9ea820fe20c4d8264a10912b638cbf9e21c6afa7e1c6758df2fc09f3355f276324378f334cef)
)
)
(br 11
(br 83
(br 151
(k 8 17 0x9b5f42492e06e8de1312a48130c57cbd31e564528d50c514b28a6e8564434a2b42315634fc314cf3840ba98513a2f464a621f55f2b29e9453c50f13f05494318a2ccb28599434f47310f1432c69f94b1fcdd17317e52ced0515632c28785d98a52ce13fc28a87857c9d8b9a8a878c08c7aca5153f1767289f8729411655150f17e70819e98ac62eca193f0bf3de5cd4517d53cf142c0dd25d630728f146c7f15f2369f8a28ff52c2367893f1fe489b619e2d4f3)
(k 9 22 0x8992e0174970de6293126caf9d62965189881a4530c652cc546c0eb2266291b2624d8635bc3949191b1e22164ec75a6212313e75a1a1c610d2fc1916250d2ba9185fa4a46ceb17b42ccf4fc46c51448c5aac666c7f13d26248c50ca08f124627a58d4b0f1246588ae86f0b24c4bf3ac286504acae62fca5a361923c46694b10d2fc50476a465dade2b25ecb19410594a3314c497b16a21a2ca6245a9834f4e0a862de8da961612968695d24a91a7e0c22f64f53f0d112317a2a56f13f38ceb14307b1251c66153f1d69e91b1fd5f3fc998d30cf0e11ca3f5611454c49a8a0a7a5646cc3d8e31fea58a59612b23fd7314b5ec1ec9f3060beac24946798552c9a97348c1fa2a53142c9980e15050d1fab09454ec44c314989130a6b1889966059b3612cf187b2c6758dd1c27f83489f2f6c1833d4b2ba5649aa460d5394ca93d0e53f53b5bc5b4186c2830cc5262678cd12570419a619caa58394baa1a5051316216130c61541216998b18e54d4434758e519eac811e1fce524ac287296133c3e84089f0c13f4c48618fd0fe2f4e51fe9881ca30c4f8bd19a9887d5d4f11753ac6ea7a2266149183753d1c22c4fd4ed5f15d072abe668b1a7a2fc58d4b2f6052d81624a08d52165e4b8ac62162966793d266bd8a5923266afac22463158303955f13e18a4da162c6918668e54ecfd18346d3f04793b1fae08308f11d69887591331436e4cc719fa4ec7f91b0fd64ca30afa16354e553d0f)
)
(br 135
(k 9 20 0x24617a494af8c533c66ca08a7823daf0a9674a542c44c44daf1352fccf04f5752366055f2c65649d94529660cc33940b2a5e584ae94f19a728b342c629aa16611e3124097a294488c50b188523c2a53118a2c25142ea6055f28a585916743d0c52be2889d93d3c227e52d2f28a5646505d49f97a46d3d2762be9a94f28a28a53d250598c31829e9253346a9e26d819ea594f0db4f4a29ca3246a8c316316652c6296d2b257d2f1af13f43433d5f18642c53cc510b0fe1bcb3584dd0628b342c378b793e52c4cd5f027a4d8b3574b08d284dacaa5ade6cc63d3b27e1813662c25286cc432fd830de07a2fd6f53c1cc9f93b27aaf9b614b2664ecdb30c30c858890a50ea274488691126d9aa14a33a354c184fcdb2ea4f50b1a418a2ccdb1aaa2853cb79b629e3787b1fc42cc3394fd0c92be0f64ec979760f63f8af93e1452965f95f33c33ce9973306619d618f2260bab362f8d58eb2ba4786d8c324ab1a7aaf95926608f21a58485ac69f866c64b8e07f30c6d91e63cc98549610de33c9aac6a5858d3f60c334648928fd1b364c8f0a9085abe574fd4c54f38c062a662f2718a353c57c99b666d84f55f29e4fd0b10b4ecef)
(k 8 15 0x574504c52f20eb4c42f272aca514b686d8ac8a622cc546c6a90b04d9d642c514db0db315250c7a9e60caf93b13d0e32625046e97e3c50b2861362b25049198307352cbf3cc19ea789b46d3f0758db58cb78af96f44c7995327e1e6a585046d90b58c394548c55143cd4b6bc2ca22c92ac618aa294b53c0f62b6116679252a4eb0f128a6d8a097336652cf30e51d627e52cf31fc163514bc8593c50b2fd2f09289993f3f4db0eb4f497872857d3d2161d646d2f3245185649eaa638c5199e17a5145189299a6d9e2075ade4cc7d0eb50c5152f5cc1da9f8b9a8a2ea3cc8599a0b799275867a364bd3d13f28d4103f53f57cb694f1e21c619e758a31e65bd312fc0c527d5f2763cc649a6778b3)
)
)
(br 75
(br 135
(br 167
(k 8 18 0x1fa494792ca44ca08b08fd4ec3f45ea460fd19a374728688e2548a3072b5e284989452946244e9632be4c4bc97a18910c3946e9c65f81e8728e23781de928e52f45f8a36b410a7e8cd1ca614624312d99cad783bd1b4c41fc528c13145bc5197f1de38c3315d296afaca091ade57cb296d3f4b092516d24a2142f44eade0c117e9a95d30a29589704bf8f630644c275330fe1ba3143f9461fa3093e6d8ac8cd09d17a1bcaf85e98a6d8af93e3660dcb669aaf230a5753118a9193b3540b7b56574b29b63344cc0db2fc398a32821f93360e030d7a8a6043495d266f09fa2f26bc47ac219a928b08e51aa1c648d2558c574b192557d0b)
(br 165
(k 8 18 0x19227c9f8d12463ad0d0ae96527a6189313e6e8cf07185f304688dd36c132344c316a728ae85aa1a6a816a619231b627c679c617a33ceb1fc1a15bc36c8f2feaf8a70459ba67813133aaf98617a624db28ab783299e7283447299e324eb26c27e615652ba4949e866c49981434478db19eb08c095d5fc6bc684a126212f394b18c11a2494db24616a618c789d2c65eb12548518b919e29c13a618cf5fc14e28cc314148c498cf3ac1262464c87530c5bcce94536c679ca62857c2c66f8f66d83ac4db1e2caaf97f33c91837cb797f13a1522cce516f2f4db126348678db27c2feb18c53666aa6a1852fe27ca29b648ca08b094133a5c44e9a109eb3a5956f045afe246cf86042deceb0ae38a72095fdc31853c6cd86756f68d5f30cd98ae8b2ade4fc4986d99b0f619d0b7b3a5fc4ea62685c304ea62d1986af9b31cc2fe171674b2ade63c5fd332ba6d92326cfd)
(k 9 24 0xc29b657c3bc306b786756f5ccc99b628cfd1a519d2ca66cd486db12b789886758570c4783c52f1de495730c299d2e69792568c1654c423d854bd130b79a330c678869893623aa82441a6272c30c3f90b0c325e42ca70be3bda170c17a50868ccdb3a0cd1e21c4c319242d734c473176101b8e23c779b14c4e5b561762e42d4c313e2945e82f4d0a622845299237ceb5d40b9176d999b3563ad751a15b58d0324fd1a9495850c3346664b9afe1bac4aba3ae0ad6457d0f15ccc696d0b9a1a0cc95d42c97c0630d31097a1ae58619d6ba86844c5e733c12f2e4c36ac684e35fc92ac6afa7a21a5bc6e87d04f8ca8e536c48c6e99a19e9e9715bd5d58457458c694dd17f2bad09854f457cb789299e27c9d9754d416537c7592f5bd6d0bfa7677ab24cc33c7593d3123f4858c787f3946a8ef0649a103c99d17a9eaea2de669860813326153133a13c669c61be1c51357c44d1b15f24664cc1aba042c6aac257dc91834bd6f4ec57c528c321a37c4bcc5216334434858cd38c2ea988b33c4314d512f12f42c6a9cab19335042164d49e8dc9915b436c619fa3bd6f0d78eb5bc36d7f3269d8be97117344c6d9790db3c2d986283d8cf2ca6e9831263c460c6898636c6aada1754f46f9250d524a6d8258930e6494a908f2f272a162e65e45946aafe9aac60d50b999336cfd24a4f56f1a127a9daba0e519ebf8ef25eaca8a10b26648cbc84b31ed581ccbcbae4ec97b4666c2ba595251ba4f43556d2c213d57c434b6ac271ac61630f64cccd9b60c5584cf1aa1e29793b5fc48c4f94130242c3f4bf95d4ec48c5152f2feb195960d3f)
)
)
(br 119
(k 8 17 0x4fc5d8df38cb98eb13d0a999e3cc858db266b7862836d6f1266048d86da7e5d45ccbf3f41fa4942a660b5a0fa4f9b69990b25eaf99216f4f45f84fcba93357c1bc49a7628a978a992f29e4f9da25e6cc9984994f25e4ed8f04bca19d69e8fd324bd0b79ca3249ea162364bca28a9a9e67c24c71a7e2a6b799e0c199a9f9e6a087284bd2518a18a2f5350c51d6a293332426a5e85199a514db05bd350ca23d3d11b176514519ca49425e5198a679e20bf15aaf82fd5f2fa4f93b09f3cc28c3797a324d3)
(k 9 20 0x15d2da08f1423154b1e29295f3ac0e30863f97e35e4c54b18a5651b09898d146514b68c50968d9b614535e5e462a368987196122628d0b10b19e36ca291b1311453c42b4d358c42c594a299e4ed4115b1b6a584f46db3e1cc69892ac60ed21a6789f1860a594a374ad87f30cbf3ac30c678eb14e3125943b4eb58d1317514f3622da5956324a4898d0dd3ad1b57c52c296758a333c9d8db08113e2fc668db2be5d50b63c322564a593533cc18db276061aba2b236cd89da4898d038d630669e86185352c38c3f93b2fceb0cf0c53ad1357d7f0c329e29e5f9451ca36c13118242cbf1daaf8b194f3c46994544c57c4f9130de27a52c15229d5f44ccf17e01b0fe5f8c530ceb1531b624a3acc6abe8dade6f823c50a9e57c9d84947f33c0529b6919fa354a29411ba33c728f12868584d8b6a46504a581f73c5ab26c9d8730bf93e1cd4b2fcf30cf2821ccaf89b46c57c678678c90c52764f8810dd2fc6695f1b63c50b37d3f03b47f18a6189f14a122678c90cf186a28b68ada9e3142969296d1da51457c729b327a16d2be9e9452966183309eabe52d5313d28a5b4a5946bf8619530762965191e678a08f11ba19d0dd33a54a82b6870c98a7a5048d94b19e1fc33d6357c4d97e75876829e3f98d28ab293d1da6e8bf0b9946b68c91e20dd594b6abe6d837c57c628a9025abe24c54a7a564594bea9e142a999e1e26dac616a3ac58cb9965504b09590f154d750eb1e20539be33c5a8679d6afa7a5846f5590df4ed6f027cc53745486f8c316d3b5411e2a2a2650c33c3743144792533ca1ac65bc0549064ec61a8a294628e558cb782a462ac65bc17176c4f96f18a6eaca3349e8e55041ba3956327eaf9be05e8495d4c6a62284a198127e04c450afa6e8c515a35472ac6a29e2858584ed1e250c2b278a7e29cb994b3cd2f)
)
)
(br 235
(br 151
(k 7 18 0x1fe28d4b2362ec8586791b17658c8589e1853fc67852c459fe36d1b1852963c4bb5bc10b4c46eac646cb783f1b62a633c5984f0bea583183197b1cca9abe6f8b18a296552cac82caaf8990be96f57cbd94b33ca29521ba33c9d945314528bd15f2765150b394434859aa0989b958c58d4b2de28251458d4b17ccf1633fc4f8179262a293d18c18a3954528c3947358d0b37c16311e262ce8a157d3d18f514a59593c430a5954b2820dd315453850f)
(k 9 22 0xbf98f67c3ad6f0bd9cb2a6384758c91faaf85ec898eb57ccd99e2366d93b03c46e89636d632ba1a158cd333613124458cfd57d0b37c19eb186f0e642ccd85eca1a9659485afe2ca4d4bdabe1730a622d7f2be8d8919652165d8bd86ea8a2d450c14b1e65a8dd17e218de03c9e22d46e8de59810c92a461bc7993621a122166428de2987982609a962918bf22ceb01f0be17a1792c4b296a2be5f8dd3acb18e616a5749e98d1222e6564588bf3ac52c5f99b22d1b13d0eb132385411451d6b289f2ed6f1412361e210c14c54893086b189daf229650cb69612ba58c678e328c60caf8e32de27cbb1bc478af99b22d9f05198a4c438cb1afe5bc3743ad6357c38ca7b366f9fe4cc5846f9650628e342c6199316648c709fa366584e5086ac6584b8ade2ca30a30a594dd15f37c594a319e0e11aace8cf39561262262175434c4ac65857f52c724c49830cd03fde75fd4b57cb196f5742965f4608dd57c37561216495330bd15d2be35458ccf5fcb289f4d4764c2824666cff5fc6789f4d42be869361aa709650c992343459ac2ac85882f4bdac61cb5bd5916133e58d4b02f94b0c62a4e3063d31342ba92558c89abe2decd99e2de1d638c89abe4f98301312a45f19ea58430e6334788869ca37475abe2de2de7eb06618b283449a8cf952718c331a186aeabe159312c189b2be64d6f0a91654d41eac67f8bd85d4788b29be2f53158d0b4f459474c192988dd15264472a1660c314ff58c99826d5d31e1653fc619c7136b19335fc1eb60cff1252ea618489fa34d6f51468cd98b2ac65bc5941855f1ca4999b05eaca4c58319f3365bc9f1412da1fa60c51a8a0bfa62b19455950b1b317918a7e92548d4f16328a0cd27a6e81053d394fd1d60c668cd997b29e58c8595f15f2c65eca29fa6f8c7b260599231ba5750d7243a667cc2adece861963305614ed0f)
)
(br 219
(k 9 24 0xf8a30a346cb78a595f24675857d2311b36c85858cd18afb3624a57d233ac8599e9f9730bf19d52c1ed732161612867591b176af8e08a2891372bf89a9652ba51448c36c6e8b152c45afe5183065187b29e5954b1cc5941a97b57c03630c6dafe16aafa360e148c608608bd166769760f8c292312366ca18bd89162450cb12ca0a63742c429648cc1ac65e4598de1a94342c9252fc2fe0fd4b14c3c4768dd1a22f4bc8b317c4309193a0985f916758768e11ba5942fc2d45e86f52c6e9d6654b18e627a50caf94b46c3ac52c57d3d1e2c4875aca5dade29636c6685bd312ca2c45d86e9d69e8788bb654a78b09463f8b18494dd96f30a9e838c8b2366785b4c2a7a6dabe19d30646d652ba1635bd6152c146b092548d3f3fc698c1810b312ba9c6cf8cf98f6ecb7833d7544d5f03ac61b5231e68db35d4354ce97337ab086ccd19891d667d5f3365cd5d18f0eb57d6552c57c1043424296f57d4b0bfa969a8d356418557d614cc1d6b797f0929835bc708dd3fc498ce96d2ca564c3216a2868c99abe5fc57c92a4660c85873054925216c19fe9f8b295f1d509eadeae872abe7e8ae93d58428cae93d3ad3b047a4a5147e89a98127659499afe27642ca309d9aa2be859caa7a1e27a3fc858b12260fe6d89d8cf0fe54c7e992027a629e8cf19a6e80c52f6c1ade7f87587b3841467fa9e1c2af8a794542c0f6718a29a35bccf43c2be4fd0b21e5f8a994f34cdf)
(br 267
(k 9 21 0x5747183c4bf18f2c6a59233ac5183acb09592f6a58a5a8627ab184f428a4f4b12c67889e9ba0e2274b1a961361bcbc8c32c62823997e13614b1eced18212c52c628a62964ec5f8de919d61e21d6a58a0a46192494e12ec30a4c54b17529691916b7828279b360b117e7588b48ca594553c18526236d735bc918fe7f85959b0f636c1d6b18e32de7f84c50b0c636cbc97e216374d337c9987e8b797f1d92ca7f9831861fa3750b58c1fe5e56f17318319e58cb9ade9eaba5843849e98518648d590d19e328a6789e97f17a858ff10b72c3547e9b948c48c34648d63306c795d2ca1faa2adea08988b18b09633fc7b08996318c1652de58c5f18cff78c33c37b660e3166bf93166c5d4584b193133c930b7b125943acb1262c1868c44cd18c128ac799e4f8b29590fd18a3123847eafec183c49b3fcc31612de7043847e95d5fc5849a959304d9a46a586f834c85b92304ceac20918eb504bcac6574b08cd22662a7610b31e24d312c2565330c917a0eb1922f5832de58cc5132266574b1837ca33065fc7fa62858c096f27c3f4c0a461231a644c72ade9da9e878b18e33060e31fe42d3d1620ff60c2945889f1ca6698a5650f10b2fc26c3ac6f91b31415210d594a3314ff52c5742c5251aa3b4282c194b2b25746798a918e18c196329e5650f2962fc8589295d48cf10df0ff1faa592336c99a7e1e216329ee196f3fc898f304c563504b09591412b278831298ac6a78b1a7e5f8b199f2625bc58ca9a36b9853cc50ed28a6f830a4c50d1633744e94528c61498afe7f8f352c2caa28b196552c4fc2444c8cf17a629ca3540c54c5632c2132a59be1ba58c58c4589f1ca9f8cf384ac8b190b10b394688d55d472c9f9912f2564f143d2f)
(br 151
(k 8 21 0xc507914a33c328dd57c4c54b28a618869aa56428a314af94b374a08af99e17f58d3f384098aea4fc5d56357caca7a514f1070ac62ccdf43ca984fd5f07f314db0694c53746f8b693f5644fd430166628e143cacb4234243d4109ea1e9f9430664ed21ed0ae6b185950f0c158c8d97e30a594988b2a7ea59fe087ac60df16a9eabe4eca9a6221e598878bf2821be46d5f2a667a2627a06fa629eac6165282395634fc5cc2fa3950f282262b9ac6a294342c4c4f3)
(k 9 29 0x36c2fc58ca98f68581b6b19228983b49f17e75857c799755bc52c9298f0378b294b246a1852d4357c5f8862865980863d8b107c7993603e14b50d630ec3745f93e14b1e4588ac94b48c50cc31661f8204314f11da3c8a116a2fc130c315f5e4b185609eabe0f6919622fc4f89627a2c49194b15f2fe26ccaaea2982c52317e45ade758ba8af85e86f52c1bcbf1ba759631cc17351466852ced1d657d755bcbb06f0a0aba56462943296b787597f57d1b0b695d2c6379462c6564a29433762e66d850ceb23636d5f2460ba95d4c475a7aa58a31fc1ecb7803e7587f58d5f37cff01e60ac48c8b1c4bc9d6b785bc4583e8d8a30718a5a263246eabe6f99e1893fc8585eccf83c46496a37c4f8cd17a0f63ac6187f39531058c6fa6a57472a623e8788bd1be334a116f2ba334324df0c32ca72a1aba8b984f2c68ad7f0e51be3246e9fa1421f52557c0712c6758e305d56518c3d9be46cff1aa1be67cd997303d8c6146379fe18957cb9a260e24946f9d6678262ba9713b2af8b9aca6182f44d57f5d41d6bfaba91a962de2be58d2523613638435467a6a12357cc99bd136384bd97f614b9a96ac8bf98f4cc3f4b882cd754f45d58510d13d0c3246b1ade5ed6d2ba04f2265b55f30a5bca5aca0615754f47eabe1aa1a638d5f5745756d266cea821251be28cba8c52961d69a8e13fc63c2da619135bccf0ba8c61ec99a16a2858c1fe38485ac668cafafe6f8a09451450c328a72a7a7ea768783fcacac65ec2fcb1858d3d3f42ba4f49d97b70472a4a46c5653313d2caa18cf57c376b187e8cd57c42c37b06a08c291b1d623613d595433fc1467f99f24a3accf2fe1433fcdb52c302ae867abe2be58cb8a9650c5755948d3f)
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
(br 135
(br 167
(k 7 12 0x2f62f6dc99b05e93515a1f5b957c17a2b5b919a574a29fe2ba918574fd19a1566a8eb1ca9d89294516552c3845499a2468998a11357cd09591ca2da24642d351fe515b907fb26b2af21fa514ae96517f37c1fadfb263fc2f664c9346d31)
(k 9 21 0x1c234c68491abe0afb3e19a5bcc358457caca7231e246ac96933e0e119e35472ab219e9c96157d2507f1c63acb79612b205e8c318aaf9d635472a1aba82cceb1ca13919ec79c224a5485849c9ba354708679d63944956957d6504957b346ce98918346c624c29595fc3559f2c25cd5d1b92ca0e510261838cd1b3acfabe66c0ba728649bad98d9a46306c79faa5819230c6a8e557d750728dc9862f55f246374fd07e8bca365fd5f2faaea621d6394b789198310d1922f44eb1e18619e9c97319d5fcbcadeac96d1231d61131fe718568bd33c5d4929ca1621cc7f8c3262bfa96af817a679993361febf98338e5cd4b0eb5bd5d4d42b258461467559262186cf91357c1ca67d25272d9a96226c790b4cc1621ece31be3744d42943acd117a334788989ba34a1c4932e6af83446eae657cc1ade7f8c494b00d22c59f2b259454a1a0c94346e9420f15d53138cb983d99d0d237c588a90a95851357c0faaca24c3daea494b991357cb7a6a678c18398bb2e67f9db0bb67c698204e31a234c7295e85a7a1fa3ac435612fe0bd965434d293d5841d637d3519a2cc34caf8b51ba868d54e44f4afad2ac84f451913306c499317d4e4384385391d6394c9ae610d48c668ff27a325615753b0b483e89d179384b486e93d5947eb1ea58315652d23f4aea7616635461857475a6a2a46e88998a594b6a722da9285696d5d43847286f93d4ecc79fab7a8a2b25a491807f99ab2b3a67c6297917e4f5610bf3924f4d0aba03dbc6dfa96b9818dc32ca74c2f24c54b376162cf8b09d64eda31a32765a4c08cd2b291846d9f5cc2ad3357c3047586087095f3ad231563725cc374575255948d81a4a36241c2928f118a46cb13fc156df8ff28a5653b60c3069e8e11bf060c732bc9dabe514fd42c63c3d8eb18f4ec4ecaea16173296c79cb18a42ccf8a28e54eccf5fd3f)
)
(br 127
(br 167
(k 7 16 0x2fa2beb483c4b51392f56d15a334ae8409da0a163cbe90b51448c4d46e8bd2c2a58cd14b1e637c558dd36cc505e84396f2b25fc6d8a3374344cd5943c45a55f2cab68a599b2be48d350c48815b4ed1695154302f4c79652baa5862abe9a85f863d4b322c487b302768cd5e40bf375650dd32652d5d16551457cae8bf3b531)
(br 159
(k 8 16 0x39e60ca294b3845cd431832e650c92abe0c51526e8af8cd1c691828d432da648315432da57c668e31be608708df2ac2de6e8b5514054b623ad43262284678c699d322b49ba1ba918d2b28b28b2834a7a2d20ccdb1466e86f9562964952316a3c5890eb0e31be5cc769922b257cc49e248c38c5a9731be3b4494f1334614628508b53ac7895d15d3b54b14b36c7b0ab1e2294648b506f98a2a43f8e14943ac2ac758c52d450d4b1928685b4569e2a29620b4956594cda860b19834f54357c3c4b2a7248d0b)
(k 9 20 0x16535aa285ed6909eab231a67464aca4d48583c4eb60d731a132216528ab49be55a862729181593ac51a866e86e95648d3b1432ba4d44d5892fa2b24d45745293567427ab190d2b2dcb7e1734d4c49c716228a28ab498950d8352c5942ec6f0872862bc1311d6b2a86514acae66e8b29891625a858939183514a19e211b1bc2c25cc8d8de6e84e479ab260cc091b2e678b362e6314286788408b3374df2ac5640c630ca1514989352fc0e1564589894ec0793ac6eacaa1a4626a4f45ecb4aca21a4d44d4bd9432e66198914314318aa290d156b2b0621a306675351892863cd6548c4d46e4d19832eaa293166d4b5bc0b6a7a79989186b793127228a5bccd8ab4ec2acb98b98f15bd4314517d17b60ccdadea5b3e1761752c6b79e23742deb48f12ac5bcb18c9156a199b0acae65a4b09632fc16119a438b15bd2318537e21a315632e62863acbe945145564b10c55a43856131228a0f62b2768db1ba3b9c10768ad3cc9196333c58cde9432629e9695bd4b63c1c237cb29755bc59563087162374eb2360d09be3856f2c646d251890ee7686199b2862f20dd1dc67ac2625652361d636d752ba186624ae9daa585a433abaa961e4648bf19e3746d8df4348d8ed2ba9883b42f4768eb15e679c10b1186bfa969a8ae8ed26a30cb288696213521a494cf0fe17e434509d6375a10b2a9626a564ae9d691a720ad16a3146e90d1ec4950b0eb1be588bd8bb2c637ccd1b69d8a19831751431c65799f0589656cc718ab1da5a8528cf2623b49116519f38c588fea5898976286684c28bb58c334868648dd2623f89137c1625e8ed0d99a23b45496a1621430865897a274769e203facaa18b2a626e83850d33a5cc989632fceb4f55f)
)
)
(k 9 18 0x2962840ad2522648c4d4f30a29526051b0bfac685848c49a962c43369ca2631e324296788eb22cf315912e858519b66282967998131e4e44e55f4d452cdc91b514ae857d1b1d65b45eacabc85947694546c594f34c42d2c49432a624a54d9f0788dd33c698ab64c03f6e4cd8cf42c9d8d35ec33e6d99d19e4ecb082447e8c54ec4f5310d19134f4acb3a19f352ce9535d4a193942c3b458833d395ed1b054ced33c709d6af81822ad6928a2f29c94342c2c69e892a763f45659d0d32a6ba94315331218939486ad28993957c29e768e117e75b1e14357c334374729c91223f458cddaf6af89a8a32fd0b0a994f3b4708bf3ad7f0bf1a633c54cc499d276276b08cf57c57c57c5f8d32451b0ed1c22fceb5bcdf0fd14253cd199d21a13b57ccf0b4857abe674fd0afac628c78a720bf246518519234e4cf2868587e86e4868a12146e8a538457ced0af8b12d40cccd97e18a788314afa1a4e5230708c51a43da4a67848d591629d9d60eb57c5487595f1aa38ccf46c3c466c312c78b197f31e55850d8366c38cbf5a437458d4307330658cfd13d17e48abe858eb37d3f)
)
)
)
)
)
)
)
)
)
),
(br 162
(br 163
(br 126
(k 7 13 0x1a333a3ac27e30d8b0798c362d6f3061af24a674f71debb9713ec16f3ecf766c1b65dc6e9ee37d7d0f70df16239430cfb1772ba64b3a16b4f4d6993306b981d65c4df324116c196f27e7d860cc93bd7f5a41be1ba37d7d3dcb893f0cf9be1a61aa6b4f35ec3ccd98a31c6c783cc699eebb81c660cfb37d7f5a42d25c4f75cd6701a6c3b7e78c6aad266c64c9fae63755b)
(br 146
(k 8 18 0x17b27e36c13d2f65f48d16e30d593ac64cb78b13bc1de3dc9e87995b1ee734bd95aac96b2ce5c433c7b8971e62cc2d45ccc53ac2cc3acc50eb3946857b35265d5d2d60f733c59ace336adafa698d08cf96f6743ce699ab1ee5dccbafa2fa5bd71066cc52eed29b33c636667d8331617719e2de5c4c39a66a8ef05097d2b4e13dc30c6a9b6306cb8b78e11ca9e8699cf32e6cd675740d52eec597d32e59d5d2f2b5833c60ade28c1aa38ccf1666f833cd51b63bc5281becd9a65cce13dc0c534abe9835bccc85fd6f34ad58b7a7a1caae9d6ac9f617b2ee65d7d17d5c45dc1a6568c51ded08568c52f2da862d7b1de314cb9676b45e5a503cc67ace1de784e0af2628ad5f43dcd09f16a41be0d32f6ea993376bc99761c60cc58ad5f5715743ac698a90d9aba5f57956cf1)
(k 9 23 0xc50728beb0636c5f98ab48dd17b186b79710b49910c53ad7b0eb384beab22deb38c8830c7197eb49de1c61ba38d9f30e5bcfb17316a1de2de4fc5897d36cc527a07fb0eae8bd8c95a4be9771866e87796f27e5dced05e49e97f5a44f47b98b1f6c3b7e30ee887d5692b6619beb5869419d37ce15a4385ab30e2dc5cc61ade7d81c3374ca9af62cbd8bb9a52cecc8f12e2ae979034af25c45fd9d113374ad95d5a45a4ce9791dab9ad664cd513f2ce15b34cbf9930d59af34d6f5f459c5dcadafab597119d16a3b40c95bcc517d16a5ecd68d564d7316f5fd590ff2fac38234bbb26ae8124ae86559d234bf0b5aba7085dcd697f15a398ae8d28b3354778cf2bc574575a528c2fe33dad1b67582fa3846d8b359c1c24682699f2b4beafe2fa59d5b2fc6b4648db61cdf0bb8d5675cf0c397d56c399772de366b383bc6495a5f57f6ec36e694b7b3a5f4ae86a9b644d6b0569625dc6a8df64cc512e06d0bf2546db3a2f2ae819ee99bd5e4ac97306f8a730467ace628bc8f75acd30344c52b44e96a366694384b318259d3d5a42ce7687b9aa19519361d5d0c39be22c6895a2f65fd7d31459c30c58913314a906ccbf3b417b2fcb3b3e628564cf64cd30be9bf35a35567193575353c41666f8b497734c678688e11fe36c6782fc6d8cf14e2ccd5167234df05fc8737c8b033ad29aa6b4df28c11a5f8ef06a8ba679a66281c25698a34cbe96a4f437cb595d3562cd353ecf3)
)
)
(br 123
(br 126
(br 121
(k 6 12 0x5b9730af3541432bd670df204a713f0b392f1026f8b75a4ad1b60478b72e46aace6942d25c8b49aa4b82546491e1fc4faee17275859cb28db5bcae97d304d30d519238d41)
(br 112
(k 8 18 0x1ed15a1636e42d252b0a694ce97321e40859167644be96504285518cb396315aae9ba2ce2a657418c529b614ab386fb16508146ce9b30eb5cc97943284af19d2ba30a204be96533a4d4ae9425580ac579025b85b89f0b75bc5bcb1881332979062ca2d2ce8b1b0a5749a91e09f902cc98526a0eaae94e1851563226153f37cad324588b984a8b19675cd850915942d24fcb3946ae88798519113a6e9762c4d50ae95a1d42dc2ec4f95abb8db12225443c2dd5d17d614558878b72b44a9ba0dd574489aa1b416e50ca9ade57450c50aee5880a728441ade589d6324d3)
(br 109
(k 9 20 0x2ce40828c4f485204b294a1635f40c6b196713ec28a989f254b2834aba508ce98510e2942c69f89f0ee574b789737459c9784f92f10f13eae8eb12f13a4b89a94a5084d4a11f44bc832ec28624c5193e2d6a092f2bc5bcb396328669c9f91e05d94a274c7ad23ac9f8b995e778a186e9670c88669faca1634bd410df27ca73243748795d12226458c1671dcbb15e2ce539651a92e21e55d3743e84e95d0f206d2944387529c3ead207d1be53a7e2d24fc8f324d506492e053286509ba3acd3025c87aba614a12ce28254c9531e07dd634bc4fb0a5f4ae8b2b3a25e2758b31e1122050f05d31eb397613615e5c43589717112eae8aead22ba25d3f2546149f94114a5a4890972d61bab38448975a45ad7127417334a1e4fb1a6c29226a96e1762d226cd321e1690c18a56753f03519521452b0a0c4ae887a6a5083a8a50fa1461f53f29cc92c42ced58a326a5f4b283ecb18a12ce5ad8533a32e58cb3ae25f46a49a9715956f16f2c65c416562d6f306b485cd6f1debe8e6059d8533a4a9652fa1d52543bae26e86e8ef34c69cb998b2e25950f2ec18c3e94317126ab2b4a27e5f430ab99871655f5a9574c1)
(k 9 17 0x10a5088328c4b8ab06a1f663cb39161464f84296730a3beae98f15d2a68788b1432a64f97609f2865d95e13e1853164f8af1cc12e374ad17223c12e1d432ad214e21cdd204a30285a131629c4f8af3742bca52ec58ca995635e61430a5186eaa65a42e2b4a866bc54ca197625d6715363c8b0b485f60c7d9634fcdf0a18a98deb493f3bc23cb485bd691f6a196b21e0cca86b488537cd30dd1d36146dd69057a8654c698b91ba1024fca15943ec614b997628669ac61413bcce8b99413421a6ceade0b9b3ab7b0e2e69faba758b3826a7dace5c5850a18da62cb39a55a45056b03d8c11ac5c49a92e3226eaca19d5047d9691992e25a47dd9d0649bad4b1619d5a4e69a5336c2aba28661416f2dc609f616e6e971282b3835ad60c39732de5b99118b3758554c63c30a7b4579ba34c879762ce6ec9fade176d2ad230a1770c116c4396ece8a08ba30a375391691411c55a59d058d6f2ce6eb52b5887a6aae92a30a0b73ecb98648b75a5670b4acec785ccb497236eb2a5e10623c4b8df1363ed3f22cd5)
)
)
)
(br 146
(k 8 17 0xb395d0ae8ad16ebd9aa0eb344ff19e3bc304718b185dc60ac62cea19975bc978bb96f27c614cb92f22cb70a193e4bc9f9b633c37c57837d3f19e2de28c578df2ee5297e17713e5692f2dc6d8bb852b9a2dc679aa0cf5bcb53842ba708db3bcfb05693f13e35ab195d17e6a8f30f316731e6a9be38c6d8cf1de788b9809f59cad058ab25c4b5aba6a8b91a236d6916b2de56412ab391a36cc119d04fadeae8cc96f1de5696333c33c428c12d43444a89f3acd3)
(br 154
(k 6 12 0xb396333c304c909f3ccad09f0df3725acd51921c25accf16a50c61c33e6a8e150d773ec2de304b89aa5dc674bb8cf574be9e22b25acae97d1de3042ba594b5aee1af2b46899e6445e4ac96b614d50d52d50f)
(br 119
(k 0 0 0x0)
(br 158
(k 7 17 0xd31b633c0c29532c6678c92042a6c293e2ca1922eeea963694951652de54cd137419230a509ba3ad7b0254c69851c4dd067ab258c5d95a70a5e16725ebd8d31fe6f8bb870a5e798978df1fe0dab0ed0977332b3869471868ae67b4b49923fc708d886956f2d25dc68b226eaca6343ac304654c89923841a2b99fe6eab2a199d)
(br 90
(k 7 12 0x1f12860d13325c44e89a1a23cca18fac684fb0a2f65ac788bb12e1e2332dc88950cad0c100c47916f2f65acd10af22cb73541533ecc5a5e678594c2a5e254e10c134c5cc7899109f15a5cc5a42de2ab22689aa6d4322564c3969344e150cdd)
(br 110
(k 9 20 0x1651131fe4f96e3446d84a95d2ca6983196f1f638e3e86a55d62c3163ed0f2decb8dbace2ee63cb781644962c2e6ae98d30eb38519f670827c5bcb715a33cfb0b713e33d6734c30a2ba615412b2b39695ecd506db0e19ebb8678bf0ad1aa10f13e284bb15e4eaba1a713e5d88a0a309f355851672fc590ae96e1464e9b615a2746d16f31659c59cbf2542ce62cc6ab2594d897d344e10d785797731e5bc3166447d43c6dcc589d3ecd52dc7f8ab1d60c897d2ee54cd130a5b87713e678594ae98535450982cb82144a88b2dc5f85697d34417e27d670ac93e3165b8ad3ecd50ae97d2ca8796f36c284228d515a679a69c87449f2ca2045bcce98716530a61c1c6d799f5f5675ec9c8282b3ad630a5acd534cdf062d9514267417625d73322d792a5c40db615732e227cb7ab212a1f5630c39461af2d25c5a52deb98788b736630ab9ab230a1f4c8ac6bd86787d9651a52f61a2204b8aca2cab5ae62e6d98b8b065b8644759f662c645712e6a9b2e0b99462bc5692a10a2746d8c29d62bcc90ceade33ab285bd594e4b49a209f185284a333c5cc33a5957330654d8b18d31609f80c40b0a5097670a5e32212eb482e6cb9af2eed286dade37d7112f35e37cdb86f96f5a425d872e608325e4b9b63847f8bd9730d51be2dc36ca559c1f4b48b492a26d652bcd10e30b486f9f66a8812dc7f95a072c4b85f70c2b9b612a6aade37cd31bd085392174b727205f14e979461e90b71b65acd15a4e08c8b1a2e6ac84b9a50255af4bcbbae6645713545bcc687b4b7ad2634b29a27097619d60c755771d56442ca9796719d1aa2b56f00cd9112a6a84a8e20e2569a2755690c19772de61dcd1872def696b02de56866f6b22b88c597b191422b3842ae2ac99212f2d631a31a97ab26a84a8d10b999d3446e4ce92a6a96e1a53aa5bd692e26483166745f32e59dc316961cdb30543)
(k 8 16 0x1d7234a098f17731e6481be27cad59c63cac97e324678c118f5dcd30575692825f9c20c1192ae96f1e118d2b2b98458bf0b49872deceb1635ec2abad28ad016468b3a2548d062d6919ece85789f96f5a4d2b0aae82c457ad2569c20f32eeae98705f987505672f2bd8695992e230a694b98305995dc6745bd855a427ccf57433cad34d6b0419f62acd28ae9a5614041b5e7d9a2614cf2ee15d1168797e0bb92e6955d19ea082c82d64692a382305855745dc6795a698614d326c0d12b4cf385390951a206a6743ecd292a07daca4a8fa2e658d4163436c4d8fb2741167d90f2b40bb2b4f133a33a304ee992bd815a5d8cf43c7d9c2978167366c6987234fb1713c46489d06bd732f61593c5671655bc3c587674372674bb1be36dad0df1c63c4fb0b395a698ce8ad1593249d5a45944f876c9789f1465b9f62d61b4649a619216b2b4bb16b2bcf15dd43)
)
)
)
)
)
)
)
(br 135
(br 126
(br 109
(br 203
(k 7 15 0x551025cc3145bcb30e51526e86e9825b8b99933069f85046e9a130a4fcb757430c060d9339700b4a5bacab58166c295d34e0b314a50440ade15d930573ee9f96eb183e8b31a12fa47ab613d30a6756f1715cc0a916e315a51a92cd931862de0b35bc3145764d730c9b16de9831930b7b265b8695fc0fe2cc649915cc1bd834fd6506757d30a5bc28d7f75c2b98f56c97)
(k 9 26 0x60c2cc5f4b495d704644b8b4ac98aeb3a18a3542c65cd6f0dd60c3faca2ec644a0aa6bf82feb19732a62056f1532ed2f0c9ad2322b786c56f58cb8b1e06e4d5182b495d2fa2b663ca08ed6445749f0794e4b319119127c978af3742b65a4ae9763747688709f304619422de5fcb997d11e3262cc699c310e2d634db51865cd65021d690d35bc5998371d5d6742e656d650797042e8e093e62854cb7963186c8858ca992f71d852e63566a57f3ec1aa598c91a621c2bac293e0aeaa6674772e65ac675652ec5bc8f12f27a27ab2b562d66546c4b59a1614be96556df707d36a4fc0fb574dab26326ce8c99634bcb59731dc2bcb999d17c371532c6224b486f8c52bac98b89637dc27eb29692b62b6b1afe5ac0b114a24ca111e5d8528dd3240d554d932c65ccb317f0a9a7227d9f35a5ccc51bf3567d8ee23867cad9392ca27cb998a2bc31421c629ba5d8bf9862b8b58b795b5fc68cd991e01adbf31e6a8dd13e59823d5b2fe28cb998a2bc608ee3398b1692e218ab286eaba5ac0e158c7295d6144e4b293d5cc7050799d64414a20461ac65ccb49535fc5fc204aeb2654c8f5bc10230d7f09799127ae098b54dab0df18a4fc59b065bb0e153176224a31532de59864d5b15b574b791e08f2cc5195e2d62046155d1416d42ccc321c28c3143148711e5d8c315c166304204dd1912e69faca12a2056917f2e6b59850c39833745993f574b76dc60cc3858d872fe62d650dd322594ceade1de2ecc1ae613f30eb2ad60c89f761d9354c0b11cab796ec287dd8732616e6e93f575a702cd6f2e25a5c705a4b8afe628d50a930418abf9ba1669793f5943222cabf9a933ab782fe5db3e6645196512f64d732fad3864cc18ef11e342805a726ab7aba56c97)
)
(k 9 21 0x9e92f09b5942dc16f3952f3224f429481142b296b0a358c392518971a94f55d37425cb58594972dc9f89795d12f1ca25c5185189f12a4c9866e98a07330cb912f09f2ca619822c6146ae96f177102274152b29854bc1362bc854f4b73242c65945c55d60c2559f0de9652dce5165165394b5a5e6a851828c4a8b715e6e9860ae92a20c448a705e2c64e8e52dcd538427c2ca2a4a532413e60ca531444851810e5195227c674c59766484398331454cd5374338509860b1354b30c518617f31ec1860d532d658d2f0c34f4dd1630518d654c3bb6e36ec78f61aa4482e4589aa1fc60cc39865996e186186b795331e4bc970769660a3272c193d5fc32462ac65381ba2cd8713d5bcbfaca17d64430d3d58c5fd6b06ea7aae80c3192315532c497ade5f4b5b0ad39be07714e368c51ca0b3354648d39da37c9c8368b32c59101ccdd172304558b164c58cdf186324614c89da9e9a6186314304449a6254294e51853b4ef)
)
(br 151
(k 9 25 0x99061c99644dd0dd3247a4c11aa192354b50b534a6a4b98e98b56140549be345a72ee608d515abc9713142f2679a716e30c6a869c4598a4f46a9be18a72a161772b46a9b103adb119e76af270815234a214dc971316408bf1af1f6344c32dc1a22ccb733c102344b717e7f9ba18217318628c599f658cb736c6f82e2608d13662d4dd1be6a8548eb0548a77445bc5496667819e388c32dcd107d9d7234d539405fd931466acb79f65b8df3749b1b72de3ac649a52f237c1a21d565d793ac728df34abe8d48d4baa0992e6c996f1be728a907f8b99aad29b55c4dd31431430cc19460c3254368b3304548cf16f2e636e28c548c305b892598cb94e6784c98a728619710c328c5a85bc5399e30ce53545d8bf05997e314608e53fc2f2b19be8582959d1aa1912a4408d1374e15943826bd852ee34a27e3159d06bc549996947096edb82a4cc8326e88c3374529ca5bb2e36e394678df21c173664375a5674bcaeeb2ad610a1cc6bcdf03acdd2f270b0e182354728f10e542d7719d2fa17d1c72e2644ce9ba5b8ce8db9d52e2304679babbb4a1913164aa7a085254c889736637cd51ca0811915c4dd0df35462c5bd733950b0e512a344538b99911a26e9ad385655a41733ec7f9ba1731664b9ca1b63b46f96305c5730e097130ac9ad65bcdd1da0b5b26b28b5394394649fe3ad970b98c33945cc729fe58c6fa165b865c65d6f0518ed15a67ad6c98c59af1f633a6b4344dd35ecbae614e3acc32c670830cd29e71a5186cb97f1665f4b796edb85d8c31bed3ab2187614679730615bd61cdbad2352b285ccb29ba2b436c759da37a6b476ade07d95a634a51d606297660c7d96f2dcdd61c316c896531a68cc19592fe2d2b7b6e69c704294df18633ca738553)
(br 156
(k 8 16 0x3ec6d9aa2d4629731872de6e86eaee1770b15bd9122660d79032ab99b66ecd69137042cc67a163066ecd691365c0f144cd6ade60c226e08b35cd870708bf33cd68708dd1dac1aeeae862d8732e33c315775ac24c3b4d30ae8dd36c699833848599711325c614a98ef306bb99106d8c89da6986a8f142c73ce10cf346644c1aee1de4baf2ad834416e758469b5294e1314352628cb95b3fc674e13746a86793544c0d13741c2ad97361d832de6d86a9b533ad6aca17f1da36c37c7d9aa9a86e8ef34e3547686dd735fc374d099d0eb2e6675351c23bcc5ade5382c57330a6b4859532fa0e134e6cd732d63bd7f0dd33a0c13b47599d4d4674675c13847786aa16b796e2e61c130a6a8c32dc15d5945096e16e6185b8fb1aa6785b94a56ce10dd3fc33c6e9e202096e25cdd3ac778758cf09a8d32cc479463bced65d59)
(k 9 21 0x1e29a8a7322384648348c51ba11a09712a344a3375652a65b832e2b96e4d478ab21a53847897e0b72cc2b26bd353946e8fb1e22ca6282145d94630ce133c5bcc98728dd5943ed591692f2595a516334e54cb89692ca6282dd592f25c4b18c8aca9a9b61aa30a27cfb036eb2959374fb1de3b4374c993f0db0146c59ba394fb1822bc3eccf0dd36d970e51c2dbab20dd2b2574b4ade24dbb1931932ba5bcc39f6c19aa1aa8996e1a61b630c3ecd33543ecad1854d41b619e34ce51f66a96e3bc870ae9791351a6314789626aaeeb58e89630705591b6619a75bc3bd7911335e15d19d67dc13261e92ca314d344c3858356cc5b0e13528c2a4a0aa62cc36ec18c197136e9a9b30c33bc36e9a97107791a728519b71352f2be98a4f4102d29bab28d086ab4a1422b4e10569c2594c558c7044f46eaca505532dc19b306b79632ca9a8bc9656944d47f1de2ca3423756330a1594d42047093558ca9ade0dd60ced8a32c62b82c66da6a30c315a51fc5e4b296b1365d96e1535bc282d08d28e13ad632ca53b4e2ca1525bc6b4c52ca5c4408b2ad6d28898db1bf35a67d632d65c4294c88c159535036ca558c61953062ac65a4b29d670858ce116654c898ff56d875fcdf)
)
)
)
(br 119
(k 9 22 0x1be4bc3943cc5f4af13d5ac5d8eb5757715d2a63f4a18af0b12ca4bc65cfd1da56d3f0cf27ebd86fcbb9534943225b8db0ee4f4fd3ac2a63cd6f1be63c978bf96f2b6594568b293f0cf30a5baba4f4574574b73f43f456a5edb8ae99d3224bc6753d1651dd574fd5dd6905dd8b30ab487e8ad9651fab9ade2ee2e65dcfd1251fa979d616f2dcbf9bebe9920c5564b48bf09eb0627a305651b62b23046d8c365c17f16e5e46798a304314c912e928618549392dce51a72caa189e9fa75ade2ca1fa5753d17e186324324618cf49460864b2227a7e8bf3ad770c50c33f4a99594bc0c136cfd31a39467cd38db2d6ae8b58f35653f0db93d2ca34e25d593cca18a1ad61a2a986d8bf30654d7f27e6f9f60ad67c759911b60b7324718ed021cc798a2c5b719217f16e9fb2e6d9fa0af314769e618a3940e630da72fc18527e628ed2dcdb37c1ca644b9a7e0c35fcbd9d637d2f5043ac9f8e521615342cdf1b60ad1ca494b5ade2a69797b058a4a5fcada7ecb87593d0bf0c960c9e8679ca5ad5d2b6bb9e20ed186324589821fa50cac83f4b13cc5f8be87d9fa6d8a09da4b831e4792e171282629624f430454cc90c51ca67a4a0870e533c76ab29c860ad6cb82d267d431827e85acad99d3cc664608973f4a198a39416b595691f63b472a7a1da4f435a629653ccbf5dcd3)
(br 151
(br 177
(k 9 17 0x32443ace378a192e2dc0b76bc31587374b30609af2f2c39561da37c314768e132423cd297b3c4bb07b1bf0e517c59b0e73c3945a4a09c25d834e599d7694688e525cbf03946092e28cb39ba1ba314929c216536e59cdd50cdb04bb0e0971952fa79d8735e508f28f38c36bcb31850da84761461b0e30e4b98a50cb707e8b70b76bc62b0e16e4b94337c1025b9772f62ca17630cb7b0ac38c2a7a0bd932c3b225f85dc5ba4a3146bcbf86fb0e25c2749eaee5f8322a18599c2d88c29826e824c61b5e306c38204c937cfd5a45dc6784e57d1ba628374769bea19e21d93625f8408e0b0e6bcb72ee33c2d26292e1711526e8ed0fd72c4bb22a09d61e2314928518b39e26e8d505bd67374538c298a728c8840ace61c3a6c285ecb898561d672861a131eb38c5286b48528cf132c89ba0c35f462840ad25f85094318a18abc86e8728c21762fdb3192b39e21a93222a4678d09b55a46b4beae2b3a826f8648f10dd1ca34e61cb38bb314df169167374bf3fd0b)
(br 169
(k 7 16 0x5bcfd0b49432b41aa61ce163461d3d05b8a73846d8b939425c19e385691b9234508c92b4c51691722de3145b9aa0db156c38b7324fd3ec182344b70a716e648cf3742ce1563cd6f36660d8734e7891337c1be595872ec0c5704b71af0c532e618db5c46444c99736638462aca19227239430a5e58736e26462992186314bc9c25b9f666c83c2d4b70db1920dd3146d9bec29795a42d2a19e218a2dc7096933ceb)
(br 172
(k 8 16 0x1fe1672de899be36c1bebd96f42c18ab79b334a5eceb05ace18d0986cb8f30c99e66fade1973863cd6f2d618d3ccd9ace9f8c982dc76c41b2674d975bca19d67d82de28c8994364cdf1ff3b60654dd1bc6fd9b3c62fcdf5ecf69ab06f9cf13a4f4f304e93d2fa324f35ec37d0b0c92162d5135bd670ff1430c3286859be36c12e6f8db16e898d596f2f6798bf9c314325c6796f3adb75a42e20eb30c89adecb9432d65ec1e63226faf618a176859975bc31476a7eb39e205a4bb59cff32e44c7982f666cca90b5a56712e64c64ccf9a535acb9a75bd73)
(br 181
(k 6 11 0x3960b359c7d87dade5f8344648e159cbb1c339661836e628fd176b38b736c5dcb78b733c286db8e596f0c628cfb18b61c6cc18760cdd2cc1cf28d8327e33cfb286b38c337c0c39bf0fe33c78af6b39be5bd13)
(br 180
(k 9 18 0xce98b3c2106e5ade5cc2dc4fcb99132165d8df17119d73cbf98b0f5b2262d0b5bc674ed97f2f2bdb0e13d5ecbe87d8eb376366c386b4eb1fed2afe11609736a30cdd35a3f5830d11fa6b57f1b316f42c7b4fd61d910df2de23cc38bf9f63cd8b6dc3247093f05a8810a52bcc917b2fc33a3f4c9384eb1a52f66787d8eb9c28583457d1fa3846a9e6bb8384859fe1c330c306709951ca5b86e9921cabe82b4c51fa3546497d1e2798798b316e5cca19b633c5cc3cc6da867f9130709fe44cbb5bc30644c8b3b650c5d8ca851b3636c5d85f4731f6c18b3036c733edb306290b6cc519fe1cb3f65196f3cc0bb1866e8d518a8599144d870708628ad0c93f56f19e799831860204fb0f336c5194e191382675a11b6b78bb61d43226e18e0859b3650c28c798b318638650c619135bc28ce1b060c517272a1621644c6e976c3b6e6f85980de618cf3366e86e8688a7314c903746f70cf137c5cc5182f86846296ed799b1462fc60c60daf17e619be858b7816676cbf394789760ad35a3758316650cf19be7f8192b78d519e3c4af0344bf29c678f137cf35ec394788e11ba36c15a788c39be0ad17e788df5ec354e13cc053b0e62cdf12e3c5bd16a0e52b46a8dd384fb035afb9e136a6fb060df1e22cd9d16a79a161926cc5ccfb0354fb0af324df3ccfd4fd67)
(br 178
(k 8 17 0xb786297b0e59522e2408e542cdf13f36c6cc9e83459d6446d4e6ae2284629d616734a5ecdf44c18b3958d0ff18630e634ce9933223fc599be36c2e2b3a263625c4c89d66e862cb38e5366c18c898619219239470afe758d50c3afe6d84986f8af324f33f541059d99674728c516a33a07e9672a468b3a735b106f96f42c7f8eb099314104d16a437c68b226eafa0ff2ec6d9131e61131e6c9ade18d1c2314db0b7b0e5dcf34fd730d8b6e1ccd381acb732ec18c1b6619ec985c4c50b764cd9b0e1262fc1ac498b518a5b8c3183326708cf1a5326cbaee2fe3f416e648c198230da51975dd4305994306d8c965c5b8b319716eb994372cdd10b0315a9322e59df2e2cbb2619e384728f35dc6942dc7099364434a5b9935fc2cc3159365c06296e64b4aa19d6b78394709733545e4c5072971314354e12166e8314548c915e304db1d67ea7e08598361d670549716956f0dbb0659d4337cfb)
(k 9 20 0x14106d8e1504608f13fc6e80fd30ca19ba17d70cc18452861c4e51c22cc5f9f617d13a644649fa2dc709731fe50c599b633c3046a8cf3cc1ca6da260649c27f9132ed6f010263c51a1644c7f9ba3258700ba6450b44ce18fd0c112e104d6991166166d99f6c3b0a19d31ac3af20db3cc648dd06bd8768460c44d87314c5a161664f442c599833edb35f43f40c1afa30cc8b0e859c33666e9990f31c20f361ccca16c28cf50442c42c7f8d996f5f4dd0d9afa5c41865bd7d374c519e78842d4104f5b3684cdb0e3662ece193d3061eb42d6f5f41f6c2b321871f68594363416f3750b19e78b6e6f832ab98166be9ca899762bc0d09b5186c39af306899a73366e837583146062cc336642c6f33661c66da7375135f435410261513056b0a204a328630cdd18233cc917e2163b4608cf3c4df0b30c39be6bc70ca31266e97305d8bf2ccc185d8d3adeb9b0a7f81aa5797d1bea08689e2634f3037ccf3c5795ec2a45b879a161a11925ccf33f46cc684ce9b30649667f83b4c51c21c28588136a25cf35040b6725b301be6aa162a47095a674324fd3ccfb1ed35a6c43259d1ba3f47dae6c2842cfb6340cf1da799970ad42cf11871bd354c68e113a5ccfb5e53f)
)
)
)
)
)
)
(br 159
(k 9 22 0x13a2c6768811e230e6e82ce679ab6cc18a2b44f94e33c2b44e9aa5dc6e9c265cfb06face26c0af1f628c971672b2ae8ad02eaba564f12fcc98b39be8585f9c215d67c16f36e7b5691923c4a095a0bf1926f8a099e3566f4664deb0a594b9b6607915a789c95ed9d59c2b419b37d0b16761d9d6ec31ed686a8d12feb3aee03c8df1265fb3a17e568da8ad2baa08325652feb996e1672fc6f85dd5d2b6c3859cbd9772ca3fc75b3aa08b769c574cf95964cc506288712e2dcad31a5a81c12f65bc4ba82b38d5ae25cd7f2b2769e60b38db37478b0e0e359d412e6070ace628b715b0df2fe15d664b29c25ed670b397e6da822ee36c5b9595a42fe655672ee564bd9e27983b85f8d51be33c37ce159c2ce33ce15dcfb5ac3846d8ae9d61b60db17e6f9e63ac5a83555d6940c95bcf32c6bdad20ae99d5a4b8ace3ac2fda506d9fecb87f8df35a58d7b3c4574bb806a966de8c58cf2e6ae97159db332e0d52d25cd5d36cc502958d16f234eeace16a58dad0a32c65acb99ad05ac5197e3946fbc2354678c959c6daba709f6928b88b2862ab65181466498760d672c65a437ca09c60b29ba628ed1c20c38c631433a578c52c4b71b6649d618716f03b8972b45c946b38db042cad18a385672dcc93cc0d3a16b389717f18a354a71c6518ae8a0969314558af0a7324db3ecfd)
(br 187
(k 0 0 0x0)
(br 103
(k 8 21 0x4d4bd9731351692822ccab2e63ed7f0858bf9393747dab21ba504a317e0f35945890b4f45a4d694163cb703747895e9c81dcc53ccb985ecf35bc17d3229c99578c6bc7dafeb18216b499f0d318b3eca099b27cb28698ad1e2bd98a4f442c6997b26a2d25bcfb2826a83ecf322658c3ece10f31f658d350c91e2504b299b5ed7f0bd98f06a46198a2b476af6be9912c66982f6698a9314a11fe19b3225957b0a32ca78c336bda26be9ba2fa5ec6299b1a625c719e235a3745f45f5351c2cf96f0bea826d9f69c82fa2b4c509f354d3066d5d27a18abe96334d0b1fe0a90439e6859530c534c708bea7a2a66db3e27a34d6f3ec2fa19cf32c62cc3ec728d534cf14941130b670c79b5e385411352f67883c6cf941316be8a0b863c4d317d3ed6b37d670dd2823ec2c478a4a2cc3ec6e97d34a66cb99412b62fab2afe0c2ac65199d2deb38b39635ad97)
(br 127
(k 9 18 0x36cac96f0db4942feac9632e6574798fb4d48585956f50c286b497f0395652e6bf97d2726e8b290b1651b6628c12ba7d825c79afe4e54117f0608bf3ac1e6d29435bcfb1b730a5ec1ca374eb1b63cd6f176b994169c1bf216b19713ec564608dd5cc5fd411412de3cd691a70c934e25cf35759f29c2de375730dd5a4a0829d7313e16f4d4a1b5a42ca0b4ec783a2c183cc59ab22c56f1695ecdf1692ec17e6293d3ac4f4b993957420cb290b06897d5fc9e8a1b2220cb990b37409a946b2b0613959432a675654f56f2167db6e322a08758e11da0a7342b19ab0a19d63446fade7d831441aca42cdd1911e65acaea82d38b996935a5058f2dc3ecb197b1e21e2ad8304fb1e2b782c67d872cc99d637573564d299b2de2c61592f65c573322759e737a1623056f595431412de5ed6b0bf9ba3c42de58d7f2fa3c4589a29cb2e062ac6644b12ca165314709b64f418327ab78304628e11ca85ac67d8574c52f67885ed5d15d1ca85ad20c53c4b48718bf42c70ab69282f2574fb30a5046eac617e36cae9835bc574bcab635ab2a721c22e6cf89a9911c2ad82fe5fb5a4d5653cc2b6cf98318515ecb93d06ea7a5bad6c3820c5f8a19b60c52fca18c91b64d4f3016638cbf1a22dcdd1e29c870a4a50c504494c91c679af65785a4fb1b63c45f4df8b330a4d4608db4e431460a4ab186d90b0db2166281b6216c298a2dca50e139468889169366344b30cda8636cd99827d82de5c4ca9835a4cd96550c5f4cd8cd98716e51af632266d0b374234588bd93e36c8586e8871925185885ec5b3149e8fb2ccf10dd0ad9e62cc29c29d7b28cc509d2ba324db216a09be1352f6788c90689e214a3c4df1b6385250cfb66304bdad61b63c5392ed67)
(br 137
(k 7 12 0x10b10b1b32f67898a18aa089726a0d51b334cbd9e20bdaba594be98aa08ac82de1bcd35ecc3152068b0e6a97d2dcdd26a9c86fd87033a6e9bf615412d23c4cdaf64d57f061cdd1923c57b0374598debd96e07f16610e63c378c356cb2b0e36667d7d0e35ecd30e34d56b)
(k 9 16 0x28c54ccfab638cb797b14e2dc1cc0e628d9d15a354e10bf94e38d7b2fc4949e86d88b15a7e87e96e2fc9717f0f58ad0f67e9b356cbd8cf8e12de0ed18a59af65f86a8c925d4115b0c519d07361cbe98238c5f46a8ed3225655b4d41c32feb49875bc71a865ecf105c9fa1b66a8a08ed058b823446a8fd06a8b95bce99b329d6925c3b4568c50c798a5f4a730411e54d6932269ca096b010c5f8db23c398ee08f10c8718225c4e476aa6c38768ad13e26a3b4971fa33a575cf5bd5b34c67c459532c628c3547e9c660c1aa324fd17eb793d0b797f3145f8f31b326a3f4d525c1b65b9a737e5046a85f83c5711c2df8f31c609f6fcbe8f31c63558561c60c798d318336c9eade598b78df86a99b5bcf31c678c564beb662c66f4c1836cd51927e8c186aac670afe0db3145f84f953324324d316e2ba60cb79aa9286a87085b9aa324ad1791a10c966d872dece85c8c93f49ea86b4836c29c6d9836ccc518314e34cd51920b731a6d93d50cc10c516616313e54cfd0c197121cb2a86648519630d10c1314c59aa286b796e34cdd3ec1af17e2956930e2a434c518770d327d5b0f117e6098a4f46442b56f2f66a8cf97b33661c0c534de317b6cc71ad228230e69ab633e2f6c186a8c338cd99ba058d5b5f40b75f487374d315b1bacd86e9b32a62fab196f3eda73f425c25c4e88227c25cb18a53143242e4648ae9aa13e62ad21792fa37ac398aad86a8ad304d30b18c1314354648be9633156930e204bf0d51920beaba5c4368cc94a628ff97235472ad22a634c16e6997e609f6928314608ea9713249ead23226349e8ad3c41ca65410243ae2644c693d61c3959f0a55bcdd50d0b)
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
(br 159
(br 146
(br 120
(k 8 17 0x18925e335bd3cd9d59c4d9a529e5ec779630b38479f636c6f8ef06448f5dc6d9c6ceabe3665687988b1ee0fb1fe6284dabe2a4cf1de1aa6d8e30931b61b63dd230ef1b63dce30688bf19e5485dcb999e629e63f86f8e3037d67306628b31767f81233159f2c45f99e1366645ac6795f1365f8df3549106f94f3dc17e2ed9f30637c3ca2c5891aab3859cf3246bb98a2463fcb3abe2d63dcef5a40c53245dccf35a5f8db11a75aba1ca6943bc674cf17e3546f8e309d36ce29a557c13e2fcaface19733c6d833cb18db3fc5f8e357c2c4624db1fe778799231763bcc567c75aba65539)
(br 145
(br 123
(k 8 24 0x3426646943885b1a53326a4389463ace10db3f43f5890d51fac283ac6ac3e9c23f56f31e1a1694c886a932bd85cae606ac4bb4a644ca8bb9462d4b73541463446686f1565b9c21c21945a99e3126db1616a1912fc6d8cf0a21e43545e96a708fd3ed610c6b4a16ac4863470b4a28466c784d56255d1a531ab5af20cd704b082f40b65baba6a86a93ad28b9b660a331a6a8ad30a285890b098f10e669fa9c87e8c116e3ac5f8ae9a22f4624cf15d3066dae21772d66dc2ba25d8b584d51d636c1c636d8b2c2c48718db3f4644bcaf6b48688a90d5152ae8bc99119f31aae9c22d2bd8284c119a7eace2ba1692c26d8e33f4bdaca1af17a6a8db18d1a211a3455d1523ad8904d9aabd8fd0791aa144b397316b0cf17a354fb2ce36d611892c236d79385630e11fa38c6d99f02f4e167c75af205a8651d62a4608cf1b65e89d19ad28aeb121b67eac203888f1aacdaba5c5672f6a3997)
(k 9 22 0x15d2de1a357ce31e61a23347d8e51aa38c1dd059732c277c5583acb0bea77ce30ab2c219cfb0675bcb58378fb58c15d10228c953ac718ab53ce11ab18abd867c69c6496139ed59912f66ece30ceafaee0b569cae857cbd8bdaca868fb38c574a3069d6103143391a285a7146ae9c27587d9b653834270995644d68e31b60cdb3ebc8384649d636d8306aaf2b7aba1c3574b88db57d470a316f28ebd851952209322325610af14635a79811a28d8970de11926355d38451ce515d14e3ccdb59c17a519b31f638caf86d8e31d657d9718b0eb322384718cd18936d6110d1b638d5f51c2ca634b895d0f0b122a45a98a32e6d9e6354af8b095d2d6708e559ccf0db91a324674ae946161634b51972d22cccd02b486abe51c5b0d2aba2d4a3b0607f304b48b52fce31fa2ee6947e98d2ba15d16a5fb5a3343353916217960cc89c633ce1048aba5a4679ca1ab5fcb398732e1fa2ceaea8e06a9cd5758d1835a47e9c66d8142ae85aac2708c10bb89f0faae9473245fccf0ce8fd324718e164418a4e96515d28e5087913e6d9d65b82d4c895d19a5b85499e25c0770a331a6cd67234694668b71e464aba19a6ec824c68b5b223256734e312334b7584e11870e1644575831e33761a757c97334e30e691a173335a5053ca359c624b75a42d26955d5e439a6955d1a29c9ca0234b734eae86760cb099f3acff)
)
(br 175
(k 7 14 0x5d99a678c90c11a2434584b4835a4baf2b29a5334086bc2c8aca67cae992718b49ca19a6f8d6965192b38b29b628e21cbb88b03849359ca3ae658c318c919e17329cc396728e6d8c79a72f26f8b58df0d533e0f65f94e15ebb837cbf51c6d9c67d824ce102d9765cc7e99207315e708df19e20cfb0b736c33c6d85dc5bad216cc938cef)
(br 125
(k 9 23 0x2fc3846d8d53dc0f33a668d9f2e65f85cc679c2304719eebb836c979b714664ccd94e06d97a2b4758b51723046786d9aa7bae60e68d89564bcbf384678694869cd3847eb1e0d0b4a604e11fa3bcc98f31c6355911813265283ac4bce1694778fd325775843ccc99731933dc5dc7b8ff192aeade0f707bb36aeae661cb79914e419367c7eac20b11726d8245a12fc718d50aeb26679ee61d6b0db09797a3f5770779891fabb8db5745744b9812de37c5cc6f9de36638cfd3dc67d875a40c6966c88c93842d46498a3f419b2fc314df1b633c6a9e630e67c7e8b36cc39e5ace107f9e6cb8fd5cc32e519b31fa64aba0f73f4d9ae20c3b361b31e6d0b12ae86255d25e3dc729fab4ace33659c7b9931eb5bcb59771393265dcb396f5cc624d996f2ee1891b65f8ff61c1fab39927343ccc99ad366325730f75a55d5941a716a6a9ee3946f8cf18d2a43245e85dcd997e17a7b96715cc68bb8da36ce117333e36cb3969314324fd1852d63fc6486dcd3b126d835a33d9365ce79b32eeb9967575630d1b1266c1a11c6cf97e36d872de0cf3dcc38db62ccb86cc718f33360d09c2264778a92e2d2b220e51be628ef6b4336bb96b302ae97e1a5384718fd1be2e46084c8cf1c237c719aa7b87e89f1a5354db5846447095d59d47)
(k 8 19 0x1610a35741e6b08518b7574679c23f428ebd9aa15d2a4594e11fa6d8d79790799c236cc1965574bd9473bc1650f65dd83574b09911b67582ddb70e32e634a798de9d6bb8fd31a1a51debc9ee1d72c26dcf331661c6d8ab0c598534261c4f9921debbb060648f33bcc48fd5dcc3b3e2d65bcb99830d52c2c48ef3dd5d0189575b33ccc52f63a6584fd1ca2f67bace30a6ecbc8f7312b285dc62b4a5ecc48c4b1a3f5630ef1fe3ac2fc458bb9876446d99f18930a3f4c6ace2f6284f73cc35433cc38574d13dcf30eb0b73ccc928c16e649c61de1aa7b956a7836cd9ace334648ff1d626c4b9a5030eb39e66f9faad83cc718eb1925b8688e51c63ac64af619a628fd2d569)
)
)
)
)
(br 134
(br 174
(k 8 16 0x624af99f38c7b8ed0fb2be344878bb28232a6683acc51c61d65cce533c179314eb32a3947f8a09c676a72384564b586949138c18b30a6944d8a398a57d6b1825f8cf3ec02da82ea9792d62825ccbc96b43cb73dcd50e30e11c60e13ec759730e138cbf67c3ec384e359c3541aaa080c93549343da51d634a719b32dcb99eeb0848ccf16e37e69c488a10cf1aa1aac4977505670e15647b8cf96f03547bb0abb96550467d6b07094228c33ec48e1505672fc1b348d671422fd870cf32e1c22bc6799759c7bae619e1622e6694a31fe274598af314694b70bf2ca51c5b9c2648b38628a91926947182cea39467097e2cc2ce324c99c25785799e15eac9f67982ce1e4b08b3354e31923ac304a086a9923cc2d62d67d9aa718eb3dc173354f743cfd)
(br 178
(k 8 18 0x2cebd85fd672b2334cf58465cc48c4af619aaf9aa3f40a338428cd51825f825c60b1a3846a99e3f4fb061da5302708c98d502dcad9466ccc9963166978cbab2728b5819229cb7584ad94658c24d77384cf1fa8785eccb99e0bf1a55cca08c9584b718234a5645ac5056109121e28d732dc5bca780b6505615cd7b32e5acc49363ecd506a9467e81aab08fd504e33dc38cad8c504b9c60dd146384d397b334718409731ba1c691ace564b70a318238cbd9eeb083254121e61c7b8fb4bcff05f96e16e7b9591fa758142c49410b761d671671312fdad0b73267b83f5673ec5cc2ee3dda51fa5ecc90fd25cc48668c48d519a3147eace16e5ed7748c3f4bb9f6b08649911c25ed590709d51d63f54156cf3)
(k 9 19 0xd29f61a51aa718e29d6af9632b66546441762fcdd19a3cc3ece369c384668dd3122943fd2f2dc16e0a316e67ae63f4dd1f67b80f73fcbd09796e679ba33466cc49a22ce2a47e8b738c38c689e63b4b506696e0bf59c669c61363f4fb0830b72f63125eccf3ae43d730ab1c67e8fb3dc799aa15f2dc5d8bf1c63ac7d82be5b9fe354cdace7286e8cf06e9823cca90e51d66284bcc4aee312b39c20c496a6a9fa03ed633222cccdaee678ff0bf94658ceb17b1aa3f4759ee878d387184b9e635a354645772dcbf0d98ed16a7d4ad12e0e35ec5ab123f56748c3ec4382d4b71f63acbf25eafb0a1ca3747587987f8f34bc668c9867aee5fc758b31471e6087b5a7ccd53dc19e7b8ed1fe97ae61ba644668d548cb769443ce28ff1ee0e543c7b8eb1c60e33fc75a465b8314d13cc33c7b87196e314d56240dd1926a9ee3cc48ce31d67eb2ab087188d13e0c935a5b8c51c27996b0db8cd384ce96b0e112e799aa04bc9cb2e67820cb19aa7b8eb5ec36e4bc5ec9796b2dccf1d670a1e336354728eb147384fb1231c627c46819a71a463ecd50d54e43ed2f57d5926219a12f2dc7b87e99a385a50e31f63cc3aa3f5732d667c755893dcd50b9baa7283746a87f2de7b9ad33e0674c4b5ad397704b9e628d9f2fc5ecd98b31fe1da25cf34bc25e3cc6aaf619b355893dd612e61e74e4c483dc4bd6f5ec5ecdeb12b0ace06256733c59ce13cc3fce321e3ad5b071ac25cc3ec5f9734bd5f614624b99670f33261ee3fc7d8f31d638cad97f6941ca4bc918ad33c3acc51e618a6ab120d53dc7985dcf738c759fab083146e8f74bc314d51923f56365541)
)
)
(br 178
(br 126
(k 9 19 0x1621ca59c3b8728c12ccd50675830af33a166628b8b222a4b13247085387311e18a384609422cc13229c518c1314dd36ceb19a03c89114659c5a4c148c4b9b62d41ac5999a3841c2518b119a649e61aa3cd0b0314b711e1dc6d992374674508a51aa30e334c52be0c3b06644a33240be29cc3b0638caface85818756d9d3222dc59c5b991136648284c935a4ba82798ae9b734e5acc3858c5994e25c6cc5994159cc51912d6314b90a70c38d6c8967324fb37c2cead95f057cbbac656cc93ac57cdb1f62e679a5e030674d9353cbf95f12f0de644fb8d3871192a78d6973574afb2e4b8a795d2b633a574a7b06c38418d3ac636e57c599832c63582848732e5cc69d633222cc7f2dcdb43c3225cc575ab2d26d8649d637c644b09632f67188f0548c12d26545e9b637c9b06a96e38c6f9720c48d26ec29cc902a4dd584a788f304db1721822e4e30b196b2de648e11b66f9f60eb35aae8b49a91a92146eb0a1773ecc485a5b3182c2a9e035ad66254f644a10f31bb1a7324db15d38c5ec349711f66face30a5c4ae85099a2a4798669620db5c4205851851522ce614a757437c8f0db0eb19ab98dd2d2614a13240b49a51926d9aa1155d0ee294549820971461f64d88f1925a4334a136c7597ace9ee1a71ee2dcdc8bfa8221e53d9117f21e649690a72fe2dd7312f0c194f21c4b97f16e87b266d819757cc1973324b714e75829c4b8a79622bc628c10c98c93dc53ae66d8e51be7d8e30bb8b718a6eccd066b222fe5a4db32465d2f12f5cc37cfb3ccef)
(br 114
(k 8 19 0x2ee42ccf17e3bccd14136c57ca08bf1b6b395903345f8db18a5b86eacea0830a674ff1b63ac62ab21d659d5d48c3bd730718db59c62abe3ec57436c3c88d16a1b6679d642c7d8ef265390d295b2d22e66cd5f2b2678689fe2167d8564bf0aca1e67865c678e16c49c9ad37a2b6d29615042dcbb9875a43ec59c7599e5a97a0eb28c2bece8eb1de4c4b399e2822dc878af96114e5e9b6c68628bf16e61cb38a719730e097314db1a27f818ab08af2be6d9f642c34a6259d2622cc20c628b32d2504afa1615f2c65b9b659ccf37428c59858cb736c6ace397e384584384879b67f858c5996733d0b1de66a5e29e272ae97b2be14e2fc4bd3104196e624b31b6878b18c495d2ccaf8e342c06d384af97e38cfb3543345d8c52f62ba18a18a859ba2ad410bd833abf91a2950b18a6ead2272624b18b11b64bd5f1de2fc1661442cc5f98739a46b1a1a528251aba25eb48dd3ecdf)
(k 9 20 0xb58f348c85832442cdf1ee7d9412465ac6958928c6945cdcd2820709ee60d416158d0798c29c2674d295b5acaf8c2b12b486b4c19c20e15e4b98fb1735acf743c5743dc575872cec487d98a5ec0db59cb98eb14e7f8b38c92d642cbf083167624f70ff1d63565ecb99ee2de1ee8786256f34e57cbb9d635abdb3a1732ee758cd2f659869cbb9d63fcac98a18136e718bb0bd9067b8db216b396e057af65b89716a1a736c628c11736b418a91ab275862421e3ada531a5bb3a59cf70549ee324859f64c82e65c4b7694858d6af60cd2dcac98a0b71c25ec85b1a60567063567624859f651ac209507e42c988972ba718bf9b643c33c718c13ec5cc2dc645891c2b09e50ae9972f65b8e159c3ca385891c67d9313dcd517319e28c36c1f95d31257ce30a316e3442d4669671671565199e35634a519b67f8708614d3ab2574af85bcaf8d6b09732dccb8c1aee758678eb21e18aac9f62ee5cc2bab9b2e16e709891891c231251ace3ecf74e428cb1857cc18afb2e5b858cb0992bb9873ac6a8b199e2ee59d0b19730e14e69cc39670b99a725cc39826d9fe2ce2e6b095f1931932bc4b8d59c32be5499e3acfb0c296f2f6ac8c48d7af62f6bb9b30d297b675731c2b0833d732ee5bcac9f64c4f74bc28c678d518925e5fc59ca78af61ca096e1712de988a12ce17f53c1fec492f28d87097992564679f60ab1f661d7f0ad9c6ce8c192f6256942c59c70d8728273c3aac3b1217f1663edb730eb498a05488158498a8261d7b0c4af65a497abe18a3442fe314b72f657c38d61324eb37cdd)
)
)
(br 174
(br 114
(k 8 15 0x4896e718db1363843a651cbf1c67d826ccf9f659c6d8e32161fe43c778694758dd282d68ef1c65f87596328e75cd39731c6354db00f44aad26e8bf2e6b396eb08c18fb1c664c2fc504c68bf60c59cb5ac628258c7db261f6599220e19b648967336375610ac8d29b67d87097e2ce60d4128c6fca38d52b20e11cd1ba28cff1dec18708fb2cc216b39ad17e71871a9ec48599ad07190b6cd675856937c2ce678c50b19cd1e27f8fb1de1a233ce32b41c642c7f99f3ec384bf0a09fe6e8b38ff19e2dc6da465cca30ed17330a5b95f0e116e9187f8af9732dccb9773743fcfb3ad3902826a8eb17a5b90f1dec185acc516625ccb853ccb8b98fe878d51c65b85b8dd2bc538b194737cdb0b92160db2163845c9f6374df59cfd)
(br 106
(k 9 19 0xd2ad62d67e9790fd25c25d5f0a32e6cb87e8479765b8f101b44892a7085045b386167356c597717eb08b4ad65b85dd8b2c20e6b38770c12ccfd38c16e578c10b318a0bf28c668bb2ee708629e28799e19725caf84b8e311a0bba466ac718b3a8e56462cac9675ace128c21eb59e25f85acf133cfb0b5a465042d6918a3b36504a30b5ac253d8d1ad306b48b390f18d504374458bf2820bb24c4f88b1b608f36cb5ac687b4a28259c2f2468bd1ba1f4a0931694a319505f8f1b5ec58479b6b5860d8b0498ad116dd89d585895a4b7028d4109d11e8796ecb862cbb07d9833169182343c8dd2fd9b0c597e33cc98b75cca094631624c62d790cf16e2ec499b32eeb987d8374a31f6c5ac2878a08fb17730687b6e0ab0bbae6504a32fc28ce31b466cd994702ec71805895a43ec67cf083ec9517a6cda535e0b719ed98ab5a58b1c936616328cbf1c636ad67082548311e2f412a27c8314129cb594614658c439360b62c4224bd04b94e1f4c908916229c878c933424c5196318930659d231923bab485bae6609b613e36c584b59852ce91828c55982334304b75a42dc9187137425c66a82719fa7b8c498d18b05bb1659cbcb0638d690b91c6374fd0bf38460ca0b363c42d6b48539673f41413dd6b29e59ca30f734e634bc96758c6155f0d11fa2cce33ecdf038d612fc59cb19831a26f8cf0718df5a48796e5650b04b97e33c5a4ada8e65c53cf7051db332e588b492309f2c4af1472ce5a55914628e56c30e624d29775a4c10599595a4af33e15b1dca39592ce5197e0fb36c3126797930e5bc51ace2d235ac3a8e6f98a0628df15eb38d58a30af5ad770bc973734f716b2c2a397e1266ac24d4714737c4e9f6708b387899356459cac99f3250b0608b9146918c9051cdb3ec3146d89b324df3f4f3)
(br 126
(k 8 19 0xd58a316108a2ac44a822843dc3ec919611eea097a2a4db0779ab36c799233b42822a4f70a11e65b8b3384758e30db1c66e8668dd1b63ec7798219a5c86f8114438b3674b08778f7254db15604a89f2dc548691422bcdb48c8581a4508b095233a6d4b10ea6da1e10f0c3967675410878f77642881d166589b615b284599d618730658cb494226cdf0df2b4c90b71ee14259c71a821be3ec878b31d60a3504db3243ec71a166e8878db246768778df1f63ac71972ca837c1eeb3b362ce3bc704dd5dc37cc1a1615f37cb10b31a92d2589b61be769920f721e33a284b11926d97a1623bc6e982c280f23052336c182162504a132e6d8c93ac85836d673163063ac6d9920b4b06648b725c28e29ca09b62825a4b5879a8e588a08c3ace64827c3e992859f6167324669ba57cdf03064b8eb504af8c936c6f8b98f3334ef0b5858858c59b2e5196e0a7946cb9a725c1465b9c712eb49b609736cfb43cc5)
(k 9 18 0xf321e48c0e11b633c3aa82194919e630659caf9be1de1d49190f585850858ed04eb5a3127b8c4aceca90a07fb1279cd28fb06496b655691d6429be0b48eab59611773b4c10a94e4dd0c90718eb324918f11871726d9e6177384caa722be5dc28c6491a06d9d643c7f8674c5b121ad0ead299527ca09ee0b4b2ac4ace5b87fa16b08c48e10ed0eb1ee36cbf0db305a54e4dd2543bc2ce564f31be2ceb0b0a1ad43cc6821675589214af98d37c1d4ac8ed3049c9ba0b732410b2dd612726e92a568758c91732d22fc6d828d411fe42c75969392c29ba0b711a2a4858624f71f636d6b374c10708c19d6352878ff1b61a5384cb8f889562454b0a6ea725e8b08789411771463843997e2cc7f8505672dcac9e617e2dcdb03ccdb1c270cc1a82324ef0db1de60caf8bf1e26f8ac866c5dd412fc78a7228236d613ac3ac6d8758cf1b69ca1e1f61fe2bc31236ceb0db33c7f9672165bac20ed076946255832b236ceb19e3ed391591831fe564324fb28c5f8c19593acdf374c5019b3561597e2746d8fe798a78f13041a51c279961272a087096127236d2328cc683bc6db4a1a72ee4aa8232431478a728786547f88d6943ddb32161fe36c7b9822b442c5acc531a6f939374cd)
)
)
)
(k 7 17 0x3bc6f86da1e5acaf96719b1b531663ce399f0733dcb38df2dec481f66f96f3dd6b0dd96b322db96f2ce37c97abeb48d296958c10b30efb98937c7790f56c9c86f8b70c92be3bc878878918d521ec489f2dcdb2ee1be3544b96f02dcd799d624da9aa3ac2f4db48c3546d8ef43c13e649ba1c635427c6e8ad1c6384df0609b514e6a89f0d5324db3ecf707d8c913e304db02e4d51ba166718f318a918c92165b81b6d9ad21666e8cd9926f95f59d61)
)
)
)
)
(br 156
(br 178
(br 135
(k 8 20 0x564ad8b595937c328c48e13dc6d87b8679c2d28678df1f63dd41193352604754da98b2fe2dec2b1235a624d309518a28c12a34cb7146389c20fb2d60b3226bf92e34c6197365c5cce116b6946b46886197332ec2af6ac8bf8bf92f0c369d7b1ee6956106f9ad72c6dabe5dc2e66d4ce98565c44c674bd9ad5dcef9b32be16b166eb9e535acb9856a41eef29852be65d8930eae8bb8df10e1b637c7f98561d5b3741be334adb061be6983065b96f54c6255d0b32ba60ca0b0e57cad9b6012e6e8e2744db1c206e98b61d8537d532b6978ef16f30a5cc615532c2504f73f444c7b9ad0f73f43bc7083dd772de1eecb9aa177316c198a1de384fd177226b9aba1af246695cd0438b334ae697a2d4c2ab257d35)
(k 9 22 0x1ca614304f319a3f43f4668cf1caa08564a08d518666cc3af66e8ae96f19e304504679ba0ae9fa5f49ab0a305873ec1d617f1e6ac8e30cf39436aac96f3126e8bd99a575b71832c61d6b795b65d230ae96f0678609ba2dca1af60b7374be95d19a394e31e69195e2f65d83055931228cdf59c19a2b66eabac38b78db16f56406e9d658d7f565972ce61c634b79351d64955d3ec2ce5f8df06face6e86e9b617b12e6e95d335413fc37c1ba65daf1d648dad03755d246d69872b65f8335ad32e2fccf18d1fa61c1c65d9412b61ba6f9433fd6757cbb89a98d06ddaf48cb9a8654c1ba388df574374578bf09ab1a50c6ed5d48dcf0cf1595f45fb561d55754118919731232606d396a195d48c50d4174466cbeb762866f9ba2465f5251d12fa9a89197d282488744b1a463847d854cdb32e384dd1434d4eb02dda933a6e97d19d50cb085ccab504a99fab78634929992ba9187445285b9ba334b1a46b785bd2334a5f9413fc0d50d530a7eb325e46eaba16f3ec614b38df31628cdd326a9b0e017ec596f2ce5f5a935e30aa0b1a185354708b798534c6e9fa3ac3ac66af2ae96106a8b7bc2205231d71466e97350d773dc394a08a08afb76668af8bf1f65042de5fceb6ecdb07d8bd3acc68ff5645ccbb8fb2827b9de0629d63bc2ee59c3eac26657d19aa085bc6fab254cfb17318d0bb9d63fcb9af6b09970b79ee1853dc6f8a316ac38eb54c3acd29872f658d5f0b79b32c6634d28c2af6be8e11632de5ed73564ad9ba06d836c62b0a6f9f62d475aa66743acb19730ef5dca9abe1de5cd5b3f52f)
)
(br 154
(br 190
(k 9 19 0xc49ee69c4f9b635e5ecc986147e9eec489f1126985e4f397b33d770db406322c186d8f744c6b4898f70c118a394c28fd37c19e898f342c18930475b9a765bb0b51ca1be898db18d3dd790ad19e5e59134d6f0678c117a7b9770799831be36c698e56bc62ade788c98cf0f732ec49f621e0d23046b58d1d67b81463acd313a7b8778eb43d771f621e5dc728df61cc185e8eb19e5dc0b166434a5e8e5685af36a19330ec69c31d61d672af21b65dcc534c1df314469d6878c19873ed4f0bb99e3263dc688e3306788fb226cb88787b8c997b30e698fb21ea79831895ac3522fcf70ad1c6395135dd8b0cf226113734bcade21e34d775cd5d1a93121ca3c479ade61c7d81b4d09c224a3847897a1ad5e4d48e12747e9ee36a61cbc9bd3520fb1a6628e533c6cc789826f85edb31c6304cd8798e11121e60c544d7b18d2ba5bcf733cd30cf30e7d97753d6706f85e8ad1f6cf8eb1fa7b861d2309185eb52304d0b3e61cc4ace7f9a32e6b181d6d68cf90f5dc37d875e4cb8b5ae609d6b4b99b61871be7f8c32eeb38879e30bd9c634c6d9d61de43d7753d5f)
(br 174
(k 9 20 0x598e10df2e667a1e2e665cbc8cfaeeaf8679f605f8955dccd9870d1183314eb1fa35a60ced0973bc3ac679be8783ac67cd39870cf3fcbf734785592ceaf8878af94f2ce678bc8c1ae6759f61a63b47e98b0784798eb5bc0c10cee69aabbaf259cf70b39873947b8f31da7fa4646837c1796bd0f1f659cb981dcc68bb96f31a5f9ee30c67a46246ad8b3384ad12a2e41773846fa1e33e43cef3142b62cce13f42ccbb82f25f8b13561dc6da467b8cf10f1ee7797a5086a8ff16b0ed1de3ac3ace119e6757743c7d83ac8792334261d792eeaf80cf3dcd51d614270a1e57d970c397e56417a768db1be3f4708d543c7da9e56c19e354c385e8d5564c19131b687ae6d28a78cb99d2b648cb195f033cd3b2e878cbabeb992e33e21c53c7d99d1666f86d8d11be87b0e10f5ccd694f306bb830e304598d0b1a5ecf319e57cdf15f19e15e688df3fd67030458ace53cdb1be3cc774919770b7a46698cf2f45dc31665c6d5bc66c48d8759cd512312333d0f3dcf1)
(br 192
(k 7 17 0x6d9d65dc91844cb58971d68787597b2ee1b659cd317750d5f53c3dd630d69e128421ebb8fb326c88af9672d55302d4698a333c758ef1c237d0f2be21e9183226756f2d6878539a157c43c86ae61fe91b4e0c16e46d5e116a694674c5abe0cf18669cb517ac883b45e90d43d730c53ec304878bd48cb70918e11f67f8ef0ed16242c7d8768b717a708ef43d970bdabe33a67cbd8f31c6305232e6b382f5671d61c21c2b5a1e2ce1f4fb3dd59)
(k 9 23 0x19d6442fe3055322664d0f1a648cafade19b675830afafe60d633160d543d730919933360df43c77b2253caf98b5bc32237c75a1e48d7b17f58c17a7586dceb24664d0f5cca706f8eb32632a1da3ad915bcc196b0c98eb3b470875adeb9848cb99915bc69d8367433c6184e9c23ec60cb59ab2f66fafe0fb3ad5f43c3ac1da678bd182344758769be879630d1b5a50cb18cc9635fd5f1633ecff0bd05eae67596b3bc21a7586dd7b2d6af8fb53cb715f1232c61635bd5f1f67f832a644d13ac5b85e8b33b43445e9c203c9da3c4cf3550f05e9d677b2e14f32a8685e854ccf18287863cc5a1e69836c2f4ab33ac8a4633a344a79d6b79633dc39630dbd34e37acf8b53aa1ad33c91af603ddc32fe919912e6b79d56756706dabe37c3ecef1ee1ee1d60779135bd7743c6f8f70db2bec39672c621e3acfb6b43dc69d0f6d55306daa644c5dc5f97b57c43d872ce1a637c65cc38cf2eeafb4a6d4322694c999e3acfb53c67c67d7730e59c5bcd28ed2c6919951775cd5b5e416a0679ee44cd7aa6e68ca9b662cb9a1e3ec43cbbad659c17a36ceb17e61c678878ef17e67d7719f1feb3abe48c43c64c39ac599b6bc66d970c5b9abf8c5b3a1aa3dc2cc4c9da32e3dcc59e267423c6745699e2ccd364421ee69950ad64464d7f48c24634d8b57d6f19d19936e48d9160c6841f667b2234c33a36c6a8e11e6b79b51a69195f59c6e41a130cb38f13b4d9b220759da37c70a1e3c5b55ec1b336a3b48699333c59b2236ad295f0b39ee5bcbf95f48d6b5658d15330e58ca18eb2e605688d33ee68b51cd16ad699533ab796b43c918918bd21aadb122a661c508b52d631a2d56734a58c0f743d0d14f63437c5e8eb21abd837d9f59cb1ab20d3b1e17a6959d21aac97730e5acb79672c6b995b03ad0f2ce16317a33ce13fd5948d85)
)
)
)
(br 146
(k 9 23 0x3055d3c25842cc6283cd9f31a678c15f4dc8b78cfafaac9912867d8574cf1b617d30e2746aaba799433c4ad81dc5b9b617e6bd0b16f1a638cb190b33c5655b57c7586795b1be16e23456c7355d3840ac95f2f2bd96359c5b9c25f8c10bd95b19d2ba584ad9c25d9a215d12eb18312b795f59cbb32667850cae95b14e2dcc395e798a18bcabe65c19aaeb0e7185ec47ab263ca19d691828c759c2394614b585f8eb1cab7819e709975f460aceae95f0564df31a36cc150cfb05bc56aba4b9972d61872ecb18df57c0d148c60acebd9433c4ff2ee1591530729d6ac8b73227d8cf87d90b2f6ac96b5f56f0ae8ff2facb97f2867881b4df1a616ebd8244d333d5f0619533c475aee7783846a8fb65c3bd9f0ef1c27582c6678d50c2ac6674bea467085e97d0c7b2e519a6b38788e699d06a8f148d892e665c778316698ef3c4b997d30ac6848cc499b2f47d9733ac1a65f5231d637c7d9fab783363ec67a465cce10dd96348cfd0679c22dccb8d31fabe815e7ea465f460bc215a35e68456b1a78ace0cd1c629c558bb3845b82bc3c6ef89533a2acbf3845b946142234689d63f478aeeae87e89f3225bcd287eaeeb08609832e658cc396f2eea19ee0b3ade18a3dc5e92228c5a98d33c3bc7190d16a2f46d98210d2344f87b99114636d890f723c624c53ac2bc5a8cf1be19e56cd357c17e2b4608ab684c395f1aa2ce57c7b9fe36c306688c89671ee67833cc51a6798588e536d7d3c54f)
(br 134
(br 135
(k 9 18 0x2a62c2ca97d2ba06a8b565cb72beac8bf16114f2f25ccb597e5741b92f65bd8d35433cadb2aac9a615d2c25195919316b28ccf19a3445d9fe3f416b2fa518ff574b095325e644574f29851661aa6995f564fb0b0946095574bf1972a6ac8d291a57c2f657d591623045c8bf33c0bd96134ac19cd3664c8a1574c28bd15d2be2fccf3142b657d91054c618853b4b51622f55934c30cd38c114633c28d972ee689d60d536e34a5bd41584bc9730ca8dd30ab097954c1c13f42fae4b12b79135746ccbe96b2deac81d6ae98a2de6aabe17d5bc5bd530c2aa6b08c18519533924b8871892fab7aba2ba6946aabe2beacb4e0c4ade2e6c181fa3cb0a624c59ba1a12f2c187f1765b8c298b2255d07e8c08d56256f53c16b0be72cb99fa3b55d2f2ad8d28d52b6afb0e6d8614c11d60c2b126d96f5f4374668d119e10a25c2dc469a533c264dd3555d0614a51fa6d8d30d334aae8eb5041855bcbb86a99eae85dcd530abcaa61b63745746997335433425434a1e495374d53f56107598563ce889d0d9b1e65cca85f8dd354d3564f7)
(k 9 17 0x19a0bd16aac9d61d6768db1c644c2bc3f97b15910e29cb39462dce505ecb7afa354c29e60b7584c295b2ee75a822f628c698e316e504dd0cb8d51976156f0b717e759f615933e54c6d9d6af85ecaf12e336c28624af1d6584b19595f417b3ace30e52bab18588b70f32fc0dd58ca330a3cd6733c5c8bb0e516e3cc6e9433346da822ba56460c79ade61c2cec494158c4d9433ec2825e4ac8715595f42dd5d3aca19872de2bab1abe7f8634d51fe1855bcbb828cd533c54c15e694d519eae95937455835475963146699592fd730d52e617e2dc6796f65432a28cc69aa694b3aba6240ab2a6c48d336c2f45bcaeb1219e699ba2c41566d97232e2c2575a53122ce34db316f26cd5615410bd06682ad6b34a5dcdd2dea7869541336b09592957d07534a34a608b117232a688c682dc5193629c6e4ad1a5322504b917e29455b0a2c2608b096f30a18f28c369822acdd3543ac698dd1b31821b4d533cfb3dc5f46d8518af17636cff0a329e7987e8dd052afa3554f3025e4b79612a6564f705bab20498fd36c688cf53cb09593dcfb17357d2f)
)
(br 174
(br 114
(k 8 20 0x5e46296734c6e8f109187b19e29cbb07714e64c19a30e59caf48c598b3abe3745f96e16715e679320cd34e918f11fc57d635ec2c6d392e30e033d9f1ba60cc3ac6b3b126948599715e64c6149182fada94148cc28ce9ba3c5675eca79460dd2b25041ba5fb065b8a33acff19f1ba1f6062b3e61d890fb38412e3759f30ebe946b387d8f12b63754f153226b78598618dd1c23c43c4ff59c166618344dd1e27fb0e0698d23c4cf53d7b05f4b3b0a7d8dd3f42c642d7b1faaf9be09769ccb97704caee2dd7b159132504cf9d63f4ef)
(br 106
(k 9 18 0xed2be3ec48c669412b218a678ac88b15a3442dec59610bb97ebc8cf2b6699c2306564628628ad09534c4e9c26e90b0e13f4234ac90b3c412a32e6355937433cb79792d6789f62de5cc3747d86e8b31f6699890adad65ccfd61caf86e8598ed1e45bc359f65b9b68785acd7b0e0dd384c29951732d656597312b78c4ace16b2ce26dbf0ea9f661d4f28c2ee53c16cbc89d634e11b465c3c97904e8b09ba5048969431611618c4f93a0b596e5658b2ec2dcaf17e6e94119e708d28c5aee5bc2dcdd89d65cc48b7a9e17748c694b75e48d04596f16c2286e9f60c5aee584b7a4621c8f1231b6bc9a68786152334a504c382d8b79770e0ac61764eace5e45dda548c24667b662467145d14136a2ee33da55ac634ccab270b3e0ce5ac11e39a6945eb16bb96f1f6312b3a4617321e3eda56142ee5850f1635bcb394f1672ec558d796717657899374fd3dc30a56ca7ade59c56cc58b3087af6a787346eb0ab786147eade7b8366bd99f615677c402cc8b1b634d6f2dd0f14e0fb5bd9b1e221e30a59b0e1b67b86dace348c199b2822f256d0f75418d2ddaf57cdf)
(k 9 20 0x1b62fcdd02fceb3745d874cdd30c2d65ed59226698a795f36c1a62dd733ec5ca1e19b5ccc19892c6584a780ae2bcbd17e70aee7b8ef0699ee36c1b6878fb53caf8ef3f43743c4af8dd53cbb8282698519e256cdf24617d30e33c7d9be6eace0c32a665d732c20e133d770694bd61d7d0c31d62545f8be8bd36c274cd2265b860c9536636c9916f19e29cc39b337c21c678df30e0ce9d5504a912a668519613826cc28c2349538461c7097b3666fb0617250460ccc97954cdb3b50f02b65cd8712e57cdb15b2c26f82b66d9613123a97d3750f1771d63125f4dd53cb39fa0c367c5bca795b36c43c2fd9f14f21e6d9da564ef314186668ad9b63ec2e61612fa6696e25cdb43c56cc39be2de19d335771d67b8be9a504a8c534c694334c533c54cdb43c584ad8ef37c6944a9fe76b2a06d8f72163aca78ef2f4ca9421b653da5042c9730ebe9a50be96230e25cdb1a6878eb07589736cef3146945e8c52141a62dc5d9c204a9b6384eb31a3f56f012a5e8af1765086b1f62ee2ec8998a7085184a9d6146ac91330c2f46197d07518a254254629fab79b68780a928cc516606b16cb19ee5e97d2fc176708d316e6347eace17634c898be9b61827b8bf0628851b6d297aa785e99e045264708b70e11522dcc497a5f4304753fc59c132be99e3fcdf37585)
)
)
(k 7 15 0x3926ccc18c8ace0b38db6cc559aa384f72de2ee18b1a66a8d29b6a7a1e1ee7795b24619112f614bb94a12f2f6c28e53740db6146e86d9d6a79771de0fb0bd504a53dd610df1a630a394db19a3dd6f2e60db1a6a78dd14f3dc97ace0d797f3ad2f2ee17a7bac61c63744bceb57d7d)
)
)
)
)
)
(br 174
(br 146
(br 111
(br 175
(k 7 17 0xc30ff1fa648b91aa58c2f64dc859860ad3bcc916e36c7f8a99a31c67d8d6afa17b16e618db1f659c7fb5e15a21630c6d09f245cb1aa2c618643a648ff1625f4ad1aac29821aa61cd596f0ad32459c2fd8742c7785b83559f4dc67c9eb0e7186246aa6e0ff67cddb0ed183a6ce9790c91625658b3465ed372166186d9b754d691672de2d236c076b38db3a621ca3b3e5bcfb38614767c42ccd27a719531a3376624cfac630ccf)
(br 155
(k 9 22 0x1592cc5ecb38b130c7b9822fc798b90f308d10a5884297e3c4578ab3445c4d49792fa30414f565691d62fc9e9de2c64f4b3af6648b385a58b0bb59c5599e56c27a28cacad212ebe96617d2d2564ff1de608c3034d893cc7f9e21422ccbe97b38431664cef1c24d4678a32f66495a0598a710a284f32c62dc15ebd96330ceb0b79713025f4c39e658c6985ec518e13acc30cd82685130ceb3244b96915312e30c7f8734b48c93cd5b2c460b3e0c9b165199f1d65a41c3326709bd5e4b499929e2d2c58bcafab785c4cc9ad62cbcaa658d5907895b28c3059f0a3324be8be8798ff3a6c48deb66b4860af6b398a19f17b2c628c7dace1629e9fe3bc5ecc3394166708a985a44115e589926b45f4ad98a05b98a384f30b11f664ace3dcfd0695695c4bd98d06198233c3025c4518c93cd5b0408f75c43dd591feb491a0ef5c4bd9a70e11fe2ac678c966c384324168b728e77986332634c397954dc50b8b9a324634cf1bf0f354d6917451c7f87099ed699a30a3046785c5595a4c684f94767c2ce5c4a333e17e33d35185564614c5ad2324f31591e67185199f2de27cc98e10cf1469a867a8e7b8719b32bcd5)
(k 9 18 0xdb0b799333cd38c129d4f16e0c130ab797b1fa7b87f93d29e1aa33cf73c433ccf867d795bcbd8e51fa56c3261ca354cf67cad877baa166bd8c199f35a234a78324bf29e3fc67b36759e2a3830422ccf1cacf97b1fa56c6cc4b95b3cc384c697b1fa7b828cd7b1266c5f44b95b3cc33cf73c56716718231459485ab62cc3cc558db27a1bb33e79ab664c448bd98238c2b46a9ee27a314eb3c5870c19920f334c4b8ab53c42c314c31e654c0a134c6db6ea796e0678db16e508d506d99e479a60cd16e3046a8fd34d6f0f35ec1e6b797e60cf706d99f04f88767c5fa161b67586d8f33dd4f61c3125ed8713d2dc344c49ee14632471a9e7f828c728cd06f59f356be96219a1ccb71aa698ad8ac8fd16e699860db30e5ec5ecb33141a2d597b42c2ccb710b13e74c18ad084fafaad8a70f299a2e4568d533cd33ccc18366cd8bf2165ec379e616e5f45f4c198742c971b333a2dc8599e304c906ccc399b5f4648d5314bd9e20db09f1726a8fd34cc18bf3dc2ccc18c93fd675a41d6bc9850ef1852c24f5a70ff3062ca9eb6e61d6f06a8b70d55a4d33063f4f70ef987336d58a72de1c2166728d561464813e69b3e2dcc683996342cc107f1223cc2c406d88734d7d6f470b3e62862ac62ccc68d533c0cf67cce98906788777db739e0c966c6a836ccf625c334c166c39e614e2fc5b8470e621605d22ccf34c6acb30ad3ddb31ab18728d835a5672a612202c59f34d7d0c49a167d9b17d1aa684d28f35bc7199e2cc15a4d9463f417ebc95927a5bceb51cfb)
)
)
(br 123
(br 120
(k 7 14 0x246589a6344548be89b0f65dcbf15e16912e1a20a628c9b2d6bd8919674d4bb1562ee26cbf06697e1f6c98b996705fb3a5cd6b5a40cd23cad48cd335418234c66b3e0c11522ed9f15e1fc304a359ca78354d31deb49b605a4bb15e2b49f1e6688cd3fc1321c48b19f0449624594f26c304d10db2e61aa16b2846a96213e2346a95630413e5097e6999a2a4cf)
(br 125
(k 7 14 0x16f28e5dcb984dc60ad25e81de608a39771265b87b2f4eb33c2fcbe8398c699e578b71a612367c69946015e919631ec5b9d65f84989f1a673ca32f423c539fa708699c60cf9824f8ef31233c33e60c9f08533d6736c18733622c16e60b9ac691a17767c6756f19e2fda506ecd35bcb39770695232e634d6f2ee5bad219334c694db08b5a415cbf28cd5)
(br 145
(k 9 19 0xe11a217b38d8b30a5e45cc2f2624b19c25097d034cab12a708c118b2c26689d0e126a5ccbc87918b14e33da53558d0c48d3336305790b71a65ac2bcf3694beaf606fccdaf660cc4b4a5e4d51791e61b45088734d6907995e5841722c58b30a27c6a4bd34c609fa1720b734cc997a304678d113a75ade1a62bc3366ab1a1a62fc33ac49aab48708bd182334fd0d31a233ceb05f45697e708c58eb344668e79c634a5a4d55ec34c5f8c58bf3c212a62569354719e71c21c934e624d55ec27c578579c67ead60c49c23558506997a2e4608d55e56308d0f21766959f1d61a23557b1fab9a6e0a111abd9812e204f8c11b67e89d5f433c284d30e13f56f3aa0efb4a4789f0b938c6956f37ebdb1630e02fd9b1625e97d384c48d51891c2c998367cb782de698db19b384bd3ac19f2de2fccd9aa17a708e3694384a15ed790b79fa5e475ac2a386ed8b0570c267cb79610611792344a85f4a32f4584cd2fce118234a2fc2dc9f0d597e518d2b3e316614f0af619f2f64697a0c1ade5bad26a86ecd38b7384eb0235af2dec5973345770784be9a227cd308d2fc0b9284b48bf3766999a2bc678698bb1bf1fe518fd08d06998d2fc578da1fc7e858c23d9f0fe698458af2fdf50df9f52fca32841fc5199e1fa288518f21a626ebd98d1fabe9c21872e6cf98d0bd19ebe87e98916eb49b60c1634bd8ce85c99b2f2564d319d2dd6935567)
(k 8 15 0x7185ac5b9aa344798eb5ec3ac678e36241aa478a12f24d8ef05730a2c4608bc87f3bc70837666d4f2c6509d65ec694b38b12c63cc709fa1a23050d0cf16f3766095a29e13e1e65ed9b06797ac48ac8bd1b61123056f355a502847799e3058b06699e3556f03bd8b74cf1ad6dd8a79bb61c3cc6aaf20db684be8be99b34236679b76b3ad20693425f4db96333cb4819e668d12fa798548eb1fa708b48b496e6aade3bd7334c15a608d10ac8ac93515926a51b4a608c489f0d3376b5812e3058b30a47967565693547782de2fcb99a61ec71ad2798b588697d34458cb797318d694d50a119a344ef0cd02fc56ab2624b59a66a8ac85acad11e624d30c987eb98933bd6933c70811a284a310a344e11c634c2346982a5631a65cc344a32f4cf012e469fa698bf19e384f33ad37)
)
)
)
(br 119
(k 9 19 0x27a2fa468971832e63ccbf0c33c42d22fcbb9733269b8f11e66683ca64d9d3422b4be842c619162fc7985115a66ad23ca2b4cb9821763cc4b9fa6498507f1fa1f60bb1ecc30b73fd690ac9835a4668d125ce51371f67084f4ac99f64c5f85baa613d1629b9866783cd9f1ca18d13511ecfa6e0b110ca707e91e33eb599212e53cdb3041f62c4c129e3cc6d88964c062b3e70d935f46147d973192064afa5cd9f31acbade0a767c4796b57c19ac68bf2b29b99e0ab1b6c98f317d5bcaf9730cfade5cc79815a2c4cf13e19d342c59735bd5917e4f4cfb7e0d0b16614b9ab2a99894dd690fd51cd30674c5a6ed284dda1284be8668a13167882ca57cb71e2db81863cd9d3469e9835dc216c98af85f9e93babba7a27ac4a6eb489b85797e0b28452ecc905a4bb324a10a39863fcf117e6689b8b72162fc649c6608284618af97d51c9b8bf162314c11e669af6192384cd9790c92deb9813a5b9933256932e3fca79470ce3c434a1acfb05b87132469ae65a45e4b485e4cbb2630c5bade19f30c698df99b64c5bae69b81a6b797b5e54706789532e5bd371a6a7ab21a15dc33c618b70c3192b78648cf1f40af64c5b8c32a6648cf1c247a6e5cc1b72dc57992192708448a933cfb08f2e651cd306a4bd99b23cc928e3fcf14f453cdd83257738e70c74d47064aee385831c60c31c69b8f10a719251cfb1cad38f616926e3984889d169394279370ce618e32dcbf14f36ceb)
(br 127
(k 9 19 0x26e2fc668428b716933e918cd05ad89136918b33145f9ca3241a226e2c4cd48c2f8bf19231a599c22d2324db18913e264588c915f36cf10d68b13129189b9560c50f6578b116e5f8af8c189b8b595e66b4a15ebe84dccd5a42bce5066a6e519c6038d9f4dcb39762d62dcbf344434c905dace16b59caf85396b0d39c56b4c497638d7d1a731231266c518cd4dcc3b4a918b985da4664993187192145853841a216934537182324bb3c42fab38cd34a324cb9471c65a4789e6bd83ec918f10d3b5e6158d61c48db70d38a72d6c39b767c57c64b2e30e614c4838ccb85fa4664dad37e6258d0668bf2b6708e518238c7db3e9b86799f02c57d312918bf3846d8c91e2b387299f1f61ca5d8615233848b0e32110892d6728c91e2918708e56157b05f9f60c49c267d934dc7886acc9ab260c5f873c624c51923347da6ecf8b99ab33c78a4619e615970679851b6c4ace51ac616b16e2ceb485baf65d89196916e5f81a2c39670b65d848caf176679e202465b9932bccf8b3394c51927d82ecc396748c2ce20ccf17e2ccc99f6246cf8c9059c5b8c92ed235ece1059cc38cd16e918c92b6709693cd6f0366cd9c261dbf0919731c69baf627c2f26158958c3ca384f32c638d5b0468f12fa5ecf31c63ed471475bc3041f828e64cbdaf2c3878a9e5189187194f594385892dd8307091a30468818a69cb71e6b78264c51ca1b334661d6329e1b367cc3ae634ebd99d235371a70e361c14662a8e7d97e3c5ad02dd2369c5e4dbb3a16f69d4f2d218a324e09f629ecb83266b5a530234a65d7307f5f48d0cfb4a65d9b29e9b89ba8eac85e8549c234426e2a45b97a649691e29e85a4c913532e53cf136ceb)
(br 155
(k 9 18 0xdd99f2b207b16e33e70986304648f116664c16eb48b78af2cc609a609e9e26356f33c312678728f11aac68fd33eb18a33ec2fa4684692a2cc50858cc394f2de708599a25e8990b79c25b8918675bb5bcbd9861632de5b858ca316e6299e0c0987234f085bcd99872357d31461d9d08d186599ca0c91892f66195e6fc23c6196f16e5f826a448d316e28cbd1c267a7a0548d1314332918cdb6612366d7b324718d32fc5ec4782847b0d319d2eea395b28c1ac3f9a72b64797e6187281a528cc51a246828cc517abe80f65197a254c90af0da0f4649523322fac099b284bf38430c498bd04698a2848685dc1ac72bc6519a730c4c83148d0c5132618a12f4bf29d9f05cdb70fe53c5e56f33c3142fc53c53c99314cf1a52f20628f65eafa708704cbafa6883666285e9a665ccf05f4c98f65e9c250b5a14219c478a337633ccb8b715e51c5f4ddade618b79bb14651ca783856f2e61fcd999733d9b06159316e67aa6ac9d61661665b95f1932fa324564b314e708c117d1c218b2f25f5592ce63470ade67830d6f16e33cfb14f2be0b72f22ccaf5ece342c09ead25646681e458b166bcac9ab19a91ade53c30e5cd6916719d14251c9a96709f25d9f19f2d6b785f56c09b126ad97d04d87f70d6f67c35a67c31ade69dab2d69197e37654cb58db82c48b73ca7ab24f42fc3545c4cd6342144693d19a1aa35e5893eb4ade679a601fc539423459f1722fa11a5f45b8b314211a2544888567ce115219f35653cad96f23469cc334c124429920a15f4c094f564c509a9924e97e0cd8c32a6ac8a9314cf3acf3)
(k 8 15 0x28c314e516e698334f11922de5a4392919b30868ad6cd7d08f5a567037a6ccc515acf98d5f59716e698cb95b2eec99e638c1b6698c9a463c45f9773ac33e698fd16e61c11a334648ad08d3543257d34c6ac5bcb39812fa6997e00832c59f17e628cd33cd33c42ce6fccf97d48d7b30e798584bf1b656c5983cc5b99d5bc36a66d9f19f16ec18c48b71793cc2dda919b6756f07ac79b4acfaf6189306b7ac25fa461ad336bc95b61c0cf1865e4d698a5f9e27586945ac648459aa314798bd67ccf1663f45189e83d6ddb3e1df0e30ced3b3ec1833cc198a1c35e4ac98327a5bade16e28d872fceb3ed47)
)
)
)
)
)
(br 126
(br 135
(br 123
(k 8 16 0x7526a08932e48c5387b2d65189712311a5a42e8c916e11e62c868972625c8e12ec5a4225852d629e16c65cb925cfb35448c5d85c86317a1692e4bb354cd05b8b10b24a8a10b12820870b723d6921a5c8a73545ac2294f1aa9a85dd8b0b498923c2f6c594e6a81a4bb9aab0815d85285230b726a28c28cd38b729c5ca626984a8ad1162ca5d81167096b16cb188718b2ec57899354668214538d528c64cd38352b29421f4850aa11a6a976649ba12e7782825e8d516232466ad217a3246a9731a5192c596148c3545d8a115298813e1f44bb265acbb1360951aa1796e6e83558533a2c6704c58b28d55cd23064cc49a72d65097613e2bccd1f735e54816c6989b10e27daf2dcdd61c1421063526a96e2a4669ba1aa1aa66a62cb82ec6a9ba5a43526e86aad21af374c2b0e3064ab261aab093153cdb)
(br 109
(k 9 19 0x68cad96f1975cc694b18df2d22cc32457875cc9302395651ba27d3d0cbade53cadb76c98dd9a51be5a458c5982cc70b7eddab64f58916919356cb9ad61aa3525a42ed891af30c6a9ba0dd3ced39411aa988be8c51c226d231830449d365d932be112355a71832c291815217ade152359bab182ecc50b5a82728d50e121a60c0ae1a4a118a3344f899152b785d9a90ae75d4f165352354b1b2e6e8c28bd1872de2ece998a02f0eeb78eba9e6ea462d84d8a130a3543147789b4c4df1410c331254c1aac98c32a6dd93d17d1422f46a8dd6a408164d970d5585415bc724ce90d34ee9858ccb85ec180d5395a90794356f1acb32dc31254c374c328232a48c374e6969614a79351e46246256158c0dd39469282beade34653d5f13d33a17637e30ca997d0952d26a965614dd0b19bb392c29662de918a98628a133a5ad0d0b1a7a5acebaca0bb624b2a46ad86e82fa462ca2ecad98364c1466eb4ea7b0e438c18c59831232e660d9d0a0b066dce597d316c4850583166c987789b1669aade07f5f4b28b08ccafa3246f9a560c6a464cfb8ef5cc6483b5735f417c4789f2a637c4f58906696e2a5611a4342b994f4d56f69c2ecb797307785f11eb785b8dd2465d89369d5f1732be60ce18b295b2825188f0a098a2bc5e8b10d18668c5192b787e28cc1bae33e4f46494f27c27ab794f3065bb2630a2fa5bcc1b420a930c588d51c464cd998b306598c28dd32664b4e32656d8965c97)
(k 9 17 0x146d396b10e5a44b8b330c15e5ac65cbb9462c2b19866e8628428c52dc5999212a2246482d24a8a71665b9ca6a830a4a9651aa6e8893841a7614ada9e6f810e9898677814e2ccd51c27282dc970b74c4598e130c6484d48924629c26c448fb1412d23553114e729a61852dcd399d29e61cad86a87b16b56c2d26aa622a64b8c367cdf13115b12e649de5882545ea46095504629661562f459ab613656cb486ed233545086d2ca708868ceaca654568b318a6e82dc7698a29e69c5a59d2b6b28988a3354504ad9666f832453a461aa67ce10cfa166e9761c2087254629ba4c41650d25b88f5bcc39be618698891951a66489899718a619de668e784ab2630cb085486f06e95b12e428d38ea648c29864d4df007512ed08b72cad396130c61c37c3ab4e584c9374589f61313346985a4ad9be34c9a9927782c4b30b105c8ad6842b43a96e37ccea620b13ec538b925c2c4578932cc9a9860c3204166699322a4dd3946146682f6469530e5504325612cc26e61cb306d112478df56cd30c3966618bb82248f56cef3b53d)
)
)
(br 119
(k 9 20 0x5cc2ac0eabe860897324f31955ac9a9a609bb0a1f4eb2ec5e83acc526a6184b8d3aa629c12e4dcc92d6798c337c718b593539426a4c4d30595771a7614bd95f0b290ab491e1f47d833abb86750399f5dd412d20bb16e2bc850ca4d5372be479d6648bb97b16b0c34d4989a638cc298217b4dc325852625cca09da0579f634c5c8ad30ce54f41a52622e4538af1629e9a60fb1312d22e4568fb162394d34f4719862f434ced2540ea5957d28e1264c4c306f8c32cabe9622f45dc304d6b82768082cf96b2ca6985789717756cc596132a5956f50418669ae60c517a304d31be18a1ec609865955f17b13634c438b71951820c111e6998a38c5b9e62f53702e92e2b66d46053d594c93342dc1925b8972623ad4134e16f1d6a0aee5f40b796e4f4eb14e64ae616508727a649d619c458971be7d8bdb2e13d1be7d8ed51ca7b061a637cb798b3065ccb09930972b61926cca99bb27a356c5abe0f325d7301a5a51be4b9f6d384c47d8c15bc284eb32669cb70b98b78d798525cd33042de5f4315a534d3117d2e6ad8b282c4b29a6be97364c5cc2ded38a757c5b9d6cb864c771313ec1a6db8c95a4afa9e15b14f27ab49a61d6af8314c13ed4736c13d142b2895304182a79855f41827dae63bab484d4c11d6a38cd28208f15e2dc336759534dc615730bb8a1764d0a824286a43ac69aee268b997d2d2c283dad61f6a7aca17762c5bcb5a6e3ed35324f7)
(br 123
(br 167
(k 8 15 0x988691c217a6d8450db35e62cc49aa34a37d8518b30a62450aca165312b48b499330416eb48c130a60cbb8b488d046b4a60b126a82dc3dad216264c5b9d6709f606d90edd8df34a34a3846fb125a4c2afa0d4989594db0c3976304beb0a09892ab4867cc12ce5a470b121827d9aa6e86e9a91a60ea4d46a8fb3042ca5dd691652eebe8a61ba5a4d48d530ac399209526a698df1c23345e8c90d31e6312bd821d8908f1f6a38c95a4d54dc1821722d25e9f62d26e8c935459cc28b39a64a87d97b28e3cc64a6e5f561)
(br 111
(k 6 14 0x1aa54d372fa062cb3b6a2d62dd850fa5884491a12e6483b9726a8ce98559569002face42b2a354b29462825946aac626e1f4c5aa6649ba0c2ad2504d52ce37531)
(br 183
(k 9 19 0xe28d497a649a51ba09f3a27987d0c92f45d86746089b12e5e8a736c5a4cd1693843845cda933a624b890a11a3245c826cc1246614b59b61bf5ccc29d63525c4dd1d1352374a0b4e32aca2820625697d53d3522f58b0cc9d164cd490d5ccb38ea0bd1522c4a09b62e409f2845c98514e2b4d3162798504db17a66810a5e8b115a698a915e142669c219a2ec6098511a6e92a16e0872c60aa00cbb156508a915e3061ba9197d0b8ac2a09532ca5a4cd36c58818561c5599734e674a102acdd15236ca162cb38558b59b634cfb0cc9d60be4b91e2b48512315a1b66e8cb9d63a99210a04a8c923c2544b942434b29a62bcf3161334b96541672fa4f9423243121922dc5eb16919b605e8c962cb3a46708eb4d40b493626a539a65886d85b1ba6480a6c394e26cbb10d1e625c539720698bb2c621c851733525045b2540c29062d8852c621c9513629cdb2dc4c4c296716e2ec59cdb069912c582d2699832466086ed692c41a65399209e384bb10d2dc79b3a2ce2d2c2aca1532ec34e4a96e2c46490a4f81b67db5207ab4834c4fb3a5a48d39a504bd03cb4a234a3831a2f5613326a4e099d33e4c4c2b4a918312d299b32a919354dc48c20c699bb2dc6d8f35a459c5ea820ee214c923c09517a4d8c948c382918c9b1a3845e97614e374648b496e6d8384bb1b61b66490d2822825eb0607e1c9306d29411925bae605cb4a59c478db14e1c5230b9324f32bcd5)
(br 207
(k 9 19 0x62d852c2b48498918eb15c3846a86a9a638c9f5ec30a48cd51d6b197319d1924d41416849516b355610c919d19d69d232fac29735dc1415dcbe8505772fa54c9f2d66989b97d1e671b2e1cd26abb85dcc59b32a658c8f69c6749eb125ad871b60668d54dc571923763257702b4c29a62fa374e326a18238b760bb48cbe9354dc1b6918c13249f59c1d636cbd1ba2a436cc11723cc3244f8dd1c61626db2a2ee60c48c648dd62c34cb0a6e19237567354182698db1d69aa8e0b916269825c4f9a6182d299a09513e374c11620f248cb489f2e4d50918699aa669c217713e919921922e4eb0b09aa3527097316313e5cd672ec23c11d8b16219258cb9ace6d87e2ee0a72ec24c4f9726a8354b588f34cc10479a65e8428f33241a6449233841aa5d9ba192304b19d60852ec5c8c138c2a658cb9b4e6245dc75b765ad871b605717a698d385736c5f43546da460dd1aa36c69c7119269ba60c11aa48cd33cc9f59c11e26a354c917a6da8e2f83ccd31ba36c2ee27cc91c6374324db65466cc48a12fa3746496306497638d370e1192bbb0a0b1ace698759922fa2f4698fb1926da6a3782ee0a73248f3cc558b917a1d617a2546691e709a62d248c246589411231464face6d8558b9182718fe0eb324374950c91bac28b982ed7314627c5ea46324d526a1e60db304710ca99b1e65dcb590a33a27ccd96b2ee6a8d4a6a64ace03db5e59cbe9ba2ce6952326aa38bd97301bcc917abd8c2ae6758e34dcaf)
(k 9 20 0x918479d6304669411c63546e8674c4a465cd852d62d63040518b6918dd61dbb187182146304db1ba2ec1e6c38375655056b3256705ed8b48c4f56916959d4709f03ed873b65ecd30e12bc27c3d9c6b58c58ce18734cf32c60ae0f36ac354398f3324b702db7616e1c46ecf36acbd834cbdad619c0a16acd32d679a6e16e1763d9924f9a759c334609692e260c10a2c4cd1923cd950fb2e230e48d8b0af4dc625673543ad3551c2ec172918931d61ecaf0cd3cc33491849828248c952dcaf35461c5789312e2dc609e6718354e30d53cc4716734c0e31a65bb5605e8e148cb71c6579f6bb8b897d26e6dc27a9b9231372bd6b13d1e6326b5b0e1f662d8332e1230d620c7193ebd9732c616e1763d8f306b1e620c20c79af64face1aa24c7d8919832bc698f35dc4f0648f32dc2b870848cb72ec2d66a9c61aa3d8609e6bb85b8e30c934c1cd671673cc48c648b59a659d7b27cc99a70d593e1c634cb9aeecb827ab597617660c9f0c59aa718c59a66245ac15c9f59cd399361c1d33c6b59a638c1aa3856b1d638caf0708d53c64face2d6799634dc1b67d82bcb748c60ceb1e61d671a8e2f82ecc912634c719231ab36c2e49b9e616b12648cdd1d638c6d82ec919ba3ac7b0db2827995e3785dcf316736c2dce31d60c119a324b70f334cd38708db0771c669ad6c3828470b163cc3d83ac6b141182718d35dc38c3daced59631fc27c3543552305d83b34de334616e718668d517279838d23185354354c49613ccaf5dc30eb897d2d21aa38c38caf5dd470608b7262698af09f30a91836caf34e64879a6eb396323daf)
)
)
)
)
(k 9 18 0xaf9aab3ad61e32be6a96e1ba5f4c48cd29e1aa394628b30669a6304598b738caf42c18728e54cbb8c28e55bc2dd5f3848586a9ab0c496eb795f59c384648dd67cd315f146b19f63a64344f88683a89527c5898208f62c4fa4609f654cd29e28cf306498957c0fb142589a632a6ec9a85c8ceb2a384c29bb4f4b09922f4af3ac17b67567053b4e0db5f55b0be9a756d6715b2d253c4fade6980a736cd518a1ec40ad2a3827c27cc51720b927c3992eb48568b119a2ce334a956c354708a118a59a6e15b59c69cc909f0db56cc38d30a72d6988b331409736cad93159cd52caa085885f4b131429cb32620f4ad23756733e4d41952c59f16160c6ea8e6a93d04b85ad6935e64cd32c42dca7a621aa598a11520a30b759c37ad230a5a4b30d3306a395f314db0b596205b96f1fc53ace5985b8b31226a9c228e57cb796730654c2c6b3857d650ea9e9533746d9927d8b08fb0fb53ca080c5614adb4e6ec26e51b3a29ec199230cb10c293515357cc918530c4d5474f451c61cceabe504db3ac2b6698c90beb4e668ad98760c1ba25c988989891ba56d7d34c34c0bebd8a7afa6e98575c2623757d0988dd5f5ab1315ed9b19f0c9336354be9ba7d86a8c518130a384684cdaf667d9d17d3422dd895a4374ad860cdd2b65a59d61d671830dd26266cb499d056b0a1ec34d5b3cc12e61b062fa3ecc3ac6b3ade1851ba7257d0dd32459c668b387b1ba64b3a2fa2c49e9c56255f42cdf)
)
)
)
(br 121
(br 117
(k 8 17 0x48c5f537234ad8f109b8b9b96468e59e2ce8698c928e6d85cc5ccc999254d3729eac848cdb17e19518a2c56f2f65dd4730e5cc7f85ccd397e2e467a8204b0ba1a5624e11723046897e9b8345372fa504f717d1c267468ab2868608708cf1a29b9414f4504d686357132a6b53719e1a9705770972de6b4df1772f6694c3a8e15317931a6556f4dc33e6199b3263fc434cf5ccbeab20869a71c22dd7304a9a567460aee2e53728e9e8db0cd9a521a26e4ab3e5ec6d93d584ed)
(br 123
(k 9 20 0x7b304988cc9a121433cc687b6542d65bc24ad2b2819d48d8d066d9d31691ad21066dade28c2b4368b0ad2a385f8db1e2a783c89315a2742620e246bce326674b29475e46fad228e5641af16c538bf5bcbba4661da50b49a548cb3ae60b4a9e65cc389326cb59e22465ac4da820988be1f4c98af17969d9f1415acc95ec06a2543125bc950d256824cb928c8f14e2c426462cbd88f1b4bf0bf30e2c49f08f1262c4234568b127ccf16f19e2fc5c84a89b14e36c5f91e1922fc4709517e27ca325c614788db3042b47882b45399348d772ce989a61b31be2bcbf05799a13711a29ca32fc11a214bf34523384d51933121d4cf81a6cf98d1a15ecb0ace1610d531a369a62c219e34d933421aac2af6b7835467cbf34d775cc36c6785ec852c26685dcb78cf34c4d9aaa082de6a85acd530a214c134c688282624b59a6234d533d37434674b393119e18229c5f8608bf1923c56748c27c5f85f99e1822fcc94dc142609310698cf05eccf8b61c48d344708d519533664ace0ceaf65ac5b31619236ade9186744a82fc1849f284ea9a62fa688674dbb1a1b4df30467cc90d364c0bac685f5d53446a8c933d372b535)
(br 111
(k 9 21 0xad226a094f1592269b8619e30ce99b2f6b394f167326a39e2015a67af6ce96159c77a8218233c59a6e6285acc38e10614cdb3a67af6b38c3ade64c30a64d9f2d69b90a1820e0ad2ad8ed1924c587067cd798d2deb4815a345696f4b2992504c397b6742f6cd9873b433ed99612de61cdb05ed9d505a71872f63856b0e18a31a63c4db6256705e56f674a98b796727c1a6d98c153cd3862d69384384c68c3b6638d6b0cf166768628d114664a6e0cfb3a5f8fb39226e2b47d860b0e13734a678c122c6d8d396662856cbc9a55a4609890538a333c4b9166982b2b4966708624b399d2f2b4af6a39aa29e31230219f56c60b3a182c4b0e5ed6715b51c2d63b8b797918a6942a44f8c52844ba2633a5f8b79530ce9791aab7953634b58a30deb3a5ad6733c59cd386a8674d527c76b1a384b304baf25bc61cc496b59d5b4dc08d1b62b4c1624ad8a3b2635664cc699f4dc59cad9e2be861d6731a64c634355671b6679313ed350b3b0a594304468c90b796b614ed19a9b8f11f65a53d)
(k 9 21 0x18add86aab24f42e656ce79461aa28c91953634355696dc15a3ec5cb6e6bc3556913c6bcad92e18b70cb492351ccf0d689727a9baee2bc18a614355692461da5f424c2ba46bb85f49a9bf246c49a762c1266a8c4a6a3b44d4c356c74c69d5b30a5a4868e15cc4d414662cb39db35437a460ed9aa919c22fae2848d893025f5a751c5a4be81aa69c4f92e3049515b3153758434a60ad65f848cd527a4d4cf67c5a45a4be90b05198a2b4788d52d2c4ace56ceb87549a9a56254732e69c604869614dc3342bcc68768d533417d182b2b6e38657ab25a426aa38768fb65d9f33d9353c262654952ca19d0cd5dc548a71413362eb3e768e1830c9eab654d9f4d433e9b85f59314e5dced1f65a54f16951cef0ce97e59c0bf674bc9aab483159f5f416926a6999e08699e69b1233e26ac49e2a78698b717d3b45a54729e77848cbea1a324a38f13fd7b1670ad98933a5a456c26ace85dcad90d624c167cd6a6e40613528d5b2d2b38868d5b3a1a71466a8cd1daa392e4c4d306aa8e434bda9e5f8384668c9434ff61c0d559d230cd3c47d848ce10ceaf662416636dc12fc6498735418a6a9e24d54716e062859b0a594ada1a708cf1e24d4ff0ca9922fc9a9de32e18d2f6868d562466cb4ac22f65dcc397d06d0b133cd527a19e61d3551c32a695592ce6149e86a8ed27a678918304cd1dad285f8d11da9a9850869a52fc33c918b66ab1a13e26a6943fa460fe608304ada6a368624c129e2d88689f3d216dc50c4982dd8d2ac2cf839a4f862d5932a584c49472d65f9aab4a6e137314cf8504be85d29ecf9da26a9e8cd056a6a614b2b1a19b33c9eaf65a4ef34d6f)
)
)
)
(br 176
(br 96
(k 8 15 0x5e8ef06d8bf09f2ee7bb3a07d2ee28ca79ee51d8b09f0db3fcb33743fcb98f74342fa6d87d828c5797e37c67cc19d67f8db3741ba3bc7b2a6132214cf8698ff246668a31b6d29da628b38b38e4a269b85d0771661dab3834c85ace3a8b398a1fe3dc6d9f616e2646987f8759da36cc55f459d6907b8b30e31eeb38c54dc9537407dace36cd296f3fcc51ee86b0a01665f8b735e53c67af658ce31f69b8698e351c0722dd3733628e34a51cdb3ec5a50b37c2465cc6d07dbba2fd691231f61be0ea69ad2c4848c6dade5cc7642545f87134d696943ec6d9232c61ba3ecd290d34c6494614f10d11e699262ce5dd630cd21a64af61ba59c3442bc4185b1c45dcb398577420cbf5a417719ac59b715eb49632e6bd85a54f2e62bc1f4cf28cb73dcd5)
(br 111
(k 9 17 0x62cb31f6d29670cf6242d266c4cace859ba1de43c26e7590f2fc519670beb4e51c2744287913221e54854a165f8bd99b1fe3ec42c7f8c3192b483cb2a28c76ace0ff2a4cd37443cdb31442c42cc4b2a1372ce618ff10b34a648ea2b610f69c9b97e064b2a5f5b304d7256731436c899c91b72a6a7889a6e14144d673b58503d9413b4c48811b619e3754f0768ef25c858e11fe3ec6d8ad8dd53da717b0598dd43c33c7f2d20ab21e6e8d32a6a799a0d31da3850f1f653cbf0c4a9e2cca08cf36cb70c51690ed56d7916634a6dc598674b71da62858ca31c60b75ec69cc529ed69fe3bccd0234d996b6746cd7917d3b57b0bd96b2f26788905ec6f5bca996b2cce144d3706884b8c0afa146b4a162ccd306057d2d22f6302be8ed44c7d4cab9e468974dc5f81831ed693845a50b1b6234fb09903fc8d5ec654d6ad22d27db3a6eace0cd4dc5a46e9f63bc56cc351ce51a521605199ec49b319242cdd1da19d1631a6db96e18636da70d09415ecc6a6e09d05b8db6cc755a4678dd59c3849b8c351c35a30cceb4a59ced3953d069a6e59c5a45a46e9a6a38db19209d2cec68891465b85f9c21926bcb78648b71b6b3a822ce0f7306a786cc62ad26356726e5b84880f6c18ab2d6518895a5471a51a66482dc62ad208e448b336cfb06359d09636e674ed1c25e5371b62dc5a54f05b9ba31236d6959ccd82ccdfad62dca98374b71dab38db505130306b7b1631453ccd14644c315372dc4dcc19a733eb58c90b71926da1e34e18518b2de5b99f5a56742cd5)
(br 106
(k 9 21 0x2463ec2dc6785797e19b3265ac499c2069af6244cf3b45b8af0e7867ace5e57b38d1305f9a63265b96f192858fb4dc0cf21a69ad61a5312d69832dc5a42ec2b56f19b29d2316b246ad8334b70934dc3946882b468a26b5aee326624b7b3e679c242c6482dcd33066e828c6696e31412a418990dd44c2ac518b3024c952fc9904731448b4a316668c934ced05b825c5996e729c52fc649f601dce55bc5d96e176699b68782465bb2a66cb586e8bc8fb2dd0f0b70e2678d3b0a1122744c8b91d730a16e5c92abb887b3e1125bc5c8bd21e374674bb9ad32a5bad22463741f6878cf17a5b9461f65ccbca6e1a362c64864b365c54f0bf21e58c56848c67a8212a1b5692e438ab49a2c4812e5c8ad16959ccf0cface5f8648c999b1b6324c4ad2a78679892ce16cb76cc0bf21e33dd548c418418918cf59ca7b6634ab582799239e1676bd6914608b16c5199e1721ec6e96919e87869cc4b5e5a4e99832e66145cc69b4ab7862569192a796ebd8cd98313e69cb98d69832f61772de33bae2d23123a6c1adee28225a52d2625852dc75cb39a708315e16cb76cc694c583e8cf98b2ce518fb3747a436ad2b58558a31bf1692f23ed770da9853163757b59cbf1ab31ad786ad7b1f61377a45e9795a56f0bcad22f23457735e69d0f48c2b4cf38467c19e369795ecb49730579691a6d78fb5ac2bc384c497b2dc3166bcaf5ac2f42bc5b1d73065e4b718b22660d6b5a4cf8db0cf1a65a4c299f0674cf2d25e4c5a4661469af636c6d5bc3eca30b49716942d273db366c19ec9a6ea79367b81c328ccf838c7299e5e56908366c9185e59f3165f8b744c59c0da5fb3e28c6d9f6698c485e855020d9b5e4ca96b31269ad21ba0991a66e8ce8d35a58928c1a51443c8cf28c3f2c49e95a4e1073c5acd594625cb389d624c98d2af209d625835a4b73dd47)
(k 9 19 0x1ee33c7f82bc9eb126943dd7143c67455ad26cc1666d93d1f6324eb374778316bbb4a54c779da342234324a09371a62826d8a09c25e875cc69ee3342d228ca79ee1c28794762c2ee7b85a4eb9eeb78bf1fe43c46b3a0e11521d6698a319a44d370d689f3ad0f28e599ba0d79a51927b8c69fe0718eb4f4899662bd370b351c42c4296959cdd1deca87781b63349eade5dd0f1de51c2a4288e1177334674dd4dda516f2eea09da1770dd2ee7b8a09fe53ca3b4a8692a0ef2f48781691f4f71fe51d8b1661ee34c51b126e86cc7f8a33861fe3ed0f37477b2a3265dc6e8599771de70d953b46250d1d42ce6cc7f8c19dea09a51131b6be8694bd02f4f71fe578d31463a90f0ed0fb3866bcb790f1d5c9042db31d4ce8f203d2f43c8693923661a4878ea2a8b786d90b2cc7f9370b49233dc5187b8af3fd6729e4a9ba0708baa08dd15a1c25ec769b31fe3aa1ac2814f28cdd2ce2bcff17617e59d0b1861467d86e8ab2de5a4678fb36c12a264a387f94f28e6cd8337467811c4aa1e16f2fd473666d9d60879a52fceb19a17e54ca09b60758972fcb38bb19ad69fe768ef31412ab48cd2f62fc17e709d62f669419a46b3a1fc5acd28d2af6b789e8469771d6699cf1de768c18c19d6334e10778b33343ec7785d4f50b43c2f62e6bb85ec85aee668a307685d5dd3d43ccf069cc597eb998932610658cb49734f4624b990b2d2c19fe2fa604bc9731a5342bb8ca9bb5bc2f62a4cf0cf18a2bc5dd6f42c618ff08796f12eb48cf3bccd0759e535e3fcb30858ef1d6bb85dc6190b5a57b674216698d13ec5ecb996f63469d814f5370b786e9fed690f1de0eb21e1dab7b5a5f86e8bdafac1a9e0098768955040eae689530d6f43cdb05d96f5ec7d9630b19465bc5a4bb3fc5bd4f59c0c319eb49790d35dcc9983366758e30c19933acef51ce5)
)
)
)
(br 106
(br 181
(br 135
(k 9 18 0xaf132da9956bcd496932616e91834ae499e3ec17e69857965384f719f5a5772be08936c08f2c5b734a1ba6d9ee22618a1c2314868fb6a4dd0db9ee91b0e1a6394624bd89d08f6dc2fcb995e7baee0dd246c39f734e5655f61433c7d8db30657c61cbbb0a98861cc99235bcaf9a70df60c37ccf0a09a60e514627ccf16e23cdfa263ed7702741c251a4634da52fd0797304a8ab34c5db5e1b63745b89f0478b734d2361c6a5a71132466949ab3e16e64c898918b131269ade7bb160b73dcdd99f04a8a30fa44c6d89d3062bcb72ee04f88b62c6d96e3242dcad0c596e579ee6e8728f106eb5e0f7505850dd57dbb05cb163ec628a32b2335a50f758ccf02e4219ca33d4119237478a62cb8e499d13e15a0dd434479c26989d15e0d60d333d6939478830ccf13516e3d9b337c24ccb833cb915a25427c56899374649a61a62ec4984f89d176b484f99e2bce10ad4d4f703dd0d11e6986f96e0c59875a4bf384cd0dd016ec99baceb16065cdd675935cc0d378cceb165cd9519d0dd34c72d9726ac6815e5b84a89d384dd192c287d89108f1f6698c585fb0a70ad2aca6e0d317e394c48f10729a62cac49be1be70b0e1c22ec11e708e534d771874dd5b)
(k 9 17 0x16e33c5fa2669d8506199f61c504d79a63c43526e8f157c6158d0718b361c679413ed67163226b7832a624a0af63c2c6ace5642f6b785786dc728af33c5faf661c2542447295eb78e78e51ba0be0bc589c11c233c72adeb49a608d1a6bd8c9b1a2be384ca9891a61b735eceaf61b72b58d5bc27dbf37c0df17ece827caf9ba505675ec699c68986f8634cb9a6b79632ce28cfb4dc61cb7856cda9a6b4834d9f1464dcb39693ecbda8e0ccb0e625670b91c2a08e88d32e271573177246246246d497161c384382a0818da96956f61433c7d8d316eb98cb8c3848d6f254719a63269aa6e0ce989375871cb7856763418b1f6bb9852c64dc9197e0c9a6a34d372ce6789b9be1a62e638465c70a82b38c3a8ecf9463920fa22675c69ade2e26a4c488d6bd9d0b28f136ad78ca8b29951653758961cac86f997505670ce9ba2ce5bd4116f75c5bc6e8c94dc6fcdab4a1676bc6fb0ec2af636a6741a6c48e10c907d1bad29897056f0da86336e17a0bd6d48f12a3e63249f62c10edd9f669862dc134a382c49c20cf5bcda9473de7cd7b4dc17ed285fa6eb98385b7136624bd82f4ab1a632a64cccb123ae71ccaaf633a3d24ab4ab78df844d9d5bcd797b61d855a4f7)
)
(k 7 14 0x11353c16622d134dc5a4459ee18735ebd96915eb384e993053dad2fc7b985306b48898bd969304dd0b91eea0b8a1a660c518518d359c61c35abe2cc0c508e5955b10ec395f16f1665ba1e0a7b9621c5b8bf304878b387d2cd130ee8d35a453c699e2504f736c16f2a658c78a6e694cf02f96317e4696705f9ee5ecf13044dd5b4d43741872de38cf76741b71f6cdbaa655675a42e25bcbca6e61cb4b2656d47)
)
(br 111
(br 196
(k 9 18 0x59cb7830513146618ab1ee2161d416e2825a5670a314267c7d9ee6785a4c3b663fd0b654850b71b333ad384e8b759c30a5b85bcfb59ca3861c5b99d13a6d90b1864bad20db1fe51c9721ead83fd692f644c2fc6d8c2b4e16ec38a743cb314f16e1130b22ccd31e2b394733c53c1c61468596e29e5eccf0a330d670578992be187342bd9862a56744c44cbf374e5053dcd33a6158307d44cb3844cb38e52dc57c5f567142304c30be96f59c7b99e1463dcff3756517d2821462ce5f9471e216e3fc136589b630c975a425ca38859a61fe7890f56c28e1b659cff5a4898674db17e30ad383bb0e56c53a1e598376684a0ace6987f8b33c48788796e51ccf0ff04c9fe30cb18cf85796561cadace5182cc4d887146b597d01242a86d30e508de264c317d30e8583057d2dd1300f6bd965146619323045497e6e98a0a134e59c858ea3fc1fe51c5f8c305f8a736c7f8c325d690bf1a643d5b07d8ff5a4bd836dbd2f669d0f2cc17443ca096e59ca399e0de9620ea57cc39c21f4384249ad33a488b95a5cd0c2822875194a9172d28568618b31fe10a679322f6114a9374e505ec8789935e694cf21642b2a16f19d35ec38b95a459c4696b0469a27f9bab2a7a2ce43c9e88799e1670db1f4599e2ad8858c31663426ec5399e51c67cef0bf0be99e898ef1fe9b8598679d67d8e68be8618db3ac67af253d0f05bc67d4f35a4b8a7a8e5893710e3064dcc319e15e304d98598a333c61ace186174bf3c4c506193d6845085f45f4c54dc5f4629f633a5e50f33c3dc44c1c4e18b133c7fa6e2fcc10a11675f55b2b535)
(k 9 17 0x34c3dca0af643cca8b395f10f34a6186198234c75089af643c26e878ef36a3fc3fd67042abe3bc65504ed6145043ec51cc19464f82a5132b22fa6556728e678b70a32c66485ec4f91a0eae281344933e4c83353718361d0f30c43c778b316730e67c7f8ef21ea08282ce8ad5ec7785b8cf15a87986768b13142f6598dd2d21a54dca396738437aac8d2a2659cbd99e0bd8b728e2f67f8d99b6ec8fa8bdb2a57cc3b3ab483fc6db3a2b4f1100947302664ad5f410f3c4cf30a4c5d12c418a57c7084f42489968435eceb02bda6e21c57c709370c39af2be6e8f11a65f57b59c1c328e7d59d15ab49313bc15a0ad2f63599e374374c54dc0ad132b79ba5b93143cc30c69fe2f6778af9a743c1ba2ccff61c1f69ea6e30e67c7dacea09ca26e1814f4ed18a0c9a1e44c604768e54f53728e33a7b99e1f6599310f72fa2f66546a57d386634cf262b38cfab69a827a27aac9fe5b862cc1b0e8785bc699ba4d4f7067460b52604ca9875ec7d98d59d65)
)
(k 7 17 0xef1b62dcd3034c7b95f5a4649dec289e9131a616e5ec648db3dc4dcbf0b19465ecff0519f61927b8bf1fec28b48451692eec290a6e8b487f8d31866e95a11a3dc3bcaca7a6687b83d89f19a7f8d31861ee3fcdb0dd6150d0ef19e3fced06e9fe33c788bd8ff1b6768be95f26e70cef3141c12f651ced1b62bd1305dd93262c68be99767cef17d1dd2f4f74d4176c39590dd59c1b63fcdd26a2fa614c393d5ec5bcbbad27b89a8c53bd65)
)
)
)
)
)
)
(br 180
(br 146
(br 123
(k 9 26 0x6dae637c6a87d97d18325e12e69834cbd62c40b4a09796e5e8815cc694beaf617334cef5bc0ef17a5accf1e619d32ab79853542857334d3705bcb89991a2668bd6743557b2fab38274c28d5025cd567cc997d0b16d45e9910bd6158926c2f5a50e32dc2b4468bd34c7e837a6249b31a6a8f31de3f42ac5e8930b211263c389b616e2c4569e619a2d42246a97a2b47799e15a609a618d1b62c4be9a61e63557b1de78b160bd156da85eafa12e0ad12a24c439aa33c5e8db23cd30e30970b91a2c48ad1626996e1a636cfd6bc5f436c7985f537156c5851af64d8798e32dc24c719de3f46b0bf1a66144a8eb0c10d3102668b50812b4c299e1a63acbd05b99e334ff0668589651de5e9a66d9421563126a8eb1be38c7e86f8cf1b63bc719e23e82dcf31e934263c3446d8bd5f45f4c48bd614d306d97d34cf159d4f06d96534c4dccf98f2de2e66d9de5ed3d12f58c38c7e836cd534c2ee66d7d31a3f5670fa09517a6ab16b086685d96b3547f86bcc3b1a6d8c696b1be0c49714bd8d36c7f93d58c6245ecc0ab210e19a2b45e96e2e21c4c99b62e233ed28eb3cd4f16761c3045b8bd16b594b39a15bcd3028cbd2ca6dcdb30637c58d6730e1b72dd772de7d8668f3ace3fcb798748d43)
(br 119
(k 9 18 0x3cc6d857d6f2ecc984b8a1abe304559be0df56410a2b4cf1e619a6da9e1b6b08648db19e5ed5f34c2bea19f60f337c30aa996519e1c418ab292f37c3345589518233c594668c137c564608df2be618fd1834bdb73245bc6755f0b795f5947e8a19834bdb75ec17a64825d2f564b095312f38ea79d629e2b2619831c63acbf2dc31242c69af61c630cd59be0e097b30c64ba66156f173023466b3ac59735bc674ca9832e664c32609f64c8f33c39e6ec60ade5ccc334dbf0b737a674c997d1e68586456f3263ccdf25e1936fc64d7325e75ab22f65bd6104bc833ac668df0c934c7985ed931be2bc644668592b269b160cf192c98eb1be38c7d0648cf64c624d312f3ccc553c64c648f31935642c4654cd0cf95f32a7e8cd324798c18f364cdf1cf19263cac9d6a9a6e36e2bcc1866ade3ec17b2bc76c5da86b79a31c6af8d1ac226e3269797d0a1b223cc5fadea78678c954c3240cf64c5ba9e5852f0c99929e8bf3ad77)
(br 127
(k 8 19 0x15950c3955f040aca4bc519926f8594df306bd8a793d3ac35e395632de06895628c4595f0ee12e2ec204ab146539be16e2ece30b29be53caf9b629e1655fcb998350ceb32419d19e624b796e344eb1591d6718dd989395230648c51c636d650cf99137d5f2c27d8f16dc15f1e22fce51925d8cf2c62f650c788cf28c50cb19f63cc314db0b13862eca197b18d53c3cc5ec85963286d799213e42c458f1166cd858ca1ab26ccc49613ec16ed590b57cdf59c0b356cd115b06259337a67cb1ab66f83945ea5e234ac9d62fa564d58eb53cc51592c65b8ac853c399626fabe2fa68c498e35ec85a6e2ca2fc7d8b512618937c518c49c61c6858beaf65bc4bc6d9d6a79630c19a236c67437d6730636cc51652de37cb3abe1be2fd0b56d87)
(br 151
(k 8 19 0x59a6e2b661ca99e26f829c1a25f8af59cc38674d1624b88a7b4a6f98a0c39926f8b550c2a633a6298512e12e29c1862bc5689b56cc39532864088b324df3f419a674af0bf0c394eb39b71e26faf618a5bc15e408bd04b97a628be9852e459b6e16c5f8b183945e8c91865e4bf96119331ea7afa2de67cde98f2fece98a17d31e5bcbf8b72c654cc93f4bda6e19230a4dc644c68f137d530c29932f6649431e6a78bf61c3cc5b82bd651e2a19632c2bb9d60afab21c47e9612867280f11b63cd8d50c628b38c916e36cfd54c5bcb38c0a86ac96118d1ca3246d836c5b96f19f33d8d2caa9abe6f816f16e37d43594c91ca33cb086293d564eb3ec2ec6895f2c630633aa19630adac630cb797e57c25cb18a51a21465fb0e0618ee33c8118a345b737c1672ca565433066f9f618716f1166495e09714e17d2045194f2fca18fb2c2b38a1b0e56cdf3cd0b)
(k 9 19 0x668b734cf31b32ee788db1c616f2dcbb9d62160cf3cc6d9a625c558eb029c509a6858ac9d62f65f96e1922fa3146a8c91e21e61e6698e32fc66b3e10b344b298564438267d5b36c2ca3c4db16e2f65f9d6c384e8ad94f14e7e854d9527aa197b0cd1fa13e5685f45699e6283346291e688568fd192314a734c29c13a538d11045f4228ceae2344c50394b889f2c454ca31dc25c5b8518ee23cb91a22a6324ac94e69a161fa0ba668c10568cd5642e4668ba19a6d8da08a2bc4f8db01ed5b29e7e94321640992036d5b3f45b95313a42cc9182c29422de5ec15a5386b53cb08344c556c614ce8688a55f40fd4f16356c674ca8618a530ead9610a31a6a7b420cd2c253cc6b422081b4e997b0d31e6a7afa674c542cbf06cc6d13a18a345895f46f59d31a4f4655532865ecf10c8b2a1922b437abe98a10b18a588ad3946aab2624b0836814a8598a36c649fa1a1172c38c1635533ed6709718a18264866852992c38bf15b0fd19213d23c53ba66987e8c954ca1ace27a3942b45b8e5143205b70b28e54f4cf82fc649b6c8b0e19f50c09f67d8d54d673ed5f37c5ec1ca6980ad2bd6f2c6618d51c6ac85baa67d8af88b10227a678d5312584366588c91fa5655337c15929e5b9a62e654c2faac9672c257ca7ade67854ca316e5ece342c6fc1a6ad9612a6b39a33125fc33448c19a91b7e30d5b0c55cc3156129e09f1a2ad8c6aa62b6565672fe6fb3e153564a795b0cf97d17d4f427d5956cbf8335b353cdf64c0fd312c88b12ce6f98f0719bea78ce97d0c4b2a674be9beadb0e27a59c918e98cd2d62b49e97d2fc688c90ca99d39eb38cd27a6f86a834c5b99a5f49eb4a18b33a66a16ac866ac20d3634c297d2b2a7ade7985e8c91af6445e5530d356c37e69a7a048cc533c528c90a36459d27a37c33a2f56f34658cb98d32fe6186996e54d593ad37)
)
)
)
)
(br 158
(br 114
(k 9 21 0x21656cac9471de2f63842e931038b4a614b398757cb28c396556ca3b6215b6bc57d8b0ef4c5c51590c357cd98c3a263fc5045f9c23bcad06196e59c59d871c126230c858e10ff59d5b0589de3467d97b51d8910b21e3bc3bc569310ad30d5f10f56c2fc61a8e1c20b3384fb1fe0ef30cc39130709a6db9a557c72cd598b59442c87ab6c4b3a3463840b742c778e126eac95b5fca3b2605f8d32cec49c233c34cdb0fb0ea26e708db0699f6b3a8228e59cc315f42c2f6718d307b1c6bb8b38fb30c62cb387f9c21a62e87316a2162fc6d97f2be3ac2fcff1ded98714da9a5294d685d3aa3847d8bd2ac43c6d8e31de4aa820fb1d67087b0b3ade37cc351cb75841de3ec69ade58cbd8b78e30db2c268d4726e26ea08316a09471f6708b1abe15f2dca38dd624ff18626e625130bd85ba6267cc33bc3fd6537d6b07090b17b16a30c7f8e159cb9b622b410ade8e9b4a2f42e8b50ad1222de7d8bd1d670830c3e9d637cc59675ec5ec76cbdace85ac23bc64cb990b5941764dc4c4428a70bd8fa9b85d9be6783e8a736c70a261be858ef2ce21e2dcfb1d60a730e8053158d5f03ac678cd1865b8b795f1de6fa6e0559be58ce11de5ecad042d0f2cc788d105b99e3fc7795adb85bcfb16a57cb197b216b38b78b7ae667448889abe38abd837a67a6e59d0b215590ef1931468595f16f59d5b4bc2ee61cb99673ec2ce6881dcb1b0e5fc57cac8f11f6b3a166f830c6e8ab16e859c60dd1722cc5198636ceb0d31b61a5470689f61be4bc2bcb730c859de16e59ca38d7857ace14e51c312594d1326274b73742be5b9675046d85b9723c4df0b928c0ad6ccefafe4bcb398d58c51c5b9d67fa860b31562dc5a9a62943ac588b72c656cb390b1be29ca389894114a075a8e399812ca7d8b73bc5bc4c44b8df1f6af96514e15f58d8743cc30df0df16e2d4a38eb34ce10df15b2be0af2dcc343ca38bb36cfd)
(br 194
(k 8 17 0x59cb798b4dc7b9e657c2b657c58cad9656c459cafb1270a5e1ee0f734a304b721609d3d25d9a53842c6759131f6af889a821d643c8596756d2f044c429834bcc993e2be22cb3afe25e305890c331214a324cf93ea08bf95f5945ad63085acead8528b71a6599be6e83bd3730e36c7b83043dc759c21ee3857b1932e677ab21763acdb8cf1b63bd5b0619d63ec77abe9797a077897b1e60cc91c221e85a6e2d619242cb58df21e3bcd30ef1be718634a516a21ec3986af82cc859be12f42d5f59c1ba5fc2fec38e316e6f92f0c917277abeb289b86f9d335e4dc7d96b57cb3ac63dcfd)
(br 178
(k 8 17 0x17f2b61b164ccc85b8db06c59158ceb1f633477abe07da1e58c778c9b6e5b8bd85ecc162cc899d3dd592b69780851822d4c9189384b73ac16f3126e9d66d8a72161921823446496e0eb15e304c91c2bb85dcb7992668bb9a677833a085312759ba3847797a1c664ce39a2334b73fc5cc316d2991324a087596a0b764c312305a562cc89ba0c15ccc097b33434a312c58c92dcc8866b3a3162f4668a518b33a664c916a60ade066992ceaee7ba8632262cc48ff25e1fe0e5a86344979827b99a5fc1827b8f49debb95b3cc186609911870644b730e57cc590a38e61c3ab12468891823226f4a534419d61c5b8dc836d5f0d32b257c8d2dc316afb0e6890a1ee61c234d134a6099a6f82d47d99b30e67425e3bd9d312ccabe2e67b8304d6aee37c12f5cc51977664f750c3266d95f56cfd)
(br 90
(k 8 20 0xb085f8f76942e82c94305d96f1f63acbf03ed7d6947095922642cc30ac9c23dc7599e978699e61612be7092f18651cfd0f71865c8d88ad28678834c61b0260b5a1a51fa648bf08d3046684bd7b34a6246099e15b3cc5bd4331269b3205b9d63ec7b9c2334678d307d96e6e85d05b8eb584850ff0f72b657d2f6244bc4c4eb216bf8978fb19e34c7882e9893dd6b0619d63dc85816622450a5e2acdd1c2334ff50c2863dceb1ba42cc12f432610a3acf351cd10b395b6c459c9783ecbd12a28c5ecb3316d2ac20e14bcad0ad8fb1ee33d2f332608bd96728e58426e28e7b870a5e4a86b4c1665a53cc1e9306649d736659d6108534aac8648f351caf8b39631a257cff50dd5)
(k 9 18 0x12f3bc698e308792f1d42f662cbfbba764978a18a1a5eea91a6088589b90f28e4687517b31a62dc55843cc6d8c914726e4bc6d88a1e63490a2ee2cc5f8428bf1165b8176af8a12825b8505613dca39b630c192224a18f115e5bc6c4b798225cef21e1b67b99a0ce93e778db16e1deb08758db1de57d4334c57c3dc858eb584e12f44dc7b88d1371c242cbd8eb1c3226af9770eb58c7b95b4bc1d63054714643c9798b58416f32660cbf97b2dceb0bd16f31228ca39b67b90b50cdd0c694733443cb93ea1e63dc878ea16e51c16e42cdcabe51cc306d947604c10758585473cc859a65c8af9371ee70b5a1b638c2bc619de1c65087181a67b8ef15ea39e642c6d982cc9fa07ba8660cec95a0a19ee42d2f07b8da6f87b8e14dc879fa286674669f10e10ad634368b39372146697a34561029cdf1c2204fd07797b33a669a2177764ce8f706d8df3423acc93f4689896640da334f706e8c950ceb2f54703bcc087797af695a2162f4192e08ef2862f48795ace8715641c27e8798bdb3a3f4cd038c7793757c57ce117256cfd0b19c63ac6d8f72b66092a1ba3840c94bceb12f3126d8dd19a4283fd2f0db19a374b70e11de4782dceb0b728e6d8dd19a42ac206533c668624f728e30cdb304bd12f1be25e37ca107797e448a19021ee3e22850f10f224859371e61d31362c9927e82289b1c4c486d8718f7334c1665a51372f632271c9b90a0eb5ec9b8ef43c332344f698d4bc879ee1c41ee6e86e9be3cc7ea8e5041b719a5ed432f467c759a2b08719590fd1bab787e9d61b6878f70ad89d10a2b67e9ba1de3cc57d7b21e3f47b99ae083da3346490a584afa5e51c5bc3acc487f90a6e8c319a14e64a8607ba5e30cdb1d66097a14709790b4dca08c91124282166f94232435334131674bf92f334c1665a5714a5)
)
)
)
)
(br 126
(br 178
(k 9 23 0x5e9b6334648870b7a86af8c2875b22a798321e33a5cc1922de6d8fb0fb5cd2f1913bcc5843c625914bdb719125e62d5f54c37c64dad19361432436db71de37c624d7ae2c88e39530c91b62ece997f3ad2f53cb715f06cc359b73166250f645530c2a1ead83edb51856bc34c64cdf35ec88da8d36ec6458953c2b6c8b061e606cdb532a625933b66d9b73ee5ccc58b998b32229e62cdf3ec6ac6bcfbb0a1eb366775af644eb1e6a986c4c8b5eb181d637ca798b3ec62aa6af83cd4f2e6a099d4bd8703eceb3ae5ac19125e758cd324644bdad6778758644c93bd5f50cb18c88694c89d697a9e0d319a3bd4f33a87aee3161af1bac8b0636ebd84b8c92f6825730db35a1bab88759e52f4b98ef036c5d8df19a529de354b9b3ab78cc8810eb1aa34cbd0eb3bd7706d4d79921b6d68b20a7324668c106d946d68da0b128cd68552041a6fe8538b919a2d46bcc90c91b669b6a134bd0978a198962cbbb6a134192da9bab880d31dcc91873666f8fb98d6bd932de0b796e7dad6366182eb837cc39af64c799fd4bd8b0df142c4b0aa78c88df58c1b6c88dd037469bae43d8b05b8c69bec99f6316cda9e30225c6f879d9362d8704b97150cc48c98df6156f54c5dcb898330e1ad3da6dd435cc5cc6dcc99995dd9d504f7)
(br 194
(br 173
(k 7 12 0xe08dd8df2fecfa1e53c5ad910979d648c7182ccf31aa6f8708978b318a6fa1e1a61931be26c55a5e6484997a7788783ac6f8f1ad6648d30bd355c164418a2ccdf1dec1a6e0528b915a314c90439622246a9a61bd30c648c49a6859be48d67)
(br 175
(k 5 9 0x19f1b62dcc392f12f07d8eb1de97b7ea9837d9f25e54dd30e98c498754cbd9be4dd6706bcb771d6f)
(br 177
(k 6 10 0xc48a318959c6d86f86259f59cc09ee2dc3158f30e30e4dc32436c6eb824c4f74bc0c537c67cd33029b98f0f3a5e42cc8b0e0c13ecc08733dd0f)
(br 176
(k 7 14 0x51a6e36c36663d371b662cf7063d813dc18ad99beb39089b70d6b1e5f42f58918f2d631e6f59b2fa62454dd762c17a528c10d98df67cd535a7d9ee1dd3dc036c970a6c996b1be2d5b33dc519f6c88625b71e63eac096f1c3056aa627434cb76ccdf59d4f)
(k 9 21 0x5bc19343cdb1e71935bcfb1de9781b46d9f60db63cc188f2621de12e2ed9f0db4c4c5b2609536d8120f0db3bcdf4bc3ac6d9ab0b926223c7dcde86d8f31063bcddb3e6e4cc94ae0ade7b872d9106f9f72e65d9810e5b82b782dc2ccdf316da9cb64c2de36d931be25cfb0c932637c2b8db3ac3ecb79e6978354c9b9a1f731ec98df3ec3ec4799336c4bd311931bec59ee366356978e0b3e32625e7d93171c5c4f5b5e33ec5b62c38778d799f3fe18a6acc5b0e1cd316cfb066f864b021de25e6347797633e63cd69b36fc3bc758f36ac8582f479b8a3240e625c779a637db331e7b81eedf8df9e53c6e3b666bd910cf9be3dc7790b60d93031e7b99134c5bb2633e64cdf6ec6acc58c19ad2e662c64c58b9ae09eb6c5370fb59c18f162b7a1e0bb0fb3ad6f4bc64c978df0f331e1e681c6f8b136d6f3dc4bcd98c1b3e63d370c79ee07b9f66d8b51a6b7acec4837d370bb1e63ac778df64c2fa2de6fd894ddb11b32fa66cb8afe1be4dd870db85b8af35e9b8ef2541c69b8649de37db32e236637c37d7131ec3b221b3316699d71ba48c2a65ac775ad43c1b743dad3bc6ccb5bae5b9038c7b26c39b61b32f654cd198b2dcf196f09bade7986d8dd1a66f85d84d9af1f62bcdb1e63bc33ea99be1aa324dd19f17a36c530bb2d437e698bb0874dcd299b1b91af33e4c5b363c951bf1a5624694c6b362dc21736de563cbe85e90f3022846e8b56b4c1063c6fb5aa997d336c3b261b31816fccfb1e5f41ba2f47092a12a2742c9aac4b624066d41c2528b52c462464cdb96f1be7d9aab59ee016ec787310666cd5083176708d7825da518716ec79f614261cd7883324db0db192374509be7b85f44199b3246bcdb3ac314418db1ca37cef64c3fa5d9810c53ac3267b98136c16e324759ee7d864c5b9b6394ef0eb1f61ba36cf737d530294f726e61c759922d47d9e69786ccc78dd37c1be799531769792359d4f)
)
)
)
)
(k 8 20 0x38235a68ccf99917a9b8858dd99f36d6f53c1be6d83bd2f17a6653756c1f627c6187919a374df26ea386f8ef13725ead98b60c142668b9050859335991ba5c436cbd0d68b24c471c9795b5c428e6d8b91a65e98a14ab08a3961097a6eadb3ad286745786915a6f8ef06992310f36c859623254f17f2093d2a7ae22ce1be3bd4f2e25c85906d8ea2b4bd17f2ce3ae0c0992c98f34bcb3a9e17f1eef18978c9336a7ae20db2e24092f0b2f48624a39b61b6708a798d3acbd2944bc1b61de66a9e3acbd18a16b3dca3ae2d29630334758db844a55843846e8bd0a79be1e4b88bb0b10b21a45d97a6299d505b515b28266595069a1648c718eb06d96733a588c51722be0c579430ea797f6d46056133ab398342cdf16129e56c09b2dd4f1ba2ccce98b2c257c504c1ab66da1e2ce2cead8fb2be53d2f15b28e779ca15e384508b38dd18a729990cd1d65e856ceb2163ed2f03ed7117ada9312ce5842f58b3dcb5)
)
)
(br 121
(k 0 0 0x0)
(br 106
(k 8 17 0xdd5fd0f113054caf98d37cfb226978db86f8b318636ce3afe2e65fcc997b5bc33a6ead60e12de97aa657c57d4143c0db9a25c4dd19a6f833cfb246b7837c7dafe5ad0f034db743cd594325eeba9e5b86899d31a36c0cd1c644c27cdd37d4f2c61bb3226fab6bf8709415ac2a653cdf14f3ec85a5ec38a78a7a5e50d7705b2c60e153cb8b4a5ec2e625c7d87d8976dc16e5db5e36e6da5e0fb1b6979bf27c3241f93153c2e667460b4a3256f50c5bd890c296f5646947da8630ac48979595cd6b15934a634368469922b227cc137cf7)
(k 9 20 0x162334674c196f19a7f96e53caf977053c5bd8d1f436cbd0cf0fa0c5174bd2fac48e3900a1e2fcafb3a33a3bccd2dc4c429ebe8e2624ceb0e14f1c4ceaee18a7f4c48ac88d17e56d9d1b133a56c5dcc39132fc988ef2826690a9786881a66d8e11867147118a675870ad99d61d891a336a6c4bc834cb72862fcc3b3a33ac691a0ce96e688c50b918a7d8fa0fa0ac9b15fc978a19a62fdb50bf5e4850b7be25acad95f286ce99a6f8ce95b043c518c98c317f32658ceb18242c7fb6eac8dbabe1b7316312334e11f6879131b316f614af9d6a98a9a9e5b84295f30a67443c326609f628c614eb54c3ac538fb1fe42d4f61c29e42db133a305770d99b11b12b2d2862d595ec710ddaa658d8933a098b261b6c498553cac97b304f74bc21631559146624694c885c4308d1294628c1881394694d18b88d16448571417f215592a65bc1a6e2a9ec985fca791a325b11711a260821ebf9a55659d06797f2deac94f5ac3fc898da99d30a60cc8b6ec496e1a36b4c8856ca7a263b266991053ca9b16d59ad32297b8a25e56cc11311f6d899d10b1a6c98345131fe60cc8b125ad870812f607133d891a67b9be0db839afe7590b0bd9c61591830ae97973182db9d67f96e0648ff17f3227590b4bcb75bc0b79d69796eaf84bcb71a65bd4f0529fe57cb785bd4f18a25e040889105b715e668a1171304629fe57cb701c4d118a5b99230cdf04197625c10e6ec5e9636dc6481d4528b51c5a519a5b826cc49b60dd8be6d8c962cc10bb1463fcdf14e1812e2634dab161a56dc6f993624d886d99b304b5a9e1823763341c5a5103b9a674c136c6bce105b9cd6946699237d6f3dc326ce8c18ceade304eb14e16b1c45c4d886d19a6485ac952e2609ee42d7750cdd)
)
)
)
)
)
(br 135
(br 189
(k 8 20 0x3fc978f70758e130a34b1a8683dcd7ac21ca1ee7e8df322beac60cd9ad31ed28d697d0bf87298667da11323f46fb4ab1ac21ca3b47e8df754e29950c3624c2a7a2e26dc3ac77b061d664d3d18318a979a71855dc204779ee0996c45fcd51fa37d6359434c758fd12f594595630ce8bba5e332615632fe30ac4aca1b730e3ad2f5f45dc6eac29eabe1be0b74f46a8c69a55956125e5ac3422dd6309e9655bd610b2ade2c6bf9aa20f6bcbcb2617f5bd6b16f18697b4e1612dc594868d28d7a7a31a5950d5856f71c3bc34c8685bafe6a82cac98e536e3c4d099e27a75a5ecb86096530a1653ca69432486a7ab7ac204357334e5e4bb156c9886ac6979eeac8b08ef1d62821314d4a0ad664c2f29a8cd37cac83250d584d30df0eb1ee868778df3f5830df44d4f)
(br 192
(k 9 22 0x2ee29e395a5312b08c89132b26f95f25e2be645530728d2aca6156126256cb88ad2be564a98b296115f37a56c709655652f4341371fe548eb65cbb8899be34c778c4aa6594ac82c86e8b725e7295b5853d0d09bb56460c5293124636e06d8ad67476b5e60923564bbad62d6b2891b124f430a4f57f54cafa6a1774d4be985386306b2834d6548c0c3b4ec892f1eec297154c594c48594db48cc1ac212f614b8abe30a5f55b17f03727797336da730ec29770d30e197361cdb56c1b6c2989594b0a7a7e861c64c7dafe1b64bd850c19a764cc2b225dc0dd6d4db1c27b87ba6e7e85945959332e5dc9b9faad97d15b6249897907eacab883466d8e54f44f57f26e9a819361cfd2fe9e9710fb2f2b28b28654d2a7a6157f26e4bcc497112ead83967e97f4f4644bc8eb1bab2b4e6f8c797f26e42ce798904f52f30a3f57756d612d61855955f069c60bda9a9651af216434b2a5e2ca4dcc290d5ac4bc9a9ee1a656c7b90b21ab099756563)
(br 195
(k 8 17 0x58c6ab2a3b475836c919fa1893f421a6a46f9b53f4caafeb1869460ce53524c4fd53d7d17f25ec2a825e4086a5e4c5b15fc193086b26da8c336cfd262c884bcd6b261833f4d790b644bc836cd98a7216d8afe1916cd89037a6652f18ac286e8a52e672d912167e85fdcd1c5645895bd531851d61faa086c52f086a5ec893132e62cceade6255f037498991624df153246624c18d33f54f17d0c4b227e97f56d650609931d64c57933a2461be31abcaa63fd7f113306be971060cdf5e4c2ac657c19136dcb31237cc18d32e20db615532be58cfd2d69a82b52f10d1be4d43b66ace1a5eaf8af86f8e521a54d2f58c0599b6d8837c608cd1ca52b32a982cc60b6218536c72b3257d633f41b6324668df05991e21c5b8e51be5dcfd58d410439af3f498ab6b281be36dc3356978d090b1a60dd1a6988fb21aafac62c66255b5f53d)
(br 198
(k 9 20 0xb998b26218335a37a9796e69d610de9774bcd51932626f985161332ce82c2644ceb4a5b8409a61825c54f10b3845ac6b52f33a5c5973121be25e69d8914e3dd5317357cdd06da5e0c15ad4f057cc2a5eb2aa62e257c70833cb722657cd0a5e1932dd7f5647846b4729b7624698ad0918871a6b286935425eb28695041652dda533a2b4979c25643ac3945aab23055f5850d037cc1156b28858e51beac9412bebe86a89797f1c2ac833ca91823542a4609a6384ceac27687084d10d246b28c497d282704594bb9411714c4d305c4b296135e2cad396e3dcdb0c29b66f90b19312a5c4fb60c67c1612cac99d72dcc59b734e6da46a795f06c460c97b0a645a71eeb297754cfd06099d1da4dcdf3160831a6609235ac3dc6a8c4913262614df0be9b63bc3f8ab3f4c899d594246b5ae257c3c464c8995333c19733d9310d2f2918675930f148cc15ac1a726ee699333a5e57f37d594d41932be44d2f564c2856a823f462415f6b46690d1823499d6947d4188afb3a728b5584a9a7a17f06bc5bafe4d4d9b4eb29710869fa6256117f26e9eaa665c61457cbf8e10b8af26147886086db2635e78afe9a865cd98c15fd653546bc1c26ccd38c15fd351a73226156537c384bf97921a57c3950b4bc3aa5b8c12164356156417ada9950c31a6728b50fd07b9fa4bd710971d63dd6143426437c78a1634c1ca5b867a163f5614f4434708cd17f16e65c7b9aa37c18637d913f56550563)
(br 201
(k 9 19 0x1651f62fa0f760ccb913322b2ad6226594df01c4f39a536c65d231a6609fa0de9aa654e89650d699d0bb15615c5bb7a6fa6e9a8ef0d526e85997013286afa728d51c569433a4346b4b9bb6cb995594694e12169781ee3545b8ad199392cbb3a714ca8ce99132ede8dea1a9a8ceacab5ab20bd0db1c2348d29da7e87eacaa083dcd3937322c28e48fd1da1a76b5656940db6943dc76b0a868bb8f734eb2a820678db6b4c7b4a9e83047bb5a1ba3944a8c14f4b8ab234e5dcc2a16b086d89e9be3129780c14d44f4e2b12c297f199645652827e8b29353dcbbaa62826145f53d2b23545841be978fd2c29e82ecb59891a6304cf1d686a6ead84358526a3229e86456f2f225ed78c8afeb281c29a9c937c0db3dc9bae6614bc8b29c242d2f1351ba4356b07b216435615641b6b0860c7b8db0b72eebf9fa06d8d3754fd6457d03dc6d8bbb6a7e8eb1bec88e59ad5fd650b28bf991216978ad2dccb8d30db1ee34cbb8e53f42de63c2dcb7b5ed29cf1a63ec8690b5853d50415927a978df16130a2829e9fa9b96556d63)
(br 204
(k 8 17 0x4bd7d31225ece8564594e50b29632b2b59c20c134cf73542deac9892be2ca2ec6dab697a1a32a3041955bd592f2979da2d63b434e2b42dc67afe6a8d78d099d306bf9beac9852fa17d5ad7914f594af85fcd50709a7182bf9beb186a9656241826f8734d69825e56f30a625534d4060b4eb18e51de42d59076b5e3bc8598b54caf95b05fda70fb16337ca736e2c63ed7757c5cc89b2e2ee3950b4bc44c6f9412a621ab2b129e89a8d30919825c5652b6025ed38f735eb7b0a56d6554c06da5e1b6bf99158c72891a9ebe9b914214f2c6755772b6b299d5042de1531822d472adec29412ee56d654f4fd)
(br 207
(k 7 18 0xd324656ca989795315a6f458cbf9532d628254cb1b0ab883acadb4a6141aa614c18d315a3f5412be1a63ad5b5bd61075ac253d7933a30aaca1a07eac637d410df584af9595f41de34cb1b4a06197333c5d8eb57cad8b9ab254cb190b4bc54c26230d5f2b254da71894dc60cc297f58cdf06f8c314e3dc1a6768df1ba3945dcc35bd613127ea7a05fd7937cb58b59973f54f2c619e37c0d5674c190d2c67bad62b5590c154d35)
(br 183
(k 9 22 0x17f3f46fa9e674b59632be3123f47581aa34c60b4ad68f722660c31289ab618960c5c4c18d348cad9fa42d8511357d610758d506b5a51fa60ce51ee3ac36c69584a986d8bf3063dc14a355a51a52fe6d9831ee57d6115a0690fb57cc330697b0a86a820d35ac37a6e8cf4bcb0ab21fa5acb181b6d29fa6441b65fc979fa37d5b0394d33067ea9ea095f2b2be80b36bcbb92325e868fd69485834ef59e1584bf96b0c89ab34a5b9a76245acc89ad34c0b7312d59831a67e8ff10d3ad230df44d4f03f5a5216c88d6b2eb185dcc8a5e6c4d68fd30aaf8ce80bf6b4e28bd644ce8182d699d2dcc8ac25ada507345098b4bcb599d694e11cd37a37ab099d36e5fd0b37486ab20df06f9b6c4afe1b734e30adeb1297836caf971312c28c2b227e81bad89fa7baa6b28595851ba54c9b95b0988eb30a7dc4788714e3565b977098b2e5dcb2a2618b3226c5cb30a5f5730c2b22b1abe1972ee1be5cd5f362beab63126f553063d732c6d28eb33a6f42b61d656d916947298b57d594bc10d35eb2b125f4779972b65657f012a2cd733226e8e531eac861b12304ad8ac8c78891861caac9892dc568689be698b99893bc1a75ccfb33a63cc595b02dcd36957757d6115b1631866b456d0d6943b4b50db18672836caf8c937a6e834eb1961695775941822d5b1614fd4f41b63c4868ed0ed35459429c4ba261da699be1136149886da46bf8b88df2161653867b99134c919faa79630bcafe724de93d13d05b8e11be3bdb16147b9faa98674c116627a7282accf183336ce9ad2e26a8ce8d515a30663cc58c5af2608434d548d6b56535)
(k 9 21 0xcb9fa5f40bfa1a9796b0e12fe36cfd5943f43f486977584c1a7a17f4dcbbafaa084347593727a9786993735427abb9fa65d5b1650af85bb2a63cc2ae65acb89792fa9785b8c11ca5f56156407296e435a54f421a3956532a0f19a121a6257d2e22feb2a823743ac7693727aadb4a97886ad618330c648e10a996e6d86e9ee7e95216527a57c7689e8ed13d3ac644a09892e65e4acb4e27a565371893dda54bc18a56c0fb5dc3ecbeab25ba7a354c2b4ab092e06d9fa4bd6103dc5a8c532a7ea82be9590bf9b53f419e56cbbb2a978c89312b2b5aca07290b2dd6115a3047a4869653f53d3347ece99ab0728c55f4b2a825642627e8c198954cbc9612b22b29a8af82be9896142c655bf1a132221c85b56bf8a99592c2c1a7ad38a98394549851fad28d34f49aa6e6f83623947ba5e4d442d594f4c496b3c40ed1bebea8254c2fac898f2b65ccb89790c8aca57cb98bbb0a5e4b895b2b2d28ac8bbaca2cab89832f2668a09592e260c9b9a72f26fa5e15b5940df1c22d4d29fa3957d5049ab121ca36c6f95b0951b63dd8512f1ee32a668978c8aee56da530a8687295b0e55dc3750b1be5f442d834f56175433c768db2e24c4ac8c11771ee30456cd2b0ab0815f69485a5ebe857db16141ee2b6bea5e608644e98fb5043750b0beb4a69ac29e96b16b4d5c9)
)
)
)
)
)
)
)
)
(br 183
(br 178
(br 123
(k 9 21 0xb59fa37c97b4a25c989731732d6cb831a6d9fa5ec978eb1be2461937dc7d9236946996725c0dd2ac8692f5ede10559fa31abdae634a23cef5843848684b9aa37c1b65ad972eed29250538af0971de609b637c698b90a51925e84b8df3542946eb227e834a6e96e3247096a0204fd0fd2f4af16e0b76e4409ba649d61b63841fa2d4c11a26486a8d293d36c20c3799269812e29c609b66982e4fd324eb0d334a0952dc609d62d471436c70b627e8e89631d606936d951fe2358d3740ca9d66e8b114a3ec5c9b621a648b50db3346aa62b981fa2dc1f6324fd0bd244db1c227a6fb26528d88c92e26446ecb51735ecf087d995634dd0cd1b116a648ff1aa988322649fa3ee6e8b90dd5c4eb5041812e6758cbb1a6e817a689d6928fd0182469cd634d51d618d2e24c8a906b45b1822645e8fb634950cab1a6a9ba11a1b6354bd4d4322e58dd0bd332b985c90e7eba203ec46b1a6e9250dd3f5d11c42f4609d71d634c19a2a4b71323eceb85a8eb1025e8608cd3fcdd1ad2e62f4578b50bd3f4cc9aa18d354758f69b69ab4a0ce9d66e8b99aa7b4668b51612e2674b99fa64a46a1837ac99fa0fd0c11c292855ad6699832263cd7d03ad4336cb581d64686150cdd0c6a865ac6e8b53546f8191374bba8634d7130e7e83f4eb3cd4105b13132638460a8637c37cd50d330650cb510d3ac0c91b625cb70c12bc624779a6c98c49930b736d8306dae235a584c1322a19fa7da9e1ba16b33a6a8b524a3acbd96106b2f66ea463bc09796ac59ba3acce86690d1aa4bd995cc0d696e34cdd6946884bdad1a24358d12f3ac779f6ac8324fd0c94c46f9670709891aa5a8eb0b715636c4b94f31259c36cc28dd12e625913f4644df0fd0c93ad430d31becd9f631266436c7086e8cd50c798a19fa565d10d88dd3f4c95cd53)
(k 9 23 0xc499128666c3747ea824d4ac97d06a8bf1b6c68c393d1ba7e8504479531f629ca19fa374eb0bf42c61cb0a26af8384192394b58e61fcc30648d118214d972ce30cdb50c5dc38a619ab1b6a1898ae6af834a6e8e531acbab20e119e0da6a8c486d2866eb1a2862ccfd37c0c965cb731218a0b5324708df0bd494628e52dc2dc9750c3225bab21f64c47dcc91bec386297b5f41b65e85e9c20fb584a19ca3140fb3ee5fcb72eea18c52f66e8fd30ea087e8c128231465c6d8708c898d32e174dd1b63147296e37d4313d0dd1bea18c530ab182e8e535230e988fb1223146f8cf54d5f3ac394928d116728658cc3858d8757cdf1b732e59c6499e5f437ccb8fb2ceaca162b254c374649be8983f4a19f6614a08beaee3acf34bc07f16a699f654c6952324a44c12359c899911f6c486b3cc6242825b9e6324729253ac1890dd2d68993134cc1afa3cc758859a51311d62ad431a664c79a820c890b614759fa2b26e9f66fa9e05b8bb64c75ab217b6bcc699325e2e6c182e2674eb374b38d119a91ac22463ec6e93131265cc3ad61ba05b374af0fe314648e106dc5795f3222849525e1414bcc512f3845c82144a95f374629993da2d4c92dceb1b6a1850c2fcaf0bfa8626cdb2f66e82be6d8b150cac92f3ac5d9353041433ac669b166410e332688c92f6ac8bf48c5cc1d664a8642cc48973ecafa4a1c224a10d5645f8c948c18a86a82759e606dcb72ce53cac9ba494629f661c6142c2bd96737450c668dd1c23ad3d5041d637453a86af9be7f824a6a5d31d6614bb93153cce89e9b11a60bb0eb34da735e2f65ba8627a24a75ab22fd730cf0a732e6d9772fa18a17750c7dcb9a7a7e97b24a648bf57c14e2865b830464a7a5f4b095917e929d66342166f9771d62dce509e96e12e698c513d3946f8628c91a616e609b67e9f617b19e5b8d31d616e33c698bf394628cd0e537c7989e9831ca0c94f46d9713acfd504ef)
)
(br 154
(br 172
(k 9 19 0xc88cf98d32e31a7bb3a3262b4608305a10ed08599e4f4c116e33a4f4bc966c9b1a19b216354c114a1a1304a715b30c5fb3e0d55c46b4858d534cb5025ca717e3d88698675a6e19f16a0b321a3159d16e75a6e59c7fae61a21e2304628db0ad21a53ccf27c3ac3567f9c23d8634569ee53cd548c64437c2b664cdf17ecf8678609a61a6c9b1a19e5a8ce99b16e18a619d69bb7632210267c7bb3a0ad31a7b94f48c778779535cda71a70eb3247f8709cf1e642c39a6f4ce90b30479837cc99e6adb3e19e14a304709ee3948596a1732fc6f8690d285ab2265457a7a434674bd30c1cad291a0b53144c8d11ca675ad3ad372f63260b51a27282c48d37e678679e615a2f4cd9c27f86a86bc3d88f30c4345eb361a2644ceb5a75a6e1c23ac33e6a8e10cf1c2344eb674d68ad3dd23048dad2ecb18df1a13bd5f49431a9b89724a36c798de99d1ca3ccc68c11e27f8799de0d564464c64c79b1a9b97b37d7f0674cf3dc778c097933265434c354304ce9867995b70c7783dd9709e8d56945c59d64d8d4dc37c5babe31a38408d1922b59d0ceb22de9aa33a789ee1a618d3dca78af354f348d6b)
(k 9 22 0x32a32a1e6655794dc59c1d6798ed5c4494ff0c69c130a644f303e9830f362d8d03ccd31a27b8b130686a4a0f32d4bd8c2b1a48d6b0f3306bf844cd518a312312c68ed35a7989190b1e66357f18d18d30a899e518d6456b5e5370688d34946a891ad61de5fcbd17f39a769e2a781be6458d1da48cbca9ea19730fd1fe3ac16e5dc36d793bc3bcb88df1b67fa8615e8998557c57cb9ac62be1bec884dc7fb3a7884dcb3b3a4345fdcd5e41be1b1226569e61e692b3a17ade90d1fc4dc59c6f89ba169296b70c37cc39772ce079b3e2f4bf2ce9b89296b70c910f10af3cc5c4799fe44cb5067c619da36cf30bca6e2f5253ac5dc6f9faad82ee699de44cb394f16a3dd530729a631436c8982686b4c118ac497153cf306353737d7f1911621d637d832465fcada4a3f44dc644cf98d13732ec497753c16e4dccb92353d715ac2fe6f87896a26e3fd791bb2460f71e66998324692a9e1ee7eace1b12fe3f56758c24a5fc7eace1e61be2d4e18eb10644c79a9ebca8e11351c56d251473f55f5f41ee679731be3fc9896307b9e2a996b0609e63fc9885f83ccbf3ac7f8ef030c77a6e3c678b623acdf56c32a779e7386b58cc8ff58c3c66f8619de2c63bcada4a5dd5f5f53d)
)
(br 146
(br 158
(k 8 19 0xff0b58cf4dc08f1e634d375f4eb04e8709d670d7d37c7fab61c11c11ca3ccdeb1267a8e18233c2f4d32e65dc30a5ccd31be35ab19773ec69c615632b67fabe54c1f654c6199e2cc4dd5b0bd1ca1c222c688953cc304f734c33c0f73ec698ff1a26795b3843ece52d46b4cb83945eb029b8de830c479976b46896a17e29c7b97ac885f8bd34a3945aafa1371ed7319208f1e69b8f71ca2f4d33ac3047f816a6dcbd1ca2b819240895284af3acb71970beb2e3dcc99821f6324cf1c10c319216e5e8e53ec6989b9932a634c8f3acef0ef0b334d7b19733a56cc8abeac8d799519f0fa30630d47037cc49c22dc7e97b3ac679669b82cd3734c305673161a53840ef33c64b4a384bd1a53941fa30de917a6b4694c107f3943dd7751cfb0c498f4dc7fab61f63fcad97757d61)
(br 172
(k 9 21 0x1533bc3bcd09f63fc66cbe9730d31f6cb8afa8e6786f8ff2bead87f93717e34c26e699e69185083dc6f8e5674d6afa0bd21a508ce8a519e42ccb99f644394182699231ee384e18e565d7d6f463c2f23c21f4e53157d0bb1a604d91a6a8a13dc15e2ccfb19e34ce50cf3bcbd0df275a51373766744e8d697d322cbb324887f9c30e11be17a26e10b674e69c23bc6fb02684bc8919af1236b599060df5675bd67ca1038248d8167ca17842d637c7059921a35a56c7d870a46685cd0d09236047dbc2cf91a24665c24637caf8ef3b2e090b326cfb221f64dc64c33cfb064cef1e667923386698708ef1827bb2e1c924637d9f2b6af9c15f46d0c9a6e34c1e733d3715b57ce506999e394fb06795e9182fd5f1760bb48cad8b33842bc598c119233cfb3fc34a7084dcbe99e51cad9a534c4b9e60d5694be86792f1a267c529c27b96a1c22b653ccb92f40a6287096a394332214648e51e516e1863fc5ba46382709a7694114402ec9993c2704e51a21b57d3146745b85f4cf32e3446646059d1a2708da214ca94a12f34e6b5812d48d19725e2fc649530b737a2143943a8919a119e53c8d1421666fc97992d298a12f2bc5289f14e2a65b97d0394215c12fc674af1632e65ba6e69c7b8f670872833c578c31ed370f726e6946898226e5b84dc7b16e5f8cd89f2a6649de26e3bc7b8c309513e54cb734cbd0264c317a628979921826f81862bcc53244dc979a2cb8089235bb30c1a26641a261afa64ae67793a18a33c29cd11ee04a8b730d371ee6984dd912f226ee79970468af4dccf13753c0bf11e468f30f629c5ba6e0a114a9b99e3fc73597674394cbafa70a1a7586457d077982394869951662e62ccb3afa644d302ace12ec3545b9e630c3147f8bc9c2344649d634c0b717e6a8d305b335a51951a24e97d3dd231af1fe0e52ed2357d7b)
(k 7 17 0x19a59c2fc21a5f9d659c799fe2161e634cf72461bec1866983315370b38f73f4c48e29fd0b53dc7287bae20bd1aa67c7b97e3250d0c11eede8709fa1fa434b8923335a50fb0f71ca05b99e34ceb1fe1a6778d505b9aa33cf72f448c34cb533e66b4a1d63946f9fa1231af326e4840b7a5a83ac7f8ef1ee5e8fd6940cf3acbd15a34591625ad51c33c91abe0694f31fa3ad370df1feafb3e6142169b95f4bd5b)
)
)
(br 158
(br 194
(k 6 15 0x30d4108699d34c709e61e634cdf2260a0b2ec99731be3cc709fe3827789b9130769a61ca899be1d65cc16a768e51ba89a5eaf879ace0d89d94bc7fabe5fd630df2bea98fd0ce96b31e9b97312f2e6362c397f54d81)
(br 114
(k 8 15 0x25e1fe3bc758fd56c37d5328e2be30cbb83a89a21a1d63bcbb9a60b71fa758df0c33bd370c31be36c698bd3eda51432f62862ccd799b2e651c9b9d63f4dd0de9372bc30c6e8fd3ac3ac9b9a633c25eb999b0b757cff2265aac21be2dc33e6b514beade86f5b77143ac6d8cf1be3fc3f4978851bed380fd2dcd3b125ddf17d43127597ad28fa8c997a3fc18b1aa083acc32f61f65ccaf97b19d19e64c569c297818b244c6b4a18678a6e22656d5f1ba5ecdf5642dc7d886a262be758ac8d2ac657c2bec38ef26e59d5b37d7d)
(br 226
(k 7 17 0xc9af62dc758cdac2504c485e83f8e699d3365fceb0fb1d686ac20dd0fb1bad2937584bdb2a21acc8434cc97b322ac95f634a986e98d028a1ad2b120f7434b99e950434a56cf315b4bcc494128e5ac1be898eb0fb5cd5f5f4a518d06e8eb2f633470a5e3cda507b8698c926e7585ccc697b2cc2e6758f750cdd1fd21aadb4ab081af17c7092f14372cdd0d3434adb4ac486ea824a8fd)
(br 90
(k 8 17 0x7b8ff1371371e2799131fead83c52f312a987997f51c3441da375473f41ee6e8c91a6a18374699323045dcb73be1f6e887d8f718228e75b121e63042fc679131ee1d63ec448cf17e7f9ba0dd1d6a38b3286698759c2d6850c99075b9669cb71430ff3b475b2a804374698956247e9520ed33c668d3435a558463c7f9bd10d34ed2843469b4a428324eb2f5410eb2f634cb0867870a5e1d65b82141ba7d8f72f61f67596eb0872d2f1da3c4699320d33b4789e625e44c4a8f71a63ccc16b425e4c83ac6997a60bd225e305996955907b8ac8eb2821fead8b1afe97834d5b2d651cf36957d)
(k 9 18 0x1fa6e8a18bd9ba4bc2ce4dc779472b6648ed3f4a915b2fecc89b8699ba1da37c6d9fa1ba2e5ad1a2b083dc978ad9fe5ec679bac487ea820bd99a7996b25e5855915328615b28e37cc90a99ee51cdd15b4dc869fa13756d9d07e90d312344a1b7a635610cd21aa08bd9615643326698d5f406fafa9b8dd56c7d83ad2f2d6af9472821f662c3b470a1a37a71cc59e10c9435950c58fb22650cdd0e12823f50d172c4831275a5e0ef1d6a096e304bd5842be5ec898ed1c217a75a5e192374708b75846f8f3332acb4a0dd26e7e8ecac21bac48dba82382be8758fd43433ab097d34421ac48ceb520eb1fa6e8c11921ba134ed0c9435611432c66e58119d2fa504a195f7a41224c81fc48ac25b86d8759926097a0fd0dd17aadb02504a395f704acb4afa8a186f8dd2b2d295f1c21cb282624564b0b1ad293137a56c7f1131de3cd7b0b0b4a504304caa1a0852dc284c12f46e9d62b6434f48d28df1c20ef56d371bac09faf294a1fe0f13cc32478a5e1de4bcfd56c0fd3dd432fe62497aa61fa4dd470eb0ef15e3dc758d11c29b8d299226e59cdd05eda50f62346192f374558619a6a183cc7599d4dd5b03254333a7792f22616e7fabeb083fc50cef694d698d0ff3754119d2c226e0ef6b4b707895f3ac898709f6978e199f2f6b58669ad3cda556495)
)
)
)
)
(k 9 20 0x8a59154cb59632463263cc1ee698f36943dd37246b086fabe56c25e36c7d8d31be1ba7b9911d31e648ce48778d31e61832d664c378bd314db694588f71a5262314b50df1b672a9e1be4bc7b94f59d4106d9670664598db654c509ba5e36da51ca6fa8206d98a2c4ca9911caa09dead877abe2ce2c5475f418d50caf176354699131fa0c6aa651c50d633ecbe9ee3b43fcca8fd3ac0679ee34caf8ed1d6d297a312349c50979322b42ce6d92f3f46a834cf31d63f55b0c68eb3266d8cf1e6355536540cf8eb2fc578ff0ff36d4f3cc61cf72ce0f73cd532be1e657d2f61416a7b8e52b60b56446d8314bf19a36d4f2ce30a7b9e61e6978d28f70d29ee7eac6bea822d64bc7b8eb5e42821f6a18a09892dcff1411ba97833d410cf1d67d9ee25e0bd48d4f0f7504b50694c9a865cca09ee57c979aa2827287983ccaf1d6a18648688c69aab98648b5058c31254dd1f15dc758528f31a5413dc3dc3499e0b53745985dd4318a31ac4a8297812319e794eb2dc6a943694394fb0a19f6324f70fa971695891faa38bbab6ca81f63cc7fb5a67c34cf7226d28fd2f636e67c36cff2ce1769783ac97b4a7b83ac798d55c43cc7f8fb4bd89504af86dab6c2ac22f657c978322b592334c7097b2be6a86a8afa5e1fe709ca04dc64b3a799a71ee1373556b0798b72bcc6a5ecb8324699e63dcb592f5ed950fb16e3fc6d8f72f6704af82499333a4bce097b3cd7d5650d)
)
)
)
)
(br 151
(k 9 20 0x3b5fc5a95f2dc5f8d49591530c3b8654cbb30624cb718528656cdf37405d06885d2d472abe56d7d0db11e37cbd9430b730e42aca2a63c5816c45ec1922fc6eb0a4c45aabe30e3526655f59461d433040bf1caa0af617a2d4728dd3845dd435853d1431ad31a4f40c4afa628e127ab0ab60df0b5694c505fb0a5e46f981385594dd250a128630a2a4599ba60caf818730cc49424c4478bf966322af8c51af2be9ea8261427a6ad5f54cb70df0c53249e8e130a9b9fa14236c868ca9652fa1f4869ba34a4f4c085eb0a1a2758dd4dc3346f8dd036ac89fa5ec98b5eb28528da96533c0dd2f6b29766a86e8518b11aa2ecb98594c8976334dd1124c4fd36d0d0df1b60eb14e648dd3f47098d4f41b6868d55854105d85daca6e8eb06545958d33eb99713126e9b61b61b6635733542c25ecc9a7a5c405bb226e8db4f5731aa64831a6e9932ee0db64c6bcdd2eeb9aca604fd30e2e2594b58508bd1726d8294ac90617629c6098736cdd05ccdb1a5375653250d24aa189e87e90d3129baa612a654929e27b8d288506e99119ad8a826243849b86282fae489719a519ba3dc6d8c99c2a0a1a17d504ed037cc530a19375464cc08b710a759c29ba4a2e66dc0e5704b997f3029b8569ba708f10cd1c2a0a7a0594cab4e67cb39ba6d8b98d8aca315410a72ce728ed0c98c10f714e6e9b6869251253c54305f4668df695371e226e869852ca1b6494b2b1207f2ec5f8df3845049eacead9fe0c3ace518b096516517eaf8d102a565504be95f0988a1286b28da6e8c537c5045d828d3d14e678b09be7086e85dcb533c6f9e23542ce314cf16531a62412e1f53d5f450d871566f89e94357c1be33d7d302789ca061cdd2e2b3a822ca5f55f30a56cfd06fabe3fc564e54950b)
(br 123
(k 7 14 0x6a86f8db2e27e96501bec2a6e5dcfd167435610b3ac22ce584fd0d38708db23c6f9fabe85ec5ec384fd5dc9b8ca9beb0a7a5954105f8d51fe918df1b60fb1aad690d27a54d610bf1761812fa709d6354d78df0d3030adbbaa6a99e09a9a2679d61c27f8df64c4349a93d10d6356b0e686a8d110270a4a54d614dd590ca8d2af2bb8f12b22824d4929be2e64f4609fe59543)
(br 127
(k 9 22 0x488eb1913c642c5fc508fb614614708bf3aa3ed65494b581a233ccf8e14dd351d65ecb281a2609c636c708cf9be2ccbd828c60a6e33eaf9650e51c9384608e4b3e5ed7f614604668628b118116e162725a72fe7097613528c32e59c5d97f6b43022e8bb2c4e133c244d11852f233ebf99725c17f25cc519233cfb2ca918bd8d68b997930a9a8d39352dc0c51a2d693d17a3f895385371792fe6059731e594eb494182c68eb0b999165c6b427a728bd182345350c09d6cb89a96237c16a678df33e3ac4a9c29b90b31e92b2627a6344f4869625956b0c0a4a2dc17d3946f85cc40b5a67ce14946084f45e97d754c696e3b5a50645ad4957b13d2e685ac2ac83063157d1b69281a516237dbf30a9b85889748cbe90b4955904dc5e97d49535216b88758dd1811c2614649871e20b54dd7d21692a7a24637d6518132a21ac490b5855b01a4e532abf8634c78b58d6afed296e3ec85837d0b59d6103edb15fd6521aa086e84f464b2e758b718d075b22b29353ec65cf106d9af6c469ceb50427a5946d9ba0c0979564b88db4d4b293d3ac6046056537d5f09e8ed1be6e8c159d43)
(k 9 22 0x2822fa9e8565350ad4f426a568e51251cac68fe262374fd2dc27a9889e9ba1fa1fdaf69c30a37498c06c3850d3d2825642ca6245f8b2a7ae58972864958717d0fd4f492b4e8583f4f48e14f42257106d8c5494374b0a165ec37492ab63f4c4afa166374be8564f19b73ec78a4a3b5910c48c561c6986e8a53947d81ba729955853d1da5c54159c1852cabfa7a4d430a9e8db3f43ec6eb1275828d251fa0dd13c3fabe23c4d42ccc530a34c29c22c51b0a3746099218d4d4ac8dd1fa504d537c494304b085b8b896a3044db9e278478536dc4f46e9412c24b89286a9ba4587090d1fc2b29a8dd1851814946ea7a6f99e0c29593b53d0614bb30232469cc31791465cc05d2d44c8a117a2e662b5a2f2a9b2635e6dccb8c36ec6dc62afe678628e11862fea996e1c22dc629ad37d5913d3ee2b22fcc31815dc4f59f09a9866f98956d25051838461ab25fa4a0bd33c4c852b425b8708c313a2dc649be1ad1b35f5593146e818a208c35645649e99e2a61ba2fc67a7a5b9ca0e50ae5edaf1be304ed5845040acafa7a0b0a7a142a0992314df3f4eb0195434d286cc4a981384314688b517a6785e96ed681accf33e33e5f986929d6ac95b48d37)
)
)
)
)
)
)
)
)
)
)⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1.result
