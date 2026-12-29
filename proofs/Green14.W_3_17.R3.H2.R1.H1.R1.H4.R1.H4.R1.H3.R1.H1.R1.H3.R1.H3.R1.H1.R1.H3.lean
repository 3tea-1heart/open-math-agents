import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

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
    ClosedState 279 (0x8000030001100000000000000000000000000000000, 0x4bc00e04000000000000000000000000000000) :=
(br 155
(br 154
(br 173
(k 9 19 0x8f3c57103bc71a163ac86ae230cb131e58cc38509870ef42d73005eb827a4f167c3b5957559d3923ca1a12166ab3a2f43cd0d6f5910c70cfb1261d5d32a2ba718fd1ca3222de67c64d91674869c921d18933e675916f4276d096b19365418a704d494235e704f16255d3cd670d99a90c567c5a86ccb314627c3acdf99e3bd930ae99d6256732e19d2ce67dbd64467d87193312b98ceade79832679b6667c18a326ce90d3cc578768bd32277879992deb1ea58728fd0df16a366ce9a90d98e4b12654c53522b55d3cc39a1c16244f99b3145685f8c96a453ccd9a95c4f30f330d4b0ccb3ac8afa2d659cb797b0608a31be9d8186d98b56fc2de5fb366a4f30c919e3cc29647986778568c90cf18e608a503425692e28ccf35231ce50cf3cc2b4729de85afa21619e3bc434779e61ca6fb6615a264ceb2a6a5910bd05bde13cca12f61a24343826084d1425a85a8ad2165e9a95f4cab129e8394d48c530c30caf0b532a3520f16a5c762459c3b5a930c6bcb89aa7986a4c30a59861be2fdc73cd9b0b32ce12e1c63f469b2a32a7989e8af32a78b5e15e2d47e95d1e2b78d49de8582fc62869186799d611e314c48788b39c670cb986a8639da30c778e310d35259c5f9be17e759e6cd8858df72c59c1a85fba63bcce973216d3b3e58d75)
(br 117
(k 9 21 0x92b6618c7185e9bd28c1811823dccf17e67c67ced1be24ac8ae2193674c8ade9d9a705fb1a5f46f8fd57c72c396698e357cb70ce8f718f18133ec998752d7105f99f5c57306b2964359107690d6553d0ce9732fc678f73224f57d3cc276ac8df1fa574c782dd7d27616617eaf98f3f413b674e2975564be8df146629922f41c634d3b10a6fc5cc428c097a10d17e3147790618a698e34ecc10babc62f5a70bd10d2dc71b1e2b25c43053b34e518df33cb10cea962dcc98d19815d46057d02e6674ed52c37a768f13aa675910c8a1a674f75c4be8ce8bf2fa5bc9e8f75741cb434d78c533ccf834b1e37d753cc1a332686ae25f4ae8df1a331434c798e68ceb22b895d18a67a76c48b782cc5a92516218a6fae206f2e2aeaf60c12bc3dade64837d712de768538e1086ae2574ba97d13b0d25f4ae9c25f85bc2cc62a763dcbf32463833a6a54b322b88628b7b02ac97d0695d4df3cc3f43f4768e1346498df57d9b0684ca98907359d5f4ae9891a6b79634f42ccce82f52533a6f4d7ae2605910c90e33c6cb99118158c33a336c685bb22e9adeaca761591c44c97505e9751ac5a9822ea5ecc519137d5f0c532e68c5d42dc7098a348315bf062b3a2ccbf1dc678565bd2ea528b53ccc30d0a7a62c187644768c323c6f8e319e1e61816446099e868798c9186598c505e8c116e538f705b8c93225e82d478b1230cc10d3b9a644ed33c3ce69ca585b98267b5e0869823cc254ed6258f33e1812963047897a3f4ef62d75087842a01332604ca992c5aba0b7644c78c5302af83598d17576433c5d4b70fa19e358d0b568786853d57ccf87e9de35624cb30cf8928f33c4398ec9923855d15f21e2dcae9da6281526795f5d50d5cd53)
(br 201
(br 174
(k 9 22 0x5aca996715338c59caca160c5624858d53cc0ba858e88bd1ca1e23255910f59c7bad617b5acea90b376d988588597b13e6053b68417f42cdf98a395956745ac276394859a6b797f10b10b5fca7b66298fa85384f98a2f4f13ca16b674698f33dca5ae22b227c6a9890f354c34cef1c62a6dd8b895352c34e79ace76828c9f3124eccd851aa62dc3bc568c529e67ca596717131254cb3856ab24f419d285592ce7699e33e6cca797d31c54ccd9922b22b4be9a2031c9f674e09e2734649aa79827c6a8c904f8c91aa538cf366a58324ad4f4f31626f8a98519531aa799c607127c5e8b58a30e26782d65f49f0d659ca79a61cd23413eac9d92846495a27413e789af31659c649aa798bfaa67b8344c709f2ce2f49e99e1a63545649e99e2dcf31fa0a3116678c93bc674b39c6859820f71161425f49f0c5087324b397d31cf316e1aa59d0b1a716e21ca796738c316a99bb2ce0c5192a587914b37c1be45a7a59c6a8c715a3dcf306390e53ce30ef17a3546297133a59ca333c7b0e319d3844f4ed03dc6998243cd51c6274769e20e129667afa4486bcc59670cf9be4f8c710e3125b9e61de8595313b3121124ecd99a7564a98d995352c42ce58af59ccf25c2b23c46a8fd42c674b899e33654ced1c210f71c17f21c67a1ed98af38c54cdf09f18e2766f8cf3cc0cf3c443c679c6858f359ca585f56b0af2de344a99921a238c6f9e61c22f4cf3dcb3)
(br 158
(k 8 20 0x1e63bd7319d5bcbf86757f2d6de88599b2fe58da11950ca8f71be3bd3b1e666d6f19b5cd990db8af059c34cd98df2c5e315e56bda1be7e99204347e8a6255e3316648e517a0f2235256e44945e9e22d60f113e5cd6b6fc6fc9db42182cdb3a0e332433a649c22e6674789a60857545a99eca8a98f19bf5ac1be38471992da877cd798f3168592e3bc3c6b5af6deb020f31deac836ad78799be3bc54cd199e1fa62dbd6056b1995fc6f56f2f6c88c78d324a1826f8e51532f6718c796f2a6778b58cf0c119d0d272b021c63445e9e21e25ccef42c63c63c77ad65fc66d6f2e679b1a16731a6d4c117ac48678f31c23bc6fc1a672a161be83cf30df3bcc5ad61ee3bc674f318914acfade58d7d)
(k 9 22 0x7b90b1de3cc789990868ed24a675bd6446f5c532a19b1da1de67ce599b3c41c63946ecf163cf4b726dc76cdd9df34666da16743ccd19078ad5ad910f3034d6b354df1da868df9a36bd8d18d39636a13a7259d21a16f674da8d19b56458d5ad8b0878f71be80ce38e4b16c683167983cd913c50b5bd6715316e3cc858a99a132a36ae598f6341e66353b03b4ce8df6f4f366c33a798c89e285adebf8bf9a1062d6b6d58d58c59c67cca96b37e66d9d16b435730ad0c695a33a2f4518cead61aa699e2166768df19d1025ace333c3c4e08d33220ad33c1cd35478b3a699ee9d86f96e1d537a3664ed8d1dae899b3bc276e68c50ce98d754349e23664eccf8c7967754684d98598d799f18e6cd9d3c45a87b96770428dcd634296e696716a645bd3541cd3226ab7a2b5e31e533e5ccde8c8859bd2674f71b352dbf0e393e38c6383159d31a296e68c909733ec89be296644ef66cf30bd0b314667831ed09bf14667dd532a12a734c8b1a698698d506458d564628d9ace679e63ee33a734ad33e718679de85ae20df1e62f4548ed644ca8f11cd635891251820789ca1ca3c44ea1618a3c4c8b7e66d6b674714ce8c59676458d15314a3cc5acdf0df3dd0d18d33abf85ac7999b6757318d58c0f31dece99210b1e662892b1a274674bd3c5716045fccb8ef37e66c5ace30674e597333e6448d6fcf319f42d7d)
)
)
(br 103
(br 222
(k 9 23 0x4b8c110a2b22b2b79a62a4ae862cd32a626cb708d1892d46185f4a98ba33a574b391a628784bf94b2846483045a967296a98870a589e90a1f4a118a2d58903b8c554cc35d4366a58da8c3312c88c95c453cb589daa61822ea5a986ac9da2941675748d0b5b6e30454a1a31c564b89f104693d624a992e5a9a213b5bc2156b0d096b5bc518a78c352d710528c51866459d16aba85fcc498b7355d354f31813663b4ae88d33a16b146674bd30c70c1e8ed366574d5394574618ed2fa70861861ad616b5649e8c54ec1745c4b7967234296b898d061b522157519112e325593b4528146ba9712b24d94f4341367690d10d34cae81721e5915c48d354f337c2fe5c4508728599aad99c721c5ac2d4a130c3541aaae8a95acaf1750c8ae25acba95232452c9e9592ea6086498e31a5ac408c31da624635712fa5d4b509f1865d4a51590b391a608ba96a28cd53cce301bee6ae25d4c108d13e649250f89a2304b50b53845e826cac96f2fc37cd10a31a6c4975079574d53dc18a798e318f29e5c4a317527a31c1da608b914b2ea5e9a628c71b122d61e49e8bf14652cc30c0ad631417a394c68ed1eebab1665d533bc192ba95909e9c610a0c725c429c627cc11a25a8174469a6564c50b8b1a2b2b79752ba6a8bd1250e2214478219460d51522f5912bace8ae8ce991354bd97d6cce50928e5146ac93d3bd0b)
(br 229
(k 8 18 0x16e6841e429c5f17e26cd30b53c43c425cb50f1027162d7a761593b56b30c53c6186a8b386b6bc1e4c32964b8224ed153174628d516a36e2a44ba1a6986194f31cf30d52a62dcd78af06a9e25f43f8b52cc4d85e8af30ce50b7973186ac97d296708b38b3069d3d09e1acd093614e9d8c4a9e798c337c5f47898f13d3cc5f85e90d16a05753d2e2568bf16a468f13cd890468df1e2c49a11ec2b4868c716a2fc1365e8c71822d45f9a66a8b10df04d8f1624f32cc575533dc29ec48ba97109b12e588b9aa66983c4d3296384c33bc2fa564d7b6627a76c4695d67453c0b55658d17a17abab5e1e49e9e205ab1a575592ea4f4f309e97534e53c973bd0b)
(br 236
(k 8 17 0x6fcaf8b18f70c48c31622a44c95a16230ca515e394df1bb2f676c599951e6b78976bc3b6654b59732a50b17f07798974ce4ad636e3c50b2be0edaa6768beb92ca82f4728f12c4a58a99cd3b58b13d0df1e23ddaf2beb1aea0e517a788c90d49e61e218a79892a1ed0ace33a17a734beb522a6c5aea36654c62d7d29e6a54b0589823242d6778b31465e9533dd5d1d5392316674ca90b5d42baa990b1a35bcb1885aeac68619c921611269cca8e15ccc782f8c7376c6862cc127a6757f085b3abab421d3346b795f2d632aea9b364559)
(br 243
(k 9 19 0x38dbf2162cc32aba95f2d6a997b15358c2b242d6f2be58cb597b0714d9ab26c47f1593a2ceb023666757d0dfb0263485ae2216346b59532fe57cbd97d2e2c88e882c6a98c33b53d2165c4ceaea3c8df9532160ae96b6fcf31de36e5ed0b10b3667196315d2c6a9a7a0ed33aac97d17d3bcb8b2233a0ad3cc878ef3461de698e34f4b1aea2e88595332a674744ca8ca9b354c31a9d8b72a66ccf30b5ae24f45f5b342c7909e84faba9d963175670df1c226c2844d9861862bce31663925acae9b354c3144d88f07911a5995305b8fa2cc4b8a138c1c6609e2858618af953182699de5886884f2a6a5812627d6b2b47789b0d311618234c78936284f319d1bf3444f84f0f13ccb33dc59cc59812e61911ee59d71173356beb7e19d182568b398a2fe58cae96f6fc13e74d591c21a6b397b30d3b0ba973354dfb4e0ed5fc19543cbfa7a734c88ef31ab980f76e4609e14f58158c30c3dd635d410f2247245d1c26fc79ae6aeaa604bafa728a11e62e6234ef1e224a2785ecc58bdabab399117f5642bd7513b5c4a30f11aa39a5f5711e50b0604ba93ee895357da1)
(br 250
(k 9 19 0xd18cbafa6ac15d31aac9915bcb389eac632eb8a762ce564b19736cc27a3b4ad1aa314ba8a7ae2d387255d17336662cc898d5645c4a31670e51deb9a7a2e65657542c0dc97363472a7ac0850aba3466ac43d73322baaa60f118231c4598654d5f18b37613b3cda318b2b24ed5315358c2d6c08d1b122d6be8c08af8568c5112c0b3aac8c693d2d631a715812fac582fac6a7a5a86356f2d6a78634ad2d616b674c6b022d6be8ed2be3465ad716440ccb02b595f6745a98b07982762cc0b22ba86446047695d564a7ad658cc71ac1915ad8131a0e1ad6ce9a73426353d59c26c302b78f12ba1d1192b59b32a6ac8b59535d41ec4f4aeb66b39e631a5d46cca7b1276813661ad62cc63553394708b38928d515ab58648b59753b4528d53cce3036ece9c55ad812fa19d5acd58b5b2eba85f56b5c470c729675bd0b21c18b54d75302564b896f52c15a26c9d8c53947084582f4a1182314d33bc26c6193b37c5f44295d15a2842b4729de718b30d31662ea5c42156b38c38c6a9e212e77a1658859cce9c35bc5bd8b05f1e23542c4ef136b581be8691a2945f4498852ba2a4d11e23242fa564ba9a21ac27a789425a8ae8c703d11a568b5354f317d276b18214788c93ccb33ddaf)
(br 257
(k 9 19 0x3325f5752b25743bc7b8b321638c7883dcad18a6f842cc921a314f31b4634be83cd5d314510af9c21f45987917a3c42faae975315a106bd812f615a6c59538a9e82c5814346bcbdb1a6244f4628b917a10f494494c518d3545e9e21c51b4c90d3b42e6aba18d3321bebda7a15a4941ca858ef24a3cc3ccdf4f45f9910d152da15f5b30b51921e52b45e83e8c53022f492859d89794da93d332788bf9992e6315cd0f717a64aba2ce1af2de9e9e643c3ccdf1de2baa5afa0d0b02ae97f31e1e11e2aeb3217f2bacc97318ae685a8b79d3734dab1aac831230d672fe68cb1a7a2fe27a56bca4343129eb165641de3dc79b1671cb1b9aba98203cd912ea3dcc4b5e3665acb32e634eb3b1a2f61e6bf8b32e63255d12504bb5e858d997f1b36bcf314b3bd7d02156f3027990f435711b5322354163136a98d52b4fb8b595f30c30cac9631916a5a15d45d4d48a9b5ec68d0b1218a31ab383ccc6ace3a25d5596bc1996d4f352d711953126a427a799e23255d0b32ba2ea5ecae96b2b45fcb39822b22fcba95d0871b322c63ace116b59e67183ccb18a997b30d75159634c485fcc68f2564a59b5574df17505095a3054b0ad182314618e52fc5bd3d3bced)
(br 264
(k 8 16 0xcc9a15745d4c897d0e139a6444cb4256854d752b25a8e19a11e25e837c654f69b1604e2a7a18a2f4684e289917a354f10cb9991b4c939aae84f5993aa13d66430d256fc1e6dfb421b124a3bc79a7a85afad98bd83853d60427a85afa644302aeab23dc2f5c914c1a15d4e69c52b29e8c597530239a68427ca798accaba0b54f4b189f0ef37e3dcb105895a2f438cb530d0389e97542d7d3043246d4c51aa0778f737e56859ce32d5af0da9e63bcc55f46a4da9911af3bc2ccf72f57102fadfa7a564ba9e618b5d4caaa62b26a8b10f30305713cdbf1022c45d4d53dc70a1a2ce1e6a58a5854d91685750c797354c63cc59e69e8d093d322ac84f5752f62ea6858b57462cb79712d62ba6185d55927a5ad533bced)
(br 271
(k 9 16 0xa5967136d98d31260e31a32c678c835d41c3674c596320d590edba60ceaf661b66b387189b3456b0598be9ca3c476a7a3a614262cd316658d594ec3167dc61aea2ceb5878b123166ccb5abaa983c668c5acbab16418499a22965d4ae9aae882347693d5ac59caeb66654574babc6618d983c58116b5f53d1b35c45c54b6fc62c619671752ceb58bfabaa99e617531ab38698c096f63442ab212e9e85d4a917525ce31911622de32e5ed71634ba86097a0f35d4ac8bd4f4f10baaf616f11a3c4835ac2f659c20d7d60478b6672a160fa0a118a698c31c6ba8b78304d311631c6b1b342cf98baaa6ac8458c71a69e8d9a96778494568360bd28486a761aa22c2f8c110eb584389b0c88df15a68ad6598635712fa574346418e48c13447893e16a564ba95d354f33dc1c331ec59a35bcb195f1b71b7664a596f5cc1e2234dc9c932a9e89d90b2beceb0262462c30c7990b5cc2162fc7ba7669d7b2be19d564e49c12ceb787fd8b1a75cc7b9897355d0608c35741eeae9634ecaf89e812e569254f4519ca2ce718ef32285afa2f60d563caf90b14b54ddb0bda1676c7b95f2bc57cf79861a718ab996732e675c72c6ba83dca59e643c1c33c48d296c78b996f64424c31ad99db0be53cf32be6a836ab39752967689dabaf1862afa0ae97f6ccb9ab25f4362d9ace5d50b5c5a1)
(br 208
(k 8 17 0x18b1911c23bc5fcf30f139285ae62e6b195f0c7b3a3466ed8d5bc362304e49954f45647990b13b784afb3ac09890ed18a1de3dcbd15f2166352535202962e9e6ce8b3a4a6289903d35442cbd1590e0967174c51c50fa5e885b6a4949e9822e65bcbd9da788c58f71a75ccc4b9aae8688304c49cd36a62aba0f32c69ea7657c15d30462ace2f43665cd3d3947799142d7d0bd1e235462876c7899142c7bc85b1e57d9d0871862a657da90799aa30d593b40858c3564f16749e8a5afa60887ac6ba8c893b05fcca9da734c695d15a1b352d7d18d644f30b30c110a568ae97a7bb7e29e18d6cca79e657cd50c08caaba634635915645f4c8878ae6b397542d71)
(k 9 19 0x27a574628688ce9666a8c11361975acd195308716b5c454c439861e31e2c0b66b381aa54c875d5910c136631cae82145686b16a609a63c53d0b514a3445bcae8ce9e22d4c89aa2ba4f4c31c92eaa9ab20c15d434e53d89574ac8aeb665c41aaed8b3b66cea96798548b71e21525744ed6f34c4ec568b897513654cc130c624b394b0973563125ad8b31e2de59c43b2aba85acb7ace68cd98d9a96b8824c9f1662d4508c316e2eaa9ab2799da0acad6618a98ad2cc6a84d87897b2cc4ecc36741a6574ad16e769ca15d30cbe9c236626c58d6b0ed18a2fe5ecb32a69d83c8b119d1da508c130c182324868ed4f4754c6ae22d659d75061b0265cc88bf97554d591b329ea59e66f859db315e07259d32aaeace16710e619952c6ba83c4dfb3a575595ac17f32ab18c35d4c496b1b327aaeaa629e27c72476aa615315a7698608b59ca591a1753046394a1814f4ac94b2ea5a8b899112e2d4d53cce305d11625ca58182c593b34c4d9620b115a112798c113e6988b29661830d750359a631d3d296c48ac812ee494b112698f118e31660aeaa99de03058159ce31ca3bc394f10f117a1d1604ca98f67421e3bc79b1660aea3221d136e5d4b7b860c336e5d56b74c5adb36741956056b12e9eab21522142cebe98d6046a86a98d0b12f4f108d13b5f4c69e611677ae285827cbd16a1c229e4ec8f2b46ecc48b13bc4d81ac5093e22c304508d31e24d84f8a5136689e608f2b4868b51b308718e6ccad0438c73046494205f0ee21a2d9824d9e6418c48c115d1e20c095d234c114a3c5893cc574638b515a17a2ba568b534cd524c6ecc58d518d4ed631712ea574564ae8b5384c48df0b515a324f32ccf7)
)
)
)
)
)
)
)
)
)
(br 96
(br 222
(k 8 15 0x63ceb98d33a6ac38ce1afe54c16a798ef31c6ac9315931260430ce30d119238c6c4cb9be0d31be508c931cf3063c9718e16a579c63450b0c92ea77a7a14f32e6f98f0c5aea59d5352c5bc548216469aa3242bcc30b32dc769c631c31c718c91aa0d137e5b8c91863b46aade63ca785093e7990e09d93e1366a9a62cc3542345a87b1aa27c6f8d6574f33dc34cc790b0bf98f52c7bae26242fcac9715749e8628c317a42c5bcae89eaea2b2779da2ea32e784ed382719420c6ade494baab2605b906047355d314f30d31c6859755f5a1)
(br 229
(k 7 16 0x54837e30cd0ade698bf98e53c0ad2345b9a65f8b78bf3b42dcc914f0358b317cbf354f30b30a58b397ed38ac8c73661ac7321a2b2a79e630cdf02fcdf18e2dc699533cc34c5886b30cef0468df1a237e59cd501bcdf8d537c9b14f37e63b5e7984d9660df3cd533dc1aa4f46998e12e354f30d53f41f49e8c53bd0b)
(br 236
(k 7 15 0x718df4ecd9838d0b2be2dc754f317ad096319b0e31be3bd532be0e342c6f8ed1e63dda10f71e23b58b0f758d7516b2fa5d4a584f4778df624ba877a967985f459d8913a798b117a7b8284ba85f975142be9e63c45e8b79751de7686349e9753cc52cc337c0ad59cf31da5d4bd9c633e5bc2857d2a65d4f71671de5d50b6855d042cb7aba724d7b165fc68d0181e6a990b6bc6fafe58cb5b1a1da402ce9c52ba63418f3cc6190b675a15d559)
(br 243
(k 7 14 0x2fc4ec3d96b1866f8619e2126718ba9591c61a15bcd31b31a727615d684beb7e2ce5acbaaa630d3d37c5182ce46b7e1bf2de6993e09b2cc629aa5f9e61e61e665c433561e61bea98c31fc6bc30ce0942719de02fa1e2bca79c61a638cf315927a38cef42c10d27c36a62c9f1aa698e303449f26cb33cc2ba16662c528930b327c62cd116734cad1aa798bd684f7)
(br 250
(k 8 18 0xb39c63c40dabe9592ea07b89f37cae8d32840e450afa12a5f4f293d234ad0b39a333e5f8284beaba5d4d33f4f30b390b24a718d118a17e6f96e0399c92b4e31a60732b4df30c34c34ca59de3f47b97a2de43c6f98d31238c58cce9b95d4ed16f2a657cb197331219d634cbae25d4d50aeb163ccb597d2ce29e2d63365acbe967234f31592dc1dc6256b30c1712b4aeb3658cbe9674ec5bcbeb16eb838c6a8f33dc6d467ccd9a15756715d52cacb8207198634cef13b1be38cf716f0d20b710d27c8d34c788ed19238c30c4f8ed21a6f8be8770d265cef3cd3d0b798717d59cac9634ec2b25d4cf9e6cdb562ce634e699d19d564d59750b396b38c77a7a858674cb9750b14f4c357c18931a58d3d0ef356c5aea31665d5d54daf)
(br 257
(k 8 16 0x376b399b2e6c08bfb9ac69e53822c66047e97b6d4c4859d3d0f32162f49e92536a7885f8f73460ef62d733321eec49877355d10b0f31de42cc51665fc58d675c42ce604b1a7a68d750ad16731653c42cc534c42cef21e079a7ab394f38c59ca78c337d7d0d3061aa618e2bc2bcb714221e31d6729e859c63b44f4ba9591a63b47182856f13d142bf94f31cf303c4be9e69e8d50c918638cb137c31a162634bab16b790b1c677829e62cb39a635427ad193617f26cb39be316598a78df38cf304f89b192354d31c62bd3b3ddaf)
(k 9 18 0x16f574ba827cbf2b4629e62f4704358c51862f4e99de43c1a759cc595317cf716610f59c5d55918f33e14211ab38b32fc7794f3cc928574ba9633f4b707790f142569867185d5532761a65d42b44f8b32fcf310f31459c4f8b318a6385f8e32ea4f4ef3b414b2ea4f48f3bc718f70d318e3bcf302ce1c9593cd5d2ea629a206746b0ea508be95d27a4684f84cab24f4ba9da13e234a503d97e52cc53cc5d4b195d54c3727697d2dcaf852cdf9d327cbd9866f833abfb1a5ccf09d506f8f72f61b538279ace494f15741ee0be674635673c4f30f142cafae25d4d509dade1acb88a90629621ac4ec6a9662b25ac589866f8fd04f986788ba856575312a98df38c5d4ac85d50d16a698c91da38c356bf96f2d62fe66cb7b3e604d994f31c15a4f94f19706b1860babe861953324ad0c92742ea2e94a37e54cc4a1a9e86197552cdf3cc57854c5e8d327a6383546190e53c698439d72bc638bf825c7d1425794f2dce30c08b75d4fd0c519238c27cc73cd0b0a59be32463852c8f1426190b0b596e30c52ca134e7195318927a1ac588c487f30cd317527ad187985d0c69755bcd362cef02343de705810a10bec596733e4f9a63246fcae96735415a378d51c70dc97d2b58133e4f9be1b3234348df1e231c649660b321ce399f12653c6f9c6798324ad2ce0e7b1230262c9f01d93e37d673cc588bd1aa698ef1c62bd3b3ddaf16f2fe38c1de3cd731cd5bc27a85af6d089e9cd13d17ad0afa0ca4345aa0d6c4dc8b596f2e61b11fab39c63bc5f4d0aba0be8c94f45895a3145ad0d37d8110d0bfb5e7b8ae90d2fa5cc61a9617d1da3c5b559d7103ddcd3325fcc0abaac9068b51e2324d886658b2c67142fad8b023ca3c4b19816853d0cd9534f50d3722b254ce3842cd31e66647bb1658dcd5d611)
)
)
)
)
)
)
(k 7 14 0x6cc1db2c6618ba9632ba6a9c62f55331e0ba86f95a618c73b45c84f8a591a2fcc50f12fa11a568bf34438c468a319b16f26c38ca596717ed99be29c30c4398e6a82847e8c71aa5f9c279813e768e310ea99a62ba0d510a2396e2bc5e8698a50792ba234d538c2a43989292e2dcc318e2846a45fcd995931c878c33c42de6a9e68586985f8428e3344f31e22f4f7)
)
)
)
)
)
(br 174
(br 106
(br 123
(k 8 15 0x4f32e4d8e144c18b4345e9ba23c308c934c2bce30e31921a615ebd9671891975c56b18d564649ba08784995927cd315e6e87b72c30410e24c58982698af64d3b19d1972bcc58254d32f409f62cca84face5e4d31c217e5acb3b129dad206f9734346e82c4ba93ec597934c898e354c2d628cc99822d24985f85a4bf0a7324c13f45ac638dfa9e2fc6f89f34c2fce13cc2d25c4b58f1192799594fc1e2234f332624c32e16231c45b66ac8c98c99692de59c2b45896762d5908b13eca9894ec18b6ccad172a9856875c9b08696711e368c72b458b66b59a60c9bae3048d2e608d1e2d98d99935acd09a6bd8e49b3384cf)
(br 137
(k 8 19 0xc599f2de5ac70caf88b38c7990b05a56f0b70b895313e628e1312b491a6f84998e1e654c4f97b3c4878578b70d63569d9a618e5a4df97f1c23cd0b2cc5ac1e2ac80f62bc9f37d6b2cc1af2d66f9bf2fe43cb31da5b90b16b15e2dcc71c60ed2b23846396679b2613b18654c859e231a434634b882b8b712638d6b10f54c85b6a585692242d638cd32163cc5d40e55905189f31c5f8ba3b4499e21d538c798ea8b704a96e57ce31e6b485bccb85d37cf10b71e64991a60830e634c4ad66f8bd82cc518430b72bcd985787730cdf5ad970df6ac13632e62ad613e59cd35bc37c5b98e24c34c56410acaad6b3828cb71c23e9c60e337d530ea95e17b2dd019be2de38cd357c3841c259ade2f4498b742cdd)
(k 9 19 0x14b059db332a166769e2628e12b20692b6624e11e20e15a4648c58af0d9ab6b39ba698359670348f262438435ab2678cd0678e1565692ea61ad61ba5d45981c2704d3564e494b2ea67aa61a6384394705691b5374788bc9c2aca760d11596f4069b16d997f2b6678ac95f31c8929eb48d0b9a0b115a2b29c93f16616659c891b35ecc703355b31cb498643c0bd5ad670bd9a71121c5a939662d750305a132a9c97129e5e4ceab2679e22ea7e815e43d590b334ccf8ac99f31d693840d20e15656f1464fcaf98e2d60c73855933c5b9ba858708374b495e2f6385b35ac334b48e530c17934c7090e30d5316919215e634a782bd9d31abf84fd9731a64d79564324d0aea39acf830cdd2d24ec5b85bafe324cf93f59d0b38c1660d333c4fad60cf2ea698a354d8b1712b219e3146ead6166a99861dca78618a30cab1619ed99791c2aca766f834d712a61732f26f4d32164fd591595d431252cbf19f2164ec930655890bad9ace019e8694f6cc4a89f62c7557116721ac68434cf12aca9a618b2e25fdb331a5fab21a6b5ad20cb99e09d2cc3b4ac93b27cdf27e19c2ce4389f0ed2b2a798e6282e8aca9e26456837c470b27049f09f0c50b25f92a6989d8d312e1dc1f75653931c49a167885c5a108b0ea3f470867926a58cd04ab12b386254b166254669da126b591a13f32e56c304ad9a62a67e860a76344df10d1a653cc7324f3)
)
)
(br 146
(br 123
(k 6 11 0x3363f53b27e0c71822e4931066fc142344234bd3bca31660a13bc5acf10cd2d6df97d0f139a52cb134c1142e96b0d31de65d7d07a2fa468cd384cf)
(br 117
(k 7 15 0xb997f11a1fa2f438d0f13d2ea7799237c38cb99b30be8bf1465d4bd1972e62e65fdb331414ce15640c910a62ab2b88bc8c5979564bf85e98228cb885e9717249e97554ccf044b663baba8d78c51c2ac97104ab1669ccf99b2e65fc5a4bf97117f316bcab217a9e97554cc30d59792e21c16657f564ba96e1de6cc698366384cf64ccb818abe97965cc31811b35f59b5640cf18ac9af2a9866d7b2d25bcac9534f53b)
(k 9 20 0xbe8b597d3846f8b59e20d65e4e3166316744578e11c66999e0e5314508f11c602b4468d2cdafa284669c215a234709a62b231569166618384ba99e5b817562ccf1861595a4599ca2f2719a63f40c9234b9bea70aa60508df65cb798638c564a597516b0a5af25d5533366485acc59b329661afa30254c3926ccfa942325590c31c62e65d55352c394e0a7ad099e044a7654c23cad1420df1166495932e1fc5b99a344719860e7ade619a61533341423c4cd30c0ad19222c4299a69962276718b597d0d339a3c4c31c6ba83c5812ea9e8366bcaa66054b33daf02fca5b425f458854c4f97129ed097d28c5e49e94f38ccf02e2a98b14ecbe9a733667b5e4b82c49f16f0b11c62f2684b8aa666c5197d5645ccb7a7a52ccf64c1d36858b0588cd62cbc8c5afaaf867cc5b025f4bcb66077604cc9971225f56b0cc98d342cf837c684a31a6c597156418619e15c64b42c58ee9b35e54b54d690679c69f9de16623c53897057cb5a7a0ce9622eab21bd5656729eb486997314608f15a60458b66ac8d39bd3a6baafa678598b4834ca7ad210e2c57d6cc5a59d33cb70af16e56c12228c5f5612249c99e6185e89706997abe86f0f263812e5b8c71862f4314cf9a23242a65cdc519f376d999a30261d3d5a424c63b263ea2dc649931732a631c618c98c597954ca356423464a7a192ba99e7782c44c9a61a65b9fa2fe5d41e46499b56434264ccf95f2ea834c92d25f5790bf87a4cd086244d0ad21826491a0c13242e8fd1cae2b3a718578cc9c938a314ce86697933a314c901c9564cd27a50b8afa867464bea468d08d31971ca314a30c564c58afa6785bc6cd0f59c64c57a7a67d5b3850b)
)
)
(br 114
(k 9 16 0x468568b765d9d09d96b65d5b33ca984ed9b2b254cb313b1672766e89716654c26c4b8a909daf611a1c41a9c2568bd932169384a333cc309dab221c5b85f46fcf096915eb59a733cb105e8b39e1674ad2760715ad6916e6183b2c59795649e9751faa99a606747b5acbe95b2a66784487f15365c518b71a92fa52c458f118e6780867897d11ab593b56cc315b34e0a35649e8e895339a52c30c8f2b4cf34cef14b16b5ec699531fa0891a617ca799e15e56cc33bce31a117e2fa6795327a1ba086abeb48619395f46eab21ba4f5532ea5b85b88d17e3b4fd3ac1535a4be8d34ec5aca98df96f27665c629532be5ecdd1c60ad18a3856b2be54c71ad261830ca999337ced44c2342f417f6cd6702e9c56f4c0ab25d4cf0caaea5e4b3ab6be85e82f56b0de564c33c417d5bcaf98e29c19a62c9e8b09a127abd8d62cca799e17d59c899611665e9ba0c51a62b4cf06b186314dd27e19e69c3756b1a13ea61cef96f5f56717933a5fc18b18acead25f45d04b8dd34c71a9eac86f56934e13a69cdd0cf2d6bda7a1875f5752dc16e30d6f27a2fa2b42348057d17f674e0ab23421e53d33c5fcc39794fc4f55b4e40a72765ac5b9a6b385a4d31ba3853d0b5ab6ba8166589a6374e33f50b)
(br 186
(k 8 18 0xad0759523053d0eb4341ded38711fa4a9da1da5e8ad99a33c0955e4ce9da334850c12b62a63acbd17b1d60b35acbd9861de19e2cd9b1864f861abe13d0c533caf9dea99da1e654cafa1a07bb5e6085ed5f3acad9fa648868fd0ea30c678ed1621990e430ca99da2be3bc6f98a0a154c269b52162c456cc53f41e667a1a648a21de2846683acad99242cfd07990f37a64864ab63ad0d1945ac54caf8a31c627a65cf3216678b31e435e3ac3ad5f2b62beb8992565cd0c49e61e637d9b2f62c236a352cdb2e2d6bd8435a9624ed0cc9a90ef1e52859b1d9624f30f33425b9fa21a624768c3342af90b5f40ea608eeab6067b52608a9b025e84f8549e631c30c638a736a7595b21e3365ec66d5f2a6624c50f32a657c953b4f1)
(br 98
(k 9 21 0x1134ecde8d0afa56433c9c98627c65d5f139182254899bd54c4027846f27e3c4af9536242fc6adb309f37aa9837d892be30c9d95344dc51672b2195874b3b7e27c5c4cab36296e286555929615966cdf99f2ce33e59ccab1279812e4f93b1866f8eb44c2766f93943cf10bf94215f62461a26325e16741d633cac84a9e25f46546797f27dbf02ce679e25f43ac679927983c46497d3ccdf2f643c324ef66c37c1e25f4f31de6784e5590f352ceb30c2b24a99f54db51670779a166cdf9891e6be8c4bc2b086f8e11891322fa186b59beb38be8c905099e61a962dc1be53c3855f56437d53296758af93b0cb9bea981e44c82dc9f2f6348af0df95332e459426f98609557ce144c859ba0c49955a4bf32e0272be88d66ce89532be75ab2678cd0b395907057d3127597e366564cf3ccd30b717e64827ccd8b3b12be8c93b40be9d6334bf0ce942639e633ce10b72a66e854c7086b33c2b25097d19265c59c7554b23467ccb93e2d265464aa60cf946b3b127995f37c1be678b119b59ca58eb43c37c709690ec9da73553067559374608e15ac9d8c717d0df304768e10d9afa3b4a117e06fb12564a10b72fa469533ac5c4ca8d996b2fac4ad2798d344d0d05f4698c913e7983bcd317e1a6798c71692a634c4f86f37c5e9620ed17e7999acf837e65cd3b826d4b133613e34e3acd362437c87aa6a5827c18e29c4f8f64fc599be17d34227cb497e37cd33cd670dd42cfd)
(k 8 16 0x9c961077861c3bb4e384499e633a569921a167459cd3b12264a117b312789da5a43b4bd838cb7384a98a981a95338d0f0e13162dd0b1532c2674eb0a98c915e5993b0d67b9ba0858eb1f527a638ad9a11d65f9c21da5c8cd2846242dd5305b99a858b58b72c45cad231254c5b8eb05b9a62ce334c742cdd3f416e43ca98eb276324d318e3dc0a3624a9ad279a1a302584565d90a287434c669a111a1a62cc5bceb0b097f3ad53324b483dd6b16e334649533842d2668b71e63250b3f42cc9e8a996e0b33dc5f8df3f459d7b09314615e3dd892a63ace1051af610228c49b12054cf76ccad132184579a62dc142569c20be1c2578df38ccf0b789f9c65b8649c210e384cf42cdd04f42a6624cda7a548e12b2f09422762765b9530c5b76678a99d66e83ccdb8acb16cd8719bf27c4f4bf98b18b6eccf8e154cc907658b324cd3b485)
)
)
)
)
)
(br 158
(br 186
(br 180
(k 6 11 0x635a332e21668d8f079a5e42d7d312079b1e859971975f40fd3cdb72962f475b12c58dc9ab3123ccbe8be98962dc70810678b742ce51131a26190d0d1625bd0c325e5f563)
(br 173
(k 7 12 0x75af60b51d67990f3f43c4ef0f142c0c33ac779b75eccb8f31a61e310225c619c63bc24c408d13cd0b5f41a33ac7e8ef4bc37c688fd1de34cf3216c4830286b1266c37cfd3b630c0d323cc315e7782bcfbb5e35278ce7ace36e978ef42d6b)
(k 9 21 0xb59531a638c7b8be8a50a232478a163cc3b4798c93f4c487e8a9077952214789da1de5e81e25f59914a769be3443bc7186c4ceafa2fa2d476b9a34262495664b584b8cd1de3dc859521e6214768af9a6868c48798df27c52c4290b2d42b4799e2688684d39896643b4648a12a4688af893435530ed21e17b346344c32a61f4ef0d33dcbd0f70d31c6684c4b02c7b5e2d665c37da109534215334c858f11ee5e854e0d435a907eaa6c5861ac6f38898df1ee1e663d6733a1a13f2624bd6a43245f59f43454c61ac6ec861867c5f98b34c684d13cc6a4cc95f10d39ac49be2a634c7e8f143c624d08c91fa2f4f70f31fa8580c334c8595323c3eb5e77b961923b4e690d16a21668b7a6086084bd0b2f442cb524a31e54c2d65cca998f6045f497b16859ca3122dc699da03c59d394668ce98132a2ccaf05a95a304c342cb19c62c630ca99be1e234ca99893dc0ad26cd0b12199624d31991a2859e6332604ca8d185acd330c8f079b5e3e9de102394ca8bd99519b3aa2d6728858ef1a65bc4b97a2deca98632a34c728df1ee578858f32a657c214ef1c334654c77b2aedb5e3aa664ca9a3042ce1ad666daf2e6336bdace2be6550d71c65cafac6ec834c799ee7fc8686549f19569c5a8d318952cc30a9a161a72f4ca9de37c7bbb60c334cedb8e199624859a762cb1b961ee2a45b8d32a621a194528a962431e728b9182344648f342c3ccce8768a530cef6f4cf0be8b5624bd8c49de654186bd82c6549b55ed7d336346778fd0bd1fa346768b3226c4a5e0d116a1be2fcb76247e8d33cc2dc5e8b534204299e37d0d3b41913169788f16e648df1c634cfd0cf18661cef54c38c6bc5eb2269c17ac89a72265ecceb520ed2dc5e85e8b5214608978fd6dc78834ea98c33b4df58c66c5bc6f96333d0d57ceb)
)
)
(br 146
(k 9 20 0xa917d2b26f99b31e5ec1acad9531be698f11fa1fa3842fa708b797d65c5857b30c19e23d7d1a734215b2d4604a533ce12f63f59b0b79d33662e57d16f2dc36a2b665c6a56f31661afa276cd9955ec5bc5bccb9a1564ca9c23f52f19710f3a638573173585533ac1be19e5ed9b19b1c261a7654c54c61a1e7182b25f4b0b5e2f65bceb19e2fa4bd6930c2bd932a613b33c19e5a56b2be6195334c5a4a31a735e0cf342e39b71ac5ac346acb3664d6f31e61cbd95f2e62d6c6827433ce566c3ad2f5f4346b79971b3604b985e8a316b386619734bd696742d25f4cf17317d4bca99d62fa5a4e312f0649595acbd96938ca9b5e3e9de1c6326598af0c08a33aa345934bc9d85f8af1a615931d2f3ac9f8304eb1e23223aace9810b55840d2cd89f5f4e105f9d62b4ef09d89d96b27dbf34ccf0518d30fa7785993f0eb4ec2d52f384bd3dc2142e97d15e25cad8106c59675cc3222e97d28c645530cd2cc17d2ccb134c5a40a31a69d8ba2057d2d4cf07916a634b08b9264054afa2d4cf604645610971a6b485a8972cc6697a0be9a654cb999e30276d692dc1521324b88f1bd4e45a99e56c23cb330c2fa9c8ad8b30c269897069ad26a45a97a63819a254ad2e659807b70ccd09e598831812fe58470472afa2fea99460ad15e324a9181334b99a667828c4799e2ccc30d313e2c25ec67d7d1931a6c091e09b1665a8f6639c216e2b618ec09c27e8b597b09d8c9afe5acd9ad24a83525a8e55f463cbd87548d39a395810a90a963c72afab089c8b732a6a42345a82dc8d16a548e56056b18f3aa5ad590b598731e668578c8b6627cc7b261823958112e2fe61ad2598de8af1822faad85a864d87302b495f2f6564304c68c95f5c117f2f64a82a45a8b333a678b919a728fa7182dc528e1192719530394cf14abe8ac9736041c61cd7d19a61cb98d0b02b4b3a19e6cc19e9c98654c8f3bd0b)
(br 114
(k 9 22 0x1634ecc78276869665b8124b72c2bd82c6979522dca99d61af36665c548a34bca99be1d62dce315317d2a697abe1b509b2b58f2b637c7595f2d638a7d55334c28c5b92f0a31e23e8c98f1366478d32a677823cceabe2a45a49d9a638c2dc342678704f09d538abe8d2bd8af1c634d0f05ec9798b366be9592a65b8d309c8af23d5f3ac6f4c89393a233c61c78a5e66c5643a82b48134c8791e7798613b1862cc166beaf62ce164d333c2dc978c3166758c70a31322dc2d243cc332654c54cd323c3e9de44cbd097ace5cc2dc698e99a705bb0e2b4b559c685736d45ac2eb7a2d6069beada8ea175b102bc38c2299e30c69ad6da9cd4e454c699fa0b392f2f42e8a55ad9d0c31de0c71a62bd930c997333c638b90cf15e6992e0b61a433ac0999294408528726682762bce318634ccf1661ba5e952568618ad98b06999e30ca903b97b15ead99a5694604f19a0d3685672e66785285117a598e6834b166e96e0d9b5e67833d8b18b33eb9b269cafa34267cc99bd33a09f8cf09b1c630ca515ada967316675810dd16a3c58d5ac6ccceafe3165fd5f0c998b644c08c98f16746eae60cd664c68dd3024e4c99c15f55907538a5cc2dc4186191e14a1e4b35f40f2549932a618664ca991e15e2f4b31fac88bd98117a15a30c878c71a6334548bd5f59d1a159c342214a51322f42b25f58131a68567375610678af1664b85e9e2334584669863bc3a66f45999e428c08b0b2205c92e6988317412ebe96b2d4b70588b534cfd5a50b0af8af96e54c3025a4bf4bc4ecfd3ac186b48d337c2bc639690478af08e2ccad1fa5a4d342c779c205cdb5644eb1be38c19d3d2b9b6acc8af8eb326ea81b56f6f416e598ef2262be1a443c5995b2b43ad3917a6182cc71af62767792f1d6cdafa059a5e1fa2a48517a37aceb221d66c57d584ed)
(br 90
(br 234
(k 7 15 0x316b39733f63163c46eb1e2f4434384fd0e11ba734b716763c3ccc90e12a663d396543b29784bc798ed182c99cb5cc42c272f18af057b62cab5eb38c8842c42cf36dc57b62adafa06e9faca8c8a013b2724e089cb2abe98f6343843846fd7d32ab38e79d9070b82c9ae6ac863cb996659c2bc7b86d4be8c330e5cce12cc3dc57aced98a98f31927e84bd8f2cebdac21ed6ccec87659736262cb0afab495f)
(k 9 19 0x7c593296c48cc8d31c25a418ab2152b0860afa1390896c4ac989234304c90eb25ebe86f43c4d8899235c104539ac48de9921c142c7b8eb5f4a912a09c8f334c85973564c78529dd2e6c4b3202c4c4926699e686b020dd1dac482d663d9338c63cf11ba3ac216b5a7e62581079b2205b9e6688859a60434a53ccd11a6678fd0f3276758dd625690f307511a332769a61692e6cca16ac90a1e226c7087b8cf14b19e1ccd3304384624b09d65b830c67a5e5ad690991c28597a1ba3846dc5d15e26459cad0e14e464c709420798c36c4d99cd6bc61cbe85acbea1665daf16e1c23acfd2a4384324709fa2dc325cd0fd26478b821d638c6eb320e10758e16dca5132224a93329c8678eb435811bd0cf1c22dcdd39a25442ca9b3243589078ace15e265c13d27848698d085b3234434c719731d6384c0b821da86a72ac815e708fd0d992f6bd817a468ac2ca89798931a644ac8fd052d895a4ac9a97c42263dd6b2fa2161e6698d98c92fa708d9897afa5ac5b062d9354c226718f11eeb597d2a43acaf7044ab020eb6242dc75b020e66344b8f13041d63dd892d6b482cceb22659d612f42b4c68be98d4e41c2548d121ad88fd3e22de5cd613120e132e6cdaf067b5e1d6419cd0678b73749916b3c4a906eb12192384fd0e14e416e6e93228478b82c0b2a57df503133238462c7887e8f71c2724384bd21ab595960438210d5ad8b276604eb897296c49e92b2b48ed05e90d7642f4d598d402c48991673164358115a4e57d18f10a7a4166759132f468ac218d2fe9c89c8e68718e12263dd6b0e11e2c7952435810b3932435890d49994e4e09815f434561655e5)
)
(br 82
(br 226
(k 7 13 0x322191335951ba1de57cb7b3209cb3256c6099a1b57d3da32e4347795f2de159382daafac6825e708ef5bdbd3121933bc7b8e129616b2fa778e133462c858669c26e842c778e312a2056b332624fd5a45a42fc684428af3746487d11e6886694b2f561)
(br 242
(k 7 13 0x2d642c708c79a13322f581374216cc87e89f8b5b42efb02dc86845acd0bbe664dd21ac487e8c59ed34237e685932966058918d3121893cd8117a31262cd19bab58cc98d3b267460ab2b485e88d5842d22a4869822c2604ad40a4e44e4c09931813823cdb710d264c5b1abe8665393427844e89933a10f18e2e46d4e11e67e87ea1a17d39a86b3ac086eab21ba435890e699a384768d158595)
(br 250
(k 8 15 0xbd3c232467cc4ae66749d80f31c2d9a1a12e5eb1252c6681dec398b31a668688678c9434df5ad6904359d182b49a137a2d63bd8d5640395a4d48ad322669e10ec9e11a43ac7797a4358d5f4384166718e11de858c309c8892a42c8304316c9aa6d98858c95acfd0878eb216c58af1326eb822541c2368dd1d61d63758d19a5eb020b99c23b486a723c2c68fe9392e61fac68d1584c48cb9612727057d03acc90feace6e9520fd2a4cd0e11e6334b9b3a10b17e1d642cc93f4c48990859fa1fa4c9bae0b02ca95f)
(k 9 19 0xb996b1e619938d0b1393847780c11fab39c638477a160a9b7263ca9193214608372b38608c95acc7b263acfd0ee9b7132a990b375c112a07990b59cb9aa61ba42cb38ef5645658f6645ac2bcc92b212f3249f9c230475a1a1d6334708dd0ca5eb0209c8df33c5e8950b999e30d99374868d0b9ac48cd98f2e62f6312684dd344f489c98d342625af17a2b26bd810216d09a24e46258d35217f685e93022f4dd59c7859d5842166e8fd1910f192f2167e8c134218d3f4817046886dcf319e3dd0d0ef10a42c6097a0fd2ccec9bab58608c704f99e1fa858689c26e87b8e12f43045f86896e3f46383ccd11ee678eb17a1812fce14358916b1e618133a569d9384604b99de1ba85ab2b483acbd1da1a20cf3445e8a92166e8f30609d6312798a917a86b1a10619d17ab49a93026086895a1a2604c990d4e4cd5f41c23bd6f0ed3c23ac3b4e12169c8f0b1a6640b32a4cc84ab22434cd0759923bc7190b1533742cc4bceb1673245b8374c72e63850b2a40f77a4759c24a82d6799be3ad0d3f4322324fd0cd25439a2bcdf1d686b3ac0886856d07b821be2dd6712a15acc9ba2e5891c1332815089e10b79631dd64ccd13a9c87a4e0b022759d5f4216604dd2fa2762fa5bd8d27227e0fd19ae69d16bd8106cdcd604b79912cef88634a93c24e4f8902f483358137ace8384b32ce2ce2ce858e1374d158595)
)
)
)
(k 8 16 0x1390869992730899d32266876993342ea8688eb0b99632cea989f2de2c4d318b2e68590a0c786d4229533aca93245c9fa0c71a618ead8eb3843243ccb58e1192ad8cea7e6692a0499fd166568b733c43c6f90b3f454c618a11924a9ba15b27e44c758af38464a1ac08668b390d2b23c4689e642d8d02dccf12a6e8e121ac4842cdd3422169f84e4b30b36043f56f1a159de90b31eb39e4bc950dd0dd3424fc9559cb9baa1d50b3a162bc6490a6e9a279419a4ab3ab097d)
)
)
)
)
)
(br 134
(br 156
(k 8 17 0x32e80ccf326b7963153326b98b19971da44c5b98f5fc3663b4784df9b53cc2dc87ad61ee7d4768688ed3ac7eaa6c883147e9e62b628c56cf337c7ba5e25e6451312f1d6cfaf20da9a737ac89aa2d4b586d4b563caf8e0b2a0c88dd34d6b2fe59cafab2c68134f31d60cf1d50d26a8ed6441b37544a9e612a7696acab120d32d46e81a6669e63148999f07998aac82dd592b672b2a2f5810c786fa5eca85ccd98d3655592bece80b9b666755917e7599e0e688334ccf3dd2505a8bf2b22ce564d33b45e4698a337c62416357c51b7e2e65645fb36624cf3ac3662a4878dd624929951a67b91305f982152688cd1fa06f8da0f48d17e628498bf1a6e285f8ca1a63a8698fd3125084c8c50c51a2759931a63f5951d50c4baa678cd1a66047583acd3284b53cd7d)
(br 184
(k 8 16 0x1695acc9a263265195337c638b49933cc32aa997516275865c5f4d11b30cd366caad2354325753cc6e8899da1934bcd995343c5f4ce8cba4a32a33ca9ad25d4eb3143dc0b11bee69753dc1aae68c51925f4ba9e61bd734629da678ce8852ea234929d61aa18a2bd952fa6e8c79950f19751067b8da83346fb66ca9753cc2b4b73543dcc98df0799aa1e66c57d24a655bf1c163c9f0d50df193354d8b2a494baaa6b49a62de65cb399d16e6d43da64cd11ba37a1345c9aaca8b5aeac480fa67569354768b49d6af97b)
(br 186
(k 7 14 0x34c6931610a688b73cc7284bcf32d666cdf1ee0f32c4eb2be0b597f354f321e3944bca99be3ac10f1ee844ca9913626aad60f31eeca9cb25ec78caa011cabeb2e1e63f45e8d504299e2dc5acd537d8906a9533126f8eb57d69)
(br 146
(k 6 11 0xcf34c10a69ad22b266c34d5337c7e82f26dc83316354578578205c164ca333ce10610184c133ca5ad25ec6f8b33dc1b30a34ec5a99e2e64ecd9b36ac8b715954ceb)
(br 190
(k 7 14 0x1d63dc9d8758c566c1736cc4ec4fb2ecd9e60b309f3260eabb256b7a7998a97830237ceb6fc5692f57c52ce09b32be1673ccafb121ee0cf9673148d3cc3483dc67967795896d407b2bc1e90f3146d45199e3f47b8284cf8deb1219a6898a18136e529fa79a5e1891d634c509e6374b507e99d36227ccb9e60334830eab663f4c53cc1ed1316e6f8dd1ee97b2a12f1d634ccf39569)
(br 206
(k 8 17 0x951aa0dfb1e6456f6f43eac9baa17334c6284fc8789362cc396f322b58798f70d61e64bb1e16b366cb8c999e3f4638c58832b265c65cb9b6663cf31ee97864d2f1cf5bc4bd876fd692f60c89133543f52f5ac2266a9ca57c1a66dd6b2ce5fcb7875abeacb1a36e5bcda8798b58dd37c5ccb5ade3226ab2ac48ac8b49ca2542d65cd9b25e0564c53cc5b8d98af38444ce54bc5ad89192b4b2ac086ade106f98a102708cd6cc5b8fa8d99916556b07992f37e3ad9563caf8978d9b2265c1911666995f35444c589cac6ab262579)
(k 9 20 0x6f4708a30e1097bb22764bccdb7acbade1d64ed630ccadeb5865ce0b92334c9ae60dd62cc8853d8b36e764c89a61e13226992f5bcb19672fe57d8d0f325e34c2d68783cae09915ac6d44a9915647558f34cd50f0ad60f319a255b96d45e9fa3aaaf83f433cd32266a9ca1e636644c7b8c69be1b76446fb6218b3663dcd898d37dd954c0a537c1596cdd92e66798a075cad6ccdf15e31c67851a1e70a5e01fa266f96f18e0db8cf6cc4f9e6374898668693dcb783495b37cd30c59be6285f8d31913166f9b7326794b79c26a84fc116978c7354699e633e59c09b3162deeb94a798b74bcb59be0bf0bf3545a8c71a6798638b31a6649ee3acfd655690f708787d15a6f8972def296736a2b62dc33c6444a9e624d2f0529e633c9798d1676dc6acda98d64db30adb266446656f36eb5b2ac48dc8e50b99672261a67b8eb0c7b0e79aa633c5cd6b02ccb5b666f8b70e133c7b8e54bc5ac126a992f645b10b5b6ac4b2a1a62f43895f1972e60c537c7b8e508318a2bce12b59510aacb020d50d5394d30f32d67e86ab1e36667c7b8eb0f31d61e633cf7226a98708fd02fc4b98b6cc409e65acdf2263dd2f12f1b95ac18d37c4bb6665cf68978693f42de7990f1ee4abc239e3f591355952be1a615a2d5bd06a92f6f4f31ee0df8f76f5b364c1b31c25699ec085b8cf37e37c7ba7e3ac2266a808f12e2c4d516ad98ed33c759a657d8d56579)
)
)
)
)
)
)
(br 146
(br 156
(k 8 17 0x376de8acb3a2d43457d33c2f2b58bc8e154ce31fa16154cbe9be2f67886f418666b667242be186b7ab22dec7b3a1c66cc698c35f417933591634cf27e7786685acca95f34232a234d099339416e668bd3bd915e406ccc999e589ca3bd911c2be85f4ce8be8c56f45a99e68423c578394e59995f4668af9732face99e6842bc598a318e529c21c26a864ccd15318628ccf3bc7545f55f2d671ab285817a6981cab9b3a2e6be96166cc699e54ceb066ceb1bd0cdab2ce816259b66be9c20be9462fcbd19a7785e82a4ad17a4f8b134ccf18d354f7)
(br 172
(br 117
(k 8 16 0x17316a17312628c2b9752f4ef0c565ccf0de9c15f4e10ef36658c15e4b9a33665d424c14226593182678a317e7797a3026ccb196f2dc70a5e03989774cb1a766cc2d52f05199e0bf33d6f0e60e6628979c22c66997a6185c4b78754b79993853b16e32e68cc30ef2de37c604c507b97a5bccc9c23952f01e8851c23958166d9d0708d17b4728b506996a2dc33cbd0b7986728cd9c2c083bd2f0ef2de4ecc35a57d23466ccb8ef0638af64c519634bc2de7787798b0e637db309d9be16a7296e6193a18f6f553)
(br 123
(k 6 10 0x552ea2c4ef37e698d116619b25ede8332c89b933c34c6fd990e09664099a1665eb3a5f4e10e302245ea760d98d64d97333d9d34cd5)
(k 9 25 0x1a62f2674c98ce8d119ac888906d0caaa667569009d6b675932fac594f0ba95316260893064c508bd1926094b1462fc3345d4bd2c59d0d3b166555333cd306f979316eb9c117954c74c04f98a668df674baabe05c59d6546299ab58142f899113e6f5973a6978e999132e6f46faa6b48674c10bd344674df6842fc13e608a11622b41a6478588f6458c708913e66ca33343365d4cd08d28ca98d352ccf30cef0d335433a13629cbe8ad33ca99a63a267467433ac88c9afa2258b29e5186695f0c56f4be93b25e2eaa98cc8c729622c2f4a333cc33bce50df18e0cd1428784f84bca13bc1de2059d234a30a315e568d99af3266fd7d0509462b4be9be678ca8e515a5f4d33840e5b3a2b4beb66678d99be27cb30bc9c230c64cde8c10c99693341912e2e8baabc8b49cace833cb499a394de8fa09db5ecd8c32f2be83e95a778b338c3045680fa28462b3a35e08111225cb718e2859d4cca98c58c530c32e63cd5a6654ca35a419e5a4c31465ccc11e906399225c6084d99eceb260ba204bc9956f406b18acc8c7ae26556919e6f57533431c51afa0fa5e464cb4b2a6f413b1ff0ee428a332ab49d937a15ec999a089392669bd3059d1930973265d422982be9c608d64cc58cd17d38cd10578cb99e304cf99a095584b58af2f2569a60cf99307ab8b3a6f4d505a5910b391264464c449912b44eb7aca81a63d20ba2666abe26691208d11e35ee9967166f88234ee981225e93825889108d3156937a0af12e678c3048ad26a8518a716e31ccd64430c6393ace8b98698c59665cc970c219eb78b99b333a13b04f2245aad258b26be9ca3ea6442cc648a16f431c718778c30c539630c778c7664644629ca0c318e20d991923948133c05195e678c770c1cce597334cb3085302d0b3a068b6613c6ed9d64d7d3850b)
)
)
(br 184
(k 8 20 0x5a4df0c30304c3334c697d6bcbc8604cf8c897d4ec5acb9a5e6181627dc5299536a4cccd30c6487d18a5d45eaa6b49de0a99deb48b09665e4e30978c9af66cc32e979755a57d0d11a65ec34469ad216a5d4b763418a3bd3b033ccb9dec995b4bd9d3ac1aa6980c263c569673545989f16b2c4cf0b38f13544f8b14ec77ad25ecf70c689997314631c224c367425e67c6197574cb994f315691531863265199e16f5f4c68cd34416666851afa5e41b330267d9d32a2cccd2eab49c60c9334674a799532667d693550b)
(br 186
(k 7 15 0xcf3bc06099533cc68fd3bd532be1735accb9a12fa37c648b34bd690be8c53bc32e5f4ad2d657d690ef0ca99113eb58394cc8e35ad972beb499a618042ad6324c797d62d693bc7e97a0ef2d29787e9dd31aa984bd7d32e619d63dc63ca987d2f22fa63cd09ca3166546544b8d333431e654cf16e76c85035b3e1f4e35a433467826667c71b1e57c3256b335693bd0b)
(k 9 25 0xbf9790478c5605cd038c72a16bf8bfade1b36bcb3b021932b6eaaf2de8f09cd10b324fd07b9670599676cccf66c5b83bd3b2ce61858c5eccf986758bd90f394678f71de97818f33d81394778e332685897abebe8bd8979de57c3aa394bc9de3444bd5f33c15e6843eb2216734267993394608ef42c32219e72a163dcd563431e30d97032263d9d32a6699e54c619a63660cf0ee27c68afa62834cc6b66a99be1861746f9953c42ccdd9c63f4316d99a12d67741c32deaf9a162dbb32a1956453b2fa1b137a1ca345913347e80df6ccb59866859163553014ac08e52faaf9a132a54cc331ecf94b0c98cbaa6c58c59b738664d952fa53c17d17d28ccf0e622c6fb1616e674c697d37acb8638cb98d334c0ad6195674c6ae6618608d13252f3bc4eccb8fd16e0344c55f415e2d4ccafa7e98d07799e5eb2617d30ed998b2cc5b87eac616628d8f1916552f0654c50beb2e33cef17a9798612f1a62dc7eb1aa99d617a33425c2d663ca32e61915acc790f2cd9d0468d1644de98d6546cd7d33c28cb78b730c14a05194229e3b9af08ae09622546ccafb22668678c7186728684e2b2267cd10c59121993349f1b363cd095f1c11ca6ccd0b024ec5ac6cd8f2bec8863b3ece8704a1192644c699f34219ea992f6f425e644604e2b1ab58dd99f54db500bcb222b96e31c4ccc3254cd1623140af2344e912314e537a37a68872b1aca86cd2f5f4ef0588c533c1cb63ca999a2f4b70598890f2214cd5ac59d7d34c13c8789719a31c19e5ac5b99a2f4d335416b2c45b9a67e8448e0af21f4428c78ceabe54ccd1b72d63beaf9a10d99991ca2ddaf0e52459d0ceaf239468b2a0b13345b9fac88a997d0b5b0e5f470460b02ceb7671a1637e2d4568bd0396e099ec796b32a6a8518ad19a778fd3dd69)
)
)
)
)
(k 8 19 0xcf314d082d658ccf6bc6bccdb42b8839a7d4cf356d792f342cc85b97d39433225e0e3674b999e5e472b4e75abe33a6d45e9710c117a31c628978bd394cf3bc2f4678ceb225f437c58c89a5e63d7b0beb526448986299d1d644d7157c19eaf8ef15f31e66d7d10a72ac262442c7981e4f321638437442c7999a2c48116ada836a2c4b52c6758d321e42c7797a19a5fcbcb320a79b519227cdf2ce7982fc63a5e34cef2163742fecfb321de5e98a0a15e59507185b9a64bd0b1be52ce50468b5356ea93b3362f419a3046e9522f50b10f1de3ac7548597a6286059b18a2dc38c708c542c40b2a21e2fca59cab0837c85854da1255d50ef2165e8e5024c778b72be648df54c799d656c3ac1de698eb3fe38e718b70654a9a5e5ac2c4c5192798af37c33e71a16cc8d50c5a1637ca59cab4aea17e0e33b40f338ccd1ee5285ac5b94a708d364c5e85998a12f1a6599ca25e38437c699e6758dd4e4fd)
)
)
)
)
)
(br 165
(br 103
(br 110
(br 162
(k 8 16 0x18b0cb0cb5f459c1d97759430cb9ae2878549b60e55f4b2a361ca2a4ac9c10b3b1e2ccae9712b46a81b4b895d0d9b365dd7d2b46a9ee1ee6d815eb387713e30d7d2ca2ceb88c585f1b319b5f4ad3dcdf1c60a7afabb95b1c15c4b297346cd30ae8c79c6be9730187059bd394cc93904b1b666c498a31c654afa2faaea1e56415abe96f3dd9710f051b3a6457702059d2857303dc2bcb366c5495a4e4519e905dca9284cb5f433a7057719d5cc38a62cad5f55d1911e35f4b7aca010cb33dc878e318632c51afa575670aea1e45c5a98a7084c4ad1aa15a0d66ab1e2ee16a9796632c1aa27ccd8af18a698be8a51022bcf798b19d31659db3165106699666f8d78a383b9676ccd184f37cc314638d7b)
(k 9 20 0x3846d4879be09932c4517a1461c21e4e312e3c469821cd33dc38c6f8f751cac9aa21e6246255b1811893caad959234312879170ad564bd3942a42fce11771d50d254c63c1e4b332db317b2be36636cc54bc37ac49993222a68d8689863123555d3850f0b487f62cd32e2041b661dcb309b316518314b394a2cc51986196648ccab26f8cb95311b56cb49771c52ce11b63cd3ab6c48d32be5ec30cbb91b1a657d7138c18936cae9c234cb88df0564c337c69af68b8688a50b32bc32c041205892cca9037d8b2ce32cb35ec7082d4d51667d4b88ac9be699eeb28649c51968345e851cdf2e65dc05934caf91a4486f9475ec6586d95922e5e9ca1c63c4698699ee1be3dd4710f564d5065989186186564c783b12628ce543c354d3028c572946495915945cdf0e115257c5ed771b614a564c338c0d2b49bb1c66a4b897746c040af664c69ca9214b31263846a85f8bd1aa699eeb2b3a0e298945cdf0618cb0768b95926437ca30db46c68459cad0e204ac484c8712c22ccb3ab672833af398f0468925981758928c2ce62cce98670a1e34c0ee598c315228cdf18911b56cbd95f0b49cace9c60df1663846db8612636c59b2632669a2e0b52cc6999d3dd655f41893ce2ccdb09222d1b06b1666f86758b1c21466fa1e0f11465850f09b45cd53b40d36cc59c40afa2f409c952feb1265cbd9da037c1eeb3b7a2d589604a90604a97f5612d21672eec08d98ed5857b295b50688cd294be8b52ee1661a632cf7236d98658df1361be8b91b56d6509314654c1668791713136610cb7952c4830d0f1c6bd8175172b66995f3953d)
)
(br 118
(br 154
(k 9 19 0x76d892b21ec24c26c59bb6c782cc71b1e3558b09c90e36db31af2ba63cc48b9bde0508db166d7aea5cc624baacec5826cdb6cd5318b366af8a999d14203384f1caa99b310e1ecad0b5354b30e50991aa25c37b225cc9309330439e1acce8c516621d7f17e51aee05f14e59cd7942166314604c899d146304a15dc142ce98b57c2ccbd30c624ba84f8be2e25646598619115a32571078aba172b889eaeac48c897130d049591aa1a85c5bf1aa6241a612d712b20dab7eb3b1ecf817ee19d3096b886dab26254f0bf09e9753224394f62421cd5166d98788a3181312c7b162f664437d712b21be2fcb319672cc36841d3605bf34e63c3c6674c9ae25fcb9864b9e6843fb3e0bf0c132c5ab7e6189e0b5186aca721813426bd731d35bcb38604c49a15cc6bcbfaea3227a56762c2b2574ba845166508cb30d533cc086548bd0bd2fc448e31361e626c658c10cb13654cbd1bd3123942f5756747d145064c7d29c5f8e33042c8f362c182698f30bd1b62489c8df43cc50b50b798f2e62d57128a3165c55d17c2a6658c138d313ac0b895abb9391aa27205e46817c3588abb84d9aac787089b324d305dcd30d31c25f95a3541eca32cc26c628b31466f8cb0cb27237c599b68b87184d8e317513e458c32843145dc2a6bb8c35d43a2baa8a574a128c1e638c18aa99465092e15a728569710509822b45e8c563cd315313e34c3048b324ef)
(br 162
(k 9 18 0x15305395a08a234a1053d7914f82cad15d304690ae8d51a48d8db2cc3365095d2e25f49b45c5f40c30d4a908d3246a94e14e5a834861952568c89472ee989e626214e21c6d94275829e4e5d51676f42a6c79930bc64cc7861b7272af205485d29eea9a362cbab426645cc5d57939aac8784ccaf2342789672e6ae86f4a796763cc99995c425ebb85a87987994ebb8c59863aa978bf5e41e630500af2a795b1995cc30d675f4c512f2a61ca0c10ba214ba942314a90ae982699d61532ea549c631e4bccd8186bc9734bcc799b2a4ae95943d9702cc6294ec997d2ce182324be8cb1fc16a538d5186458458c317e5f45c5312ce698648c51712f2c986f5993fa5645e55d2841c4c78c55f4eb0629460a719234c458c31dc5997d3ccdf18b167262a784598609366c0ee49aee30ceb38c0d57ecb897d31618abb85097d0d662c9b34d175ec1c65f4728b9182bc8608b94c43ccc5060af20695f44288b3143153134c39a5f4c10c78f28ad75415adeb22bc9cd0e3186be952332408664e297d5e55d2842842847d13608b10a3e8a113654815a4daa65dcd3324ef1790650e29a10b55f4a91fd204ad2841c637cad2cc394c50c5332ac865ce295aae859c50afa2ced89914f4e1)
(k 9 19 0x68ce68eb19d5fc32ee697b62c39ac5aee346d08628e68e6891314a11e22f6316110d32d4bd17b18a43c3e8bd8d30c6314f10c52d4e519d2f63bd710b91ca0eb6ccaf96a1bd33a744a98b3b66b8992b0817ec58571664c4af95a06b2b4990a7b123122e664c24b3aea866d592ee2fc87b6a6280f22e579754565b53541665e8cb04f97b11b57c124488790e2bbb3a33a715890cb93e2a4e29826282a51b19617a2a4c55d417e32c599e614e28c4da2e18a57d0f354f10264ce8710bcb09161d62490f07589243d7709b37a3845c96154c15210a2b4b0936a9b8a59c18b27c17cc5aeece83595a40243c3ad532ee3c424967315753241a162c4cb026fc2fd774026641be2e9c9624ac857c79b7e1a12b4ce9dd5dca9821cd59e2c4af206f57929e60589784e48624350c99e2bcb8af28bd97f1a15e4cc9532ee9882a6ec899684c0875887136ce86cd53714c9062d592ee7459d1891a1674bb9e2ba942ae85dd8b2e6030d9b6cd710cdb02764d09ca0b51523bce52be97ac26246846ad89182312e29991813120cd604e5342b08568db1d637c19b2ee698f353c6183297318625c6d9966280712c20ecd318632cc56ec15abb9935e4649de066b7e604684cd97753cc50d0aee6058b0d0b3662d672e6bd83ac5ebc2684e498165db50d9b7a6843fe5fcbf2e6da8c5aee625755749cafa2725848157d046b025f58917d2e6cb8bb8693bc07d16659c77b66a987b15d6f44f8759972f6c58fb835ef898b7dd9917a684aeaee322c4857d991de2a4a55d4262568204652f41772b4779a636c718592623ac59ccb2fc5986186457d0cac48568b35ecafa1e061a1e34d972f657cf139463c758be8cc9912eeda9a63322ee59c989996d4deaf60a91722658118137a72b120e5624bd98b58446c0f7b1227d8b0c4b16bba2e3ac799a6ba83ad7557c3ace12d53d)
)
)
(br 158
(br 114
(k 9 19 0x4c4162288791869a82146f96715e5884296626457ccd97d0df30cc495a06188a21cb28b35a4bd34c3225ec2793963cd38bd98657cf10931b63ac57cd78bf1e20cd186778eb34c8f08f1e22fc3acc78db24c3ac6f95ec588d8a910f1de528cd1623427dcde95d2b46fa621a637c32c6195343d67177312336594588db38c618930e363c5941322c4d1aea594c4b2232230caf997312dc8e19991622a485cbdb02be8afad2878588991862bc928cd17d1992ea2c4c4b1e1c4ad0c32ca6f9a621e46c5dc588d1174f16742d45f99d19a1865286990f2b42d4528ad0a516a2fc5688649843d251c62b4af0ad16a0b523c205310db59c7732c13132d0f37df50f45f43ac6f415c4396f316b4a1e19d16687afa1a743c128ca0c32fc2fc6512e186b7952c48c488785bd0f2a57d5ec0e313620d8b17f5dcd9a1eaf8e10a38e6a625f59d3bc15254cbb9f518b57d0f153146779e23482245a85d34ca997714a1d6bd8bb8c32a6778bd8c58df0b515a47967166698b78d32ce2cce10d99e363c3e9debe887846db31be6986a57d5ec644e11deb28ce965332aea8a31e28c1967596a1de788b31be05a95d2a5891175ec5ed7743c1de37cc315e698344328bd132c48f111b15a264d30bf1b637c6991b38432c8ba6a1473c4458a505697734d8f3be05059b3645cbb98f5bd5b)
(br 94
(k 8 16 0x5b10e499531661966489c8c134c0d3674508690f6928af8a90ad89b5d4ce8a524a2d4a10b54c4cb09c8b521c328853a20d32d419087196284c90b5192249827591b018654d5f32e34e0b0d346d750b104e30c5d4c10c13ac698648cb36c2ea574c13dd353c42fc64ca984508f34dbb1750d60f79b32ca4e49b0be479a6382a9b1e16534c165175302a99365dc319a61ec54cdb1960964191e6482e6649061651e24d9771d61a55313528c7d03253532c608a50d32a630ccd4c4ef)
(k 9 20 0x30c798b337c2ea64a2e18b2a63047999271834c798699926f9773dc15e37d0f1ee3ccd103dc71992479de33a645029ed3626042855d1c63bce10605473825dc3e9c218237ccb8c5abe87837c548af0a134ce11962e4689ee11e778688594eb3246a4c08ba96517d32431ec09a1304e30e336c5dcba865d756443257d17d604eb05094736c5988d31e5dcf74d42ee62ce357c63c30433e71952649de2ce2cc1667b8eb284b08c9384a54942eebd8af17f0928c15d4b28a162c344af4d4182bbabe30c26a4c45099615b344704644d13169aa4a0c92a5450bf1722845d4bd8ba8c5afa9a9a2609d61422a4409a615b624a28c146c8b8a28d30d12f634c649827b864462d7d34460854c619822044f8b304690e0ad5d4beb1667cd14d42149c88317217229c5799227cd33cc093146928f75f48d868991152514ccaf60eb2fabd91b5d454c5f4eb1ee3cc28c4c4cb17d38c798fe0c928e798baaee63d5b0a12ea34498982071aee54cbe8fe305814d41962a4eb18b21ebeabe5a4f10be9811fc758be87f4d43ac5dc9a9b31fd650508af3ac8bab619f15e59c644a15f4dea8a7096a03cdb31fc609426e45ecaf8d20ee872cc86f9a72e6548348811c5575f511437c6ccd4ace62d7d05118b36c0e86991a164648778e10608ca6d89311b146649520656648103488133ae696919211a324c15741e63bc548df5d4754cc87b1e69c961115650a98774789a657c45664ae86483dc7799236c44b322ba40aca428709752ca04796634c34cad384789ee28e6f8e09c643c0c362d692eeaf834d470d323c23cbb81fc6091e429920a7324590c928e36c518fa77a4a1171c63dc79af60718c15d59957c2e6648693bc708bb8a133a192b49b52a657c316afb8a2d2beb825282e4568bf6cc594e115f3c4718799c11c23c55b2d4cd)
)
)
(br 162
(br 174
(k 9 18 0x1771a23240c933a778e15dcb9b325ec1c2bbb42332685710c5b426657d01295936a469352ca2ee595e11a126b048698d09711715fc19356ccb98b5f4bfbb26f8735a1192548b294f0c92a4eb26416223451875ae6be86f8175790da23433e2c47737d7d34c1a613d7d021ca91742688d3ac8d812e2e88d5dca99de508d39973361d92e25ecdf2b20f31de2eaf2d08f8b526d4f130445c1d6498cb21e46c778f35dccd8bc95919962c36666da95ed65674174685352e219b45c2bc5f8c93cc708649debe95a6285dca3bea7042e81decc9425cdc508d0ba5dcb3b420e13dc7186acd09b35e4649973bd7d0e68c90bc8bb992cc91a3c45e5a977411aa98778f15dcb3b420d98d31a22a4eb66ca38709995dc8d830cb9aee77afa62a4a1655e49a82b57718a265a10bbb42344564d4877b425e52511737c6a437d9d1cd1a49902eb4251cbd843da14d4ac95a1251d92b5771255e5f52346842e6e08d59dd39a67ccb9c55e437c5997915a1e5a11a438ad49795957d065a6a32e4d4c51de2fa315173c4e5068535136568bb9651f4628798f713512518a2e4568ba1127341c4ad18a3c95934c2fe684c5a6a18a7099743c2e25cdcd2621c2494e69995e5f52343161bebd9972ced085fcd0b3aac831492b422c4ceaf218a1a5713c4d5)
(br 86
(k 9 19 0x1d53323245483245a9593442e8a93143666e4c789cbea4686515305a43dc50ef2947d4e296a7288b90f1a210f6e4b53326aaf21421741c2ea9523441a1234bdbaa7c5069c50386a98b171452af25fcb397b82ce50bd9ca344d564418a528c88b521ee285a9aaba8c88c95c406fcbbb82599c2344f721e0b3384e305e45e4deace6451734c879ca12f1c2878f765c34c228811a2394ef0779a62d4c8af60e09a12f272a1e25e2ce8b9be1a27998a0f31937060b14233265cc89862c43aae08a15dd3505dcd0999384384cc9de368e09523441be708ef0df284c50a12ea4e4b88e09e5664285a14d472c5abe81532ee8b4e52343266294abc82eaea16a6fd710c52ea5c4689aa082d17394508b334c6fc598878d3172ea85a89a285350bc99932e878618b31a66f8124d317e7998a11e284ef06f8ef31468863cbc9de3dc718a92862d5f5cd01e43ce0b5f41a4a90bae0837d5915b2ee38477afacc88d10f1de3ccd100e2644b3afa8b8ef38a698186d99970d6be9912ea5650f3943ca76cd0879b26be9730518a90e9973366be9ca878698c3146778618931de718699eebb8ea8bbafe1e6b9ba21db27c619a107790f6cc43ce31eebbaea9a87286d1a210f1ee3448d564ba845cd30658af43c798f74d4793559d)
(br 190
(k 9 20 0x1733ac6f8c31c614609e66454982344649de11a43c2ccb994270831e31e4bb6665ccd9672f6182182698f31860b15e4142ad9736a41e63bc75aee6fd9d6cc6f4778eb33a5cd7b1671bf386c78c33ea51d9766427cd385cceb1e69c97519d6c477846c799bf6746759766434e724d8b3a4e42f26fd9d3425d4d8b32ee97b7544bc5197317718666c58952075c166c4f10178ee24cd33cc27c758e143c684ad97746c20c5198f1a63ccef1c90721e4388bb89f25e5ed9d1c212563c6f8c12862d7046d0c9b667044bdb10cd8f3186685c159c705732f65fcd4ae210e12e2a4eb23645c324db0eb384162758ef1be122788758ac9be468d221e46caf344092369711a2182342548758ef1663ccd10695c4f10ce9d65cc7792e1733ac5ccdb06b37d0f1f4c50a311e2ce30c879be36c708469d61861a6c78c93bc1e25cc7591a2bc24c77aca1e20f24689930cf319613933a20c1490f2e6df9f50b99e2bb8972ca1e632cc91f53508d16232c508d13ca1941429c8cb1a2324594589823e830c598a92e2344f10af34c8d91701c4438da2c4649523044c88d3ac7098a0a32e6758cb18646c63ce308f1662bc3362a4eb284e10758a11b4cc8469a23848d98a0cd9d638c6d34d252d434c9a8ef09a8772d45291e1c238c69ace03da3628c6f9622d4c50314d319d2b6c98e363c63c4791b1c6438df045d392366286503498a2a46e4b1495790d311eb383bc69a4a2646f83889918a294691390c25ec931ac8d0db09291a2645493543cb309b0ee26434834c6d0be2ce349622941a4499521c620c3149792618a46862aca5a8cb174272e688d2de08d0d28782e9c12d4c50d499d3c264565087b3abba6a1d6bd8ef1f4e5)
(k 7 15 0x879660ef314c91b763c33e3bca526a63c698d5644324598d326a0c93bc598bba36628d55cc1c2bbafe33613568c7798634cb9ade2f651c43d12809314ac8788352a44086fc5187b16638c498bd9aac78c30d5372a38878d99a638c46c519debb9ca051b1e24c688a528e72834c8339a344d51e1315995e45dc418c92b22b662c779774d4759791a217922e698ef1be6449791b3940932b2618bcb964181a4e6a1e5ecd135565)
)
)
)
(br 154
(br 174
(k 9 23 0x64ca98f137c548cb19f2ea6045f456de562467cad94f186214578bf8cf9b319f366d38a759ca10af3c4df16708d19d5946194217127c619e2f380e25ed893c4b317d1a93b2664ac99d2e2b299208731660aa67985fd7716636c59cbf95337d0f030c51af615e594594be986b39be8b81c4911721f4428588588f10ba5089732c798758f3324ef0bb86d0bace8d48bb965674c92fa7083046490f37c2e4649a618959caca2e0f32a62cc6994f37c37cd13dc2ee54cc915331230c5989f1a2799c6025c518ba114c128462cce95b34c11e698699ee649de1c533a56c6d1591595dca999268434d7d384ad06497d384718284649a1304699de3dc2a4518db1be1bee48f3854aee30ca98c10a710a469d61e2604be8c30518c110ac597f6ec3acc93bcc54941e32a65185192e36cef21e0499e2e89d63dc069d5b6a52518275917042b7a304658ad17e77854ccb15a6a4f732417d5dca98c99892faad9313ac7b8ad21c36c5191715a5997a3163cc698df22e17e7b8b88df3661a6799171ee46859ccf9be17e32c5783c8a3196599e62f432c4d9ee06587a618df16628c5fd7143cf135464cc597f06f87a2ee5fdcd0b9b9afa8438eb1aa5f91a2be15e45c3c8df1a61e8af9c63bcf118908b15e928ad1bebe8a38699732ea32ceb1e245c6f8b356ce5)
(br 86
(k 8 15 0x2fcef21e322728a1057cb9b325dce517f7b47b5c90878f304eb98e79a162cc998f2beea8ed98b2b21ee38c068ed98b27c38c7980d30dd11b31c63947baee1a62ce38cc59771e4d55d41c23dc698ef1cabb8f33463a23aa5fd77342bab0262434c658f70ef1c63ccc90c934276caf9cd1b3346ba857cc92ea68d996457167437c59877abe3042ce78db331227d7502290f3942ea698e53bc18b2feba8fe718708b33dc60aee19d1826457764c19245d771c6ad811a1ecf322e38dbf06f9a62d4c35c57d)
(br 94
(k 8 16 0x428d51823240855dcaf96f1b1196305713026259d05a9662ee30ccb1822e251aea1462d41e8619963057d43c15c8b89c97d2c4a99b60a12cc64843aa61892fe53c2b8b132c17775436993182bea7254cf10b52a605edb5272c79366985b354f706f57718ace8cb063d31153186315250f57506587abe81ac4d8a762c5d4c59bd196ceaca28c2fa32c51aeaad86746488724cfd8c32e6b88af9731bd2fa1e82daca56d3907d1752faad8a729e05f19321e2d4a71362d8c962c5c531304eb0afa1e05d4cb43c930315732627590e0872645f9a61e816a6593917e758a316c10e879b61e2234b30db14624c18a6985b146c7a2e062aca196ba9d6ad9ca04e5b30c6478c5162698cb0f154c2ca5d4b89472ee2fca32e654c5b0830b2975305530215bd26c594c11ee27cd3324ef)
(k 9 17 0x11e608591662845c8971e20ef1d6d995b1e66c42c4c118f362ce8dabaa1d61d656c798ef5942ce6f8ef1e6c48758ef1e661834cef5dd7518913e62c758b13262e630c24a50b7a1e83c8a9172384589059422bc7f0b1305390b11d616261ae2628162608a112e325bd06d9e338cd99735d4304312594ceab6684bbaea32624c598879c23bc79b7a628fa0f14947985cceb22e3847b8fe9653cc7d0bb86287d3850f1ee3cc7f065de731e6ecbf85dd89362c5b9a2caf29673826087597522ead827cc11e630d712d42c45787d1652e61e27185a8c50c54946f8da1e8628b10fa2e8928df56ce51990d31c63945fc7187f182de9d55dc34c5dcc35bc3bc758d55cc62c3bc8b8e31cd1cac59930e5645772ce1d63cc30cf09aa1d643ce51423257b5941976f4d9ace6446f58b6241e2c88c9604186324b3a2e5fc758459f52ce3c4f317f30445c7b8bd9ed08713630c57baa3dc3624c8c1664f10f11322bc3ccde90a24c26599644d55c4272f68d89810f31d69c86cc609e643c5bcbb8c3146778eb0c4b56adb7a36a6a6051b50df1d60bd392b6ea859d05b7a1bd37c798eb05eea84a6286244c8713cc302c596730430c698f32ce332604c10fe9c96a01c42d88719363c3d3ac0f4ef1be9c95b394099314619e62943143158130434e27dbf675715f48d)
)
)
)
(br 146
(br 175
(k 7 16 0x1692fa684b295338636667c67c9701bad21af6055d0aeb02304ceaca15d5957d1652a636654da126c19c5f0e4b1665cce9912facf9a65dc0c111e668c50e25084e4b2af22fa389a6619de14a2fc334569a625cbb8c30ae9791aa5f46756935ec588708f30ccf8344c10d26757746ce31be0d9ad24e421c629ca2fa7084b8cb1695fcdf30c59462d5d2fea985f58b0d6048b3a30435b16b49c60c33c654d7f5dd0f)
(br 119
(k 9 19 0x17731ecc8e50a1182ac86486f4a986699234db30c94bc60ad25e815362cd0b7a32cc90c5992335915842f22fc2dad20698c318254af2508152a98549a62699218a34c6e430d7729e1796e5bd2843322fdb364420c2a4d31af316719923ab0699a1816ccbc8bc9814bded594304588c517e3c4302644cc8c0991594a11ca3c45b0d98c12843485e1c5cd06ccee9a638d8b05cceb20c5cca318638d7718f18f192cc83b999186408589ca0c99465cc5b2f210634cc92f5590ac9a13223c5771791a66cd8f4e44e45dcdd98f272cc85d4a118f5e42a5910993265dcc92f565674754664136d992f186bc864aee314205cd33417328c718c35dcbf96f18b2fe1866ec64aee0c36ec64a5e34664cbb9b363d691596041eebb8395d5565790758a35dc34cd9b1e9c8db8d985d122314314cd62cb7864cbb98f665795959d2343243947d46092f10234472b7ab482f4a114a1c5cd0774a932462ac2568eb99b0a11c4cc85b0cc9a638c979922e6bc8cb9737ac336ac9eb51c1ca718c35dc18634d9b19d186bbb962ea0e564d9d39265d8f0eb1165cce598f0728a166ce599905f9fd2f4ccaca6986f472af234cdd9cb30db31593663262d27185657930c5a4d36f41a6ac8aa2d219b34c54b664bce57057d04f993684b097532e5fc0bd62d69037a61a8e36da332638c64afe3ba6857566c3566858b33264c0628d22f4a71eedd871992cd834cf38c91c6cdb2e0c5192698c36cd7d062c3894edd85e992b28649a11ab0b4862d9735e3acc9356d9b7a366d485a5dd3526ccac85d6841921863fb661b3594c16646cd935e42f2cb99f1af73d73008a595b36bd8b5d4774305995fd5315329e5cc1421966495a32638cb9afa60838c2e9c13859d03f90662c318be98653db35dd5d)
(k 9 21 0x2f58b142cd99906fb36a39792a61866cc2845a8c92ea316e686f593186be99d2ba7591b0a79922d4ad99d38c4bcd19eeb28b797d32263ca9a7209b674ae82a6fb99729e14719225c6b10e17453ca32841324d8e088d284bc8a32fc3722344c97d2b6d98a12e4bd3ac354f106d1652f416526cbd2a44f8b117209910ad998b2cc2a6bc8704772845f9d63c4db0bc91a54c5f8a708d23c29cb539427c5885d59b31e0a936cacaca51ccd1aa6f85a9c62a60d22c4e50cdaba5a466c66dd3346cb8b338d1b34c68cc998f0cb18621db305d1772d24bccb16a584e505d19612f62cd19b316654c439be6d83b9aa1961aa32c2e997574704688cd4e4f118f25e1a6d984889919634c03451b2e5085496515e2fc4bca9b2e64843817e688bd564bc8f6acace91a0af13232ccb97a1322a4e51c92e630c0da348bd126d99a22ee66cdd97932ecc811a2f4d32eed9b1ebe86487291a2f40a96cd9b0b49756cd532ee2e85ccbaaa65dccb0db53c05d1361ac53b666758b40e53cadaca1732ee565b319d59432434aea56ce4bf20338548ba1ac53b16585b32b61b366ca98c9725dd5742842144c8a33240e5564bc9656748d73c5dcd38cb05a8e55a57d2f22a65dcbf856d771a665da719653d5d272e09d631e5dc2babcaa63546d9612ca8d98a1777843dc9783d0cd1626990f0fa0f71d66f5772f21d61ee51c8d99a1f5912842ee5bc66b32204c956464c1b35dd9937a7243d0bc8c52fede8fe31e0ad1be2a50f16a394698568d33ddb34e57d0eb1ee1a5610629862148d8811522361b9204628d78c530c8db32668564c883dc7591b6ccb518acc83ca5a90230cd15f5650b98685772a65650f0c51265f8a39732f25dc2ee59ce495b774e295a50bc233a05d11a518af43c2ee36ca98931c61f453a1e668c587d4adaf25846f59943cad0a315e7599230219b34c579ee43c2ee2bd0f0a315e7598a0b9b66878d33957d574e1)
)
)
(br 114
(br 174
(k 9 17 0x594d09470931a2684ac94723415f43c8b386b48ba9c302eb4224c6db1215eaf9e23ac2f6718eb02e8bcaca32e314cb0cad98db0fa8e118a5959d1aa764c4ad287830d7511e2ce4c830cb9a1e568df5f424c22c21c6f8af0948d0bd1812b46fafa3acd30d98f3a1e34c6f9522c4579e21e865d65342354354314354d32c45f8b30ad1661de59cbf0e13ca8781ab48ce83bd696d4b28598af0bc16626456b66685cd2341de698dd82f1862ccb9a3632c758b39be1692cec49a137a87afa0f395257cbaa1e45c19a8d9de2be5dc2f3c42fa37c518d5334268ac97d126468a217525c428d31aa0b6186be8f110f0d32e6be8cd46c30c218d337ca910f1a6334be88b95337c26cd52c41c55a44685f9972cebea1e34c7795a1771aa54d0f1a651c6f9670582f443cb32443c859ccb1c25488b8af8e1166878788d317e22ea7afa59c430be9c257c77bce11b2cc68cb98b12fc578589aa32c2f0d318b57c28cef145f51a418a3445e9461892fab095a2cc28c758438b35f421cbe8b35dc28c618879be8b8758e31e234c6f8b351c2ccdb09437c8d8d31473bdab1650ad2ca3548d1b617a2bc5f8d30bba1e34cad5f4354f11855b)
(k 8 16 0x2cc354e31261d606b166cd8c33665288d8d524caca1e17e166344528c89772b2cc9750fab12186b797ece8350a3014871244bf12e1661d6499593264698a0519be32d9315f11a718babe85287918a24c2e9590624688925ecb30d595257ce35f47d0619de25e31435436ca320c57c7085198a644548d215f7dcb0aa68799a01498a6745f887af657c54afa0913156904095943c8d02d9467797a1be0c50d2778df0b12b22f2758c995945c2ee17cc5b768d8df1aace91a2f62ee8d9b30b115228cef3346747588d023c4db66c78871668d8d52f42ee2c59d046b662bc588bd06a4085dce6a36be89311b3146dab66984c8cb1aa46c5f439a6ac7d37a548e11a62c262ab619331618a598eaa36be9174bcb5)
)
(k 8 18 0x17227cf323616211e569ee38cd32be04f8bd172304589ee46c798e334c0cb97922cb38ad34cf33143dc14745cd32cc3e8c538434d5f5a45ec8d8e11ee2f232eda8314af8f2e680d4629a67d5e151c0df1ee34b9a0ad1a5e117405389f3cd79376698e104f8ad34cf724c0bd26c569eeac8799595948d1470d338c2ca5c89f3cc9717b2b257c169342ceab25ece31a12b2126564b0ad2708f743c19a5385796606889113e249e645c3cc49ace32e29c1743c9268798a0c5a8e8b8498af3cc7b9a622e54c8d93618654c668df57cf1)
)
)
)
)
)
)
)
(br 123
(br 121
(br 154
(k 8 17 0x29e3c44e8568f12bc688b51960d53245f8f10af35654c734ceaea1faa29592fadc8674acb725c60718b06993e325af0cc1c632c6ab5e3386988713e1a63246a8e310e15a578cb0af27daf2d4c106e4bf14e0af20c9f19634436cfd0fd10e698d50bf3c4c168410e718c91e232c19cdb04f95a6f8435b90ce2d4708f10db32465b2609d3046d8cb1a23c5a12cc39a509b90ad0d3234a999218f03309a2b5710ad15eae9922fe5f9aa153574f14c434c658b314f126648be96f0d127c5f8af19654cb514f13e32c2fa6897e2bc2d44a8cb17e698db434eb)
(k 9 18 0x171037c658c15f4338eb06d2c24f4549927e9431e22d2312754a38668c9189665811d558434d7d4f4b56d46242fc609530c92d4d30eb182322312608d34c49e9690d9ad232298ae27eaea0871d669943192384304658db1c20de69cc916a0d3644ce8269921c632cb55c4fd0da8d11a62a8698d66643aada9a70b4b6ab89fa66aca13e4c43246f97d2fe7e85097d17e4f46047ec0e0c96d4cebdab2aba04c4a91fa34cc91423a8649b91971b6304649431a69886e4c13adc50b49fa5eccb8a91d6be8166e5b721a719237cfd2f613e69b2617d19263cd30bf38caeaee0c11662bcc90a114e698468cd1727ead2081d8f3665f4c134c13e698fd36c10e24c4f9a650cd13ad650a92861fa5bc358b95945a46f8bd8df5f4758d115206b0ce7eaca5f850db933a1acbd9425286cccb97b5d40c93f575286b482fab48eb28ebaac2182644a38a9b025f434c758b7afabaa7a5aa1a19209f17eb495926269863cb88c92f2b49d50bf4c4fd0c12d20af172305b50d62d25f85c9a68698959418210a334bf3f4788d98672d2192bb9530a717e37c4f982698e1574d51792ca0ceae8574ce8bf13e988c134c2eecea8638408b4c46e45f473304d30cb38c2fcdf1b60bf126234448a5254ae8c1354162758b33841825985988b14e19881372649fa0759772ce698b2a863853d2d545)
)
(br 139
(k 9 21 0x354c91e22444d4b28a121a354af19b1b53345c8d11be3246a8b532c385130ac86f9a643d650e29c25a81425e8fd1926d8649c234c6fa6a0df4f44e4699895f437d5d1c20931925bce1172a2834c2de9c9e227cbd05f43db36b396f38535684b30258bf136698af1350cb096648b337c334264ac8730f60551a650caeaca4988688a4bca119219cdb062575302575353c437c6d9b91e21713bc6f8be9b66e5350194418d3172dc86736c58acac98b502862349b1472e5af34c5782ba789362e4649b66a81de27d352a6698d127a2fa6ac5f53d1720a11e2bab122eadc92f36c6e4c917515d28a54cf11926ab42608b28c90de43c418bf1ab26a1eca99aa24c70828427cbd192778cb06095329c4f8cb3541429a8d5384d319116a324a19450699fa3564f4c0834cbf15eaea6a594e12cd771812ee2ee1b3304db1be062cdb844de97a5dc6f9faba8c48ef1fa0db1de7e94a3857d16a18b36c7086d99d0b336a32c6d4db33a5e8df3f5650db0a9b6a624ce9faae832662cfd0c113ac48e1574ba9aa17517e6a8b5025ed9aea1422cc5eaca6d8698cb2e6574d53f436dc106d8d5594bba8686ad21fa50c136608205db326598d328614376caf2b23025dc1a624c409665f422c549d563d890cb13616ca19135ecbd59450c658c12f618f166608bf1969e8b28cb25ebe90d2d42cc2ccd32862bd450be8a71fa5741665697e2bc6da8a0bf2cc6daca4bce10cb28617d3f4bd9130cb50d4532459c1a66d8e12f63255d0a50d336d65354dd)
(br 109
(br 110
(k 7 14 0x10a32ccd1927e94315e192868c794325e0b314a32ca91bd2f43f4698eb9523381d4ea86d2f42f41ccc114a14936c48218c594f26c4f4d5b4e54d5d0548e1214688d319a0eb27a1d454ccd2cc538d32d27e85488732c8159459cb29a70b30aeafa594b89827e8af1c20ae2ce29d8f29e69a8a09b5948695d0b29827e8c78bd34cd5)
(br 120
(k 7 16 0xb32861e726cd38b7a7232c2ea26d9b3042ccba85b2c4a39534d409316654d353055d2d20be94713eae9793046884cd7d5a45a49a9752952528a26a1261dc688cb26229c57aba0c79792d25d49b304bd35453c2d2779b528e929430d328e54ca1a7a5f4cd)
(br 100
(k 8 17 0x26a27c6986a85f5692954f0d313553d311661320ae85527cb30ae1bc779fa274eb06cca1a1aba869d431690a117a36a295d5154fd05397a77aca2eaac8594b997d64c51d694f43f4578cd1a6304d517533a5640a5604609cb1deb2b265f53528a26a1521669a8bd3f4eb1354c5b910d17a2ba6689525e26a5282cc5e89e94213e23d753f4eb15d2ea33a6e4fd14a1d69e9821ed14a4d5754c42b25d5351a63f4b28c13544d029c650438ea214b33f41942bcb312a34d0d04bcb31425a42a5753f4eb2622e237c4e8a751481)
(k 9 21 0x10a1390694944a8494b2b2242966058a4ab4821ab48aa3bd652ba5f49e9821be9899a08515d5944a8e12cc759311320712fa63c9f17d2ca1a49b09b0ea599827e85c95d09b29e12227cdf15d28a5ca620b2a1a3f45c8498695a49b304d50b293519307a4357d26c49824431e6a8b12249b5a431e4d8873ac27a494b7ad25997a1d62cc33a4349c9fa1969e935244574b492f26a4e83f49e93e1fc1329a84caca4bc4f49a89e96926a7e8b49653024c4b9a1a528594aea1a428ae96925e6249d03f89d1669a84394a1146f434a4a10e574778b35944952f2f49b165059a6a5e810e2cca9aca5e8952ea3029a9fa26a5f44d5472e64c50d0be9352ca5d44a9faa2b72608be9431de26caf04f8ba9796e421c4e9367e8438495652ba4f49a80f43d936439825e9520fe0735a49d26a5882f452a4a434575452e4422b485d4acb9617563c979de5cca3a4a1692b2baa1a052aea7e8d32a651d3d1752625a55d16925e2cd7d12f11e1cca78cc9023bcae8d794f1993bc2f503aba608869990ef754a986099d2a6aead2b299a0df2ccb487e96927a4d44797a274528b28b29733429e97d2ba15d3f569334e12840b35953d2f257415e23d251065cc5e9533bca290d0b30652fa274c12a634621c574b32a65ea6a1750c115227535284b497d2bac48494bd19a5a4e113102ea5e4552845e441b262fa6257326c7198235e20c24a594478531e4770ae8f2428529531792d254d652846096631e53c2e64d88f3045999617929ec98d3ae654c2444e8c110e5997a0bd2d2529c27e862ca79623045c8af3550f)
)
)
)
(k 9 21 0x668ae9423825e46bc5689f2ccbf0ad34c75a4a02bcb31d65f8d34942fc698a13754517705f8d35dd3d2ba9a84a96f1ba0d223c34ca126624cbf19a7e8599be02f87f1be7e8dd34c2b4b50dd16a66aa61d61826e824d353847791304993e2fc778870bd97e609c60778e127cad0c1334d304d4b997e24ceb3f41a64f8bf15e6f8709351de0c132e27c758f14d43d82146093e2ba47820565171322a29ba7e8e12cc514e08fd26a6f881c5a9820a110e7e9d60ad0ee4f8c10fe38a59445ade599a61ba3bc1c2898d31ba1ecdf15a538788eb0df3f44345a9a66582ee9a9c6374708eb0eb34c3ac6e9960ad165374b31967e82ee9a9c63ad0f24d5332434ca9836a598931a651c5f9d637cfd16a33432e27c69aa6868928bfa6a2d4688cd09a8953f45a8cd54ce12c42de698598bf96f0de7e8cb3ac6e8ef02cd653f45393d15a7081754f4b33ac568dd0eb3bc1732fc499d67e85982345a8a12cc4d4ae9d69284d4eb2d27e9c2a397a3162ba16a7e93527c17921cc11453225e5771ba3222f2bbade6989a88688734c3d9be44c2e4c582d4fd177384515350ee4f82fc931cc6f824d7b3124d4af10e28a5647e95d0b117a15926c9f3042f2aead21752d27e9354c4574dd34c3d8708d315e434a2a26a389a826a4c5b328a5a8d323ccb3540332c5af640aca6e8eba8a0102d99cb18b54d6528a758cd2cc6f9fa3bc0ce99a58468a4a374b307e966a29c23552f)
)
)
)
(br 135
(br 109
(br 64
(k 8 21 0x14524abe82cd7959409b32c6fc1be59cbc996ad8ed574e502a45f9d632cdd03e9ba23c4d979395650ed27abab122ca1752ba584d49711532e2b2939083126be9662a4cd0cd3b42746f8a93942e25f4cd2c425c5c49d08b966668548549be2fa4e9ca63ccb1a909d5f45c5451932a6b28b48b12b637d7532416630c63ccb98926262c32ce55d5692722fa6a4b89895745a4ba9892e22b6395a9594bd3f438ccb8ba8951925942caa986699b1fa71a4a4f5690a2a9e6cd5b1253ac3123f57528a989de21a1fd374cc8e521a5a436286af2b287e9791972b63ace557417a34464b2e6fc63c5e57d2ce5fcb9ab60af17abe94a9282ce928dd5f4b28729255e5453840e525d790c4aca5f4cb96f09715e71b165644f4729d617a1fce090d3742fe32e7e90d5d4186cb8729c66fd5d4c55f)
(br 220
(k 9 18 0x326cb9b562d692e656c564d4af24e4236c788689f31ec587e9de38caf8d58bfabe39486ab23acb795b312ba8674df8ef5a4b78d19a15d41ca3f468ad2285891891de64d53063da3366624baad2afa7a16f3f49297319d35e3ac54d732beac9890a9afe674c88c5981312674605a13045bcc498b3ad754d40e50e33167e99d5e4ad87697559cb7b1e095152304709bd1cabc97354c9e8ba9732f2aca8a0fd624c08c5af265c648c499d2ea32ebc8978ce9892becb857346c58d1bc65bc324bc8b338c1fa43457cc48ef1c271b16a9ad23661824bd971de6fc304779c61976cca7af21a765c54c779c6c583aa314fd284b493d6259313529e5e4af85e90d65c185bf1535bceb07286ccdf175394c5604bc8e11de6255b5944bccb98b3c656c4bc77cf785e52f65cb382ca37c72a5ecb966b48314218570df2cd973ac21acb98f56db316516531269ce5b2e060a5ecbb5614669dbf19731238477ab6c98e099736672cc99892b62b697ae631e56cb495f38d7d)
(br 77
(br 173
(k 7 15 0x4c464c9887bc8f15e27c989890c0887594c88e8b12d1b3645c0a62387718913e2fda363c9338635666c979bf0efb1e75cdf892a5e12528acda9e71da30ef39f01815d891def18c4b86518c78be95d624cb8b292502388723c5f9c766c1cc11eb49314bd9713163db304317e11e4bc21b2e77c10d937ccb782bae389f15e1faf7b36e19660c56245f52f24a51573)
(br 183
(k 7 11 0xe589709710e50857d3d28a988b28a29426e8af9715a470470486b2263cc48c517526a4f57f2f2a983f49731213d76d7f2f234e72ca989a97519b34ecb98968430c3958903b93ecb9ba12e0dec59ef4c5c31ef7ccb319d2fa1a15f4438c09ef352c4b4e3125f52f14554d73)
(k 9 18 0x2626ccf19531c21a723c4f9c7346c995f0bab5e0c311c39b8ecd87884f10e19c3bae62faa7863c31565604324c7aea16927d7917913a6bc1b819c9713e218374b2969196d992515cc318f34e5181bc6715e12e37c3b8865981baaf89f0ae618a29752ca14c4f8c32cdc306fb663aaf782cc25cdf595a764c5f4ac87e8eb69c498ef5cd970d3ae62be478594f78ae0c588f1d6b28efae62b8df69ccd95f65e0f0fd3c654cf78e12be1356bcd193166c2e2b48b910eb994f04bb4e0de1a7624cd93e5947eb861be9784c46f13e1ba2f55f19617d2ca57d3d2f218b144c486f3be15d69172d99862ca30ca31651650ae72d8f34e71ca78b48c52622f457cb2af26181dcc785772c9368c624be8c495969d7365c7f0c992f06f9a764c8325c4f81d8ee3362a6c78b995307889723c6498636618f5e49a9612e2a99730c5624b36843122f4cd8cb30c4190d15f312d18a313d5cc17a1bcef18a1c75d4b89fa36a5cd0d54d690b327a07e98ab8959514868a98c3166b29ba1fa66c4f82953d26a27d891712fe5a4bc9450d26184b9063de63ce59a728c72da31a75cd311fc2cc644af8c4b1ea997303b34613c47a2e0fd05e2fc7f0fd346312b9b5e438d197318f2e63d85ccfd1ca5986e10e1dc6089f64c0c37bce387729e608305530d9bbe6bc66d4f6243f5310d7b366190e2fc43023d932e62395e49b5612f64c619b30e620c515731352ca324618b893d3c428c4784798626a584be86292f24a3f57317365c5cd7f20363cb36842ba4e4c527a2e25cd450c31665c56537407e8df594928c56ccc33c628cb98d198f2e6a9ad20fd5742bebfa6a186a286259b396d18731065cd311fdbf)
)
)
(br 51
(k 9 21 0x1452ba2ba9a87199764c63ca29714c46cce396556c4349a8b91da758978eb32634e0b930c5792f2e6cb98f0f39d621c57b2649825e7597931ecb8ae13d09657c97b2e3f85fc7f6fc3bc7e96732e5fc6cc77b1ead8598872b6b78c795b38d7d1b3146624595252ba43454cef18b17a0b365cb99714bc604c5aa67e8294c318b54c57abe21a3f4e15a413e9e94516521a13ea298a0bf5f4c482945992e3346085cd7d274c3034b2e2fc71b162de439fa169594674b7973514e12be6e8ae8c59930b310e62c75b4e30264d532629a89294522e30ca99de17910e6195357cf10e31a72cc28c5f8b90beace5ccc990e0fd21c60969326a985fa5e57dc70ed43e2fc7795337e19356ce39bf15b2fc876cc59c59cb78e313d13e2e5972fe598264e52ba2fe628e12b257cdd1532be565690b7aea4d426a5d5a3126afa626188b95f0ae59cbf98f32624c76ce32bc77c262435a316625ec997365cdf8166c798aad9d70381e45e9691267e8e11af4d4af81e25e93a1e2588b915b2cc5f81fa598b924c5f95b21db30b99915c4be9650e30e65bd5304e9fa24c70a5e2a6afb8e2ce2f465caf85f8769e2374bd1fc37470cd99963bc4302f5914c45145e9ba1fab4ade38c34e59c5cae657c5e432c4e89a9662625a4af91ed98d3ae6cb8e324cc30dd0e322e779352be5786298f2a609898acba5e2be9c9bf12531e3bd5b3aded)
(br 38
(br 272
(k 9 19 0x6a8b12ca56c5d4ed0ed3ac98864c92b02664a29792b26245e4b798117a6f56505eaba514ac8acacae69421d63b44f4a28fd26a3b4a10f45e4ac989144604e09317d43f4594b89730fd2cd93065d792fe9293d37e5bceb15d4c4c90e39b36746accb98a1fa5ccc49351be38c38c499b364c579660fd66ccb92f16514a4946fb66097106c98e32f2a787095ead837c979bf64c619733ad7d1450cb95337e38cb31d617a355314d45fcbc8eb57cf107eafa3b4868e51592e2a28d53742a65cceda7a5e49c8b38e32a65e5451755646acc49bf1c766c4f45c87365db315e15d3946a83f581594ac865c9eafa5cd45374584ba8d51752f2a28dd1891de579821cd2beba8302afb2e59d5d2e62bebf97931e26a375894c42fa58454d671535fcb9b8e1732f2bebde19d0e62bc9332ed9b2618132ecd84f57d6cc5842cdb35945952f0b363d5b15f2ca63cbe9932fe5cc186d19732fab785cd972c24982ba515932e6be96556ceb0be96556cd38b297d65c5fcc49c62ded19b353e07)
(k 9 21 0x65ced9791975cccd83f4cbafa63c7195317d32ebca8a37a5d5591732ea34e5cc97afa604c48b3b362f2df87313d1721cd976cc578604c4aba5846f4ce9ca07099736630d672babe9592e6a28d516732e6746cd8915eb29ba2e628c418ae93d28a6184b81fc9732e5ccc30970e6d987715e59b9627a5846a854a8a37457c7795e60826a61ade5cc4d4af9890fd0fd4d497821dc757cc310d1cc57aea2be63c86af25142ea6cc57b2e59cb997f2f2aea621912c23bce332e59c54d7f2e618938ccb95e0b338e1dc398af24c69d976cd931810b330265d7d17d3822e4778ae8d5059d892cd9b0b363c7090ed9ab61861dc2b9a33265fcb985fd532e6b7864cb9b2e498c98685756cc708ef2e6ad9d610d594b096f0cdab62ce5f465b2ec99b315b19279ce353c1be4b8e10af5cc4d5890df1da284c50e332e77877cd7b8665cb98605af26a13554d7f2e626a3558917365ddb19b2fe5ccd58d50e330e030beb562eac48b9b7e13530c97b2ed987295e1531aa6249309738c57b2626a0498f26189f5f46cd930df144594c9314b302757d1427e80d517a5992e274fd1e20df5946a8b28d51ca37d892e643b66366708ef1891de2ccaf19128a65cb78c49e30df66d930beb36d98e353d5b0c797356c4bc5e56531ecb84384e90d2fa478bf3842fa5d5972e654cb7a6a3365bcad9de1862dea9abe758ba9453262ea2757f0c9322b892f06fa7a086ae8d597124c27a644c32e2d989e97138d5f1351e2c4a620be9fa334758ed1ca434c507e932284768a51c2a28d5375ed)
)
(k 7 14 0x77935066926126374ad8b125c5cb663662be224932ce5e43f46a8cd13d0d53f4669962545c8ef4c41356ccb397324cb30d792657c709ba1dd2f2b48f10f12cc6e97a61837d350ee57c779d61964d47e8cd9de32e1fc7797205cb12c9b6638d4f)
)
)
)
)
)
(br 139
(k 8 15 0x18a2cc93336192204458b493e2fcc318f112324ae9aa09d17764cd19d119333ab28cd25e498a31b31bb13a2a49aace2ee62846cac88118a624975e4c317331e1bc9a8bbabe6a9ca08315e12652b262ca4d5a31772fa2fa52ae60861aa4d5732be20c7b0b3912618594a71ab2bc4f9ba7086842fca9b122a6624b126a64c2d2589d306e18c25b66354b315b0b310e5a58938e4d4c99460c54d46a8cd1421ac18a1ac9b2b22ba594b09022ca514a13741fc3596f5a41529e94526a60818a59cdd1665a56f32cc337c039ab65bccb5cc38e4d94f0b494ec997713d13d6249a8c494eb994654c0cd62cce9791923847f2de2ca5f4ae8b786b4f56909a8df13d3348f14211e2bc648a129cc130cef)
(br 151
(k 8 12 0x64d972a66245643154516f3545896626254c316c48e12be0cc936d99a365c4309296528a548314bca4a515c11a3102b88fe1ab5bc5bcafb1635ed18d60d1abe6256f21cc304c4a91612d24c4c53943c4dd1921690dd5943154530cdf0c51ba6a86197328a7099633a322584c30fa32e5ecaf85a9862a630ce1374564314bdaca2a6186ce961385250c50628976cccb96628c2d25946f89765cdf986be82fa3243e97b2c262a4a57d75030ce99935f4b797565c13abc9912ee70a8a33232e384bb96f2b25d5453b4eb)
(br 169
(k 9 17 0x514dd1bd24a574e102f59118262d353245d4c595d2be13529cbb9822f22944f8ba95d2febb8aeb161452eabb97f1a959cc5a6a2eeaf9aa1815a4758baaee06f4c09756445093e24d770873046446098b3ad3532416a688c906eaba669c271829ca327a23c3169a814253aba594b79c29285e8c91ba60857d750b3594a28a29da5642ead08ba9915dcbf967056b625fcc49652ce645af4d45c4c48d39a1604d19790d79663127dd79356bb8bc981336af9260b31652eab397f2f223c439fa2ca5d55f0fd384684d49a32ce0c12ca625cf6bd35284e330c57c26d3515d28a4d4c50e32be6685a46eabe7047584f875a6a7187594664829c71a2625c518b314562cd50aead2162324eb38414ab29591da4f49a8a29792ea1fa4f5b91892044d8a29752ca1829a95f2856f1c12f21715fcc88870c1166bc8fedf80dd1a4a294a3b4fd0c11d69a85d4a10c11d647abe718574758d214262caf9ba2b9866f80d6649c63ac5e89e9450df594bc85dc572843ac6715f1d615cb48bcaeeb78dc9771655a5ab0eb2d25385e56f09d29cbd30cef)
(k 9 22 0x2ca304758ed1623846a9be2bc4346a8708d516510c3f8f6658c08b2b1644c5ecb8886aea0ee5aa622ea4c5a10318a66fd771ba1ba75865caf1612f2b8832463254d5113316198bb8eb0c676822c8d3565a4e105949a98b37c929921ba3ace112ce30d51c21652ba708c91e24f5130acad22e244c346ba95d2f644cd54c4644899a321c44c0a6e393e5e4fbaee718bc8b48fbaee6a8b92bc0b15744f9350dd0852a45e86e93e64996304769d64986589a9be38c668fd0df3b49e8d506f9e26e4648a13465e5750bc8b912ecb8ba93d66c4945695d1fa0d62ca574beb2e5bcdf1652f20d2408c914271b161976cc6ed13604122d997f0e32fe6fc6aaba24abe975565690302349bf15cb7ad21b35a4ef72c4e4b48728508e362d5d19117a72d650729a162d3d37426a4f5a30b29a1304b48629bec58728dd564c084984f4bc99611e6086e8ed16210c479becb859579322dfb667582f4ef1aa1026f8e3072b2e065b66728952043ac931922ea5fc338c93555d17f1912ba2ba448f117aba8d887e8c91be32d5d604575714d437ebd99905ecc899672887192196758458ef1fa2de729be322674e35d4c485d4a5175126d98c95a53d4c4274568cd1c244c7e8629ba1f76cc2e57324c1c2bc97f1895cdab0673726ecd790381fa2d5af1ac259661a264824c769fa0b32d5351c22be43b76c88b88c139228459819137a33b76325f3312385af0676757f1990d4a7a3f4dcaea624ae8509da2ba5d45aab213e2bc27ca16ec10219d1c4a112de70724b29bb6bd118608fe9a819cbf13ebd8fd12e5984b992c58499252fa3765fd5f31238579050abe324dd9ab0ddb1664464af62ca70a267187dcb99261ba3b4152ce9451c29282cc6b152254439822ba374cb38ceb0989020928ad6cc8162c4786b0c59591da79db91022b220476af26ec649c67796f5dcc3)
)
)
)
)
(br 139
(br 119
(k 9 20 0x1fa2fa2fabaaba0c31b67e99d15a3b414e97afaa28a997d0fa9e82eac49421891a44f8c337634c6fafa9a8b08de99d4d44d56518b51466c69a7a03f49aaea514a118a698a295ea38e68509eb19aac9792c299b5e09a8ed192a79a62946d83ccaf13e1ef27a5794634d470b995e27c69b561ac2e69a8e54cd930c9061b66be8a11c1064b662bcd3186322a9b3e1e60e22045884a87726a314609926985283889d1423d986f381fc3f4a2b7228a40b164f4b98af07997e518359730305792faa293d2ea2fab2b720f362cce9792040976ccceb7acf825c578d6284ce8ce8e2449a60cd1ac7888f1425cc27a668e529423c6498261b561a22bc25c0731c4970c13244494e698668f614234c182384710c1274a728dd30538af14253c5142f56562c62c2598a17526a5958b27a60872c28476bc63cd455e4d30a29e6619535bc17515e4f4f310654c61ade65aee173366ae83f4589e614661a8a0fd5dc5dcc35941e5750b28e53343ccd10d797930c518ed1366f8d6145116be83cc99afa334458db09a8bb8f6be88d14a6189a2ca5145944a916335b93142f26257d0ce3b4ba86f9872e61dabb86f86fb665dd754d43525dd7d0de2f43cc4486f17a7eaca17d3842fa575652ee628fd1daa29422ee13518a5f8ba92f32c6f8af3cc1fa7046694226a4797919d26a5f4bca8a1456e47e98a6189aa66648a38628ba97d3666fa6a17730c6da8a78ab60e237c31e37ccd05e4c7c225e9faba82e22f4c99fa52afa2862fc34c63cbd1be7eaca36a6749eaba06b0a726656c409475e4c30c32c43f4359790b29be5e4b106b30ca19a60b12245e9e2186574e139569)
(br 121
(br 180
(k 7 12 0xa38f3afa324e294318f19237c5dd0d13d50d75086b365dc5aaca14250d8910d38a708be8df18b071192da96a1422fc63cbc8c934c316869beba819a6d8b931e868b51c2b29fa1b651cc78cd98f2ee62cfd14316ab29893542ee64cfd3122ee51c62cfd0d3166c48e13555d)
(br 173
(k 8 17 0xe11e244c9a8a313d05497d16aa282d4fd19a4f5651654d4e11e217d59c5f4c519a688399670e119a59c9a9464ccd52fc1b91aaa39019b34d44097e5bc4385a89f2de5092f0bf25e3b98614f3723f88136c6582ca9a89a9925a8cb15d04f86d5f4b295d514c51352ca86828a595b9674ae8ae99d28a26adc99221a5a9aa1651aa4f45a9c26689a8314672f6ae8cd3c421a32433a6a334549b6578a28cd92f5f45949a86a9651754d59118f0de9893146695ebe89a0b3afaa2828abe98ab28cd1674f5b909a9da334810e685d57d31442aba2ba5d42cc61b669a86197b31218a9aaca50828c5090e146898418bd946294af0a293d6e4409861862fc6d9826482f6a298a0be768598d118a3b5353c4df05145d4b295d354bf0de1fc97807c8704d102619be17e1be2c497b666d9fa2de63cf18b2b260c93545a8d16a40df5d59b0d4b22b88579453dec98cdafa5cc624be9a763db34d497)
(br 187
(k 7 16 0x19a3847f15e34d0d1826281965ab022bd3d17d1e279c65833966ae85f82a4649da2e4b787e8be8df97d10e4f8bf31453c4b89f50cc119d224d30598cb15e3157d0af17e34d792ba708674be98a68a8a07eaf262d930ea6741667887e8d32f66494f574d51892a618f34c63daf1a25bcc497b4f408934d3d1464cd91286ba88687e9ab0ba644e696a15d34cbdafa56565)
(k 9 20 0xc4827ac094f3169a89e8bca8ae08a7996698af14f1860db2bcb3226e785949e93e2bd7b0fd1351351b916ab2859dab27a589a62ba3351b2fc18a2ea5957934c598cb27c5792606908d2846697e1a22f8c315ea3808734c5a93e63c578bf5d5330fd19a3b410e66c6f9a61796e52f186be813e54cd31b67682fced0c527c61a6a334f103f4108693155d2fa4f42ea6fcd313e16c4e8c319d37c6da6a508768fd2866485784e8cd6c4979aa19a15d26a6a8f23b418a26a5789f6fc3152f5f43b4304db17513a2b42bd5d354a18a199a7887e8cb15e50c15ea29c26487e827ce11e22e4608cb0871fa6da6a509662f256421cbcafa132344668628cd1aa3c8704c50ad4d57d2cc13537cc515a0ea5eca19aa334f115927a0c13b45c8c31960df3f4e115a9a837d351fa629423d8354ba9352fa598a19353c43f4ac8669e25f4d30788b32fa36c70a6a564a1224192372609fa0978b336c618d31be7ea8a322c494305f9da175284be9823453518928634cd525c0f13147095a2ea2cca18e112e768cd1451667e8a10a28c36ccbd8d11c23343329789f2f676afa13a2e427c658d1304344691862fa788d54d41fa284b31929e94ad08304a12662d432c648b505a9454d4b295d3544d4ae9e2224af0595353123c45495e6d8c58e0a9e2f2cf8e982e8b11a7076354a3172a794e28a594beb1e6aca39a60bd9712bdc70ae1acdf0354c795e37d350df3f46992e02cac89734d44f489b1227a585b36fc1b36fddf1eb51d8f2bc3346249a9e26f85c5451895952f2cd93)
)
)
)
(br 111
(br 173
(k 8 20 0x6bc302385c766c9b2ce06f3847888906aa6a2a4db07088f1da2583f06636c302e3b8626a4f4a2b4e4db6619d17518a51c28462b7e4d8675656e57b3565bc2fcb387f66c4d49eb462bc5bc2fd7b35e37e7bd9b09aaca51da35141792cee19b9322bd99b15e2ca66d4578c19b38aae98a59cb79af14a68c51cbea7a0e53f4aeaea595810efb125c459cd399d1c131251cbe9c70c50fe23da726c57478d450f15d4675352045f4c48cd6e57b0deafad589e93528ad18648264c89894d4a2b8226a788c0912cdb666183146486d8c932c5790e27c2585f06a8e16ccb364c17ee59c72f61bf19159ce3af66ac7bd9b19d68cc09862cc2f65783309666d9328c574e99a721a604ba97117505848d3943b4c55f47449eb1e1865f4c7acabd85ece52ca4f427aba8b90b3b3a629da27a5883b4d4aba594d56243946a85747b214508c938513)
(k 9 16 0x25e224708b91a23349e89a84d47698ac48d58a366c978668ed34d7d04285f18662cfd0ae8ad34d3527a3c8b39792ea09f2a6708990fd36cd319630c3b4b919a50850cbe953382a29890b39aaae86a8ed32250d353c41a6a28cd0ed2a66285f44f4bc9da6e5756ac04d93e768ad34c36cb31869a8619c12ea6249a8625751895947054513d4d5af5bc3549e93551cc117d0bc9ab0d6619130b398b57486857c4b96238451cc34f4d31e27282e27e8a1a1a3f850ce521a3f46b1895bd6518b064b1659d5d3544342cac599b50c63cacabe27ac48435b31ca7e81fa6995963d475d5690c596122608759cb08c489b2cca9aba6293d0b318a1fca3866cd35ec64543196a28b08812e2704b4862d6f1fa5c45ec35852adeb38aca86a28d782c86997b2bc5f4d598ac58bda8a0628febeaceae82b457a8e5142ce50ce528a52a7a0d65bc224be9022f6acaca618314c3167196ae8d3a7a17118a51cb798654ca1a8a648b79471872f662cd5967574b29aa6e80c925c354dd34c518d987895e62cb31ac3161aa6d8c596628c2fb8e1462cc8f51d93)
)
(br 101
(k 8 17 0xba439421644f49997325c2fc4353d6cc27c44aa621a2f424c9f14329e5ccd993d5dc2be378630a29424faa660815ca98628993049f64c5146ac9e97e27c515533745bcc79c7366599da06690e5088daca35410ea28af1aa6e8674bcacab485156f16f54cb338454ca18868c510e14f17e5a4931695bcbd1aa4b85f9ba728214a519a314a281842f5c92d224c3c8cd18a4b8a71354ccfd14f2be14e979da23634623cc30b33547092f15e6482ca5f54f13630cb797325c30c4da5e19c3993313316f207136b29c2579ba1fa384548c10fd1ca4d43367e989069ccd9fa4d56756c1e4dd30c3ced999f25eb992e1ca1c2374c32bc5d4729354ccbf36c384384378b31ca3744b8af6cd13)
(br 137
(k 6 12 0x869ca5947882d4ba89f0ed3550d0d6285770e516535437ea28350d6569ba15a5946e96925c12c12db30c65982f26aaba2b45e97d13d18918b5dd7505188d574c528a2ba6a9da0daaba4f4a29da35459cc3374c1)
(br 97
(k 8 19 0x1caa18a1132132438d50b48d9ace50ce51aa388354355772fcb78af25c3346a9693c413e1a44097e26c4b89315a12a50849965099564be8b38770932fa4f4ae95a2fa8d8d52bc17d59cc595951459d5d0b5594bf14edd82651b0e54e416a51c49b827e8d521cdd09328e28a3549a9e26086e94518a4d45195b11b26614e1dc598bd0dd57c7f0fb8ee2b6d782dea2afa5d4b296929d2f056c5f4dd2d2162de88e4e4264d38dd5949707b1aa3745a5b91cc2544e8bd09c93a4c8fe05e8d525d5b27a4881424f49b56ca91a65f80e23249716f12656c732665085e83f84e89b2f55b3725a4bf23cfd0248698d559c2bc97ab65f81c4bf0a293a978af374e50dd1aa67c5795f1431aa15e608c88c156d350d51ba50d453c4db)
(br 95
(k 9 19 0xc526a1b3136244528371b321cc58fe24c03c97d25e4bb3669cc7b66ad9fa236788af11b1fa708ac9692e22e431462cc89394d4bab123542b6bea5e1aacfae612f28456c25c4bca2965304b48e11e25092627a8db462e21caba84d4628e56257d4cc3b46d8e10d98a33b43b4db1c2348a38ba95d6ac519aa27c164358991aa0d543428c6b63c508868d521c354710c587f356cd966bb828c6a9da0cd24c43812c4f8932b44286acad28466862932312519da31e4d4b10ed3557725c59cbe8a1059aca28e224b29aa7082c49e8869651a58f04a8db25c6a90e2ca31e6a8bd1b65f579394b88f15a42fa24caca8a594594ae8c795a4e4bd13203481b12656a8a314ed0629452ca2651b1fa6d8ae90d2c25a424965354dd09a9e2039b0ea3933024c4c887136234c55745a8d52720beaee49947515ab0b99795dca30871661264e4a291a9e9da07e98a214e08599475149a9692ca348b39aa6d8789770be22cb1304d3)
(br 89
(k 7 13 0x9f34e66c644bcaee0e11fa3747694e59d8b18b0a9979316b7866d8b51c4d533147266e593ed78c585f3961da00c318f11c23fb1e04faea234aea6a0ad354be80351406f574b29353541df29c4b28c8d9c21352ba6a8cd0df9461bc9991b11b6cce118c28a6a9ba578f783746914616563cfd1fc5bcd994e0e63c47091e0574c89aa9a8e650cc48a2a722244346e94526a23ce12bc6cc4996f11e384538af4bcdb)
(k 9 21 0x304a38c53f47889a90d2ea998355333240a12ca624c11fd4307894353c6252f28c1b925e508978632664d98226a518cd04ea6a5144d43aaca4bc0ea3d92a2d2286b293510e274bd10d12a1655f44988f25e5e94a13a05d6e4cf89b304a913d2ba2a4cd92f3b4274b1179316286b289b10e6684d89325e2b650c529aa648cf84d93356c2a4ae9892ca6098a25e354b28a2895304514628cd192549ba7e85e9ca4b83254f25e4cc12e2c4354ba992274fd1ca3c45cad21523949789787f3146a8d119a0935146a9924ccdd29c63c6a821ca19ca2847683f456962708d55dc3542b26a5b90bab1e50d692c4710b91aa21da10c78f12c47688764c07094229c871e2bb87127c2345e8c915a3345d42ba4354f26a5185dd5f54c4f4a290d1892be5dd751b921a9a84cc5f14e0f166c9b21c2865e4285af28e5bd7533429e2f88728c9f3b4234668bd06693622428a4d5b10d228ca73b4d50d386127a334a118a2b44f4b894e7e8db3043142d4e11b63541827687e9c235428a5a9b52ca354628e20a29da38451cd566c3555321c9f37421a2c4a198203f8d2608b2962508c50b129c5e44d4ba93e314a98d51750ae93d624cd9532846d8cd18a0be21cf58cd29e4db5e09a95a2f94f146191316ba97a3aa538514ba9426085088731462c6ac5197513e628d9a8abe8518d5335770a297d3a61ac4d4b3b56a7b267681a4c10c53b4568d517a6e8b498f10e0ea6442f57d19a2f2594bead2a785f424c53aeebc98f10eaf86d9a7356c9853cb10bc0e221c349691a2172a792629e5389a8bd28ab781acad3b45f1ba7292e69897817a60a6a57c6fcb48932eaa19e21927089e8cd2ba434b48bd15a15a31eb49c20b9354438b11324b86a91b36c7881c4be94710e7085e9452b44f816563c6b394991b6354dd34caf)
)
)
)
)
)
)
)
)
(br 151
(br 141
(k 7 13 0xa71aa38428a5a4b29aa7e8ed0bc94f31e5c4142b4aea7e83993106e4fd684c117337470a8a2e2394518728a90b31ca539ba3044faca6d82ee36d45384789752bc374315451da6581da6d8d12e6324b89312eea29650509732ea5f4b496536c4d9fa394ef)
(br 119
(k 9 19 0xda86d4c5102798eb704714db9867a453d715a40a90509a325cbd65c5a47f2b66d86494e2fc1022a4c919a3aa5086697a618449911920de36d713cd651531e63346d8810619d5284c8a625a474c3cd5b5c40deb16d5aa630cbd5d430c758658bf0cd30c6ccc9973315691a20eb18b1a2b49860c15a5932e6be85dc7598616936ca12f40ebafab49b616936d730b48ee29c6598654cc90c937a5f40c599b6acdb54c5f4c32e6b48a98fd3ac325775d414f3663161425e8cd54d970970bcb2e39e4bad23f83162a4c964ca736c334cb0c11d6518bf0473220b48eb324d1af219d9716929cc359430c5f41acc132475ac20cb186bb837ccb965674eb2c270a4a0a35dc2ee648e15e40a975468af25ecb998a5d4b281460a7b825098a6db261b6b98bb8c51d6618659e6be8618f31c2568c98a98970c90d2618bf3ac2a6595793225f4ba8c32e62c45cc7597e15232e204b89d6304c936cfd5145949285f47e92517a3ac4587751c2ca458a3262ad8a717d28a4c4ad9e2618973940c15e4385771ca0b2394bcab2a296133a054b5ecc8a28cb5dcb095b5d4ed)
(k 9 19 0x2cc19218a3252564c5985144698a61afa1a25c416f514a91931863c4b0af69293a1451720a12a45caa66482a4a99b6628548548b11020ea17ce128451cb930c2e4b33f405197d3aa549995e4aca8a39a65c65d992b2585753b4193146284a918a30d6517b1fa6cca98c8ade2fa594b88c530d451da6e80ae648b296117d2cabd9860b4b1e5dc30ce50c32d26eaca0c32d27eaea2ea7685dcc34955b0768fd5e4bb850aea17b674ba8fd2c292a8ed98768b2ab61456a45c41ad656fc6a476aea17b3423f56f494f38295652e2ad986d197e3160921acbf3a664c0b5196594c317a628595930b0991316be9866757b0610eaaf25bc30d65674b09c29281b617a61a4ad9aea0beaf633a62b26063152be89d37e5eca398636c18a4696f2ca394e1514057326c495f5942f665d652be648595933845dcb29866e95e0c89425a5310cb9ab1bc2fc3b0df0c33846db2267433a5e4a718a1343546f8db2fc5aae2b280931d4af1b637c4586697b2fc50828cc90c995b1666f8d6b28b53142b64c4df064b2e5ed652a425c5a8b28b297e6d8cd062cd998f5a4adaca6f9fa3850d0c517e15b32e28c5a4ad9972845f98a6f86f8bf36c2ca56cdf2ee2fd7b025cc90b498a5941cca52fcdb19a0c49b57559337a56cf682fc50b82b48a7ae21d69c9be7eafa1fa58421a2a4c51faba9da1911726f8cb0df06d85f9a2bc97b06495ec58c9ae6be82a46d8d15f445b3a0bf6cced314674674675d7172bd8ed35416632cac9da3142fd9d2ca7081666d8c11be5385b10a1ed1923546fae20be4a8a92fcfd514f3)
)
)
(br 119
(br 121
(k 9 19 0x5a4be8af06097d3b4588b91752ca16c6f89d33414a429a23582ee574a38db12a608cd2ea594fd07197d1b632c6fa8a5d4ed5e428a5d49a8851be146304ae9da719a9040aea3b4ae99a9885a44f9472ee1be1c29a95ebe8ba95d2ca6698a0af17715ec78b28e2628a29592ca334514ed0cd08db1e12cbb873314114b883d5e57d02c40ec9f3146186b1163b91a0b111a7ead20bf2346696921422c0eea797708e4f89932cc10812d20c11da32c5788b19ac796950c17528ced26a3f46b1651c4890ed0629fa2e2644ae9daa299d27a1fa5e5750c51fa9aa626982b44a9350df3164c45f5792e4659fa1b62c4b28ad0814f4cd0a71522b4ed0c58731c44e813327c5f19a5f59f0691754c4b4b162bd8f04eb161cc57015c529fa658674c5afa698d119a18b262c7aea0fd335655dcbf25c3f476cac96504b9da3f4988c55dc378bba8e5f84f4fd12a3b4608a915a69898867c98aa663c3425d4ed14abb86daca4b9962ca66cd98ad0ee336594cb28e4580bd96533465aee15aa38fe2646983f9be1ec18a4c5b90cb67c8b1dcc30988cd9314d4c52ca4f46695e31e1cc34cc31e353cb297709a931314af29cc90c89525f41be3d93118238a5f5755749c8574c4864cbfaba5cc61afa1a166c619cd5d4c106a4cf99915acd81faf6b361bec4afa5cd5d0c50cd992d9aeaad85c8d99a1575314d431e5195906f2ee224fd5943367557d14a17d192ae88112a295750c533ab299a1b3182bc8c9262564182e69a12f22ee54cbeababa8685752b6312ae8d0b224c5353b4a1)
(br 109
(br 118
(k 7 10 0x13619b574a2942135574a293d4c45f44c8a913615d5d45d4aea6a15d1dcbea8a509820815149894a175284628cd8d213566c7b0a118a32c9f06093eaf84d49e95d4c460aa64b84cc452fa14228ac794756c27ccd989266988608c338cbf)
(br 162
(k 7 12 0x7049a95d18f594a11f52cabe82a850c6f3b6c79730c9af2a99921d61fa6183acd32860ad9a6be8c95944eb1e18207044ab72508c95e4685752e27eaa6628649752e66449e812a3acc3060b821c37fd5d54d792ead081d6f7b2e29db30a997318a5fd5d5640609422c464af2644fd27a5658f18b1d665c5898f5f525)
(k 9 17 0x19b31228e18f704cd971315692721d6336ad8754c4971734c897f4c42f2114be97ab4aea0a517abc9b32726045e55f3362f237c2845e9a315f1c6c584db02cd8999b363d690644bd3ac1925e8eb5641a2664314bd66c18f1b33fec599aee86482b102345bd54c7ead2ba85845a4c5abe6186cc5fc6cd8b1fa6f8c55a49c8fe9cb3d2b0b36bea4a3323ba63d793022f26041fcd998f05d59762c65cd99bd5e5dd3343445eb9a15f1a26698f2f2cead20ce1af63c2849f1fc719822d21f41a6c797a57d7d07d05789714ec79d72f4eb06986f2860eb29c1dc508494a126c2d24d91e69b1e0b4b1ecb96f54c25c70cbf14eaf97a14e56c38c61b5618232630422992a995218f2d264cc917eb89fab283345e9421d656cc90ce5f415b30c6499f1bcaf8c5825b3e30c9f04d53cc5171312604d48618a71c66a55f17954d651650c5b66674bfb361b31dd684ccb165cd530c32ca5f4d98be8970ce3364f8fe1972fad099b35ea3851cb11fa719823660a99923c4572fa29d9719b1862f25d55351ceb4955d1650ad99f1251bea38da6281b4cf98ad9875abe2be5f4c483057d092b893a0c9afe142be97330437c1a630cdf28ead85fcb897537d3117d3043398aae83023897d2846989d18b29e1cc2c45f9d607d3d6cb99d2fa284b898212e1f4a3ab6649fa0a1304758bf098b2e326ce8ad8c10b2be8ac9312844b89c8cb28e494bf27432650c3db3651c1fa758c1262a99925ea6a0af5a45c8c10c11fa6f87103e8de334b98a517d09b3042bceb07d2e65f56949418220c3eaca136a997a05e8e64b8cb18629c350bd19b3266bc75a4a2c8b497d0cdb025f53524ae09922d23acd98e350c32531065b1e3241eca98c31d65e86489d2ba5f53515f2e650c668c0ad2929e22fd3d)
)
)
(br 97
(br 187
(k 9 17 0x2fe625731890e0ade51da136ec598739626262cce9432f256dbb0c58eb302675471c6d88f4973069912ef8e107f56db30384af284698e506b18a15e5084c4bf996788d31450d33f4729255e4470afb0e624776ac51c62c65992274dd95b1255fca1b361e21da3b8cb1a9152508568a11530d9aface8a195b61c77069b3a50c38c771421e2285a91535fca76ec2bc2bc3bab634c759313242b29a8396cc93967436650d9d196b4857db35f5250e09b30d6be9715149d078dbd1c24e42f565494a28ed5e4811251fa1432a670498b225fc50d8717517d2d2e09cb67477175312594ac87557527a38ced19d0a396f674bf8beb52538704a396f674bf9813563bb762ea173382be97f1652fac3b3a604d5838d432b65fd9b79c710394d5b7a38465834c509fa6c5910e3675450fe9cb675251251a63942846986f3f5655e419a3b4c11fa2b428a608fd34c1ec6988f0fd304eb051db31d6929431825787e8ed32cc96e436a1df5a45f8b93ee5157927a27aceb665cc2e4fbaa613528aa19535bc17d28abcb665ccb79536ac1fc1823b9922fc508929352bce30ed1ca0e1574d4a6a4f433afd857366a28e356d9f)
(br 169
(k 7 15 0x1250cd6a48d0595790e2698a31be5081475e55d494a293d3c406b27cb28ee32cc91790d3192384658f131413e2e4d301d48f1423b9921626587b1c67e8e51bd1fa3944e8f12f41dc69a7a75837c728c514e38c29d7f574a28608fd0a10e232460ababc8bf9915c5311991e2324228bd1713f47280aed08c917a192bca4a19638ce5574294698c5ab21fa648e559569)
(br 205
(k 7 14 0x69196ce8bd4942e27e8bd59438d5d27a0cb5d45e8cd1da5a434ccba7a575310658d33941fa3a96f3145e9d615234c38caf125284768ae925274266e587b15e6494e1825a427ace95d27415e2ea594a138c758b28ed26ab79be2386f92514e17f574ac96131437d8b26209b5744a8d78df4949a9a624a574f107e8baa6a2babeab624a7581d65fcba97d62cc8a4aac9312d25082b6ae8ad4d4dc88119a1929e8c12bc1e24e8d32f547)
(br 217
(k 7 14 0x1825a4274388a13ac3ac588cd0f49122fac897934c2623ac65aea5e5d1010d251fa37d691d6b2b2e1ac3ac4d5971695f426a5d4eb262c39e34cc744ba8239335a4644ba8cb26698b560628ea3b5d514a2fc6684d4a29753b4669422d256caf13d06e57b112ea89e99aad95a1ff362768bd3520df1da28575334c11bd312136204c49b95ecfd1752c25ccbc8cbb7a2ea5749eaf618a2ba3958b32e5eceb49547)
(k 9 24 0x13337656cde96916f2e6584ba8d32f25a437c7e8c132434c76d0f9af35668cc385bdc162c9f3de6442168437c5ebd21be33261c3b98b32408127c213c5d705159135615d2f22fe07192c59736847b05ec670de9a65ec78af22746f829c9b325a102ba3388126a2bab0b16d089e98b664c89d61c13ba6ac5ecde9c96857f2e668c1425e4d09ef2b4d4b226055b0ba9fa98bc612528a274495796447d469869ab62b660afa5a42ba2f57913a37c5a57d3c41faa295d2fa50b8a1bd664c59791bb0fd17d1faf1a8ad093d2625a5b90ae8649c57d5251da3722f4ae9d63c6be9695642e69a8d59c35d43f5452ba0788c95fcb997b28a575a1332645e35c43c4304334f691e648710c15e43dabc9d64c439439466b9a644b88b89e23485c46fb221824c4f17145746f866ab619a4f4649824c4af0fd17524aae93115d4d4669420de982575251ca3b5590ed6e5d10ae9755e43f49d02bd7f316e19a317d15e699be2ba5a437c4ea6a5089a9e2c48604cb97b2feae9b9272584302ae9a137261cb7871ae29a8cfa7a14a6257d0f11923f4509b919932e684bdab22fec0aea14213664aca17d4d432c9a9595d41c67eaba06f3f45eaca4f40f61bc5397e32ce53ac5c419672aba33e6045e57d133346698c097e5752517d4f4ba83f45f97d1a61fa64b16b2ad20bd734625693426445d45ea6a3b417a3c45f87119162464aea9e8d5862c4d38ccbaba98abe2ea4f4c48929e927ad78c0997594624a70c09974949e9752cab48314ba8d4aca7e93527a7584f4d08c91caba9354c5cb)
)
)
)
)
(k 9 20 0x1be1522bcb99330af1be1dcbf32419a5f8ad84d4a291a5f450982698754e298927a5f4ba9a632c718322ba93d26a698cb5dd5f0c115a3141995e45e591514624d1979322ba832895574a154c05d10a2549a9821da989a616f66c3d93332c4d4e89c60ed4c5e31db3ac182698e31d6b2818b284c118a18a989a61692943353138c1822949b32c30e4ccb88c10d67e9d6a984949713d2ba3147e8568631fa305352ca698cb0f63ac12e5688d8fd182334d31d60de6bc2e996a9aee26254c6083f5331be142a98d33ac13524a52b165dc758758ee71a8e64819a3f475ade098a6a65c831d62b9a605f25c988eb38c5f5330df05f262314d31363ac2d87593132d5305dc9294256c6093118a698e31dc53c2d89b29c262304d314e3ad472c40c534c668ca15d5d49a94213354c74419a988eb15c9984a8eb18223c6289aa62a99a60ae54ca19935dc4c4608eb51c578a38cb2fc539925e82ee6589b146528bf0a30951a22fd253acad9693849f)
)
)
)
(br 167
(k 8 17 0xb90ae3157d30229da70c798931478832e5f457314c928c43492a863225bc0a94c4698ad64456cb38a71c6354c91e2b88ac9c51621da5a589027c5c8cbb8a988b8ab63044c4ad1facd8bf8a12f6392734c11d6c4a6a0adae25a59b0f11822c4b4b12182ac8b8b4e6aaba2d228433e134c543467c29c4f9faae8ed03825a4bf1a67e98a2bd890a13721fa1d36246098a5c55b06f5a7366ad97f36ac98eb4d57d0ed0ed39a988fd1d60d50bf3b4354fd63d791990e326269d711d656d5d1d30ad96f314af5f54515b14e3a6ae8624a316f30e5fc0e32ef79cb0a7112182224ac9692b6508a327c314538fd10a2846986a4b8ab63055d17d0b93f58969c324698359891358f594f3)
(br 111
(br 137
(k 8 16 0x6e860b7eae89e8ed5d4675651620fe314e107d1da1973daac8319daae96535427a27d652ea0b296f314dd27aa28a29592de434c493d15d5d42eaae93d57ced1622ba0b295d65cc5374648b28c92eaaf9aa2ca324e154c5bc6a5971451ca15d395312a465c0ae508cb996ae96f2ca5d4c51c20458af2f632cdd12e5a4196674431c22623b4e33941c698aea32e38c579aaae85297d1963b415c374a52fa23cb78ed3953d13d11238c314dd5955f30c3b40bc9d131ea291a7690d10d594514ae9aabd87693d6242ca2ca54c4f9421aa594bf4340f1624a9aba4c4b88bc9595f4ed05644d3c4be99f37215e344c9514c50b4aba21ab28d5384f3)
(br 121
(br 80
(k 8 15 0x56d7d69cbd8b493e1d6714989daae84e57d2b254d0d0205c51a7312604d0afa33a76aba564b4854cc4aba6e4a1a7a0acaba5a498b3654d0d5d41927e8c133a5bc434c99895f40c53c5891860c31344099f3326257f19b34e62410261b66bd8312f28c513a2b55b18267d7d5749c8768ad18a1b93042bcc51a42bce38f63b6624c78628f12bc9f1b303f53118256d9b28ee398654d750674ed16f67cc1326aca6a1430ee17c334548c925c1d6a18d63525a55d4341d623470a1a52872c6b2ba628ed85c8cd19230d9133a2ce1921126692e0bee5a1a574fd0d4ab62cc21aad8a5384352ad98a33a60a6a1fa0a9304649d63344d4c30cd65)
(br 120
(k 8 15 0x538bf18a0d230caca862f2644baaf62f60d9b825ec772e2344c55f43822bccdafa5d4acb3aa28be86904c49f67c6cd4509f5ec304ce8ed1345798a0ee34c62aeaae83b469a8a1b62fc2bc1864f8af366cf98a316bdaba6a8182cf8815c40a92fc6187599231433e42982b8864571514674e68d9ab60ea75aea7682cc344599aa3142fae24e8758598bf304648324a914e2cc578c303059f21c6193e62819834ec4ace4c4bf8af67cd557427c6199b03b986b399f2febea6a0b314e2b4a28c93b53d)
(br 100
(k 8 15 0x833147188717e3f42b46a93d3443347e90217e14cdb08722c21cd30d115a38c5f8811b64b8e08bf0d638c5385a4a71a61693f49e9621710e34d58f0d330ed39aa17f65c9e93528aa9b3e0d54d4628988c10beb4e1ad5b0ae438d38df9311595a58f29c6983c661da7354976cc0c4629652f614534e81ccfab64c4a90cd1fa2b48130c31415b4d47698a518971650d65f9d63b82ca528571652a4568439621fa1dcac8a925cbf071c7721c2f8c88854d47097b28c5b0469754342ca334ae8ee6a850cc305647714a869aa5682350d10d19a548869c25f82de51c1b90614d0d11608d14a86830c43594773144d4e08294cfa1a514609355641aa2c43aa625194e10d1d69a8cd204af)
(k 9 19 0x574708ad0be21a3b42342f95a608cd10d28a68828adc8aead222d310d88ad29c469826283343595a2242f9861893542f8a992e6cc6183f9a706b09a8ed6443ca621aab495b30c1311fc8b21a2f95a0430d62c4871b92d2988c13141792e2989690becf88729c7704c8b11025c85bccf8815a42e4708ad6444694e0d5644b4946056569304e394e56c688b48d61624b90e1a114e5c8b117c850cd13110612e334ad3545384d4a3a626295e27a2b2a29751811793025d5b338e17c2a4c356c608b295d10d37e2f9d60c798b2ced9a1a7045955d5a43822e5350b3624588c08322355bf316d096f51c4d46a97562405f56d355944d1a71626246a96526ae689e9752ca51d6902b9a73ac43815a2353519a435bf04d4c519a434b7b7ea395ebeba61353123d8b11aa0c32ccc781aaa284d4c519a3555b2ccaf0e08b3644851451652fa5d5b317d1623845c9fa27a9a9d60fd2deb28d52eab489af687e93516218a2c4668ae135674768fd19a6a866cb2ad216518a468e114a759314344c4c48970a762c354af0ed18a2bd7d36c38c28a5948d19a5f4c1057afa38c9c9352ca3355b1d65485a44d4529692ea2f97d4345944699a169434d5345b916935259c56cdca8a28a6e5350af5f42e2a295d18915e3ad7d17d334a90a29aa2d2ae97d27a334d1066ce098a2de6bd352342ce9a9aa86b3e0b8a8a674ae9750bda8abe9da3445d49a8e14345d4cd204bf)
)
)
)
(k 9 21 0x1fa2ba595972a4608cb0ae18a5186e9c60a509a9891eca30c6628bf018c0f2fce3065dbf08315d931c608726a2f8b497965d5332459a8e0831c6648c48cb26a3f41812f23b4ae952cb9c10e33824c5353255327c2a426a6084189a8c13b46e9924f876a8e1ed5f14704faa67e9622a63140572a5530929422bc62a8e648bf38414a508ed1ba15d3142de4f47693132c62992374570a2989162508770f24d4314294629423c46eb2e2187686e8871627e8baa6a7181d44e854897284c90bf3846e45649f10209732d353b46e8be8ed26a62abe56c2c46e8204ed0975146e94214205e4a9514ba9422f83b4628de25c6e966a9818a9297e25c6e82625490e1b43147e92e10e18a548972fca103b4a11bc4b8bf2cdb309293d1bad995ea39860cd96f23ca39fa3b451ccd85485a55d2ca5147694ea98b292e3460ed65d532ca1ec5f4bab12518c4a861461dc0d84328e6198a0a310a2ba25cfd314b115e15b384a39661da061a4a4e9526241dc65d533142ca2749e8ed08ecba866086282a667c768a31ec5898a204a70c516550cf487d1dcb90bc93a2bc509351c250c2a669c9a945165186ad94757412ed99355f4c51c1050aa625ca90a127c58865cb287763d430ae94227c588a930cfd3245e4be8a515b2ea9a94304d4549432ccc114e769e200af15cc36fccfb3663d5b066db356da32fcdb)
)
)
(br 137
(k 7 16 0xb08608dd19f35428ce1021c8956c4b9690ed1c6608dd16669aba18b33e699755f415e46cc31923843b42b4c334c34cc14f48685d4aeb126cc3d8c93ac0c0987316aeb666297d0384d55758927a798354318b117d1e24c4768971ba6189f34c5ccd49e638d45)
(k 9 19 0x1fadf8b11ecc91c21c24d417918a64ac24d46e8b09c27ea663c60bd315b301a59d1ad350d9b4e2fa2757b1792d45f4928492f4284388b5152708468a51c26e817c1c4329425484913a649fa6184f96619118a2e6bd8b99333f4c91da4c8186bd9775cca309f1331462545989a93e648d116260817f1dd7b3b49e8be9a94d45f4fd0598be8a3434c51c12f2674c895906295e2c454afaa2856d7d4d4e11351752d42487098926a26acfafa6885282ee5ed752fa629da2349e80d29e95d254fd1c2668bd9891c22ba7e83f5792fe868708fd33421a2d4cd18aba935354f305904f9fa508a31660c1514ce84f83148d3057d08d284519da17d1420508972f5b321c2d44f84a95d2fa508e2264fd0cfbc6519861793225654513d5d4688768a919f3457d15d11a3f42d53d0468c321d352840bcb666197b5d4164768fd354cd3ccd3086989142b98bc87293d142c58b897d0e16245e4c49a630d733f417f1cabe8a13f49aa663364cc9a95b2e6928508d31c21fa5d41d6bea8a628be9352ba4f415cfa9da2ea33eae8508b94d49eb4e64470b122ea6a9e66d8d38a10468a54342ba4d4a290a179514a13f4519c20d25144f5353042848696224a374c90548b112a19c4c87707110e509fa2bcc318928a1862e2609311db18667cbaab69a89a93108910d17c1261ac4718f30e69c6321c6192e1892fed79bf34e399fa2ee1cc4f444ba63b6316e185c54521a574bcb7e342bf95ebd9e671869869c7098a6e8c11a927a284a292568c0c51c261b1259811d251ba1aa30c6fc24d9f31663e073f4394b4830d6118f5a470a7a2073555d0b51aabab1231e1c2374db7ac5a4354bc8c15749297557c1ba35459b3662c62cf38b118256c9334ce300cebc98b2fe6aaba15256c5aafa15b5d4598a51c29e85e4ba9712fa36cfd1c22cc1fabc9756cd453cd1b)
)
)
)
)
)
)
)
)
)
(br 120
(br 146
(br 106
(k 7 14 0x5b4598b899e056d4527eb6864d6d2a69a95d33d6719a4bc166678c32be4bcdf0598c10a98d60fa609975b4aea6a6d82d4cf0bba7651c2fccf2ba9a86792f26cb494316928a0cd97327e4d98229c67d695b4071342b6851aba43cd79829a9b6023c9b2c4579b64bcbb93519e658b4816927cbf3053b06f88f13e608a736ca3833a2649b1222342c93e679a67b89f90f18a50d1b)
(br 109
(br 114
(k 4 8 0xd096915f4fc4bc588c30cf3429a95f19a87943)
(br 82
(k 7 14 0xa92be2ea9a82a6b49de2a4af8589534d4c112f16225c5495f31c5980b130464a8a66c3042c5691b4ef2720ef2c4192cdaea07d2b6284b140a36a6a1396fcb492f57d7d03444db36c99913320193442c4ce982c68174d10ef32e4cc3dd43674645955a426a2a4e2ae2654e6b023921a4cc99d30215f4ed695f41b440af234257cbca724e82f21869d8979794fca79de2be224a78cd9ee31d435a4cd)
(k 9 25 0x43c77a7e37c5982bd5d08113f574549351ec2c69a8a928627c9d9666587790f30cad8166368d20ef13e3496d16d1deb89991e55742763e95b04a2be574b896d1a4a90598a31f4355f4046d78bf2b602561cb98970cfb026c4b884f4f75adaf077b86774e4b42025684d79be1a1272be98d2da8787795d2e27595b0b12fc302c69973422e2d88ca34a6a0bf1942a87b90f1de3e81e54d56d684c09b13aa5a4548c0939342ae8d2228af88712e27c9791b0a18c323c50ccb3bc50cb30b891b1a45b4eb2be3bcbf2641e527ac0aba1331463489a8a906a65afa06d23dcd0b484a7249e9423a98229c2cc32c1296d0aa1395b49eb2ace85d0ea6884fd6d25e1634fd5f2a653c9a8538bf15e1af27a2699d30429e4ecb125e5b53f3bc37c578a30ef25e1348f0af26c30c9797e75854c999de57ca1a366483b86bd693025c415e9f8cf1823255d27a7783dd6927aa1824ca116615d33cb4946698cd93f1625a463ca995f43c718284690fa07929e4ed5d0da588304b12bc142774c130cef1dd1ee4fc598c118ea181ee5d5dd302ae8b134c451c104daba9f867508b825c4aead20fa0a99de43d69204ea83108a5d49c877939352aebba2e856c578c32d24fd0f16238c4ec2e2588af4fc2e25899e7782e8c927e3dc58829c57a7e33cef26c3bc7b85d162284d3654cd01524f8c1162b69392e2ee8cd95f2e667c352c995b342b686499d6643ba759a1644305814d43a8b69352b65a427e51c87ada4d4c90a30f62cca996925e68b2a0b1182b699d0ea5a53d06856d332408438931922bc5882d2b89622bcef0ef14e3dc9b0ef2e23442c4f734d951710da2e99a4289a8228ae87bb029a8ae8ea6089a96712f2bc548751826884fca1ad24f432e608a314e2fd5d3243042ba228a196631c538aa0af3bd9533495)
)
)
(br 97
(k 9 23 0x334568c8963166314bc92f28a72aee0d26082d4468a54d45fd5f18a1ca4d46589918229432cc568414229465a6a4bca28c56bccf15f19e2356908113a1a43045a46093a9e86286918e978bf04093a5e44699509d644b5819c2a90244817111468b222254313e06e9d92f29414714246af21a44e8bc89d294c13342ea33610d3d25e0ee2959113eb485ecaf14a274c132410f2665ac44ad2304cd32c06f26a4793a1c4a18978cd17e32c5884493a15a38ad22664ed7939414a368d599a18a2946688d1975cc2fc712d25199e7782b4710cd162bc8c90a38c90d266982698b693d0a91666084bcc508d294cf0e52dab4813a51c8f2869e8bc93d4bc644a19532ea28c1fd2f16f25e9e9975a4ef37c0af4ec99ad233c6ec648ad5dc164304678a55e4cd831d691826499a05791e334c119e9e8b48cf2fc17b574ce9455dc22424cb32b4468e09791792c4b51352ea528bc9a12ba11a102574c91de9e99a0bb97b16a9a8ef4f4cb8cba8ad783355f0c13bd6943ce32b608d19e688b509a94a3225a8cf8a10ca97314656caf1961a5352d24e81a49c98aae97e08d08d3bc1791b468afa62a8a978348a1152ba8778878bf2b64bc4687534435e43d7d2d26f8cd8578bf13e4798b286648508b305f95b2043aa6a12611e6794725e469432d53d3ac5ac6699705b4c52fc2beb693d15f2fce351c4f5531a605ec8d32a5f56d5dc33d5313665d0f26650d1b)
(br 88
(k 8 19 0x13e2944d43166753d26aaf8aeaa6879330cd15a639c609f0f6234e337c4d8a30a18952ba5686b18a698b30ef2be2fc659531a651d1b04184f98a8783e8be98a4e463ca99774d463c639bb2a61ca09763cb5b362959318f5f4b497312f0a51cac89732d2bc9de5182941fce52a69a8cd2cc214bc8a109ab3e5d4c51926985c4ba95d27a395352be234668c7863c6492e27d8b0ee2fc040b1e9d92e4fc6391e06a18238a1a99abc86395f1f419a4b8c7294ef38c366be98d2ba4e4a993d1534d4af9be1af0ee6553d066c38c8f3bccba7a2cce513d2d4628a52a608d2fab695f1a6a394f46c3bc2343e9661663bccd1960a932cb53dccf)
(br 82
(k 7 15 0x66c979670344579d6979672343ac1913459d5a49d15a0ca99d5c4a98953bccd1352be30438c5c5352be1b33144f8ef66c2845995f18a1f44d4599ee5d57707598a1926ccb99de57d2f5f44ec2a4c88ef5149ab9a0bba8a1a29c8bba6a14564cb9a5ebeb3a26a3bc136171644b34d4779ee28a28a58d7d0ef28cc6a5e1714d462ace46827e28cef1663dd69334cf)
(k 9 18 0xa99be2fc17e23c6395a29c07d2b49715237c9f38c2b49b15305393e609a605f9462bd4711a24c9d828e744df2a69e89d89f2fc9d04aa8e5a9d61d631457c575533bd1b0a293538c778c102f671cc5a7e5a49f2ea4d4e319637d5f04286448524d3d18a2ea0ca95a2d4b34f4af824d3d4d4e30a73bc182568c537d5343c1451de6f996062a8abe8ef1b31de54c9d19917b2d4779694f4eb4bc14e2842e9750a12a69e9d627a6591b1ee38c3369e97517e09f2ee4e4b3afa4fc1749fb8a14536656cb319b59c8d43c514e48bb82bc478a76cd8b1429e86457d1425e4bf2ea75862cb38af3445082e6514299715dcdf91a5983d9967bada16621c51835e9e8bf1464798b3ac17e758b327c1a26046ccb34f4b391a09f2e25d5d735e43c17cbf38c0b35dd7d0beae2d785985991ac88d79967b864d6d17728c14ec59d60eb6bc5996d38d534d421c97abe0d219b28c699d62da8d8654beb365dc10e28d772da9a8574872e60aea1e43a6aa99455d4468cd95359c1e728c28a2b6b8b2658ceb1b337c6cd0f5f52f31434ca793f32e11aaf84f80d251b8a6542294214729c1a4b494646cc518e09628415d1a4a351cc108d10a2fcc90a1204ef09331e38c8d89b059967234e29954f424cb589b31e9c8304e314e26d5f0b314262a1e02845f96766c9f136608468e1a8e34cb31027b99a0b3a7a5489b26a3145f86288526a5184f49309798a18a5e4bf28c639de26a598548a7132234d302d4599534f4baa6a2fc9f99719a51405191e9e9792a4668bf3bce30b312f314df063c5f9de34d3d29e51d1b394cf)
)
)
)
)
)
(br 154
(br 106
(br 135
(k 9 20 0xa98b12765990b14631a5fcba8baad6624b885e842cc693a57476837c690eeb789317f2da644c69892ba6e5a9043873182254ed17aba96634e5bcbf684db06fc9d15e6d87913e63ccb1ee11a06f859ab2d08f76749d29419d1ac59ab2186ba82cc52ab22fc3b46099d5d5731ee0ba03d244bd0913b59118b18aaf828a598cb1823897102643eaea244c4b3a5642c58d1825e8858b89452cc628f72342bca98b11672cd5d06f8b52cced6bc5d4564ba8bf5ccaf85f9531261962f4c30b515e59b5ee599e32262428c5cccf5b433d5d09d9660c629c6d4ce96667ab20a297128cb38c88b699d2cd592ba67a162da69c930af13e28c62c2f48715e32e7242ce634892da69c4fbda0932c665d6d81da9059da75b47a5591c41c45e9456e4b31712e662432e64449b3a4e94a6d859d8f13e28a574ac96d0c6a762bd9133c15edf89f36ccb05e89f15e6d8a7196574f764c644b984495d2c416259ab22fc146146658fa1752d4578b11465982da2f4b51465997e17f6bcb698a678678679967baee186182678348bf32c61d991ee33a154624dc96613a5f9ed36c19633c7d3222e6644648b5182e499d0c109acc9a10c516607a658951972de6d97aba827c33c7ba2e30c2cc578bf36cb5adaa283a2ce98712a17a2244ab420916744ab32ba86d96b59c2bcf757531)
(br 123
(k 8 17 0x34c3169d97e6bc6583cdbf09b1e66d86f8af59c28cae99d1362fe59c624c786fad6b68aeae2c3b261b645c61cc78df13e62d9334c0fa12aae89d3cc4f869a2e538bf8b697f59ca397e05789b5745fd592ea6d85c4ba97a574ce9a6126274bf6bc34c5f9af5dcc1037c9b1b631c648b50799c366cb18cd8c1342b397e32d6d1a10faba85d432d9966c0254693cca3196cdb4230e5b4d0aa6aea622b25d4bb99311a13131261d9d0fa4e94a33c2fcda8cb0a30684d32f41acaf26c624cb0ba8d085f5c4bd2fccf0d12ea7844683459d2ee4e94a09d30e23431ca716a0f317c4e97eb69754c591)
(br 133
(k 8 15 0x1b533ab397516f31e5fcb319b29431230d9104936cb3ab62ce09217c295912bcbf88f64c2decd829d9133e69869986bb80f31f58d2fe235710d488f2ce5eaead7831c588644b334c6bcdb32657b0e0db2ba352ba95e5fcb3ae68b8564ba8b109b36cc10db2ea18e628d156c234588c393ad78da9450579362c55b644df0ea971794d89450a70d32cc658ba95eb6875cbb8cb25c69b1a2b62d4c684c98d5c4699752f40d33166756d2e2c8831432d9d182b68b899933a32d5d564754adaea1592bad0aceb985a9450598674d994a5c58d645592ea2c434c64460aea59cbd6bccf)
(br 111
(k 9 18 0x2b2df82ea39a2e5bc67ca759c1e629d670995d468b522861d35bc53ace6ec36c58b3e2fe6acb696f5659319311a159312ce987274a516b3761d559cdd86d8352c4ace79b0eb6833e6ed876a4d09c951431433ac393919b6a43526758768567376ae879866cd9b3a794ed1a1182b6aea1c93cc17d75734376ae9451a72f6bab86ad8cf0382cd9a159c69cdb5b4342b38db574342b38b5999575754c40ea89f2d663d5b59c22e56c538eaa62b385989f6ed9b029d67244609b6b686a4ed1675b45ac6a4b6b36adaea31a674e696d565b90c130e33e33ecd9cd634ce82ce3459b2bc2d66846dace5983b8af09d2ccbf162ae8674b89a1575450b3aba16676aea19d2ceb7997565af0c722e3421e662428a1f44d136d0ada09b22e519592343425c4c4b3a18d6856d2741171b62d8d312e4c81ac399b32ce4c8c311ad09da598634a295923426c638c30489e6578b15b431c619da6784d88d0469664e83a6d093233ced6bc45cc48a28b113a1662fc30c2ccbf3cc6d19d43a275a15b467452aeaad81465986394e0912ce3697e2bc2cc578fa32465c8509b0be4eada5d5316441255f)
(k 9 18 0xe09824c4b6ace564c88c90352c8ada574bf0ed3aa5757551c16a59c8717e28c14a628a731c2ba21d6709b316518ae99d5645f96617e32c5a8b318d0915b4af0ed1862bcd318ec899e0b66a4b789f1460d898d18ab8866cb596629d5d059b3656c4b9875b567191286ba95e05395e5bc2ba5398730468461d894c426257ae6b382ee59d6f15e598799894c5910b32de51c2545194eba9a616d1bf575312ee2b662414737e705312b65dc5f5b45eb222b65fc51cd35d40992ccd31b91893926c4b99754c45b59129c9985184e95eadace5f851456c59ada2b666d5d1315cd6707911ac8975163136304bd30c262304598be0be799753262bc2ea988c12f4c719f2c65b4ba8618b31622bc5eb2267a2e2b64c42625b4bf51c18b574c898928a9882f4ceafe53d5b0bf1874cc698a315e266608396cdada342aea620e64ccb18a31912bd5b59c2de2ea644af2cc2bcc894f56c575311245c4b69912de2725b4c895e53d9345cdb)
)
)
)
)
(br 114
(k 9 17 0x588cb0df0cb1be478c556c528ba93d4c418a5898905b5745f8ae9735641461fcbd1a26599e0ae94331c2fa6453927a0a31364b9965e850c65912618638c317a529de0c894617a6dafa5640e35f4830bd0e30a32f461b3a3267ad6718a4b8598fe2bc59c3c8db15e565af32c2f40c6ce95918a59c59996b999e2b227a11a5743d98a34c162a29752ba618589b62fa2deba94aad83145284e4a51811022bca918a3eafa1626449c98131a4682bc8d5642b22bcb105d5f468a7a302ae99e6fa1606d9755f4c48629da5755b0af0a33145899e09d30c769894c464462c62ab20712c6518768bd644c4859ca30f236d7d33c1f430c8d13a19336cbd295391590ce851b6a5cd590bd1dabaaee0ef2f4a2a62a1a2e17f4ec69cdb0d793b2cc618c533c276598d118ac984f4c33129882cd7704f13115ebb8b30ae94542ca309e9672a47905987f0bd4c53d1ec28c5a97e33ac499e13d25c6283a8c517a275310bd27a17a9894533a314cf16661825c3797a0348e2ae8bd2ea624a2a622645d4858af33cdb32d0f)
(br 118
(br 135
(k 8 16 0x30ca989b17e15d28c5f859d6d2d462862cd7a7a5645f8c509e9523725e89f28c0d621cba93e1425e9866099e18659c30c9e85b5533725995f18b2ce6246757545cc138c1866acb319e624b685d57f1465b465c4993627264c75866114b58684a7ada5d49cb1216628c9f1731753029e96d54c104ba85193e4e4759866083e89f06a01e53d6d16d4f4a29526d854c318a7027cc993658cdb27654ce996622e2cce33041662a4508afaf6609860265a145c9d9661b62cceb1865f82a69e95229c5f851ace30cc90c31662fc608eb314df)
(k 9 19 0x1821964f8871927996b2ee0c32fc27c798608c52fceb0bf17a6da8e1965645f85645f2ea6a55328e07d13132cbd0bd324638a96440508c1664d0a7a18eac96754c2a4638b330c5d5890b335e1fc758c70618b3b12b88c9ada2a659c61aea548598c7325913cc28c75854c599e6548bd13e6d83e8b518a1592ea2fc5f2766086189f18a54ccb57ccf0518bf2cc988cf0c709f16654cdb17e0358a721c9f16609b2a6508b336c5fcbf66cc105989f36c6755917e4e84d8c702846b1b66089714eb38cf16613221c6197e2da73430c59b363b23aaea5485f8c514e648c38ac96632c66ca717e18e2ea36d4335e27a36cb319e30c5f9521865646593a1522fc6599217e629d615230c628bf57c2863cc64831d9d2ce6795b11e1d6598d31860c310eb385c53b3acbf2a46585b4bf2859137c3cc5dc4789f51c16618628e5f9d6548a108717e609be0b628c0fa2cc619e628ca908f13e29c598a31966485a8991422a4bf1a667832c9e9472d427a30c5f9be5484f45f9522d4c157ce30438a931431cb30872fc2b65f9672b2608518c528617e6f8b3827c772fcac8a194f2e65185989b1464698219b59cae8bd182182a29914c4d31430c117e6f8599e66485985998e34c5a8c889f3241a450982182af9c607987356cbf32631c4e49895b2f4574a79391a728a17e28c29b3e5ac4db36609b61895cc2ccdf33c66caf9391750bf57cc10a79912e6518b99756acca9a61c6304cf5dd17)
)
(br 90
(k 9 19 0x648c13dc878bf04fb2656c2b62049f312294bf18e798b682c4c9bae70d7d35e5cc64cb99af564794564b3ada2ee1775159116d59c6447f28d0f09e9423444f864d7d0bd5cca30a713e4982f4bea7a28cc32be6082c4aca8a10b5cc7f031450a1e5189318660a2e2627b8142d79e531659d752b264c182624baae625c5f89e93912617527a4395e2ea42c9e8c325c7b8bf6bc1025790b1ee4e4c4b26be817311a4f4af2cc4984f49cafa508bf6bc5c49e82847f28a2fc599716bd916342fcbe8c798b1663dcac96764c14d915b4f333c3244f463c6bcc98c521c971620c312ead99328c5dc3e8af1861af1f4629622ee2e21fcbd2fa5f828cb32ce0c8aeabb8c14c53d43ccf01f487186408a90c490e30caf3cc3cc14f2dabeaee54cc899e1772e2322b699ec486447d1a34f4a9a627b8c732c45c798cf26222e0bac89310b10f70f722e28d770a356c98b36b6828ccf19639a644b1192878b693157c7d0304b11860bf1e61ac518f72642e8c96448795f5b44a8da0b12da57c4a9823225146456d3cc8d0f72ea4e4658645770a564c4689f1933cc304b10c13267b8fa1623045f8f72ce1e63055b5b57d030d3143c19233c6193143cc10c31825f94306198b3264b85195e7984b84b9e657cc70cf17ea389d90f0bf3cc5789f3dd3d38c0c9304798bd17ea3858868a7a32208d2c4ac8bf27ad78be8b69914f44f4b8b5eaf91e0e35645f8a297d1462fcf317d2e627a3e81f4a72f4c162c13d54cc497532c13ebaabe9880923eaea5644698a6785b49d96638c62c629311261dccf0cf1a25e8c30b114618a67857d3118a2ccc332c6453943ceb)
(br 82
(k 8 16 0x1822eace1c42fe56d63166336798858b110b33cbd982ba9390ef0c49cd53cdf0c310085d37c5f91709c84d1426f986798c721e0a36750b192b38da07996645c5883cc75982b88da02e88ba720df3cc85982345675f54539a2e657d5923437c19f37d9d186b883ccaf9beac8c92743022143127b8ef5c442c778eb1eeba9b61de59c9d9a207b93667c634a199d624619b614eb3836c7b8c71af3a627c7b99ec4842cdb1d63666789f0db30d9d1814c5750878c71de54cdb18619e43ceb564c1027d0f33631c618eb16f1ee30cdb67443cc98cf21631c758d1033d910859b63dc551d6268d1042c5199e3ada17b404c89a305a13266d8c32759d08599e3ac368fa3157d4e4bd)
(br 94
(br 161
(k 7 12 0x1a632c27428c53b762a66489336c2646093930cef1751b629c4b8c742c1815ccc12035dc2ce624c7a623aa635775b428e18669a625dcbd8c15d4146598c1345170a999b14264c579b6132648cb2de34c342b695935e2da2da59d9b22e324688cb0f416735e6d8d3162cd9472a65dd75304f7)
(br 156
(k 9 20 0x3acea8aa2746443ce42c5731e128c10bf08f14614c3f99e25c638c10b33ac6d1c3794167795a11d6f68d09e51a2304bb93ace8ec8c10b11ee19e31c6d1d6029e53da1b632c2446cd8d0da678eb3ca7b44d0eae6839a64cd98c133c68b1a3e85883d13a6282ccdb0b78d4a1e2bcdb1a221643c70d892fa18d645b317d674cf0599b67583367b8ef3ba70c8799d36c624cf09d3aa63d7d305930af8d109d10f3525f46386ac8bea0d487f644a317e368c106987d11e32c5f99e344609eebb821663d0299e344758af18ec886797e066c8f3bc3319137633cb18bf18e508b336cb3ab6b685b59b2be6bc6a59d2fa2fa6744ab42047ba26d8704ce9b6858304ef34431c608bf14675b3e2da3423ba684be9826d8be99e7b8518c117e314618cf06db522fc608cf3dc33a67a1eb3aba32e1b95fd8d1d12ee3362ee33d5f5fc5fc5bc61a1eb385989d0b32fc21e32dd170d73674774e196731e075bae5fc598cf2fd8d6443665dd911dd38a6e59d5b559)
(k 9 21 0x4c9860bf0a32a6c792e32421c518b135e09f57c3529eaa64ed310488a310eba98a7599e0a125c312744972ea988cf09b266649b634c64414f0a6b199132654c618a333c971664cc69a160c3097067244518518fe50824c51bea3e85198a6784ec70ccf28c618df8970de276679b65985f96713e30c30ca30970f613261815c4e8935b58936d310cf27618a2ccb10c91862cc34a7a5645f9d6878c71531a61b935eb183f9661625195333cf708f0678c732c6254f16d33a254c098957421e31c6791eb89b631266c31acd953684648cf1872faae8674db19eb89ee05d674af97321e2e6674b6942ac8638579ee34c21c5799e4c5670aeb425c4d88858443445982165b5d52841427b966368344858ef5f4b68879175649d0a12ceae831c579ee1eeb3842c77aba5087a2da336ae9174c5c30f702844299e345a143c1f4ef0509dd2fad0b0209f1de2c4859a61ee5981f4c6a1627da103505a618778cf2159d3ca0afb622a6878b31ee9ec1a2e667ccd99d32e63462cd396307d2c6beb623be62cd199f17365d891b35c5cd058ca110a2cd0f2ceb68d8842b3a1863dc698ce99e6258b17d1a6085674d1b429e8cdadabb8bd99d0d89a14f419e8797b62c5dd9d2da3e86d96675873430cbba1e1d4b3b6216712afe8878c5a2ee696d1dec4a62ba83dca98c59cd2b28b90b34c34c7b99604b942d093135e17558c499af0c49362c48b90b34d7d09357ccf07728e2ea564cf3ad8f09e861cb999b12e4e9b633e4f4b698677863a160db2ba4f4baa162051a15d450a7a1861f4b1ace2c42c653d0b36d7d09b1964c4eb33c3d253cdb15d33c146ba8d15f51756cc1)
)
)
(k 9 18 0x27613e5f4d32623ac6f8758ef1e6678c303cd995744a96d10a64814626d7d35e34caf99e35e56c779be1de6486798603489b34cc10c998267a2e33a2fa2a46399e1be619d65885987995d272674be866d5d2e25f4c134c1970d629c9f304234b305d2ba9888b88b8bf2cc4b8aea6261830c57a2e4c4c90c3166589be16d15d1175b58735e66c2c4c392e6f85381064695327c589be32cc10d32cd0b0799be34cc709caba5c45fc166578609a628c2e879234648b985882d8b130465b665fc64a161391824685d45d7d33c30c574b697d0a316630cdf33c5b5310514b997d28ccf30433c2e8ae96265a1eb3822ebd98621cd38cda160e26488799e0b11d65dcaf98621c1662a45086a6785499265837c5f8a130c6497319e79834cdf35e5dc75843865a1e57c7599e0609be08737d3127c758cf3cc5d060a1e1be588858f31923a8745a90d093137c878cf5b56706f8cf59c87b3a3e8cc97100639961ac1a269623cc33c8b8f3285a90d11d62e61466089f33cd48332624d8981304cf2c42c4c91f57d5d419e3680cb2c50b33c75867a2e3cc4e4c36746487782c5171de6091a22e19e3043047791a508d08f31d5cd0ef0759de37c5986f8eb1de60abacd83ac779863248b93a3c22ead082c4cf1be508f09a159d6d0ef0c31d637ccf13b2da6491757d59)
)
)
)
)
)
)
(br 158
(br 114
(br 118
(k 5 11 0x46ccd8a98c315a44c6f807f46ccf43c8982b4c337d7b2a444c6f95334c1be878cea62af943)
(br 109
(k 7 16 0x13b12f16230caea1e1d113a1c454a5e2620e22a4cb16287817e98a266fabe0c343c0ea5f4a937c9b27218e2fa5d44484c975644a71d710a0c343c578c705197a2bccf0e34fd9d05397358c7c4c318eb38578c327e44cb332c31c67857ccf30eae8146588cd33d7d4e42bc618be88532c639be8586682ccce9621749c90b37c6394734c43cbe8d346c1be69ca998f42d43)
(k 9 21 0x43ca31664bc1260895f4b5ad256c568b31acc71a60b99324e5a12ea15a1b466a625a45acbb81ac5895a26225c598b116a71859a1e15b2b4cd5d410f1deba95a2bc5d4b10d2b48ea9812d2ac8879b9342a28ba8c58589665a45d5312b4084cd57410e42c4795a274548ba9621a4388ae99931a754ba932e28ad9774e4450cb0df2a40d2659391461ba56c0e98e2d2374df42c2d26f82896f23d5f0df34c10b2b46685693a1c48f056912b49debe828c35056cbe94737c4c4ef0d4a90ad8baa62548dd0bea1e31cb50cb1de4e8d78a92ea225c51c40d259c6054337434cb38ef56c990beaee375391d4c309d1661bb56c989de05398f59c478b316738a5d45990a1669da1e09310623c126eda8628ccb14e30cef16b0dd27e54c6b31d0b0ef34cbd0b317b31e2760b30fa658619bebdafa514ae9521961bec585d4b499637d3157c2bc548c30bd29c264dd038c5d1021bcb995210628cbd020c548c325c538b1946be82e82a5752d24285f4974ecbd59c09a42854bae57c8f05d5c52a46897d16a1465e9666580e321e57c5d674b38c32a42a4af14e10a57c1ac9b17d29cb137c19d774169622d40fa598658d31be2a86f89b07437c390e2be8b585eae6aea728585dccd8c305dce38ee7145395d5ed0f2a42c4d346c574be861a5e3368d84b8a70beaee5189b1261bc3462585f20c6195f1a647817c4d8718d323d1b10b0971a6588bf4e5af09d92e57ca98a991b1524d80a92459f32c4d94631c2f4a71f404bb3657ccb0d2718c32760be4ecbd0bd335313bccf)
)
)
(br 162
(k 8 14 0x21e3ad9136242c1d66c57d3725b4cf10b7a464c8797b30e7d44e48d0f319e42cd48c11d66c57d7047a4950be9c1234ba8c8ada2a4a180eabab225b4be9926882fcaea720ba5f4c11a22fa4fc6095216f3dcd315350c978574df0bba1e21e6f8b59472356d06521e36c9b1a650cc305b4c143c2ce9798e0234ad0ad2d460afae085682856b37d5d30d0b18f2d621e6f82cc87932be88596a0cb5b4d8837c658b36c50b2a4714b9828c5ab6221e4cafa4084e4d0ada6895905516d21e9c8df574cf3742262b615ac897565c32275af650c64cc59772867f56d2a416b61cb38bdaeed08d0ab25cc8783cca38c766c878ad2725cd6d574ed)
(br 90
(k 9 21 0xc78bd23466d992e61994e5910d88f289b19268baa19e2644d8eb2f57d0bd2fa2e65f5b1332c08ea83a8c111acc98d0649a22727048108d0da344bd5f42146c4b58b30cb374bd332c0811a6889517a609ed0c08bd18e5fd7d10ad8ad28583265eb621ba131644b997d32d812a42d26a4c0999382608565990b999e30c7591a18f1e6cc9da5f539159063cb5b825a445262eebdab686e4d3a8e66c858ec97f0af27e324f31ba7ba860c9038c7f0cf42c4527ddd0eb136065ace67a16be844d5f13676843c50c992fa2284d9da59818f4c4faada67866cd797719654cbe864abe678c71b10a10ea5f55f32e979d60c738c65a2642c2624bccf0ea7b95205dc2be679695b45dd536cc14414730ca14c5c91b32be43ceb0cf19b51d5b7741cd2e708ada65c3ad5f3b425e3dcb19775ec8595f362beb324081526490b19aee8978bf19a7692a0008a932461947286758598a31691966bc59a162a48d81f57d1960d1b224c435284eb33c2ccf72f41433a27d4c913e3a8bd95f1e6be8638af15b43d0b0498204af42cafafa678c889b2be3aca1832c6088533d0b2f4d15d4059973664d8b8259cc5831142bd89884bcd106592f3ac8985dc9799e7baf654aea4e40bf1744699e38c6e8ad12a26c768f32eac08f28b38eb136ecab221e6e4114548ad06891a0cf4bc658dd17456baad8868a7225e10f59c59ab625e19ec5aeeba83cc5698d0b34e46bd91344ccab21962b4448599af1c6ba8dd6050b02b6cd967844b98d99734c599054baa43c85851c61baa72531644d482b2cd97d21e678eb0c711466c33c9fb1636663dc108799e4690208d216174cf345395b595)
(br 186
(br 118
(k 7 15 0x37c4d8a12ee57c758c119b06996629c51859992304cf0c915a3052f05937c8566456c428bf0cc95b37d2f0a12ee38c34cafaa650c324df05f942978224c318229c638ea7585ec2f86d9532cccf46ca904d8cb17e4bceb0ea17e8986d854cbbada57c8543cbd02a6d7abe56cdf21eae85f879a5e43c95)
(br 86
(k 6 10 0x588a10c910b1a6192778eaae84c47510a42c654428ef5b48101a63ccc112e1c8ea6889516d25e1542bcc31663dc3dc4d8af18e30c859a65e8df)
(k 9 20 0x33c77962325955742c46488a2da0d628c879862c481029cb19a2204ae814e689822a912102084609623a832232d5f0cf196698c12865087b9811f42bc6189b1d61d62bc4d9a63bc6a4d087b821ccf34ca11de5a4c10f72ce3ac698ef32c34c19a408c1132754ef50d6d0685dd14e60825ed18f650c25c7f1a6304a10a196732c81013667a1e286508cb1a6ee9320e81de42d0f19659c699321a428659ca306a32c4c9b93624087221634e32d0f06093630c659de25e7b832cbd8cd43c778f709746ccf0db3aa32ceb0c111e102778679ee32cd30afb2e35e284989a16ec376d09a9604e88b3a16ae8aa2263bc4794309b19e2fcd31960519d65cc6599e31e978f71825086592f236b39522ee50c7586d8eb196988c111b19650c26c65a623ac32c509821a63bcc30609b61ac4f8d11a6858aa18e2bc50c518c335e778d7a1634c36cf72a4752f406492f77434c8d8af2c4451673161e6d7b2a0ef324608551d5990c1344164bb8ea854db32eed0c224c4608e282867b6116e4daad2304988679436856d0db1d60d3166678f721ecd85993e1823ad5325e2d234d0b0f2982164236599431eed4859a1e21e3bc63ca98b333c50c69a16eab424224228595f1a63aa779431ee10b2bf08a5edc8aa0678d310b61c5f2ceea9522da1a66c5691913dad081663bdaf6c419e1c87d0b2d08a185976428677ad26683e85943ddd0d487b90f0ca2a6b39a9167725a15b44bc8587510b0678cb66d670ead095219a1693358b0b490b33475a861ee5990f775fd032ca1c22dc8658c12861b6eab421ed6e432ca196768460ada6897a4286982f4ef2860bd29c578bf1429789895b0f64c8a308790b18f3bc54c979ee5e9826d81a7304539672f4db34415d372604550a9a365a4adb226d96225e31c5f8550ea798c90e22a495)
)
)
(k 7 13 0x33cdaa72cc8cc8ad374768ea8cd1da20438234440991335395b41bc878b98db1730ba26498c1a658ad0cf17b2fc649da274ccb020bf34c664a9051a72079a1623477a7eac8ad334c686d9b12166e86d8d30d315a668699ba19277b024a97d)
)
)
)
)
(br 162
(br 118
(k 9 20 0x978ec8735e4684bc8735d4196565cd2ea6544287450a9825d5b517510ad4ae20a9b0e66cbb9596846d571139262ca97d07917e285a957422621e619be32ce512f0629311665f4570691265dc988b329c2ccc733c6593f0c88beaea5485fd755c4ae9d630e08eac8bf25e30e66c5f8ad8cf14eb39752b20ad644628814bcf337c3b230c568c58618cf3acbcaea18e30d672a4e304f8ad99328cdf14e0f337cc719e24c59cbc8ac91a71a2e1522e2c68179645bf1b329cad9be11a71b0e1421cac8afa13e4bceb2e689af60b397e6088919e4c435462833c609865dc4695217e564ad6cc5c45ad672ea322ac8c59752f6634a79710a91ca2b45f8a164437c5dcc59912fd8708d08729e645775f5b345c1beac8bf10e4e410e5f98228ce305d4c12fc4f8215751b66449c99e53ceb03553b1b6d985ac9d9be29cc313e36608517e6bd7114e394d513e8ba260bf1792a45d1172c6bd97505e4c31cd5ddb35f42babe95b2ee5c4ba97b66ddd09c89885f959136d99e667879a8e19e6d8e322613e2ee634ac971644644b897b66d1773cd30b8ab21af5c5750cf1be2946e9b60cf12e54a5e097ad654c5c4c79536444bcc78db5f4df44c63c394cf25e3ac13e30d132ce1e46d831e46af259c14630d797f472a5e54a1ecb80f35dd008cdb8a7f591342548d098d1d56a41d564da918a1f932242b42634d505ddd53544295a1932e661cbc90a3225ccbebaae2ae234e5e4b897706db423a6d496766c5c5735756d031c6d95930498830d912ea6bcac9d66f8564f34fc728bb8bb859977262c89461a63cc6f8d50df54d670e5564354db45d43)
(br 110
(k 9 24 0x4ab225cc32610228cdf2dece86f8a12b57d31c5a8718408388c1142ac8a502848d80452852b221cd6855928c7040a11022959d36210228c5295a3057d2da5c50b05c5677256b2a661d1315917e759be15a0c89676ec3c84c5bb2fcb195a69857a860a118e4fa160fe284638970beb924082b440932314bf0bf18a5c4a528e322284aeab26f86755933661cc145c15a26c1e48d684bb82ceb898232c3c8659468585086914a3ac6598a87839440917136be8b986c4710810e52943895a3057d42c5f4eb2e20eb1964e57d2e262a5e618728d12e20c366c1744fc8714685ace07296a314508a342d590a32ee146858870b5564e31672fc7b8618a50c728c0ba234a314ac88b88518cb1862cd6743c8b8508c517d1ca5c4bd99142c2850f5643363364686748d142b68ae8b189b1464c9a6599ee6f85dcf70ac8f70aa6996d1173155d17b34438c6f9ca9c832c5197131418628d9d0c514214264cdf14633ad0838baa2c65cca95f42e6629675c50b17d3260b8932858c530c49a2e3dd2f33c2ba9c89b0ba13639e59c518bf17426d712ba608d10572da54c27c51889875b36b695330444d2f2a40b8ace2849931c3d8cf10a21e33a2e24c8852a4618285952fa5389f98e6585c44a8862e22e8564879422cd1715b2e6639828584a813e2daa9b1e5bca79ee44c858b794f0ee30d1705489f66cbf304d30b69533dc6190b0c9ae25651750cdb0c897151c63c132c8ae25ac345592ba6f8cb0d336cb981f4c593f18b5b49893618233c638a30c11962fcbb94e13e31cad34c1bea9977276a19ee0a20c69b6b8a5e53c18eb88d095933eae99e14a6fa160f71b6688629a318732ab3859c7b8ad6846d9875b453da9064cad34c4690b0569a62356719350d9114f28659daf2eeb88d49670898d32bd6b0f751c3044a9b6aea2e19e3dc36c0c32cc9918237c28cdb5c42b24c8df5750b12a0b313e305712ba254c543cd5)
(br 114
(k 9 17 0x1912ce4bca9077a5e18e2ccdf2946882bc59a160e322e679524c8322858af1522cca536c18e5dc2e6644cf2cc658519222545aa1618e37c6d8b350cd5033c2c4ef4e418a294b11865acdf67437c6790f3546444c81a2c89734e4314528ba2640af33c59a1643cd5674eeab24686e4b12ce5cc8786a8698c711a5885f986c885dc3e879262186bc9912944085d13135458aea2e659c988e0953644342714ca9862c46aaeac6863813265a165985297506190f1663445f94ace8ce8c71a66aaee063b2232cb5a169fab256830c4c91a2a42645483a1be01295937c8d67465824cb395933c598b54e41be1be9c8da5897531411258826cb1026ca333c5a91a628a51740628bace86fa72588990d425e3596f08d1672f21be3bc8d132ad8638df1de2fcba847aee52885966618314598ee24c698698ba8858d337ca389356cc32c4ad19d0cb31432219d6845d0e25493916a858538979527781460e26f93942cc71662b45a8d12943225e50b15e2a45a8d11de2b42ea674a33151717b2647d10b39a29405d15e548b342c4c8fa6dafa19517b2ce0f267cc31b65dda11952f65aca9b525e5872b232a011734ce09aab5b3a6d56718b30e59cdb6840cb5ad676a436a7d508a16acb361591595dcd495b42c2fcac9de44d730695f55d)
(br 90
(k 6 10 0x13e6c57d1752dab88a933c6586c418afa688ad04d90b21e33d6d11a3725e4ad0d487b93633c3dc4291a6356d3447241e63690a19ed498d5c4d5)
(br 106
(k 9 20 0x1772765cc4ed5950c50c216388d311a4a9670294bbb225cd432f665c10f744d88e218a184698b321e4692a18f2b25dd9118a05fa2e698c71b64a8da1be43c7b8b2bcbaa07115b344655315e5fd0952e642c2c8d37a46c4ac8a19a2ba8ce88d1fd0a50f31ee5685ddd135238a8623450d973458d01823e8ad2d621ebbb7236b821170a79828597b70419f1f59b322f2860bfa1911f41f4638f750c69b9a2557106396b326d498d0c715a2c417e31c56b425dcf7216cd9069f509fb8af098d0bc98d33ad093f2627d567326c88a997728eb986796b18642c899911ee36d0f015e0e9fd265911825e4f29dd19b21643cb98cf19f28ec89771ed3ca774c890f6848507f58d704235e539a166b98cfb0e3ea09b1f40e932c88d2b8864c9f8dca62336644879b6c78599b333abb8e29a951c67cc897315a19263cd39472169f8b9b9634ebbae2ea844c9f90b19e2fc879663045dc599431ee42cb1011c9f34c6395a03eace44cb315a34264c658bb9a12b4d305898e2ce8b8f750d711140c72cc618bb9472fd9103eb9a834fa97372462867c235d52eec8828e9f859b263ea67c5faeec898d26462ae22c81f4c11220f72ea3e86187d24464936193214ce9a10d08da4898a0916843695a04d9932b6519be3225cccf18643c2e2684df18643d130b98df304569ee469a2b685ec5edbf32631ab3b423422fc599d518ab88569716545c4bdb522f631a6a4bd9d75acbbb3a2fe5c4caab20c531c8b81626fad651c49a2616d3144c4ad977276698df0b589328e315a12624ed132fc5e4b88a997114e2cd0b0ceb52b69b613f22e42c49ad65e56705792a1cd2da674bc9a6bb9313dd870b8baa59c33cbdab21311312b465869162699ee1be67c37d972f6226dd8b5ace04f9a6609313dd876bc216b39591312da2dabb9ee4fd731131ee16736c6f8cf2e62e6aca1619644cc543d5d)
(k 9 17 0x22e698b99a130e564d13821b114a6f872ca39be7986f92f30c28c12f0398e1e630c9f0c13665fd670b38b3b622eb92678139675c9294348c10d89a910467559234225674cf13b2f6799c11f4d11b134209f126d8828c5f90f2e6678698e0ac66f856c75b62798ba36866c33db12f29784bc4f99e3cd6709794a3e86744fb6219e1b479b82589823faba95225e38e2cee099e0d9baa814e69e55e464cd797f036a166cd796c42e6979670ef0da5ccb3baae09825d4d4ae2be851c1e63b8493922843ccb11866f8ef5f41be648bd95b1a624c618c95f4a90ef097baa31cf304bcdf1a63bcc91e52b23bc8d6742bcad8b330cd10698df2cc3665ec11aeab827986f96260ae2568cb858a2633c51c33e678c35f4b8b521663ac1e4c319e0cf2162e88d079a0511abeace60959684565b5113162565951cd17b1921863c8a10898ba1e461889962e0afa3b27049cb2a6d4ad0c3ad65dc1749c8c3b42564cdb2a10f5ce0d6755d08d2ba5c4be8a90b88a12343ccb88d10c73ad7d3725cd130a12260f32e234475a26be97e2a68782f67d59b1f52e2c391a0618f356cdf1525c4688798cb33c3cc5c50b0a92c4c1272beace5d56d)
)
)
)
)
)
(br 182
(k 9 20 0xbb8b39136246d539113236e290b06ec85b8a508a92f4608ac99507050b1ee45d9366c878c999561caf8b59872b2bb8b5a0d3126a4625d52e6ad8c5879b120d99e6eb90f17e3dd770caace0c76ac858db67d870c58c567d732be9f8ac95b2ee16730e79a7ea795306f9ee70c3347b99e07b95b2d268579334c59a60253ccb498a1ee34c6295b66c45c89abea38b38f72a6989aa18b2f2668c52be54d75051ca933aea8d38cf196cc9390ad066ccf3cc1ec619d637ca12fa1be45c61898999272cd97d14329e3cd1b13f43caeace0b23365cd5d1d52f5590df0ad13e5f48b8f351c8794f44c1643046a4ce94243d5d087982b899a628519432ce564668bba7211a19e2fcc519a18250c6389f5c413e31d99164334e29020c499e21435112549e61c533c6e8cd1968d826c6289f9525f89c8315996d4ca8bd564eb030c798cd2fc5ea8e53d130e316633475833c3745919a38c59c810cd1359917a9c94f2a68796a0b333c9f86298e352085224cd139266b38a345c326114668c745cdb08b85988a428cd95f12232461845274c69be0d33345186684533c6da361be0cd34c62a8e53d130c51be36d0f0c71d517e266684c99a631c67a2e28e4fc64cada2e6d89f9be1a61664fccf1b68d85e46291751d13036ccfbaa334cab361a938a625d532ac3bf243c06f9668ba861435dd4727e21e62b9211716aa1b1ab88d4879967624bb9593865ccaf862a1e2be5cd3f2a61e666c65a9e195332a9a6218a31234a8eae9aa18f12e2fc638df66c284bc81bec49525e4851aa1ab2fc6f99b2e662ab60eb66c67c7359917a31d915dc22e2f5771bea19a15d4ed)
(br 174
(br 186
(k 6 13 0x1be1171be5099b17a628bf91b254316bd8cdb2eda83adc536abc8cc98117732e664d0b6a2b6bc9ca1a93326258b15b5e423644c798ea33cc535411b33cbdaf218a254eb57d47)
(br 106
(br 175
(k 6 9 0x858d3069a2e43c4fd0b09c8e562d6b36c316a393921624d9f05ac769be2fd3b22e1a6a3a2610f5a4bc9472724fd59)
(k 9 24 0x17f13b5e4ce93f18b66ceb835261d8b2b65bcb38126c3ad6da9794e4a98bb82ce6e8d9a625dcf761d3b18b19f1ee2cd7951c276b38b393b2cc2de59da162c2763dca7baa1a144dc55e444ccdb3ac49a611e2cc9f99b1bb36e624ea9ab2e26348d8a984fa76226a3b0e69b2e2fe2d64ed670d0aceac8a397729e56c9896b61c4e4ac936bd8798c90df61c38a4fcca8d385b6ccf31a65f80949f987276c49b504ab42b58cc98934245d9559c59dbb2361b517a24ccaa722f69d94729e8989d93f32e27ece91b564c50df30e62cbf8cd97f6d4bc8b5967177167144c48c9af2638df4fc564c393f53c37d5313f126324c3a768586758b0e09ee42c664ceab2314cfaee28ec48cb94736abf86edc118a675710ea93f62444c5993f51cce95337614744c9f91b22e42c7baee0c551ca793f5c4bfb0ee68a3865dc533a6556f2e2216bf8c597f6246857b0b599d5eccc97f22e3824fcce93b6244fd1b59c2f2d0857066a624fcf313f42c4e49d8699e951d131132721be8593f36c51c674bcab64c49fb7627653c9f91759d8770c18b11ecd97967ceb8625672b651c988c49952626a58b0665b51476a58b2ce4c56b0ccb6667d772e22f23a6bb8bc8e2b164c4a994f67c1ee9d94f6ec5ac9d94f59d8734c1d57444e8c93cc0bf272d589d3cd8704f9e620c619be30e6256711b56454c714ca8934e4a7a26628da94f27626c3ae2ceaca761a959d3966d7b6bc2b63246d95919e0df192c59672f27ba761a6262bcaa60d3332bc9952fea388d8b34fc51ca78ac9674fd970b386d9674eca39be0d351cb39661674ed9d62462ca78c91260ac9673126396624d3f22e85ad213b33c7b82ccb4ab22b26586796930c344df0599594fceb95329e6d8624c3b26b3a160cb4fc9894f16b13b26265a2662a1e0638a333c878678c50c10f733c57977199565d11535e4599a6059995564ad99e43d0b0cf5ed391974fd73)
)
(k 9 22 0x65cc488789f27221e5cd7b19d624ed06253b2a6898eb196038931272899be0d26593e27e3348d99e0564c34e4989be8b80de618a937c8793f42c196c487944a959285391525e8c109f0a315f56413e304569a628d6733e9c85f4bb9594e54f0da9c531228c569a6a385fd4f2ee26cd38c30390d266d890c3a765f45f4c3b12312caace19f33c638b3334067af65f53918227265d9d66c25573564f30aca2e4fcb3a361472de6242e93f2a43249529e4e42fe30462d9d66cb995f564eb0cd2764fc75a1e1be1532fa57cdf4ecc485f95f1d63cd4744ced3142d22ccad9962b216225cac9a70cd97d17b15ec39bab397904d96b2b2bd966216ad9861bf44cb395b3b457c699b66f815b30d1337c43cdb1c65f8cf97b2b20a359ccb21e678334c32b233cef05ccb119a2e664c5ccaf97f2eece97d564cf05f89915a674c317a0beaced98c49da5fcce9790a35cccf0e319e62c23d952b2bba2e079684409592d642c2055b16236cd78be97317a36c23cce9955dd1744c2f433a518bd0cfb66674b10cb2fccf1bb2fe5cc5ad8756c5ccbbab277a723521e532a668db2269c89c8b4a26bc95954c42c43c6f8d39621de67b121af21e659321be3bcad1f52ce5647695b1ba5dc1de2c4858e333cbbafa2b636c6eb0e9ca9e19a37c15946c6f96624c37c659c667833459a165e88d9da0c9b365a47199637c8d9b60ed11b36c1daceaf271abe5cd3f0c0869186548cf8db19b1be9db3a1be1be9d96708ba2659ced0a79a65e95a9886f85ecbc9696d5590af15a5e45197f67c0699866d4639123b45e95a36d1351ce5)
)
)
(k 5 10 0x17a5c4f69dd0d5336cb9771dd5ecaf8af99b1bea185cdd51ca5e52f)
)
)
)
)
)
)
(br 135
(br 118
(br 159
(k 9 21 0xd3a5e312c997712c68cb690e32e9d85ed771451ca2d466b6621c9d99b06a8b55b4a297915d21a65c59cc52e25ed9b70cb312f16a0c521c6ab364ec66c2f25b52f68c43946458804608d55b4ac8b6a7ab1859862dcf05fa1a4f58932e312cd9c716d21c514b098b33659a5e166bb9711675ad7319b10e097a8a4f5630a296d58cb30e3966bb99b69c4ec3b087076b99260a910e53815d6259b21c6ccf199b5dcb31773ee12f1dd73062b365399724d1b2be03165a9456e5a316658c7155f5b42dabb9891ca16d17b66caeb46312b98bbac66795f4f44bc58d7b2da394678e12be28d593ac23ccb8cf0ea9b55b42a44ba8a17e6aac631257c2da5152f2e2316b597e14d730a11891c2dc99b28c6245b4ac9454bc3ac9f0c1354574574ac96d514574ac92a294a12ccdb06258b16d18962c9f5acc385656d28a2da9e9875dc2ba2ba72ab24f55f0624a2952394bf19a2e46087e9aa6d9c60669733125196e27a372c49b64ecef)
(br 167
(k 8 15 0xae824cc536638d7d0c105f98b1c6cdafa3554516f16337c09b5b4c0989284c14d40fd36c374c998a2d56d1930b3a1ada87196abe8d09c93265c4548bea261b52a4c99713a23761c6b398b66c6a9b6a286d90d2da9aad628a1af34c7782849f1aa6d98213a37cc88d798b514dd16f3561eceb2dc2dc77837eaca6a2ce2945a97b5f42fa698db514c106ecc48d534c3d963126b38625392362dc6a9b6564dd16b56d1705b8e531637451979062d9116a33660a6aac9a646c5645f9a32de7588b8a31455e41a62845a8c91aa30535564e30ef1c6669135dc34ccd8eb2ee0b71be898ef2b23ac6daba3f40bf3ac778df5646a9771b69a82a4538b7182564d31466446d9135f53b)
(br 154
(br 117
(k 8 19 0x34c51b964ec498c50951d3316648cf0604c95d42ccc5aba9e82cd3d5b421ab993d2daac8db0c919e2da605e110d5cc5cdb5645530b989b1726bc26cc909b394708db54c7b0d31c2314dc8d20c5aa657cc917e2ba7085c9b64f8314599261a4c30a913d3b25ab120b5372c096d2b230c4e857d9d19d16662d593245c8c51ca468674db8b5192c095f0b69b92e6c98b9ade10a6f58156454c61818ac096a278718c519242aea36cc118131257cac9cd3722e4ba8c905c92e2fc38cbdb6a624618b3644628c88c90eeb69be0cf18637c17ecd99536cafada0b31be33c8d05b4b98854345998b34c0b226438a1a1347199e30cb51c21cb2e6868b333a5eab257539)
(br 187
(k 9 19 0x32660462c5fa725a85b53d2a433a2ccb9afe02e58c7097e314a32be19d352508678ad32428459830459bc23259d60433a5cde116a735891895b46ccaf99b1a133a6658b0568c157c5f8b35b415d30250886966678b699d5ac5aae6ac8869cd0399927359d06796e2cc8b89f1d366cc3b1619b7d4e68c930eb6aea3161812b50d17528414211e2845b19d1426058f2b4284c5ae64486256f19e2a63586798928ad8966c89a60d60a121cb198b22412610228c5e8a92846bcc5166568499aa0ba8be5098267986139734da8e531607b6ac3564bb16604aeaea346ce8604a912e3947d4b5024cb330cfd0971e11922d5812b260a7a1526245c81f58b13e24c1ad9d21a2cc5095a1660aa5a8b91fa6a85b4a91fa2d4e104c8a133c604b51b32a6599a612e6d45b4725d92b4c90a90e625c348604a912e50986c88568a10e98b932ab69710971ca28d7527a2ea60a2e24c2e4648a916a0a92b44b942304c366c6348684b8b50e5565912fe16a39460b161fa34c2a4c14f55f38c34c70811e284bd34c5b8c36441867198225cef)
(br 96
(k 8 17 0xa28c48d55d4618ce96756413b30ca9ab21592a6698ef5cccb8dab162e26d42cd750b3276ce8930b35ccbf08b89309333c872c654c66ca9986b38d8845c71b3630d811b51cd1c633cc78df5d5890deafe5ecc59815653d6bc59cb99751be1751c6af9531462fcb3ada3125b42f456aea9e86bc5099d604af8da8e9adaacbc216f1be2fe5cca1565cd06189b1aa3bc6f8b31c623c10ace96d28419ece9b514559302117186cd9e35d5b96845145a8b89926e437a468c09921672e662db9192ce8cd9535b55919909db3ac09892da9eb26066d9d6045ccf09cd56465c2e86f56d2240ea1b5bd30c31ab693e64cc0b7227ac482156d072dbd13ecdb724f5750cd89f2a6ac8cb8932c69e8d9b121752c69eb02d78c08df10e58cd983b84554c24c9f33c6f4ce9451935b56b284db)
(k 9 22 0xba99b1753540922644389f34c152699c61be4ecc30fd13628c6f9b61b6264b905bc568e6698c32f4a106f8718d34f4b3aa616e2b2618b918a3953b2342da5d42cd53284618d51b732a5bcce8b7b1a0ad634ce8d5186b6874cc5967186b6a8a62468c6a8d1b1230d750c35c5910b318a59c8d0a905698654ca11b615d4f4ac8d562c1cd54cdb3155f039459ab2468c51590bab8aaf9e31466181dc628c32445c9aadc88b8644acad64ecb39a618a2fc568b36ccd18354acb1621d731591aa5d56309f0b716327635966a9818a699aa27c4ed5324c0791531acd32b4166aca722dc9b0625b31b315ab590e17554c6aac60fab12284ad1aac59c60b337c58c3c96e6d8ae995322564674c8ad6152575531672a625c5ecc8a766f8499aa61b5e059b425ecad32e6346fc9f0b798b654da98d54c1465693930c0c926cc5aa630d7518b1591425fde11a93255d05b8df1465085b96a5758976433a508b793d7342e6df97540edc82f8c50e12fc3a64e4b38d62fcb315904353d2b46f8bf34c9b02a4c096a568e112e37cc31b6d78ba8db57dcb04698a2f4166324629362d61af34cc51724393b02496712e644a130cdf08d1bf34cd1828c539c726c9daa65b825c6196a186624ba98a38c598b9355bd33c5646282b228ca71be5bd170a9b1626c5188727c62c4396331e5b85bd5319121d3b34c37c4f88719116a564d51721aa54cc938c5c45c85e8b92844f9b62a64ecb585197316a5b41ca1dcad16a16a644b335424c9f0b59af3025fcb7b22a9ab22b258cd98e88c910e24cd9ad6312c78d09a731258d5359c3125b58f27631e4f84d96f322624b698154d3d1913724e42b26449b27658d530df27cdb33d93)
)
)
)
(br 157
(k 9 17 0x529611b64bcb885f8eb15f36c384af85ac7094657cdb06a88533c4481aa2f58d154dd34c5e4729d6ac86aae23222d472995584146ac86d4e19b31b69c97b1ca584afa5e5dd7d4340d556c679922ee3957d0ca9532be6e97d1ca354db0dd1af2f256cdf1b617b37cbc94257c5dd7d44c10ada99d1534023b25f57933a72866d8b2be6aab2ae8dc8b18fd6bc5ecb7b3a6645dc66cc5af6ae8b795d2f6ac8698ef5843ac6da1a5f41fab199d2ee0ef1be152ce90d605950cd19d2a486ac232abe9c52943665ec7905b97b2be97859986302bbafa33a17b2be978eb186be9bd564605612ba728b19771fa5842b2664991af17d21a4c98b6c47e9616542ee56c599a630ce515f3acb54f430c9e95925e3941867240fabca5e5499e3542a42a4c31aa6d83546095932236ca9af266c5757d15d5c42b22b4678c1226618db0e53541e4519912e2cdb2e698bc97f2e25f4cb8c31973725f4619b61425f4ea8e54bcc50bfab20c519e979592ee56d7905495ac89c206d93d30cc12b627a305773bc36cbe9713f545)
(br 156
(br 94
(k 5 10 0x3ad2f19a2f22cd5b5b40991520da3f432baa6d867acebe8312549089c52656d374624be967574c5)
(br 52
(k 7 18 0xe333433cea8791d5166b6897825cad0fa3c88d02ce5e48d755971c23bc7e9dd5f4844326c58b36446458d08d5e56d5142cca29892c25289516d09781aada678eb14a3c833cd5ada7f4dd314a90a902b99e38c6d94a0a994e678bf0cf2cc6e86e8de989132be82a98907aca9b62da5e56731459cde97932211218269b1a0f26f4c6b2a6a89d4345144a8e11523146a8c48b71aa59c9e95928a6e8bc94517928ab39595f55d)
(br 66
(k 7 16 0x62cbc863ca99612da9eb6a5a99d05a8e32cc478db2c212f1b6eaadaca836c166c49ba97821dd559cc513d3f42ee2cdd538a6f45dc978db2a61a6314b396a235793d2a29521521a633413e69b2a5a9c52540d33225aab2624e289795b2ee06d982244d312f1665648d3543664392f0698c1374db2ee3acc55b43726243c2d9ab664c759773159d43419520454a7a3140d362cc38bf68454c625673145acb39593126a9ba3355d)
(br 45
(k 8 18 0xccb125ec33a2ccc5952ca8cc9021533124c98b1b66550d0e30b336cfd0db0ae3225ccb3859c995b4060a5e2fcb3baad0af22f26d9520a92cc274bf1722c98b0708ef2fc374779593045c8da19e36c5f86f8db2e4810cb96d2ce62cdd177352beabaa289e8518db1a62ccc596121aca8604cd1a67e95d2542b47e84e8cd16e2445916d056cbbada564dabaa2a86987a1a657d8d4345146d12a19e2dc2fc468b316e6eaba6a8b68cf1de28cae8374a295d3166a89f0dd54cdb0538db38e24c8759cc5)
(br 38
(k 8 17 0x10e9e95d1660b302f29789f3166d86248759dd54357d2c211a25e0f4a9046baa86ada17d36cb3aba6280ca234556543ac718db4f4a51670a34bc758868698cf5e40a5434cf264c583ad2f315952d41a65a8a518a1d63426447911a1cd764b50758df4bcb599b16725e36db313d7757d1671bd24cbc90697337ac8ada548d098b1b62da608698db2da5488a100c2268437ecbb32be824ca9644ac8da16d1261945297e0932a4b317240834c678d09ba62d3d2ce5655d5141a6314568595b4bc8e6b2a36662c2d4c8ab65dcde8498b51a6caa1a254d5)
(br 31
(k 8 15 0x598d30db25c62433c38d7b2be6686d4b0952de8624be9523688115f1b64a82d6beb121c6bd8bdab219e38c6db2a8686d8bb9862b66f9fa5285986f82f262d2f13ebe96136cb3a1a0eb24c1e8dd0db66430cc9ace3766f4b39774356d0a99b63125ad67574c50e10d3316608372c79732eecc99105fb5e314b386197724d7d04b87719e2b44bc8d755792a41bacc9910c51ba2fa6445dc6713654baa0e12da645997c45905499175425e75461b663bc24d975f4ac8da0cf16d2fdb92043aa9e8bb98d2da6e86eb0e5f55d51415aea8d304699e15f7550d06217737a6350d6e56d05e4b69917545b428b7286b2a1b47e8b69795144a8da8338daab259cdd574d5)
(br 24
(k 7 17 0x54cc497d4f4c68368db434ac98b2c218208d0fa208570575b411aeaaf236cc5952182368698c317e2945c9022faaea8a1725e4328e13161b61b68698b29595069b2a0ef1c634cfd2b29e95d25423460813eea9ba5486f828c49a5e54cdb2ce868b69fa1b61794bcb39995f41ba1e4bc952b6a8a1895f55d3146340651ba23455754c68cd5b47c5611fa2daa2895089574d5)
(br 17
(k 8 18 0xd9afa2344f86f9b31c62ccdd0d32d64bc77b262d6ad86ccd30d31b645cb315f38c5190e1c623c5992f12c3666f8a986e966304db067887312d98db34c4bc6d9464d84387b17c2cc978ac99154ceb0dd0bf9915144a97933ad08d09aa0a3166a28eb1b4af8c55dc1936d56d2ba0c5664d795d51431a5b50d0b21b47e95d0369822b42c8b386d11a374a90dd2fa5cd5d5142baca92a0fd21a36d7d3125285c8a91cd1b4b696a1793426a8eb57c312574b695b36c1b628d7d32a2d44aa5e62baa0e68da5b4af96a16a5b59506da1a1b6368a93145dcde9aa25e5dc59c62adaa282d4afa1a5144346a8daac86a9951c24ab7205aa7a1cd1b46da1ada81b4af8db4358d2da0a56d4950b32f243595069a1a25eb698ac085985499921a5295f04f9b64bcc567493)
(br 10
(k 8 17 0x38c758598572be3140cf37ada8eb5b43154502fcb512e4c89118aea862b3a2c8ee16630c608294ceafa1d66e8b26d8ef06692f24c0498f20a31dc4c9baea98a18a645953d2b68077844bbb726456d0db2ce645790bbb32f8a8a5489e8608a91b55e545070a8a754b51aa3685eccf1a636cb3869997312b58758469a6ac9790ea5b415228c2cc7189b5ecb699e34c6db2a0c11be979772a614a194468978db0f5bd05c99e3acb53144e86d8d318956c2d57737a09318269b1a6aa1a1aa18aca87e8b50b316a62c86b2a33a435614f4951d92da4f459c36cc512a36a2ceea9aa6e8624c55f55d)
(k 9 23 0xbd852a7a79432e5ed0d316ca886825e7346d1b68698b6d4cc86bca53162ee6cd0d6542ce5dd0d3157d0b536a2ee21a62b2a37a5dcd55b44bccb8f286d997644e6b322ceee82ccdf8ee18f6655b0c5316bbada177316b6bd21c2ac865c5ccc896718accafa368b996d2ce36c34c708db24c8151465466c264af8db0b3114c59aa402629955b42ce5e4db0ae2b4c5854c97ba626c244c5165450a516a1865dc1dceb1ba3224bc264469263222cc389ba224b55b46446441665dcdd24d6d1673221d656c67926bc830461a5e28c5f91aa295218a05d1cd2a579179645452b26346d1732fa0b3b2e3bd7d5141524c8db19959cc5ada1592eed798b6553d021c4c8390e2568a733c5c8c11892fc2a657ca71662e45f8c13ac5e4a995f38c5b4da96725e6e86dcc58db34caf89798923433c34d77564d515f04999e37c59ce31b657d7d29437c5f41a92b7088aab69b616d21d673150d0d516a12f1b6ca9b55e45dd3d1fa4a85dd451522daac8c51892ce6e8624c52b26557d575d517b2ce294063d93754bb9bd3550d07737ada8122235993545917718f37a5dd0d19937a2c98a1ba1e4625b537a6e4e29912a56d1d508d31664459d5b0c5316bb84998f7556d514b08af86eb426255d7c416a27ca998917b1520eb4bcc796a54c18416ab9b3237286b129e8295933f5b50678e31a68683ce5aa7a2e627c59d891b60a333c6da5e86b6a322ccafa06d94ad78479b332e1ac952f22b24bcc88930827346da1aca8cc8be86d8df4bc3ca4bc8759d0d31416731654b262ce7946686183d1891865a8dd2a4c506da5e59c59c9798b167322ad96a86adac083c85121a3322f61dc6d8498db6550d31a2fa1c66546da1a6653d294ae86e9bd19a37a334a90df06f8f26d9674345f4149fa2ce7855d3159d)
)
)
)
)
)
)
)
)
)
(br 151
(k 9 18 0x35e2a4ce85b97b0204c596a285952a47296619a3049b0c089b2a459c584e28e51362dcb309b1cae8b121d5332ca8bd0bd5d56d28c6542da508b73345c85b97a3042f46bcad99a21a6085b95f5f5751ca6d82a4ea96a5d4668e51c33a218938a5497517ab69461822ea3f4548e562456cbaada6d97e1422a46d4c11ba19a6d45e8ca96a57c664eaaea08257ce533cc308518b19e5a8584c096a65c9538a0b3374508950b530c5c85a85a94226c5c99eca8c48b199e30c2dcc90bd57d751890b75ec2a4cf2be729d60ae15a2a41e99919a2147e8b19672c25f5b5294334608c90c12be86aea10e58c6183c9523f4af9ca6f832e1fd65ccf05d08d3fa69d9737c284be9b6bc86797300ac886f97d63436c649fa3ca3ace10cf2e62d6de977342b68684de9775b5e92a42a46e8549823925b4709d617d2a4804baada384cf0ac97d3045b428ce133c5b4eb64c2a42646a8ad16b5d56d1c21952ccfd37d990eb3161d636ca90eb1be2e66a57d3142ccbb9fa384e55146f433c6d8df60428433cb55d432a5a97517ab68b6abe06b1265bcb31827e82e6644cf5e4142bc9b5352384c50754ad644c69792013225d5991025cd6d06d966304fd51553)
(br 169
(k 9 16 0x2847e8b72a42dc7544f99e56867867b1659cc919a04f9a65986856d1de3f4c919a4080d37855d3027e8ef2548684a90d05cd9921ada9f50b3893664ca9fa79477b02714ac94a192624c887e8c89a63bd7705b9911925c95f17a7585e9821d517a604c89a1324868c12142e4568851822f4550224d31debb8af9d64a8304c8b3252aea2da09f34c5b8c09867e95f0c08b996d6d59921ac481fa428952be605e921ab08c08cd32a5b55905bcc09122cd771bd35e6248682c90d2dcaf99e0c125c4284099a718b68598e317ac495f3ad752d46a4d086f8fd1891de3f5751b35646247e95f62c33c5295f172868b3644604678d317a5a9ca0b306fae25b95d186898b397934e5ccdb0b9a7a59c6f9750df19e1dc2846e96619e5b9b66989e8cc99359cba8aeb525c42f27a4b8b8a2e26a9772eac89735b43626d9672b22b4b69c217518a32469aee36c28c548db304ef06f8c90b334c60a7a0a139a598b19821e4db3f545)
(br 162
(k 8 15 0xc7afa39e65cb9ab20e55e56b22619e5acb391316b5d4ac95d0c95c46449e8b88cb993179142315f763cdb0be9af44cacad62b28bb7e4f87289f0599fa27cbf06f952564b89821421ca5b4693145c8508c88d21592843e8b365c21c6d9750d2628c888117d2eacc95d2e2b68508b698a7099e0c51faae97d2ea18b59cbaada7641591b6ae84d9b316ab890adaad61a61a1102575c52eab68be9670c536ce10b33f51766c36cd783c99e0e50d61ca5697137c6cc6f90a5bc3755d34c36634cb98c95c4ae98a34266c4b836c971beb8862c599ba3255d5b41712cc609a638c2dc598c136cfd3541c25b47e9c63ac66cd32de1c25b4a30d7bb25b474cfd3169e8778e15641c63f47792e5bd755dc5b45487e8a936c2a47788f18abb8b3ad60572f2314ad1793546d8bb9faae833c759772de5ace517719b644a91773b2564be979574691a10a933c6e96f0cf5746443f5752de5757717512e57559284c3)
(k 9 22 0x17b199302528b196a2c218b5f45f4653946d4ed8dab165b4b507199962c6bdb35d5890d30a516ac49bf10e4f8c585998b15d32abd8b5324b78e50c59123046e83f8759ab24c1c4b18eb15d750d789624d951ca698302684c890aba85b8ad39462c868c09ca664ae8c095d6542ba699a35d5890469c658c434509a6191096334bf2cc2146682649318b6cdb515d5d5af5ec3126d58b0bd1b9664aeaeab699e14677aee2ea394bd85b49f0d65dc3f891126698ba8e526c2ea5a8e52cc29c166be821cb31d6c497b2a45d56d0a71262ea5085396669a362ea2fa32a29472b125dca905a91a26cbb89f10e6986259538a2f42f4aeaeab694614211a8685297a2a4c166c16a15264c6b16e334b316d0e52ea5b49b16e5197b0c11324342b8c485f41eb38c095917a3358b05bb162842d41425495d13e434ad16e67862c4f90a59b2a32a4a9c505f99e21c7e862c2fda321abb97d27c312146bb9b333c575d40cf12256aee729a6192334678caa0138a5d56d0548654a909e6790d2d472b1215a15a2a8ca8e51baac9a633a10e5dd6d08734ca3175304e30e30a530438c6099234cef02fd8b6242f6df94a312ba8679ca6fa2e0a92cc668b91a63bc608c89fa0fe9ba644a90d3b2a0ca285812fa528cc8a52baba82fa5f8b90f4329cac48c498f0fd2944a819a3058f2857527cdb05a9662ea5085388716656821cad28c2a4c10c107e9a63bcc497b604ae8668669ca654ae8d208f2364985d4fd17b584bf96d38c679660c92baba82b9990d25281c4a51522b4599cace83f4e562c62c5997a312604ae821d992ba17a204ae89534c2ccb75d4a15dc3365b4699d62fa608dd36cc305e95d31212a5747c59967415d34c758609c6bb9891be86aea1d64347542f4668cf16ece833cad435773955f)
)
)
)
)
)
)
)
)
(br 119
(br 98
(k 9 19 0x384859250605311d6699a31af06e53c4d4671796e5d11451d65a4c30c342c30d9b0c12d2a98e696d2a616d4fc98b2a5f44fd2519b1733169c9712da2e657553262295351a91865cca9a8a1722b65153b0adafaa78c35ac54cf189fa162d626a4e58915b1824e50b186be8ce17a2c426a75ada3347e8a52b64c45b47e931515b97242a642c9709d28a758a50669ab172698a319b1865942ba6059719ceb0c11faad8624cd90b64c970dda6a52afa26a29429e4eca29d61c94d4a55f5ed05c8a33045155b186b58b59bb2da24a4d4b2abe312734b2b5e5089c8be9bb182255452ca05d5145ea6adc8a99255a5e50f199b2a6dd93b29e1d6654b485899b13e6989a9452d23acc31452f2a9ade18253c6196927e85854d6d2fa1315b4b8a6a51430c859932a6dd8989892fa2da5a5bb6e5ab1a31a627cb286acc993b24cfd56dd736c15342c649b925c30c5dc68ada16e674e98cb0c362c6e464ada9a9d606314634d7d142608d98db216ad816e62c1343cada3125eb9a9a83e8bd28a64a625a575)
(br 114
(k 8 21 0x29e5189b3444f4cd15e1353f43898f2d237c18926db32d653c9aa626980cd17e1953d29e498a332c27a4d53134ca997a0a33346f8b99965b84d48f17b1ac7589e8564beb565ed6f19a5745f44f4611d36444f4a93ac9d0beaee2342c45291e62c711be2b20a50d6388cd1af2ba3349d0d99a323cdf4f5691613225d4929695e45142be5a4cd977169274fd011dab1466044089316eb48750ca2544e8a91c53d07eb222f4ae97913d1466f9695d45d4cd4c4c30669621f42bc338a719a928b904ed692b6588669726f8990a9ad228cc993f02cab48fa9e8a329e08d2bac9a7e6685188337cb70b70b715a16e279691463359d0b711ed78b9af26585197319d2f218c4195314635e9299a2c4bd0a31732eaa293d2765e41970d66f95d2e63353d2f2b498685832ca98b717a1d65a4c328c169564c32545649f85a4c327e478bd2c44ec5949a95d164bf15d2e633a6ecbb95b27e5953b334e1)
(br 126
(k 8 16 0xb9a7a53ca98a994f3240a14d4bd0d65a45c87b84d9922c466866a7660850ab64c4d30d337c71809e8c22bc8f17e284c93341622f59112a1be14a648b94f5690284a293b15cdf1a62545e8ba99a9889a8b127a38c5489d99a609860bca7e92831e9eab64fd65058b325757519b2542c44ed8f2ca37ca509893f66c56c5093f5942943c9625cca909514a5ccb713d272a9837d3d1754c4a997927261825cd59732fe5a53f2762ca5293126a5d4bd13b28a4f45adc10b896f2fe4796154c5098b14527ab987d4b2a7a53d692f22760ae4f5930e666c515730a134d5b0af037ad657d734fcc90bc9456e4b485889f142699731861892ca5096916506617524a1d4cd12a4f8b134c2857318f38c2dcc365c28a4d4c909897a705691144d42a54529e5e57d304db)
(br 102
(k 9 19 0x19112e5b8bd1af6ec6e4c899d376618e10c3034c6188a509b62dcc105a56b17366c38d5f179594db2ee2e6274b488d2ca324b74fc0594b742c9364c14a24c4f95e2fce306f8af42c5b9462b6304d316910b2dc9c8a31be0d2234c130c1a62b871a2e69c4f8b709fb665655f03256536d3b0c91755a4c30beb525a4dc85f5dc1b626c5b93b15e2762bcbd8b7182618d33243525293f0c31b62dca98c15d5bb04d9b645c718b11866f89293ad7827e5a4456ec4e85a4db37c1be2756930de50d302baee6186196e16530d3b2a61bb1be594a545dd323c25c3d9913023026540ca368812b423cc12945dcca97b30216916d14615d7730c24cb717730e634aeaa63026d91e92b820a738c4d82baac95f5a472c4997b5dc382b498117ad7a1618f2be66d6927e6d83246d9c60b7324931065ec10637d931391be304e32a6d7aca1922ee2bc5dc2d8df192ccb5e0df5a463cce8df25cd10d7aee6644d879575751f43023057706492a19237c851813620bd3246fad260aca095644b488114a2f45b97704530c12638c392da37c5b8c3325754c53d)
(k 9 20 0x2fc518f707095e1c2518df29428c970519b90af2344fa1628438c3dcd31426484a8b12ea284c33045a442c3026d8cb1be9a89aa9ebe95313e05191e1b671b3a6bd3d0e3376468b702342c4df2de478d232c509861b6514499730eb234a994f27e1872ee5bd3519d2c2548b985cd995f54503d0c12ee9a8955d42ee5d535214215c14f4c902b2238a130c418bf3046749e9690549261cd3f0b98a32a64d85498653cc136c5cc27c66cc131e2bc5b8bf36c16e16f23d3d14264aa609aade36c6f953324548608df1969e9867593a0951467186f97915e32cc314227c3044982fcc12d26f93f3242c4b49a65682bc9d11a3dc15e2ee8586f0af3245b8c34f442c618f72346441b6519962bc6485793907e6193a04294a858b71865691e1d131e42c64a7a2342c216eb49914f4850e19863246d8a990b11a324852746b3442fc7b8afa7e2b20cb5f5452a62faa793f294e14941b92f2284db3041bb284bc97d36c4f8c30fa7585195f1ab2fe28cb99b69f95309f9b632485a9e5d417127465106324508384c31ee28c28c975dc1422d9a60479b63dd7d08f2342748594232413e8b8c31b623cd33041926d86d8632dc9c8a311a30c16c4687b8cb12e2bc6d9923e9d61821b628ccb0db274c78c94c53502163b8915a4db1a23367ccbb8f70bd8af3ac4b9266488d09515e12e194a98831361065b9b6304324469a2d78518c98a35a4618609692b61861cc419536bc6511a0af24c68992376182648c334c8f0ba8eb1a6b489d11a1b632c5b8c1325314f4bd)
)
)
)
)
(br 111
(br 167
(k 9 19 0x1922c45c8ae7587f0c51422e4dca622fa5145c9821593925145c8e5226c985c4c4a62699bb5bc644b88c4991226b78988fe61dab0315971faa28c98c14d426a0c565d6528a9888696528a26a4345c91334ecb9825a4514beab66d89a8434b2ade44c719822daad8428db5145a46935459c5155b2d270ad6089a8a6bd9735661c5943546d84d9fa3854502bb2e9aad6e58624d08b18b191325c4c45c8aecbb4e09b17e1cc8756db310d19a65cad94508726c358cb16d376181324bf96b0cd2dac89bb65cd58b69b119a5f42cab7a622ba5956932e1452fa5946a90e2155b34cdb05b5453745895919a4346a9c6cd8142988851824189b3560b295964c835bc14564cb491336c514b89461c23247f13674c724a28435311822b46e94534d6f5acb70d316d2ce34cdb1625646686996314564466ab606596328c69ace6e96942c4d4858262728dd0db355bb2b26445e4608c5262b286d9651825653534c56ce9856cae9b6728ae8b71a6324dd44d3b)
(br 154
(br 117
(k 6 11 0x1b423c6199d4f45981acdb1864e8608a31322745f8b909896d2ea608b933c5b85f9c2868ae8c30e68c954cb288d37630d6d17e2c4c5)
(br 152
(k 8 16 0x3496d16f1729e82645287d60458c28cb18c365cb6aea0868ad38c65a2e366678db14630eb185696d30d670c7b025953d32436c5b9750c32b469c608de8c49a116e60467ada575752fe1892d66d8b59862c630ccf59cc506a4caaba5b4c527a274674b39c52b4c90f094a7e9420618791926283c8cd992568d55b40e633cc50f23246198d1ca355650569923f53d6e41b313628c284c35d428cdf850986b695a5942fc5b8b3172172b885c8a719e3256d16d27410e3b83d28a5684b8b319e76c5f06530c9d9aa2ea5c44ecd528a36cfd0718b709b36c2c4cf0fd35429416b1bcc68a3122568d261aea31aa2832ca509b19e36d3d1863556539591)
(br 96
(k 8 17 0xda9aa4689d1421633157d0a2afa56831e678db6cca985f2c664d0d59c6cc2b4cc98d4942c66f4869b36bdcd0ad685750e6b1aac830db319e37a1423257538c38c64b2608599b22e19eb59c636c434c486b34c870b5835942568d5196274c359d9d0c6aead18de99304f8cf30d6765c234618c91aa3725f41884713e08e61865cb198a354db6840ad285a1192ba8186568db1aad08c95642ce03b8cf6248598a6ed7d192354db0d515aacb26336354bf5b42e4c98acaa63a6718d795f1b66182c50b01ada111726d7b19661859c6587d5f4af99e1860ba6794217d2da5646d09f5d4af992568d08618c90d88d292afa162c495927421c19e36c5d5536bdb31872eade838ca9b5e36d634353d)
(k 9 17 0x20cce9b628c50851a1ab29713122b59110d35e1922ddb90d11623244e88695ac8ab216242c33a5f4b792e1fa569920ad32ce510b2dc2fab19729e828c4f992344658830cb14665c4f8872de6dace10d28a5c5673141a10be58c791462c658a2e22e5b85bcb895964462a76069314c98fd172394588ae9591365d45f56706d1aa4344eada3c82c69e9675f4510b7b261aa64cdfb660853449b0b79aa9db226d82645289d11715a16ea989d31466ce513e3c89e91a1ca314ce9914ec3945bd3b0c545ccb30c5d4a12cc1ca9e86250d1676cc366648599ca9eb7a36618a4686288d0c562461b7a3556d16718621a344c4a7a0c36ccb5ab20a15d4bdb420e111a565bd1aab6b3a0ad1aab68569bd5649e862992e48ac84f486afe10e6f4c496559db3031459acabf98f2ce5acbdb3ac985098f2ea2ea6346dadaa286cc61ace1b32c628c2c6858eeb3b422c66d86d8e11962341b62cc658c3315bd5b4166728b94f413225c772fe294728e496d1656753d64c1669ea76be838464a1a27a1f4b38cb1667285acac9362a65ac872b41722c45690e6a85acad4ec6189d8c30d52cc17c61ace14a50b42c88508a51ca15336c6198aaf81f57d15a0b115a284e313632c5f4b31860a98b326c42c872b42b48697162461b22ba8284569c62dc1711e4d51a2284b30a130c6dc2f656b1a6f486b22ac8599250b33949d82a63f9665c57f36c17c61b2e0ad2ba6cc86877142718831b61c31c618a50b666985f1951aa28a7258d2e25f5630bd9b345c4686b10e5aca9986b38528ad11a4ec1a61a64d95a0d32b50d32412e30cad1a226c26c5b8fa13b1dcb33953d6bccf)
)
)
)
(br 157
(br 158
(k 8 16 0x40e262054c905999a6d8b097b2b25746699e6e436ac593114219e42caf99a0971b632c59898986548b7b320b2b49c53f4a504c4a93242a4b71a21a2598c31b115f584ce85a46487530422b32214688764853326055d3342be6686d15f142cc94a0c38b7665691632a434c54ab614230cb30a11666e9fab287e8b787e8dd1ad8b15d165302528e996e9881babd8fd274b30af8dd2d29899619328caf95317b2be6182b45d162698a99892f65999e19e2cc6995f18909112e2249b1662944e8cb02c49b34ccd0cb16e5cad21622a45c9a7196329b63a60519365b8c31650c630ce98d6c58d7833d9333a518cb2c63ea167283755b0d3050a166eaca3f41fae0ade5fd45)
(k 9 17 0x5c41dc5b95f2b66ccc918631215f216688a962c6255b4bc19a214ce9523aab8b2256430caf90b10232414e698c31666a856c5b9aa898af861cb4ab6b59b632610b594bd95f0ce869b66679793558b5655d18b0a5644898529910da6a95902de5ecbc99eac96b16b36cd55758d15f1a61665acc315b14a708d7818a8594614a334c31b9312598898e1216d98519b35ad8b16b302ada5e062a5e19eaf99a6d8c58618d31c2ce8bdac25e5590698bf1862cc6e96e2b6b582fc7b0812be61c17eb7ad6618d544c57c34c51ad22a6679b61932be34c70ad22cc2ca2b45999e33a2b4c337462cafaf2acaba7288987d33a2cc628c316936656c2fc629c257cbd8b7986186189132366ce9811a58b0d7b26ada5e1615ecce9dd564e51592265841862cccd2c2043ab66d8c344c15ac5ab272ababe8648cb16637e6d8be99e2d619e58cc3af2978394d98a133c29c679ba56c56c56d7d1aa6d82fa345cd366594b89bac89a615d2f233a5952f3146a872ab615ac89c22b261cfc9b32ba2c434d6f0b78c131472af256c0a9704b89ba7ad9142d450d31862cc6a82debe8a12cc78caead24c428ae48d52caad9b60c358430c30cc988a14a354b309756caf8ad8b318654836c4c8dd26d71594366589650db5c4f5a8ac88858b30c307f2cc538649931aa2a4598dd645651655c43753906196f594b196b1af5c545262191594594b78d52cd5b4bcfd)
)
(br 152
(k 9 15 0x3058905887518f0b1186c88368450eab4b32668648af8fd714faa1a182c4aea0bd9c628c698588a96249799e0b32c6678d30b157cb7032e6c5895d59109d0b71fac787ea5eb48b18d32baaf9b614a2a432217f32d69294aeabe45c32c5c95d191196c49b62dcc33945a410ad498121a3045499a0c11813250d29457c1662dccf181324a914a6e864438cb1166678bf19a1525281a45999e1626996e01686d0f237471294c30698a526c5f857cb10f457ccb19a2a4db3956516501e37548537ac899e2ca649992ba6e8b11723f5950568b71a6c884bcc915a25e2d66796e304618cb8cf16e1868b9a66e8608b715d3241559135430c979750305975c4dd065d872e2b59171b619256aba62835416b3542539238a355915c4dd372e08609b92ea09f1911025c52f22e64866d6518b16658d2f1654f4b399e142204328c530cdd13a19b0d227cb5b8a1d4ad060ad63145b8342b5ae2649aab68374b8a5e2ea16730eb69792eab5971196644c31911aa5c4db3f545)
(br 156
(br 80
(k 8 17 0x34c61844c97186a2ada27459461d4516b24ab3913574c50451521b41521b54516e628b30ac8cf494c12b40da6342c881494a50605f506cc81664102b2952685b915d2f234d5f2236442cdaf33c2b2528a93046cc6ecb3b1ead99a1b630c188ae8608a99662c5250b2ada57c494b136c5ecaf94a66a7a19a1b64bd5b1c2314fd02cca999e294cd1821d422633d5b16e3ac0d227ca99b62dd5d3142da62a2e8681975bcbf82e8b75b5450b39a632c4d92f314cf05acd316e5b54516b1d416722d6b16e628a530cdd)
(br 101
(k 6 11 0x44cb336c618eb19e25e45c4f48698238430ccf05199e30ceb5f42a4be8ad8d14f4494ad0a931456c4946099e86892a8a3f5b90858b134456ccd6441fa3144bcb330cdd)
(br 45
(k 8 19 0x594caaa63145fc21a314b38a733c6095b11e1ccd3022ccf11e439c61826d82dcd51b65982cccf1c242c9b6cc45c6d90b2de78cd18a30d521657ce371c1660db5acd335470a261c2314978dd3ac0cf2cc6291a6446e82b4c1059b962b4cd0ad19a628fd05989b33cdd2a424a668fd1ba3545906286a8cd08b1e5cd33c5ad5b1d60db1d644cc51fa3357d05999e2b25aca9913354dd57419a37434c4d8eb1666299e05191a1a6c899e312574dd12f2baad9aa0eb19e628cd1aa6da1a1fa1250823c88d0ca594cd20469)
(br 38
(k 7 15 0x668c513d1455bcdb1aa2342b4be9650f20791462cd7d11a628e10644b31a638d0d28a6a8628ad0629a618c9b04b20c5985f09b10ee38e31dccf0e32261aa33c8591323421636d251aa1e8be8668d51dc510db21a4946a8ca17d11acc8a9684c10b29b633c6a82cccf1aa42c8d0d50c536c1dd252ca4f4595456e41fa6a87e96d5159156c384348be95d2266293d0c50c51a50d3ac29462838c518d35142cc5198a678b28d1354dd)
(k 9 19 0xc119e5b4ad97b1252f636cad96b18a698678dd54c26cc88c10b118a0d515d314cf21c448730c115a2dcdd0cf11ead9a60ae91663cb58d333d0b0cf2b67cc9786d9171ccb306e88594e23c8738db31b32f64bcb795f21618ad188b90b28c3546750b2be71b8e05ba8a37234c5b8db5b4b295d35470a2621a17d36cc50c5152708dd3ac37236cb39914942fa36c5299a9e8fd05999e6e8bc9591fa3743222dc6d9593346e9454f433c6a92506db1e5accaab6b6b820fd1e4329911ba12532a5ad6d1915145155970445054a4a3147e8be9c228a6e8929aa2c8e6828cd50cd159355cd33c2d646ab63ac1450cda4ab399e3ac8998a3f466afa16d33a5f45ac4d98a6184393d18a6784f5893b2b2863559226584b6989354dd57433c16654d2f0a722eb39130eb19e1896bc75afa6e4db31456c758608cd33d250e685191a1a6c899e312574dd1612da5755b3550d033d25334588fd204690b691a6444f4dd036d3d2f25f4b689eaca668e128a2da334c51fa19e6e95232a166294cf1b624a4b9891893550d04d8148a319a2343c99e2267595b314588669c23f46a8629651aa6eaba1252ca669021b656c6e8869451b32fa9782c45c99a14a60a7a19a435593223749b0b28c534c518538314c88d534c6d8831c66782a4d356db321c684698be3665ec9796f10d57c85862b461ba5186a90b2be71b8e1652ba6a8e144c4343725f4db314708dd3ac770c417e469911ba18d5156b09d0b33341e43298a3f41a6679ba54844cc51fa374166d995333c0e2a8ad0989374b29952fab5aba03057d3726d8699532ce6798a13a334334cf4940d362c7199e6aa1a09299e668fd20419e375531461cc22e398b710e42c2b8e319ed98d99a321628c33caf9c6e3830e978b72a66a8e144c1b6628629c2374eb1dc3f)
)
)
)
)
(br 151
(br 169
(k 7 15 0xbc8dd0b31b618adc8568c31926a86a98d19e30cb898b3741c16e5a170c37a6e8d5644314cd8cf3ac41ac89b564d6d02b46aada634cf1d670830d6f3f464c19ed798216e194e516f2ce6e82cc5b8751b6668c91c53126e8eb0a2965375915b42cc5c8c90a130cfd0a757d3d)
(k 9 19 0x619930b71b333c619ba1860c362cb73943246e99115a30cd5193064b1630cdd26c0c9186eaafa374b28c798b030d67684d48775f42b459aea728b597532a5945f4693445f44d9cd5c40ee08e1cc5cb660dd2a4cb5f45e4e6ae2e098a1421422b4cf027b166ccdd1963a6196628d506a8e56bc508728c507d32c3bafa6786a4c7afa61c2b2508853f2c58b8b226eac60c398b3226eac6518508850ee644316c399118b5f4645710d55e4a31cb36a6db268586d4618628a12b4c699e2742ca629d6708538be8d520c3945c88511a171234d5142598c30b597d2e259d631662e2284c3374fd0771b92fa468a10c58cb87b2de899b32c6648649b342c27c2dcb32166a825dc13aa13e2cc62996284c337430c794f49990250babe99b684c105997d366146284c30ad58cdd0bc9522fa689713142dcc89aa678b18c30a91a25c4c51a336658c619ba758be98f2f22cc2b459833c3b92ebec1a19910a0958739adab26b68569a334e72c65c5a4be8e5b1259cb6b2658ca31d61521dc4d805e65c4b136c596e598304378a54345c84d82959344cd11ca2845bcc09cb1425485c8b29753044e8898cf19672b1211332e6cd6919e3ad5f0dc8a12d266ada0b1372166b4859b6a669fa6d86787315b1930fe33d8b0cf26cb319628d1704d8850e615b28c6583994a26456cb48d11726d80f99eb38515a10c119e1cdaf0dd5a43745948539426c5c89736d8b19931a3345c8dd2856302a4cf09b1425885389b1425b8b90dd0d26894614636c688c118c2b44f8b916e39b26858509670d11ba6590d0868cd59456866aea5151302fcdb19644d991692b65d50d1cc2e4434e08a525c358ad05f4acac6b38374d1152c586e942859466483742fca506533c599ca3041ca5989b2a4374528b119a38228a624b2ace2c42d26250b25c6d12519a2e46e995164564cf0eb342549421523346e8d39b90762a4e50a92cccb30d3d)
)
(br 169
(k 9 16 0x2ba36c3940d55e5c11825685e559574186b398b0ba6e9a60a118a6345295a274758ac8eb574e107298b234508d998d0d51ca62d592ea5680fa284cf2b44eb221710c121d670ad644dd2ba858ba8db1a10c12265d4c56e40d133c5991a5d4898db35435591066c87186645670d51671aac88dc9862dd133745d4c89130c3374eb07a48759c2dc6db22c9ada0c31aa324dd1661666d9753f42de5b8b39910e519aba9c12de18f234594469821676ccdd059b6672b120a11666e8cd0b29ba335915b42ea5fda11d6af99e0a10b2668b90688d21641644284dafe595af0ee372b38b2942678514a108e1425b9ba1252846e98285812e8598905cb5e1dccf1d619e25cc4966c88598a51522e4a11af304db0971fa0cab0261c8f7041ba688a962c33c7e8428fd37434daf30eb3811442c698ba96d1b4ad6643f464cad396604a928433c60a1a04d98119a21c519426e8eb574c90e31fa3942cc5b5671363122de5754514a509ba0e3284514dd3042be2dcdd3ac2fe17cb394a2cc594699af564cf30d3d)
(br 162
(br 80
(k 7 13 0x15a3f413d1b6dc99142cf18664d9ace6459b5b43362c47eb32ba86455b1862cc21c30ecca7a152c891337412e30d99352192ae9132ea62aca0588aace8ad2ea0c359cba99e3f4448e58c331a704a511330430c6cc870c3986899bab58568a515d0ce9a77058b1c13166442e997226b797f3745886993d18d2de5fc648b7374c10214810da294ad38559)
(br 101
(k 8 20 0x17109b1d634c6198a3f418618628c41a164e83e8b32b40a325c3495d36c4f86d986594574569625d48998a2169e80a4709175943d82e53d2b238458cdb42c2ccc339422ead8b31867eafa2ea0e630cba98a2b67e869ab22fc89b5e07d18a728fd0a518a2a4608b10b118a0f4ad1fa0522b461a7a8581f4b6b325e40fa2b457314408fd325b913d13a2b4618e11a206d8a325d0b1a638427a8595a30ce50b11b66d4598c33f591045cb7ace2ccc313d2b267830c4face6445f53d42cdd)
(br 66
(k 7 17 0x7596332433c898274b69a25c435e678973263ad5d324c527a3c2528648574c95645e4368a92ba6295a3822d6ae9132b22ba25c528c1324d5064ab62ccfd0ae98a08d314ae95a4f4324fd19422e33c8593d62c42cc9ae21fabf8574e59b335432460a1644c5953d61c34c314cf166166ac91717ecd9ba09eada36c4097932ae0836d8f2ca1fabc952dc85956d1fa09d1aab68b89fa4b87e8cf0b88d333cdd6d4344548b72b591)
(br 45
(k 8 17 0x33c609a62ba33cc789738c59885936d9842c3590e0d56cc64c718d318a56d0b0b336c7305bb26b7b8e3ac36d130bcab24f4898688db0679a62cc8b8679b32ca6d8b8aea44cc51d91bf5e42c5c111705689b33d0b22433a7049e97933dd31bd13d6c5653947e8e15f41655d49e88d0d556429c5993e678594e51fa4084f50b342294cd8d574dcd0e104d99e2942cc5f85216e3148991a72833c699ca2285686091a5485d4b399e2fc709022ca28b7219e3041a638c6b5645982cccf1829e8bf2266e81aab690b25c1a6344b699e354708b70136be97539428ca933c2a4b742cad64469)
(br 38
(k 8 20 0xb312e2fc33c872267349e827c15a30ca91a1575670a916724aaeb9244cba98a19b684d10678eb314e10ad1c22041c25688d345b11b14f4314fd5f4294148fd1021ca2049e91a145b90b398f2ca2cd3d13d2fc355133742da4b8ad1b337461865c858c337470afac88be88d1ba5ac07d33ce50e51021ca5b8a51aa6e8c142d5916f1652c452836659d8f2ca698b184f65cb699e3841ba8b95935404f98a5947eb1ebe9911aa6d82c57d13e23444c329ca3f46a8dd5ac17d2e47189f56c4d89703664396359cbaab6628b70c515a26c1a66290638ccf1672b24f4dd42c77)
(k 9 20 0x26c21cc51b32cc6cce31d6051b9678cd305f9667e96d0b307f2b638cb10cf355b345c18f34c709620d356c599fa0b1b1e574b13143149f191354db045c5b8b399e374d30d519e71b6615a33c528dd58c354729871b689ad6167152648b718a15a27c2c627cd995a6483257d18f25cb589f2e43244193612e6e43664396331e5ad671b36ec58d753155b01aca71365884195a3845c8c908b1b626c4194a10e2c4d50d30beaea59d63314cf03148759c5b821cd9aceac85f4c94f4dd42c2d6bc8d0ada70430ebcb6244c5e55927a1672b2e09710569522fe5b5711bb125684b8913574c50315752b26781b4b698a6d9a20db1863acc53842a53d0518ad1862c469c5b90b2ca6f5591b6342565750e08d659ccba7a67838ccf2cc1b6699170b1ace7082c4ba99e36c33c4d98a858d991365d5b3941c234c58ab67eafa1a20f40c3724db1715d45d45199e6286cce0b6227ad09ca0db56cfd0d10cd9aaac881226468dd97514a274568c7a262349e8fd067afa728cae69008e127a2c418a678b31862fc04499eac95a29462913234e508d06288d33c56c45897294e50f40b133c7e8d3394450fd15a4f43846091a5481752b45896733c6186d97e728fd204234ac8a2dc861963060a16c597f00d65699e304204c359c870c316e5f85b58f1fa16e30c60a169e82ce5b4c35ad1337433c0b72949913a729711221865486196203e86b33c51833c3796219e8586e86f30cd30dd2dce513d1462dc4f99b1865495a27a0d43e8b34940dd564b68b7704b89aa0ad2b2294cf0cf2dc6a8db34442c678a31863ace164469)
)
)
)
)
)
(br 175
(k 7 15 0x33a33a192699b3186928e51913121362ba508cf62c2dd0d0729752c438caeaca2ba32c5d4a130db3199446346d58d30ad1c12ba394c36cc34c64a2637e44d596742c65745c9b644c5298916342c648ae8a10865d4c361d690bd85289f16e33cd1494ba9991521895950d30433261cea84b9b35a58b1ca6e816e868c3594eb)
(br 139
(k 7 14 0xdd0549bf374d12ba0a9375890be9860659c630d6714218b0da568c10b2284cd42c7e94a042b16304508a92dc618548e31862fa2857b2da668688b729431236cc114a3350d0668a114a2a4b71b616e2a4c30b72f6589fab2833cad1920ad196344aea1619e38cadaf65b4cd068a16528649faba815a678cb16e374d30cf1627185c8a916e34c16e71da326ca30cf1ba16e2ce1ac6e9695f414ac58dd16e36d6506e8ad2d2858b75646930ce5)
(br 199
(k 8 17 0xb31a62fc584c099e14a15cb6b6a1822b4728d314a3f5750669662fc688529821ba6446cc688dd2b65982957d2d234cc133d650a516d0ba92821db31b372c4baca1bac491a35e6e4be835860b6a053966284550d66785995a698244679a626d890ce98b366728a15ec6d44b84d9ca7e8624d321cb1064ce19b63b99714e06334c136699b674cd18a31c6c58870a51a236a304c49a62a4b6a264f8d98d316912e65d631420ddb66366b196610a6bc3b88734c65ce496328ccf18932630466a265b830410a6690d33c6e8cb6d45b4869d11fa4b88689f162568b73240dd1ca6999e12e0ddd30971a91122fa6bda717d2ea5a4cb59c396dc9c90a73058b054a4a396b2942b18538ba8cb13236d636cc2b6518b4b166bcce9b326d0b)
(k 9 19 0xb799a394316c99b35f45945bd7d1425b8be8c1067b262cce51752858917d10a5d4b29895b46ccc3989166684fd017d8b2f6ce86e96961c664d898235283436cd302dc54942c58cb30c3266a58b58dcb0c98cc99358dcb0b1c1627c18b5ed8d3226741b17056364cb6bae348618470c9bae27c8f32d7d0729c612e29d670d3192478dd0644569ca35ebabae3486dcbaace15c2388f32c0d32a45299239625c6e9820db284b70cb0cf1ba5088f30d656cc38c38c6906b1863c65691e38e26c619b3352ceb7e33261c1861f4cd1a2372644e533c574b39ba30230ecc8d1304334e08234ad344326679b1302728cb1cb08e32c2c9babeb4e0358b72b41a6568b706b1a459ccb174b09ca09d344648678db18672a4a0d319a688ad8cd14a2e4e55d5a102845b99a294284dd2a4374d12ba316584274674cd56c15a6888d0a9334cf1610b26eafaca8604bfa4a2b44295d1a2056835664cd02aa4a6894a2ca18b33d910594bd8d2678cb5f4e51b31860d11b31a2c59814940aeae8d1214cd0618b7162928d129429464c699631366cc4796230c659cab483446939216414a394ad186b38a137414a6bcbe8569a292868aca374c156418b28c2c4688b91967182b4cf34c32c5c8bd9b333cc33940c162c618d60d230c591a1284dd6250b)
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
(br 117
(br 112
(k 9 21 0x1652dc2dcafa1a3145f45640eab12bcb222b2b1a1a3dd652ba3145aa760a3434ac95d05850d2baaca76728b295d18a395530574435654ecb753c5647b8c916a32c67467573186c88435592faec84294f6c5350ce8158af32236c6194232cd89ba196574389ca315450aca8a19e2f421ab985ba8aacaee16e51433c7bae6c885a8c566c0bd5657730c18abe8154aeaca5b4b98628c317a3dc5fb369a98f36c37aac864db35b4ae94518a2e661cae94536d5303a2b296d4d4b19b6a78678f72ba36d3f4943746d959046a4a0bb9655b44eb22724852b23925655d514322574aca4a6c5530594db5154f46c05cd7d142518851b4ae98a3761945097a28a2dcb29ba01dcdb494bd11a5142dc5e8bf374f702e6ce96d2f45a97d4943755d0b50659ba2d4a15149a816ebb9534948f564153594b71b689a721872ca5b4dc9c16743dc6456f2c63142d41d4a113962c62963594dd0c698b594e50b0b1a5b433230cc88c55b5454952f)
(br 100
(br 146
(k 8 19 0x2da428971522d452812a2a4a316658c6b126047a7a4997d574b78c58b505c8cb1f4c58a317e9a8c533d7706f4d5a7a5484f457142b795d18a618be82cd6513a1752b25f53d1732745e98b66d3509e98b186cd89f2cab68d31a7314db16307d33d8f1652ea574e085098b18b2d4644bd182b68b997717a6f4332c3aca17a12a6f4970bd5bd750c3326326d98c15b4274ccaba9a8574b7aea5b4b298aa98d18b795209364cb18c35ec15e2cc6191e5d4c585bd8b2745d42cc972f56d4bc234618b8a5e1a34bcb70bea5e5d4c513d18a574d31d3171179316a997d26c4bca9a0d3c22eab995d186628bc9a933a3148d062db9664664d12e25aadaa284bc4f5a31b6499731c63362cc5b4e31915cdb70b6a5ee48cd97716e3155d4fc2b61af4d4b68c524c6996336d4f)
(k 9 19 0xb22cc4c4c8ad2429811f70989a6004b6b02173262b6ade2be15f2da4296e4baea322654af8658658b732e69898ada5ecafaea16e236598af3165d4594da8b7196b695f58410a34cb305bd7b2be278852545e9825a89d0594590da5489d02a5611963044d9955ecb52ea2eaaf94a0af316bd89d8db0c0952de842baa2c275cac8ea98130e6653d18115e9faf631e4ec35e1ec498af30e978c35ec6d042a6227eceabeb286453b0aca76bd8c09614f59503694f5957d09e9590c99b73526f4c090ae282fc3458b2144093f584ceaca53d6d3742dcd49593022ee36ca995f5d45b465d3b2b236ca984f57b594af9baae818f6dc146cb9614eca9a5eb298a17d0d5a62b896f4bc4bc609b625e32cc312f0d4baa664dd13a12f2a44bcd15f45f5710978daba95d31432e61c12f26d975c4ac9ba1713749d73c2de0d6332fb9312a52f0c58c32a6e28978592bace96e2e26a44bc61b3a62833234462b3a978ae9ee46809b25c51931186978b76749d0b99a13725496f2e2609755b432cd3038854cc590a4c56d7142dacc9a11995f4ac9829e86747d16625e25ebe9752e26294a2262e2b689d0db96f5d4608a94f4b55144f462d5305b8cf09524c4f15e0e0a7ac09b12e64298209f2a64d8a9854cf71264c8398972de1d5752cc5ccbf13d2b25d4599825e83362cd7503d3053d0b30cf28c4ecbf2be5e85e9770fa4e99606b18627cc117a52861862d772e62e639aae9bd1bd5b55304a885574b11865b8db31535)
)
(br 109
(br 110
(k 9 21 0xbd1663042a4c588d86896630413228c609664d8a9b1e58d6521a5742a85f858d654bd950a315e2cc4d9cac4854846d3d1325f8c11c46181ac178c79d510a4347518d3fa63d6f0aeb2862d2f33a434e503dcb794a594729660a93949d4f42ca428e557478cb984294504d873594bd3dc2b8c365c0812cc578a91827b8c36ccb717331e61cb89dd0ba06b66c61afa3364c44e48d8b717e435b304a90d17e27acb8c2514358752b6598d994532ec785ba03302b1aca2a64f428a214a116f0d64a8a99450ea4c96eca82fca9a7a5144c82b96e729a627a4e44342048693f214b30c5a724fd8f14f27a27a46c5b8996056309c8a93045f9711530c9b322fcb895d2c62cc9b1522e20d4b71864c82ca5998b21461902a281025499d15b2645090acaada0c116e15d3914554ca79310ae99528a3485b91b14661b921390ba434870ee2ddbb0cb8bf0cbade5996359465cb6a8a9798a15357444c9e97f32e58d650b73955f)
(k 9 20 0x17d0fa057afa68a6a2dc2bc6dc549824e857ca51391722bc69a4a5a45949d95f01949b2e60a45cb025bcdca6a2be4f4b08a14e45a49d9b924a5b4da97526a42866d3d3721396e4a126a4a89d3050d0a907b8571829d8754a11632deb482a4d8939754650605635a45990a9eaca30e604b4aba1891a61ecaf82445bc5992e1cca12d2214b71829eaea2c64bc24ca789e89e92e46d6525e54c61ada0fa392644a11062fcbc9af2a42cacd98f13d166a98c332e53cd349405e5189d1652dc4e4c10588d11bb1a258d7d4349887a0be9654950d0fa08713a4d877304988ca9a97a18f4e4b28b1a5e53ca982656d04bae23445cca309309765c679521522dc51aba25e30c9d0ea952574d49b181c2744c8c11b12e232e32952ee8b78cd965162ae9a61a7186348bca5e124588549822642c42ba9ee081dc4ca5e30d6d5f44bc618b2aba0d25e49d2e65085e4ad9a15b4272674528b11b5c10a96644ab72a2806908ac4afa1e45080f4ee95f5f4ae8a12c4a9a722fa1a668d5d2c254d3b15d27266dbb2ea8683497118659454c5950d0fa5b93913a14f0b72ea30434b122de33dbf69c9d8588ca89b18228c6966c4ecc32cabe8be94f18666dbb0690b1312be8a2152067136bea7232a6a6285495329e4fca289532e2e45f4dc95327e53cc52be0b364cd197309b1666255318618a26c5f8ae04f5914d5532fa4ec6b01e85328a1e49b17e6796e0c58b32f433cdc9693142e69a98617e3db3618a2ba9aaa69282dcb90e21862cc5c832952c482cc9893f594b097528a6295f4bce5)
)
(br 94
(k 9 18 0x5ec4097d12658cdd24a2d47289e8b297d2ba28c4c925394a918b32214658d3d1ca494d30932de294929753142cc608d319615f32d311253153509893f2fa5b9391823c61945885e49f8aa7b8bf0b75656504e4285d1154312989af2b6304b50c158d654f4644da8f72a64c45b4ac8c14f416e2c451b22234b49590d117e1f462d634f5652142dc58d8b33a0852dc2d4a92728683093916a5094a0a51460aa05421cb52dc18234cb51365a4854f57506755f74432c652d2214ddaba31458ccb98b163644ac89daba54cba8e897b1a62364d81394e2c665a7a7282b2dd93d5b42725090d34c5f4bcaee63c64434d3d54c1812856d4bc62863cbb99b02f0ee49b4658cb98c54fd250bf0bf1466758f11a58c2a4528890659ee17d33a234531825c4a317ec7827cd312628dbb0c8b1e57cbb8bf17717eb990e2e627a5b45b57d32c2fa9e8b52ea60ac686826cf710e28c26c659af27a5d4c107b8a314e46b3a0b5645711f40a30b6c897327a6589e88d305310b12e6194c54d4cf)
(br 91
(k 8 20 0xa315e4a84d0ea3941ca9e96d16d5149d13d16d5143a8598752c6b29426e8196b79812c20278dd0f2388b35bce54f49c897a8a5281ac3ca7a234ae952126514a993b06b28a4ecbf14e5883c81e94a27a5649d2ba23535015d6f12665809ab78d62fc9c9ba5a89a95311a2d52502b8bf32c1897217128a6e9820b3374be94524a5b4ba98a07714e18c5096a21a428a9053a1a5285498b2f24c45884ecb111a2959d09e93b11a2d4349a628cbf13d262a292f0fa27a5cc4999619328a28cce94a4d9ca0bf1ee2950d2e42e60f2a995d4d42fa3e88551439428a72afa5b52f314cf)
(k 9 19 0x17d4d4468294a94bca989a82be528b35bc4a8b91a60712fa8d8cb1460e2329529e80695bd910c29a8be9792c2264a92745f55d0a2a5e1529295d26a469ca12e13532d6f05998b4f4a92d44d438c4f96f10e32cb51521964e9820ac89310258d650a3294729452342b222c9923610e27cc12c6699ba1355f4ae8cb26216f366a28be9ca5b44eccb09516f394dd4bcc502bd8b1729a82e4a92ea26c7d14211a0f70ee1b56d2fa1f53508d1af13e2be98a6a9e8468a91350b19590e29e86088d3669a9451b327ade8c78711f48562cbc9a25a856c468af2d45f8578bf1772ca0a3294af4d4a985fa7e92857c3dca929431e17ebba6a2a4b532c6e420c4d8a91251265091a26a5284696a17d234b48b189314a2156518d0d12353517d11a584b54f42a45f414a4d5393022a4f72345a8a728c1b92153524a2d42589a94a0b514a214870d3aeeb1a7a5f89a8b55d4c10cb2a613d1692722fca56d463cb8977494625352ea60972868988bd8d331e514bf09e9525bcb51452ea4d4ae82b8af01a4712c6594a916a6250d1651652d4619894c53d2b26585484888d1322d53549419627a5ecbf2a432d5f4bce50b697315310a6095d1969a8b787d0d25b54500c630d7d2a432ebeae229468a8a16128abe9ca9798a6785bd3512a21c12e2b24d48562cbc8af98f4c45083225bc9c83d4d42d4a91366584ec9c9352fc4d89c8a913b2344289a9892d53d010a9ab025bc6996aba9828699e2e42e66595d18654ca2822c2e8a533d2f2266284795f18a4c427a63d3118a67828cafa7a5d4a285ec9895257ccf0933152f394b1)
)
)
)
)
)
(br 123
(br 113
(k 9 20 0x279aa6045494a5145dd3904e4bf16a324c99aa6e85b4c898b0ee6aa7e5a42ea3265a8dd0873056d19314a33660a6a5141a6624bca725b42ce62cbf96d64c2d5772ba9a9aaa986e8c915e2da1c4e88872f29c83165f8b519252a6a15d724a2a7e5a426a514a51ba5a55338416537286982574a28b9024c575314d4ad17d2e2604ba982514c902ea9aa1a6085d485196302609925a8654ba97b1829e94f1624e4cd0b6953214a29ba09f4f4204262589822b2569394d4a50b298d16a2b42d56d4d43fe2b4c9112374b4aba3343046e97914a9c9aa1f52fa355350ad2945a8cd0ad1523345a9ba5a4e145c5749882722724fdb537565262574ba94524a4356d0196304a9594ca9bac48d50af03a889165204af1650814f4b31620f228458aa639a374beaba31eb494f0c7aca3164fa7e2ea9899a24427c374af35463c3b88f1811523345896627a5acaf304fd00d632afa0fd2c6c4931284c11920b69462bd932ba6aa6a0b127e668c9384db)
(br 112
(k 8 16 0x1e32d2478a296962c9f1ba58c3549c96945cb98c88890bf294174dd0bd26a4944194215d5949a9251f415d354a2a7ebc96e136374508bf2bc59cce8724d55741aae492f33a9286e4be8fe2842b46ab3a9a84d46e88b16a50a8a6781f4ceaca58417a9ca4a17a32535026cfd58c498a30dc9912ba4d99a344649454fc15eb28955a419133468a4a67835e5b8cd2ce32457aca6542ba5189d192a29ba6d8574ac8b6b229a83555d162a2804513e2c4a14d4ad19a15d2fcd533c5141993555d3025f5bb13b28ac796305b8b5514a10b6a8a1c45158f2c6b39ba2f223d6934c14627469ad21654ec1f4ca8c585758b4ed6529e5b84e5652fcdd0b75b513)
(br 106
(k 9 17 0x21a488a52dc3b82f4571a11065d4b724c3745286789d1123745dd452621069f96eb982b8b71a2b184e82f45ab265749317158d3516d26a5d41ac47a8a5740952e44349f2344ec4345e90a5a8c9304326334b516e2c48686695d2725149f1170912f4a28b713e5699e2e21962dc43aba05f93e6cd6b1455dc29cbbb1e21d390ad27221c49a9e2ba2c2594c495d4353b37437436a23d8b192ae9795a411a9a82b5352ee21c37474c33a6aae858ca7196c9a2e3343123c6b2a2e10a32cb28bf66c49a9e0dd5749a8cd33c32a32a5e5691ba3255d0324b7a1a575a7594644324b799d594324ce987575354ed3134c1265784c41e49113a588a295e6586e93927e21c32cc98dd58c3755309513e0d210e27cdd3045b49120cb704e989262658bd15e3053506e86f11e5b8931312c44f9a66d827c2dcbb99543427d5d4e43161ac6096e295450c9069ab25844c45baca2de4e48d43434cb48930dd3a67b462cbc9895a45796e61c13a5b9870f6b5aba0699912dcdd5153b16d54d13041aca62414e9f94f5b4308688ad065a6236c2e2ce9b52ca2dca517133c8517115e0ad29410a64a62658b71cd351872d24c44ed973120ad3253557464c9a81ac418a7574b700f6da95d3445396e4284287d13e2f4730a79455b49a97e46810e6eaca634b681853118233d3524a0ebb2668c5ddd30ce988b9856ad221ccf13b26221c4c9baae9a619e32217a304cf01bd8b574439ba698b694532e2ee929612dc304c88c89cd5dc316a288733d354e4a3)
(br 109
(br 154
(k 8 15 0x17d434328d364c2c65089d04e41dc43b26c48baaba509665e83b65489f1172bcb30b12ba2bccb324146152b18d30c098916211e54ac60d66244193a4d84186f32c59afa12658ca9824c735931994f5652da35ebab121261ec378af0c0aeac48598d32c616630eb1b26b284e50d13a22b963463aee59891c16bd6b28413e358b3196649821896bc588990c90ee16326c648d10c92cc508b11542cc64aba2c60b1284b36242dc60aa65e85f4650658af10a869a23241945097a624a533c10d37233d810dc96634d6f284304c92ba2a531)
(br 196
(k 8 17 0x851fa08528c63c599612a47e9ba1425a42a83043a89f9fd5b4ce93d284be86987a5e81fa5e942528528528a7852a7a5083d1d5214c12d24c50d0528850a4d10bd18214f27ad793f214a98409390e64341322f4730a91323445e93f2048690a598c984e49b28c64d5313d1822a5b309e9a628ca9b161b33269e95ec78124c11a62a56304090a1963fa59963102548598a32bca53756507e82ba102548491323448516530252a7a1529f96615e16d14a9e93f32c4fc9d96e4e8b290d58cdd1622e5950182509692f4528fd4f575)
(br 126
(k 9 22 0x173059c81594a904f4dd08f10a598ae9422a44ecb495e4a8b113132a4e44bcb39730a958437595102284b49c54f43265fccaa7253cb9afa528b89990f63745c53f1931ba1622f25bac60dd2d29e966e5843479059ae2664869ba194578528752a458b6a057326435692fa3755d594142598cd98f5a40f25a42ca40942598509912d25ccae962322254162b19961a4b74fc15e4982ba50aca644b32e69c89fa9e9281312cca10a15a432a7aba99a1522949d1220470a15944489519a27cdd00e6429326e8654b288719a4f942598449312c4d30a7a4a0dd4356519329e2c69d8664d4aca9e97d0a512ada9732622d254d753342d2594a98dd4f4a781146b2e29db0209daca514d33265cca9ade13b5f4594a11ba549822a623c5144995e34c16354c3aa57443b4eb290a5cc3057515e3821cc3597315e5282cacdae263c978c14fc1a6aea8a5985989d0aa294608af2e6659920648c14ec9c85e5634fc304648d33225f4b49532cd6512a15d64c574b98b34fca7a4a5d4bd)
(k 8 17 0xb186e8cd14635ec9aca326ae86e5810b35bcbe85e8419a3334595932de978b18cd2dec78142b2b264fa7a0dd12f20ca30b158d3b16b53c2ba174dd5141ba5749ca7a0b3899166325b53745e90d10d4c565065c64d8b4bc869395cc5a55d4942a6795a12d24c57504e8d11922de608b7375455b40c915e32cdd194594b98ce9b532a7256d2140caaca65b2e3355d1971d432c5b93a13f63c6e95d2da5e836ab295d3749502cc418cb374608cd5942ca27d3d29ebe9712940f2da8812e65f4bc97113d574a782e29f99b5ccde95d5b5252a413e6e9310868a12ba2cc359ba33c32e5bcc0a7a16626db51ba1acc10b3b6ab694f04a9822c4648588952da2dccd4c4182255930bd33c36ab69ba9caca0cd13e19a19a2149f2a660a7aba84a8690428955944f96e27260a8a21a27c5882f44f9425f4c11c16843345c8bd2fa678574bd4f4a7945494d3)
)
)
)
(k 9 19 0x1a222c258931821af21c4e4a2966e3812cc491a16d28a79414966435530a528a97b6613e28a3487304c4ac92f204850dc9592144aaca2946cca9a8a59860942c596319335e6ed4f09c96d126669451453044c9362bc624b289b29e2ca53caf32c37a408c7953604c49611772a61662bc62cad66c5fcb998127632daf5742a4b098913f5756d0a31a231234cb798b27e54d0d0c9b1e34c4195310e2b8d98991b14bc659020a32ba2bccb1956504f4a917c5782622f93d10e5494605f4b2a7a54c86902549660ac97d204ad1326996a15226c0fe9f82dc568360851965489654c812cc30242862ca9aca5497d0574e4262979812729e9465282ccd305b9972da599e75740ae98f0da4c5c12b45b9a6b7a8a6785491702cdd53ca7f42153d2c653c32c868518d315215c8533d8911713d10e58ca90b35bc811e75756516d2fa17360454a7a0d88992a442902b296a5e85b81772cd5d3029eaf619b2c29eada19ea982ba4089927e2bcb32e24ecfd0b18c12da4c8af0cd27e1e32142053d4bc2345b8a927e6785b4d995d62d532cc2044c4408c995e334b744c0ea5b8af1b50cf64c989815b4ae946b28594b71652babd92a17125e548ad057a7627e599fa52854ce4ada3f42cd6f514c9)
)
)
)
)
(br 113
(br 169
(br 180
(k 0 0 0x0)
(br 154
(k 8 17 0x10d1ca9281e9aa1426090e3127dcae8a162c6182fe9cb66624ba8c597f5740c325d752ba2a5c909c8a9634aea8a1595fc59d89063d8b19e59c972feba982d7811a645672b4618a107e895272574d514a2b4548c89ca344604ae91a284b31593121863546dada5d4c168427a31a3947eaca0e559d810b2ace645890568fd59cd7ad635eae85699b5b48716b36a2dac4832460b025acbfb72392644b6bae322e699509f16625daf62c34e9e9452ca6bce696d58d931f52ba061b1a574429b556425caeaeac58ed9635fc24ab69af27a3f410e294c91aa1af1a62f97f1466795a3823265a8724c91aa394cf08f28c970c690d565b506aaeac48c36444f43226050d2ba30d7557d77)
(k 9 17 0x1771771ba4392e146114428644853442cce08d15dd6d030d752ce36c973f415a519c20a54946e86e8c10c13f5671621fa30cdb2265485a8c682e2214d528d6d42c708d315216636c699fae481b64b99117130e644dd42c644c59cd0c69bd42d592b437a6345495a7086a8c11c21826d9fa3228346d9b55b5931c902858b3366997f216ac987226ae8724d999e1ba608a516236c322728850549ba68849967142648b90604bab164f8a13342cc2345099133cb50a70cf0972d4528dd1b6d79828584782f8a72ce678669ba19221c2d4cf304d30b5342334514668b514519a2d4625776e42d4c317737a64c514dd0b333c61b2256ada10d5d4d0abe0c91a2c896106e48562c62cd7b22ba95d0b1b5eb2864d653425dcc8866b5e3057f0b2b26304bbb0e0cd684705930668c33b6bb8334ad685b902a4b3316648db1861922c66199ac8ada09f324564cf1266982fee495d62d5f4943264f8c105a9652846ecb18b32942c6238d591e4998634c0a9081284cd2cc2cce51621ba609b67ea7a16a32267835e4f42fb161ba4397733c28a59d792c2594ae8bbab26a9a636c5dc6345aaf22feac8645614f4334688609252d46aaca1796449ea8a27aaea1630c16527ca52ee0972cc2ccb53542ccd31ba0435dc6e986087334374ed9862c4db3f418d2d5251fa574382575452ca6e9c227a5e4ae96557d39)
)
)
(br 154
(br 152
(k 8 17 0x2be45c51aea9e817e28c5ab227b4b3ada2cea288b86d12e1622d49e8a3604d8aea1755acbb95f574ad13d09e9622b5170c585892e27a429162be5699e04f4f4568a930cc11890b1594b899b37257c2d4c0aea0ba9625dcb696a28c4f4ce96d2ea6082eec0aea5699286819ec493d2e2609b60a30af9529e8735751526244095a574468b133c574574ad30c6d9ca3c22d4ba9b93220b1b021caaea7a10ec8aee57c604ae975162372609b67e8b68c916d1fac896706d85190eb69671911b651428c6dadae4819e8687d15a5b45196a3257525c22e518ceaee28a594b10dc92e194304c936d930c9574d5)
(br 187
(k 9 20 0x366c695d2c6d785aa1a2ba6d4734dab1a6858b1f319266cc5b3a0e6b1a5750b22e38464a9e18f42c304c30c312e5a90d5b439ac69a1376324634cc90d5b4434c59f72bace8ce9cd19d366c695d2c6bf98157c1f49c85999d5b47e85f8b11c2324c08355b33021b73aa32581272834c9b3a10a64d4539aac82fcca9660709524e4bf33d6d2b415a2da28cb89aa8b876ca79af3166aa160a91ca62c5b0b110ec98a333c06a946e4ada6492e2e2494d498106589724aac9714340dbb3ac0ab25697d1d32d67eb6a0b13443556d2e2c484e41665f95216a4b8e61395b43f5711ca6044aaf62f63955930d91066cb515a16a25c5986742cc11ca0a9304728af34c10b28c438b30b52bca512e6895f13e17d16a654ae9992da604ad04b95d42c4fa4a21645c3b8bf16a25cc1324125644c49992da594a90674e51823257b17f58d810579663955d30c1f533a624ccafa366b695212e2ca5f59d64c21a62cceafae4825c599cac08ce9823b658c674395812b2568754bf9a12a468982d78325810c1594604ea8b6b92c890a1522b44b97f57c32472aba67a7a322564d08c8b12316324c88e48d117d33c508869920af142c597f2da5ab563225fcce8344c319227c8bb160a11265ab463988594658c970c88d9a165698918658cbfb021421a2354b68973247297d57575)
(br 201
(k 9 20 0x14e62c8b9a60e515e3c82bdb922e28c8d1712b25a8c58b11464f9aa0a716a6a8ad12631628c9f1cd21cc90b88548e50cb2d45388715e859a22e4708ce99119d564a29892e26a8658d50b1a16568b5324a50674bea161ca5694a0ad6445a9aa3848909e9673942fa0e28595a294c90cb344216b29710b8a16d7859cf18af2cd9b1892dae48b8ab26a92e1666cc4386a8b12da5789f63c2d4338a2b7231a4945a8ad2daac82d433a1616a21cc94f4c10674ae9715fcb68bd9652e262d9119d37e2fa60a7a2da5156742c4f45196715e5c5e312602c4a71662fa4bbae6ec10a599af1424383b8972c66bd6742db306bd672b2b18859b31463058b0a121da7165057963342bfab25b46bcd09e359d8f33c16a2bcd117221627ccb14f3162d4549921461dc59ccb15e608db833ad7ba263caf057ace65cd7b165b4cf2fa0b919633a5c4cf42c62cc96456b0dc8dd8b68af0a2625910976e4b3354708579b91662a4d10e514a5c89e8c594f10e4b95d13d2a4c91891925f43921dca30a12bd6b0ce608518af12e16228c57a1a1522c4e533cdb)
(k 9 22 0xa796a2b423c528af04b9624e4b50cb6e50b1b912e2d425c3f8b514a859921676dc9c9aa2ea564ce8cb05f8cb59cc5a2eb5878dbf12a45c5784393d22e5488b8b527a4b9861651ab5d4b19596e42fc578b90eeb59b60c890a6044b95e30c10230d752ca16a30d6d494159186b696a11a869823c26d46ac869a3316186b38c49592e2e492e6a85acb68b964450a725742cc8688d0578c325c5496a3957d0bd95e71c2bd8b0d30438db1421ec588af4346242a8c32d42c4ad30432ce105795a32ce560435456822cc7ac630cb506d8d542caf0cb020c8596a4590d05894a45c859b62b4c1059cad6ccce9cac08c79c334659db725c6cc126be99558c10a32c4c8fe67412eea98d24a36cc159419d5f4d996b59d450c8a4ab895232217d1aac8ad65145ac8bace2fab2a7213d2a45886196717d14232443ad6568b59aaaeb5e060b12d79452b2316be861ac610d3047292514631e70cd197d2ced789e9911c7316d790adb8b38d99bd2ce366c8aca0db5f5452a42b4de85a8c1434b2a7206891a2e4508c96bd5d764af99e0af33c6584b8a51b615d046912174bd8d62ccad24a679ca0a130c699fa15e0d6db8590b89753f45696628a9c8ac98916d734baaba6a8928d53842ea8589c84e55912a1529e97530cad0858c31671a24695a678db0baa1657c2eadc9b67e818f6e497234d5305a1)
)
)
)
(br 159
(br 133
(k 8 19 0x4b8a90d5334468518669591b6658c13740a79466e9aa305670a912a33c214a51b532c372214688b112619e2a59530256859d9532ccd1822ce0cf30459ccb3356504e4d11ba32c4a8c1564c48c905989f6bce9967594b506e94a0a73345788e1745a860428969674b399672a7a0d59711ab2a5b533436c65865a9e5ad6705283c8d490225ceaaca668ce967394608b90cb1822e47289f5a4394b14f4fd0792b232c6d8cd15930415e2845399a3542ca668c136cfd1b31d32ceb28334d16553d5b41caac96d15905f63c1f75e4c59db564294c7b22bb96739231e64cd09c12eeb68355c95c49702cc6d92e6a8568b52e2648cb1cc564b690a0ad1823245aaf25c4a9016272af25c55918d59c9eb5e0c10ce3543b8a764d875146ccb28679770578b119ad996b5646d9673546585ddbb0c94f43f46aacec389e96b1a76edc30e18dd8db3558b57d5d)
(k 9 16 0x16d2ba3342725756717912a5c4ae969334388b53f430e6442fc6ab16b69920bb8bbb164f89e9969284f49f196b282ee4f9fa494ae86ccb1aca21ab6895644575593555f05156d2f228aa7b42376334165790cd284af1673762da5158f2f2324575d1312c583555d16916115a5a4b299ac895957ce10e89bf28a4f4c48355b3644af0c4965366c8ac60a9342c88cd0f19c26258b15e2b2fb8a299114532257aceb589e98d2ba21a3426ec6cd8f07724c64a7a1a2ac8335c72b228c28ced97ec8ada2da2722da54b225957b159191126284c5b6632a575c928a70aee05690d322bba4a2ba6a82b4cd2da214ae8c8aca70ad22da23662d5d0b2a1a2b46a8e508da4a5b4b28d5335910b69aa3941ca578cd2f2aeab22c6312e182f6bb98f2c6b28e524a3b8bd96d1892bcb296311a53a7aaf99e31218f2c66eaca574a2925020cbc97131ac8aca2cac783756509f51492ada0c5b1e5acca9631655b4ae9bac49522c616658c9e9875942cc5f8b1962305710334608bf24c1523f99327c304668ce1b332272433bb64b95e58d8f16513e2bc4886dce195d2fce50af334609635acfd059cfd5945ac624b29ba5a55d063cbf3f4aea8a1796fc5ac58b223246bd65494e10b28e49aa2c4af13e58c3661aac59630dc9757cdb)
)
(br 167
(k 7 16 0x59cd50b59aa36cbba1a0fd36c8b90b5f4ae8be9a135e5ac7086095b36c42c6db2292862d7d2e21ba1621aa3f55b1ba8585e55b1ba5c4db64436c8b81963044392e5750b18b45c6bc6bdb72bab286d8858c97257118b32e6bd6b3742f25b56b64d670db44d4514508baca3f4d52ba2ba594c90325653746695d1452d2574fd36d31)
(br 156
(k 9 21 0x578ee0a30ee6e9251c428a594dd18956c78d6d21cbc8594a2ace6441ba4346699516a56d9b05a97d4945f4c8a8a565770dd24a30466acab68174b51825945282cc2e9526eb120a92d45296519b2ee594dd5ec0ba2c4b52ba5945144385d3121a41662d499594dd24a2e44944590d304d3059d452ca6ecdd0cd494e133c5e410d564c8aee698a294a15b5b4ae812a698c1374c890e182385795ac326b39912f27e9aa0cba4a3746a99e684354334dd16a708fd0d5a4a125334b51ba3561b33346e8e094a9e866473644fd0d996d18b5f53d0a56448995262428447979226708494ceb7628423c5f9b30d9a7a239592cd7b5dcc30b58b3226b28b28376cdad630c28454aca6e92521a3556d0d39661a72ccdd2b62ca66c2ca5299a2c57d059acac48ae9a72f2594d515b0bf0c230cdd5acfd17d2ca51419a50ab633c152a2965374e136c5dc868b13a2574b29790be96b1a2a28c5aca16a374c30dd28a434db5b410e6e8c16246a8b28b51125142ee5a95d0dd5943754533c2ee43979354d3021d452ca6e85a8cd354e145c65460819a679a11829e8de8650f22d577564c496b0ca8495d556591584bc89e9591b9166674659a23843e8c58c5a7a196c89792d45dcb099abe819e688e11b60ba66a4a6d4345955b40528817dc305b5186668668cb1a668a7a0fa14a3622bc659a2126608c34f4b559439a654cd2faae8be85f44a96a2a53d1b66454516b2b251436cac8d15b4b28b2aba6a82f25b4be95d5dc5dd5b17714a332beb2266814ab596533456ce104495e25c5489f32c619b614a14aad8698588b094a66aee6253d3f50b1251ba2da564ae82953d2fa33a5f45a98156430c678d5644674dd89f5ed251a9332675655dd5f)
(br 152
(k 8 21 0x15238a724a333c19ef196559d6d22622661815232c99182b69b633261cbc9b92266a8e5016a3749f0dd574d55ac548575672ea678ae992698374bc95d058b36b88c136cba977054ad625c2fc529755dcc33f40d7b1ec08c1162b29770bbb1e19b24c63d9133c23458902bd82b4bb98916a3aab295216a408cd2ba2e460ada19e08d0babb9950cd595b31450ba902728cd684d30578548812ba5685d4b29026699e4f8c08312674cf322c09755eca505785395a0813955d39214e6699e23c4c8db8cd0da2a4c157c3346095d181594ba85697522e5dcb28c15b43025d4b521a594d319b0e2714b28c1382af9920c132a5483357518219a205655b4374729d16240811922a4ad3342f6729655744c8c157cc30c119664450830575316af8b29891822ea66ada6d8205a71ca2ea5a8a51452ba0e56847511a6541ca23897295770e51a12da598c13a218214a0ecba95e62d8f2c657cdb3f53d)
(br 158
(br 109
(k 8 15 0x429bd2ca5f8d115e32cdd1423041862cc5c8ce9671862e4cb39412e549920fa62c598c78650b914a6490a16625c3e9461426599a0669864b89f3744942ca284cd33c338d112a05990e339ba60a1631259c8d861c933160cd19e60b260cd59d5b5945f4b28cb216305452ea31e594f2a4ab682fc17e58d670d66e9522846e4b482b12642caf0b289f374b48a12cc14a1422956515e6e8a930c31eb49a71865882cc5790230e1a4a50dd166194509522c424c5a46e8932bcc596363ccd1630c7ac6339827e8c58cb125125674c595d21a3162c4509fab48679823755f)
(br 97
(k 8 15 0x16a2bc24abb91733433456aba2ba1ba23423c4f88d14266868982bb917037a568c9196668fe604b55b416658c648a15dc142bb8c145c16628577342b695205a859604ae9ba394e8b120dd0dd16a2a49f14e09f334cf0cf33a14a5988d16a344af15d2ee624a12b43945a83492e4784b82bdd31652ea3257b2c6284cd18128a6e8b53041ca335a12d219a2d45494212e3048f32d0b049821c8f08f2fe40aee3046ec858d7989205696cc38a2a4e509715d5d412a08d6cc813352528a32a6e8c115d30272aeed08c08669630ca9612ea668c11ca238605c13464baee04f1622a50b624a53f45ecba8b18c112e0a5675c95dc0f6304cd33c724dd2d219a375ed1c934254819672ad21ca678dd5755f)
(br 133
(k 9 19 0xfd2cc578b515a0872ea59811446a4ab48beab66685785d344658538b515e254549820b51529282d4a715e0344812bc538974948508312a1dc5988728c15e358b30812145095a66816a538a3334dd1720e519ace82b9750c4b6620c605630e55d49711eb38a132c4942bc65ba6284344b5304a5059c3c9962cce51823749902d45794ac995d0eead256cbe85785990a2ce56c11cb31425694a66864cb29750af5a4e394a7e82cc6d44095a21c5199a6e8599a632c9f0b30ba0b310a4099a1652b26696a2945c85a85a952574d10cd1ba2cc25c3445994ac884b8a910a2bc9f09911a5a82ce4b9ca3445d145284ad04b9932d2b38a132c2a46898267811c4b8932b42146795229c2ccd305992608556c678b92b4b5145073214529ba2ee2ee2f8730b912a2cca30f633c058aba254684e299512a294ad62c8527c1f4598a329ccd0950ad33c3f84b91e19a698a716c19ebb8538cf6ccb18ee14a5085a8398b559c5099d32c19a5144a92e29c678b5304c9)
(k 9 16 0x4f8d30d35a414e34d256842d4c11ba31631ebb8c589e0c89ca294b28cb374690438b3395a10cb10a28c2e9c52ca21c599a22ca60878caf0a96ccb1862cce8e532a594a9057b665945f467452b6a594a9067305af5dc0be9267299514abb8da9956259106695e15e34ebb9523059b5ec10a5d4cd05d15e234b518f336358568af1753345a94210a3241612351b0fe6685a9453742d44f88711a569661952eacd8658dd19ab2aceb682d4b29ba3162cce515b3342bcb195a1653747284995a4c8538b314224c569460a933472a4a21a24a434a930419a68c770be2b2324578a112656886982bb9a60970d3334aeb665b424aaeb1658c72419a574775ec304d31c958d771ba33a17762d251cad0abe678344564c134c3c2609915ec3055f1952ea182698ba84996a32c5dca29ba2356d2be64816a584e2952648a70c957ca505999509319b3662cc5095a28c609a60fe15d2fa228868a12a44692620c17c6ed9d27d7b195402584669755b5770bb9bd63cd097d06911b1425a8cd5b47ecd988d5ec26406317c2ab82564d984b132429a60b55ec284d33058b33d17)
)
)
)
(k 9 23 0x6456d0cf1915b4384db3445b50b0859ba4a86d9fa19b3925dcdd1172b425458835427c6d8cf6646d12a2eeb894615a5b46d95e0b52ce568b38a35f45c8db19630c32c619ba7286e86e92a60a160790d6728d7b1666410e1ccc5a16b38bf2264682cc508a504c966728af16232cdb09530442c6bd6504c8a1375c930c191294c35dcfd25c63c6e97105c4dd3365b5db684ad82e50b1a65b57722e37a1263248d96d2e2594659ba304618609fa15a46d5b056c570c321d0b0518e521c6199e18db759c1f4728609fa58859cdd186056967174dd5b46982ccc33f4bf072a2e1926d4b8967162858295772ce304c36ec30c7082da58cb89466786499736a46d670b38ad10e1ac7eafa859ba0fa2b4dea4ae48728fd1820c89d713eb3859ae25b59b0b397132c60a162e2b29ba392ad9b644ca902e2395791baac82357959cc8a160dd1aa5dd91226b6831e305b959cc88bfb365dcfd0dd2f25b42b26498249459c6d9fada838266472a16519170e0afa5b5770c79aa3f466cc8adab38be862cbc9ed31a8599725445c679a20359bd2242e99e2d46e8cb1a672ab244cad64c166e09790dd1cabe8adad62e215b3f57d7245e41bad09991fa0fd7846487d4cd97e594858c90af30cdd61c64d8d5ac384729993525e466c834d4ad67eafab397718b2ee15a39a6a8c90ad374cf22e17715e4947297d62cbca16142324be86bd8b06db36bf97d374e156456c6197d44d5d)
)
)
)
)
)
)
)
(br 112
(br 105
(k 8 16 0x42cac9795a467834485963594dd2fa1590da224593946446e9772ba56c2f2428d51462c66e85b8cf5dcad8cb5940be95a355592c2678db22656ce54341ba1e56512a5741bab29b67e85bc568a9644508b7858c4f88742d6705f8c93f4519b6ad8ac8db0cb59c21621c4f96d2a6595672a42347e8568fd196b3ade0568d56ec30d0b59d5d0594b79862d456ace19d10a1744a96e2b55908536ca13742ba568ae893354322564cd8ad2ce6e859cdd2d4a133d45036ccc8a92845cc508bf2d456a4a0b26a844cb50b2ab244d8f0d112a16ab28d58a719e56cf390e0d52b4a99892cac7ace0ac8b5ace2b55d3540d5574568c32a6b38db515bb0bb97312a11aae8c7adaa282f47e84579cae98931eb29426e88f4e42b414263c930bf31eb7b22153186568c89aa15d1743689b1641632fc6444f962569422a60fe5b8b10bb8b658c6495a3550d33d35)
(br 103
(k 9 20 0x2be06dc3b2a4688de963204a32be36c8d8628db316b9ada0c5053a5ec99462be6446eac6b28ca86298d594e5049abe3145782da494cab16314579b70b694ec9a5e2da565c92b651a1a16728cd195f0b38d572573574354548e51595f42c43a2244b70e232cdb0d1b163fabc96906eb12335912b251821a979911ba4286450d1cac48e19aab189306eab2644c359428c498729b630cb28d50cb1b3186728618a32f26aab2aea760ac8c34bc6a8334db6cd651591aa7255d54c0c312628df537231e5b4a98be8be8d56f4c3196b385085189f0fa568d5030ca1204cd0e494622c498c32d5590578a93341bd284a3314db4945f46a8a90a307e6243145a986312c7aca6ea721420c89522bca118a2c4ad19116a6a88682b4c32c6b395916210630c5695e658c781c46498f64caf10e1915653b18624a6d4c89733a218ab285a9865dc531bd2fa5cc28577177342c88fe5182ca528fa5b4ae8196b397f28cc50a30aa869b69a85186d86581bc57214a33745f5250513540ca5f40e95a574e502da6e90a518c32d42fc578a3162116336ae93925e36cc8871446d654bc32cdb2ce1b6154932a42b4428a92bcdd0250ba5648d0635912ce11ab695d2a457a4a26a20ca505d14a3322da549ba2da9a96a508be8bf97d5745cc32cbc8b130c5fcc59793265cc27cbca7215a574b990a5196f08516d4d46896a1960ad5f55d39567028da12f2b69952ca3952f31545)
(br 97
(k 6 11 0x15d17a33428c928bd19a508518fd0c532c2bc28d6717e1fa2fcdb2de2d5450cd2ca28c578628ad145274688bd1aa594cb4e4dd1790c515e6e8e50dd3f569)
(br 133
(k 7 13 0x62a4a3f42945182944e8a326cbd1623447284fcb48a52a65198a4786493918a1ba518b48dd54c9f0928fd12528a3f457ca72a42dad08c53356308f38e0a775cb3b665dc145644a315d2f2668a29b359da10bd1ca6282c53f36d932e618a28a3153b27ccb09f945142344274628a53222b466996c985084955b0a5196a28932d26d8c55ccaf)
(br 95
(k 7 12 0xb48648930fd2dab1913051a4a1faa293514a508928e528a2c6514ae9734fd791b32c65aca789313eb3b422e628c15d2f13944db70a28e51ba4348b9355ccaf1452ba25eb48499634fc5b47e87e88116d1795149cae65755b14531628ab195d2ca6e9132a44fc4bc294a2942ad8932bcdb)
(k 9 20 0x14a1251caad93f097aca395690de5e8d118a13f126548a513a144c90c88cd2944488b8c4b2259c2c559040989294b488927e6db2628a2941fa6d8b299a5653b037a7e2956b1915dc5949d93557c1523353f28a97ac621a3951332c2b62a4898de2243148992645c5f4c4893059452a8aa78be9452ba9d89d92f58d5b13b5a40791922b86764c52a7e224db28c1baa98a322621a25e4e4ad9690a34fccd2c44946e8294c92d24fc4ecad8cd0954e4dd0dd2d2a99466285e44e99a0866d85ac9d89d906668b496219a26c574a793b2a4db13f1ba62b262dee180ee6d98a1ba5a4d599b59ce18ada2e5e426ad09790bc97d6ec9798a9d8b39791f94ec5f02f5a123cbc8c55dca303356518a3553b15d4e51332c9f0648dd2725489f9ca1653124fc9a97a5184e49a97a6885185949b4fca999a14644c9f05943f89b374a28c494a5a458c4d9894fc9a94627e7298a4384ecb299a39428c66967374574b2ad24fc4fcc509d99a44c9f12513b17a394c54bc334494b2892a5e5b56312f5cc898b9a724d55f29c09d93e45d5b19122e15c43462a7627e29416561cb49026252f2d60f228415d5d312ad813887316d59b6518a764c21a5b4a29394bc27225e6acafa7e294b48fe0a5374514b695f4fc9ab2e2ba5b44bd3928a5f55b3126dae611e4345a43797a3246e926578b50a527e5a413a6fc6a9caac86e96511220cb186e98f1a118ab19734fc9c99a1ba5bc29c514594b6abe315634fc5153b1774e52f0a50ae9654ec9c99a89831441a7251458c508b292f163146314c9a8a6eb2e5a40a919ab18331fc298b99469f8c48fd25e316a28b188f4fc594b690d5a5ab03888720c50897ad23761c4c789d3756f36cb7)
)
)
)
)
)
(br 114
(br 109
(br 154
(k 7 14 0x830f4674512ce15259c7915e658b90b917312e5746756f1522ba14a9eb265957d39a2b25d45484b86ab72196294d48f2c9b2204db225b8fb92e1496618a2c42f43e8c52dc07a5e99616217a2945887a0b3326859891a9316b2afa0da574588f2ce8598bf18a14a31459996d98644ae95229458a8a678294d8aea02e4871962cd6f0fd1626746c53d605750db9faa286a93d595911456e531)
(br 159
(k 8 16 0x2b239ab29252ba3c832ccb90b594ac961312c8820c9710e2bc5b9ba0b630e624d398b6ac3125fc678c521ccba3606a84391eb29252ba3c821c8515e1962dc9d375932cc2f211cb713b3ee4b86c48715e0490f226c57aca0cf3755d5fc624594ae9fa2ca62ace2ba595792cdc31c73162bc78c628ae96515e8582cd652f25758964ca30dcb025a45a4322988b318a6e9ed0bcad2604cd1974f56515f2ca6258d0dd18a624c6b2a3267e857d692c2928bc9915156312f2be2be9e94516757573)
(br 167
(k 6 11 0xbcb1231434cdd96e3547e8be8bc9ed22612e5959156c59c629ba1935f4bcad6a2803d1222c5891aac8aca3f4ae8cd96b51531)
(br 162
(k 8 16 0x15e8582cccb3f42cc24c63d312fa294166be9ba56c5e4b997d64cfd0b316230c6782757d3750b13612a1fa488990992742fa4c9ba6292e13230e6e4c89ba3229e8fd0196265b33826f5b13226e85fd630c36dda10a356c396c58b333a244628973225cd935f431a4c45d1311664e84b9911914c4599fabc9522f24ec62c62cc334613613130c2b5cc3b93b2261364ec89b26cb86a9a616e31471c9b19338e2e6c58d30699ba23cc365c3ba1606ea1634d9d06993206298666ccb0c31a6349fabe98d2f22b26ab82b785989719e0fd342564692cabe93107eb0e5f4449591022b2664d4831611594993755d)
(k 9 21 0xcb8cb979166315652b22b25a46186e84c8dd65cb4aca5b825d932d2c48ac8ae86695d5a4d331257cd515d2fa30cbf9613f42e4216ce96719a2e43d0a23f405b8c325c8132c4485b830ce6815674b39965e859d0b14a2dc21a674859962dc6993666814658c970ca2948f2c43f45892a16e3f4b184a9a65f823caf91264434d671960f666d0d2e5691690bf5f411e2bc5fb3a2c6b390d32c2c65f8650bf34cfd56c09762cbd0d62c4214244973661bcb196e14a2a4b390d32c1366997e6784ecb19621ec618c485295b19ebe99342c19a5f4b134c7e82e45e8b16245ccc9a160cd2c45e9a626c10a589fab49661892dc13ac497e3f48985496318609d20c699fa16130c678fd17e2a457996b38b190b27634c30c63d632dc2c65fa363581a49d0d30d319e1a4578cb1244e932599ba9e86042cc2cd5b65c5f4b1b1257d652b218a57d691650af1aaad9fa08f2ca3423264eb12ad8c499e2cc2bc27459b1237ab09ba197276c99a30dd166518be9915cc5785986b30cb196e16e2bc2ce6756932c678953260de25c578c32cc17a2cd8b1866ea161635a46eabe15e302b189d858b022a4c33f53d4bc1265bc6a8ce98d1ba316b4a5eb28b48dd22628c659651bf12656cd5574236418bf0b1172c09930cb96e66c2c4fd0d596332d5f25c6747eaba15f1246983533431234cbf0af32c4e8cd1652a4174b90f45d4af9890fd05292233a6f49d172c499b1a62ba6755f5a457de10cb93b091162c48d32be2e56919adc8a21fa328b285bcc6ad25e89513a334ae86d5891bd02eb62c0aca574a93753d4c46bcac897959594584c5aba0db8b7b26598a216e2cc9799e1942dc5189b18613a0cf1244e932598858cf59cdd4f553)
)
)
)
)
(br 105
(k 9 21 0x518851aa8684998a224434dd0868cb2dcb357442c2ca29ccf17e2cc6187855d35456b16366674574b35e40c588d6e4be95a2d4518568b116a6a8ceac267a1aac82cc619aa89821cb4ace1e75a4b10ad1961723f4568c794e588ac97d17a2bc479663750b0af0f690a12a668b90853162f48f2ccb715d0b71466685389b17e59c568858248fe5985485d16a2cc26c298af2b50d6cc0568575a415c792142b48d87a5897d0b72ca28c4d99a05d0f4a90591664c8be97ace82ee869671265691b166ad99e04c91e2bc268bd2b459c59d5d2de1261d4cd3742ca24a2b45e90b2255d2deb4835859236679869e82b624ce69aaae86a8cb342205130c49776ccb28cb02b57711b312594816cc5199e32e0a732eb28ad57cc4879d6515e8b9772dc3741752b451aee678b768418124cd088a2dc3023349315eb284784790e58cbd30d3d4c416745d651775743748695915b44d3b53c2b45e88f05496f2ba8596330c2d4d51172ca2dc6a86046a826c875bd9116aba846975575310690852ea5742d4c893d2f458a162a411e12d7706e35442c5e90e33a469632dc9d96615a2dc428538b30589122144c8290f2234ad10b0c8a162b846986928538b71912143089203d322ac85eaea39aae9aace85889b18a2fc5986dcaea6264c574c51665682b459b265d47355d355b333d350bb89b33c5b82fc30c8f2b45b8d20b23153b1962e60b333d7d02d8cf62c599ba1790ad0625944cafa6785e4cf1aaad823d0b2cc1a421caf19e6eace09915a6ea7a18689aba1aa33c5b88b8988b32dc5e4598c52ce678d5575930ae9790af17d4f4ad04c88912656b2246ccf0b32622625e45999e574b717d0b75bcc32a545)
(br 133
(br 97
(k 7 14 0x322548dd059b2e59d6f0892caae8979591c318a5e4279675bc59ca92ba58c519961f10af1465fc538d614a2049962c11256ace1ba4945697a2cc09125c448a56845cc992ea2ba678bd96912210cbb8b92cc74cd997b2ba479969e833d7b116021daf14e3597918a67b8612f70ca2bc62f2b1a762ba15d2cccea7a59c644b194606b2b45880ca4388d2b4bd0af28c5bcd528a13d674a2a760a318a568bd0b34f4cb33d35)
(k 9 19 0x5696612e2ccb916a28c1d52f0af33413d1523356359cc999d14629c5986695e0baa7a3f5810af0c6c98b33664794a1a10be53cb79b72ea29d670a323c8112f1fa3345684714e2cc5a8ae91e069cefac62c6a7ace6749716612f2e4549b33264794a4986446925e5bcce95d0ac8dd2ce28c9e8b38ad674971662bc2044b87d13a4794a4c858d671932c626a53d670e19636245cb222c6ba9460b52d2c08b336e27a70d3f0a31669da5e19125e4ec9e8499664b99a5e89e97918a4d41756bd8117533427e66af227e298b09753156318f0a62ba668cea7ac985dd3d28a0ce11e11b264bcb99c32ccb70ce97720cc88aeab235e59c318f786316962d9d2ee9e86ac876cc6755b0bd88b6052f0b3aba2a435ed59ef31632c45ade14d450b389727a6589b0564d098f59c20d8b4f465cbc8c54ec62cb384f56718ad9a6ac083eac59674f410a355654eccd58c33a9e857a8a0ba0bab18c52b44c8b70b386358c62996c985158b2f259cad83169795b4f4c493b26ac085853d18a4eccd1692fa13b2baac92526a59c8d1653226e8c585a58b29c33a2fb2e59c62853a7e978594ae8af62cbb96b2f231432d675144f415cc894527a59c2556d9328c2f42245ea7a4ec5b86ed8b15d5e45d4c5043906b3b660ad5e410e28c4d86b2b46bcb718a34a8aa9859d7d26a0b713228c690ee32c4f0b117a17a6e8b39252349a90a11a1446e8c211227e468dd0ad1e4cd16a2de26a4289a97a2b42b24d48d162734baaba0792ba9d99a2d4d52cccf)
)
(br 97
(k 8 15 0x388d114e58c58c9b5ec21d890990cd15298abe2cd3d0a916a5ec376c59311663152f06757b234d54ec366b386b16603cb663f85e9522f61e55d2b431429c2c8c52f4578b326404490e1c43d2b44c8569592343cb3a18a59c2b59d28c12ece8e6aba6aa6a16625e2a4b795d15a5d4c515d2de9aa8a07116615f2f6bc9975751317b2baac8b0a5e3f4346bb92f2265ecd499705495a15f5d5630a931a604710d99c51c4b19fa6244ea62177226604a519a2645a4bd0b49812946689d2ca2f5316742d46accb93b2c62765dd7b2dc1fcd99fa598d09311fab3a7a13209459d5d0ea19e3424bcc501a1a12765996e28d970bb8989ba5f8bf9912ea9e9faa282789e95257417e989770ad28c3021e5310c08912d5772fa5ed3d1c45bc629312ba4e83729e9592fac096758c19e2c69d8f259cb34d4cb)
(k 9 21 0x64cb999d5dc23c9b14616524c51a6a2ca4d54f0692ca4bcb70a712e4fc64c64d632ba29c65c1665e4695645852f4ec1a54f12f322a296e356214988ac96764c4ecb38bf5bcaea6a2e658c8b95f2767e9aa3125d49a866dbb31e9e828afd8e29789787448b2ee9e9672f65e42dae61264fca282da6a0c487d20c7137663c49a7a314b3b2617715c98814ca712e24ca2a5e2fc4bd670ac9654bc9e93f13d2ce9ab0227a312b3b26b18b499b24a13207c58b221c3594b4a5e0cd5ed5907716e26c0b45483c81f5f57b2d216226445b122d53d12f376564bd897b1209793d2146696ed99634ec27ac4aa62ea66c565530b79932dc4fcc50568b12443f88d16a9a89e13b086ad23744c95d2ea235892dc2dc4bc8695d2344fcbab22bd816eb2a5e494ae975314645352141912eac496e0b74bc9faf64d4610468bd2dc4d92515a24c4499a2484bcb3aca5742c44296524a57462cb4a765b95328a05aadea28a2aba9a9aa598af9610b3594ae9591630cbac66249b09b19758c549262c608c43858cbb86e21cb713659a7a166a982c6d19525745ccba95d3154546c14563cb592f68cc581fc5725e428348b119a2d697a762d617d2c62cd591812fa9ea762762bc6e8b34bcb71910b715eb29792d22cab395d13619d604ae825c42a5e6745999331e5b89898b1662d4329529e84398f2ee26d530e28c9afab296919d17d2dc5f4599529e95d4ed8901975ad891264fd651632d27057d24a978288973464ed4513b6ecba853aa662832c4392e214ae82f5753145ac574af17d4ec5f4439bb31e2cc7f0ba99168cb999314d9d09327611a5495d5153528ccf)
)
)
)
)
(br 109
(br 95
(k 9 19 0x34c6194529e4f43124bcb2895374588d0a8a4d4b30cdb665ac358f898925e4f5731733665acd34c45cc699820c14f5691f704d83766cc7b6632232a4d53d1f15157334627a514d327217828a399ba26a5ac9e8dd30cb48629691ba698ae0dd13e21c3424389b2fe59b3668c26a6bc3d92f66cd3ae61422f4b49a602f4549862ddb94bc17a9a8dd5acd198f0375952d2b598f34c66d7362c342b99b734613528a4f57369dc71312d2a7ade06618c358af07f0b313d45c4e52f2bc4bd8b5cc0871143d8b12cdb309b166419a305e8fe0c517a3fa72618254d08bd4e4d306b02f4971fcc33463422f4d310c19b5cddb0c33864f49892f71c4bc5bb1653d6f6ac18630269b6614f272d799568c12e76c308e646c4e4d35cc2ba9fad209c9a6b598f2e63b86997306190e53c978514c35cc18c248af63cd192e26c2da594dd27e9cb56498392cd92f35624c699175ccf18c496509b2ca224dd16224a5ccc90b298f2cc699735149fb661ab16545c979392cc5b44499b22eb982f46a90e698598cee38624a293134cd591753d5b13d29e5149884c4c48fe20c61b5615c34e4bc2944a98234d3d09eb7e3253560563)
(br 87
(k 9 20 0x26a648b70c907b214c489a97a4d8ca98919310a9aa1a2244bc9f8a517a3553903d8d50ee434c916e6e866c398fe0a28ee5a56b56c2843c97942cc486e8571db70d972fa658358cb12f22ead84f45e90d4bd973122989783bb2e12f1cc433561ec574d519b13d6bce387732e1aa324b4c160861bc9f89ead2d58324733beeda1608612f10d971655fc3122043d91ed5ab60a11ba56cc909510b3724b95d1926a8c10ae8aeb2a6ad971892cab38c881e50b75c5958f5fd3f0204a11ba66842cdeaca27c56cd099b4bcc90a93053d03c9aa2a4648bd4d5c303344727cc481f9aa1aa27ce1b3613928a6a8c945c0ee649173862a460a5e0bca5e4d4c909c8ea33452afa5a41acdc84bc6b324354a515232c2543592f334791cb26a33460942040aca5f4cd17a448288a12750b0cd09913a1c4d517a31e6542292f2fa12f4fc9e9453245e90212f11c4b98f26d5b0b493d10b3863ba5e2161f89710b27d9764c135644ba93d272858be81928587f3563b9954d49ea2e0d5514b499527a2f48688927297ae6598324589420de27a4d50b15d27c284b28859924eccd01dc791924c89f079254d517a598b28d50ba9667953d29eb482f4b31620ca214a12243553116528a13e598cd12a04a8d64ec4f9666a9ba6989d8a513b3342724d4791926a8bd0cb0f2285311b308646cc10991420fe2b89509cae634cd58d66e8b295f25e5cc9dad2618b493d1692f23245e823b5619a3246e9a627608eca80f6648ae37460a7ac99360bd15c9791723c0f2c98644489af2e69ea3622e46cb986a9732164bc8d88e0f84a8d515210b45c438c33248f2cc93)
(br 75
(br 169
(k 7 18 0x1a30b899235ade3865bc2187942c4983c8bf9c73220c519230d452724bda11914ecd7ade2fe214478fe063ddb276b7b42f38648a10a11e50b18f14564c9d8c32e642c932cc0c959d452764f4978c988630c32226d450c94f49785098615f3121bc61b229dade0d52e6334b318a1cc66cc324c19a598a516e3150b3742ea5149d89dade9790b0c30ee19c9330464569)
(br 97
(k 7 16 0xbd1421aa324498a15142646a8a94d49d93d0979421945289501a5673166457d167322b89a30be996b98658a15fd4505092619710c2bb862cd3b09d850aceb78934e4dd011da10a4b089335e26a4ec4d49d9a35bc4d49d8b3604432366086686e85bccb8f24bcc88cb926b8a8a0b313a5e8c14d42e25bd5d4ed310cb8c49b36bcb09734f569)
(br 185
(k 7 15 0xad9f76bccd99735664c70c318831712ba10b4e49893f27ac48cb8b346c736cc3ce355a316620c45c21a6bc730c697936ed8d39931172de69cb30563360c99663750b2b68b826acab2637472d451351962cd3127ad386e8c527eaf8e6e38ba89faf242c6a8dd10232e42c3f9661661982056f08c16685897ade31865ca10b497a315890cba5e66cafade3986719121a1915e46ab5619c6b1db34e34e1cd1726d8b)
(k 9 24 0x21810c2c42b45ced86f26c7943c8cd18a1aa6489a8c92f41e4a121c17d65cc5819991744439a72f226c0634eccd98f5bcef8309ab69c4ecd3b162ca4d9661b805c07123ce39d726cc7a163182c49b13c1785b05e8c11028584093e1b942c5e9aa43823c634ec1c4859c3136cb808e4da1666cd585090e3c69d8d62de62c32e9e8cbb225853b09e9914edab0d641bb60812cc16eb78514d527a20456dc72cc8745c4ecb285f58972cb38725891896ada753d9316f3ce62429e4ed6f2e2e88a7af24bc8b86b21329e45d5b09f86171c4d9670a28648cb0a12f43ba16e3842dc71ac284fb9364bd931893a227c4d99325ecb84c8cd1c12fe5a4bd62c3123543892f5bcf3a7609b3e6cd9173964bc9dab6598e613d2ca4bc573a25e4b4879c9d11753c3144090e26c5c5d12f2ad8c495b25ed58318b70de21c9d84d9621a70e626ddb06e1bc0b29964ec731bcc589b10d9704db2e45de704333664c4781aa59c6f16e28a409961925a4bd040a2e0dc4c9971dc7309aa2e0dc6493f2d216711ed59693264286549aa2e50b162725a41e4a110a43a1611e1651aa379175fc27a37b2e20c1aa23c3707345d931171aad59df05fc6a81732ecd92f2fa378a2a2ee1ab659b6622e22e27c978ee11cf39973b61ac13d65cf38ae69d3b0c50c534e71c8321c5e4be8c89796ac3b96953c38e6bcdc8b8902c982c2c9bb69d91b2cc9315b3965bccb8b898b2de97853d6f69cbc85c44394f6ac2f4668af98a2246e8af9961ac733be19675c76cc9b2a4f5a724da3)
)
)
)
(br 91
(k 9 18 0x204ce82165989b145284cb654868950b894a4e42e6a29612da6e9690b7ae2be8988950ba5098a2c43225b4791624d4b49aa2726349a97d2f45949888112a5d425412ab19930b31cc89059902214339622e2254ae90d29e5d4795a414a3984c4ba94a3c85a4988f22d2529620cb1e47b09e93b5a45cd3f0f5cd1971661fc4f8950b321a26c2943f92a224790859964ec9884c47910a23c3d8a5434b16444e46289d8868352942942884f3159316f5a458d4f5f41392d26288f102528950339061644088f09795d5bca987f27c1e4952cc5d46a89514f3153116c4bc272314caa1a322b284189e97d2cc86931204a51951955749e92a10d2944f895224dd334166294c51aa4886453f03d2949289503493116652820c8514a4c442c3f966659ba191594988a52f4a912f28a2ea435690de13c0ee2f43784f5a4b30418ce4d8a28d50622ca3550d13d28a4a8a9374624b99531933d224a5d4bd0bab729a8c226c4f4ba8599974344f1af0ba549426080e6244c9965284b49312f46fcb108716227cd5043ad2264488594326b1a6a309426085744aa7a4c46542e9712fa3054510d28a102352aea7ab281e4608c3254d5374d3)
(br 79
(k 8 20 0x26caea7e4f4398670ee17920c6594f08326c4ec7709b0d620c478e621665c9d84f0b611c1dc14d3b1ac88ccb89b0ee49966c98508bc9913024f4c58b296f4ecb30812ba6e8c595d5a55302d9122ea3553168c262c995309da624fca99622760a42696662828a628d54c459c3146481b0de0771cd9710c050902324852a61dc339360a1204370e6142438fe0e62143153926a62d0b2ccd30671422cc32c598a170cd591b042c438e63343689b374649a661811cc59aa0d24e4c30dd314648a28c92c49d0698a5314910628b115c3582942b94f64c5886e86d08f294c918a49858b861921e459c6d4b695d314669ba225530c530ca909d93d5a4a981422553d29e4c4859a61268d99a2d626ca78312a99262763594f1dc34c8764c34c619530d318463cb59530cba7a584a9a76326376d196753c770dd2fa43ade29e09b29e21d931933348d88e19c4f04390624c338c32a4c1)
(k 9 23 0xf61bc33849953314408a99750930ce20c9897a6680ee499533146e93a1630d62744095264806908a6744f092c992618abe86d53d262625633041cc6488110b2ca14224c2850b4f44e44188a1ec2fa4089b0451269eaba1268d81e4ad8452c6b2820c50aca85a7e18a2ba22a764c4126448c912a6a99a2443264989512216f326308cd1924d8b18ce2a4c12cc2f46e80d52da4f4b29451141ad633741aa6e8f25f45e9664c83c8731362f4c504d88117a599920bd26cc103025c4992145e9664a83c8c117a488608264428cd102859632cc334792843349a8212162b615c9884d4c12d24c49b2f49334c5e46286bc988d61e46687b1312744882549a8c213cb79825084d8670359424ec4999a244b31c312619a9884d8b3304a930c56cd98470cd0b62b845caf8e607b14a305170aec98cd80d62c4a50a2648c519626a324c1042ccbbb6978978ee39b266ac9b24c15c15c39b261b92943d8278a10de57cc110ac08508b293d262af86453b15c3d8d53344c49f8284c116232c62b260d62c219c27a5d4a524cc118a2f442b022b609faca72da710e45c3d8f395b4bc930793429883c8b119ccd0bd15236a648cb044a5e45c3d99a39936b18648a1093304b4aa61aa13b2a65899a2442f43798206f2d26a8c11445f4dc91b15b12f4fcb18978874ec4e5533345749f9aa2364e8911e41629d92f1aa2ba205a705748121452a4a2f49f8b192f15b11c4395211b6e44d982649662723345e8c90dfb225f4ae96f0575652be66a7ab48438cd4c42da9893924427a54c25ed7aca32cb089d86b3356307f46cb79826183986d05953b56c1dc1a4619429897a04a8c2134669426083229dab669c56c9e9a71fc21a205bf13b5bd5302ba9dab61cc9919a6a8264c53163045e8c942cb334c8f)
)
)
)
)
)
(k 8 15 0x57165574594a90408a51e4594618b714a27c57ba65982045989f42c28a2d4812ba61815c578a5302ca992e085a8499522e82d4a29025753104f4db8c51cc41a162b642cd52d61664f82e24092e22c4f8af2d64e49893d30d670435175cc4f96308b30cbf13d0a514213b2ddbb2ce0b72cc498a14f42cc9f29e858629652ba165204aea7a4e4c333451411a438b34f427c5f82dd3d32228a5bc66a626745f8c516b59c8716f2724c424d3d1c42ca509310cd4eca2ac66186282d4a10ea95d594142cc96a254b74f4594b8895644a785b4730a116eaea8a16b0d25bd4559d0b09c9120c794e5bcb5a2e30c8595329e4c567354d3)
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
(br 175
(br 178
(k 8 18 0x1c63848d8d318633c8b86746c4c0a8644861b224c4574bd9630539be31c32c648c3645430bf98b0c3644df4ed0b1430cf4fd1b3340c09893366bd693aea18e319e9f8624679bb4fd0b1812c616372c5b5436ec98a2e6d8648a51af0450d61a6858359af37c71b1610b62471599164a18698cb0b737c71a62187664d49315b4bba2e19133261c664c1324eb1773226246d9871910df50c58daf42d3f19e9e8d19631971b60b0b3a62d392de2de6498618630e6498b54c644e686258b4e4f39bf58ceb06b0ae5bc1acc30359868b8d537c6789fa361be58c498cb9913120c337d8b4f46bd3f42d2f0334b714a302764b796936276cc91aa6f8644c597f37d171b60eb2d2ed85a52f5bcae84b864a62294858368c9152509be9e82842e2b78219c6648b70a542c324529aa6f8b54ed13)
(k 9 20 0xc8ada30c2fe72d4744ced25e33c85845c8592f5b4b49fa1fa18945d0d19e4bc85afa3525c430430c7595336c6f92f15344dd50c30eb0bf96d1521a53945c9f9b60c15f43057117d2165499a2d2978b88648859b63345c52f5f59d3f4189262b692f36c1b6cf9593ac1893b4df22e1d6a393b44d0d06acbfb36624db13f3ac6f8a99c946c85846cdb1be42ccd0619be28e7590b2764fd5905b93b2166f8624eb1a6a3a26ae98a16e2f47586ecd309322e31c69a8e4fc4fd0b5749505f5171d6868cf21622637c7588d8869d66644ed712fe5a4859fa3b4c52949e806198936c69a2e62a72644b0850cac8699890c536c5293325e5dd7d45c758cf43418a2f5171731a610e718a3986624a990b36c234cf88590a16e9c8ad33430c1c5314c32ee8b89fa16ac854cdf28e89aba0678b737dc509c9b11c62f517216be8664b499b216e298d5640e22742fc5b9be6190b19e2f55d0bf9be35e1892166fad25dd1713f3ac2fe332b9b8aaca860cf6447147eaba3465bd894c53d39427236c97a2e2de54ceaa2622e37c89ae21cb4e4ce8db25e0b737c698af31a4ed134341824e4c39b6216978a18df5c40b75b4b896936c6fa1a7e837c6997304389d4e4719b654c98a2e42c37c63ab206093b37d530d351d13574d5)
)
(br 185
(br 133
(k 7 12 0x6f4f4be95d31c9996f0d985f4aeb66b384c96656c0b75bd671b616e33ab7ab2332aea8a728ac8db27a658ac9aa6785654519a0b22cc63831cdb64c18e36d93514e50e298e5b42fa6a47c5710bbb266ac9706b3225c4a931c31cc316d5bd453f52f)
(br 117
(k 8 17 0x3047084e4a285184b366a397e2bc2fc3b437e5fb6612d472346446cc654c914e0ae2bc6cd8b4f4c8aee9f96e32265cc997f2de17e0db9816ccbf096a3aee012cd99a34f4b75dd3f78c3dc348ed09627a18ab68638e16cd476242bc32a5142fe5baeeb697b1fa5f9891ec5dc4f42da514c088514670a8e9f99f24c3249e89315e3dc5e87b8bf3f59b086bfa1823f4bf1ee1814f47b9914fc3f49c8a318a182133274c710d1fa4fcbf1a59b07e8608fd624bf69c1fa5f85fb123d9b628a2c23041e92bcb7182b7a7a1323f4970b76446d82b224a8a132b68970988974f4fd1465f9861921955b4b49450654c8a8a304c917a36cf75bd53)
(br 137
(k 7 13 0x13d2ba4cc8d81524ba5e28e4cd173b44bcc49973945784f59516f2c6c4870aee2de6a886865adea98708bf96f17e6aaba1af2a65b8c928ea29ee1bf4f4a290d2de3dc37e30271430ce53169e8b78f75146290d2fde708728e5785b51758cd3)
(br 141
(k 7 13 0x54c384768cf65472a7a4cca18629330315c919a97a7e27e4bcb79a93542da5acb7981654604c582a4ccb02cab1219ea9869d892a658ce54f431234ce55f40e118a9fb3669ca99175740cf5c59b2a62a612eb898d4bcec97d514db)
(br 123
(k 9 19 0x1892fcbf96f16f54c9785b8c492f2bc1a2c4898aa64bd3d0af0e654ca336c3f4b89322a65dc9faba2ce2cc519b13265bc2b432b0228454ce2aba5a4e10bb96e1022a4ad1472a6518db32419a284db1322a636cc91c22a679c978af0cc8b0bfac486647eada5852f2a66d84bd992da764d89891b3362b0854b026785f8b7aa61fa468db3253d07249f8fd1c23491766c988ce8126599927e8679a6385770cf8cf4c4c5aa6ae90a1b9326604c4ad230219e51ca989fa86b082bcb7a860af36cfd09d302c4ad215350d596541894353932a5c4acafa2fe0b31b654ca90c919636d993f45fcdfa723d2684b38f4b2a6345eccaa5eb08fe8feb2a2f40cf10636cb32a45e87eb32c0866470b024eb1225e6849c9811391397a41e9a332acc8e497a735591472b21fa68cb0b267b4c49815a434219a2a5b511abd8e1312be8ca85ed2f664c698917b1c26257d070a5e625697153d29454c6980854bcb8932204a90294b0a7a548b38a15f45796d32c1522dcfaa7a098a7a54a5e27a4bd5328c1530572dc4cb2a9e9a66782a5b5049182204b32f415c33d5315e2dc3352f1467080af4f4a1a2e51c378b7384979fa5a88b8db02dcc94353f28e21ab789f96f6342ee58c578fd13ab6a722fe33c4344ea722d65c4d999b1b69faba6a8cc987316354df97733639a714ce8708d55dcc8ab216d32e34ccf1b6be82da34c42b365983093928c658f39aa13f354b716d0698cb2dcbf5dc27e6a9b626267c5dccf54d5d062c4d8d3564b68cdafae5819634ccf66daf5bd45)
(k 8 17 0x33e25e2bdb33f4768e102e9ca2bd895f41667e8e11aaae864cfd18e13a57ada12a25e7e89712f5b46058909531c167275893ce72a7a4c43946aa6616d30c1869e9fa3045b4db8af355470869bf1fc6fcc48c31aa5b4af33ea18ac9772a616a30c728af2622853d21a15ecf84f4868cb3956f286098a7a75cb39592bc5dc27a7295e438336be99559cac83945a84697e50d474f5af0d50e52da3f4c30b6986a9adef3815cdb0b5196354e11911c22d49c8c51aa4cc355472fc1a4468d52a6b79661893f4b6ac6698648b3072a1ab19470b702cc5f1c29e8b6a8eca8f398a1666a81753d1b67296334ccf)
)
)
)
)
)
(br 180
(br 158
(k 9 17 0x25e2fc624850cb19ec98709430599ee3429793f3f44bc6790a66816659cc6b724bcb099a4a9811be28666cc88e2ab2286186324fd5dc1d6429b9625990f718d36e37d890c49be2cd0b1610cd6e4e134464c56897143214bd0cf063d99302608618df19ed8b2e1821912dd3f19e32c04fb1656cc89af285991a26fa161af62c9f96f042b66c898150c7081916d4644f28c8b6afe90a6883d1b73165bc64cb7c0acc80d4d89a21b1344c1142de81f162cad93b714664f28c11a2de9cd2cc5fc67a1619e2dcdf575890c310a304384448c16d4ec86cce9b0e6f4b79772861b625e37d0b62d993f56505f89f45c2166899e19e604669ee2f47586f4d138410662c97a1630cfd075a5e0b725e858cf1d62f485097a1630c678eb25c216cc8950d138c7b82dcf733c5f4b29c2668384bd605b517d31231a5f4c4a5e1fa7b4429896cc60842cb79fa0b2205891822f4708102b7b1268acaf283a84b8852f41145eafa0f71c470acaea96a06fb12718d304bc5992e5b91712f27e12f25c6694a6382ba5b8cd4fce31a60419a231ca51126fa1615d3ac898d30d3196275172164bc2fa2ca7e9612946688995a0a5286388ad1a6449be6181a5c510a5f4449910bf2de214c98658c317e4494a1431a640961334db0db1be2d4cb82ca174b72c25282146594ab384b96a2cd0b02e95a2d4d333c34cc7842a163ac1b6978cb1d6c9834c6190eb795d12f1962b4892f4e5)
(br 182
(k 8 15 0xb510b1ee1ccc10b237c708388508b2ca83da668c516aca8d56d4be81a67b8bf1c646cda9aa3681d69796a4082f463d6725e36c648708df44c4bca796f0a3982324df3dc51c54c898609be7b8db8df25e8bb6a6a8eb0f287b9aa33cb51d6ca82a66a9be32c6986d88d2a6758cf3150d0628c15645657717737e62436c8d9131a633c6f89f3147ba8e018acab0e684792fea38a3b120c142c2fe434349ee65547564d506ab12605531531c53146aa6253d5d)
(br 134
(k 8 19 0x574b286cd6754c59c6986a9891bf654db2b215e5fc6f85fc6fb3aacacaa1858c4d8b71c26d8cb4bc50c5f8db4cc24c608e319e37cc88a1ab2a382dea192f36c1fa6d92f2c26683f4cd34c518bf0b73240669922a66db2aa1831ab7873654c08df62419a60454ca3b2a32cdb1927e8a398932abe94a2620c696f2ba6da9e33d890a79b633cd31fa2f43d2644cdb1a28cac9b32a65dc28cbb9593245ea8628633c5ea7eb281e8fd0a3312ca8b18476344c4d30b71fa2244d8c11a66f8a195332a2bc36c989a632d6f02bc951827e8d3312ae9aa04f19a5b8bd1aa5a9ee0c78d516653d8919637cb70c496e6d8c917d2a66247293328e6284bd47266354659c234d131592262c2644a18fd51c0b731c5f93351c6254336c1824faa637ceb)
(br 174
(k 8 19 0x678fd2ee45c02531472b121a6624d50658f1946b38a799a19213e16713e8996e167284c30c3324c50ef98629c53cb73941df36630c60ab244d8b2b6b286248b354df42c6d8ac9d61921820b237c6093134c274e13126a8795891c23f46259d262b29ee9d8195312ef8a735ec59be3166bcb899e5bc376d98cf0d519a33c1aa699eecb8354f73f53154c17e59c2ce638cf196858bb9d637c66cbb8cf3dcb318b3123acc387bad633c30edd9595dc32a5fdc333e6ec67d872ce859c6177336146b58cf3dc5641eebb96e75b469f81b6e28e567c66818a709176246d8d544c15e708fd31219238a354e119e37c4f98a11272afe18917e1c262b3e2cc66867cd98bf675135846241fa6ccc49aa22636d7f674598a13dd47)
(k 9 22 0x394c3294ca85631436ace5c50b0528a130c75a5e2e2324ca8b53dd3b3320e518abf96151c58c7b8a32363267590b20131a332c48e686d50b1eeb1836a6f9932dc5aa26d781f8dbb166248db223e87e98905bb2e42dcd28439437d712366283265bcb729e2fcad9d642c18a6a8c9026c5298934458c718d314a729712dc618c10e5182324ac98a2850b0c53acdf18b1913346dc53c971af37d2f018ae5a01674e5564cf0354df2c66445099d624624e11fa7ba7617a1be4ec31a5c46f8812dea79ee1428985eb22c48759133143dc648df0cf19a37d8f1e93669796b65d310e116336c384c4b0237c2c62c628cdb09738cb719d0c525c4bccd33c76cf19cd18a6381b72dc52b5e2b262ac62b2719be36a564c8b0285836cfd1c23123f4df1891c2c09ee1c2314c4a369f874ceb068b162cc508c537c5c4b799e1fa624679ee1ee33da31931ee44c3ac394669be33c7b8728db1423058d0eb2f5970cf3141822044a9ee6985e87931a325914c55306042ee4b9c632233678ce68c5334c742c75a7e2b20b7204061b1631468be2ce99919d634c0ab23321a2665b31e35c59142cdf062c5796e24d9d17136c6d43b2ef90a32c71c1866fafe5dd9d0df332674c156517030b5e1172eec598953c6bc9f2fe362324658bd1826247eb021b62947e87e9c23249f99a312316e58c89a354c262528d35dd6f0609aa14632cc937cf750d65)
)
)
)
)
(br 200
(br 190
(br 178
(k 7 14 0x31a6645087e90b31ac591b2ce07e9d6978bf2262161a2d99891866f8978d33b25dcd79673dd3b06f839452b3a85b662cc3ad972da0b3754cc9fa1d63f456cdf067b6665c5a9ca5bc68bc235e2dc9d85b47eab66bccb8e537cb79862ee82c6747e8db1c265db746d4503ddaf65cb69b10978a52fcd78e558432630c8d9b35858b1426253d)
(br 114
(k 8 15 0x12f2ee2d65842c9b142c3023349c8df1fcd305eb62c48c48bd87f22612e2a50b17a9785496f19a17a8599e37cb312f17b0bb99b38c66c6757734d1733c70409911a568b745cdf01a4528cd92f2651737c14a235171d69caf6618549b625e2b49c8df19ecb859c5985d11a22419e358d364c44c33cb333ab795a0771862346595a294df0b3b3e2d45b8698298d31a4498cb1665695285a8a0c314a3166bcdb0991b61e7264658db216618adac6b3a2e2c62cc2ccb1a162722fc8d9170a537c858af30d2f0c31969984bcdb0d342d4f030c6da2e9cac27e86242cec496e9c95925e44c998624898d34e4669b63ad0d)
(k 9 20 0x13974c4e58b3d25c44e4998c4a8e4bd0d1fa42c16a9d86da727040bd99b295171171c61da5a99e12f22e7e9b69c97728e5c50d01a561272e498138219371464d61272c690098918b64c2c642c5995215a6884d8f721697b5e07f25ed88549b9625c12d53d6d45843dc8590d3f4998bbada3166042c2c596a2853d6541128588d1fa3b4698d78d5b3a1a6e988596a2c8ad8618d328e4c8af1632dacf8ad8b195b78c579b716706791631db742c4537c2dc42cad41ac9844c229863b45b8db4e430c3e89c8e98c33f4a10e685d67458cc99fa1943f4a53245a86208990b34cdf17e4e4d7834c7e84d2643f41922ab9a53ca125c3f470835ead94237d0b2f637a3f5009935b59b04e5b3326bb8c99bf5b4bdb3a15a1faa79b119b1b32b66c5e3022a16db87e8d32bcdf1af2f69cace0df51c7e92f0cd9ee67830818e1a41a8ba568c337c7ea160f72169791b36c3dcc98fd385c10cf0995b46490b1f46d0d997b2b48d8e11962dc4987e99b1a651c28c6996346c4f9b616766c33d77031c698cf1925689927232d9b0bdb364f82cc498a12b46591b5dd1738c0d23245b97e27c9e87e8cb4bcdf0b79ab2c646c76a5e37c64c6d8e11af3163246d932a39d61be32c25e36d9d36665d9f13d0d31ac438a315b31c316b19671a628c38c4d99210634cb737c598284a310e7095a16731c718cb09736cfd42ca90709920d216d1a48d8196349be7b99e03dc7f10667af65286f8f70b7093234cf1361522342a8655b4d987bb2e648c30d31ee7095a19e1d6618db4e4d1085814a59dc1755a110b6f419b65da13665b4997b425c4cb8a1c3294c98df1523422a42c6b39be1b6c9baa11a2745689932674cd785bc599326189a7e87d5c545)
)
)
(br 162
(k 8 15 0x8b93b2a64bc6849d97e22e4bc3f55331c594cf9b513e54cdb0e318e422b2a161cd216e287d1fa59c428d0899061b8a3546910a2bc3dd3b26c1fad08af67c32aa98a9a161972166d48d1523f5b359408d1aae6b1e39ab89651652e2618b297131685ada6f837c6d8d5216c789790b059ce99eb54c8593b15eea8324698d115a2dd53276429beb8bda2763ac734d328642c7e87e943216de8db2ce0edbbe665c539a15365d3133ab284bd711b642cbbadac98e295b2ee30d39)
(k 9 21 0x5fcdf0f73346d8a99776042b4bb864c6d98b5ac34e859bf3be51daf054d6b31e7eb7250c7d4eeaeeda82140aeda90b08a528953f42ee36cfd50d9507ebea0e6ba63026d9a1294734b51d531e132294c7aee186bda86da98b1b32f650dc5031650dd53c2bbbb60a936aa1b02caac217a344e28e532ac4a7a0fd372da9952ee98858c618728d1585b538a6253933a36a59d8d1b532e42c9d9892622c246c6193133436c51b6210b83ce69b30e990d75457b1232a5ac6c5893663553118662cdf16710b2a636cf599737eea9b313b27e4f58913d312674d9a62c983947e8ca9c565dd53126ccb584fce506d8d522e3162650b1c2ee871dc565cc49cd755933b6f08c99af1be5fce28c318f14234e68d8b4f437cb390d54c8d94f09e9cd1b68591b4fc27630d974c5810db3020c32364ca250ecb666044c8a136c2ee859c562d3d0e52ce62c8da9ecc89d97727e30c66931236c6aca0f8ac2725953260ed8c36bcc99d30d531a98baa27eccacab889f8df29e1be7690d10b64c3b48690b13f25e42c434689be2d6c985a8bd1a29c9aa0f728e4fd6b0f736c2f4c32165188b9711862726a86a92f27e86947705c527a23616742c8d8db7541ab13246e0f39a63c5dd8b7553d0c34c42c262c98a7ac098d29eb284b9431b61fa2d48686253d3440c94fc9e8ed21432952e485b8c310a27eb299a2b64fcea90b186186b29be2161cf33ae08d11aa435c97841315c53f0d5435ed6556d)
)
)
(br 205
(br 190
(br 153
(k 5 14 0xb68c136c718728cd03f4c521a334718a367c6dadaa394f10d31c1993856d2c27b959)
(br 133
(k 8 15 0x698c11b332c2de64c9736c6383c83c99928413e4b95d2de6582e9b667832cc314a18a284ce9466f8294678c133ae08e095d62d590a30df64d2f514514ae8b50a359c2ce28ccfa8a568c099a1860cc14e32cd314614531e369c60970de1ac6588b33c52b66b383126a47119aae8e514a5159f07056751459cc5abaac9be19637d2f4ec152678e514e32c33c528b50b38d333ce51661d331e679964b88b072945142d09b719663856de332670cc58a29422f428459996518c11934bd3d)
(k 9 22 0x3f4af0c496f3f4d98c70e1b3e384af30c30c17e2bc6ccdda72df89c8cb63c30ccaade05f1869c8a115e1665f8cd33d6716f18931618f265b34e4609b62ce5b59f0e50e119e36d4553c1423b45e95a0a759c6bcb095a7287085e9da658c14f46bccf8c11b63f54734c1af33e5797f29e51cdb03a676ada69a7ac986996d2f60358b333c618e1514528698c716a1d4528cd284ad19514f5ecc48c71a110631ce109913e699962f6324619651b62d4c138c2da61871a8a1451a432c57986324314648c321c31417e314c319519e698e32f6a2b92174584d49652da3b47959c6cc728e32ca294bd8bd96d18a6199a0618af21a5fb3ea39be14529e7e857862867a8a64cdf27a59a5e0704a92de9e95916a326628618c90bf1866d9fa28d47030cc52da26d5937c31c4f4ed17a36c28a9e94f64c5b4bd946979d62d6584b89590c9b1a4e53d19316f35e63c4d84b1462b2bf9b618928c8b96b384674cf0cf1fa2f4698e12de9d8678fd1c2a78e59b5075334409891969eaca1d94f4b08fd654304b68a304f9822ccd302bcb69be5749c96609cb1621d5d09f04d942264b337cd333c574e30b7873234ae8fd3241db2cdc3272664332684ad574e15141a6678578a11fa53c9d8a32ca709452d4f70cb96d33a25cae9b61662ca698316bb857b5e284a918b2da4b85199a71a7a17f1c65b4db0e3069b8274c34ce32f6e48d78e32fe36d5d59c384b687699528a594729a62f62ca708e296528412eb397732ce34f517072a7a05b4bf11c724c08ed12e6997b4f45b4cd2ba7182fcdf97f2de9e9d628a63c6386f57f19e37ac78b694567dc30574b697e2399738cdb51c2fc648db0629b667a9e0db19e335b34bd1b)
)
)
(br 141
(k 7 13 0x1673120c5a7a0db1d6bfaba17f575452fd470b39b32864ccdb4fc1e74f4e3069ba66cdbf2662c2a3814c7f36668ca186f2661457042a8c90bf6ece35fc38c604b69452fd9f06cc9890e0d317d9f2fd8f45c312508b699a7252f)
(k 9 20 0x2fc064aba16a3156d3f4bf67d4727e19f2fe0e138c6097e4fd474f451828a53d93346b68c98db5c4b09c94bc1935b4b0a5e54c619be0b0a7a5c432e9d9472a63f55d09897751d6d6544f41bebd8fd4ecb5aca0c12e2bd8fd0b354c27c204a19466fa8a2a6714c0851cb55b4316a39535745b4e08bdb424e545199272b28a2a5e708b290d2ba5e850ce11360ddb3e1cc9f34c4ec68cd9aba5f850c869922fc14e4f9a66f870851caf14e608ad1922ee63ca792628e5f84e4bf1be2bc5a93e719aa27a0648cd2bc3ac438a708e2bd7f3f42c29e96d28c5aca3a5eca8b09390d329eae9aa0e662c9c94f5941a66a9cb3424e54536cf70ddb3e1ee1811a659b7e302c78dfb7667c31e698be0be67d330ad192304cd2fc2fcdd9860348528852ccad1821393dc4b9aa5f9c62da28a6985b547272618648a52ca6683546997e26c578b33dcdf0a2965060952384e32fcdb0ed8bf3165849e9669787181a61ccdb6fc418f72bc0e12cc358736fc1ac3f93934cff8648d333e7b86a8c138cbf0cf99234c152354d32fc5785294515e324c30811da599be0df1ab0d65789734c2b62b8d99ee37cb30598971b6439c6c7859a5eb38284ad19528a648bd0bf1aa0fc3794334664c999b60c770c21873266284c318b19a2b62ca6684497e6189b1ee6f86f8b30b8a8606c618db25c21c4f89714532a575c10df224515a12b65f9c6bfa2e3761fa50d6733e0e66eccf943514594e281d17738274dcd0fd2866da7a28a59c7193328627abfa2e63ca78a18d30c531631c0c90baa2b4262ce31b320c6989d96530d673922ba18f74ca19b35159f37c18e9e9450a28639fab697164c2e2354638e528cdf4bd0b)
)
)
(br 215
(br 190
(br 153
(k 4 7 0x1ee36ca78bba8e30c85959)
(br 162
(k 9 19 0xbb89733e59c15d6cc71ace62c56c50861cc3062867986d99ab396698d09c6b38e09cd33aacb7e3825fccf83944b9c69eaee3524f4d89595946742cccf4bd170709971faa38df0c99b362cce94f4bceb03b46199d6fc5955b1c13964bcb883b461ad62bcb731ecb9be0fe1c127a6f8c71674bc187704df27a5bcc36fc38a674c32bab2af60df12e31476a5e7583b5b328e5acb283924f56b17b4ecdf19751cc334d1317b3662bcb292f16718e2ba674b7af62fcb18b38aeaca5dcd333c16e4587f1962f6ae8cbade2ba58cfd32434c675392ca2eeae9c27b85bd6731e1421f4628c119206090631420c6294a3245d03b256b42315c1724675e50a51c930da959cdf0ce9be2a4f5997366cf8d999931e6546291733aac8898186408e5182899bec5864ce315b18280c152568c11019862a46d36eb3854b1618e2a4e537d3d0e50e596e37c1c62cc6190e34c25c6996f1e4ad3521b336e43b3ab38348970e596e18e34c6186cce31a64b95ab386f8a9332508b34f4cf06f8e544c67a9e2c645c618324ad0a5314608b703158711325d6706b09e7a44bb166199337c0df25cc316a16c549931666781be8996312614a6a4c359cc74bd0b)
(k 9 18 0xe53126d8394df19a898d985136ab1aca5c4b0817e75aca3f4102898c52ba15b3162dcbd99544c35267513312b29863f4769be33c32a4bd6118b33a72c6d4e59b1204c4aca574f70548e50408e514a59cb7182314508a9594df0b3b3a56c658ceab212e9799e85a7618964c2ccf39bf6cc6fc6d849af66cc5957706fdb32f6b398b624d31b31b331219eb29a66f85745ab125dcb29c616129e5bcdb1c2758574718a537c574bd0729ab16663d890eb4bcdb32e2ca53ce144c434c48e10fd19e624366d4959575653dd3916105e9e9312b098b63459cb0b023129c8bd92f3122d6312bb9e7061a5eb190b62c844f4afe15e5ad970991823b48d8c49ee4bd672d4634d08993aa2162dc97b623d22d440ac265d951421613826e502989272da897142e280c4952c086791766442c61b625b92f10b304b51be1990ea6f83026f98626cc11172163846196aea8858d4b6260422e3dc5a96e9c8cc8234d11d4c133565034a162ee594362549ab6242dc5297f42d170c49c62f68b85b8d98d28599e2c644c6182b4548a542cdf1d69784c8c321613236c34c97a164e4cf1be5982d4bd9865942f6618d256c9781fc36e4b95a6784ba5e0e32dc638d30a512e274c30da6fa1625e58d1b59ce54f462c13a2d53d384bf90d04fab633c97b2e02f4b32d4e285a8ad0ba72a7a6646287299f1ee7255d6240af70cc98e336c669171b52ba7b92f3f547)
)
)
(br 162
(k 8 14 0x85c024221fac58af4f46a816eee89792a44c9eb6ac9857b3acc9db0ceb326346a8e14e46d41749e9be1955ace2b2e216709cf272d888047e9c63ac108c02da9a91b31bd5ac40b82b39a3042c61902b3a8653c1fc718f733ebf9be22615ab3b26b88bf9772ca354b5828eb896b276df8a38df30c45d6517f54d130899171ee32a3b5772f6d08b597b6a41da6557766454c8baca9e89e84faa65fcbbb3e1b533a70c9d89d90e655bf0b58b738c9f1863828b8654cead66cd6559d5d)
(br 178
(k 8 16 0x9e8df04996e18f624709b364ccb8bf1533660d64f4c337d2f01265b8bf3ad2f06394a2cc578578b34ec314734468d316e9e85b96b3ba9d9860988decb8b893d5ecc937d1313d0731c653cdb0c5a2659c26cb58a12ce9e94f1079c69f9be27e1cc136899930e627cdf09e9be61a5e1931c6b39bb1811c64bc6fa7a54cc742c37ab3859c398e318e5f8b59cd38a31c9f093186316699132bc16b152395892f65b8e29866fa7a13d38e62cdb0c32722ccdf4bc2167153d2d659c97aa60df3021c6c798d6253145c0e32bc6dace3aa6c43f5810b5b6aae869cb30c0bfac7b1234ecc87d43783793e6d9991922d4c116b1926fa7a161362664668df4f52f06757b3246aa6219911a354fd3561973466653d6242d69e9ab5753913b25e1fa624979776ad4f0db5fcf7)
(k 9 22 0x6f4c68cd3921ca1d63dcc992f13f37c66b2ab09810c09b6ce9390ca8cab76a38caa765ac728da9a91bf2e25fd4726253c59d3f03dd975c451c6fb529d9aa28e1b651c5ace99a32626a9393dc758c527c44c5acb8875afea393130c17e38289a8e1955849893929e7b9175dc67cb58e497b1ee67dab38228ebf8618db3940bf96689a8e37c9fb2ac486985fcc496b37d131b6a9aba16a6841535fcb38df6f4c9b2a2722ee4e5b90db62437242d672c65dc2eedc9b17a41fa858b3b125ddc1177665951671e91973c219242c6d9e93f419c9c99a529521b45ebea16e2641a63ad4730c8598b2d468422e36d672c2c488b9472d661837ccc94a2f50b7b463cbb961163143585957346541b6c498f37e1fd59c4d8c4ad6ca8c596a5486d6f5811956341ee21630d672ee3022864d82bce1186344b558595195635d50b5977312c085ac5acc7a1634e4e454b1222ebbb02da82fc448b5604bd3ba0bd605d508b97ac69ca0e5634d498b286655c50c49c12cc62459c5adbb34c624db45c3f4c499731c34e5ad894fc5849d8fe97f624b58b0aee7b85f8ed27667c649be1be37a605089a12dc54cc68bdb12e28dd8b32f4e55753d)
)
)
)
(br 220
(br 190
(br 158
(k 8 15 0xd989cb026843c612ebba72714c49a15b4da8e296d6a41ca8596d3526255b1972fe36a2d4665451ca56872b12f2837cb69974e41522ca9cb962b5c516b6c40b57f4604d89cae59776258b10b12e2162f4e52da1ca19963d0b0c59ca97b8a2deec85d056dc50c99fd1c4c6b6a59b12e082b65b5a1056b322a4f192f715450ea3327556516a07586d2f45dccbb32b282a470ba61b4d498b51539042dcb2d4c99c5624a1037d0b22e728ad8cf98f1870adb8ef5bfa859dd6c456c15b2d472b026c5650d4b02725b56245142cac49bf45d391973823c631ed898742cc4bb2025e42c22952205ed362a28d885ebaa794e536a5693968567)
(k 9 17 0x33a0c5189112294e536c394d302dce51528b9be38c7b86288d2f633ccb85adc53aa40236db5326c4864d171ee2d52f2ee8681c5892f65dc528eb3b5390755472b6c494f2662b69790b0bd0cfbaa6043ea8e18138aa3a660716244f8c325e3aa434d59cb3ac34d772269c8226272c492f2847087911a86813e4bd174e4999520ed2a4bd794c50c0a111a29c90b18151c28ee4aee685b50f69c52d5955b459c578bf2fe5dc6f45bcceada62c624c6987182674c9afe8b8cc85b8a52f68b9be3626cccf0d495b2b25bcce8cf2fe858eb0cf33a7ba761a9326674674c4ab66f8754c492e678db1d63dc36c678f71131b332e6a4ccb7ab6889ace9ca5e10b18a6f8ad99e1d66cc898f09b564d2f53d651008fd272f286f9397742b65b5b71b6ce9930831d76dc6fd93704166e98754fd1824e567097326ce837d677f45b4ceb9a0ac9beb387b99e1426d8e1704304769c11f46d19704b9422b56d1b739ace82b46dab6c9814ad08f23163882deb38c9a5e5dcb71745a8f287916a64cad70481053c67a16362b29b6326594b18d8b3a7043da70467b6633270d632eeb68d999353d2f03b4de96697871aca342033de537cb7b42e0a161da34d1b59ca902dc61a5e36e5bd673327e9c50e21e1294548ad36237e23644c859bf685676746c4bb9392cae682de3c86d8cf174a516ad48978df22636c36c18a8596f37a6f8cf59d970df0b78f26188599e36d5b39545)
)
(k 9 21 0x1fa2b4c481e472b42036dc1216684fe9772a4a50db152729fa0769b62d472ace4c4bb9cd625b51b57545ac17e429b67343420b31c6d08c78bf36c5a9521893dc9559c58d7f3f465cf39bb0a99df32e6ed677a459cef95b755b16546247e8624a97145e8c59333b415b17750c2a485b16cc83f4814c5c9131192316858ed37c17e704fd335950b51fa65444cb389f2ee4bc669521b6e08bd3140df112304fd664688bd3556d0704d53f4cab3a06058913e6d8d32ee28e2fc6d9d66288985ba2e5ac6692f2d425cb58db3550d0a501b62dd673dc45cdf294114e52c62d689b6a18945c13f38a6f56b4347e9aa1bf45c9796a25e6d48986a89f1da6f8f716ac79775b45dd9d4e427ae48cd27213f38a9c8608d137cd506696a4c5956341db334758898eb16342cdf326978ed87159d3166d4989be33a68c4c486b12c98a796732a4c43f4989cd37d814ec0d9b02634c49be9888b8f75fd5302858938a38856d992bc5fc3fe76cdb4bc6ccdf0c999545caf59c604b69891be9887f4df0a51973265480b772c6199337d0b664fd32ac5a7a0d99be27a335cd42c334c08ceb266d8af0df3024ec6d9d69f86fc5b4ce98b36d1717f38c9f82948911a3145085ba2e3441b4d537c1aa36cbbada3f432659d991993c2ceb6a32e674c9b127ba72b28cea110b598b39630d9d0e58fd62d3d664988ce842c979bf27ece81fa64b1659d3d66498b262f6ed83163dcfd32e9e85ed171eece98d4e428e2cac5817442c7599228e61b32368324768ba408804fa965325088ed2a4df0979671b66f42b436c2f8b772cbb9eecc9133d20c7b965dd172a5395b545)
)
(br 225
(br 190
(k 9 18 0x16d30c6fcbf0db31ec48408d59873162ba39440b122ca81d7b30c7698f37ca78628e518e2bc27665ca31a12b64f45bcde9392b6b68b898a6185eccb96530c8696e18a769be9783ca724ac887514a393d37c28ab393d316cf86f9a133ab7827d670f60df28ab398615e6d86993328a2fec993d08356c30e674bfa724cc9e986d989c93d1451674f5a95edbf05bc67a8a4f4df0c736c3565bc2de4b9b658d671a95c4ad94f3f52f1453d63d6978ac9395ec64cc5a7a53d650c7b166841bf36a5bd6772cd0b5219e38dcd33a060b52b299d2016d57f0cc96a2ca1be2f461ace72a7a31e44cda9c916a4f547625171172d62dc4f4cf22615e182584b699a1a66797f16d4cca2859dbf5744b9860dab025fc4e82d51763d3d2bac48678d49e52ce2d6ada7ab294f05b4cb98b514de8cd2c25945b53d36d2f46c25e624fd1c2584b895927a19e35633c38cfd33a9d83356d2f69e86c4ce9974ec7e99927a4084ecfd0da4f5895945847eb2a0d9a2e3842cc4e4d333cb78db59c4e4cb97b1f42cc8b8c91b632cb7a5e1cb1026f9b10d14e565514434a289d98b0d65156513d2ca4ecb1b124bcb53dc64c1fa28d9908350086ae09d5674664b88c1314df0ce8c54bccf0e484089f33e395130c31922a4a337c33aacb1e36c564cf030cdf684c9830ceab4250a5ec5818634ca10fa192628c137c6d8cf56c45cbf856ccf74c65c8bb8230433d2f0609c5514ca9be19733c5397f1821426f8514729be28cc98b31b697b169e8ac867dd713e29c66b1656c33ec5a7a32e5c4ce99e27a3f58f19d0acbbec58cf2dc2ba898cf5bc08328c65aca4f432661d6518b4f4df1fa97a762b625ed081ca8996337c8b8cf1a6628b292f2b2c5a9e4cd0b)
(k 9 20 0x2dc61ada354b88c715e1470daace4cca399d2fdbf1712d66ecb1b3e08d4f4a28d5acac7a2e53c27a514366599aa32404aa297130d2f02dd970feb29610d99c14c4b08d55742ba5946a8c365d450979529eaa61026243946298626c2b95b4ec1422a65b89f0b385b9a76fd532cc2fc979065ac5149e8bf26c6489c872a7a5944f54530c7f050d612f65ad3d16b2e266a8e0b351cb296b56d1737c2fc608d50c71c265d2f15e1712fea38bf93d15e6558905c5452fc579aa35656d651710ae97a2e4fcdb0d518e62431230c624b890267d3b37ca785c5672fe0e14f43955d62459cae9aa2ce5c4394e299533a4358918b5956b16528a4f4709862c631c708d513d50cdb45ce30e498b36c1c62cd5d2ca2ca9e98e1653126051333e5c418b665651655b4b8a8a4fca185294516d32eb283a6cc8a52c2b286047288eb5b16302294c497f2c6a1a7a6f8c58b2826d6b62cc78b34f4a997f13d50c99a2e1d331650cdf53c152a2853a7a29e5c413ea29951aa53c62ada5842ca64a7a6f837d3d276618598b59613829e98e97a161891aa59425cc32fc30d7f29e4fc31cb28b2b1e13d2cec48d513d594bf0de1955b4ae99f15d35459d653169f82cc50967392548cd4bcdb056d5d33e18b45c6d8c34f4989331bf1866ed452fca79a68d86a8c0ac25ecb196b0978db2d61b64bd39354624978d517a5aada33e5ac5fd95153584978b5961624585d538a3963256d0579c25aa7a32a72cce89eb123ae4f49b18f332434c58d8b3ab583596a1893629e8df29e408bf864db1302648624d889a2d4d54c5650a994f2863525956716b0a332452b6ab88d49995b41cb36c72d652a6cc9b135268539514f7)
)
(br 195
(br 123
(k 9 20 0xc91147b4c985b99a3027eac2342c69312e2147624bb9531bb1a6334db1461c62ccc91532d65baba16b31e2045fc5796d3124bcdb4f431216ea99b6ae8df97e2ce274cc8c997706b1664c5535742ee19f755434f5612e216b26650d775b4c90bf98b574999433848501a2325532ee4bcc4ac2ca886afa0db4353902a65ddc12a4d084c9612f5811672ee0b0952a988d2eec0b2a32a1b6b19776649786d8549996045eb120db1a45eb1a1173022f5b55f4286b0b8a9e94a25e0bba6662c979895b44bcb086695e9e9c213d2147097a5a850c8b8db31e5ac9785ace58d351ca79beb686550d06cd4728659cb5ada6fae229e4ed8d013e2dc5ead68682dc6d8d34358f2eeb6a720df62cc49771b50fa1b63665ac6da1ab686656d3665ecbbb16a38c4afe59c62cbfaa61772ced49892e29d8648b707eb3e5fd5322e988da98d31259cbba9eae9aa18f64c1b6b5b6654c83c26a2653c53c6fa760d61be7e9c50e7b6a26cd986fa7a53cc6b32037de1654c0a7a4e56162c36c36264cc098953cc5a7654d0d1b109b4e59d09e8bf31ec496d13b09a654de85b8956c4ae8b53545c4ce9812da64a62b28d98db1aa16731a6a4d544cbb868afa0a32dab38d88d6b28608ad1c21c66480e35ad673164c4d513e594bb95e16d0d0a26e7b166fc5dc675bf2cc24d311d336645cbe96559cbf0a3b6636c1fa2d99f199385532cabf8b8a9eae8b289f2d63163f4a1aa64bc2fc3047193e13e3682686f14a6846856b16d72cd10c1174d505513e16b5ecb694328cc937d45)
(br 139
(br 109
(k 7 14 0x10b2cab388593d1362ceb292e1c936a4f4cab1242ca28e5963346b28c489ea161ca58d651bd7f085afe3559f039469b7e5b8699321333f5391133464349c96727ac4844d5d2662d69c8e335462c9e95b21a59d652fc1b32dacfafa5c4394709436244e4d50ebace44d652bc2dab38b19bb326df8b8b561932c6b38c742d2f)
(k 9 21 0x515b315b26cb59432a651c0736acb184bc733a6314c5b665980b6dfaa63f96b05f89f4f5472dc3a6978c4a7a15b514c4a261ab44d532f650ced16b36654cc90bd93d28a071142238728770e65f96e2e2648a2902358a18a296558c59ca1af616d2ce9e8b397154ca1b5613617ed5bce3f81365ecb3afa324d1a7a2055b03953d142d597b04f2fc57a8e6189e83f8b3b664ccb722651c27a4993304f4a2966354515776cc4c49e85726651cc36fcbf0a996b59ca399d2c215ea182fd772e25adbb2c6cf8b38b1b9664c7143b4c51ca755890bf057236708bd5dc2724f4b71d33856513333e44cb59aac7816ec49651450bf6ccd50af13604d2645096e28a409865ac6b0628e56244f9650cfa7a33443aa65ac2fa514ad0772dcc31fc27a618ed0df8ad30c5b97e3554737cd309ea5e5fc0e658d6b10227c0c556d1336662c9b18614a3be67cb589b62c0a171c3b986e98684c496574d674f4c99be31633e37e5b89b4f46397f166a984f59f16d2ce2da6699337d430a99c20a99df59c2a58b2dc618366b38548388732158b2dd3d37c5146fb1e6993342c2c66cc999132dc1651b32c6a9bf21b3515a13160b596d316859651aa345452a6898ef87736614a356b295374c0562644d7b463cb686987362d6b4f4b709909e8f225ca506d1025683b881284c30a10b594250d3d0c3106cf89e90e63862c618a54f4b3052986324cd37c16542c7098e0fe2ce64d5313d18e8596e1a117150d531452da5945095b0ee6192ebf82696b1450c910241901b42b381a630d3d77d8b17d2ee34c37c514971a6b3b3e06053d29442d6537c998d333459c9eafe4f8598d50598963429eb1227abb81fc698694c4ad8d993d2b6d086a8b297713ee786fb3ec59335ac1a69e9391c21cac4898aca49872874c409bebd8cd16a16a3356d05b96a67c66926384c32fce3)
)
(br 141
(k 7 12 0x3126d89e8c48c336c71834c2cc7198636dbf0c30d61c26285f4b33466db1212e6a97e0d511327adf98b2fcb751c51c5f85f8649651c259cb738c0a52cc63d436cc574d5266594db4fc1d56256d113674d09712fa3125f4ce9715942ce5b57151418a5e8a914e30c58cc70eb32a36a5aa7a17d6ccb889eb467eb9213d51cb289314727e67ca73352f)
(br 133
(k 9 18 0xc99d714e2f8775dcbf9b314f3164ec27ace1770ee17d3d6ec1c61ccc5b6614662d931452daa193336c6cc9d8c32862ba5b463cc497d1a630cc5316106674c48719654eca18528ad1aa30461a8a268be8d993b18662d650995b43242642090e29461a8a40862ca31c61933b66cc6296e0c571c17c9fb16518c35156b59c204136ca8d529eae97d7241c654d3b0c35159f17b18a2dc6a86c59d18a604c5aca5c42ce62c1744b8991466996e2945c4664b895d2dc5295239461a8a8985f54513e0b7136428508852a4c90b7334574b698230c2a4a28c32942d6b39cd0f7b325858b594182b28a704bba650cc31b45143244389f59c192b39cd594284cd0a9132284a51863b84f8a90d0ad626cc796e0a710ab3943294402cc85714a735653440a52d6d09651651650d2e9825ad6c589b2dc4c81a5a113259430234b16618688c350ce54f4df0c50a118aad8df89f06b0992844f94630d670c36ec0a50fe898ba28c20b3e16d514c08751ab594624ca96b0c9ad6146cf963685674f459ceb9452da5c54306d8e669cbb85dcb5a7a314ce9bb0d8b120470bee3ad672d6764c136e59bf34e38ccf8e686f5dcb5ba61b605b9b6b397738c0e6315672cdb31771772ce5b53d177515434fc9998e1cb05b64ca71451fa44c970d0ac644d4f051b261cd3f13e2c21424086d1a244c29eb28199175652da5c4c91b5226204b71aaa285949d8cd142c59674f40a174da716562d6328c1dc514668a52047305c46a8c118aa28e50a14f5130b8a8a4f451408abea7ad0ac64fc8337c28ce484b862d3d394409be2ca58cb8a7661858cce97b28c618d99711995b4d4b2632644cce9523326a4b0871da11a164c6d8caac6b3a7a19a25ca2825cb31b62e2624c50a312636d671673626a59d64d3f31d2f)
(k 9 19 0xbf0c53052f18654c7280ae979472dc5f8c11aa6393312f2bc153182cf8b72fe08327cdb2261b31b32dcc318228c1892dcbbb6636d130c34ccbf51c1432dd3d27605b5436cd89266594db4fc2dc4f8a329e65c9d8bf0b098b382684b89b6898b0b662c25c5530709b133a4c4c4aca28a1b683dbf3ce2fa6259729eb686a5315c5930d98c31fa4fc6285c4c553d6d06656d2d4624a52c29eb92979d61b60eb2bc5982cd5d2625142cc61a7a2266d99f0354b37258f19a5fa8e698649cb051462ada19728cd9992259634bc4f53b17118b2c258cb2a7a29d5316d28a2ca604da9950bf2953d30c4ecc492f0a525ea9862986cf8608c519709b6ccc919509b059ba626cb712cd50a918a32e21a5c4c53544d87f0b3971352b697b3820facb8cba7a1fc1ad392dd6b06b19707f26c0c515c4db2e1fd6b4bc870316b2ad6728638a51313164bce54f40b31cab58a14f54530c145043952b28c0a7a648ed0c50ae618b765c1650eed58a330c7f54c0b8aca0dedfaf6186c48d6039440acac498632476ab69da266f89d8e118627c2bc62c6197e31227c618b195d28aa98e9aca6f82bcb713e9fa7a1b606197128a988d50db434bf51c3f85949d96e624145272b596e434d50768c92dd5317b15e16e9d95330cdf44ce3)
)
)
)
)
(br 105
(k 9 20 0xb29ed14627c5bc25c549b60cfabadf98f10b5bd670b1ace5ecbb99d17b3265dcaf1b32da59459cce993624bbb1e27c19a59c6d91328ab6ade9c88586242fd774e485b1ec586296717e58c594bd9b32eec7ac2193624d089f16a1cabb8628d48e52cab38bbb16a2a9e2ce62c2b49c88598f2deb39a9316a29c51a12da5845098b65416e514e159467c38ca2ace5bce54f42c231eb68c7b66df9774cd170e50d6314638ce96145c6d8598899613144f4b5624314a28a29c2bb8ce8c53ce61a8e18a2d4564c48db27a728e30a919a0ac93d25d77186a28d98c58534f41ad4533a7295a3666245ed6516a5b82b662d7711a30c50a7a574284c5aca314a294f46c56c6296502b47910e28cae8e52deb38db514152568e4b1e3353d13d2ba70a16678a287254527a2d667cc582baf69d98613b30cb731e3565ecc58c52b226c0d2674e52b25b8bd96d2ca624cf16532a9e84f9593b42dc4f4b699e27c2ce6742bb7e2b26796f30c3944f4c319e6c4acacaa2837ac597b30d4745c18b1a4adaba31433d650508a3050902e498615230407359c4b942305130a928cb70c5b82734628c1565450c52b23161a9684c5a8a5ba9e36e62c5080ba5496e32c608c351472a7a859be316584b386518f36c9d8b7865384a7836c7099a9e8cf0d09e32d6385671b63963444096f039aceaeaca5dc65a8a0db59cc5b2a1954f4b29710bba7a2c27e9652e232ccd2d4f7)
(br 95
(k 9 21 0x37ea287eceb85728ebd9a712f62c6ad9f1ab2f603db309e945134cf95e618618dfa8a56d63196276764e589dab629c585771bf1fa13d5bcb18b18c54e52f1d309eba6598328a5204df30c27a62cada5e4edb33ac4bc0fd25cc331253c4346247292eb1a2e51cdb19e18b276a3830cc49be594728b52cc33e4eced4346fcb28c313902b49c8d232ca918e2cd4519a6542b46596ab685ecdf16a5b89e89c96a2345b86d84f49716a5b88d395890b518e70a2e718679630e50e556ce32ce09730cb2a8a3ac62cb385bcc59d69e8cb19e9781d6979b638d4f16d16e384629bb33e2fe62cce9c6a3a3613b324708cf21a2ca4e4a79470cf17a6247e8d25c4a5070a7a3f59517716651cb88c12d422e5946f5b359cb18cb514f70c792f5ec28a7b8db5b43b4328a53842724f5b51da1ee30cb50de96f27225cc58608316856d514729660b68b2ab6599d9514708ed059af672b3a2725b47094732a2d472a1a0ed4bcd982ba759322944e8e536c4ec5b4a29863565b84ecaf324df315130a39b33f451cb59771865a8868ed1bb31652b2a07e8c13ac8d95951c8b98a39533)
(br 75
(br 255
(k 8 17 0x25e53c678df019d1c49cbbe53d2f3ac8b8cf1c619d3ee53d2f19ebb8674d3843366718eb5956d12f2ce0df2ccb398b4f41beb18e353c1d6c98e351d891930ef99329e979d637c719fa193113146c598f0d4b166dcd0ace0c162c685674f4df0c5a7a0c5ac6584b6b4263cc99be3f52f05096d27a539c733c64d6f1132ce62c678ad9b30e662d2f53c0e5314368c337c53ccf4ec99a1634e65c53c29e979d633c6f8cba2625e5c4ad93d42d930c9b3a43459885ba67193b08999f2b2a28c99b5382978a28f68cf4bced13962465cbfa762ca25ee98cf3829eb664cc5dc9d845c7591b4bd8958deb)
(k 9 20 0x6754559cad9614bcae889875a5e31c67aca5dc33262d451b651c1d364cc5a8a1d4e29b532a27244cb54bc13911ca7a5e33d7706f8cf4e4a7836644d9d18a59d99515655b462cbf95d2ee0bbb3aa29b532a2d4755c55b5c115b1d644c6f8e99cb3423acc98594db38c38c6fa269c86acc995b13662ce51b1332b2a7a22e574718575a12ee56dfd13d37d476246cc09ca5e61a2e53c594c4b2678c999b60b73266cca7a5e758e33f438c77c44c51b16316b385842a58b134cfa7a6f82c6b3871a7a6fb1e13d29c3b96733c62c394c4857352674b096d684bb84f56d64c2cd5b1ab18b64cfd4bcb7838cdf0d999628a6ccc79a118b64cdf1fa978c5b3e5bd3b19f0b6a8ab193b2b63126cd8b53c99a160cb820d971b653d9314615b5b4e098958d2f3ac1452dc629923943ac869da8986254f15e1cc4bcb316d44c44d652668b8a38c48b710d53c4fa2e718167514629da97897a8e4ec3666acad8a544c658b694528cb19926f86d8c49fb1b67196306d9c68d99e2c60ad182675990c55c41be899cb59c63d5b07e9b13146656753c44c5b8cf5bd450b186d37c598e30e333d3b0529be36ccb867d6359c59a7a4cd0b7ac35269d2f19319ebb8352a286dd9d34e6acca9632ce64cc54bdb30cf1b30c337c67adab285b9b30b69a933a53cbba5e38c684bba26342b3a720548d1794e52ca2353d0eb1c637d476242fe15ec99e32666d8e307dcc31b66cd2f3acfd0515a758c2d89e8a364c312c59612b659c9da5e33c58cc495b1b3312c597753cb7a160674cb94f64c519d316d58d2f3ac0eb4bcb715e5bd13057b2644c99a2e13d2763f46da5e27ca7a161892ca8b90b38c44c7292f0758a31664ed2f3b4326a2992097b265bc51a8a3569d8b3a7a859be1b638cb185dd633265bc71a1646ccf7ae13)
)
(k 8 17 0x64d4528eb6832ca916371d3d0c362c64c9f29e75a5e1fb2b65bcc745c16e78ccf93b2bc2f6669393269796f16536644d4f3dc324578b70b2a2ea79c62ca4f444c3ac5bb665ad2f0f72de1655ace31928b9470b31a12d6b79ab08b8be718eb28e619be2c60b358cc99be1451be0ceaca528b564c32697b66e386d8cb1dc62c51a9e7b8468e116a7199e19e5bc97829eb18f0ad65bc19e53da15ec6759f0a918228c575a962c67d595141a758c395ab396b38cf9a13122858b4f4df42c53d33)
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
(br 105
(br 175
(br 117
(k 9 18 0x1a22ba3144d8e51c60fd1363b471aea4fb2e1fa5743f5791da5383f463cbc9daba87e88518b4f4ae97d3943844398f4d416a6197b1b66283f5752ba4d4629320fd314314cd98f2f2769820bcaea36cfd46cbf09d9632fc15c1ca9e94e2fcb50a917e2d44698a2845c84d4a92d22842ea4f48502359d2fd352f43845e9352e2434b50bb9732ba624a3aea11a1b6a98c917a9a9da0a90a21e4b488d1645a8b119d17c2341e4468b12145a84f4a924ca70791262723488d16a479ca5b84e44689897a2e4588c94d42fc2fd39172284b50b697d4d42855d2ca628574b2a727293226251c37e428c92fa9a85d5b92d24f458aca10a1bf27a2c4851269a9592344ec9c9592ca5d4a38be88d1624ed353145949a85b5351352768696510d2de9e90a4e4b509e93921c638ed046865434c58c098b4c5351751394f47689e8ed2d4a12f4c1036ced2daa396546ccf0c10c12862d89c99163c314c909c8c12f46448d2ba42829cdb1863248f1960aeaf2ba9911751c42d2578a1067cba9652c4970ce5a4c5067304284a736c2ca4d49318627c6385887306e2bc4f88f36cc93f41921924d982173324fd4f44f48d827214cb112a23c538713f40e258895264c3394ef)
(br 103
(k 9 19 0x2b232463cce8ee2a4324549c6668645691c658a4a0cd3222f5254e46d85749c8d515a19d2a5af494e10b50bd98a5959d06284cb42ce95d0db595392a67285b4ae8a90bd98b6756537c2846d9822ba2a4ad0cd5d410a3f8c12d45e83f8428bd23ce54f45f463c478854d423c988c910a0c91ac755310db31e50a6a6081862645398f1929a982768ae85ca6a2baac85f4cf959574ba862c9c8856ecc78b94d4c1314272574ba98a09897a5942ca6490a234c14f4cd0c885ea7a4795917e2c4e507699d4f41626cc5b19230431e3245c8f247a6a5e430c34863d7d1c69e863d3d334e505097d2daac8b126a5d46698a5685acc0b426346d8b10aeba230d790cd3025f5911912fab08668ea9716456519d31a5f4b28c79792ba634beb429c867d8d2ba2ba634db2da5d55315d18a5d435e5b55d2eacd89d9621915e4c351c2ca5f862cc5142588c91b69a85e9a109db3668cd995306099a2a4728ad366d78c323d3d0ac99f31a584c8b3659416f23cbd1ca5753d0c154cb8ad2929de0a736c39476821d9b162354574e51da5a4e351d1b)
(br 187
(k 9 19 0x2ea4f40912b4548a718e4c4931820bf4d42b4a18cd1824f4beaea4fb760e5334c89595e44c44c4668fd4f42623353d59466c2b49319616298a6a16512a4d4a73044f4b28c519a9d9921ca3b431cad0e226a2ea3949a8713f5312f232429cdc83b5d32ca4f45e9315d413ee98a74d4c130c3243253521603a885324d7a7a58c4f45484399b324b1a6a768669752a662881d351533b4d52ca086b22be9650cb4f421d3513550ce513d286272bc93514319f4d4c93bc2722d4d52162ba0aeb769e9335d42fc574b7a7a16ad5a6a58ced0ac8cb10a6042b59113d5f5351aa7086753926a16a5f4768d54345d4634ed0b527a9a96550ce515919a0cd16d4307e8990fd2bdbb1ac2f44d4ed284394713bc891751723942848698b2ea7e85c9751ca6a89a9650ac962254768cd3942e29a9652e54316d31a575530768b91c25942e4e53f442c448e89c22d4334b797d394ad4f46d09e943394286728d51fa3bd752cab480b57053532454c5d535354b2832d3d15d6846a8ce93d2de574c0a6a728658ba98a334728aea36778394bf2263325b53d3b53109e9754d4ac867c5aa6a6490b17d0b099d4f454d435d42ba5d4d0a7a9a9da01b2a6769aa1aab28668a1a7a7e83b49aa6231474cb28c529cd58648b138cef30517)
(br 152
(k 9 19 0x5b8c92ea8686a8c50c51752b4d795d2c4644bf4d40dc9929a8bf2b4594cd4f40a199a2fcba96eb285b8ba99d2f4469814d46fc668bd0b60b11e4644c398b594c48b51e75a4b719609b15e588c337d3d1872ea604f089ead25e55d3944d4ae8b704916e2e41124d99a27a508c537cdb03148516a60432c224d518a668db5b436d5d1d51f5192ae8b51ca6253d3b42ea6f8cb1023241823297a1920cd324bd214468ba846989304950588c096536d6d0db192192608cb2f535054d5d2d26d85a4450ba17928e6197aba8304229b62e46fa6a7e85f95d0b697136cc893d1929a9da17a3224f41622a59d30e1a4df30c769ca778394ed13527a1aacf85fac62ba1aa394b299a1353545a8ad19a575750ad16a0ef1be668439ca2d4b113227c76a7a2a850d0d17b3025b5352ba2dc1812fd6d0cd574ed2242a66a8bf1713029a8e519f1caae8b49352da2d53d7051738c33a33a30c6aaba729911da2ca2ca6f8c31b62f4117102b4962594322624b12ea6d8bd11e32ce51da9e93305f9aa1844693d2ea2ea72a8e898cd8ed16a354729650ae8ef45c7296554d1b)
(br 180
(k 8 20 0x4356d0e39af37c71aea2d40d56350d39425cc58cdb02b2a2e1be0db11230d2566c4946d98a62462d65159394ef066aca1862c4e505f9af37c16e3f5651862c46dd4339436cb29ed19f3666faea2d5170b2a2e718728cb1992c634419d1b6588c9335252ea1722c4e537d0b10b192638b69b324a17a254c30c3394c4832461b3ab29de9e86dcddb0267c38d750df1deb6aa61021421924f8d1494478d51ca31419a33e564c90cd17a6da4a14330c32223d6f5953d1593142b4e53bc5b86297e08f4f45686d98a355134ec434394ef4cc2fa2da448dbaea7e8898895743f45e889845cdf50ce516a9ea8e266594c095d0aca4a2ca664569751a24353d2a627aa19be31c4f4baa8e21a50ca391324a314859b60b29428b9fa16f27c3343893d19237cc313336ca98a18675b32869eaca1b651d7513b13b594c53bcc1)
(k 9 16 0xae9da46cbf13506490b25c5acc59592265b80fc2d44a96e8697ed7812c4f59b27c44cba93d62466cc491a0c4a7aba8b554ced14327219d5d5352ca574629aa18a50c6685a9892869e9fa8b82fd2518a3b4898cd8d50b29422c4fd45cdb0ac8ac8b14ed251654f43b49e89e8bf4d45949c8c51aa4d41dd43216d7a2e0a113e42c86a7a3551337c1af17a6184f9daa380ea668db3b5430c333a31ea1a7a1923025b48d0bd1b61da5f94219207a2f4be9b64785097d0fd1be324c31ad3507145e88d3349f1621ac07e942ba8c92546c42f88914e6693d1a72f65898619254cd78d588f2666844cd5327acb9b12fa6da4a17a5d49e85099a19a2f426a4d86736c6b1c6b2866ca993e26a5b4548d78ae9752dacb9652844e49d965172be9b61531b625a2e234594329172c4c53bc13957462435e9eaa6ba85f9132d4574d515927a9aa2e46c29c6a850cd79da1652853d1af4d436c668b74351713d1aa899be286314ac8db2366383344f46694231428e1bdaf36d172167e8584be8c69752fa2c4c3070559674c697d1fa6da4a0aca86618db312b6830c6d91e192a1a7a1421d46189eaa67688b8db1922de29c4493930c588d7aa69a85b4be93e4ec24a3f4b697d27cdb16262826ae698d2fab78b7a7a0a1b5262d6f1ad653bdcb)
)
)
)
)
)
(br 185
(br 119
(k 8 16 0x12526a678fd2ee1171e62e4588c11b6056aba6e48932267a6a1d6998a98c11b62c54528467c234379822f44d44d4ae88d4e4bd99e17a758ac9b66289a9a90bd11a1bcc11b63ad43051c30cba9775146dafa1455648d31428a62aba4f451ca19451e622e3ce5d4db1e628a5759f314fd0aca8a5745153d1892a6ba9da17e0cf514ad9432d2ba8bb8931da9e9ca388768cd3265a44d45c8a733c1953f56d2b2254be86085899e928574498971ee36cfd1daa28769952d29982555b18233c2f4db4d4a11171e62a62de334f3045bae67c509863dc30cdb304494619775a430ca99d6a184b8eb19e174bd8cb0b111725c67ab20c33ac3f8a712e4a83f4588833acad8c314e6d98a648628769593122c4b49335d454c36c679d656c56c678f74e4182798cc99e18a6db26a286185ec679912fa61a8e2724cca39695ac634acaa69282c4ad8ce8678c32fa32d9f5dc56cdb2a63dd4557579)
(br 103
(br 133
(k 7 16 0x608be9350439522144185486922c5d17526abd98a16f5b45498d2d429c6286289a91a2c4ae9166a8e997b3222ba12ea2ab228a28a685750e2b38c88aeab22c4549452cc574be97528a5382a44b95a214c508528aa99ca3342daac8cd19d19a16e29c598c53221a16d55d064dc32b457afaac9ca9c86089c96a16a2e45699a05f2bc5e8771b916ab383594e10a2c86688517a599ca9e82dc6693928a538c536c564a2824a508a73342e95a354e1)
(br 141
(k 6 12 0x1c4ae8675910d79da3ac798b78b3262ca96a2d6624768ffaa6ba8a98db16292817ae896254c599ca9e80db284ed1664c4a924a2b45d4c51aa0ed1ca5ec798b35644c4db57545)
(br 139
(k 8 19 0xba28c7445996230cad4d44d45a47f2d44d4869aa13d2b24d864d3d2a6bb8868604ca96a26d3d1aa1aaba824c5f3526fc6aa6a1aabd82cc42a7a174bcb1259daf159262b185d44c56d4f4b18d516337e355352f2cf866cc4b16312b389ab3eb79da19a1392ea349da6d85dc518b72a65ed3d2ea15932a9c8568a70bd2c461a7a51c2dc6aa6a27a4d4ae981115d10c49952ba9c97528ebc8565392ea4c5633941c29e82ba234dfb66304b196d4e4ba947354f7)
(br 123
(k 7 15 0x434574ad354c686d8bb8548cd6ccea8234cd1fc6096a2f4e28a98cd5d438466a4a9e80bd19a2b5d10a121cbe8b366c36c5e962928e498d2da1367255d1826aa72046989182d796f2d45e9751af162928b69aaa3811a31d5d2726a97727a2d545)
(k 9 22 0x2a631d351423245d434ea993917e2dc5ca6a5e84c8a109c942142a395313d62cb19792f451c4f5531722d4c949430449427a608b126c5caa624a27a4e4c166d0d0ae96d0b29c8bd058a6aba89c93143451c234be8a988d1745a90d5644e4a394616f51c9c9352fd2500f4429633053567cc50bd9926246184d40b92053d324bc90a13d215452722a4b503257510a9e8325811522142b25d4ad16a215530c0a7ac4a6a26a9ca1a0c34d41623aca90c34d57d10a23426aba8bf2b2b684682c4a9062be93515917e4c4baaf6ae86bc6191a5b5390c92ce2ea744648a93129a95905f8af6bc2145a8a156539434c5074559322215392ea1162ba30c869535d41422e4813a215a6488d2d53d334f30ad2da1cd14e459695742b29ca1a15e24c234b68745af32256d0d18e4385c50d79d3535466c29d590bd2a6644a327a08729c4d8a317a28451c518a128aba8508a314e21c61a7a096152cd97e60815ca91824c42a45e9420965f96e1595142153d02145a9452a41b50d2625f8548d516a538574a293159cac8cd3144f4186b695d2b29a9420b3afa5c45c5356fc6bcd51450576bd9b0c8ae30396f0b8a62f597732ef390e0c518e548b7126062aa65dc3148d1aa3b8b62ea514ae8d22d415a21d350cd2ba6286696a2a6574619472a4a10c513528e4f4a10a12d45688a2ce2fc9e95d1c5d10d9a8a4c48686bc61ace28c66a72bc832a66c8512e9e84398b59c66822c5f077314538c890d1522049b19aa98508c55dcc93cced06748b5640b4628af28c9e821d9b1462fc9e93502655933e4f5b354d2508d16217512cbf2dce509e9352dc28c438bf4942d4e521a7089c88685753926218a3954566c6904949c97a4d80bc3f28427222486a4a304b90378c165c5094605e8ee5096e139314a754c2f45093d21a304214b72c42fa0a14e50d3142ba629894d49e85e434b121915e42daa676851ca9aea0a12fa9c947314cd3ccdb)
)
)
)
)
(br 123
(k 7 16 0x7647e90d3cc3f44f47e90d54cb71c70eea38869b60fd21a08d1bcc13cc3167996e45c6db5e22e51c6d97d09e8fd3cc6d9533ac565cb22416d51c9c9fa495a10f364c3247e94727a495690514ae8574c967d5328e6a8db4c421c7097522e5982cca28b55dcb48609452622eea3969354758a282e45a8c119a9e90d1aa1aa9c8ae939515d11310d52622d54521abc9e65f85a94524a24c1754f45aba25e49c9453cc7f)
(k 9 19 0xe58ee1e6539d60bd1425b89e9753f435429d6f1527995e1fc2ea4d49e9da2c45e82ccbd10a2ea3846904b2345896e0e20ed2d43b4a12f25b85d4b88e27e8a330c5dc3ad6f15233413d2b276935284988d50bb9424c46a99a0cd5d4a298a4385145aa7a388624b7aea35ea29bf5e4f30ba9da2f4728fd1c24f44d4798e56441c2314bc9fa4943f4e517a588768284b497d2c45e9fa26a92b3613221cbc8b730c6a9b65f82b47098636c6fc348a11c22da514d501a46a8b521ced304bf030c7096a2f4872ea354bc9452dc3acaf44c09a8bec5b4219a3365658b059c63b365653567cd089a88d2a6768ae876a6a6a89e9fa17d4d46ab2609b18ecf98b36cc10f38b54f499ad210d624bd82dd9d0de32d351950a99813329e8cd5b44d55d2f27689a9b69882864d59f3944389a8216c5a7a50cac90d322728a1959272799121e63945d53d049bce142859125bc1ca9e97551c99ad209337e9a866a7a51c16aba886ad2574bc9ca12629c4485b9ca6da6217a4d46481dc792d26a8df96d0ae9fa4345a92a14632c7ea6a2ce6a9c25995e19a42cae8c590d1430b262c8688739479aee10d112cf819a56b7e728db4c432a684a3935384429661533b421654cfd18b3b4b31ca27a4cd6913d13d1b69a95316e179624bd935395315bc7f0625351a44d4ae8ed3546244f4c4b564cc4f5352f210e10e5090d0e22b2b1b7e018c1b1fc998ed6fc6a966bb82724d44d5753b45f4931a43cc51c7e8498f34d5af234234b71af2c436e9a9392ba6a87690d1fa2c46a9b66085743b5911475d5350182ceb02574e29da11a2d5950cd5d53d14727a1aa574ed36c7f43357508d574b19793953103347096a394384b34f4ae9335a42c23822d47eba2bb9691820628d53a2988970a71262c46a8db304874d41aa3947090e99898ac65e59f2fd17)
)
)
)
(br 195
(br 180
(k 9 18 0xe11c63367ba7a4cc4349297150c5f8b2a762caa785b59f0e31c29ea8e28e5f450d3d2ca54c63c59467d5325d253bc0b89aa1cacaa868692529e5b4be8d988597d49456a7651c2ca429610b20e15942dd0b02244d8e25889130c0b26450b2e4e50d123439464a4a2ea494ad1654353d0635534341712a66a88518a2dd0d50c54d2516531a704929311669d8e29951ee5f547022e8690a192434fd59434442cc90ea2b5254f5ed37c1ca858f728e0f316ea197d4343366453b59445c708eb1ee3461976bc735310e122e86b620bd7b4de8b56247e98b59446cf3825de72162cec782fcb73351718e32e79c2c457a2e1622bd0b10b2dc17d2ca3b8af2c4c30a7136708b099a2b4df02bcdf30cef3953d0c526250c9e9d51434356d09e9ee27a37ccf94366cb284ec2fa9e8db394a797137d0b495810c4977434928366b296b63cbb8394af16563d1716b22e42c42cfd0c48b922e6d8b70a71c22dd0b3941ca5f50b494df0fc8bd1928b8b29b336cef4f43dcca94354ca789e9653826245e58f0be99d44c1eeb28e53f42166687090b39456a7a21636d2537c3dc89a9e9d81625dce538a9ea8ec986559f10b16b2166f8bd1de1891ee62cc08c09b31ca859be1773f4859813128b8b58db22e77aca0df36c5b90b4953d19b2ca376bba9e0ad1b621d038e1394354b290390e1bd5b14e38c3943846a8c913ecf868bda2050b0c50cf9b66a9653cc594a784a86d4cc99562c8918b32a9899d2f259cd50bf4f42ce5e4d5494f74ec3845e4b69af38a65450a2e1ca7582e46d889354f70bc97e67d130df0df2cd3d51d5d)
(br 117
(k 7 15 0xad93369c5b9b627cbb8ba93d22639262c3f4c0aee356c4874d3d226df86d913316ae9792fc284628c93165e59f05ab925d58f09299f2d4ba9452ba5e436cb327c5e489b26a38cf89a93b13e16e5f97a28e0b113567c9f0f32fc324bca9eae826a225c1172654b288d185813f42dc478c91e6434b53dc63c31e9296513e2c4a298927a14525cfd36c305770a394557454986394ef)
(br 173
(k 8 17 0x3b4718ae9c236d131e62d632eb2876b124464f4dd9861b6d38314db18f34e4f5891da9d8e48e39fa18a729631c714558c71ace396ba8cd0970b112e36c629ca30464a260e544ce484f96559c9aa7616727c6897517532a668579ca9ea1618a2da25d67062b52ba8c106b0df98a0ecefacea287e9674ecf30efaeaa39be1b62768989a9e6a787248995e27c3cd4f21663818a2f53514f6ecdb1a91be5846a4bba6a4cc33a6a4c35157509f0af36c5941be6254714766dd330c1e7135725d323d774f4ef)
(k 9 18 0x1ee3bc8d9390f716567486ac21ee44d4f133352326e089aa1a6756d058445d396bcc994f6ec85b1633e53c2c2675ab37c67ca394f1ee22e3cccd9be0df51437d25324bc93e0ed0df1eecda8a6d453cc5a6a4948d037d6733a9a89eaea58cbc8fd6241be3bd3d0cb9be5747ea8a1be9a9860cd37c63a161b63cca393d0d993345ca38f32343a6e393e0bd4f4316778f34d4a28b530c5749e827a6f98f59ce699d4d4172b3aeac488b8cd1bb0cd36c619726acba83bccd24a1de4e4bd16a9eaca06693e2dcdf18e85b5e21a2d48591716528a5d4f308b98a5d4a294f3b414722e4fba66cc3349e8509925e4c31e677aee26a32e51cef16e31c8b90b0c58bd14f57462cad4d429e9a9c928e7e82c59b13e5952516a7b85e8ef15a3b43bd4516a9e86f87b9170db33a7798b4f4a793918a51ccd0a29be45c7ba26c998211727c2eac49652fcc794f05743b9b66289e9da1e645d0d0c521a669be17e3349e8c911a5e416267cdb13e62daf1e67788d867c5197e1fcc78729452724cced14527271a2e2ea434669653cca789c93d3bd7714724a42c5dc77a7a2ee89b264b82c2c496d44c16a2daa2815aa2b42708b70b516e718db2fc35651c7190b6bc9f0bd19a32627a334ad02516a334fd384af45c2bc588c91da2dc8598e0e12dc64cdb22e0c91a13264cce10df99a6db5e4f84d4928b5384bf3dc0cd3dc4fa2e26a6d93b06d89f0cd28a8ba7a2da2c53528e4ed931c722e1fa2b4728e11dac488d1451c97bca393b66da137cb3)
)
)
)
(br 200
(br 180
(k 9 20 0x778df6dcb8a8611a50c50ccd17563445c36cdf2dece864889172174589e516f37c7b8268fe8c59776659d50c6d4268bab3ab88e29ca7eaca0da7544ec678b722e4285b8cb08a37c3168b8bb9de4299a09316e448a110b324fd18f0ad33cc98679935dc42c5998f62466cd999d2c21de7e8ad604224368952c208a5699a17a1ac45c77b1e2cc2b4cd5bc2362b4cf1fd19d3026cd8f45c851171960ea31631242b8a19e5ad656cc3122bcb119a2b5f50dd9d516e588709a20e12c45d18918656b3a10b36c6794756cdf3943245e96504a8ad2c2da99a5bc2ca8b85312a3cc758d9b7a428ef8733eaea8c4ab6394b50718cf8c33bc553ba3321de17a568b51540ef2f5fd0cf22e39ac790b395891173f5b70b299a714a38ad05acb115a7e8568b1624e51a26faea9e84c468c754c48bb9f1734adb6e37ccca7aba8ad9aa6556d0ef11b63c31e6fc588c7aca37db30ea9c166d9d0ef394cf11b2dc618d981865099a3447299d37c6389542c1ca3dccf2de19e30c649deb58354c096f0ad37ccf0bd3f43242f4ea97133c23c2e24b992cd86f986778b30508b32f45a8d13ac171186668d537c598951a22f50b4ec2cc3446a9be3365bc5e4c596f654c69de3ad53037ddd1fac586a8eb0ef37c85b1aa78f68b7aa65ac6190b4cc26ca799f17134266c19f27c6d92e778b31d69d836cf76fc32637cb896f3bd5350d2506792e1cc33c8bade122284649be0d533c8b8df0df142c4aca6341fd6d1ed362564c48674d8b663843845c9fa17a4c4c58fd62565070a2e5dc679ca0d58cf17ac4b6e0ad142c49bebaa7a1ee5bd3319f2ee60467cbbade3cc192564f316e33e5c55337c638ca98933e19227dbf1bf1fc6fc5659d37c7b4c9ae28b8eb50d0d)
(br 117
(k 8 15 0x728b2af26d8509e628a0f49a85c9924e4868e086b0509c13162995b4f43165f8b94d42769285f8a116a5ba1a5e8c481a9d509a6645ea72264a2829c5096a265753b42345142f59d264519630ed27a1865a91e0b15145eaf208d3121545aa721950d394cf1791e62844f8928799da2d45d4a28348b5494a10b51da599792fc1e966d2526a142324b50650a1514ed0f1b1e728a29255e4cf51c13d594264468c94d42841a4b8b360f4469654942dc599254e46597a13567ca784d5b533e235811355bc9c9fa5142c433c7993b6cc51c54ae2514b53dc26a2bc2c48d32419236cb88c32ca929750c91469a93d2f45e4478c3394ef)
(br 173
(k 8 16 0xe11351a25e4f31ca36c718ba8e528a8d84f4768cd36cb594f27613e3441525e5453b4594cd0bf3f45d415a648d14d50d3cc7189d9b329e5b4688438a29752c4708709b67e82b45794f12e9a89e9b67289e99a858284ed32e3354737c46c4d45e8ed324bc8b316b53c8598e28a1623345e93d0d22bce51352ca5142c4618af0d2729be21a13d3b41ad0d2d4b2859ced5142b45aa6a798394ad19a7185acc7a7a5b4b28bc9e653ca2a36678a387e8bd2ee9a85dce551417a0da649c1074cd9aee27cc495a334cf09d9be61a7a1bb33c618769be518768c78cd1927e9b6478175324ad16f2ee7ea6a19d2da53cfd594668ed165514a10b2a8a177514e55e4ef)
(br 103
(k 9 18 0xa92e229e27c8597516226cbb8af4d410b23c469527a4cc81949f16230d353843840da5c4c695a9a97524a4e50d056a6a5c821645c9a9452a4e10532de7b8549e64e4b501dcb717445c23c49946272224d09b50ca494bf23429c6f8a3434514e28a392228a0d2234db90d45c7797e0df2441bea28af21a4d44991a518224488ba9e84348d13630c39a2ce5645f8ef4e4c9a8a5d4691e4ad08d2ce23c5988d92503d0f29e83cace2ccad2645145e4538b31c1166494368d2858349de0773ce5bc54a8ab385395e434b10af2ce4340b12bd391528591b2d4e50588c78c93bcb890b16e9a877aca0d259463c4b97919b186de8d9aea5c4ef23642d250b74345a89a93d27245c2b259d391b645c5b91b2ca0a62d49ca7ad9842d3910b1de9a96527ace9ca5e819256879a729e83485682dc2ccad0ca3b90d2c45ea7a53ce508686bccc90d2c45eb66724655a133a9eaea1b30ef6753d21a174a7aca5c4cd0b713219a4e4f30b71327184f4a929e3351b1170ad146264ef06d122c48c308d0a30aa4f4a91c22d50d29e728358b31421be65cd98cd9b37b4b8b4238a5b4c9b1613e3aabb88d8d2284991772ce665b10568ef2a42f63bcad394186dc96a9ca8a0668e55ec7785a98627c435893429e8bb99b16a132b886d1be5bd455d4ed)
(k 8 20 0x13b0ef51c5b8c310e28a7b9632160e14d4ca97516a3343853d28a32a769420cd366565d91fa17e28464cfd514d8b8231e11430c71863cbd10e26421cc345c2f50b3946649a993276b29456744e47e8f71b10b71de1e622b6e0db9d5814dea2e4f53963c2663b47b8b14e45b14f64c2f461a16c5879851499b3e0f315e5383953528a5f9c71457042bc85b5ed98728a136a43451565266e9979085b5ec587289f0f31dab7b268b8c796e0798beb788f064a2e42d9b1456ccc729e31e31627a4d4c945c674509e616f514514e55e4ef14558c970638b728a898db0ad31246cd08fd26651ca28a28d98a332a5ad773b40792b49c93e2fc5b9c61fa42c669b68b8684c90a919a19d4d45a8fd28abb9c20cd27cdb3dc1cd5bc6d84c8569473845a95e8b8a397133a13536c899775bcf764c4d421a728a1193334db28e4ec16e9a8a29fa2e46d8cd45c1473428ba8a394ed37cb3)
)
)
)
)
(br 205
(br 180
(br 158
(k 8 17 0x688c93cc6d8624ea9422e468a2e33c1d636c71982428234dd86d8af63cef21645c1b6608cb3dc3dce12f46d4ce9993f463c0f31c6678bf1de60862cc09e622e7190a23c3dc8b9fad799a1810709fa17a30cad196578f38f7b1eb7862cb38fe334ae97e1b379d3145c2cc8b98e56c2f41777558f1c65695b33c15a678c33bce50588b919230450a162b45e8db0e53ac5bcc698118f1656dc618d79b6479433bc33cf74945bcbe9b528e1fa6c4b09652b619e9299a1b5081594608609d62f4cf1892ca5b47ea2e4296a0594b59e638c478d0a4a3ddb337a67daf2da7f4b08b594351c14e42c19a2150d33cf305e8db19e33517394102434cf126718218973ac3aade97751c3125dcd9aca32cef6dd75)
(k 9 21 0xfd1aa5b4db10d1fa75c77b167b8c6836cc11921fd6d67c18b435951ca635670bb8c938a3955d009536cc11aa3250d3dd6553cba8c69771e5304ce87b4c08df3dd650b299d12a7799f1be5c5751710f2aca2d4cfb02136c98324f307b9b6609be19a578fa8ba97137d532ee2ca64cdb89731c67ce31672ea5b43dc5399f29e6da2e86845d6521a72836a72c6d4df1de67cf736c7191b18692a8617e03058b2b45eab233418f3341822b4cd5658b0bd17eb099e192619de097324608bf1623ace304b9922fcdd9be59c18223c5e9de37cf70564b3aba67419eac8c3192344cd37c5ea161be18b31a42cc48b337c33ce31c224d5d17e19f62c2bac598d17aac8c931e7b9aa0628e31669283161b4b118628d671e7196629be858ad9bb0e2059494cf3bce50494ef29c2bac5835ed9b16da8798ef402ce892a86ac831667a4a4c4a19eeb28204cd09704096244ace2fa594409e609f1926a97d2ca494d09ee1862fa24a654c917a30c4ab3e3dcef3f53b03ac4d9b65ac619de4348b8a78a7a4a0cd495813dc72a660aeaee794c79aa2d432a0d5714cab1260435462b1eb69af0bf56d9f2fa56436a6f8955d45f41d62d5b75d46695939547)
)
(br 173
(k 8 17 0x10e09a18a4d4fd1ca334799be18a6ec5e9de10e3ac7999e04ba6a77a6651cdb06283aad9a162fcdf6bc65d6f07998a2b45e9bb0c515a18a28c6bcd0942798e52166f8c74d43ac17e27c679dd05675ba67fd4716f4cd750af0e11ca25c668c10e50329524945a98225c519d6043961334b50cd594a29e66789a8e50db1864ec7685e93537663c7295a32c8f0b277a7a24a6dc36625cad146728b282de66aea25cb2a7a12e5bc57a8a798d98af12e70cdb0d79865d415a1bc5886d8891522c487196df8cf12e63db30c517534212ed485f85f2bd353cc63cb79b70870be79a766f84ecc7b667182bc9e90d1da798e331d67)
(br 117
(k 8 19 0xa115e69c3146f19227c7997709e9423145999f2de29c236264724fd67462cb68db514768314a29da4ec5a8b1304bf51c53c62d4504bac2674cb82da584c533a8695d18f17a7686758f3953916d2ba332b7a8e5155912518b36614eb08768bd102b6859476ada6d85e97e9cb7608f6ecd798914651c18a60ada53d9f1615d45b4704b696121a548970608a92d4284ed08f39428cbd79c284e090d0b523c30c8db5e2dacf8186f19392b2cb8e0adab7b7615225c5e9929e99e26a3164e4cf0b3162234284e10a1166648b93f432453cdb0608a34948697533cbd1652ea514b889d9712a4b53dc324c7863cae8d218e1365958f1465e89f0e20e26185e879325250ae8c949451857464a4a6291a1260c926ad5862935654db06d9926ec9c99f30c9d9fa4f44f44e46793b6ec5e98f394ef)
(br 89
(k 8 18 0x1356845145a8fd146bb93e7082d4669c2678608678c926a5bcbd13d1fa669b63261ee335a12ee19d5dcd089a9456bd3d0fbb6674c38c6d8bd13e2729981f92e26a2f86f15ed7838daf1892ea5dc68471b5e5699e2ca514ba94737d8b0f728e5d46ccca9754f5611b318927a3346cc71b5e18a3b49c9be26ab7b421a14f4cf59d170e305a9a145cca8c73b46d8e5038daf0e6c588715e5dd4705a8c52a4aea8a4cd1b1452de59c304db1c618a2f40791a45e9ca384ad0e4b1628a3957737e4eca333d0b)
(br 103
(k 9 23 0x1e53cc2d667cac90d10d272b0870ace2e46495a928ac9611a135eb38779b646c2ce5843662bdd50c7962aca72798c486936d0d31409cb1ec58c93bc8697a15924a9c9652d42c2798438df0d262879aca668569b31de434b28106539596cc6cd674e41de9d8af0bd2ca3fac20d995931659d3959486b3a728778e51a917e2ce6ecaca1a9c8584f32d4ed07786917a7687190b2ce5a9650b399918a435bd4956d0d799318f3269c9773cc1be284b387b9c22c45c8c90d6434ad1393423bc3bcdb2366282ba9c8c93bcbd49437ccd17121638c495392d45dc34817a8b8870493ccc51be9c9da0b39be2b462a161b62b218a794c48d2ae9674e47690d3942d436a624f343472acaa79750798530fe668c10ef2f43b4d99c90f31ee3b41176bd1b2163dca91975bd751c11525dc5eb6a5a8c586645a98226479b5e6746cc154c487111ed7a1a139064982674ef6bcbd5940d6568bd1de08f2b50b18b28c584c585a8dd926d7a3672824c5095a6643bcbd0bd33a72a4a1de3b43950d05e8ad39492b3a24a654b28ed5b5930a13aa2f44b98105b10e15a23d0b39439446a4ad0a7a1e724a20c5dcc4b1613b3bd974f4ae86498f18f6256115927a6543041be2d46d1521ee5eb7a675255b54713d2ce1da2727a4ad63c674b38c5152518579920693b4c10ed2ea18a394db37c1a4508c70d7b1653c5385bcae8a91a5670ad23ce50a92d45b47298b3521d3051142438b137c6a55d59c62c1fab21712de34aea16d2ce72c358971b462d5d36cc542c3167ac36cacb82272d4859cad186ce8498b117e36d6d314754b69da1da3146b3cc0cb9da568b50f3314aeb928d82d5253dd45)
(k 9 19 0x10b18610b574a29fa4f45ec638df3b407a6d97a0ef36c5f8f39ee42c718df4946684f46f9452c2cf8b09de5bd750d591b3b43b4df0dd9cb36cef1e62341be27cdb12623463a1662837ae0b1621ccb87ba9e2113829a9991c162c4e4e09992caa787ba8a1de9eb66165302664e4a6a5149e9e64cc564ba8f710b0e317e8b8c71173dd67175674cb86844c8bd45c19a799ee1861acef4f42ce3ccac8f775d4f07b92630cb974c6a478cec9e54d424a6fa76086bae2f5352b20f337cc50509bea286d972a788ba7a04727aee9891d771ca3b1611a1a45c5b321637cc4ac2cf83cd3d2660e59893dc77a7a3f5651da18107a1cc9ca1a2b46d8ef1be9a8768f35141be8b8c73149b0584a790e2fd1728e22e718f72d5af03b5bb0539d34f4bab1e3765d56f29e2c2cfa2e51c17a8b93b1622da62cc313d2ca5d49ab1e33a23c713bc33a7982b4ce8a310e9a8cd384f70d78f32bccf96f29e85827645c3f9ee31c5a99214516a7b84353d28a53d173cc18a5d4a2a2e51ced0ce8fd594192399394d433e6d4ba9da2c4c53bcc15dc2de8b8f719d1da7799f19f584a789a94506f8c91b66ed352161de9e9455b44d5af11705a9ee334e49597043dc8b8e31de5186d972a787690b13b24a8699d1591da628b5584c164c17e11a76a2e42c19242d1738c26a4e4a13cc4d43149a8cd42c4d4f337c494ba8c913b1b64cc9a835a7ad79de27a3cc3a6216d78d7ade3bd3d33e8b94729ebb8b79af33e1b611e9e9de51c6f8bb9175b436d4f64c97)
)
)
)
)
)
(br 215
(br 190
(br 163
(k 7 13 0x3f4cf9972d6bc85b96b0b58c95745493d7058b26a4cc2f27596b0aeb165e4ef2b63ea226ad98b18b2d644d7965c2ba5658b1b72de5ad791c356dc118b34233cad9e34d4c30ac96b19331eadb8215b3529ea6a0b34f43029e8e544cacb2edf89e95d39232a2bac596b33a56cbc99f3f462cad93d18b3f5c109eb1656d355dc1da4d472ab602a5b52d4cc8e54f4ae836d8b2b69a9660e113e2d53d1ee44c1ab4d45a8c51fa39476b16bab1e5e589)
(br 158
(k 9 19 0x2bdbf0a28e52cc649255ac4b9c60488972b41748f17a2cce50728b52b4cd18236c4e42a4394cd2b4e142c334b781925699a3329c96a19a3245c8b55947544e4b55142b45c8b54d4f3030ca93044b8b73121ca1523b45a9390ce2f4c112e33a62c4796e46d771390973b42d4c93cceb0db1651da514a116b15e5b8c30ad98b39476a7621a1420a11722a89731286aca34433267cc0982344142674c119527630d5b2b5351da514f30c116e25cc79c61a16649a89d98238468828468aca654cd09715e1862b45889756c2ce2bcad11e679ca859be24a25c6d8728a11b6384608bd42c16a509d612e4e4769e66381422b58b42c235bf04cace618e4aee5846c4469772ca2f46682dc4c8ad33c2b56917a72b3a2ca0e31e69abaa0498bf3cc718c31929a95a1d433a62c6d8e3594cd0e319e5bcb517a60862ce10c13cc2ee59459c71a16679caa282fc384668d097ed996f5dc6fc9f09c96a6641b4438df395893b51716b0bd13eb38d98c12d45ac6da4a16aa286053519d5d4a286698133adaaee16a1822d4a93322de9a9250d8baa3350d0c799733a6d4db1d65e8b39b11396d44c902b28184ce8c12725e82f5352b42a4b5624f70c30c112e1149c91b2f4394cd1da15a33419a609251ca5dc5699e27663c33413aee4f98913b3b40ea2d663c3797ab28ed36c0ad604c90e21da334578e537cc323cef)
(br 154
(k 9 19 0x1d63cc8b94f31214262d0b2ee1651922f45898264cf68304368993424948d162384384b517a678868f317a758b58a295d3826d57715d3726d4495815941de678f36258b3dc33e798c722e2c67582caae8c93bc79b160fe53c758690ef166478a78eb18642d250b31d642cb70c0aca6246190b29e3acc12f4594c4862d891625ea1a33e31245c6132a165136608bf53cfd19f22e729b6075dcd63dc93560d392ee49ab0e665472b626a46ace4aba0d99c93ced48c133c72b02ba99d1172162349d86186cdbf2ca6f9890174870c92c4c50df14533a2f4ad16672a16050a166f89916e574869b622e718569c20b12b45e98911a7b81e4ce965234858618514b290e3255d1b617456821c3b8a922c498c31ac11a174e090e5f98a7999e03595d13e6281d465a2e2fcfd16a2b4f31622ca6246790d1e67b85f89f2162de33d170c916242c6195a4946dc6286795a869be22e42c5a8fd38cc159c2cc33c6f8ae9de3ccc516543433c7797a3941be17170d6f0d39bebd8bdac6859770f32ee758b786487312ebb9deba8654ce98f37cb789f16f31c27c618af0c12b44b86d9fa4342a46189f15e2b42b50d16a67820cc51922b46198e798e359d5b)
(br 153
(k 4 9 0x1772b242c22e2cc7e8eb1de628e510b49539)
(br 162
(k 8 22 0x6791b054bea3f4f30358a133d0b2c4162aeaee0ce83b982628fd37c5e415d1dc5796227c619652f66299e0ad2de798971ca18a3f40cf3ca675d51966ecc52c4df16e1ca63815272c569be31cc51fa60a162cc724e32362160c32ca42ce51da37ccf05f9e638c769828bace0574c516ae4b8208b9be678f31da2d40b53945fbb27b4ad19371470464d8f2e2186aea4abc863c5bc6f98b2728599e16277b2e6744027643cd5d2722167299d24a678ed59d590ceaee1e63f50b015a45d6733c598679950a91a2e5ab66282e4568b742c8b9ca0d3a16728b33f4769be5bd750574cc9860ad30c2e9ca344649be2cc8b8c116a38c36630cdf2f6768eb44c16267859c9f0c92debb87993b3ac2d665cc5aba609fa2d4f7)
(k 9 20 0x494db1622dc5955902e4328bf05531262959594ca977434f30fd37c7182bc469be32c2b20cf1b4c515a6fa4a1c61ca30468971564b10df3341a118ab4ace334fd42c312594db1652f66190b1da89832427cb49b619d594b16ecda99533e0f19b6618c5862850b766d88d1792fc7eaca928bc95b0bc9252b4cf394334ac8fd1b6769de18136a574c48d49891de584ce8eb3f45aaca65433c608a905e90d36c2ba5e99e2d565494f70ed10d1da5dd590d98cf5948596336c1fab29ee1591c372c33dd51a9575652ee1de182b2af61653946d91319a45c7ea1615d44c7bb12c58ac9651eece85955916521a654f721662442d1365c10b33d1717e3bc608eb19d05899e36d253dc3ad135e40c49e6628e52ca1636cd2533c13e2c46058931436d252ca60ace9c8624366b3aca7988f16e2b45a8e11da394928df1c65dc0b515a3055916918225c70ace928cd19f37656cfd42c384858ed44c1892ee869691026d475aca1c236c4387f46fabab2a4a7b82c4ac9773cc1e6469892ee768869d618910d5dd170db3ac859ca3f41e6678eb1893043948995a3f4b50634ae9626782de67ab26ed0b0db3ad254e54f)
)
)
)
)
)
(k 9 22 0x3946ed95179574b28778df2e207145c5c4ce8dbaea6ecfd5943127b81ab1c66f8af2b2c5aca6fc36c57b128b81bb2dd6f2b27baee2de5c438c49a2e3ad534340db182c596f3bd2550c594316b29892e28b8ac98b3763947eaee0ddaca5ad0d4c4376bbaba4954f01b5166f0b16c69796cc2e23058d332e08e08b3624316ac8bd12a0de62c595d70db21c8598f44c7584d8ad19e32cef394654628bb9891ca7794f0ad9deb28b706553133a6a8ceaca2d4f70f759cfd0cf9b656459c5e8b105b88f3345e9b61b62e25accabc66a87e8c58fd2d6aeaca7b80c1634ceace18a32ccd19d564df1bb14f5647e9c6858608c69bd62c12636c38866ab23dc5eb1617a0beddaf2b29613bd254ec0855944ece536c618b298f16525d0b16b31e4ecef18e12636cf7071a16384604ae9e6189594c687990b31a6257524a6f836c388fd2eab286fb125dcf719731e66463d892ee77b661b55dc63431e42c5d10ac4b8a31246c5b8e12f410b394868db97ac486490b31ebbaca17a634c79654945945dc85b6e10d36eb29bebab3a0bd19236c58b7e30c37d0b0cc98b0c2624e299d1b6ae897020d993aa6046d3341d4d89a218912e5ac8d08d24c33c9f067906334b71b63250d0c79893bcbd5944345e8ad0bd38a5acc4962ba821a344f30cf64c852de3ac7b96a608c79e71661668587187196a5d49f0c09ab63c384e32fc1e6305655bc11a3245a8cd17ab297509f494f706485d4c12f472aca624ef2546e46f98f18f1253463f87990b37d650858fed085e8e50589ca6f89516ac483f98e1b11fa625653bc6245a9255bc332d99a1312baab69e85dd4f2a62a65ac85a4a674214779ca2a6baa660b337ead8898d0b3ebc8c0868dfd326c48ac98f047b1e2cc708b5624bb84398672a7a6542ee6241cade8b53f5b75d547)
)
(br 220
(br 180
(k 9 21 0xbb9eeb28434c50da86fb1267d0d17a664d506287f16a86b2a254c68335173943bc62c6f875ade7bacaa985e8ca8fe304bb819375d8945c1beca85ab1aa98ce9955dd0d053cbd2de37c324a78f30fd37d0d3dc53cbb981565650ef0c5a1a6f9ed5d433e0db4347e9be8b8ef3940db62cef495430ef1b722e668429251dec096f1ca9982f2674b7a266f8ef06cce09dd1ca6f58b3020dec68cc8e51a2be9be38c5acc08334ddb161b6c9aca18b334ac99f54cef1d60df1aa199334db1b4354951a2604f749425c778f70929b51ee3688109718a3bce55f4116778929b53dc72aca7ea7605a8f718ab686dd992865e5753f5470312c5977214d11921890eaf69d50ea9de4297a3320df6758b1de604cd07f1f1192cc864b3a7e8be86f8cf2ca42cb31474c45ad0d0bb90b63c6247091716e11e858579866f842ce7865c2996ec7b6667b1650c62cc78e28e2b123fb461bd45c625b33eab38ef9bf16638ac790b18b1661892f4b29772156f0689891fa6ec3bc8b9bf1746248598f214594e32c422e589bf16e30cad37c16ec59770bbb6e5699a16f1de6fd650709623345ea161c2bbb26ce88d8418e16246d86daca1be334c3216ad9ca1c51743a83dc779d52f43168b9ca335652542b42ca715b362c32ee19cf06cda3594fd60417ac09997b43bcb298b64c14cbb96537e7b59d03ccef3da60565255b51813121eecb87b8cf62c0953f4c4b021c167d936d4ad8e52d41ca0c30da668b908d344302674b12fa32ce537d0b18e3ac33cf71433bd2518f3461772162cc89b16674d185e98b2ce68c2f4869656745b47199a56ccf18951c28668d7731277b6e08903a5b4162b69a266863ccd3f445c1125895b42c42cb719e316619ca18b6cc6dd89434df5d53d)
(br 187
(k 7 12 0x33e7e8725476d486ada22e33c779d91fa9c8c5a7a0ef2263dd392f24ec42ceca7aca827a564dab1e3bd8b2b65e4e516f3023dc89959100b3a62d3d29eb286099d1c162c4e4cea7a0b7b2675454af24f59f1eea282cace9893169e8b7a8a4cd75)
(br 208
(k 8 18 0x9281c159d993d2204df2de1792da76952395450bd96d3b492a9e4cc45c08d2b5671ee3f4f31b69a82b65699d4d4cb8e51931be92a7a29e1171e6b39d35ecce9974e43bc9a876a8a44c669750a2862a6a5e4f324a46c167395a726a8b97533c36c9c93d2ea75844c6092551465d3d1474d55b30c1bb7046d1da3949c93518b2f22de5edbf51c3bdb30a28cf30ca797927a2cd1781c4949a8929ca36c898729934f4669750669be608c716617a1c933eb3a8a5d49d8324ad17a9e8cd2721ca36c66975272b799e0cf22636cc50db4945e8cd53d0b)
(k 9 21 0x11714534e0ae9d8f71c72ca8b9be38265c9d8705455e56f0a293b5e58f1592ca2ca19f6cd3d1bf3b44f54565c272b294533e72437cb1b122d6858ed62c3945e8cd31642ccf96f0ccb8267ce6b7ece8b299d1da0eaa16402ac8db394e0a8abc87290d05e90d494708cd1ca9c8b38c7b169a8b38c93d219f167754779752a46c49ca6a628ba8c79d50ad564b7af21793ca5bd0b3524e5673942f23149aade5aa8a3020bd0bd4e45a9254d4a2ada2ea5149a999735c90bca8a4e45acc997b6fcc49dade99e3322da18a234569525bc9ca8a2d4928b297a1254e50d04f8ef5b4858b68c943492863cef2f45aa6a0b51fa1e686aca29e9c9470bcab22a4cc9135142ca7b9c907baca42d8b28a674cfa6ac998216d69ca3995276564ba8b78724b78da628b55147289ca7a0b32c69a85a8266734688b53dd8f1bd36d3518b51d6d29e2c6c99d90b34f451d796244ec798439793cea398614f58cc98c99cb35628a3949e96227cdb16f2f25ecf31862f2382d597b51dbf16f19d2f29d89a93b36ea78b196d2f2675bf18b2f22b2a79e6186d9aca7581be5bd671da46c759bb0769be89a8a226a79330eb1b62d66f8a29e624ab6a7a19d05d59c608db3cd350a38798df1b359c718ef4d56d04d4e516a369d94f469cd5aeac48a28728cd21a27a2bc59cc093b314669e66f84d57511a394668665934f4ef0ef10d44c66a9eb2817b33a65c6d37cc78e52de44c2a4588c11bb394b78af36d4519a32a674c796f05c9be6d8af4d415e20cad1e624a34436c589ca234669be9e89aa9e5d45bc6d8bd2ea4f4c742d5b)
)
)
)
(br 225
(br 180
(k 9 20 0xb5832e64cb7a1a7b8c098967c604649bb1eeb68c4acea98ac91317a0cb6846a8b7029c629cac5ab2186312594db1c215962cbc9893545ba260d98db06ac598937cbc9673cd5d0618e117942c21633cc5594df5f419ecf8cb2ca778f70314a142c334618e512a77854cc49de6d9671ee3165f4b79b51eeb29fa19e5845ac6daca54c16237d9f1de1b67047799e0c17045e8ad354f70a70cb14e19232ccd37c2c4e316e0cd0c5142344df62d5942d254ec624182cf8ca99f1a35946f9753dc8d83cd6f1b677aa60b29be868df94f5646259f2ce1ab434778fd5d5170a985b86f8ef36cf7494798e54ed4307b92554ca78be9753953306d57944cac8da9c532a5748b8e323631e2d4f73f4be975067d13574ba8ef2b272a8e18f60437d7d0e28df2628b93b18f1be6845e90d36c67b121b631e1bec4a2edf8588ad06fafa1d48d9122f446ce130c0fe30c578b92b66f8cb1668583cc8baba7540da574f31923849508d0f31b6608e321422e4ec6889d917384858c49866f8cf0d8b028d8cb3943625f4c498f3bc858e10c11967b97a0d10468d12159d226c59b11b109db62ce98b5f432e68cc7b62c099a1062fcb7885b1216b316da9b33dec098f3767eaca0e51423045e831e4f8d162c2ba66b02394be9be31d0b0cf17a7b8a19de928668d59a32868b8ac97d2d662cc486fcbf1cdb50f32ca7e82fdb519e708469653dc928e52d43e26858f2fa62419e1de5e90d1b6c48c78f322eb28c58b342db75d53d)
(br 173
(k 7 12 0x3146fce52ca34e51476a762ca9e9be53c67436cbab4e6cc28a6d97527acb81dcc50fd3345ad7527ab283f4db1da4f58916f326bc9de1de8d825c2bcfd1ca6f82e57918a898cd1455d444c67a760669be508b34f4a789e96f31d0b)
(br 208
(k 9 19 0x6f8ea8fd0fd4d429c508cd1a2629e617ea38798ed0ed22e6d49a92537c3f45e97519a4f4ef069c5e8cd27a9c97b0515a73949a9c28b8bd8628cd4e4314d399f5e4f309e9a76ecbd9de679862d651c36cb58fd514929350c528a4d4515791de81c8d8bca2e678678352b3a6ad586d5673a6bd9976fc9f060833cb1ace3bcc517a62d351fa4f418a6f9ca13d2c6d49b55d4bcb121be314668fd0629be6d85b9c631c1452726f98a2f4142674ad17a9e8568c53343157529e67a161b644c494b784699ece86296b74c3ae234c524a33d790a70db19a6f88d16e31c724e99971d33165e59f2de67a160df4d4769b527a27a72b12c9860819ea29da494729be28a2f49a8e521c4d5631251973524d4928e559c26a49472ace19e65d3d675bf067ccf62c2385e8fd19a50a164488b8769be0c519a6f8f3236678305351fa6d49e8e52ea27244d63624234668bd18e3142767dc4ec9eb2e34e53b3e6794f42c9711326a45c3946282fcbd19e38476942c487b9132342de28ccf42cb3)
(br 89
(k 7 12 0x1671be574c585694518945c85a721be2dcc5a6a3125654716518b2f2c48c78cf21a31e62d3506d8cb99ed989f1df62d3d1c751cf718927232e2dc9c9b616ea3a2631636c718b794526a14662d3d33d0b64c1ee17d6f13527a28a768b137cc1)
(br 103
(br 177
(k 0 0 0x0)
(br 229
(k 7 12 0x2bac48ed1ee49477872a162de63c33ebcb2e32eb38d8b16a2865cd998f59cc58d99453dd3928e3ee31e6a45759f59cc5a6a0a3af26759f3662f24f4ef0bcb1242cb78bcb7efb8624b693d33acf8a2b7ecb86ddef18967c29d0b62d93)
(br 236
(k 7 13 0x10d18a928cd16a2ce564b098f6cc17a3843bcc5494668e54e45947290b0c14e54f28e33e53cc5939382664d4a6a16e21a9c8b529e4eced030cb596f5e59f2f636659d9717b32ed48bd99753c2f2cfb16a282f262d0b564072b12b0872ab29d94f1795149ab3e11721638cc11dadd87052519a2d4a38c599d4d4f71d53d665cb09bb4f593)
(br 243
(k 7 12 0x3162d6664d3b761b363cccace316ba8bd96f2ce65cc59860ef3329a87797a2d4668d996739a72846c7798a2d5455946a5bf0a2ab2334c597542c4f47b9793ae19a2d463ccc981362d98cc9611b36c59d28ab28a293b27a62d0b0dab663ca5654f6fd93)
(br 250
(k 7 15 0x16b1253ca73459c66b525e43aab6979624b0b3e6041b6376cfad66cd991bb2c2ca83c2704c4af22ca564c54ecb38f334e6fc5e54721acb878c85a9e71c2bac49e13d2334d4b3ec589e8df1ee1b533ab696116b74c4f59729edf8798ef1991de7baca1da3949e8b11eec48a293516a16a7b8e321c3122d4b8b3e3dd7909e8cd1ee9db760db6cce999703494532ec599d2f23144f4a767c5b56f42d93)
(br 257
(k 7 16 0x19a4f53b5942c426ab38ad6f464cb51da4f4ba8b398b2b22d4668362f79b34f593594f31c60dea725d49e9352ca6d9fb13e8b91b145076b1262cf337646c7798614e6cc9e8494a294e4d49eb1e1935e56f0cd19f5654f42c15928a4d49ebee53d932ce6adbf)
(k 9 20 0x2ba2d4a28ce9e9332728ed18b1452e2799791ee2da584bc99729e515bf0b69251b36c4acb3a515650530c51ca6f8692f23b5890cfa8a36c668704a13169e8cf8cea7a62d3542c6d18b1be5e4718f70ea8cd12e5750d34e564928ce97921a5e89c96a1de3ccc55947dccb94f1a70d6332674a13cc719176fc67cbc89a8b53dc9eb120cd1e65386f8cd17c316509c636d0b3046d46f82d4f31de13b3bdbb5943ee65d3d31edf85149e9423025858b42c8906ccf3314928575793d2664d89a95145b4cf8cf9a959d350bd16a33486864863ca7192c59791427791b0b519f15e565451a928eba9e6588665792ea2ea2d49d86fd671d55e4c5a8a4d4f32362f269d1730c0b130535074cbc9de6097a17a4685496a33472819959cba9e646c7798a1b15e4e69caa2aca1ca1e63953928e182117314729be6a4c5a6a18b3d69c8b52ea76b12332624bc97126a0a298a38c708b549424abc9613955905743693537cc517a6d8cf99a28abaa16de82163cd812c4df885b1251442c664ce9891b3704cb9421351cace9974347058b1de9e8574f30cfb6e314c5a160a142ca7b7eac8e082c4c913519a6fa1a27ace9ee33e3125c4495595b437e79a1a7042dab7b521990f3564c5382435971bf2ca5b4f71591ee5ed612ea1b163c5859f2da4e58b6f61f092b3e6ccb08cbb26366bc8c9a9e0cbaf2a294f1a459c668b528a434316dd94f3261826486daf27789d93d064e0d3aa2bcc50d6a29e646cb10b39bf19f1daa29353cc8d8ef16b6ecac9861ca43459cc59993529a88698b4f40b79e66c567314c993d13d395455942f2664d4a8a3949a8394b68f3314654e0a8a62d5906f9353145e9b62726687258b3667053d42e11)
)
)
)
)
)
)
(k 6 16 0x45c76867d1718f2f22d4334869b67b93e079846a161626c5bf514a398a6d46693d0a118ab28648db4942350d042cdb27ab6a6a6f84ecf31c62263dc5cb7e3765656553c5e46281466d89f3dc668f35945e476b124f4ef)
)
)
)
)
)
(br 230
(br 180
(k 9 20 0xcb98935466aca6345a9ee67c067304c487959519a32e664b8aba6a8fd16a7b816a7eada62d9f54c684ca8bbaea5c40c098971cca8df3dc6559f54c63853cca8b29bb5bcf75dc75c3543a9be67c6755945c19f62d172eebaa1a0df1de335752ee72862cb89752de77a4aa18858c496518616244c618b72ca859be186594659de19f0b2a26624db16e1532e267db32ee624f70f733e6780f773cb7b3a67ce09b5332c5ab2ae9aa06a9bf64d713021df11e344df19f39436e5bcc79d75646d99f3bc3bc2ca3898263cf762c3665f4d098f62d4f10b1de3dd61037c7199a858db56d250574caab64c59f0beb3e2f4928e512a778624ef36c5b85a8d52627b9fa9d87985d46a99a7b8b78c3216928e54cc44c5e4b89ee37a17a5744f9aa1aa4a99d1ee7e8b532a5f46f45a8379be5c57502264b8cf5e46f8b35741de3adbd5d45a9caa3831e2fcf319233c6f88b8b71924a98234433c56cbb9d618f192ce9433bcbd0d8b0218f226bb97d31637d9d33436c61846c174b725c45ca398f3f4b102c51725c859a21430bf2dc5d10b32cbd06d8ba33a6ec5b962216689be1652c44a961334e50678db162df833d8f2fab28c30234b299a5f43a85c9ca6f8c742d2517d0d9afa2f41de6758f316b2833d8b2da68d8906699e8582b90b185b70db9de39892965045d652c45c85d196728d99894346245c9fa6faea37e19e19e7999a5bc758e52d53d)
(br 173
(k 7 13 0xad0da2cce521a3b53b1eb12528a679471b32ca624ef06198a334769be0b112e3f4728cd37c63a1613b26a6294519a799b616a2fc2f4768e50b51ca668768e521a4b8c98a28cd3cd6f33c3023345c9954342850b1da6f81cace8ed19abb872b1228ab29de9e83cc9a989266d389a89a9b31e6514ef5dc3bebba8e42d7502ca6289f1daa294f13d2ca32476a760438972c4314e5192a2850a7a85842cc52de4f49d9866f863cbf51d13)
(br 117
(k 8 15 0x32658c7985b53926a1353143150d7247689f1352ba3b58918f32e5b47693b29e316a2ab216a394928a78b1316434cea6a5659f0538bf28a564c0b1e5857504b8ce9c11b333a86b7e5bd772c61bb352b7a7662d3d33c2fc6f4a28dfb1e5dd6d2c265c192cf8bb8c485faee2cdc9302c7b1633e3ce2cd3d226c9a8e19e0d10ca608b14d43a99524a24a514234c91727e89d94f2720bf09a194cf1a2324658b34d46743989aaba5bd7501acaeaca67a4a5e8868f31925e416e3cc99b6626ab89525a9ee0c136cba8c313b13963c648cb0c923447a6a03153533d8f1924ecce8c34949e89d8358a71c12f2c489f36c1625bc3999233ebc9867e8ba93d394ef)
(br 89
(k 7 15 0xb287bb12c78cbb7e5bc9d819d514db37c0771925e89c99a6d9ee38c4f44f5891ee16e33c57b6626a6d96545d930f70ce2de8b93b30426ac99973760c57249e8a16244693b68419a9e8648ac8b69954f4998b6a8a76a2e2dca385a8c544c7288b9ee4ed7705495d19a4e46d96f33d0b)
(br 103
(br 208
(k 6 14 0x394b7af24d4dd96300a124aa29be4e4c517a858ed0488f31de3b4c527cdb09c85d2c27299a24a0ca2f4e519a9e8da97728a494f7)
(br 222
(k 7 17 0x19333e32659428ac998f042d93515b11651ee9cb661cae09895e437637672aba594a280ef5646da8a628b5145394b298928e4e57965c65c5b9396a406259336c5f98a3dd3519a1b54e4ed1713326cc7ba8a16a314a3945704272514ed5e56d0c490b64c29e7247bb269c8c9a8eb08a286f8ef574b08334ef10d18f59492a724d5bb04e4ef4d486856a4a2d4669ee1b14d4cb8df28aba85749ab12514dd99716124a5156d67d8b)
(k 9 19 0x4348d8574869b6c998a11a4f42359d21a7289e9933925c4cd0cc9b32dabb8799867684948598a2f44d46255d0c5b62a2b3e13b36ca79bf6ec594a399a18b6cc32466b3a51476a7a10d24a589893dc2da514a79de42c728cd21a3dc4f4ce8c528a798ed14546d771b42f45dd0d0798df434c519d2ee1625684e4ef21a5e82c4859b65dcc54d42f49a8ed18aba87b8c51b164c9e8b89daa28b290b28a4f525064d393cc718f72d4c119d31a65467433a9e9452f2cf8ae9a73bca7b66402704574e0af2675ab17536253cffb162f24f47bac618a5b49a8f321a0c91b4624b297a085b3e6289b21a728b69453b4db07690d6eccf94733436a6753524a3345a9ee302435009b110d216c48b79bf7053d64df50ba9d729e7fc74d8f62c15a565393765d5ab2c631653cdf89d90b26add825cfb9471dece8769955b4da9973169e87542c477a6a4349297a2ee5687799a2d4f764de713d2f253c36c7b9b532e14567d7933a36265cc496136a9eb2621a3dcff94f2b23922f25859f64d8b064d8b6c4cc87290d5849e9970aeb6643476af2dd8b09a927a32653cdd9b7332bc98b58dd91b307550b37ebca8a5b49a9470b29ca19a2d4a28ed3cc8b83959d3bd3d09f1350e54f46da163b477b760c5a1a6753d1c127a62d3532a21a928b53dc4e49e8729352ea5649c8cd09cb3a9e9de1de5151b0cd2ea4d49c93d42c27a9c97528a2ea4f4ef14546ced10d2762ca9e8a3aea1da5d49ea8a7984d4669793bcf75ddcb)
)
)
(k 8 17 0x13d2a4b88619fa42c1de7ea6a272da84d476b122764681726f9b68598a1de3f45f93d1ee928768db18a2c46686cc9287563ca793519d31608d4356516a2c4f33dc3cc7698e38c5151303984f56526ccf8b136cef0db21a0c53bcb78df26ab285a9356253b0ed18b4d49e8b098b2d45e5450c517a3346daca8b8b78898db27a334df42d9309c8d598b4f462c33aea8b85b4ce8a28e54f49993545d9f08b8f35e43b56d5bc45cac98b53c4f418a284c58bd63c5657913d3f664a2e16d33a2b5452ca194f33bc31e0a14f4bc98b29e79a2e0cd324514f316a2f4f706297528a8b9da13d1faa28a2aea18645d351171e6628b09b52ea4f46753567cef30577)
)
)
)
)
)
(br 235
(br 180
(br 174
(k 8 19 0x634ccaee5c4cf815cb32b6384478a118a2ce08119ac58c5ace5e4cfb6633e56462d67674609be1aa33cf3061a1616e5acb89aa89836d252b275819e4c46d8da8b115a6f84a8c13258b18d584bc9aa17a0ae1c4db16b2e26aa4a7b86f8731e60da99d4947e9cf62cad9795943cc7baee77a760609de42c5b8f762c67c7bac21ee67c6d4cc98d5b53154c384629791ee3a66d4628599775b4ad8cfaf26a85bd791d623c628cfa26564e551c42ccc98d13b19d42c4ab4222e19e858fa9b30ea6fb121debb87743dc5f8c11fae78675b338aefb165acb78ccb4619d37c779bf2de68d932b606f96b216ce8d5b8ac582159d6f4ad9a362565029c688c137c6da165ac5ad8d4953d)
(k 9 21 0x14f5ac6799d2b61a32c656d3d1de54c3bd3b63c54cb59956cc50c9887b99d33c6d5712b6cf82358937e594668b293153c3165ad3d2bc62cc784f4728bd4ed77177276224c3312778b2833a42a163ac7787795a33a798668ad17a434c12b69e821692b165dc2d57d18b1b353cadaca9d99e22e3946645d5894f54718edb8584b699d2cec6856d9f5e4be859485a7a4cd8f0598ad2f44a84c54f2a64cc63a1a2ca2ca624ef18e51d3d0c79de42c63a4adb8c228e0b59474f4bf18e23db73de2623dd4f0ba99a3469e9ed3bc730de9b163cd999f16515e16550d4f13d63c6389e838d3d29e304ad8db42c4f4eb1e6678ac98f13d1e65d4628e55dcc49de15b67ce7a8edb92e051d5329e50ccc9955b4fd1e533a5f4a199543419e42c77a7654ca1a4a0c79ab624668c32eece95b16a1de92a7a0c4913674d8a7a54c1eec598950c24acca9eb2ade1c55b4b28578d98ad33cbb8bb9de0ef2b25dcdfb3a5bcd1989316b28d195b1ca5a810a3046da163dccf1de92a7a18a2cc708929d63cc06099e36c7eb1656c49579594595533bc594b717d27a2ca494ef17927ac785899e5bc399ee9d81774f492ade9d95309e9b6778324ef1b66fd1750c3dc2cc5aa7aa3b26072afa564929654f424a42d7d2f26346353d12512562cdaaca9d9470c30cfa163dc18a3450b1eec59674943943baf08ef36e5bd8b594334869b52de624089092358b32c40a7214b13342dc679bf186569ca3662d6859ed5d411a3163259910b344cd038cb142ce54953d05d462d6531258a7a3246aa620c9b567ece98f71c68b8728b29a162d3b50c4f4628d52ea5b5476742caa98858196314e542c568ef0db345251fa9d818936d0d1fa8b93b1e6a18ba96d51c690368ad1a292836841a7a3456518a2866a8c693d29e1b632543434c1065543434be94f0fd29e63d6509da8659d255c4df)
)
(br 173
(k 7 16 0x19a27a59d8f1b65bc60821633a6498f59d351da057ade25c7695d59d4516f19a9e89aaea7982b492a7a514c79c627a5d4eb0c7a7a8d81fac986199a3269a977266dd85bccaa6a4cd753120d09bb2dece8e9b1ebb8f69ff31eb29933129e9de1b644cb59930e9aee624c99de33d4718f34244d4f)
(br 117
(k 8 18 0xb29c5564898cc9ee24ad08629133be2269c9331654ec6247292551d7917719f3f4b18df87b9df5dccfb66625d91892c66cc16a51ca2ada574f718f2de6dcb6ab244dc10c996336c51d9f71c5dc6d82c4db1865dcef0d99bf36c5955933c14563d6537e30c515775b5bb04ba6a5e40b6b7a595ab27658d8f2f69c95d6d45b41de3dd6d1da5143bd331774d45bd476ac5bceea766cc5b5636a4514928999473f4272bb93b36e67db33120ef314928469ed1b63153528e226235455b59d06249caee3ccb51da16f236a396613524a5d4bd1bb16251c368d117a728ed33ece85e8c93bd3d09a8c33be3f42a439a8e18651ca28204353f4db3bc1892dabca8ecf85d4a28611593129c99e16526a625393dd8f62c2ca6846857762c63d3b18b5ec36cb29a158d4f)
(br 187
(k 8 16 0x36ed9947674c594f0ed09db3a574769ca16d36a76965063d8b33c768c3514a7ab218a5b4ce9352765859f18928a5857506091b09718233c4191ecea7a77867ccf0cf316da8c118b1fa675450a3066baa6d486ab262828eb09a9312c5aea7982d49c8cd29e29e4f4328ce8d218b5649e975514e50548e507a9e8cd38431c9e8a13cccf42c1c638472a8e8988694f1660a127c0830f53533cef18b19d3163f53516a0ce93b2b53533c449c213d5d4f30c1179574678b5514f7)
(br 201
(k 9 22 0x898f71e642c10b1b6a29473146693d2ca2169290d0568c51b6b6a6a6f83cc4c8db2761dcdf22e38d8f04edc1216625791351ee44c85adab78514df08d31632cf72164782de63cdb22eb289a93d624ef1590e519a6d9a1092a1a674628ed0588bd36c2845a90d3dd350c116274d3d0db33a315455b45949d86ed39276628df90b675610718f76ec0df1e662ab23ee6da8a3822de859654ec625475e427ac485b4710f2204f189a8e527ac4b3ec58c587ad6333e4d42853d31627a9da16478b698b2723dc6693d13b26a4f41b69d98a33472aca624ef33c4d49e9612761bedb88b989216d088b89e93b37c3ccef62c1da33ea29424343bc6fda13d6ce89c8f75e44e4ce979276b08ce9e33de67c4d49eb1242d8b33c5f0868bd594929593425141fa6d9130859629a818cc10495bf33c7798970458a7ab68798cfa1633ab28a393d6258b033d252c485818aac8e11fa38d0b22e33e15cdb226a28ee8cf312a3af224a24a5953b28eb08578ad0195455e4b098b42c334ef3946d0515a14f49a8cb1627a4e295913528a3f5c1272332564e09654342e2ea8fd13d494a28e50d98509b69e9595959d13b0b290b32a67b3ab080865859f272704aca1633a33ab0acac59120c5b3e564ef28e3cc18a334df0e0ac633a5e53b04ecd9c12bc9c733a584b693d26acf847ade67a1627645c67545072b3a434b698b4f489aca09abeeb69c116d4f44f5612f244d8925c0db595b332a684ac8b19b327651d790729650e56753d27651d610929ee38c7682646d9ee38cc790b4d4898858c11da9eada16531251cdf62cb3)
(k 9 20 0x4d49f45c7686693d1455e4ef14528e4d4929be18636cd98c50bd8be799476fc1671b66f99f31658d3527a3b4bab1216f18a27cf31c624a13e234c519a6f8c742c3dc62d4704f8c5625172762de8596606197b78c72aba5842c2366aca4a8586ccc69994956518b06cdd559cac9e637e45cf59893b4284664c521a2f5250c797a665650b59676cce54e4152708c90d216b2f662cd496d42c3525b4b113e30c288c93cc1c4649792ca30cef31418f316b391737c574ef2725648d0d5af217969cc7b8262cd49ca0bca165b4798f75bcc596a2f25b46d8c59a930ced5141e63dcc59820f331e6accaace31e5f97519f1e66d89c98962c8b81e8971927798a04d87a25c649de59cbd1b538262c6a5453941c63ccb88c15b4e09a93165aa6a1a75ac3246249a8c967d8b2f6a381dcdf2ce5bc5bc2da76af27991b1bb3bc67cb7c0e1b558c5149a939053b76aeb161ca5157b19a1613149e97913d62d9f17b37636c66ade858ae8aea8a3667993922e1c142cda96d2c23a66d4f35ec4d4bdade1d32f2b1b3edf82165bcc58e30bf15e79ace17a3944c9b60c67ba6a3b49e975625a11250acaf25b4b38df5149d93516d0e08bd4949a8e563c276628cd3ccd9a1631e6a462d453626647bdb3594366b38f72ca1b32d6b69a91b362d3562427a0cd27ac597942d9f2de3bda172ccf)
)
)
)
)
)
(br 190
(br 245
(br 133
(k 8 17 0xbe27c0dd95e599c23044b8e514f2ea71aee0ce99a2f472a7ab486089c8c133412e2a456ca2ace3349e8b32b43349ea72167164718ad0cd27a2f4569665b864d45272479ca1624e45b9b611e11e2d52509e89e9452a45786128c5895a0ad2ce2853d2ca669c226a19329c9c98a334f333c2725c4ba85696b3964ed4531425c56a4a0b38db5e4e096b51436ad9a6a728cd0d98799d34ecb198a1522c47e8af36c0db3145c8ad192a2a261ca6697519719a3953d56c4d4928ad06117223425d3b56c9e8cd3041e662818a2b57967cac99e0c9314366fb95d36d5b033ccf8c12ba6299d1ca6da6a1823353d64c0c559caca4a3340a11922e46d59c669fa19a9e9755a4df19f2de16d3cc7295b0bd1ca9e8628e55149c856cb39393956f33cc7)
(k 9 20 0x4347e947163515792da2c66ec239a7142a786796d28e5acbd89d8b7ad65ed4f14526a28a79acede81de44cef99f514a78cf272bc9970cf9135149aada0eb2cc86a7ac98394928cf4eca386fa7ab485acbd99737cb783dd6b3569c840a6a0b88d98db1ee724e5a72514cf63c37a6797b3966acf30b6af6a39d63560b1494e299d1ca9e93329eb481d66ed1b33c3944d93d37c0c515a6fa8a53c1be9e91a7982267258f2f65f89e9bea3ab6df8d397b17926a51c9eb2624a53c998334df4f5690b53ac0f3305351bd31e33c799ab396758cb9ab18a4cca7ad21b63143cc6da6a53c99ab6df93e2263dc3aa9c8679392b646c8bace326cf91331422637c7e9b62d47bb8a272392e291728eae845ce499f51c0f4b38b54e4ed10d2d259d3d0a39b73666a48b99f574326cf86f8ef19e9dac253cb39330cf1d69c88b8eb05893b37c5a8cf2ccb3a7a72817a6d8e49bd67d6d0bd1d69e9a933a272b38c99ab0b34f4574bd98f59d5b4d471c32e6a55b4f437a605a957459cf6ad2bab1227256c9994727a7043f4e090d0cd2c24353d6d44ec3f46794767c3326753928e2f277ab222e3ad133143bc8b8674669134e49da1a3f402bdc145d9d2b632d0d4f4e505bc9719e64d793923dc9c8e095b33a9e8382c998f31a67579565450624eb1c23dc2b460a7ab68ef0dabc64cd4f0ef56d350b7b520ea9ca9e9330aa314a2b3a6d43f46753d266b0aeabb8b38a297513b19d6fd3d0c09bd59cba93d19a25cf309d93528a5d4c527a31e868f313d334db09da1a314449ca21a2dce117538c6745e8b328a8d99e44c0c9a9e5850d14f28abc8992cef18598c12d214f64cb48df94f31e75833ca11d65997a27a4ecae94f334db0bba7a515753dc1fb3565add30e144c74cb59e6bb9630314a763cb79c729ec996945c31456d3528a36664c538891825a4fd22e2763f4cd1d333a5e4a2ab209c97a335793dcba93d3bd65)
)
(br 255
(br 173
(k 8 21 0x2ccb591334e36c3146db1e2ca1860d3962594e51da6da8a3a618a898304c98973142c4fd36cba8669750ad19672a7a8587693d062b9244c36d3d0be85b1e0b12ea858ed38c19a345650d9b4e63cc9a8a7986d97518a59c17c33ab38d99b6df862b1e85859dbf33a61a6a2c620734eefb26312264db8db63d3b09e942a39be0db19a859891e6a796f17b29e30c8598e1b33264ec12e85a8a28a4d4f336ca3842c758bd0f316a668568cd1e66fb7e1b73ccdd8fb99742c6db1e5bd3d16f2ee46c85aea678d98998d999717a3f5650c3335bb13562433a26db32f633acb93328e26ac4aea08f2eac48668679ca515654f4ef)
(br 117
(k 8 15 0x21a366b28c5a6a7244d5891da27c17ec78869255b46d98b16f5145dd4f276ac86cccba1a5e4729250bb963162b68b1b52674c5a6acf858c3049cbee71d771b64ec4b878d3b33a72cbbade62d3d33c19e5bd3d0ac91363c624db8c91893021bd8f13ecfb164ec33e564cf64d4718b0c59822c53516e4949986499d1623162dea2925192e08b93f44eca7859a6a19e4eca3a4a5e8bc89d9712a4a296a7b86284d58f0cf4ec51c9d986928e48c332633aaca8a4f4594618d98c9b8262cdb3f430ca393d394ef)
(br 187
(k 7 14 0xb7a2e33cd08bf3942844690d17a3853528a0c11da7053d26613d664ce9c15142728b8b14d4a3ada1652ea86842cba9cace8c798a4cc9d947584514a391311728eacaf206ccdb9592ea7991b20f38ccf226c7b1622e3047695919e62d4f07f1fa30415a2d45999219d4f4e119e9a877d0d1bd62cceaca22e3cd750fd2de574bc8b5514f7)
(br 103
(k 9 19 0x1e327226ac4b165842dafb9c732e1ca1626249a9c60b120cb096d19a64b1632e1be65d6d36a5849ab66cf8619650b324a859712c21b637c569f51da43492a7218b36d356ec0b5382f1a4a16a3165ea6a16aa288693519a6d9ee06d4b69c1314869791b6cb9a715d67c574c7a8ad9838c7b8dbb76cb818ad9a76cfba672c5956f5644d4349b3362514b0aea0f7494628e517b3cc65cdb22e24a62c7b437d6b2c69e85e4ce9ca5b4cd19d5d4c30c59b31ca2443946d3145e8728bd4f42c22b49e99d394cd2ea8585e8db27a2f217b3eab5a7a7289a8ed314bab12d081a58913542c63c509892f2276858a29e6588a399a10d59462d3533a3b4a28b68a28b68da342ce8db284c5a161a117d171de9e8d989f19734e6d4434bc98b6cca299d5941429e93928a36cc5a16ac853d650d227c1429e93938e1ca9d98b42c6ccc79dedd8162264ad0d22f5bf0b1624668c58c793527a434bd065334ceaca18b3ccb53dc5b49e8f713d0588992b4668b53dc5e8e31b345c324308e322e4f8696fc18b565451b63342d4ea8cd1ca2f53d0c54e431e6753d4d50b0494b09816f4e29b16ccceacb04832e6d4c92c638d9f0b53dc13e8b8648b518a514f36fc1ee929ed3620b53dc6695927a608868d21993629e93537662d9d19d362a2aca26a0df4d45a9ee39426a508b34f58920d93)
(k 8 18 0x117034942314768e562451c9d91a42c45c5147b93b28e3de8b9be22eb7b2612537c8b96f18a23c51c494f722e4f83ccf722638c4d49288d19a6f85188d27a779621b326a3f4db04f93d36cef1c602350d3166f96f1de2d53d2b2314f317b45d6513516a67c7685aa7ac4819f3625654526a628cd37cb7a161ee3b44d4a28c93cc3dc8d9170a286297b4d4df3cc9f06f9171de9e84f4519daa29b50f31de37d350ef1be9298616736a6747b96d33e9a8ed27a0bd1da9eaeac48628cd1c64f46d89a8c519a6f8c742da10ed36a4d492862485b161dcb79b3051af262428cc4ac22b233489ada62d9380c24aac96d2260799351b66292519a6f8c742c3bc798df19a514c30b3a6a7245ab12e0859cf30e342cb28db0fd30cb96f4c1)
)
)
)
)
(br 103
(br 95
(k 8 18 0x2b2bd96724a1e65dd351671672f6ae8b6a72a28db95b0b35ec9c9672c69e8515651456fc3dcbab1216d4f4a28b09593ac2a4f30b13dc1e6724baa7a3949d99a2da4f4dd8ce9d628a7ba7260577078cdf977724d49d35b4b289db760c54e5592ea1396eca29b33cabcb7a1b63355b63c2a49a93d24a3b44f5b71c91351cabb89a9251ca7593b1e69c87693d334ef1172ca16227c769bb36c304e49453326cc495a13dc69cc5ace34e4ed5953c29e34eadba65e45b4ba8dba7a758bcbe62da6d8f19653dc8d8d595b27631e9a97b18f2d6f39793cd6f)
(br 65
(k 8 18 0xc4a1a33472a7a1caa294718610d564928928e53766d8f72ce3760e3366858d99e61e658c71ab6b385dcad16a7ba6a0c9b3ad996d2c65eccb9670ad2ce65c928579ca6f87990b17b394cd4f415a384718f359c7b95927a0da928bb96a10b59c9e9ca27a37c79b260f3314216b38db3955d515bf0929352c47282b54526a4b93d0568c94f4cd3bc6ecac9671be0db17a859bf4942b4cd0cd2ce3dcb516721a3356516521a092a165dcb290d6cd590aca726d8494b4a16b395b3942c44f8b1a1639458cbd98b59c332568b53dd350df32e69ce39bf085b92394db1eea2a9e32e4ec3ac778e532e624db19a3329e86d9ee13519ab693d21a3765ed670cbb763dca2af2f18b38c496d434ae94516d27a0c731486b3a9a9973cd6f)
(k 9 19 0xe096d1da29e654c50d4a7aba87b8c54d42a4aea8a0eb2b6d48514ba935314272c7a4ade98d0bdb1ed886c4dd9cb4e4d596f675650cb8e526ab78b28f3366779862ea3cc2d4ac8cd53c5e93d42c1524345e96a37a4f5250b6ab236ccb98a53c2d4684ad1ee2f46285e9b69a8568b518a4d5456fc13527a36982384ca9250468c30af32470a6a159384608f72363bd252b41dea28368638db1deae85e55d1be674cca8aac8588971d9276ac8df22e8686d8868db22e9c8619dedd8438b14d435245c6fa6a3325bc6fa8aba8bd9a714553c9d96f0bd9ab2de0c36cc57b429a9e645cb4ace6289a93d1c23ac4349e9674e41b34f4ad945384b39752a4b509e8c099d4944893559428cb10c516513e30d252ea51c6fd3d3ac594619750ba8b625c64a6a7797a0c98c133a9eaca2b4ca85bd3d5d4ae89d8871be6299a2762ea9e9bf29e1993529e9592ba36cb3a8a769420798f7574869892d2594bdade2ca5bcef18963c19ab28ed24a3943626a5651993666a4665652eabb88b9b16258f0a91320df19a868bd16a59d6504c9812b4718af17a728b39d331e92b7e3bc5ec6dcd4b2e59cb6ade9e8b2859485a4a5e88595a24a5a8cd18a2ce36cac90d39476a9e0ef1e6628e50ad8b52844b96f21a62d3d0db34262cd48ef3dc24a4f58f1be5bd751a73de5bcc79ab36238c284574ba98a38492853d0b3945e96f685674d42da629251c22ea5a8ed0422d09b131eb39753149e9251171b64f4e51da6f82d47298b12e9e9592f2c981e630456b42495671bf5647baba18a3523b4728a965cb69355bd45072b1230ccb90795b1c929ccbb1e3922846695d3bc0c93bc8daee30c8f1612da629790629795b56f51c65)
)
)
(br 111
(k 8 19 0x24a32427cc488d314514515753b41d46299a28ab58434cd15a3b4a38c529e5144d4768c528ab5b2618a33425c6756513e2f672cc328a31e9dace19a0c32b5351da654a2a7a2f632e69ddf1a75bd751972f62f69a96f021cb937e628e52de6d869db353c9d8cd0c915e3346d8588c31b672a7a5d50b0cd2ce5d4e30970da064728ed27a19227c568ed27ab585954563c6654f18f4ed131751ca0892bca793b5946cccb98677ab60c515a394708ed6245ac9d8b723436ca38b718b2ca8b93b64c27a314db0e5384394b2a76ad9661ab32659cb08fd3943dd2519d2deb28cb98b33a1dd3357524a22e42c42c8b856986ce95b0db1c22b4598b75ac659ca9e82dce524a5954f0e993b2ea9e96d51d69)
(k 9 19 0x1344091b2d62265ad771673cc1929e8b32f244c6fc599795bc2d4ae9b70b35ecbc9a70ba9132b20f35d49e8e319a44d7762c62c75af61b644d5b63c14537a226d0b56b69795bcbf51c17b29e4fb7e30c8596f0f31b69a9750cd226434ac9a138216f4f59d15953c434b297526653d610578bf4e4a789f62c2fcb794f17528a768fd10b38cc15dc5bc2724f4e50628e52ea5f9da3cc69c89a9e5bd7725c19a44c63cb796b3b471aee59828a394c7a7a57862ade53c31671caf29eac87e9b6c9827ac795d2de7296518b5d49994f5a517016ebb9172ccb182dd773ace11e613d5d43053528a1824cd391126043f4434a90fd17a9c9d63024ec9297526651d690c489f19a6d8bcbc6c9b1e13b2d6cb9352f664cbb8f68b521a74d6d06d9625dcc4af259d6f0c99a934236cc11655a42765dda934275a9e7b80c597e6289a97a4f4db3ac7987583dcc91451da6549a8895ac9f0cd1da2fc4d53d4ec394a297527a0d6284ba8c52f25e89a93d325170c59a92c2ba93d3cd770ef98f36c33431e5e8b78adad6628cd36c36d176ec36cbb9171e6335591455d423c5d4bd4f44d49e9cab289e87309a93d5dc9d81c460aee8bb760b6b4e33abb8b6a2eddade2ea36c9e85649e8b174cc1036d5d3f4399252b24f4549d66485643353922e4ec99b76bc98607698a6d83959d4f4ba979624ef)
)
)
)
)
(br 245
(k 9 17 0x2ee6d45dd5d0f31aa6ed6505a8ae9aa179435652da7b86f96f1ca6356754c594ba854d9333e6d8bab8a19f31264d170799ee165564baa2ebb8b28df54d0d0e2a2e54c45cdb39492a861892e2324ac8f767c634bcade5ac20d771de29e29c12e674cd0cd1aac68acaba6f8cf9c62a6758604b7b2a366b586ab1e7b8ef49467c67c67d8f42c778c49812d65dc5ad253dcfd089aee5bd654ec37644d0d2ea49453cf716f3bd3305b4bcade08f3559f0893dcacaba1b532a18a5e55d67cfd1b72e25b57551c3c6b58e2b1e0831b62dcdf17a0db37c5e8cf2cc38a675e563d890c483b37c678b342c3121d5b53aa1c21c232cbd0ba2559d0b731e42d615dc2624ecd999321663cd1b1210b65cb596f1a3624c98f2b1e1dead865ce56f5810608cf1fa19242d9d6646dcdd9a363cc0aeeb28cc8b326250cad8304cf22e64c19e3dd8131a668df8e6da8e52d4594326284d1ad62d65bd3b1a3594c7b020df42cc0ada0b116b42dc56352507f2163dcb28ef28e18f34645d652ee19e67c7798f62445cb3a16db836272d6b21651d97165362c7c220b118288cf6b1242cdf5d53d)
(br 265
(k 9 18 0x64cbb8ada9e29d3b12531e7591b03f433ccd2b6b2a761faa989db1e394bb9de29e6381b45e86796f0c6aeea796b574d514f05c46ab3aa19fab28b296a0cd2da2caddaa62d42ca354db1536ed4314f4cd0d06d9a12d65bc33ca796f62c1b6dfb1e9d8b5a66929ee0dfa4ac998103bd9d19d2deb2a7650d8b29e6340ef71cc09a129e5bd8b28eae8aeada37e654a9a1aac819ea9b2a45c1ab6353b0c68fd4ecf728646d2518f266ce8a7925286b68189342a79df62c6ad6f06ab165bcc49ee9dabab380b59039cac58b09f95bcdf5753b28e5b486a260df12ac7819636c58b1e8b81a258a2e36cdf1de1063bc588bd33d890acb0222e33c6fb12df862d3b28e5bc1622e4df624c302ddd30895acdf19e858c78ef0605dd33c7f09719e62c2b4778cb2f43abea1de1d4955dc44c14264cdf9b165c6cd8f346c4819a43445c678c33959d37cb78ea91b63c5ac6796f31ec4b1620116f3bec9836eeebe2c798b3c2ce8dbb467540678970ba574b119a72b3adeaee1173127286cda332ed8b02b2862c33d5906798137d652d6858eb0df0cd15a679ee3bd25071cf31c21893165bd99302678c71eeb296d31a394b54f41ee9e94713d2a6778625f7177312192564e5a862ee625473bc5b8c76dc32e42cbb85acf363c778b598f2ca66a7a1774f54733c1970ef22e325df5ac1b16cc7e8ef594c4b1e9e86dddf346a981b34f4af63d4737d75)
(br 240
(k 8 18 0x1650d506c4cc9aa2545a9ee3f477b7639462d9f05a96d6547298d59d531591135dcc48d09532d6216ce885b1e9285bd9d24aca87b8674b78c1574d517ac68b512506cd5d59c18a2b98d5650b070979312f7a263bce50ef12516a7b8e518d3123dd130cc995326daab2b283bd9f29e0f23cd671653022d4929ee7ea7621a3f41ee5656524a32a4356d189305530df3423bca99591595953b19f1cabba8624a3543bc971ca998c08bd1b63dc2de899595754706fb3a604604d9b120b7b16216c4b3a6c4c097a1b521a674cc9be3bcfd0f197716656ccf22e6244b90b03f9622dc29c688b942c1122298616b2de604c99622e4cbaca28e33d5b37ce51650ef5acd083027296537d0b06fa16c6a4a18132622eb29773124296f2d53d)
(br 270
(k 8 22 0x1252dacc9b1342c58a193b0cc9fabab2a24a435792e204953b2ea4f4cf73c27a50c9db166f8ef13d5dc4f40e142d3d33c32467aeecf88696524aa7b6e19f62cb89772da5e43120d0ace5647b8f333dcf0649991366dcdf77d8b1712f2cf83dd8b5ac778c5aee9d85653b2ee44cb39891b3312cf9a132ea788596b19d56432c5e90d6243357706fb3ab28b2a4a9e81ca6fb12226bca8eae833acc84f59d21673d6b62cb88b58db9ab78c285c513d166a3b125e4bb8355c52dad08495bd362caade32a5945acae8fd19567c9eb1221abc8c4995342715757b43966dd952ca4f442c3bd6b4958119f0aeb2a62c62d9f2ce5b55306097154cbba8633a5e4366c698118d3165bcdeb2a675250cab165c4d52ee1a12e2ae8378b7654779773f42deca98d18b2ee6cd9d5953b18b2da33a86a6631a5acc085758b68442d752ee316605654f45d49e98151e09)
(br 250
(k 8 18 0x624b299f2d65dc3bc316634cd67c16f20c6d9aa2d4335653dc36e5bd0d1ca6356754c3423accf860860b161ccdf3dc638929931ca778b71a331619377c3b96737c77a2e0ba992394ef29e604b7aeea18186625ef0d142cdf1d616b1b5564df0e13124f8bf14f1592ce6f96e5dc13e2cd5916e679aa16e5ac6492a2f2778988ceab236c3151359419237cd51ca3bc2e2ddaca7e8ad8ae8cab3e5acb79935e43665ad9f326c08718df0e51fa3899f0b5995354305653dd8b4953b1532d62a6868ba9ca9982f2b78b89772f2cf8899ca5655d0224df67cfd16d5d5470d0aea10b2ca5dcc499e19277b6e33e33c668b51de0e31de66a4a36668d65604494669471ee77c494729bb3bd931bb1de0fd604c4aca39631666a4aae8c69653125dd6f0d996b2ccb18c499739e7796f1cc434604c488699d3f56503b8dd8b70b63f8a3ab6194b11750ea66822e7088a569ca064a16d08c0aca5d52537d3d)
(k 9 21 0x594ad96d2d6179354b28e59ed5d5971b731650c5754718d27617572cd99b737cddaa628e494c3029d3b33c63a163425d4a3aeecf86ed9f2ea5dc618cbaca7781746fa16316182678df18136e17a6783445c9ca334659be8589f181316b28ef2ee9e95326627aa3b1e38271442d9d08596b494c12b6b78355712d6434bb8ac98b594ae96d2b6a78a19472e20ce98d3025d4cd3956501ca344df42c33c7e9ee2f277a761713026853b53c3bc6d09f1aa2dd43494254b8824a2dccd12a3146aa163dc18b31aee9be7e8ca9cf3bd3b1793425dd4f1792ee5654757451c40ada3425dcba8d097531e0e537d0b2eeee8d099331ee28c98c99b3674baaca9e86055331a29e9993d08ba623567554319eca99d17731e4f5bd43451033c77b665ad530858f7634ce8ef054d25684ca97718b5ad5d042c7b9be5ac77aba7e81fa7b9136cc53d595953b12529e998f794f1712eeac86a8fd685430bc95957547085a4a5dc0d17c4d8b3a56d654f48d14328e5745e4b598131e62c574c78aca4a434ba9821812de1ccf722e3bcc598f2544344ec8b8df6dc435816cc4c4a197524ab8aa631e634c58c5b022d66755d1975bd650234df49433d651673f418f2d637cb13945c95b1822545aa7a1caa793342c4f4868fd15d45c604399ee1fa7796f5dc6f)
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
)
)
(br 100
(br 175
(br 154
(k 9 20 0x4f4604275b12fa6d82b49e8ed11a3996538c2866f8be8e32d626cdb1732fccb0b68b98e36746b18a0a189f2a6d796e36c26cc11963224f441ed79b62fcfd0b29592dc2c4cb33e629de09e96d305471912644f4ce9fa28e30ca9a8623cc70658ed5d4ac8ba9bf2e22ba76b5e5b450c27c5b8c328676b3a7045b4c537ceb0b29c654c638931733164f4b68725d907d27a608cb2f42dcc596d1be628c59da7599e2ca2ca6d850d6f2666589e95917e36c65861d3d3167e86e4ac96e1626599f3145d4b693d0cb3b4df050c62b4e588b9b362d470a8e7586d86585b4b12ca62d631262eaa99d667b9605c99e04f9bf2a64399e3bc644b90ba9de4a8b99b32fcbd0bd19650cb699f314eb0af1d631cdb0db2ea6a44e9b9362434569be35405f9d6b6a7a7683053d19f27a54c2a9da27a779c69885784f8408c533e498ce87516e5f56f03596e21c3045fae62eaa98b9ac6679d635413a528c10c70c89facf8813acc306aced15a638be96d3161af17ed395915d62ced14a3bceb38d770042574c34c4df0df3b470886886a621826a9b613d0c79815b46d98b27a575317045f5d91d32f62d476ab2718b78c32623045d45b4b89812bae08ba8c719633e2d4c1564e35dd17)
(br 146
(k 9 21 0x286ce85d4cea8667d712ba4f45f4ce84d96d50c54c6d8e318eae89e952608ce93d18235431663cc154c305631ec5280a9674ae99a2c4214d095d0972fa31c45b3a3053d38c67cc88bf9af2ea5dd3d54c2f4db1533846757333c13d58cdf1aa14a708930e15cd2f1c133a4f45acd08be99d4ec979732a62a6998ac9af50d7119d2c22deb28eaa7a4a826650cc593b25c4d8af2ca6d97a0ee38c5e55317f32e3365d4c3b429e815e4687530cbea8eae86f89715e0548cd134c30bf16e30ce313d1c665ba617a594b6b722a623c6193314e4dbce0af36c5649e965754f48acb82356704d09532e617b674c3a7aaebb20731be254c30df1864d89994736c74cb7aca14327a6f93332dcb03566fb3a2c29e83353b594458b298e71837d592ba29cb28cd8df4f4c30c119f2da07310a3045299a9d9c6858644ac8e59b767c9d8cf959322c5a160c114a858e33226d8cf97932c5c4336668df2943d9860e31b6d997932262d6550c6447e8e6aea5b4aeaa62a69786dc4b8c15b4b79592fa99ad219f126a195305bcaf1cc18e6694a11a609863842f4528e132c6ac5b8c72f60e992e67d3d574a19c6bb8214eb93d286594db2662ba27ae8836c9d99ab28c39b716e31d7738d3f013e2e2b2a76668a538cb98b292f54c1822a47d3b60db10676c4d8b647a7a0cf98b38ccd2763148b02944b0be51c569c66399e7780db62ce3574b28e49772ea27e305652d2a1933015266aba5d4be9c63544fce151d1b)
(k 9 24 0xe294711322e42c7185c5313421471c54fc6d34225ebb9fa5a4c519ab6889837d133150d13f28e0c31be4c4a3baa5cca99da4355d27a05095218277b4e5cc2943e8df25e332254c142c678578b493137cdb09f0c118e37c989de19e5a424cc142ce303bccb96e3044a84bcb9963644d4a626745bca3a867586752f44c8b90b12f3343acd108f26250c578eb36cbd0608cf42c18e2dd2f18250ceb2625a85c4509825a45b42e53d10e2f64f4bf3ac5dcb4a362662fccb0cb99d3ad2f0b49868b90b0cebaa4f4cc9712da14328e4f4ef0a527c578c725e7586393d25e51d6936c28eb88d999d0cb1db0ca4fa8634ea39d66f9fa16d1731c6d09dd1532e65e83ac6d8df6bcfd3326753d18aae837c0b72f4cc9e732e758bb9c608513e758e31866f815d38ceb214cf6bc1422a4eb1c62ee3462f52f0de5cc856753d0cb17a3ad430639d672c67a8e76825e50ccda622a6b497d37cbb8be84c4df69c5dd5938c5dced19e86aea1c6684bb99927e2eeba87046592e3b41dc899be8685c45c57542c664ba9b6434769fa0669c633ea38db45c4fd0b2eaae9aa187152989771916644c4bb9995749f8214b09be143664ba97d33a584b4982859130dc832e9790a3226594333a305b72de34662cceaba7584994327e2bc1de609d66d90b17544c7097a09b1960cb2a4a1aea584664619827590b1c25a80b92dc57b223b662cd399d0a991e77a7a314284638af50c1634bc9e8af6dcaea7e27a30c2b96f2fceb09e9de21c5f99609d93d5a42a69d8c3286758af3bc5f8c727e6d8c88bf33a32ce119716f12f1db62ccea7a0de0f4ce9992e2a18ce93b25e409d62e250cae8ef4fcdf03966d89319a778e150d1b17727618e9f8cb0b497150c294c32a66fa167e84fc5c4df2ba7e8e32266a861cb49811694f4df43565)
)
)
(br 190
(k 9 19 0x37c36c2752f03f9be304528eb2de619de18237cae9c609715e182294c336658cdf1c62f45aa162ca366758b719a42c12ec599f2ce33442cc58e28db314ca9653cc2c45b98758c36c18a97ab6584eb37c30ccf8cd1650bd62d2f3bc3162f45a8eb6d42d5952ca7b9fa037ce12b41a85917a6683899d59419a708c13023ac605612ca5a8688674d137c8d8345c10df30c5e9de1b9332b68e319942cb549462c1be928cd1023445ea163323345e9debaa7a2e22f40ef12e5ea5e37c0af1d6e0a5e7998a326b1818a979d65a8daaca0ef0d798b3822da6646103f46131c733ad2f1c11a26f8b6946c985289d12e0df3f4499d6b186f8ef2ba71a4a1631e66e4b2b6a2d4cd0595b522e7e96d07eb6a628b524a86a9e14a0b6a5e5dcf33142da9786da1a7a44097117a06f434628c32e2ca8b53f433a3eacc90d17a7eaea2b2ae8584b52ea9ea8e14a3141b6779671c6929754cc2d42da5dc589e636c7ba1a2f6ba8ba9fa0b7991392b69972ea758fd1c21973acdb4942de36c60999334759ed13a2de3ae5bce1182197102664f33b4316b09d65a8ef17b1de1a23cd0b5d42da2fc468bd99730cbb9d642c2745e9de92a7a1932d4e29751b63145d4ef05a8a93cc778c53b47e84b8fd4952f2ba1913265bcd797f32e3f4eb0a918e708b699736c8982d42fe5bd752ee629d61d60c525cae8a917b2859b1592dabb9da3840eb2c4658e1314db2166783143456f1d65885bcb16442c5750b79422ba2a44b98a5f83acc536c9e8b90db2de2345c9773f42fcba93d3b4ef06383bcbdb5e1e6c98a13b4cf1a21a73f4b699736cb7a5e2ba7ba8a2da3f4868cb8ef49533015e674c32ee9e8b1059a4a314bf3ac1993222fd77162314ba9d6678fd0c88cf3ace107e97e3cc679b60cb36c708c111a5dd170d39b68582b4e10cf1d6c8831ccf0f219e75aea2de2bc305250619427e8eb18a6d8674da9b92b45e9c14f4ef4d573)
(br 195
(br 180
(k 9 18 0x322978cd12f0f318e36d0b0decc9531994fc1b6c8ae206d9be85837c858c73cc7191767c67c13ecf99d3544ed9517936ab29fa1473f4f706559f35567574382bb8bd13f1e6e28a399365467c3147859551c9894f5756d036c7b8ef1bea1ae2ba8f68858384ad1b438cb08b20ef304950c12f4cd0eb3361c12166d8669c20de42cdf1b4f49fa2ba60436c618429be3dc214e308586d7c4c0982384cd1e103acb34fcce98b0e199337d0b664fd5943bcc898175419a7b8e30f72ca7596a0a1a1630cef1c63f46faea9e85f8c71470fd31ca18978a145cdb1a2031ca5654b29e67087045096d28c6a8a79432a64bc4bca115328eba86453f0a353cbaaca799be09fb2a5d5431471e62856d03cca527eca965384e31652da153654b29c215337cc544c1471663cd9506697567d53059b2a50a8618e1952ca529b62fc599fa2dcf70a38528b915a5b45189b33467cb3aba7991308ba861472da50cd518a4bc51d752ca7991337c37cd10d507eb2a52879aca6d8294979e636c4f965384af0b29ee5ea1a18f664a78b895d16e29c63854d431654f4ae825e4d90258d3b25c53c4f8c7294df1432ba4ecd51a20c114a354df38c16e294cd0a99066f84f5932e650ca9832aa994f3353336c4f45c4bba864ccc116525e9f831d0b1b62b437c9996b27c5b9c67781de5b53d4bc999432a64ec66c3f4ad8e34ec5b8c99634bca99be07e89d5dd3d33e4eca9aba75836c71a7a54ca796746d25)
(k 9 17 0x604e294a9e8adaea27aae85dcb70b72ee2950b49442c618c98c9a6a434f33443bcf709e95d69c4bd0d1ee05d52f3dc77a7a2c292971153575a10f321625c2bc859de3dc5987357127a5b52f64c0d3a8e5ad173f412e2bc61873744ef216ad81454bcef1453cd914fcdb1770c72c23bcbb9c54f4929352f22eea28302ca9254f4ae8a39452ba1b5584b695d28a7b90b5dc6bc6d90b1d72f29797f64cb309a9e636c5150b56c14521a5757725e798db4fce112f1432662fca395e31c5b4664868ea59c9a8b684d8af12f5b462a8a4d5930a18c714613f4bc638bf3f56d0af12aba99a27eae9e628a8d91307996b4bcbfa160fd2625d460a1a51454d5d3dcd50cd1930854fc6395b34216a574ba99a35209751ca297e22e9793f23629c4d4ae8cd286639aa7985152f0c13bc4998616d2eaa394544ced027a20db32fc578f3326a389ea7e26a2fc2ea3dcfd08515edfa8e28a574f32c42fc2266cc258a29ee5f8e595e1ee7796e13d13d28a7b9de24a604aea7e67c9302fc9f9fa25d9518a64cae9453cd77025c509da3f4bf15e28a5749e9de618a29751fa1321622869e96e17916e7e9ee12e51cdb0fd30cef54ceb)
)
(br 200
(br 185
(k 9 19 0x3aca185f8ef2deca99919b25e685751aab689f9690f70638f76fcd99773425ad3f3542ee25c77a866741774fc852a4b4b2a16d2d2a1aea7e8286778779d6302548e10f30e12b4cd1c1332086665692c27e833ce11da3ac3adc10af0fe3b5433165ab6a2ee0ed12a4fd432b628456c7696b1c15dd9d262c096d2b23459503bca1b9a3aacaa8e262b585498b54c4bc798eb0eb3bc769995b46649796b3f5754f4654658a91c55b4ba825c4d88d3cc51d130979e656d753542da5a53f2ea7e85a97533c3346a8638b79ee64d4309ead232aad9fa6d816ab693d2ea2a4f33b415a28e54cbb93f654f32265b4e14343b2759431ee5647082dcb6b6e64c33cb69750a9aea5e4eb2a433d1b2260cf27a5d4a93bc262678ef5c4ed33a0b78c59312fd6d18e2ee859433cc7b9aa3aa4bccc8b90758f37d4735995b4ca85dceb1eea98798ef0db2a4724cfaee25e15abc877a8659d935c4fd51417ecd8cf0a18a1ae2cd8b693d5ac5b867a8e2340bc98b12e9f8cf2a4db18e978b4aa61d332665aee36e27a4cd692de619de32e5fc27a1e46d98628662cbcaa6326bb9de0b7ada17a254a11665e5472fc3169e84289eaea5e8b533c0cf1bf19ed9b6e24d7717128ecd8db4fceb0568cd196678b5816e6696f1ec65ad236ebb8cf3bc0cd5a4679de6d8fd42c6aa4a06a8d11c25797f45c64ce797f0c99e6332bf8b6ade16f17e6a9da3851756c1462bcc09533cccf08b99318e32c2bcc09b62a6678a93cd312ee2de77c5bcec97517a494bf13116a2fc62cf3196494ce99e75867a162ea5140fd6053d3aa514b89cd19e3ad930509a95b49e829593564675815dc5d4cc9452ee2da50856b825c55b3bd35)
(br 146
(k 9 21 0x31c4f4618db9332a6778778b18c32a63bd2f2de6756d13b2de30ca9a860974f4a982b83d15331c658af3bc54d4364ceb01c91e1ec4f4bf334234276ceae22fc1de2cc2bd931535bd2f2e25d45f9d67e85c49db264fc2ca9d94327e29e9984d9621cc6199a2bc67c15e778a798ec986dcef33ceb36c564c799b19b31e7783a667c5739a194234591867e866c6192f6749d1431864fccd15ab8867450c4ec9788d17e75ae219b4edc127e7e93d2da18815e9d9865d44504d88d1533bc9d15a6890d37c6a808f0b2528a194e2c4428cc9712b43d2f699f19d286b8b2a584cd1933ac2dcc795337cef38c25c54c9d9432ee18e28457b5e15e4199a15e68813674c97334b719e14a1e43e9960a50c7b3a2c8578a518625ca1334ba827a2c94a25ca999b27420c6a85794a33cd1061a7613b25ccd19eb89be08316a19eb8895334de94f0cd0ea1e43e8b10c72545aa7a5b4e309b29e31e54cb28a1ae26f8bd3f50b0a99d633d1b)
(k 9 18 0x59050c70b823695a2540ef215c119a5e9610c988d21416e3bc1b69f92a2f48533470aca039906c09773420eb5dd9907b43fb6eda86cc5f9d662c5bcc59b6316feb3a2ee18e1b5b533a46c5dcb78de1b537c6393d1633165acdb42c6dc6f8db4fd990758ef2363e9d304d93b36c42ce99beda84ec9b67571594fd0166cc9533663dceb2163cdb51931f46d571181143366b08eeaca3824fcfd4f4b50778b306a675b56542165aced99a2f459445c68ce6bea2eecea8610b37d710c7b9a97826cdb1d65e9faba8a98e28cca7aba9955b46747c426ae20a9a5e4fcf3025c37b6ab89be46c7baca5b467ca9b826a84a8d51315949e9750df3da0a112a6689d0b51a2354b78df2342de6a8e327e2ab2a1062844a88d06d8ea89a6a9eeb284f9b75d5430194d53daea8668df32aba99d5b43cc6d8b2a7a1651752a636cb2a86379c137c36a6da5e16d25c654b592f37d3f3f42b256837ca515313e66cbba8e0ad3628ba664fc54d13654b69653850d)
)
)
(br 205
(br 180
(k 9 19 0x16a12f1826a8da2045e8a19e916ae2873cdfa86ca828e3159d2ce5b59506d9fa51c8b90b19528e6384ec4f91762c51ce2afe6f8859c60cb3f4f706f8af42c6289b1eeea9aaae87859d1ee65c3762f54313b05ddbb5c543674fd262b2825edac220a3a0119adcada7659919d332654f8ae2ba864cef1d63842f4cb9933822ee10abfb3262ccd0e10eb1b6cc99d3f41fac595b0668fd5fcbb85d674c0aca1fa1935dcbf8cd316da8e12d40970e68594338c758bd1de3ba1de68d9917a668fd5d53d0c70b989f94325c6bd3304b9336bcc136c09d9421ec2b9166698627e304cb1730fe24ca999e2864cc5090b19e639de34418a0ef6746097f30ca9a76165294704fd0c31b642d71077ae212e68b3a21654d6d026c7788a6699d3054327e6f8d5070d8b2fe6f867d8b2fe77863825c63b5e77a7a54c5dcb2a9e5b4cb86eccf97515a21632d6d37c53cc750c999c6097a7626d9d09db3e5655d05d2de5ccb09754f44ec4bce098b33a9e9753f46643bd3d2665d4a999533ab69d60ef2a653d5d28638d1b49435459429e6aa2e4f453c9ea5e177654b2a7e798498a317e31cd113127e4f4cf0ca8c52ca799c228e54c17515eb288d50c97953097b029f9e632cdf037c654a145d43117384e30609aa1962e26d8e30608af36c23c4f9c6668ce9952ea28c2e2528c12bc659be27a5b4ceb02a185f8a71965d43264f565302654ba9b607a5c49797537cfd3dd0d)
(k 9 17 0xe10979c29f8a299e4c40af3426089a96d2e23def98e6a66ad99325e7ea2e0ca97e2bd772ea16f56c1b66ab269a83546d98b4d5312a61af2bd431b50c997b36ab896f514ba8538c754d2f07698a2942d40ba5d4ed5b46cc57af6a28518c718b2d46697b1b69e99e1814f431c7083f5955dd5d2e239a574dc99d5153f3cc50ca284c4cbaea50cca90d0658a9966ba99527e7e94536c51436c659fa13f3cc8d35418112a585951955b4e2a7a27aae945384f704e8bd5bc7e87085bdf55b49a8bd1752dabd82847b26630cfd1462da26a1523d9da3f4639825f84d8bd0b51c224c6d9fa5781da234c52f6ac8db2da05d3822d56d0ed16a7097b4f41953029e8db54d310a29da2945a86296d16d18a5a8b693d3852551ccf18128e5c45c59f4fc01eb2a7e8b09592da304b54f454d7509eb2a2f55d0b896f3f5453dceb0b69a933a978579a725e6d8d113d18128a979c20cb384cf42c7f417a3ae51cd196f25eceab2928396654adaea4bc2ead097725e92a8e2ee65462a86b6833d753b41d630470ada674372734a5093196758da982ac8734db1d506d8e63e8c5196758b79d336eadaea9a8708cb0b136c7b818ebaab61b6314659d61b63acc14d41d6cc99554d5d04d59d5645759919f5d4b6864d9d2eac0828ece9994d5c10cb1b636e33ac0999236bb8caac25b4ba86d9824fd434f4ef)
)
(br 215
(br 180
(k 9 23 0x9f9d72ce6f91b3147b8cf86f8ada8e5cc9fb2a19d18a798df3766a8f709d885b325c4cea5e54c25ebc97f4fca18bb9793b2ddaca59cfd0a98779b750e110db0b29e63dc6d99a42d990932162f57115310b5c4df5d43148b8e31ee53c9f822eb9b7e1731fa7b933376a38a38605433dcdd9135dc2e26f8cf54c37e5ccf32d69fb2a0fd12e3852f0fd2867b91359425e2fca18b718a799130db28665c5b9ee16e71845ca9a866faea868bb98b15942268456b321811c23686506a165c1193302384bd177056b02708c14341a16e4ee9991995dc6d1812ee869fa06d85e90d784f8afe65c574dbb26ce87c50d17a344ccb1e62c21a2f5b539a6f58159421ac09d97540ae8fd594d0b3abf98b31ee28b28ad1431773f4eb18b2ca3b2859c6384b50758b28e6b32084b999a1f93bc684eb2f48687214a3ac868e20cd36c759fa0fd10a859a121a344df5d53d0bb96b2a622c4ed2f1ec254c126613d05fd774f4aca7663c4ed532667793f1792ee2fc5b8c34bceb1662b21de979431fa5d4cb05f92f2a62ba618cb3bcd10ac94f27a2dceb1666784eca99fa33ca1812eb293d64cb98c327e50c25ec597131e50d53266779b635420c6193b04fafe5bd4307f2de4f4d992f3bc5c4ba8ba9d64bd5331e6f85a80fe66ad62dcc78346668833169d8b728614a2b4c71d6bb827c9999a575533bce304596e1cc608a115e30c2e25d54325e286102704a13345d4c5a7a6f8cb08d16e31c978578c71262dc61a7a2cc5e9a20df20c5999e53c32c668bd0b28d131e33cdf2d69e86faa632a9994f36c334a79bd3540b51829e94f33c5b825c5299a1a29e9be0a512a24ccd16a639c619919d2e2a192f3824f4df29e7ea162a633c4fd5d46d25)
(k 9 23 0xcb8ef51ca1ab213f2627991319e22e32a7b8c536c27e4c4f33b436c899c28681b654c5e90d1aabaa8e5dcb89b53f419a0c99fae08bd21a3dcdb19d3843f4eb6043f4b38bd6845dd990868ed10a3322ee7b8e121a7eb02ca86d5815840779772558118164d9d07799a215611b93f5d50768c11d6c083b58165427e45c678a19eeca9c9584b538a1cd0cd654102758d11b63bcc319734e62d2f51c654c5aa60fd36c6790b1de3456b5d53d0ba8658db1771b6a39335641b6655592c29e9de27e33d1b1aa10b052b3a77ab2584e103f43bd3d17e61a8e33c5646541f4ef4f41829e99ea98675595dceb4941de2b4ce9621de3856b0eb216bb86cc3f8ed1de7e89915a33d950b59a932a7e8a39d62d6618678f31a2858b59aa19e3bcd4aa6ba832a434cf3cc85854ced1953cc609d617767434e5ad9d3da715810ed65415a3b4c11d6ba9deac859d8133e66460419669dd5564cfb3a4224c595159735714d44944bcef1d61934bcb39133665eced09799e35434e754cab9a76aea0cc9c25d4f31963bc69c665533acfd1ee1b936ecca7a3aa0c1734cab320cf18a778979aa21631ce10c51e65dceb1eece81d57349e92e64d99193654bc9daac83326a4fd7243f4cb995734c9ae2a2832c618b59aa9a8ed1353844d4588db1c2679770ba9e68d81969aaee2c4eb1750eb0eb32c3acc30cf3563329e99f5dd353bc3845d4ef0eb125050ab267c9e9decc8e69955d45d4cfb529a91754c0bf19631d352f6798a98b12ea75a620ba5ec5acbb95306095a3b462ab24f4ef031492ab2679d6a287585c4eb514988b10fd1966a8db2ea7b8df836cb119d3556b4fd5d)
)
(br 185
(br 117
(k 9 17 0xa28ce93319d5bcdb865452a7a565812fd4705ba8e2bccfa7e27a3dccf0a3a7a5c4ae8a194505097e13d2a440b2a5c5473f42bc499714d4b1026c5f9de31c7b9fa6d89293d0399592fc778af1ec898f717f15e27e5fc18b0f2398e151cbf4f427a50d473bc8986745a9fa2f4a29ee5b87780ef2dc579faca9453dc0e25bab244ccf92607798a1ad3528e0a1674e098b16a9e8366cea7a16a3053567c2f4f733c3a65f8b50fd17e7b8a28f716a3153f0b518a679e6bb82cd3d1da3f45289504f46db2a7e8a52844987e8b52bc4f4768fd2ea09a8db2b2c0b7e25c2dc4bade3b86756f0fd384af2fc24c3b89280f5a72f6ba8a2ab24f54714728a4f5773bcc30379b73ee3b8664ca9752d470afe0c5a4a2e8cb26228a18b6553d33e316ba9da29424ab684f53132c5c96a1da1b6a293131462c2f9310c517a3b49e8b92d4654ac9992ea65a6a2ba3b45759f27a7099e032c8718e2dc5e96a0b328a5b9fab785094533cf713509a9d92d2ba8db1453dcfd0f70531824d462d455d56d0f71751621f46da6aae93d3bd53)
(br 118
(k 8 17 0x60aee4bc4585e462ab65dcc30971aa5d49884f4a316a334b38ba8c096719a98aa628a315772f66782ee67a7a342ba8c98b6aee54cac97551456c515772b2684bf4bc27a4d4971867785accf0caa7a6ac27a7094625c684cd5dc5b4d505734297a7e28651c6852f2a60e151450cd50a72d5770c0a5e3bcc331cf304bd7b33c5dcb39592ea5bca996e1aa6389f89e9430cf18e708735dcef1968d84f4a38a3ade4d49719f37e6843f97725e5f86095b3264c4bb9962a65b827a304cb5dc979de31c67a2e12f29c5b8ba8d518a384bd9452fd13)
(k 9 21 0xc70c98974d4b59a716f3262fd0d14726a5a4c325e8b897a364fc25e70c2959323631c659fa25e33ccd0979fa15ea18c54344349e8c71fa32c53aa64d4f30a32f62743b2584baa7a5a8a193f15216d2862949716d2a4ae92686856c4b99e5bc5f8c74d4d11930a92da5d50d2ba5145b49f95d07e8fe15267aa613d3424c5754bca29b67b8b493f0564b6a1aa38868c538a9f807f4bcca99a714a52de2d53d0cc9fa5bc64d6d2b24f5451775749a9e62ee54cb682bcd09951b6714a516a9e95d0db4d51715322e6785745699e56c0409e632d2f2bc574548cb15a6789797f19e63a7a19e31ca2aa650c99a1607e8cd32a528604b098b2a6ca9692d53d066a7ae295d28a7b8b68528b54f51338434e3dcdb05a4cd2f2065a162ee61b3a5b55916936d4306198264c67a8e4fc2da9f9b52a697a4a1435b4ce8668f7196b48cf1691022e55b5d466413ac987d5642a4c50a92b4ba8bb97105d11a62ada3264fc7b9faa28332fa9955dcad8fd1ee0cb3a6b587e9255dd3f2eaae86085650b36c19630c60ab2bb85dccab3e5c462ab628e65462aea9a85656b09ab0219aac97b42c5ed470d13325652f09294a56c799455dc42ca3842c6387b996528f32dabb8c31b62ea186cf8db3047a45e832d77494baad21e69fa860af42c19a85ab219aa38aca5e30226a2dc929963cd770cd0b728ec981c2da9cd295812ea5ed4374c36c7e8a995950c42c5e8fd2869a810a5296f27ec0959655c14f4ef04d4a3afe4b96f25e0cb4d4a392f2bc6385bd752b22ea33e51cba96b4d4a985fc9719aa1a2e19a59c6297b0b38cd1667e9a331d3f0b683f4af18e234cd10a5bcc9a8e3aa9f8bb85b4a715e5eca399d2b2c996f5152f3cc15d4fca99e632c92a360c52bc4bd4518e8985796f2660bb9593cd934bd0b0db1960c23049f92f0ad12a44c6d99a0956556f4343047eaea514514578a293f2d6304b71fa5ed5d3dcd5)
)
)
(br 95
(k 7 18 0x5fcc5aba56cd50df856467d673555d0a396132a5dc6aa1ab69750a7a1ab29e646c7598a05b5634bccf95d4fc9d91b1c69285fd254f45944bc898a532a5950d38414a2559d2ea2f438c1c6bb9c3366bc8a118a3325fcbb8bba7a6192f266929de2ba46c7b825cd52ee4bcb28b72ce79863cb29e6d18bb8f758c5dc0b75fd9d3166056531e5d41d6bb98f4953d0bf9aa294574b88628db4359506f17abaa8e2da494b292f53cfd)
(br 75
(br 225
(k 8 20 0x28e53c9793d3f425e5646d9650a133ac79712f29289d9713aeca9750508a762cbc86d294674ad97525e62850d531864bc2ca6f98f2da9e854d992e2ba9fa0b88db494ae9be5d4638c31966aa1627a5751b1650c516e4f50d44c5e4599312ce17554c3d88d0cf5b42d46aa5e5945ba1a1962d451c4693f434b392f2ca1712fea392f5d4fd18121a36cbf8c7aea0c59813266f906286435d519eb28d116a9e9e616e42c9d91702d58b32663cd08c5aea8596d15a9e862c6793b2862dc574c7a9e31d0b49413e36d4328e63cb6a1a7181932a6858db4ec9fa4a2a6ba8929754bc2feb298f4f4ef)
(br 255
(k 8 18 0xc994336c54c54cb28428db13ec589eaea13b28ca9b1e6fa1633c8d886a2638a5d46d84fd6d1be7350d17f18f5d4bb8ba96a9e87e90b1b662d5d3cc5d49e96524a1934f45299d19a3550b38c14f18e978df3f459437d8b1b66853d3ac1534bd6505f2663f575054d2f4956d049a763f55d1752fe9e9de036d993f45ea7a0db1be7eaea2ca5d4c509789533a50ceb2161b633457495143674979de1a1179594a986695363d0b19d33cdf49431492965434a1067d7957468d6527a5b464cb2ade5d438c75aee12f182538b71c63ac4bc254ce92f494ef09ea5e54cdf62c830c9b8a59c38c7599d4943bc998fd5d41fa6752f19d56489aca18a0df3545eaea49428679aca868bb9cb0d9afe64cc0ab259d5d05a8674ccb66714d1aeac78cb8778c725e3b913594a3816ea19a32da718a19d63f5774f5eb)
(k 9 19 0x2162b2234858cb3cc25e5d4deb3232650d9d2ba1be32c6d86089519636d3b14353c9f92f1952e2999de46c4cc9d99d19d2ea5b5432ba7583bc8d16d2b46542b8831db67c9999a19a6d8668df266ba9c69289d96d31e2daca9b513f4941b63166fb56372c999a32631664d6d17a5c462c9f94f5952f063ca999542d252bab3837d532ee76cb8900a8e4bd753f42ee5658b17a5fc077346cc96131631671aee37abf838d0b0933bd8f49458cd18346778e31d6dbaee51d750d11ab0c7b8a4bcef16e44ccd0c5b327e8ce9fd2f56506885bb32718fd0fd2865d4eb2d53d0294fd2da4bcdb19e2861061be344eaa865b4d516d27e4f52f0c7aea6d5530d525e54ca53cc89845d4316e5dc5d4c7aa6594e34343ccac9671632865d49794f0ce8cb1b654d4327e4bc5d5333bc2b2bb95313b1b68597538c2da9793b17525ece95d3ac8da4a1de5c4196aeb2a1d692853d651472a6b6a5e09da169295d59c2fe67c5ea86ba9fa25e1aa4cc9f85793f2a67e8b713f2ca654c0a86798a389785688d354529e66f8ac9750caa2e5946f95350c4699717524a594b738c38c6d8c51be89a1a10b0ef12f17a6589f5d4868b5302c786757551c50c758fd1992d419d2867590b1c63b9614941a36dce30bf87d262db9de3ad755dc27663da32b61d6434a18718bb9932fea19de3b9135953d7ac674664b8aca59c50c51d991db5c5750b7a1653cbf874c6756532a778c597f37d4316d4cc5e4b69b11933d64fd9d4bc13b3266fa16b3842d4331e33c97aea928f58bf9d324aacaba0cc97f1dcb0aee25ec7820cc797f1be1be8999a18f2fe3b8cc9be7e8bd5945947996a25e5fccb8779651fac79470718ef1d6ccaeeba9810ed8674ef19e92aeed0a7a16537c5d46a8ba9653f437ca996550c5d4b73cc05eb726c4455d51743613)
)
)
(br 65
(br 245
(k 7 19 0x3be66416d32657462b3250ceb2363548581dd9938d2509e9dd21a4c4aeb3ab289e94f21a574b6b6a0805995b4aeaee4eca396b1b13da574c9acabc89284349293b84498af2ca8ca85bcb3a8656caeb26b8850db71be1de51c98933655750a1a1a574e092513b28e5ac4945895d67c7b9132cebc8ca9c52ba4956d27a1433666550d32e67cce95d2da33a50c858c99a35ac3f5654f581153143654cb93d5d5c3)
(k 9 18 0x1992e2316ce9790c513f594316654bcb3e6a8a7ab259d5d15332a62cacada1430f60eaa8ebc9433166a8bc97154d950bca8e4fca9aba27e50d6543437c50c33e669865944ed531b64bcef165216564e32365c5250608bd12f62d5928e18b674d1ad61fa25e3f58b594605d50efaca5acd0b8a5b43bd6f0858e1604b506f8e342d254f45accb8cb8b5b16ed92f13d12f262b287196a19e59497a1adbaea0494678f74ed8b57476cdb92516a9e8b586781b486b3260895050cc137c7b8cf67466411c5b8ef6dc4f59d4bd8b5940ef2b26099d25ec59475b467c1e653d5d27a50cb6b1628644d655bc24a4c4a196f5943dc6a947262ae8d0a7a12f684ceadac989f8eb1be2de5acc596543451c9d93f2b67e95d6540ce8c13556d2ca38471a1a3161990ba44c86b3ab2a7a0c98c33bc4bcc528675875a363346a90b0ef19a42ce34941ee44d0d0cf9de3ad256557715d2de24a0df50d652bac9ae233e0eb1de9e8d50f31c62ca4f4ef335b718b33eed810ac59952e259d4316b4f4a39bebabae2ca704928cf9531fa43492885a76376ce96b113595790674d0a7a2b28695d2e2da9c50da97937a7e9c51bb6c4b596f0fd362d1acac086a84f8e34946849e8f74ec2b2cc9a332e67450ca78c0ab2d9aca1bd594ce93d5ad8b0b5b1628e564b290b65d751652d667cae838c859251c26687b8e15757709daca26267d5d2da2ca50d7764c1de46c85a4a5956f0675652b659d935c451c335775d41820df42ca1aca286a98ae96f5dcb58718ae9ee3ce10c4bccf37c75b66cc82f2765dd39ab296d64c2764f4b5b72cf825e37d254f5a10b790b4bc42ccf1ee2163dcbba86ce82dcef2558b75dff)
)
(k 7 18 0x1be27e6d9671c516b2de6758132e5c4bf98f32a0a193b6ecdb25eb283cd475d4fd0db19e15e0a328e6a92f13f594146cfaa6798b598b26c1ee2bd3136c2b4529962a64bd172266f8ce8a994715344c999596556f1671b6aea1a34262cbf87e8428a51face9995943f442aea2de5aa7a13d3662f2a98c3286294df0239be4f4a9865a864ccef23635525)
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
(br 201
(k 0 0 0x0)
(br 95
(br 185
(k 9 19 0xbc88914a4bc4fced0a91826784f4d09523345793330c13518a708e52dc4187e8564c88115753f45ea8e7284589516e385391a232c4c9860bd1312ee9a8d99ca2d44c49c97930ccb10d26a608b733ceb0c509b4cca38af04bdab336315251da4f53f19e13931c5bc638461fa434e097f066cc497d434c8a8eba8c899b4d4732c60fd13ac88c88923044d46fcfd182be90627a1da3846289d1422ea5e44e9faa3899272619d66d8d50928d55b43146aaba8d85891b13d17518e2c53518a6d8d51911a96e450a621964f57745c1aa608e51c205a96eb693d2ea394eb44c1b3302ca9e6191604eb0508c53bc7ea4a2ee1fa3547b8ef334c0ada0d55dc928cf2d62f2cf8db2ceae8d89c50684d1b02da97538ac48baada0b796d19a799a236c16a16a2b42896119e6695d6d4e11ca5987e8b50b31d67293a1b60294679666695d6d4d18e52de7096d79c1c2bbac63bd3d0db3369982f4c50cf1ee5bcc4b2a05a8cd2cc3850d6d53d08699a3bd750b699a5bc898db1ee6a8166c49b34f4ba8ef394714da99521a5d4fd1b307e9b76cd751de7057951d69)
(br 190
(k 9 21 0x38c66a2e44c688898e32ca2c4df0999b6314ef09e8c544c778cb1c62d4ed07e90d13b2ea768d618a5396f0ed38c595130c30e562c6757b1bb3524d4b69593029986258b2ea3948da26a384e4c09b32da4d53313927a4d4709c6778768b518a3f42b96f4bceb0e51c227a6ccba9da30475828472849565294c39864d44ec8b92e31c758c08976cc9e9debb850892af263c3948b0ed19a6182dc6098b0cca1a10d23c629ca316395654e421ab28e54ec32cc5a6ab1858cc8aca5d427660a6a2e428eba939276194ed07cd393664784d49db66659ca719d646ccf03147133a33a4bd894ec31e0db23cc59be2cc6cc7196f1be174b73945687b97a03d89f2b4cd1be312334518db08b8c31666fa2616f36d1b0b33ace50c4b6a5a866cc798b6245bd9d19ab29c2182584e99c1072a263ad9d038ce537d8b57c1be728bd3bd3d0cd35667d6d06fb1257c44c625b532ab6871b365ac62cd985a8e5604b78728ad37c468312729b658c5e8cf57c6243346f9ca594e14f4072a266d8bd19e3cd3d2da978b797532a998066cc529cf337d2f09998a67ccc9615b470a9e868b08588c50ef28e2c4bf9791b37645e95a58428efe886bea59d893943ad4f2caae874c9e9b30ad38cef2363dc34266d6d1de9794f18f4cd250629653322d4f309797517545cdf1ca382394f49b627c5a8e10399be384bc9d61ca574fa8cd3823845b8db38c0d6284b68c56ac9795b12f2ee7ac869895d4f351c599fab4945)
(br 195
(k 9 20 0x26a4947e9b646c778cd1c65088d0a39da2da4f4c33961863bda3165076b66a3a263dab18b18574bc1c6aea762c63bca3a6a2da3945b5354cceb07e9c637c37cd510d1f53f475aea0d55d59d0df0b29be668fd063d6516e6f95d39430cef1d62f476a7a0df594aea7605b93b1426f8539de618934d5310f3a7a5946a9331d62ca4f4619b326a3acef5dc17921a9288693d5943f4b693d36c2d4ed0e499a574d538c5b4778c09d699a7e08d51c6089e8e31867786a8c32ca8987183da714a52ca9e9c23bcf706d4ca965384bab667042d4ba827c5d3556d0ccada2e2ba9ab1952ca2ca4bdab4fc5d4c7bfe53cfd3cc36ccc8c8ae20e33cd0d1ca332654ba82cc798599c66a86acf316d322d98e36540de2dcd525e36d754343f4779caa384681fac5a1ab28528a339438c7e9620f75aca38518b339462477aca7085ac3f5653aa5d50d1ca6d8e0857cc49651a438d131ab3bc098528ef1c251963394c34f4312798899b312f22679aca0a11e658d2f36c4bccdadaa78634ce870a7a72a762da66cd18ef1aa929be1333cc117334fe90a1c4c490d1fab299d0cd1670ef1bece989189584a539a2f41bf674384384a56843ac77aee0529be70b127287798925446836cc494a868b18f71de5eb6a0cfad6625b52d40df19a2b5dd17a3bce57541b368cc7b123bc1c6728c115e7e8d1b16b2a7a12f3f4998e32be1c64ccef49436aa386d9b54349e8cd90d2be92adac086d8d50c521a5e4f30ef1d60e1146868a12f218a28c729d61aa1792da86b6a33a6bd953cd9f0c50e10a338cd51ca8982bc68489354f751cb3879a623125944fd7733636d4f06a9be15b37c718e136c51c67c5996762451c9f967384f30b39c27b8eb24a9d82c4c595a334da84484a8ad385c51131745e81be2ccdb186384689ca182394688e1434384cd17ab28758ef4953d57569)
(br 200
(k 9 22 0x17927e33c4949e85dd352ea768568594e524abc98f0cd22ccf1be7189b0fd1da68cdb09d2f21475d49e97905eaeab6866aca988768cd33cc317526a9981af33ad1a5e9e872a724d43f4ef135274a382944e8a10ca768e137c21a30c6593d2723f4e50234b716d4e4cf18e061a6a294a918e6f9da10d1969a93d1fa709c621a036c634bc7eaea564b689890d7241dad58e337d3d2764e563068a6a26aa393f4cceb0b68708d50e118e394871396ed3527a17516d7b2c6718334df1b60ed1ca4496527a1714d49eb82719332c698a2e33a5b424ab69654fd1b0e51d61be32c978718349651b62c4e52da2f4758ed4c43945e96d1d6d0a7a4cc9d97744c2143ac668db674c6833c6d8c78b336637cb796e7287b97a0ad38266833d6f08b9162ccdf07a334e50c4b6a5bcb503359d125651427083b60fe899be33c4228b9c619ab78979633ace50eb2f41b3594eb22e5aabe0cd39428cbd14a0679c630ce517a9889d3bd3d0c4b3aca8d5044c718eb0e53bc5ebba0c796e3bc598588d11722946d9be728758ef2f5894f57505e8cd1bebaada0b53cc3ac799720a50b91ca294b73442dcdb0b9354df09e9e644c99ade2de50833e6a856b2a799890b7b12a3844c6d8eb0ba729d54f4625653842de634eaa7a19e36c708b1b12355651d55d55f07b86f8972de334bca8e654979aa3366f5755b50d18f0e31aa1fd771631869795f0e31b6274998c30db37c334998e55e417a619331b66644a8b1284ef494384718714caada634624caaca7986d9de3321aa4bd0d2e2494729be2ee2da594f31653bcaf99a0438df38a5d45094a1deb29e622e3bcc30ba95b3cc619722c411737cc08b930ce50db96f1be589b60db981312594a56d45a86f9ca70a7a0978bd5e45098b59435492ada4c54f3f569)
(br 205
(k 9 20 0x9a8668ba9bb37c6accb4c4678478e114236c12e15ccf32c26aa39be13537c9d97527a19d4f4cf68ceb0638972f616d770a133c5949e9712ea1da3f56d4c43f40716dcae8a91829e8b69654e4cf18e135384384229860b533cc151c26a769be759c62ea27a67c8d04b2d4d08224ed2842ea7253527a09a9817ccd5ada5c4b29750b6b829e9c698818631c76a7a13d1c44399f4d4dd870af671aee8b8394ae8a935e0d55b4ae8a1304e30619fa7593f46c0d55b4ba9c613116236c35608c97236679c615a22c67986779262ea28e182434b88ed3ac8b8718db2ea355311755dd6d0cc9355d57f4cc6d43dd9d19f624ca97718a1bb3322d4c30b538c6eccf97717f33e62aba1bb18aaeb2a7e836c61b32ba8718704cfafe56cdd96f0eb5dcc4aba72863cbf97538c598eb031e37cfd38cd519e7ba1a1d61e66d8e50f39c61812ba719e62c4979170528e30ba594b117524a594c136cfd0e33fa15a598bd18914a1c4668fd594604d89892de5a8758cd22e729c20e179c2f44d8fd5d419a7192f1ee92ada1e70cd63c609c63ac49abe36617a6696f0588c32fe728b919a2f44ea6277a7a5c425e35651c759b637c678f72cc32c1bb33ca33bc8d8c79d637da30fd21a6543667044da1a3561cc979fa3bc684688ef4f4cd077a7aea8fe97f36e189574df59cf34fc38a6d407b9bec696f3541ee6f96d6d50d1c51aaae9653cc27c3f4f368c71a9e18b2ee7098928e57c68ce995b1c632c33cad25e3ace502d4f31ee63ce11ca57c31e989de9e82fe618e33bc7ba4a9d87b8e5053cb6b026d9591ee929754cd69)
(br 180
(br 158
(k 9 22 0x302081112e098118b2ee6045ba1a2f4ad0e20f321a3b6719631d6bb8ce8382c0b3abb86f8db1eec5ad67e80289a25b8fd1c26f8709812cd0d17ac48389de0e11fa6f8cf1de3ea754779b508f166709622e419e3bc81172668c698134230297842b120cb25e224fd1de1b6c48979891021e4e10d40fd62cdf04ed1337c59b1219ebb877961312385810f38b31be619135bc3bccd7d445c6f83f4c0bfa32c6fb122c62266f83d384668359deda94a22e51cc78b592f3bc06937cbf9866fc2763358b33a97abe10230d890cd1fa18662456a6265844cad166344ae8cd0cd294e171445c214b78df3f4778898cd19e3ac0f263cdf19e14a759662b263cc4ace708da87594a8685a1c233c6d8b12ee6cc1d52be8b93b14a6f86253136d132c62e858c709d645c28cd19de5e9ca0fd11357c77bce079b66778c595d3f47b4dbabe5acb79be0da90a0d13167994a2e470845c5b962384688b9394394da9fa6f8574e2b16fe815d1ca348d1276e18dcb566fb46c48d185bc6f8ef1c2344e517a3667e8668ef1c2344956743bdcd3561b32de37cb71a2de9d563c3bc1c257d7f3945e90d09890d11a6f96f166c4b6219d08939466b1663c62cc79fa3bc31e37d8b18f28c7e93f625990709dd254ea821a6f872b1ec48ef060a1a284de9fad1831ec4b46c5b02b28798719fa316564e12762ee2cd471815ac6058917a0b3624669811813847eaca22e2261fa71b0219eb79ca5a82de33d77276758f717f31e7795f49418d57ce30e544cb686d8bf96d58c599d60872dc5990d3cc3ac719fa0a31e6c79de1e63dc7e82f5313bccd0fd1890a339444d2f2dc3ccb10d114a2c4728fd36c098bb6af8c496e3f44c4ef394c337d75)
(k 9 22 0xc099931a0d52d636d130539c2314f34347786d4eb2364346d4b295b3ccfd24a0929aac79a15b438c1c6595592ceae82da9295d33c384af96d5641fa33d631be9783f4df1062ccae9b675862407f5e577334ac99e36c979de2ba14630466ada6246f80e3354b7574b29c21461252d651aba2cc6699e7b8ca9b51c52ee368bf99f07b99f355772d6ae87eaca1b55dc67d950d51eec796517f33a5b5590d5b665e52f12f59c33cc49592ca3dd6b434f34fc37c758e301ee799aa2f41ee6aa1ac78b510d4bc58d5f0f71fabb886b2ab682f4caa1ac68e516b07b99f6ccb5aee1aaafaba1ca434bf8f7594312528e503946fa5ec48ef5945948b8ddaeeaea9e989750334f722e36d0d24a5d5330d18fab664bd790f71d6bb96f0971bec482becf96b15f5bc07598ad9b7e0e356489abebf83f4e3226bb84e8b31bec49ca3ea332674f2afe1133958943468cb79772b60fd2eece97933257d7f19f166c49aa0f5b4644d773660ce9a335ecfb12adb2aae82b24bcf318909d654609d66285dd990899e5097564f4b3a6658f16f0f736a6fb126540dfab25dd9d332bf859b121e662595574ad8df9134bcd5017c669aa798e31d65a85e9a31e62d4c795d0aeb8a62433471893304795f50f31c636d5b18f4bcd51a32ee604c4b6a18a1c62d50d0c5575953f56d0354f31d61e638c304d525eb686fabe3e237cdab128683adb32b60d53cc7285fcb58a16f4c337c199354b583550d14a5ad773cc5b8ad99930ccd17a7eaeaa383846198937c6d86699d2b2778eb0b79d65e831467ca39be33e658b730c718b2ab2146564eb05ad5f2b256c31503889166708af98b356384c49b66fa262f20c512ac5833d8b5ac39eceaca5e45aca3aee708898b39bec4862c6d8e337d5f3555d1652c60cf1a31a12d6cf8db25ebc96130c0f22045759f1b6bcb866cc19a2c460af25646d9c6778f74953b)
)
(br 90
(k 7 17 0xb696519e669594fc4f45e8cb0d627635e4c4bc9962648d93933ca38b89591ca19f31eb6a6a17b51d752ca2727453d38c0baada428cb0435a35d4b68cfb6e3053d27627a5e47290d4e4cf18e2ca3847698d4fd6307290d26aa3a667589e9651752663165d4b2ba26ec4e5635dc19a4f4d5ada98a2e18203b88d5b49ea623ad472764bd13)
(br 80
(k 7 17 0xa97545e8305472624fd5d0ae93f2726d8ed1be2ba7597f3f47146f818275a8e89a1a0618e14bceb0e33466753f21a4ec8983866dd7f3aa68da90759636a5772f663cb68ae91362438c66b329eaca15d2da7690d2260cd1dacc9c91776241633b444cb197a759176e43ac718a51be33476bea9e8768eb21a99aea09f36c768778e34c42a438c4b89318e77aee33d350bb8cf2fe0cd33c4e8a5266619de37d25)
(k 9 21 0x1d51d5272668d50e34fd6d13f1de928bf90d062d8d30d6d1aa9a84d58b3461253bc75a5e44d6518d2da2949298918b3aa6c4ccaca9e86856d0eb4d4bb8c797f21a5b53d5d44d41ca719620ba9da384e35dc9789e93512f27a5d5310cb33cc30c34cc4349a8e50e533c708ed062d3514a768b11c25944f49c9471314ece50ed26a274b698a6184f42729e8b28a51a4cf3942ea0d2619522e4ed1c2718ba9354cceb0ba8d52ca17f31658c974d4449c62ea5c4bc9811652f2dca628b87584bd6d2ca5753f46c3729e84f4ae97530ce515d28e6d8ed1d65dd1304d4e3112768e122621a27aba89d98a2da62cbba6a0bf98adc89ea5eb29d6354574ba93d26a1353b4434769ca186629d646ccf12513e4bc46c9eaca3b41c6bc8c53553f13d2ca2ea594768c59754d5cd4c6090d521a7344e4baaf233a2949a8e12da9e85e4e55841cac689ca7a342704ceada1ca3156116d5e45e4ce96f31ab284c4ce9773949a9655758b03aced19a4956d0ed2da495cd605f5044d5d27a254ce8c0a5e2944bc62d3d5949a9ca14a1d639489aca31e9a98a26a7689f8cf3540eb434549251aab6831a618d55b5350d524a5dcbcb3a33a5b4bf98131a43489aca2da1ca2945caca9eb72f08f21162dc398e11252bc6f81cab29354c42b47e93d1124c4af1be619331361be1166a45bade29c6789ab661654f44e49789e8c630d6d58c1634f4c10a9172768e10ce96e729c6186385333ac19a989331352ca16d4d49ea620c11aa9aaee7189a9be26d1705853f1de928354728eb19a4c4e3574b2a360e551c978df44c8d)
)
)
)
)
)
)
)
)
(k 9 23 0x2b2ba8c12d2a382cabc8ed19e669594fc376718b693527a46ce11da1635f4a38719532e251dc50c09392eeb69714d4162a38628628a9a1a1995dd6d0c34c4cb2e2062ae65b45b97d5bc5b49890a60a6aba9650a3aea0215b30d9a621f4b12f4cb16e9a82dcb7a6ab8b2228e4ec9a84ed0d2ca9c9ca21a314b989f28e768394b69c5434c685b8c13225d46fcbb98f5b5351354ec4354756429c658b18435752c21c4b704896132c976dc06245d32cbd07abab920bd5d4b28b721454c61ade1af594e4a722c62eaa998911a079336625752de4c4cb1891869c9da26a1862b29aae6594595531652ea1c4b790a4e4c14f4cf0635391520f4608ed4347e93d05b8cf1829e8fd5953f1531022a49f9750d18bd98b6cc62d7d0c12dc2a45b8d98c14c57533c2e4ed1893853d13f2ea6284c43845b9894f462aca27a2e58d09c98b18ab1afa3b4ba9ca1722bc709fa979d61752c4ac8c32fa5946a8ed1b731e2149ca7a3323364357527a0932b2ba89eacae881da68c8f14e17cc713edd89c96517533e68d3558d7703b9b73546096506aa1a594cd0e4bea5b4669c14f53118f10d58c66886b02b4a2e12e59416eba9654f429cd789f0c10b65a49751c5f472a663ad130b49822eabb8b88639a207f2e29299a6793f0629af4bc27a9798e2b25a4e31652ea0d11c6d789cb169e99e2ca9f9ca16530e728cd2ea5b4d509ca5e4fc658b296d38cfd03953f054a7e7e89e96d2e6978d524a638c301dc478be981725251ca3f89e9654bccf3850b)
)
)
)
)
)
)
)
)
)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3.result
