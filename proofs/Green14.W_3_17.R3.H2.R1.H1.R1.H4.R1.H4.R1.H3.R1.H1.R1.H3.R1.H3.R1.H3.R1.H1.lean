import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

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
    ClosedState 279 (0x400000030001100000000000000000800000000000000, 0x8002049c00e04000020408000000000000000000000) :=
(br 110
(br 98
(br 165
(k 8 18 0x7124c59a362c62842be26ca787f10e7ea2e1765a4728c12fc4f92304d8875cc27cb3946878cf36c14613e878872c66d82ce5d96143cc90a31ca25cc329e0c913e97a7e0b31529781364985d14a17724ca987654a36354cf3ec19e29ea297b10a0c317e27da72e67e95945c7d9a627e28c52959041ac631e565530bd8a2a9ed395934c5996721e678564b199e21d171532c24bc4b99217e65c8d95f2ce1813f48d945294d995919228cc337c2646f4c931232e5849ca1e21e9f8df14e1be2845a986758758608e51522d44d8fb0349521263945a8e2214cf0b530d1b0db18229cb397b1d630cbb9460a325c8d9671861868b9be16332660cd58c19712e656cec99d2b2585a50db1462d4758c3624bd88769c3045597b1d65bd774bcff)
(br 159
(k 8 17 0x12f24614a564b58cf10a1612dc29c5589b15225ccf39435a668b7a5e246246528b72eeb39fa85826ce517e22c5dcc79668d85488309794a2aca30708696b4528a10710bab896e16628c5a45a43fa5e28cab3042365b96b2ce564cf3fc25ec19a50988394b714eb490625e59cc18ce9895a4970c92d25f84b8bb13131241b5e12f2623c8a16942b6519830c18b728d4f366c38b1abe858a08972cc1661886d0b33fc67a366f8af81f85acd542cc71fe2166cc574ff2be6f86f99e0d9a8a4389713e167514df1451be2d4cf0bbae6afa5e2ba139664728952bad28c292f5a5593ec1b330e515830b34bcb714a564498c182544d96e0925f9851be9799234a574ad9691be18237c638b74bcac9fe17e3f49c98348ceb)
(br 156
(k 7 14 0x6140e630cc29327285b85d8b51452f65189730c2b2c29c236c679f611b59c9789901da5e564b399e03c8fe1b450b4e514c337c5645498517d36a674d48a1152a08e134a3eceb2462ce5642b25d846966185294be9452b2618a28990f26a9be2b226c8d8a09be678e10fd1c25b45b5452b26da2e16e28c7d8df0a996e65ceb2ee22e354ea81bec396f54cb097761454a5e0db2ba54c918e128cb98082175892ba438a9ae6d997759d0f)
(k 9 19 0xd798507f68db11b13cac48fb9af0bb3ad8710b57c3fc7d837c5b9d62c67f87f8389c2c49462c685ad219330a61caf96958d1b10b2ce28c36ceb22e1ad2a65acc99673126f8db0be9b61fed696730e10f36ca346cc183fc85ad264c3ac6391b61d2f10b3554f4c43ac60ab230e3eca996b0a79fa3548da2e2365bcff09891b64cd798f2e25fc236a998f22e1b15ac8b9be0dab326c56b2fed98c318f216a7b0e2ba1a630d1b1c33c25b56b16b2de46dd92fe2dece9310792ded8afa0c11fe8783fa745973fc5f98f46c5dcfd19eb9ace0519fe45c2c653cfb3556b0671360d6132728c39b52d2ae8c35acdf1531d632e58cb39b61675f4fa8a32d25cc5b5ab3fc69d1718737d1b60c1f621460ad236a29e754ecb4a0fe2edcd6c443c5bc4b8bb5cda906488714eb98b390b28c4b8649fe31c75b3a1d631c4b82557343c1fe5fdcd0c72c63fcdeada0ba988eb64c1927d8fd1822d4bb07f8b73044c9be1a75fc7e9675bd710134648957342e6d99d95f4b39950ab0df33c37c678eb13664bd22e653ccbae2d89b92a429c3889512e28c33c7f9523f430ece96f39a6a433ac9ae60df6ccd4afa4c9ca9782d6bf8fb2e67f9171aa063b3ab986d34a5f52f5654508d9f63ac85842c6a8c32fc10e53d0b1aa33c61842db3186ae8c98fb5bd670cc8cf294618b7334df05d8e11326d83267e9b62fcb39a60fd5bd611aa0a92fc669be8b86682de509b62c65bc3499a2a51b16f584ff0dbab637caf97332636a6e4f09d11932ee00da90c918646c6d8b719e3fc16a4c50b1d63f59319a30e56cda9bed88728cd1ff5cdd911b355630c2b9a3acd68b51fa0e56a4b8ac65f56f19533a17d0f5afaea9976c47e96d2a40d592e37c3f96f6a4be9327281fa4cb522fe2dee69e56c4daae2a28294209be30ab783ecb72fa5d85eca3082758a79b333a334326d6851973674851fa5085d89f2de10d2ec5a8eb214668d5385694bd41)
)
)
)
(br 175
(br 156
(k 8 18 0xc09c23fcb503fd3d6a4b99fd312604c692a32e68cd597b40a694c69d9302d68b9aba2fa0ff745773121b6186394991822dc294ff11b10f52c9f90e0c131a8b90f0c33fcbf88db2ef38678952ba2ba5f5996ec7d49793f36656c7f9be39648d8f6a438e2a47fb1a69cc39775846b43564fd812fa63cbb9236647e4fa98961cc6adab382acbf87a4c72dc33cdf3fc36c7f8df3028bb5e15d71c36db30469827f8979522b630648c5f8c33fc43cd313f3a67192a16e26433438c9566431c7e8b219e3fca92945fcbd87fb666242a4350549fe45c7d07face2c9ca0e143c8b8236215671c431c5fb4a7faee34a6656d6744f4c492f2e611b26c3982dc9b0e636d2f1be13d2dcc372c1fe9e91b2e61feb385d9a34bd3f0ff48cfb)
(k 9 19 0xdd9136a430e8998d5a46ccd7ac633ab39be2d2644c686ccbb99a6dcc68bd97718e3fd5d2d2ce8fb46c5ecb697710d58cb78b79632da2dec88fb2ce6ccdf3f46347d87dade7556110f18238c1f4868fd2c66f8678e346c2dc3fc5b9890b746ce30b748d6705ba4646c6f90d2fc053b3a59c668df3fd1b60d3f0619be33431a7e90d2ee1bed79b158c1866f9b72ee58d6910d2161be7d88daee5a56f03f4c18d5694b78cf42c8d858d0b37c0bb156bb96f5ccfb4fc1be8d8678df4fc6dab6978ce8c898f362b18362eaac6c396f19d216b48ce9a911b5a446cd55740e3334b398305bb067fa360b99f658ccf21637d2f4fd311630408972d2434d7ac63ec63a5e0b497137c7dac61be3ed874c437d0f0b498558c698b19874c47d96746c19a59d1b2fe48cc1b021872ce8dabaa782c6678c937cdb8fb12f06698e5bc4bc85ad2574df1c698aa607d932729853325a4ae88782d2e2b0a2a4c49a50d897d2a4bd9891ca988b49176bcdf1b638430c21e324d296971c728c32eeb78df27e7d9674bc0e534a2a4df4c44c55d2cebf89f8a70a537c5bcb697745c5a4c495d43c1a92eeb78df27e9787296d624fb0c4abab39fa0c36a46cc728ff694ea9675853d05fa5e43c1531767da36678df0cf1be7f80fe7f8cf6ec3fc27c5290d30cdf18535217714e678df1823fc619f61b63fd671693866a487b3a8d858cdb07da36878df3f407f30c2eccf1be7d90f0d545c3627e8fb36d2f2240fe7d818959d1338ebd91b37c2c6649fa33a18636c68c7d1ca37cfb4bc3045a85a96346cff69c4bc6f8bf0df236678ab19248c46cff4fd4b)
)
(br 109
(br 127
(k 6 15 0x618b319a16d3345f8b48a290b31c878b318629e668eb18958c6253929651a5e0ce98e59c598bf3851b1d52721a41d4ad94f1931d35c5455b4c1)
(br 123
(k 9 21 0x18233d2f2725846a83f90f12a35467a960c2881294bb05297625c4d9b32ac0e20d39d64b8ab14a1631cca3214c92cc1d628c8514e3c859d4529e638504a798e2144b8a710d3721a752d852ecd502d2a595327a4089c8f218e3254f294cd034a979022a6ca9b30fa2a608507ac2a96102a794a5d84bca30fa2c654ca510e26cd995616334a978ae95318152cc90b98810e25d94a5986a4810c91562e853ca9a1a204a53342cea988129e6382143e86d272175992baa282cd3d29e52c752840ea53c54c4e4b7a8a53ca531c4f88512e14a25e514a998e6cc4b9561d60e6519a72cc9902cc9952c574b8a8a0ca9e8cc9b913661486942609fa09b61c16f3ed532ce9e9310c92de33458ca15041995ac2cd6f2ceac9634e42845ccb194f72cb89315156d16721e6cca7852ca094518d264b321e53c0be4297634e6684f8b3075284c13f453c574c128c52c7eac21872d6878073264852cc5d8cd0312ba608950533ad6f16b0fe43cd9ace9c810e4f84d88728cc114e1565d879354d30b397631c4a84a8c70a2b3a3ec854bc28cb194f0504a788128a29eb1976282514c92142cc638ea5082c653c591025159914f10a2ac598c9614a53f4e1)
(br 139
(k 8 16 0x2c65b9453125d8a2a1e52d2f0ce96e264b3861b128d9390d32961671665297e17e43ca088794156ca590e1a75bc979a32e656c28a97a9629634cbf30c38e29d4b16e43c9b0b73765ac0d39424b8c12ec34ca716ec9825e2ddd3285a314b48d4f0d318243c2645d85299a0ea609661a730e65cb999352c4395b0668a12fe5d8d317ea0a1ab19fa0bf19e1635fcbb2dc859c60a083728a1fcc390a03591b504ac945272cc9d5141434a5187334bb020450a8a5d94f43c43c9503a88516e50846cb096e2fc9534ce1)
(k 9 24 0xfd12e46c3f469897187226b382944b9913f4fb5140e534d1b136355311632825140be5145287d2ec668c11452a653cc712e63c3885056328a2c630ca712e1825f9662e617ea58cd674515673f45bcc99851532ccb399d5b42ec638a2b3a0e263cb9ace2cc5f9c205056313154cd796e378146b196e2cc2ec24c59b26695af33ac3883030c6f5bca793e04994a30cfd1364b94b02649c8bb12eb195b2965984aa625f9d60b49632dc4f9760712c65b96f31c1762fcb73ac72a26064c89acec3844d935cd452b653c0429452ec5143e98e7e989284538bf12e4c563026d4571c899635bd0b02de1fc519fa618c952cfb4bc28a4c51b1f61632dc67459a3642c26458d0b394a58fb4bccf085ac66cc58d2f2ce2de0c398e2643f4c166430eb19b72b65bcb374c3ac644c195b664b78b595b2de72b3a25e6cc75d633065acfb031d2f64cdb98310b21c1933f4812e63264bb6644d675142dc6a9089fa0b9ace58cfd4f55d2c216f18e6dcad9670e5216385452c6978d52c2ac813627c5b90b61c15d624b19fa4bca174c3125bcb19fa585af0305872dec996125e7d85b56f366b382e6754c89713f4664e1226b3863cfd2163add30dab2625c979f65bc56cbfabaa2aa612f2fe26479d670da98954c6258f21cfd0bf1fc30e514ac8c729430eb397e7080b24394228a598c49f6254b702ce7e98e25c678cd12a5283f4872cc608bf92f31e2cc7d96ed984a8678cd2dc608b326c33a236b39c2898c49732a62cceb4e416336e31d2f2ce5fcb58e5514aea622d608759d1b2fe23626c85a625854f05cc5194f59cfd52d0f)
)
)
)
(br 219
(br 76
(k 9 20 0x59808e7e82f9632a4b34bc9181029798e53cab3dc4b8204b594f3dd0f14e0fd29e8796f2c65b89185f2fc2cc5f8918752dc31c5f88d0532dc54ca30fb21e9f9594bc097ba65b4b74fca097b296b09d613f2a42fc8d16e718cb96d0fb2fe0d61f43ec759830fb17c811164283e8ea5b81eca99d63dc2de5b9f6979be0b70be5dc6396612f0be2dca79520bb87b21ca943c2dc7f0b72ce4589716729e639f608dadabb86390e2345b96338c086b1297ac618e1b45a88d21c6354f2f67b8a78638b70be58ce308796e29c83097ac6599be03ed392364c48743c7b8599be6999e0399666f8f70972ac4342fcab2ce2462ac879f62cc54ce31be7e87b80b22553921ca7a1e16a2cc558e619e6f9a66a8bf8fb2a653c27a3245b8bf2d6a285f9631f69f94f3f458ca78b395934c5183e8a914e64862567145282d996f2c663859d452de4fca79632fcdf0518d1983166638638fb1ccbda8a3064fd6f0b39b1322638cf17e565770df56c1425649e98e146988d517e33d630c38cf58d4f4bd0b03f94114528cfb29625c0ecc687f16e638cf0a295b2b2638fb42c514c88564ad9533ad2f1910a31ca2dc52a825650b37cc3)
(br 32
(k 9 20 0xe333c858fd1865389302152f1fa46cab126408539c21c62ec678970b712e29c751ca4481be664c88ba11a644dc8fa5b81464088d12e24c2fd1b1be2e9393fc106334df15638c2dc28a5b97e7f9ca0df1c61f43996e0c8a8a2ac9796e7f90a1942ec6f8a5a1e0fb19d3623951b10f37c5d0e54e5450e31f637c650bb1661be4bc5b90e1f452c2f87f8df5143f9024299e29e4bc7f8bf19e2345b859c5fa5e42c2fc979562364e4ff0fb2ce38c5f96e25e2dccf21410a9787b88b14e24cfd27233465384a90fb0878a31d6434b70b70d26388d0e321a42cb399a7f825e3dd412b2ce8858f759c38c75a1a3ece11864a8498eb0fd33a584a70a70f25b825e2eb3264432e2eb620c71be4b9b52e630e5ccd88cc85d504812d67e85ec979be1c437ca596f5840731c258c2f9767b8eb1be7e8ca548878eb07f1763345485b87d9a30a21b47104b95242c5d2c251a5e4a99206449796e17653853cb79392dcc71867d8bf0a321e718f712e4a8df35411a3ed6d18e29617e3283f90a548868dc9b108b1be4bc6512f2c24a9520bd97e2cca916125c2fcdf234c905484d30a7b8978a931c5f8548a33acfd16b0ea21e2de9797f2c238c9517308792a24642a9e1234fd5d0952ba4bd591231522b2234952fa3ed390850ccad62dadc87d90f214a913125e564b392aa29fe5b819261486a5e5b94b14e4fc48c558a716e718a798e0a298e234fd3dc6f9aa0fb2b25b8448952967f8df30cc1)
(br 54
(k 8 20 0x468b68a338c224bf18e13938c5f8c70d2548328a319d2fe28c8516d2f61e1262b699712e979521d5302b6ac20d62545089312e12e7b8fb0bd966b584b97b5845391a10e09790e3fca32143287f11a11a5387faf66f808e17c10a228571cc28c872cca79ee09318e53cf743c19a5585f1265f81149e8f70ea639231462fceb025ca94bcdf3f4c903f47f98e9786f81423998e7e86f8951f4c942c6982ac598fb21e2fc5a9fe54c1d631c5a8b31ac31d894bc14f6b42298e3ac718fb1a68d85987b97e34c59cda8450ea6387189797e34d0f3f4e102e625d992ba32498a1653cc70fd182234f70c116a2544b8ab08d29c3245a9ee7185acf721e698df35432459805990a66b5a1662ad3d2967f8d314b27e71834cb518e7da361920c938c328852a41bc5496634cdf079093384d533c3f4a28712de354284518b53ac8d8cf1f606b06b1d4a11466f85143051b1be4694b3121be6250b3fcc3)
(br 21
(k 9 19 0xf708729e878df04ba1a2552f1812de15210a5989712628c25cc70b32fc4c4869be0409ee5d87b1667da5e6487b8c708d16631cd548c2ce4bcfb1be38c0bb0fe5bd2f3ecc92dc05490e9797612f2eca31922cc54cd30d329c638bf0c73ac718204324b30b328c63a5e24cb39ee7085dc71a1e5bca78bf1a60a519a2fcfd0fd6c4ce8548816241ccb78a53246a9be0371aa4387329e25c1632945097625c5f8c91aa6fa5e8580893852f10e234498b196e1265acc1a365f82dcb337c2d45498e02a5bd28c5b84b90a9787d94b584c93fc17c328d989fa721f643c638934bcb715d102131312204b72f6528d30c728a5389737c0f225c34889294d533c1cc59d3d2a64fc0c99faa294131d2f10f27e2fc8704bcc71a6399be0a32b26f92f1262fd4f10f05290f2ec6385997e9786f059a5eac8b394f24cbe8978978fb2ccb710f0514a331d2f29e859c248c0a519a284c714b3464e45997e51860cc714e8d828c284a29232ccc708d2fc2fd0b2dc166639be7f821451a7e3341cc598a112618e2fcda8fb0d65187106f10e1f65b83fd832fc854bc18e2cc539f64fc5f82cd5313f48cf70932461265b89197e31ceb3f41d42286507d0230fa329522623f4a537cc907f96643c6490b16b1fe54ca7a361fe53cdf0878a92ec46c6f9669799e0c71763dc678e586361456cac8b7a9e52d0d29410b31cfb07338c7b92a10b05f22c388b22ccb535457)
(br 65
(k 9 22 0x5289310e22430a5ccfd12e624bd88d07b893234429828695d17b1ee34c9500972ccfd0972a43f82faf610255a5e48cf70979422a44a8d531c2de9795d2dc5f8b681cc529f625d2f0751aa214b737c3dce31611b90a9204da8974bceb3242dc2dd39053ca50be16a4396e354598c94bc34ca718e2fc31ceb1c61661451464098918e979673dce116d1c225c4bc1762948743c7196e10d12e5295d35425ea78872c63dc17d0f37ccf0bf1a633ca79310cd17e294215310852a429e21ca917ec49be16b27a8786fade16e9f8bf05192359c668bf1a6a78d7ac67e843c6a93f21ca78970d78fb60ca782a53158cdf16333d2f42c3f460809559cb6a8a584a09767d94b19e12a33d0b12f10d1d43c8cd05bd0b59c9890d294598528b325cdf30c152334b714628a598518a931c618294850648a91c4504b39596748104aa8a1d65f8a298e9885f8c716624c970514df1cc7596330d2f12f2de5749fb1234a624a7833cb71be6253f5845744b8b18df30cc4a7252c32e28a2d4559ab1265b8390b51c4254a931c10e58c5bcb32dcbf04a88d514b095d31252cc346cff)
(k 9 21 0xb78cf5147d8b71590a9946648b59aa52c0e128cb79592969790e7b81aa384bb3dc858bf19e38d3f04fcb794a858859aa33c5b9be05d90e2fc9c91b43c394e796e1c2354d30718bf3f49c8b72364c4c70b52366782a659cd38873f4c9087384679ee2162fea98ac8bfaa6216ad93f21c54cf737c1be14b12a43aa65d8bf16e42c3ec52cf71be598648d51662fc5b92697b661f62dca9825e519b31aa7b8d3236558639c70bb3665bcdf0fb4bd0b0a332e0a59ee978bf1be43cfd05bcf74bce10979fa384699aa16638c37cd333c4bcb793f19e0cf2ec5f9be2ba6aa1643bde14b1aa33c5f8b74bc8d8e3052d2f3dc71a7e37c5f0598e11925b83ecb593f2dd0f0b31c61c634d0f33c2fc6997f19e31c0a531d6717e4f42dc5f8fb4fcfd42c5bc9895b05d82f9465b8b33ec31c3f99e97aee08da5e5b8a998e0b69923852f063a5ea99ee1530fb4bcc937c1a328cac92f37c5fa161f642c8d99e21e91a9e21e53c2945486f17e146598c74bc0a30e624c4a8a53dc5f8b318e97821c46a5e294df3242a6978d2a9e4fc598468458fb2143e8930ea0ba214b092a6496e27e16e2fcfd48ceb0758cf19a9f97b1450c727e7087f049b1e2cc3895d3125ba720c717e518879262cc2146f1f652d2f024cb714e5f82dc70a8a504a798e17e18ccf46c3ac0c92dc54ad63349f94638c598638de6f9fe01f6638eb4e48d96e37c8594b3fcc3)
)
)
)
)
)
(br 230
(br 65
(k 9 22 0x4085196a334648c11d4469451aa25e6346a94a2162dc6a8c106f90f0d2b225b56f514a08be9455645b4acaee0be8b761cd5b0654c2044bb2618d37e61d9334a5dd6953c42c2cd6f3129f8618a952d2f04a8752dc3888d13214f2dca514b30c2de979c218e2a4ff46c504a798130e25e19233c3a8b51aabb8354bb19285a7e54c264608a91a6a5ac20cbb0e43d530b719e30c75ade4fcb19231fe9c9f61823dc3fca996616e6ac7b9932d2312a99770669935ccc29772b6598858fb4fcb194b4bc3121f685a7e1a62a54b5843943c8e11521525a85bd532463fc25d613ed3913f25e61c14ac48978a7987624fb2dc1ca3ecb72a454c6191734c2a45289503ddb53ecd538427e5b8da9aa37d0b08c18e34cb70c496e34cdf182354470b7176334a583ec3a8b52dd390fb3126a8b2d784c86d07a1742684699a17316e56c6f96646c264548fb514ac870a8252ca506d3544fca59392541345c4c495928252ca50da3545967416e28c8daba04a272624fb1896bd8506d6e440842cab19233a34a5cd392dc31c6493230445c708ce8cd1867fa364a8dc99d102a283fc7d8991734e4b70ff28c6083fc4c8a59864fcfb46cb510b1c230a254b71be52942132754294a91ca01e4c496a37c468e22646499d5c41be858329b13245bcd89fe548648cd6b4152674c496e72a5e2e2624549820c91821b52f2ba6a85145fac654c6994f1c61be2de1535bcad9be3ad2f30c558624b79862a42dcbf0ba7f8d546d3102e69fac24c4ae8d3694584e10639a730661d2f1823542e653cc3a7eb085a52f0ff4fd5b2ba262575536250d)
(br 54
(k 8 17 0x354c713e3ac518a71861fe6086a86a9823e86192a2d4508678990a30b3264b50bf25419e37c388954bcc92a4324668638c317e6747da720a31fe24cb50ff19e18e2d4712842baad94567430cfb46c31c30a9c8acade5a88d354e106cd4b35433a678ab0b32628b8c346c28a174d5186564df34c39426467b26334714c484c8ea394df0ce9beb08a29592a64c4a795d0a311a6f9aa8583ed613021f658d390c8a7e4e4d502cd9304b9aaa2932132608b519a6057109c8f22b21e4711633124e4c098d264604c9182c285c4c099208d92f33cfb1c25a95209b1826a87f16a1aa605ad1523e8c48c4b22564c08c08d49814e5ad152514a104226ab22624669815c454dad4c56d)
(br 32
(k 7 14 0x5b9170518b32dd0b11b146559521be28c618ca1d41765b84bcb71c2868fb2540e2174b78694ea96eb092a1523281c4a90ea6f9920f2192624708e31ee34a1243098913642ca3254d50d297f2ba5b475561324c48c30a28bf37c61a1619222e61897a1646c950df1863241f65748696e1ee5587a304750cf1be5b437d0b35416f1f49e8fb2dc91843c9e96e0b34bc9ea16678c339499)
(br 21
(k 8 19 0xa08d2891b2668cb99871b3326d3a7e05bac25653f29e0ba42cce93f64c18e1d44a8b5384858c917e388c98f719a3d8cb8e2863b263884a8e5675450758e62cca9ade52d2f0d28ff3844985d2a648c0fa3ec508b6152284b32dd390a916f29e5b8651463244f87503d2841023884fca5952205890cf08142c5bac2529be09331c5f82cca916a28432e3896116e5299e06fafa3fccf45c2ee0b62ccb74e42985a89233a3ec7f8e270a360e2061434e10bf18e2ec9510d12a4681bd4527252cb52460859765bc7b8df4bcc935414a6f8b51ca16e31c1e8ac92316e1f63dc872d40b3126cba5e3028d96102dcb3126d98c098d54c91b12528978bf1ee6bc868df194cf0c71a62fcac838c6f8fb4fd610b798e37cac8fb4bd0b0858b21a642c718bf254869aa2a65145285653f32661cb794f02550b2daf49b1032b625bcf4ae2a28255457552f1aa0d384a8b70ea408b995926c67a7e1522cd3d6956132499)
(k 9 20 0x21a5fc326bba4669c4f4c98a319a48d870eb27ab9a7e36664cc399153ca98668b6adea082163ac68c7d8b328d614fc3ad5b29e09f53c8597327a504ad93f64c584675933341532dcbbb263dc668f632e0c992ab8842d716c472864cff2a4710859cacea8a1735041ca398fb0a52cd452b254d6f2969781bc498ff3843dcbb95630c1f69788799e4fc618b79fe5ba7216634c4bd9d0d33ec3ec5dccb8b72a68787d8e34fc44d4f050a1e3d99e0978a33069f97f07b306ad851a9e6386397e1b30f63345f966679fe1c634c558499833fd170a59fe61a3616e0a796e4686510e548a313e30c0e2549921d4184a10cf216152514a5817698952438a10f6234408e233a42c2de4fca5952c48ba529be1892364c421a9fac256cac94128a5295d09c96e32431ce117e30c2ec8b9c63dc950978b25142369f82cade53c790c28f21f5392d4a59aa0899631c654cdf11621e38ce507da725a99e075cbe941634ac8bf5bcb19734bcc30584950f4ae94532425429e58ca99be27a728b533c5ccc36cc31a25e4f44594b3944b89c96a194cf030a9ca5ea993d29661854cc709528c5a9aac482c653ca51ca27a08d4f489a363dc2dcd997d4bc2d53965c29e52da50a793f4bd8d14b27a7287b93f2721ee4bcfb2625a865624cf18201bed89fd514eaa5e5744ab2e584c92a458cb794f02967da364e4b50ca678919590b2254d50a130cd308d94f28a4e436a549811ee4399e08145cc30f71be1d55849899230c6509c91730c648ea0b26aada0a78811ca574a991327ac49be059a8a694c70c1a7e43cdf0b88a94c4508e558c1521f6729b12e263d452b2b7a5e08112f27a548953aa05996f4bc9e98e3ece54fd6142c99)
)
)
)
)
(br 76
(br 241
(k 9 20 0x27eb38f70b7ae652d532ee02144b9fa2a4b31be7b89b14b10f2629f9593ac0f72148713e29c182a29be52cfb0b0ada58d134bc6b49e94b13f2967d9131ca1662145f99d28a7b8d385aca99ee3ec9f90f2cc43c59c89ad6639be0fb43c7bac22a62ee9f94f2962fd1b044cb31ee12625cfb2a44188d0c914e21e46cb698e4da5e6782d628cfd18253cf713638c5f913054858d7b4bcf71f634c7187da36679561611fa1660ae8785b262979d62c237cc0a2638c054a1e978b89bea29f61132a64f4bf9be5bc1f646c429be2d472a5e1525c44bce52ba54c5f91343c43c71a7e6796e0f710e9f8574b39ee54ca790f2967e8564d2a7e52c7bac213f1f618532e2145595234cf71ca9c94f33d23058d4137c38c4e4bd9ee37ccf0878a093153c4c5632265b89b34c38cc145c1710da9795322e6f8cf1ee19d0bf2acb38919f67b91705f10e71817e2cd0d18e25d2f13e45cdf3f43dc3047b8b322e6f8504918fb31ccf26c16614f1bea9ab2438ab07215633c5a8bf24c8b859a460c13ec358df1664d9a66a82cd932ba5bca78bf22e5fc59c5fcb3a7a0a0ace48cc71c69f94f05ba9e58d173f44fc9e97b5842266393f2f658cb786d458d7364c2cd6f12e7e8bf1f6978b58cb8c758cc096f0574b7992418970972de638979712ce21c3586914a5f8438bf34d412012b21454c53d29ed28a09592a64f4c08b8851a5ea2b2212f2e260cb72f653c65ca79a758c9f89f9632a6366b398931cfb37d0b16f07f17e2dceb2261d67d94b08dace5ac1f125cbe85169d6316d2822825652f5bcbf94b37c13eb796123616e5f86992f236678898970f21fc5b9e92b26f8e345cc3)
(br 274
(br 252
(k 8 16 0x20472872d452b254c2fd4137c504a99a52467184c472a7a6b4ac8b08f72b2166979f605dca94bcfb22645c7bae623637c9795952c14b1be3dd7b63c97a8207bafe2265ba729199e1673f43a633cb19ca514b79411f62fd2f0a783a8a315328a53cd361c4f4a994f43c34d412dc5f9be8588694512a19e34d6f045d4127e5985197e6f93912f12e13633c69a964e4ae92614f31c5f81f64a90d2ba9f91729edd867afe9185cca58d31b44a90d564d50b9a8a4e42254b0eb1171ca9c85a88122ed295d2dc4bca5ab248c0ea394b7296564df30c3dc429450a09533dc858a0853d0b27a5058737c44c878f7354acafe2c6514b78d890d28a764c293f33a2a6514b6adec386756f2a68784b8c71fab983f4ce8f22546653d2b256c3ed4f69433d4b4bcc9)
(k 9 16 0x2d66f90f31e53c258b5a266986f97e15d131514a9b0e1a627c59d135ec8d9c61524fc728fb07b95239463a5e1a64b89fac21c6794c7821ce31eeb389f9233ed390e518531a695395745dcb398f2362fa5dd2f52c45c9793f14e59c7285749cace4fca7887aa65b8c737ccf0c8a8a1be2de4e56d50437d5329e14516722e6f9660bf2cca315609f254f29822d56b071a1a2cc638879a619e34c9b24c4fc3ed3910d2feb789f8a352c0f2698c7182aea463d629653cdd9a64bd593542dc0c717eb08c3ab69f87d8b7142a7b4a0cf37c2dacc9713546a5b112f2ce6c4fd5141532dc6a92331c584b59a61a62a4df17eb78518bf9871aa6f828a5bb2a5c4cc9bb3f461c9fb12aea1630e514a985ed451452b2d28bd90b5bc5cd4b4bc5cc35a6f94542c56d7b296d88a986c57b30a30a5656d4bcc10539be3ec7b9aa1d62ce859531631452b6d28a29a55bca5a5e7e81f422cfd2a614f694a2ada7b8a29993226d4d293f2de575870609c7575675ac16f6b48529e0b72e21ee48d0d0d633c31cc39f69f93d694694c3baa2cea5ac26489c96f16f2dc141272b796e52ceb18e2de58d0b2261632c254c9cb0e14520c4b8d31453226ad0b08312e34cc8a36b394b04b97d74c9890d1132166bd675bcbf9be0b335e5fcdf33c1fa5b4bd8890fe204df0284df59ca593134c7186f8a2941262699532e65b8930bf9615f434d4b56434d2345cc3)
)
(br 252
(k 9 20 0x1360a0a9eb389c8df56454d3d18744cd31412a6694919c625e5645bcbb95b4f446c71a7e4e40b094a9f94f4bc2ee5853f2c69e8ccab27d8b084fd3905493943cb78974bcfb09798f2a66b4fb17e8d91322e18e15931c5a8a9366979eeb983941ca2150f0da514a911a28a46cd32cc2369e8d32d54b0b78d6a72c78a51132dc31ee59be4bd410208528b52a4369592ba3953948ccf0b316a2941e49c9ad0b324c9186644b9f634d591ad24635aac8fa0b32463c9ad2b25159d1ad4c46d01b4e31be598678fa4c55d15314f69454d6f0bf13631c6792627e529232b28684c4d31312347186997e4a9aa10f27a2acc70a534a28ace97e13d07296e6ccd2a8a167166eb9315046955931cb78fb17e97861d9d2ce38c7d8bf2deb08ae9232b2254d516f25e25e5146cc5b96f31c69a822b21f69e94f43c28254ca790a5143a8514e50ea28c4f43c8a3294c713e226c78d561c0be295311aa11a10e52ace5f9be858a293d0851c5574a2a8254c514aeb0e0a2936d29731d528a04ab32a2b4a565d916f16f2a70283a885694795456c40b9a16d89fd095664aca8a2e6adb3a19e1361ee37ccf5ed4b4bc2a642cdf1c63dcd515312352c25e37d4b2de296ae8b3a9e54c3dcb3995514f086a98574427e5160d14b28aceb623c85bdb124612f6154b7941462152f0491461842ac5b8df2142cc450fa408d50fb1aa1c420845615ad1852fe2de56cd49a5296f89d112f1eea0a7a7e9921a646c284fd1c61632dea29592a61d63ed410a08a33ec75a720fd2f6394519f645c67a969784bc9e90634c1a8469ca199312134a0a7a1e4a507e913146a086514a5148115d28a6482dd452b632440b4a56421a59ca51925654b37cc3)
(br 97
(k 7 15 0xfe25c52ca316f2dc71cd29391392fca59d631c0fd5bcc742c89856ca0a7254cae94b04c4b71422cca5a5e8d83f86d226b78468b71592cc989d61412b21ad632b630eb38b5989574b7a165fcdf051485a5e25cd78d32965fcdf33c2f60d67e88d1126343f81fcfd294294810a12ce2fcb6ab20fe0cc5f96e6f8c493923633c282514a994b37c4386fa36b393134c28a4f4ad9be58caca1615328a4e4df2c211a2dd1b38d17)
(k 9 19 0xb58d66f8e643ca784b16b44cd317e1a610e0d337ce7a26b59532367181f52a469a1e2dc9f8a28bfb5e18e34d673dc31e5ad3f21e7d82dd17395390a5aee5fc14b5dc639f69f91729e3951b058ca912e1669c9ee46c89854ca912e7d830a5995226d4b4bc2f63783dd63226548514a90da388548e534c51440854cb5a8a2951726c36644d671132369790f089a8a5754f27e21ea996e1af2cc41887aa6394c737ccf0c195322637cc70359be5982ccdf14e3dc5599e1ee5a848cbb92f31c5f9170c116b2fc2ac5f9ee718294b318e6f9fa06d21a2bab58c88a7564b30b31c62d648cac8da254c10c117e33c972343dc2d6598c70da4389316d564644ac9361dd52c9cb0a6b49885acac90f2cc6b53157427c518ab17e4a9a66a85f8f711622628c22822c71ad644cb70718a55accf0f72d65b55337c33c18e7b8519be3ac3ad132a414e6f8c71d64d818237cfb2263ad451b15bcb709b2e2784acada9786f8a71366a84353f0549ad21a9f9411235cc3ec27ed99772b24f5a52057b075486a7e56cac93d6945bd815b56110f29e043a5e598a313e48c614ab1165acf716e2fc25e22cf724616f4bcb717e75829eb594622cb18c394b3026455337cfd3244fc988fb29e262574b790f29e15d2dcb39b132431e3ec8796e678a51aa1912a4bf07d1632a644d3110f59d7f05753f27a638bf624df0c397734ea281b361cb8b6a6a4c897351427e638df1a6adace1932d6b3aa605f59cb791750428a69a9e1632ee2ba9f97f2ce6385095d2ce6f8d322e9e89f9172fcfd033cdf091ace5b8bf4fd610d79671dd514c71af2ce2ce2cd453f47d8a29930adb8e5197b29e30e2fce19a529e899be0a93f429c26c879af31c6a8cf37c644c497eb1844d672623ed6f4bd0b)
)
)
)
)
(br 65
(br 263
(br 252
(k 9 21 0x2ba1a86647e96f312228a097b29654a7a16916f52ca089a0c90a94bd4b372d3b0a1992f6dc9235b416e54cd8959204a584084f10a52c790599931e47094a2244685a92a16e0b71fe7088131c4f8a52a442c9c885334166619822160cf42c214ff4bcc959c31ac28c495d1529e8714c4b7231291ada18231a61cc99fa17b3066ac3fd936a46a4a2ada564c6a7214b3fc5b9871fd1fa919b36256728433cd89891392ba3f54113927ec39231771fea5859d8728252cb485a4d88fd825a532a32ec483726c52f21ec396927e236bd9892eeda89f8ff2ee5bc5a4ca8fd825bb0a596f60cc49776a53d16f12f5ecb493f326624c397768c2963dcfd0df1d652d2f0d51fe8da9e27a064a8a5bc6d2e22a4408c34bc3547fa366242a5395b40b72b2408e12d46a88d10b18e548c1584fb0c32a613f2d2ad9590fd34a10225d6953ca98879171863ec5cd7b52d2f0b6a821be3547fa7e17129ec38e2b0aa5ac20d54fca9b1286814f694d4863b26a28d49715bcc6969714434d698d6c428c58c6fa9e0a537cc9aa64f5890618dc89b3252f3040f73252f35438c31cff0b786faa6c38ff282618d546d31)
(br 152
(k 7 13 0x16732e31a5ed452b60c69be2a4d896f1c4322b78f73564fc33c66b6242a5e13f05b8e21d63dc854bcc964c0eb4bcc924625e619820a537c4b8c71ee0f74bcc135453c2fca79972da7f97b060afa644a098616e6aa362d637c33c5f8c11aa60c7ba9e1529e8b78f754d89)
(k 9 21 0x9c91b0bda7264c8da7e5ac2b65ecb595365d2f22e2822ba4fcc2a7a386614a0ada2b254d915bc3324f56f36a6a4c295b0b795b5059122e54da706993f2dc3fc8592e1fe4bcc712f216d38979233dc8b88792f5dc28a54ca5a5e4fc7f84bd530d32eea594161452c66ab62e6204b583f55d186c08c49393fd3d0618a93f4c4b22508858e10c71862e69c96e6243d8758e30b343c4bcf722e7e8638d3354596bc05ed4137d0b1ee2169791b32619230d6b3f430c52cdf1fac48518228698cf1eef38e204b9863a861845294df4e41be38cc30f7324c10518e31867e80ede71a91fa5ecdf4e430cc118562428abe9231395056d7dc24c2828b96e16e29c6f9aa0409be604ae96e6786792f1170699429c8b7362354df30c2046785b96a3543549531c2dc348348810e237cc714a5482d45b8df3544bcc33043265ecb7a5e52c37c7b9fa28ab59921a80b53846a8e2698389fe0b734ccf12f19e618618a510a3f445045c9334c618cf21c1a63f4608b718e3fca115228cdf11332428a4bd6f12f5ec8793f42c230cf25e3542d43f497986234348d50a3294548e20b514a33c711142de5b8c321c3f4978c342c3547e8f7324590ff21627e3dc7f8698f72dea289cab254d73030470a72ac95b11b3626ac2355d2de635455f46c41867f9131ee9c8859fa35541069cc99fa46d456444e4b5a4659ace1662045a897059a3637cc486d12e574d512a2a416e4e4a994f43c1022a4b71aa6f8f734c2d43f8ab14e2466a8cf31c3acb194b07906f8712c232952408b59a7574c90ae8da25437c9793f324c114b1672963ad2f18e58c679867d8635690f719e3fc6a87196e16e6f82dd6719a3dc979fa9f85b4bb93f64c3f49fb3216d322b1b1a2c258d7b1a60fd2f6c98d35a43dcbd96d5bc2ce5dd6b34eaea8254c1ee97837cc91867e8d352d0d)
)
)
(br 274
(k 9 17 0x1aa5147b9172960df30c53cc1a6218d30a868a79f63526353105bcc919a8597b59db10b39855ec29ec3ada60829e4f4c2b76c38c298d362b78d59b359cb99fa2d23f454ca297b2b2b785a54f166434ac973694614b9a96ec8b785cc6f9676645cc98952395451c72cead8c3a96cea5e25e37c5b82554f2ba5cd872ce52c52c6f9fe1ee59c5ba46c48366564fb30e48cb383552f2ceb9a7e54c4fd3d0919a35bd41167187146918bdab23fd4b584152b78548e109f98770cd2942ce83dc91ade1ad2de58c6f96e48d873ec2cc6a4c699d2841c2388892d412a61982b3a7229e22e54cc19be38c58c574a0ade37ca79f62de54c9f94f2e6b389f96f2c253c674879732c2b68e12ce13f71c8bb127fa360ff1862ed832f60d519ee3983070a1e3ac4b89c96b3127fade6389e89f98e25c0df71c9f96e7fb5e0ff34633d6f0ff38e3ae5ed6f0514b727ed28fd1d6d798e9781a55acc4b5e34a5bca5b46362584c4b06e3a9e34660c58cc19532463fd6f14612f324c18cf1fe9f8d198353cf714b10b37614ebd8515f7282d187eb5eb78d798353d170a99131fe272b6b565acb989f8878f75cc4e4ae9916aca5b6631a33ab78d596f2c28595d1392de5758960c28248c978fb23652c638df30d7b59c6744fcec833cd597b5159d6942dd6f2963045acae94b1412ba708e33543066ec979ab2de4fca594f69443c9faf68d84fda52deb08384a918213f2965bcbd9bb7c4a108daf63fc6156d59d395dde3)
(br 241
(br 89
(k 8 18 0x1f51fc5584298210f18e5ec6fc61ae61be1fe42ac60df21672cbd9525c56f4bc216979172ce5cd6b12f22e22e878cb9be8da8a33a6247e865cd79774f57314642d5b2c22d214571437c528e56752f036a5e608d51735855917310f18e21e5bcd6ada2e6bd8d30d53855903dc7face3aa28d6d5f42a451a1e1d6b9a8a2e6ada722360c998d14658d6d32e7f91319e3ec85a5e17e4bc858fd45c25e2fc919fa59c519ee0ff16e5087f95228cdf50433c859a732e4c443d170f71f6978519a758c69cb99972ced9891a26a98638979ee46c878cf16e37c2dc2725499a0a12dccf1927f87f8fb1aa3f50b0c93ad3f)
(br 152
(k 7 14 0xe28214a96c419a468a31be0bb0c25b90b15215233c618c911ad88e216f27e5b8a921609532454b62804854bc18e9f80f75cc5193f7a4186cb9ca97a8a5759d013665c549d69799248c0eb1bea2a5e619822ba25e2d66490a34e4fc7b8d32164a8b514a6a815b27e8694214a3fca918230cdf16b3558900d9be5cc7185b82544996e639fe1812ba7f8d3a5e5bcc68cea826185b9733551b)
(br 134
(k 7 15 0xfd04fb266344bad21c63245acc10b73545b47da5e25e5a45b9be0b759c668f725e7ea7e16d0fd0e512e3fd6364dd70678df16ec990a2b658d7b07e97b64d6916734c3dcbd96d5bc19a3dcfd575412a606f9865cc9f96f2ee9781767b8a7156648bf24645c619fa34d4b)
(br 125
(k 7 16 0x7b9812c652cc90bb354678d314f2ee4e4b396e04aa5e52cc9304674152648cf0e12d42f66acdf21e5ba5e17d51459d7b2c62d642d3f3f43f5610df25e3fc67a964089f939296c4821c7face1fe33c8594b2d69f860aee1822ac5ba9eae84bcd51be33c638ff25c272878df2964fc97859ca9a1e1fca79c216e7fa3616e17b4e44b94b1d6978c72c633cc3)
(br 206
(k 8 17 0x12311b1b325c3fc898d32163dd7317b3c2272d89ab2debe8c9854ada6cd91514b08c996f1ca3a29cab207fa8ab992357433c7f8dca461feb9a7e2c21fea28b98ff12e30d391391fa5ed5d5045ec28d231a65dc7fa96182192175850cf16e38464aba1925482ec608b614b4bcc92164a88d8df18e30c4515929611b2ec6188a19a504810b7254a50429a56e41fe3ad2f0ff27e8d8fd08d8ba564c89be2fa1131ee4a95915968d732da645a50a0ace25e33d734e4a5b320b72b29c852d6737c4b88793f46c3dcfd575452843fc1fe3ac854bc3d8a28ac8a134a9c96e624514a0ad60c71c63dc8711730c759fa03fc5cd0f34acc991285452de1fea594127e8d83dca535459)
(k 9 19 0x857145cc4bcad96a644645453f45145a9822e6564f4a7227ec487e89f9a96246193960442c609170fd30cc98cf3124e497031d2f186e29892727f851446d3d37c31c8d9fe53c3fcf71930fd19a584bd96f20433c8596f272354971392de618548fd575410d319e0d321637c872265f467976152638c143c2fa6cd45302c885b8c718228c61a460d3354618ff52c16c4386f8fd10b1aa4e430c6a9fa3c8204bb384a5042ca51aa24c708c312a3c829c4aade25ca590b204b510b10b37c7b8d318e16e46c638933fc4bc5b8fd216709520e12da3f491b265ecc0844d2f2e22556f296648254469aa32437cc33043506490b1867f85143f8c145c21670a1e6980fc8d94a2ba5186192e6f8918c91fe7b852897192234cf16f2f64f4a786fa3618e46cff1ee32620433c9717b30c3f55d50413e708df1ee31cbe85299e19e37d0b1fe878c0b2222e3fd4b0f71fe31c61a462384606ccb734c638bb0f71766485bc8b9be4bcc33f433c7f8c306996e3f45190e22e2ec698f719edd8a596f2f663412e618ea08a529be9c89e843cdf0c33f5b30cf1762fa7d485986ad99112ac4845c9798648c878c91ee609421171ee42c718c33f445c678c327e3fc7b87b8ff6ec2dcad8d57453910f21618e30cff4bc3846a8c305498e334619fe38d1b16567)
)
)
)
)
)
(k 9 22 0xa98619171a62a54b28206a192a5818ad225ea0a7a0df18e43c7fb2e27ee387fa2e12e45c7fb4ead830aa0b72b685bd3948c4bcc187fae669cc386790f22e3fc2ccdf14634c6091b1aa2de65cdf9a712f21ed99faa5819e3c8cd2946a86aa96b08428951aaae89194b5641c2548c1012ac2be2ad95d15d564a14e41fe8d93f1fa16f4bca58f72b20205f704a564c9a5e3047eb321faae942b9856cb98a16656d5159d1b115d2de2babd8a2ada9c8bdac222e7e87e89fa1638445c859ef22609ea8a6190b18e9793f10b53cb712f29e2ba858f76cc1be978f73258716f25e3f46391b1ee2de46cae9fe11b3fd3f5cc1fa4bca79c21fa6ccb996142c28a6f99e1b325e7089f22ec3a1e36633c648ff52c0dc9833fd3929e5b94b0f730442c619fa91ace13f64c3fd4b1535a4b186a8c12162ce58ca59922ce5b92361c4bcb0b061ab4bcb194b5dc19e3fc97a7e254b19531a52d29e8919874e433c7fa96c4814129e5b8a32ec12aa2992978294df16eb087b95325e30aa59fa408294bb16631c31c5a99e3fc6092e0a7aa62ce919fa27e2a47fa72ae8978d312f0952dc529aa27a59cff46c46c515392826943054b0a525c4f8eb1fe2c2638cf30cfb0c98f745c6195315b2b21b361c2044bad2a78c3aa60294268813f4c929e7b830e6ab0a6a4b797b3ec8b87d9863fd4b4bc52c30a5cc7fa9697b3a32a5b42dc918ff4fcad9590d998530e48d3f53ca987e97b18730c7fa96b083553f2a6c4a1a1521d4408214b798d08529e6b4c696f5c44fc85b525a5c510d35a635b10b79932c6a982856953d89065ce55159d4bc18610d6e44d992979820b71be35a2547b992979aa0eb1533eca0a5e08d1c65b8a545c5585a8a09862a42dcbf3fc1b4d546d31)
)
)
)
(k 9 20 0x59ce117e2cc4f8b50ff156668c302acc912e678bf1d610a1c2638fb1d62d41ca384c73346182d4669c265c61a722eea59469785cd6703a8451122d4e112f29e4d8a931c758fb1c621e6982fc7f9c28b85f81ecb52843fc3888787119c42966166214698b525e52cfb33c2c628c389fe38a1c51730d1b0978cd31c698bf22e17e2cc7d8eb1a61526382ac3a98e334a13840a290e27e11c51ac65994f3dc858599233ac1f65483f85d1463a84531cc9042cc72846691730cfd0a908784b33c3a9662fc2841fa4388d0ca0570be5185d0d633c852a40be8597e64828c8908d1fe1a63a942324c337c0ea2d4b31461941c65089f0c79fe27ca9849997166978df173584a90c0a7e514784b09235bc6fada332174228750ca7e99216a1fc54821a52cff262bd9893dc1ee31cff2fc7e8988a317e8d8639f614b3fccb8439ee7195613929655a2e34c08d1361c539312136a59fe1fe24c9793d2b238d1714b1666f98660821a224c712e45cab1361e44f8a70c722e6187b89f18637c514d69590df52cd316f2465cd6d0df26c31e5589b13e1a638c893f45bca58ac9231264d8fa6085648516f304448791ad2b226d3912e52cb50f718637c21c618df14e468950e31be31d0b324d5)
)
)
)
)
)
)
)
(br 114
(br 90
(k 9 24 0x19e4b819e5898a38c4d88b9a6a5833c3527f9792c47098aa280741a9fe28252ccf17e31caf8c54e40c7146588cf1d62e4c510f14685a5e16e16746c9c93f2be31ce111b43c8984c9391c23fc254b742c16f27eb0943272708254c727e5b90f3ac504a18ff2e416e858eb2ec43ce322e1630fb4e41f64a8b31368d9fe08f4bcbf04e46d29659cff28c2ea20ca511b4c4254eb0fb2829796e3c24bd5f0b7264176a095f0d7a965bcff10e42d1730c16e29c598994bc2ce2fd5f2e629c59a7218e1752a53146ccf05dc98ace50d1734d3d09e84fc9194b1748991e4bc5999e11b33caf8bb3841224d8e3046c9ca7a564e333cb71461521ec5c8751460cf1e4b71c24e4c51f453ca08a79412dc52c9c92f26409930ea594546c264b094b0eb176a79454bc45cec8b14e4c5061d1b25ea588d82ec85b62a288058952c6056126a14b4bd39315cd08d9c625e5983ac678f2384c49393147d2346a82fc67a7e4c49a89797f514a18a19612161312dcac8bf2823fcb0986384952fa09b122384398e32dc8d8a29a90791127d85151712e43ce335446c44ce69c62cccf1f4c2b1a0654b1a822c657d0f1852be9fa1653cc709e9411663ec8d8b74bcbb0b996357c5b9232ea5f861d3d16e1770e64d4a5a1e2dcd538c0b71065fa5e75848c9a94f30a879a625e59c6998a06154b3ecbf0b930a46cc730c48ca196945cfd)
(br 145
(k 8 23 0x3ec1a60bf5fc5fcb7ace294c88aeaea6d8558a31b32b634cb305faba719aa878c3857428d9329e25cb7975314618bb17e7e87e9a638d1715b33c7fa821672de644fd0fd5ac62a6a5640bfab259c5c89542c5f8c18bcace2ee25d5f05d96e43cbdab27182ce7e97e7d9aa3153f07e99d14f28cdd8a7b268b825c5f8a51aa38cfd1663ad0f19e3fd4b0aca162fc6788d10b3ec6b4a59d614b3f4504a594618f2fcbc95f34c6c4cf15938d170bd8fe3ac618ac9462ba1f45298e7fa722de3ac2ec4883227ea162dc718b131c75a7e1d611a52cc696f30c1912c4ac9ad17286812e9fa1a5193931cff17b0e397731e36c6192ea58ff45d43)
(br 105
(k 9 18 0x2b2234c526263466a3642c42cd5052ca28e1186bea265047d86188719e6150b1692ea58c61c859671f69e88d93d31298935053ad23f54b042d9d39a4f47eab69c94357c2266d86f16e21c6190b2621a736c9a8c289aa62ce8b718161d5f5bc5845e414ebe9b63351b0c29692fa56d1b57c44cb39415ac1124c4b13ec56cc2a160cd4c48596ea79be05b92a264628b49812ba4c51b36c898eb31c57c3027ea96564a79410beabe2365f54f21a5bc14153cb795f2c46188d9432be6a92e21c28c5897ebb8a09671e30a08d55dcbe92ea78df64c52c1faa595929e5050d0af8df52c46d4f5e42c6af858cc9a9e5dc9719737c5ba86b48468c327a26c152214c519a2651b0a5b3a434d50ce8712c433a504b1314418891c62ecdf14f1c65b99e2f66943c636cbaad6a29630b757cb986691b14630e58ca29be236c9a822be5ad4f0a2b5a2dca088dabe2d60891fd5f2ce504df50d3145c2ce36d1b1be1b330e8d8fd10d2d62be988fd0599fab1b220afa62584cd1fa5757515d2de58456cfd59d410fd4d4ac83688d05b8b39310cf10ead9be1fab7b3a1faae86f9772ba1a9621fa37cae9cd2641b42cc352bada8ae96f2ea4a836c67ace1beba82cc4c9b645cfd31459cc8952a2859c46ccf15657cbb82624d9be264bba2e28c2be58cbb99e45cb715f22e5dcfd2c416f13267a3654a7a878a18318931461c42f862a9e26c970b5a3637ca088d4c437c11ece8fb08f1465a46fa864485c8a93ac19a45cdf4c4c309713121c4c45f29e26c08f50c519124c4c32ac36657cb10d6152234488852b2628cd06295218a5591e13d4e49933cef)
(br 135
(br 106
(k 8 16 0x29c2dcb305b9f638c598fd1bc4bcd99870e12be1f68d8976442baafb0a0e657d616342cc434bf0cd18e7088696e5182ce859832cc3665750b2d66389797e17e14a24cb333c14a24c791622446396e9f82ba598c742c5f8e10c72dd5910d11a21a4fcb184d0fa3344696e989350b78992cc5b94116f12e2ac4a8b32162dc8d0b71661c21f46d90b5a426a6a57f734a0aba1913fa598ba96e244bc85dc350fa2941736e5931be2eeb7b2225e36c0284b8b9ade37ca535ab488d67417c438e32ee269faa286f8979630b19b68b85faee7e9351351626795f12f2be66a9616e16b2dc4d4db2ee45cbf10b29d4f)
(br 126
(k 8 19 0x15b59c5b8e621c2b6c38c296eb185296b346a78614a50ce92f61479282489b61f61852b6b197336ce1059a160b78d6ba86d12f36d452be10b2eea2a6a0b18d62046a53d36a85826c5f8f2b58b4abe5dd4127e53c36c28c791663bc4796e1454bc2bab19c628ad994f2c41b65f93f1367098e0b9897644a083989b29e6d94a4c8518ab22e5482c4359892e62825f9b61b65590b0c997328a28ca789b36c5592e12f2dc2b659d410eca824c94b0ea6d9664fcc5)
(k 9 19 0x60cd6bc23bd6f50464559064cb999e3bd771d60cd2946298e2163ad874fc1fe3ac85a7e60d4f0be8b495f2c69e94142c708b1011c7d0b111a539c61624d88333c548678a72dc65c1527f91359c26cc71b318e5b85b8a52b6c19661622dc418a30b71365988911e6d82c44d05890a14a1e5611529e898a9e2c2a599a30a1875fcb096633c6a4b1ab61621f4ae88d5145d4a2a620b333c98a6a30a5a459d3153c36c678b352cc508687b28c514294b712e4d4629b61de26a314db16e2a430a4c5632b617ca345cbf37c12a2dc4d98e17e2dc9f94138427a694bf36c4fc31c65d6b31e45c9b0589362821f44694527e598932dcaf8e133c33c990ce97d3841c69e94b0e315c8995f132679523264fc2ac58a9603fd4b1b6ce8ceb8a6256909709a5a5a50a59832144c97550460c2e67fa9627eb391a2e64fcb39751fc5056f5745acb79631f65d4d6837cff093166678d99b62ad4b036d4b2d659cce97965c2f2fa8bbae6d9a8a0db1465dd4b2cea7afa628708c50f20b13154102dd792c44091a2ba19114a1a44699e9f877ab236c0f26289b1de2a54b1c2ce9b115f27a3bc5b8c8a625643222c53118aa0aea1415ec60d5f14138413c24cb595f2e65b99e1c26dac21c63fc4c4b727e1c63aaa58c52626785b9b62e99a8d831466b4a2a46c4e12f642c38485b220cf1fe3ad7b0628b71d62fc67b4619e3ed734fd610b195644c858df1b63ed5f085862a2e5dd63066b622156906296333c7f8bf1d69fab617b33c638638fb42c584e11a51624cab20df0992ccb1a162c46d8538859be36ccd15222e5bcb38431132ee5999e0acae65bcb1941294589890ff2a4bf4f42dc2ccb798e234588599522fc3ec758cf21637c58cb39735f4c519d385450558bb9663accf1773fc314db52d2f)
)
)
(br 125
(k 9 19 0x1de2dc6f88d94f0514a7b6e5cce694a978b1abe1a31deaf92614f2c62ccaf94a5b84585b8a32949514318927225e56449a1a9f85b96625e7598a27e57c59952708a28a50ae57c58825c54a3612e5f8b31d61d6a182cd1b0b787d1e4eb2dcc50e10a32fa58826c790fe468971526f8e33fc0c89890a2504990eba7ae6a7e1674fcb49772faaf84f5433bca50ef2dc2361ec5888329c5f8b31360894d4408778a72c4a30528bf28cab05997d21a5296e0ba4e44f48105b939504b12541675049f94321a5898a7f98e14f4bc08129498ac625e5989a92e29cdf09b16b34e1025649b53c53d6709b17e7f8a792a63853ca526457c9784bc4d8ff2fa25e50d692c43887e9324b82824c89b37cb18589fe5998a6d8c38c397552c14a3ac7e88f2ec3f90b5bc14b3f46292e296518de98704197b376a58be9595bcc3aee2fa29628d9730eb493129c2e65bc758c55144e475ab214a28c75a865b87e8eb2721835dc3398752cef4bc2cc4b8bf30e5bd6705b8fd2ec8dabe0da61caf89c9626385289a9620b71464d53d21a5482ea5bcb3a7a1623688d46c0da50d7728c52d2f1c40250a22c4a518a2a54329657446b1215d08952cb112414a9e8c2a963156116f0a9282c2a727f9861362fc558b718516e1872625b945112a784d850ca7ad24c4b757c4689909916e6150b37c21c2548916636c14a619322c41692ee2954b28a53cfd12a23652c8d2fc2fc4b88d1322ccdf028c42b0e4e4b78df2949896e9784bc4d95f1626f8e30931c659cbf0735912d6564aea1657cc74fcd5)
(br 95
(k 9 18 0x46c5dc8d3023f422e4e47e8ef2ec5b8ae88b8db4c4b195b37c63a7a11735e4c56311346d4f0e305b979384719de9f86748d18a2a47782ce45d5f2de618628b336cdf0869862cd2f1132ba434d511325e3bc6a834e8b9671526192f1664fcdf5ec5e461cb39be2f22a49a8c53fc6a94606a0df2c4c508db3a22e6f8d5234ae93d51429431e5f58502c6429a337a3c97d614db45cbb93f1c615f2ee619de7e818646a5e14a5180a5152ceafa978599b653c9f9fa75a961fe2042e45d12a3341d6978ff1132c6322979be2eeae8306979d644c7fadea286049881dee78fd17d31ebd9bea296345c514979fead8b18c78db36658cdf10d2dc7eabe2de5ac18abf96f46c429751aaac821a3f51730e6dc5b836d2f3ac7f8cd1beb19a306a8cf4351353c08d1feaf8bc9de2fa2fa6d9fa8b8c50bea5e1c67eaeea5837c979de33c7e89785f1fa33ceb1c618d33a3f58718e33cd54fd691692b657c30d3107ea5e4c4db06d8b34bcc729e4fc3544c51b2722ec3f46291b52c14659cd3ab62b62948696960c4c43155b58cdf45c6945b95f33c16723658d7b1312b65dd5f45c9f8fd38c25c63852cae985314de96911e11a98a360c55ec709460b091a4f42e8cd46cb70b32ce9c9fe27e1c25382e92e1865188693d1312346285d2a425e10a59a7a5f458c9e88f29e4fcfd0ff434a517275812e3891a1a49c9750df2c42e8a9175272ae858885152584fd19a36630c14a334c337d313bd41)
(br 160
(br 70
(k 6 13 0x52d612723f44c9863bc3fc7798a1de5d852c66a365849c92f33c19a37cc317633cd509c8c316e7f8bb042d7d314a18c33bc3f46a9c65587f8cf176294eb)
(br 65
(k 7 14 0xcd18a2545c89930c1fe37cc32942864c45999710a28c779fe38cb102e8a71664c8b38a71b332e4e464d4358c5996213638ca78ff1be52862863962669b6162214cf07e9431728b9aa0ff56c3fd3f19e0ef1745bc6d19a3553105b8a331a7f86d8fd45c114ef216a18e306da3631c8596630e38c28cff434ab)
(br 60
(k 8 16 0x635314bc2cc6299e18a0c531cb71b611636c8518628cff0434be8cd1363f4d794a176989b61b6678c345c1463144c93f31c314cf42c354294bb1fe4fc6794b38c0cd3147e8b34bc0ba264c5286354df27e19a2fa6186198a0a73347e8be93930e614c536c314bb45c36c8b99e19a2362ec9c8df1f550d1727e3f4e30bb1663347182e466a5e638548b90b9294df0c533d0b0cf0619626286d8868352940c7434be98a236af962ea830c7194323c428c713c174668d219a575393fc9707e8db4bc30c629fe33ceb)
(br 55
(k 7 14 0x19e354618ef0db19e5d8778e31b65186796f1fe30c8b0858b129c3fcb31aa314c707790b0e237c434a18ab314719fe2ec2ed17042cff28c57d1b2723f43f4eb1c60ff2cc5289b172314858859466f9862863f44d82c57d2ce629b618e37c8b9aa28a46c6f8d533c97)
(br 45
(k 7 12 0x1c6c78c513914a31c28cc53fc0d663a1626414a38cc719a0ff2c44c98a2ccdb0628c611b2c46f9c6678978a1a2e33cd50cf32e53caf8c5286163272678c71467f86789b45c25e638cf42c272355630a33fc6794b27e71852c7e943314678e33bcab)
(br 40
(k 7 14 0x668b113231413d2e46295f42c539171391be2647e9c61fa759861621be29c5990b172618588691726680da5757510a5898a7f8668538e31de588bb33c25ea18fd35433c618810c710a4e431ce11027f8b913d13f3065cd5d0c55849c9431fa7789c8cd19e2dc7e8d538cab)
(br 35
(k 7 15 0x31c3e89b12a3bc6a8cf19a528618fd1fe33c778e32c40db11e214ff1de5898a0629866f8e31d63bc514978931d6679520c519a0cb98a50cdf11e589fe24c4c87fa1636c6a9660db45cbb05898a2cc31c2a4b317327e31c5b98a7f8678990cd2050b02dc1e9022c4c719e19e4c4a592f314ef0478cf45c778ff38cab)
(k 9 20 0x5ba6231d2f14f33c21c4d8a91161722a4b713f29622c8f10a18e519fe0cd18a52c11e2dcb928c5d9b630c36ccf45c14e2cc628d9932638d78b333d0b00c6ae86d1ecc51fa14a1b49898633cef05b93f1aa5187f88b52c23c7797671825e57ca194a638ae8c731431ce31be0a338c2165187131c294294cd37c18e2fa334df2c4c53fc0cd1fe588992166f89c9c618a5da2e15f0821363150b37c538528cd18a8b8af8df38c38c3697d2ba2c652cb784d0a1962368e22ea52d610cd4e4ff0629fe3f4eb30c2643e8590e26f47189b0c337a1fe7188b936588ab16616231ca79761971fa58822eb99622641d17359cc50af94321456d391021a4cd36c1be29c97abe42c7789c9360fa0c33fc6d8ef2c4c533c19a8b8b309b2863f4df18e24c2868b9c633cd525c0a71be6d89b1460df3f4b130c38c9790b19e3bcbb0fd2cc43433cb13541aa5899a1861c66a9720a58369466d97242c0b945cdb2ec2e4c31de33c2dc719aa1fe3bce107e90a1a440962558520992be2047f8b12366391705488d9627f99e2164c40a3574368f63f4c518633cef028cb74bc638ff15b29633d1736c1393345b8d528ce308586b2943bcb10ff2be37c3fcb10992e429c1b4ff29410b50ca3254c30e3156086a2eb18df18e588b336c1724080fe4283a4e4b11390ff14a2c4619465499a10b2ac2e464cb125e7f87f9860eb26428cb136c30c498c71d64598a07d31466819a8d93957cb133c31e2e51719e6a92e19827a33cdb18e2546694a0eb3142e86394a4f499099186354b90c328a11e758529fa54825c3f57345ca78c709718e0c510a36d1b16eb99fe12f2eca587e9435ccef0fd38c2ba7f8ef1fa3553f06d27a574668fd0fd097a7a3f56950d0b2ac3d)
)
)
)
)
)
)
)
(k 6 11 0x22ca90e62641b4a330c5a4418c333cef05389b15b3151712f33cdb13f38c30c6d8c50618db46d692f60c35dc498e328cff)
)
)
)
)
)
)
)
(br 106
(br 123
(br 77
(k 8 16 0x3f43298225c67824ccf06d02f2949887b16b33cc70bb1563cc2d2589b633c9750416129653d0d4bc3d87e8a32b24e4ae94b04a89217c92ad26d8574c126a5044f88b33c028c7e94a24d0d12a419754bc4bc86ad65d86798e7d87d8a5845ca51264185c4fd5d49a96b2ecb50d38a1a2e588bb08f2ac7982c4b485a56b53cdb1e617952ca197345cc10c79f62ac4790d16d106a78b5a2e2827999e1452ba6bcd994f36c9aa626987d8ae9b333aa094b0b6892bdeb797f366a18e689908d2d2ae8fd4fd23)
(k 9 20 0x5aca993e48c55ade4fc8785da5e04f91721e2adb936e20cbb1e612330e4f8f322e6994e2ce32425d7f0c191759d0f16b4fc609c60fd2864f8b687ea465d87e95636c6997226a564b586dd671f6388514a59fa4d4c92fc2d6a08a717e45c978192a1a5e7d8db37c1be5754128a05d8db45c5e45ca5e48d4b12f1f61ec91a8235ea28c492f15d48d3f3f41711fa86a825156d0678ab5bc919790b49932f248d4b282515171894c4d307d88f1c6a9887a8a22e61c3f58552d350a517925e9f8cf1f67083047d8c92965ad6f1be0971b929c519922d52f1411a68ba86b189a8c71563846d8d303f5750c911a2448322e5d8f315632658c8791731e3ccd30254bb146648cd36ca711e1432ec518b51b62ac0d64fcc91567e836cb5ade63c3048f34cb90d31531af1a6b193143c50428ab19595a4a1afe7186999e438a294b14e2625158709563c36ca297926a4c49c886aa617e918cf286bf8282ae9af5ac3f5232869f829cc916a43d2f0a71be17259c9f8df17e1f84fcb58d338c5c8799312465f8df15c17e37ca197f2d652cc39e636da70539763cc638db4bc7314128654c5a9730528559535fcc79c629c98a1e4fc14e2c4478b916a5d8f318e978cf21db30d317628c376c693f5ac4352f2ba0a34bc798498db1e6a18198b51e6514334ae9894c4d30868cd31ab49452ce286988c9b0a4fd410fd16a06f286bc96f312b481922d60f3f4aeb0a4fd4b1532fe31d0f29c5acc792f2ba478cf06b2825a40de68cc7ad22d23f54b3cc514d190d2fe3cccf0a59fa2f24c57f2c228ab5a2e5f85f83ccbf28c20ca59761e622e25c574cf52cb594534c52c9f94508b8f35a4b59a61a65aa865b41a6869af2621a6a1a825ca9e12326459c868b396f48c989a6282262a29235b464c54ca599d48c23c8699e4c53516938513)
)
(br 113
(k 9 21 0xc944c42c33c8731e7d8898cf2a630d4b05d9f642c1f64399e1924d4c30b71822fc5051343461446cbda6256cc396d27d5f05f8c957c505695fc2d6ba96705acbfb966d46fac65ec4b96743448cb5983177113366b59872feb397557409f59cbcad65d45750b15d3842b68597f0ab5dcb18bbad6794fd085b265dcad96b5b54506757b30e644c2ad65d4b68b590b2eaa2a62085b3a468b397f575590731755dc306ae96d56c7e8ae85052310e2466d9fa3856715b57c2826955d44d3916d177067b962ee36c6792e4c5675145ac9c9a55745e49896d58cafa6a1450654e48710d44c5756354c5dc2ea304518df434aea6a193146bb9670c999d0debba4654cfd073cab13e4e48daee18f27c6db8e58c58cdf57d4b43c69cac8dbad624c5395f0a748c858bf90b2be8783356d1d714619352caea465acfd0ab38419224c8f23648d5f0669668586ace59a33f4af90b0a31853f4709a52beae8ae9a52f657d312fc25c5595f2164c4a709515d1fa2d5232be46cb71392960966690d18267aee1762d44a84b97e2365b8cf0ae8bf2be50d232d63cc858df0b316a5b8e609742c5ec3cc732fc2b260c5fa1e55824c858e65388d89733c6f86e0bf19e87891848dcd2fc42cb71cc4b6cc5dc25ccf17b10625c5395f43c43c5189542c5bac69f811a5b8ada46a095315d31a2feb685ad6d2ba36d0f16b2ba2dcd30b5aba5dcd69635a54528602ec8d0a53845b89f5fcb0a825d42dca0834d6357c91a868680fa234bb95d59c6e56343c9195b4d517)
(br 121
(k 9 22 0x28a46cd319a0cd22d4b05049898d5a48db262b22d2918c917e1351a64a8b13ec4c45f8fb46d5d19a638a999128613e19e43a822b614e33db352c2f8d588713e33c2e45f8a52822b664a96618a0a262ba18924ac3ad228a8d8d9945504052ab63ed8728c31223c4fab6304d317e1825a4a70c10d6b387d8cd33d4b53c5b46cd5d16953d7f37c0cd21aa782b86692abb94621a5dc910931fa314c1060cb38831622acc5192398a08c92cc5f8325670b3a463ec68d41314504e117716685aba0fd17e5dc792829c8b48a51732fc59c70a826698e0a18fd19a28d772cc33459cfd17742cbf25c372b3824c98aee53ca30b31c25044399a25c9f136051b0e8689718e08599a60d872fc17e85862ace7d80bf12e5ca1a31cc950421a564a313e25c59a966f85f8cd2f62ee31c31d2317e6290b0cd26ccf4fc236a795b28a0a295329e7e89fada50cc716929c42c5f8c398a2865389b37cc90c717e6cc34a2cdb325c31426cc285c8a7434df0fd31cc90599fa26ca19b6a08ac859c9ca361a54fc9c92e5f8cf0324b8a8a5656713614ea19530c51622fc8da9e6f9f62ee27e2944b8b31870e630ca797729c63cdf9870572b66697e7e827c6185993f61cdf19e146539770fd17e2acc10fa1be4698a09737cdb9a727e5dd4352d2f02952f1b653c4f8c28ad84d0a729e9a8db59c6697ea58b598f1690a70d6a793512e30cbba965ccd30bf14e25c9789b0cd146a791350431ea58bf2fe2ee60cae84c95d19d4f48d17)
(br 109
(k 9 21 0x5040c98c334c5d897504a5ade12e23650c2256928253abe0a098a4b8870b499325c9194ea7856c618a31762cc972c62ac8f09118212229c529760b32166194f25cbf45c236a78b33662365f8326b18d4b0a8d89b2ac648b48a70c72fd0b4bc5a4a796716728a4e5730b394a2dd0b0bf12f272504264a31221225d94a2969184c81b06e1461bcbf90b53c9716925e514c131429650491a1a246b39121822ec4b854ca3216a78528c158c1672fea7a4624c31c8bac65f91e05d99727cdf9171412dc54cb3c06398a2864d45272505b92b6614576031b352c870b9b262145195b2ba3ca5b4698a35049a8c39912d2a98cba96b19668781867e95f14a50c59cc545c6146c5311fa1e4ad8a790d28a50c32ea1a2eb48ae95f29e17164cb493133a2d24c54545c5751b504d314119a136136588b79630ae2ecd345d4b11b22656c2be59d5d09a4347ea8210d2b2514ae8912dcdf9255a4186b391b2d24954b2fc2ba858b495b26244d5f2ce504a59921620fd2828694a14a5b82c66243994f0b14c4a316710e4f8bf1b43f45187d17e4b858cd2a1a1a42c63690d28c3e99d06d42c9294a304c509c93560c9787e8d356c5a44b9352a64c4a285fcfd1a614a5b8bfadaa0ac60a5132979bf16e13516ec195b58db30b744cb343cdf05f8b31cc43869cc792e07e96918ec292e48cc50df3040332ce6298d37ca506f2ac12e5a4c51824f88911e131312868972ba4a80d66384f1123c8c110a18a254a31a65b8698ea96716e60cdf2fd4f06086cd43296574a7ad22ba989beaf87e8c512a50430a2fc479fa2a62cea5a1a528d98870c9b2e28ac3ac659833a5ac449faa294b5a459c18a368955149c98210d58c34c5bade63caf94f4c50f0bf182167514a195327252c1622dc30ec98b7315692962fd4f37c14564c3593137d6f04b8a31cd0f4bcfb)
(br 125
(k 9 20 0xfa29c62a1e0f22ee59ca78b1a1a4a84294a5f8c316b0852c430e28c878879060f2564c5434a283d2944bc2882fd0d28a5291a5d82be614a52ec2fd0f10b4fcfd0cca7e16b16eb69cd5142ccfd05bd3f2727eb0a21e9a96a0b72545d8a719d33c599a603195f72c9f0c393eb590b09f93e28657d830f62ce4fd6b2160a72be6999e2dc264c7112438bf0be05758727d6b2cc42ca58519692f614e649592d6296c38a096e296272504a59451543591b71d2f18519e4fcf796918eaf93616e22c0a522d4310634c4294e0679a653962264294c711223c42cbf0a190d4bc2c4d312f1a62dd8718e2862c431a7e4d833d2f2cc4c42a650d0d08694e2fc874bc29c5d92f136858e6d985acbc997514c7867a8252c18c5a49893527250cb117e19ea5abe13956428a574a315d5650b2969fac60a351409f3126294a25c9f9fa26ac68a598318256464aba0b196f29428d6927e33cc5169192574b71828680f2304c51065b84199e6384587523c448b18d321631cbf53cdf)
(k 9 17 0x1631765597b2baa095f2de2d48d8ae86395d57d0b0b5a7e4945292f15d51420c8b9b70b71066dc8b9393345a96715f093106638ae90a22c4888996a538c533d0f1690b091b50420d452fc5049c91729e2ac46c53a8a23ccf0a295d43c479672bead845caf99e4d8a19452ccd3085a7e4bc8691705b8c3216ae97151442c898c357c2baa294310b226a795931e29e50cc793926a5ed5f34c63c5f80de69a1a2ba2b6614bf4d452a2e1592e25759d19a8da962ce1311a6b6ae22622d24c45ba2e5ac61c8996b34d0d1752be22e5f889ad6ae8b88a50a30d317452a1a574975045ecaf828d415a4ba96f2b254c9a8b4a962da52cb4a8a1451975756918e5b50b3242ec51863a1610d2ce5296b45c588294989462c4b7035a1633c06b226c2ace4589f0a5ad2304678fa0a5aa663c52d2f2ec518d311333d0d15d2c62ea698a316d51458c85a9e9894e14f42c8f0a50a529612e10e86843987575630e62a6574858b753ca323610b36653d6713121aba9a61221f434a8687d29460976628334a290d26a5649c861d63226a996e16744cb18b723636ea999e16d5645285298a28a2a68696e978434b68b72ba4d56345cb343cdf05297e0b25a833a1b49abc661cafa2e06d10656c8914e879a6166086ad256d630a594116eb196616e6197e0c9a6a2dca996b2cc6189734c2d62a62c653ca995b154c494a25ca30adac653c5d97e29c56cd30a585395b63ca287b26a26a5b8979af54d6306f16ed996687864c9716e2fc2fcc722e0b191630cc931eaf8d316727253c2ba25d452725f8a743d0b37cfd)
)
)
)
)
)
(br 102
(br 134
(br 112
(k 7 15 0x50a5ea094318a0cead2294ad92f0df3cd412b20ff5048795f4fca985d8df1a65bc9fa864286f8c394f16e31d690c92d216e2ba5f9736dd3f1a60ad9772d22c634d6f72c6a55d50457d3f2a687828cdb06d9665dcd32e657c37c97a1e2ba53caf97e8b9fa326564a79430cf1c637c6dc249e69f8c358419158c498b70c716e5cc598a33fc10260cad95d43ce31be06b15cf34fca98afa8634d25)
(br 113
(k 7 13 0xa321e5ed4b26254c21e60a7a1fe36279879ac2a08a589f94b43c56c9f85a54b262ba8a09535fcdf0bf29654d2557c2c22c24950f10f57d3f2a6b689f97f2a61932ee7f860cbb97b3fd3f13f2f636cf752c29cc6abe45c3fc6f85d2c2a0a8616b504a994319752c21d672be0a527a8798e0e621c504a59e35dc504c71be798c33f421e5842a4609be50c9299227a504b092533cd3)
(k 9 17 0x17737ea593d26229650daf31e2961fd4f45c31c598504b494b174249922dc584c302886b2844bca78752e45b826c5c9921924ba820c94fc53d692fc25c4bc61b0e0c961d4f1b317e17e629432f6b3a9629671c16b3049f16e33d4f34cf305b84350c9e97d1cd14a204c78b7504af82d27e8c11a6564c352c30c608b72fd170ae96f19e294584c325c28cbd850986a5850abe0b4946508a72be30cc93fc09f16e518a98b734cc915d2be34c214b0a82564a999e16127a5995929e52cff43cdf0bf2ce6cc1b56ec41ad2156a5a9e0a093e26cf30b933c28254c9e99e6982e4d315227c5286994e6487997e6f9ee16949425c5cc284c906952cc110a1a692a8614f43cce96110a4956d02047f18ab48284a58aa31434a6b4cead2429b12c2a085c885085304314608891862dc50a2e2624f5131466985649295f5a41423f98e44c4d8a33242a64d89e9a627a52cb318e2a626cb70349421e4fa87514b33a5292514662a1e6f85a4a19be5bca78c89692e6b18ad853c619632846909761d4b169182af83f9691a91be2cc971e42e6a595619d29e27a50c3494f2856918269858c59db356caf82c45288918a2b623c43966b1897ade2d657cb19955a5410ad95d6ccb1aa62c625cb98d99631a441860aa6a58a5a9e87812f61d4b2a6504b10ea3242e6a08c91b3061ca1214daac66044f94f52c2c6a095329eb794a1431a952c928a994f29652869284324b33041250e617cb18a52ec558408552cca10552e66481a627de13e2508b3305693dcfd0a79432844d8b92ba06c5934c54f34cc38b39131fe2b650ca78b90922244a86f90ab4a8210e0d315474d5d53c4bc4bb663fd4b3ccdb)
)
)
(br 158
(br 174
(k 8 15 0xff1b632e4fcc917f734324448bb8651127e87ea36d28d99c31311824fc1a677aeecb832492aee4c57b57c2ee418bbb7612532440af654d4b0d307e8aa33cdb0e324a3dc810e299d61c36c6d4ef5cca595f2ea6482e69293978461c8b96f0ef5ccaf9fa46843c9f95f2ee7e8678df1fe3bc6da363cda56642dc798df10a2c656c3cc71aee794fd016e6fafe4286757f46c1675ed9d326b587085ac7f8c93bc855dc58c09ebfab62feb586488921e45d773f4b7b52a0811a5ecd9b3a17f4fc8b869aee7990a08d34ab58d99e61e645d773041be5b8f73261eebd83bcbf1e6bba4a13f06943c7b9930f75ed9d037681d5f3bc708db9e6ceaee7e8ce9130ef0ef4942dcc99e6bbb32b4842c7f8db494428c39922a65dcfd07e9921fa3bcdb1fea58bb93f2fe2feb59bd5a5810ef16e19d33cdf0649cd67433cceb2ab988b96f1772e687b4a39a6f4ec9c534a16f7c59d0ce9a55add35a559)
(br 234
(k 8 17 0x598428324fd0aaec9692c45a8650b30df57c8d0c20e2ad22d4850ca234235252725084689b1122d45f4ac8ff3f257c5d457d390db3f4b11c51fa114ba992508bd90b2da2b23fcdf19234c22e7e96d0ea25e43cc936cb30e313924ab69750df57c85830cdf34c7e8a092f1825ccf30ff3dc3f4b68751926dace16612f1564288d16a648890c9305431b445c4bc50c4d9ee6d8ff12513957c858d30324ff18e9f8bbad23054338c16e6486117234c4b8691690ba8acb22605692f6648325772be69a860bd98130e9f97532487a6277811e3bc5babe9f9693849503bc30eb48fd36c3f55f2ea4284d8ba8f333c650b68fd2146d0f716e3bc7509b2be33c9291a2d4c90a19de36c891641fe324df047b5e50c2362dc64a1e52cdf49443c23d5f0c1a1e5f4df16e9c833c5ba1e324c10d59263240ea304b719256cdf34c37c5a8b73f41be648cf3dc6cc6989b1fe192a1887a62778495633022be60539384a9)
(k 9 22 0x778bf11736e3dc79af61b62dd0f08789796b286d98a18c9604ef0b994b304929173dc52cf35a445c618c91fe0b7324608970c923c5a4608fa14b2f664a86778324ef22e69820d4b27246c699e6bb8192a19533bc1deb49e6988649630ad9422b66cd752de5a4a0856d8732e2dc59ac657d0f1e528250d1b087b8e8b8b495f0b19b33f4af9170c79772c657cb39fa858c90c9216794ce8c14948da1e01ec55abe7e94319285a7e7184948d2be42ccf0b69462da50d253fc14226cb1a1e0cf2b28b90b192719a60b48c750c24a69d432a67e96d36cf707b94352c8b8b3a822966d82fd1719e699e62ee4e4c389c98752c3cc92939564af8294c90c231e1c630c5b9921b6878d320421e324c11463691e17e25c698a713610a61c5b88111a6482dc4b9921925288923c591870ce9251825d47e97638c799920a9a4a64a1e3e8bb87e94b03fd834fcaf96f5a45bc9f94b74c2c45b902648af96916d5dcd350cef013664b4e564b493f2c4308bf042ca543c9f8c70c390a494619755a4a10fd042d69674675a90a31250d6bda965083fc6d9662261de518ff2b258a1e050946564b12fa6986103f4551fea086996d2863f4a10c314e3a843d390ea30c7e8878ff4948d2245a457c6d96924a2d2ac9a60b11426d85399e879820f315f2ea5a4c32844497e05a49f831284a508a1d4539fa0512845f90a0f34fcb18c334e43cc13246d37d9907197b16e42c38cff43cb995f1e917b52cbe95f15f2b64fc5f9be9c9750d9a4a50c8d86494128c504a595f27e1d4df58446c3245f824c529c6678b743cc11772c62fc43ca528230c14a8591706b2dc619e937cfd10b1921860b343c5196e5ac494c937cd30928df3fc988d322e33cf71b31a626c5b9171fe1ee3325857713619226c8f19924ade9956741923fce321628c7d0a58fd32469a862be989de384a9)
)
)
(br 146
(k 9 27 0xdf1ee3bd6916332259c18e28d0f0d695d24c39abe7f83844bc2ee4996b25e64c3988f31cbd8498fe6497628c2dc2dcbb146879de3f418e2ecbc9c27b85a57919e56cb09910ab61c2f26ec7b1773c66ccc78d3ac64791b0ff6bd5f38c5746795b17b1732f2604ef29eb49e60b715d324f325e3fc6785fabe6fa7e564a98d315b2163fc54caf93f2b637c56cd6818eacb320c79b63fd9956c9f85748533ce1070ab27b816628d9956cae95f19e1b62cc4daa66f86d9de508478ce95930250885966315cd07f8f71de37ce69423282ac4999e26c5d88f07f96626cdf1fa3dc7791a8782ba2ce71c5baa6678c143cc385647e8e31c287ab62b6af9a60bc9c711e2ee599c62dc5e4629670bcaee718a933c69a1e0d79c646d5f10f1c2ad8d7ab27f96a9c88d8a5058cb492e7f9c618e1b73bd3f2c65d4114408142638a72ee418d99772feba9de09b37cf317538d690a797f5a4db0b799d5a438d771692de9fabe6483cd692ce2d2af9a6a181a633c4b8bf0a929453c5f8b932425d5937cbb9e604090661d2f28654c35eaf9a61464fc4b8356dcaee5f8d33cc0a52b25bd975a45ec7e9910fe2fc51aee618bb89f96f37a53c2ed771772be564a7aba2056933cef03cc23cbd99250d773bc19e50d772c69f9c606fabe5ece31fa3bd0f1690cf1667983f9de2ac719ee1de50c7e8508692ba2c443cc930428c608c915d18a879661de57ca799e19e4bc3f4aea1e57c71ab618a58c7e8f499d1026652f1972c6af8ea95d53d6936d4b)
(k 9 20 0x17e42cd6b6abc97118a2d5692361b65ac675673661672e2d48b5b66ae8c886f8b78df21e6d9b75b42c45498a2956329e15d2de30cef043d5d674b69c21863cce35dc34c718665e50b8966b686ecccb5262ac659c5dcc3864cbd9bf21e5dc8bb52b3abaad8b9897ab6b4a820a35e4af8b554c1923ccdf1c620413662ae21920a7aba5c4d3156798508751175743257136c58c799c66082e69781be34d9358cd991b61c59c979af54cdb10f38c6ccf32cc3bcd38649e638cc30c31de1863bcc51c60589b68b9792ce5844bc8bb3ab888b81b68ba9ed499d2ce43d5d56c1974bd79102224c899d07b9b630c8b8f35ccb88a79b32a6674afabab481871a6be98f3cc3ccb9992102619de43c63c619c6bba9625e3bc53c6748b8a512e7b8b19be38d411a608136c718ef1921be59a961711522854b14b1e66488babe6085e4b9963324b78bca9e57c8b83bc698f31ee6488916a0a136c698b56b45914b05ccb197930264a5e2d6a797f6d4628b595f2fece8da2fe53c6b59d22e40819165d4f2feda8649b32beceae2b481a6618d396d324ef2162967984b8d338d7750c1b65ac718ab2163cd412e61e638d4b16e31c36d2f05b4810ea6da1e0e359cf294b08950443cc52941de4bc34cf35046754b18abb842caf90f37c778c38c70ef1b60df1b6ce9e55052f0d997743c61ace0fa5ac3291a25e5ab3210f59d5d56d391410a08b32fc97b6e43c2955f025c40a825289f1621525b85f9c212e20c675690b764414241b0e648f18c531ea58b1abe6f85996b0795412ac5b57325e43ce11067b8da825cc717ece8f1829c9314aaf9c21873844193e0b1a1e8596b1ee55857c5a926294b10bba8252cf338c02fdb7674329b55a402b9425f8b735edba8212f505e314116e5ccc50a352cf33bd3f)
)
)
)
(br 90
(br 113
(k 8 20 0x30e7085f95f64456d831ee9f9592a61fe57c638f750c15f3247ba96be84fca19392362dcb39871ee7d8c4ad22c2a085dc3d90b4fc7fabe0ff7d4558991770ae5d45ec70a7e52c4fd5f2862be5a4ff4941435a53f2c25b9921fe15f2967f8991eea197221e1671b4cf0cf2ac7b89516e1432bebba2e30cc14f43dc0c89f6af9433853f13f4e4a9b1a1ee5d44c94b16b19e4e48b8951866089c9c2a2821e57ccf4e4a1843c5f8c74e4a18da1ee9e8c313d2c603e85f4e4a993d43c7592333c5b94b1ee16752c989fe30cc1018e5dd3d2da92a1e64a6a2be17e03d91b3662dd5f2fd3f1a63dce118230cfd)
(k 9 25 0x3624e43e8af8aca1e9289ea8a0b32c62fc3255f4bcb38e28c92ce2fd3f3f427e05cc6d4fc629394bd61085272a2858d3f57ca797e32461814a8d8f65b84d49f8fd2fca28c516e879f60b3ab64d456cb4a3627a254a32fc6486289c94342c5984086355f2fa4f53946c314b488126a5b98e7f81774fd250a32d25053d0833f4bf0c51763f4b712f54c4f41cc428991169786d498a5e5ccc504c4fb1029792a1361612962dcaca4a1611b4baa7a9785b46296ea9a1e6481b4409590c104f4b69b558d4128653c9f86d5415f4286c99727e85bd43494a29921323846296e978ba96d27a384b9aa6639230504a794526a2b97e1252ea9e9430ae0da518c70ba92526cb7175514c90649462fc538b718e4d4c51827f85b8b784d1062e44a8990da2dca589f13d24a7f992619d600ba8a32a4b31722352f3ad3d1326482e654d632cc2a65998e04098529e97992b493f2d60638a34bc5bc20c3e84d13f24d2f2cc14b2cd2f27c2ed23324eb22e7e92517e13d0da3fca29352ccc13dc4d412f2ceb995b09357d3f2fa19343d592a653c1f457ca09521f69c8b189f8833ec5bd5f49427229c4e5b3156d69d50eb614b70b099716e7d8b0a828da7a0bea72d6a8a05b4b1aa63e8bf1fe53d2516e2e69ea6a7085f8b714f2629a98217333253c9c97d494c2852c918ba3242fa694a0a5e5656d0be8a92a69794b1f428ad68beab2469d621e2b25d47f9d69a98a07596f2c643d253844d4c13dccf04f49ca4a27a8d8a716e67828abb91326a8b9661067e83250f24626a32e53ca5a4a4f4cf0a79fa50c9189299e7b8c33acd3)
)
(br 98
(br 126
(br 117
(k 8 15 0x12e3792534e6d82a62a6a7b0e2963259736629ed39b62dc36c5f94b30c08717e648a330c49aee778a58bf02fc64b4ea594118719215c63cbf2d2504f31411e65b95353cdf16f2e20c2b26649711e6a795b0778bb16ea7aa62e2a18ce9b116f1b161c638da2fe50c6f8bb05bca294a3c8996a458d6d33ab88648c72a5410509760ef16f30d8734e25cdf16630e1526497e1ad1b428c615873bc294778bb282b88b19692fcdb0c907f2fc6d9e6a582ec21cdf1660b352ca094f2fc5c4b796e649f69785284bd871852e65f8ef3244983cc1dea2a5e6496e48d3f)
(br 109
(k 9 21 0x52d5f2163bc978a592f26c1a57d4b89bd52d4f0af86fa822ed1730c5741e81866f96352cb98a2afa21e57ca994f664869421941932ba664b397d2fed48575b328ace96d2c46c4695040fa30cb115628430ca7ad6648da2ba0a145cb3a9664c1dea59462ec6a4e18bf2e6b18c71ec50c6e4ad94f3762b6a089917456c1be59c7f12e5083f84512e649620c7a1e2825cd6751445d432a656d7516318653c31e8791715b12e649361931e5a50ceb88878d28d2b261364fa9629eb7a1a52859cb996327252ca9a1e3660f2b78bb2c6978146878ab58d17059d412c68784ba5e28a3b2186588a55051756c12f2a652d6713621cb1a1e29cc92cc21c53cc715312f2c443c639361f46192e0b11be4954f2de2b657d750694a58f22febab6a36652d9d5c437c6390f29628652cf3434a50a30b12dc4b8a098e3d82825d4978bb61d0f17e2dc2865fcb79626f966b487d85084b973434ad826c2854f45d5d2e25a54b0650d31a564cb4aba2d2b8a8a34a236af92f1de09752c8d9732c68ba86608ae853cb78bf34c50c6999325cb980fe47a9e5fca3086b72284bb45c5a4c99b32ba58c3265fd5d29eb39750a332e14664c973125754b2a628211ecc94b4e50f48c1be58c5fad23ec8d8c090f33a6a46f5a70cb9a91b364cb1baa7c421c6183914f1e4329636c434e3881cc1092e11769ca528432b02dc83c853d6710f2cf11992fa8366c9b722b648c4b815437b0e69cb390f6cc80d630d98f2175a96c46c452ac23520ef2c42cb6229eb0b7a5757d0ce8a795364cbe851a1ecbad2a586c42943c9230df087b663ca9658c1e8da0792942e8cadc8d482cc2c85d26458b62be961167302ad95d4e585)
(k 8 17 0x24617d31ea597314f2ba61d2345cb495b026c439b34bd3f21e54c3266152f0870a9a96c293f154a512f56c4b812e548a74bcb38bf031d2f6144e4a915314f0e65192e2c65f9752940d6a18c38504a294ab39ad2ea5188727c4fc5296e8585c8649521426389b0649874bc32419227c6d16e53d4159c29e5189f52d3f0c70c94fcb489b1ec2a6514a793f13f28a2a9753ec5f8b39532725d5891890c49165389f17ea594a2ccf304bc588b316e879411a64d85b82a8bf294adac68b852d870a08d356c59ace5fc56cc2a161850c090d294a1146a58d32822dd1730cdf0a5aa650c28671c64d4f4bc1b4a2aea30e14a61d4f38e1ec9fa96799170509172c430e6cc61cc952d5b2820a561c5bad26181b13cd772be30d4b28202e61757752c2c44ca9ebe86f2865acf33040e627ca994f3249734cef)
)
)
(br 134
(br 112
(k 8 14 0x1e6638eb6044bd6f0358f26f821e929412c26c47908227e3ac6392a2a86f85f87d853cf32fcdf4fcbb89f8b1156ad8318a98db29ccf07b2ec2824fcb0a1e26a504a99f61be5847997e2e6ac9d64283ed3f1d627e27eaf97d0b09b54fd4112f312879be2860519f6c395f4fd8112f0eb4fcbb14118721e37caf87f87f9be3ac79a829f8b199e428a184bd4f2a64fc215436c40554bd4f2a61462ec6fa86c4ad2ea83cc7dad21b115437c5d8eb214214f32c2a086798707d97b2d26d4c49be21e638bb4bc29e798ff21ec1a7ed28b495f21e192b3851837c852d2cea825655d)
(k 9 22 0x7fa96296a18304b49633fcc38b716329e5b49a98943ca3034ab79b714612eb1a9e59c5bd5f50c9a92531c21c10e9f9f6132304264b3099097262518bf1762cd0f36c2844c8a308318328c5995343c4c44b89f9f66493e1253243aa2a8970fb28650443c60a965bcb49b62e8154f89811725bc6756936c3782a93121c790c92ceac8b493f694a513516f50c988b48a12baa08bf1924fcb704bcb495d504ac935296296c193f20c1fc0d625ca79595a4564b3a7e7d9410db52d4306d9a729c25cac88765c47850c8794136cc758c52c326a789f28652c9714b097312b49a5294504b59a530652d3f2625182dc6da8250cba9592ccff0878a128c14625cb6a824d4a195f3622c65742be4b95d52c9aa1e6d83fd412dc2dcbf45c57c6b4b0a825649a85296952c28c2b250cbaa9657c489422fd1730cdf04fcb19353ec878326419b659d4110f22ea9887897a82598c337ccf14324a13118254c7d8b312e6d88d0c916b2a65d50f27c59ca79752b2678504cf10e234f789f45c33cc337cd308b8ff28c2824bd932ba5d4c705b8a7063a7e7dad225e27e7d898aa64d58715d5f41f69f9352fc28c37826c5b9923ec5fa7e30636656c98aceaea822d23620fe6486b1c3182ae96953c14a56d6722e7f829465d5956c5996930d4b37c25e5d5692fa2f627e97a8225e15d5049198e5d43f9b66782ba5a58714e4c46785ed4b26233d6737c63867aee29e29e246bb97b186a5a2e699e616f12e58caea460aaa09a714b2827f8694a199752c295691692dca98fb0b794b3ecbf8a5a827f9be06fa960ca5f587282584db0b09b654cba96e878564bf0bf1fea58fb4fc28237d4f141053ac21e6a097ed682c2918fb4fd592ea67833c3a9b6584ac94b12543ca18c334ceb)
)
(br 146
(k 9 19 0x14b0da17e52cd4959664664bb9594d464cb486c5832ce5a54b1832ce5fd3932af68b38df0d31de37c43caf9b6a5869cdf1e69a8b3a72296ac843d9735a0c3b767745d664c48de9ad332f2a9e0db52c1be4fd8305d52d891895d468cbfb5a296ce8baa722e648d5973439a69cd1b026749c8ac9c533abcc1210f2967587d90f15f16730d4b1fe564df14b2be3bca78779d643cd30ac9d62ece12341fe4fc858b71866f843cdf1fe30e5992336c2be5e4d4a7e2cce11e4664d496f2be33261c5e5832ce332b89a94fcac8f6875a4661cafa9e057de16cdd937a5dc0cf1de9f94f3ac5dca9a1e6f599064e115e4ba97b2eed495952cc909f8cbabe32ea783bccf5dd4b5a55d1ad0acae627291b3218138a9a971332f686787917130264c4fd8718935a564174fab32508272878d356cbb9236e46d09f96316334ca10af90f284c99c22883689a15925e758ac96734c57c64d0f37c30e5cc6d2be2ece1235d50eabea64853c648d68a94fca9a1e159306758db48dbd5b42465f9670c190f664da967312734d4aba362664d68f28d6b326a4c4abab1856cc303eecb9873ccb39be18936c284538a933ceb53c3ed5f0386538ab0fe799830eb61d4f2be0971825cccf5dcef0cf1d648c3ace387dace6da1ea5866465c778eb5754f07599ebbab2025ceb3265dc6d52c52ca94bc3bc91863caf9de36c798d30eb37d4b4e57d)
(br 174
(k 9 19 0x2a63264e4bf99e56c989be1f643ce1051a967983ecaf90f3bcb585d4c38c119e8b96721e21e7d83eda757cdf0a5a2e3bc48c3697f312a79e62b67094207fa963ec879be5ac34c3fca78fb37cf30f3272564eb23436a5e4cca9e03cdcd35243d4f08b8f37358752c1e6ad94f2f2b3b125fc0adace6f8ab6a5752d64e57d0759312b6564df0799463ad4f2d6648a09870bcb06b495916730e5a4acb3a19e36c2b26f8d31d63845ccdb2cecea361976a4ac98716f5a43fc678db46c5a4878b3a36ce96e1520a242c678c91592ce3526b4c39592d2bfb3a6f8d3169236708e21410619876745fc87b525f5672d2564f69be1872fab39a605a59d0f6ad8cf1666f93136c18780d5b19e5dcb49593856b0d30eb72c27e5e4c93ec326bb8df30e3063ad3f0c90c937c3fd3f1a6b386f8d345d9d3cc2826f817e43d9d065d7d59da911b52cac9be17d326664ac9be6d85fd0f296564eb7646b4dabda4c86f9830a136c27c5b85f8df2d659ccf16b2de6d9f60751426d9772b25bc0d26d95945c1995ad7d2e6b39a60ef2a66786f9fe1a964cb49b61172d2c9869aee3265dc8bb0e2eece8beace79a9660833c7d8f319910f30ed98c337c33cbb9875f56703acdb0eb36a70a1e45d831cd34a5f5594e545)
(br 182
(k 7 14 0x15f173246a195915b2461beaf95921e9c8326c19d537c9c94335ab180babc90f37c6482e99d34cf48b38ce9396e4de8fb16b372879734d4a08ceb5a17f286b7993193674a087590f3269ab5233a35a21e609b60cf36ebe8cea1e64d67064cbba1e3267dace9cb3234a0cf1b6234d6b4a609415c545)
(k 9 19 0x1de37c33c8b81e4831a630a56c758de1fe63c61d6330251856cd98fb2ce58c971d6d39be3683bc558651622846d034cef0d6368ff37cc106198937cc382fcdf1a68b9813cd4b16b16b3120d60ff28c79b121bd4b0df5bc6d53c5e4ce9312826c437c758f3192cc81b14c4678c116625cdf1d6878f30df29e362674a93ec1326b4249be64a6a0922645901be52dcd3266f5b36c446c759697845bcb98ac9b159c5cbb21825d45ccb3bb29888d975173366e6a09030c751b719e649e765dd93c23c2ceb521d633c21e5893104c5976a5752fe2963ad3937c2fe4e5793626086c5a927279a6a0ff1d46a45133a5d5fd1972ce1736cc608df32ee69352725e5d50eeab629f0096b0d9a36d88b3a725d41dd284d49413620df1e6a59b77855b0b3bc2b9b3a2ea3044b833d672840cf35e6f8f359da90b397729470922ec8cb9b737659c0df674709b12c436c678df3622ea361b637c708eb1f69caf2cc83bcbcb72674989410778df29e31e7f8698f32c4b3b66774262174589be3ad356c41923ecdf16b34c75852cbc86faceee8648a57659d664a91b54509a8835cca985b8b782d24596e2cd436b43699926a5f4b08a59392e24d4cf3ac3acf31760919395f4a293145c11b0b14e417d192bbae6cea8aa5846c6096f515593bc87846c619531927790f3acd30b397e52c5885893f0672d633c7f8c359c59d4b674ac81a832642cbd9fe13f504beb6630d67296296a1b3ad69d516f03fc7f182b38eb326a595f05ec759b16254b56c5e4ad97f14b69d450eb2be0d9b123ad4b2bed39430af9a952cb79437d59d1932de2fd0b2b29a81a752d9d2b2369a91146cd7137c6644bc29c8b0b796921650dad2b26f88d976ce8953848d)
)
)
)
)
)
(br 126
(br 92
(k 8 20 0x779530f62d654ca316e26c2dc4b89794561c3dca792f2b6514bf2ea7982dc4f8ba90264a1645c3dc16725e63cbf21c14a5395b16927e56cbf53cf30f345d4b053cb1a16648b116e45d5f14f0c794ea58b4837d971531667b83bd79166c3a5e1ec2f2264478a33dc932ee04ca5e5a45188f2ccf32fa0bf3cd7332410a0fa5d573324b713f16e919d61de2dc1872945fa5e45c07988d65c970b321ac3a5e59c0ae3c6235a728451a2ea5868cd9a9632422ea593d6146cca194b5a55f37cc31821753cc5d45c48694a20c29e42c7794a3687b8bf5ccbe99218614a8593f17eaf85f94f48cc709f96728a5f8ad94507793f3054b13f2860a54fcc748cf30af8ef2842be6f97e48cc338c59c408ad844ad2798b305093d286558931770bb94250c6d0ae5d4f30c10453acc33bc4f460945145182a7825cb495f2c45a4b71866f811a284b125c609de8b8c70758c13cc4987994348c558599230ef2ad173dcd3)
(br 96
(br 105
(k 7 15 0x14b60525284b4850a7a0f32848b9692241ee4949eade53ca2b320faa7ac097d7546d05dd7927a778c716e2ce7b95b2a622e59c6d96f51449426a9eae829e1a95b28abe8c08619de3dca134a0f7193068ca173112d2a7a9a838cb15c43bc499230ce8c931e5c49aa962ba9e8509ee59cf321e2dc0bf13620de313279a2e0bb93d1363591710e2c4ef30c8d)
(k 9 20 0x4d30a1cc47a5e27c614509e6599230598a513e7b879aee0a51ad2f2fc0e620d2f17e7789787d27a26aba96e11b3463cc61443c4fa1aa5869d4b4d43ccb9887ac63ad3d0b9af259cce93d514bf14f30a10f1ee5588694f0524bad23245e47d89786122ea18c290d34a3253d0ba0973eca190d10c61c918a986343c758971ac6526c5bc49875b020ccaea928d9b3a21e664b995f22e9ea6a09369cb98a590f4d47d4b4a7a2faf2b0a1630d2ad297a9e21ead8b498127aa983257322ea186e45534a5a49297352d0d2841cc7584b8fb0c98a31a44cb4a171294378b10671de1ccab0a505e4b853d0f12e8b8b75a49b01850f10e21e4b8eb34e4d9922ba0f44b91215f4f45a48ba863526054b15f1532de4f4a2a1e0a7a1e3dd632de918db8a9b12a5a6a2d2294a588716e1de43c6045d4d4310930bc84b26c4994a0732967b9321ee648da14f1a95bc2a9365ac5b8a5a2eae9421562845bcc788f091a6a24a9e94b43c23c4ba5e649663e87584885f33227c558d28dcb5a1942f2a58b9ac69293d4d43dcaf9170fb5aca7aba5083dc2f88712e648a12cc7536c1462ec1874bc6157752cb985dd4b2865bc9e9f620ceb3bc5381765087552d171e661848c9f9ee53c5f92f0b995625c28a8794f24621e53cc91f425cae9253fa61453c9195f26a2c65d49e89aa8a878d20cc514a78eb06bd5b12e5bc9b0ea514d9a1e9794211b2be499232fcdb18627e53c978bf0fb24629e5f9b679854d3d17e3dc979de6389194b07ba4661c1325f9f652d3f0c793f52cef02785149ea1e5d8878f752c870a59de39854ca598743d6336c22c3f8a130ce3)
)
(br 88
(k 9 20 0x12e39851a9e58c2943e91e29e58cbf1368784944daa607b0da5088f14e294a30a309b16335e26c552946dcaf9634fcfb1866f823c3d8c714687a4605194e25d2f0a127c50425d4b28a07b246514bb0812cc5589187514a5189358c1cc5291e1465385d8df01894a25e59c3e92311e37c851cc258a76cc29447a9e6d8bf3dc15d53cc70928a12d626d5b0294bf18625c478a752d850a338e494c3852a9e1467bad215218e5088f1369f9be79830a294928bf25c53a9e26c61818c9b0c3a9654c294ada9e5fcf304587f5a4c30b494aa19be0c711e26cf34fcbb9de1773bc879850e631c1be3dd4f0e630c970f713e57c5b90f48c53c919360b59af21e399b33dcb334c14156c6148683128252942142418b3156058cdb1c63dc852ec9f8624a527e2ccdf0418f21a4a9079a7e56c9a8db2d22687b8294f31666f88b1b4294498498ab6dc5a4830df57c8d2fc1be368790f7152435412be15f38c7b83c87108a6d86d43c1b486836d5b0d24bc53a1e26a558fa16e07d28c718a743c7531c22e674a78da4f453d5d0878b7126af9b718ebb98516715332261486a1e14263ab616711a2acf708d45cbb9666987d8df22e34c45c8d30ce1)
(br 84
(k 9 16 0x15d2c6ad8b1a7e2b64fd5f09b08317e26d0b31e57c4392f14a7d82dc5f8c88a296d37ab78b6991186b1a82102284d38c38c298734ec08972fd4b4bc1f40bc3eca58fa9786314b48d3f3ac2161f4438bf136ad84d94a87825d2f2a61261462cc4ba5e48c4f8bf93f2fceb3dc1f421d3f1362944b8a598514a6189794f11e2965d4ae8df26a53d2514f2dc1b46e5752840d65753f1452969789f91e214b3136759e61e650c61861ab614b3cc5b95f4fc4b8296a193f126979730832ea2ee2dcbf30c2deba89919752cb9aa6759de19205386a64825186469350eb0f61f4651b50b759c43d352145145285092f12f26d0f10f0de27e1eea791713f2ee87b6a16628c7183997726adbace604bf1b503cc59ace43c6b2fc1643a8652843dc9790f0b390b6dcbf5ccae9920b589f5047da5e45cc31b45143a85b84bdb73ac25e5ccb33dc284df3243dc0c90de63db72141346512f2ce5dca50a50de1b5b9504bf052b6e17759c5f9c637c2fc9f9ee878c315c3ac3245295b12f3ad410eb1be294fb15b18e8790614e2dc42cc71861865f854d0f17e27c558b717630ce357ce1)
(br 100
(br 105
(k 6 10 0x3bcaf821cef18e5583989b29e10a29c469de3dc97028cf72844d8a089b43c46a4616e7585ac439230759b65acb188769cb9ade21654c59c4d90d28c21c8f43cb3)
(br 112
(k 8 18 0x2a87b27e0552cc6f87b07a3a84d5ed0bb1be31d0d2941765987994e4688509303cc7597331ca511628c4297e27c0a5284c711e5581d4a130c28c3981844f9814bcb78b9a7e5288d2cc6d0931d61b4410396979532165295b37c5b8bf14f2ba22cf30cba5e758c705388130a978b9aa67b90602cb221ee9e9851852146f88794f14637c9b29442c14aa7a1ead834e4bc6397630ca13ac59c4f842c7998e3ac6f94a5f831c5d969294c294e28a58c3a80e2529ee42cbb17e599b60c742c30a978df294bb95b0fb17e24c5b8ab4fc59c9793f43d5f)
(br 117
(k 8 21 0xc43312f61425e4087b96f29e23c6f8970fa30a529b61ee919765083e9320d38df284db0ae4f8a300b297aea5096e03786d4bca11162ec4b8a313e1454bc9e96e012e3a902294c2a5e5097f37cc30971b910248cbb18e41827d2334e2dc978f30e65dc2464c89f21c27a5c4610ca1640da35942069ded28492a964d49e95b27ec28a286754b61436c9296f4d5b929411627c6d08213422c368a12644191a5f8ba84b97336c91824d2f26a5d49e96e35a20c919764d86d88f1a71fc5f8a58a9a8628c9f12634e54cf303cc870e6428a50a58a56f4bc84096d3aa3222958515414ab48fb28cf70c294a2045bc9931c2de4c88d10a5ba5e069cf71364285714623c5b8c73cc4f8a58a59025bd2f4fcb3)
(k 9 19 0x5d8a31f614a6145a55b1f6638528c31f65f92301d49b0e6598a529e09f2cca7b0e12e6cd6717e1421421ac1acd29816d426cb79535cc6e44d92e24aa794a28c2163594f07e28c8f12521648cbf31c48c07b1f425ca553c18e528e65088f1b30a321c529665da1e1634fc2fc5288556c4f4a094312553cbf85fade2c6c98b71632869fad20ad942a08b48a353cb3afa0c2ac65389f11e2ec56cc30c32fd5f07b12e29436a2fca532e29c5bac616e25d5343c06310e5389f4fc12f64cb194e0419630e642d9327e538c28db28455294fb37c13e0f65d8974bca9810a61455163097a96c2ae637c4b81d9b904bd6334e25c49a96c28c9ae65394a0550732c6b98a329412e294a11f414e4b902b48c2850a8252ca1a4614a25c8f00e64087b13e429420e21ed2147329421ca99430732e22bac292306eb194625cb336c5f9ee29e2fc4bca78bf31c1692145297e09714ab498529c50c9b16e0bd94261d692ce23c5f98530cdf3cc3dc30a508c31431865394a56c14e4d874ca116950c3989b17ea792e2a630c1f65d8c70c743c7d4495715a4a51530d989b18623d4b0d39f65e54f14b2be9e94ac287987318e2fc970c312e36c69c6197e1b61ecbb56c0a52fc478b7136798a72be9f9be5dcef)
)
)
)
(k 9 20 0x6d88681c6a9ace3dc6dd2f1392c616f4354119d514a79b68794a0539b622ca123613914e879c6af8830e302954157ca110621a6e475856d4f0e609c9451cca108121a61441a9e52a1e29cdb2ec3ac214529b61360a99451cc5194a1ec1f42a8a294f294bb36d0f2dc6e42165288331cb308794a29c2f8434a50db13f26a1b63dca5284418a743c1b687abe639563ec4d41ec504a2ad225e759b61c6af843cb094f614ea897a1a4d41e6a793927a514272c293556c5a4c49be2825cceb36c56cb493d2824d453c75a1a41859cc09b638c7d8df57ca507b0fb07927a5bcc098e13d604a3059b121e4df294448da1341763acdb26a09a8fb21a9e8498c20ce1e9761e4a5194bf1770ce1ee7595b0da22e2dc6388b96737cb310d2ee2ec5f86d1d6429a60df18e4bc6d097b6e34ca31f66184087984995b34c428eb0df2be5297e2ac15f294bf2ec34c8b9864687b9b91d608d3c6b38491ad36c6d43dd9d21a4f4a50498df73cb38e357cbf0c894a1f414637c6d1062b66d97e0bf36cb743c56c4687506f82b1d4b31d669845c598eb25e3a95f30c91)
)
)
)
)
)
(br 134
(br 100
(k 9 18 0x878a59252860fe5b8d627c39a878832ec25c304a5a1e5742c644cac99e30d7b18710f2ba4f889972ad80d67dbc29f83a9255a4df12509299e3044b9be69850cff13227c2263fd7b2d26f815d6b34cf703706fa86b497b09912e5c83dd692ee59cd33cc1e6b099d04fcdf1e62a95d494e114325e43c9a8a3063a462ac4f8b70c116e25c25c5b94128cff16b26a2ba2bea59530bba969aa4a28d0f38c14b3fc9a9820b486d18e6089917312e51a866d9ee06b3fc5a4c39413dc4d4db17279813d38cc116e87827ca7843cd988736d6b2c26085754f3ccf734c57cb783996f2ba34c711b13aa574ada4a7092a2a6352b083969f8a3132dd95350c3fd251ed097abe61c2de7db021f69f98e2be4d40de609616050f1315ec3ea28c712b23056937c0aea18992c21690aaa19352f66f9ee11318143cb497b37c5ecf733c18e5ec6d00f7284718b937ca9a8636ad279858ded16f14357cc38af94338a5858131c146714b0b0287852d2519d2de29e29c831b554c31d2550d6936c0aa21e4fd25055605ed2d270852d2504b8c71769f94b50c15b2c64c50f2d2af8da95f186bd935163296296bd96950cdf037d3f50c979ee16321e5a4df24a678146a58b95ec63836ad22d2679e62c2304928b994b30624a57d6950c43d3536c0afa4a3cc6f8aa9f969385d503ed4326a6083fc5fcf750ce31e60b794b15457cbdac26f8296b09be718718db17b584f30e317336c144a32647919d38409f98e3cc7196950c38c2fcdf57c9a81ac893d694a5)
(br 92
(k 6 10 0x48d4f27a294bf0c09ee3fc31c8ba461d65f9b62f629475892ad229e52caf97e6f83ad6907b8eb22e50833254be8b494b0b49be45cf32461e624c559ee1ee7595f234d3)
(br 88
(k 7 15 0x8d0ff18645c52c698918798c352c4fd5f5ec5ac8ba1e469c60f327a71afa09f95f2ba4697d38c7b99e31c1892dea794b0f707152db9194db0c709518e30c3e91e2ec14f27e504cf16336c71976428d30851a64fca312f28234c3fd3f2dc31c9fa863cc34c78525574e1)
(br 96
(k 9 21 0x7d90f3dd3f26a54c3cd3d13d5d412327a5b82dcb38ff235614fc2ce60c9ea7eaf89fab64c443d5326a0a32d25d4b19fe45c7ba8615d26a14e2ac4ba8657c25d612ea7f850caf9611acba986a59c60bb9425a47b8cf16e30ce331c0eb50c9a9692f6798bd96914a3acc30cf0a11d64c8bd89f1d6468af94f1ee2f67994a1e65b82354329e294a59fe7d853cff2a609b2be2c6a9a7a67a1e0a7ad21d653d4b3ccbf37c16b25e52cbaa1e5089e94b28622429e5b97eb483ea7850f28499173050cf718e4d8b753cc395f0a1a9eb18b1a7a1635a5530df0ada5e5845ba7a0a153d3516954d0f0b702e8df0fe5084d8caa187b96354c9e85098e06fa9eb19732a687ade1e63ac4d91721e918a19c60b1a6a2dd4f2fc27c619730b49250eb25eb7942f68508650df1fe4bcb0aded28a18eb2d242a965282d21854307b28c4f9ee31caf8b716916e54ca793543c3dc4d50f52c43c63a4613527a528152fc1e87f94b22e2864d41287b4d293ea584385d8e22eb720a316e7d8a9a1eb58294c71ee61c8794b14b1a943d531d62294221e2fc45c58c879355aca12649536c52c2c65d50f28437c33cf31d6b482b654d3d29e6f8e302fcb38cf1745dd3d13520ca112e1d6548369367987995616721e9e8bf2dc11752cb49be6185853d2ce52d5f23414b14b27c5fa2e07bad23ac8d08aa79e61260cc5d8a316e2ce43ca793e6d8c3254d3)
(k 8 14 0x7121e30cdf1a650d8907f92f27eb09520548df2fc5d95f4fca18d34942825a4ae97e22e5acc33cc2ba58cb9a824d4a189286f94322e5b9a64fc504d994f22e5dc9289b09a941284ae93f2dccf0b08df12f58c675690df152aea8256432215c43d591022dc1e6378b712f204a96dcafa7e2de9a97e42843ca093f15627e5dcce9693123aca131c4fc638d31d62e65740c6aea7e1e6759525f8639171a63acc325425e504c494324a508ab2c604282a88790a508b34bcbb11e27e7582a65b8b327e58cfb14143cdf043d2f4fc6d95929e9299e2be37ca081e6db9732d257d3f12f2c2a093521429e9f9630df57caca4a5f858c9fa1e0ce8aa284b98ab1c54131ca5)
)
)
)
)
(k 8 15 0x3cacc8a926a017e549d61861f4ef33c1de679c63321f4af8b395f4d4db52c2ce6f8eb1dea7afa1525ecaf9e91ed6146053506d97b2be368b72860da1f4955a436c5b9352843bc6f9869e8634ac85c56931a778f733c618678ff16e758718369fe2fc619be4684e4a1a6a29e3ec6db3233257ca18cc94f09f9526649c97ec691a087b0a368b3a9e234af95b5f40da54d850ff4d4afa7a708a594f06da9657d3d31a5c8b894b0bb8593ac878d19591910ba42906cc8a58b9841a9661c6d9d65ec25c778adb0e372bbad213f61cbd8830cf2a620d4b1b65a5bd0d396f0ef33cca8779671bedc88783bd0f1d6d9bdacc8758758ef5dc43c5dcadabed48b7977665355d53d05497b3fa0ef644b386453d372afa6a584ad9595d4468555f4c9)
)
)
)
)
)
)
)
)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1.result
