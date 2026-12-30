import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Bitmask propagation refutation for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1`. -/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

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
    ClosedState 279 (0x30001104000000000000000000000000000000, 0x49400e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30801100000000000000000000000000000000, 0x49400e04000000000000000000000000000000) :=
⟨(br 155
(br 154
(br 158
(k 8 19 0x2ee92abe24aad86785b86fabe66ceb1ee1a233c3944eab685aae3243620ba5caae324a39e60a11e63247245acd3b3a216d982dcb3b3a1fcd99c63dc6f85c9e6678b999b2a675aae51cbbb022b62a6c08ad981494bf86795355c64856c758cf2e43acbe9927985dcd33f54b0b115f3ac57dad2ee54c302928df30c7e95b58c7686799f0bd0cf2be19eb9b327555716f0cf37c79b1a0ef1e6b995f684ad813b494ab99b6456f31654caf98d3ac1e6ce82f4cf49433d73077ad6b79a11d6c0867c68986324c1aee18b1ee28471a4a44cec98d58d59)
(br 190
(k 6 12 0xc68bf8858df33e3ac344649ee56ca5aae326604b58684d4aceab9e6d88648bd1126847981362b4b130c7993a6959d0cf91a59cb187d31657c48c858f31ee4e851b4a32525)
(br 126
(k 0 0 0x0)
(br 192
(k 7 21 0x4289d2c45e8314deaae6495f28e6959d06f8c313a788bd6345bc19e31cb1494b58f303bc2b4c31be3dd6b34e57c79874ce510b6ccbf885b7ec999e1e22b5a1015a678b7395911923c442cd30ad1927b8f348c2c4788c93ac2162145095a314648faab879842df53222be919a155cd6bba58c1bece8f327419e294ef1ca0991aceb0ef1d6325572fe3c4bd03c4da9623945e9e119d35e2941c63dd23326568df645570f158cc28f363559)
(k 9 20 0xc733c92a8eb396b1bd39a6c492a9e226af86440e31beb38f2b221927b91a1923264ed911b418a644e686d64c6f95aea8798d52759d011a51b223dd9d6f476aae06f9e63959d2fe17a3b43944e9a517a5281e6cc9c9674e692556c734d6aee638639231e637c31d7f1fc02ddd9234528c9674d6a4a758324789c138a3ac2bebf9737b429435e858c32b4789ca186234508f127466c336df8bd3221aa78b260cf2b448d9332a3c57331e1e2c5baa0ec95a3c43c99e3ace6b92ce819354cd312e354f318638c6f82e26496e37c4e8bd3aced55d590799571531e675ae60c33cd5b15b60cbf834a7599e344cc8c907d38c6aaee2ee0ebab6ce8ed03259d28c7699e33a759e61aa1be0a31722b48d33cf306759118a324f330d575c54b1a51572fe769ad58c48c3dd252c61aa10b33c918eb09db3a51b2207897a33a5199e3ac919ee15e19e42c919e2b3aae05699e31cd51a219e3dc9d844ccf37c33c919e6bf83559d1cb1e6c58c89cb1863cd232eeb586f96f31657cb386cd0b5fca9837ce49b50776456b12e1a63cd6f0f15c59303cda3326b78c8ace04c8893545699eb8b4219d394788d30d512e3c4e30699aa38cf70b73cd231710e517ace98b3ad57048c7bb9a7645087bb16bf96b58d596342263dcd524a19137c6454b14b5ec3c5bd07baae1e6a5b32296d2b3a2b40c512a36a9660c6f4468b9132c886754b694b19da09db9ad79631230cf1d648cf155cd2b1ac48c883b5633163154f0648d53b4674ad17aa585dd9919958c3ccb5b4a2d6c6ab25ed85)
)
)
)
)
(br 158
(br 179
(k 8 21 0x3261da4e4cf55c6f8c99695bc15b33cb50c794725cd10b70be9da55ca596a33a5dcc909f14e225691a2e085a45a821c5396a3245caae678689bed99a64fc2ae4fcc70b91626f8142b496e31c5a9a6324fd1b306fd9f564c49772be63867cc73cc7e8b704ec2fb1e64c25c8f34cbf81bd693cc1023344b9a618b34c4093b2a65189d9c61920b5146334a114ecc83357d3265d4811a27984b8668b91922f4be9a6345251e267822c5f4fa87b1927accd9463cccf16e978719930d097519ed7879a5ee385a5751ba12e2a5a130c1a164cad8dd27c47b3e1467898eab8638b71fa5d82ee334679c6798fd2be9fa162bc18628c28e56d7b18957cba8fd5a42b62a45b986b79be1fa7990b45c31e0aba7658c8d13e928df34c5786999238cf7)
(br 197
(k 9 20 0x1932c630cd3564a98af93955c1ca28cbdac65bd2f054abe072cbb9972dd6f564b19573362eaa9a4a05a8bd33caf814a0f4b533c728dd2dc08b2d45e96e76ab22a6c482dd535d5390bdaea3021953125baea5bd570b199e0dd5bcab9862de64ab251c1a2baaa61135bcbf97d312af8ac94128e57caf4bc51cba9693f4eb0bf8ab9690cf1ba729863455f0509ba3345c87299e698d68c997b33cb71522fa564a395317d57c1525c88f30c1426196e374eb1572ea272ac9da4fcdf05caae2d4a38ac8b48a304c8ae3125d43f9022965a48f1932ae4f96a1592a64089f29c29c4d9922e4cf34c37c2ee33cd319734a75ade0d15a43224e58933c366408953ad5728251c64c7597731a6045ad892eaa996e0479d65b8df3f4f305cccf4e4cf85e8c91932dc2d25ad8f37420c23cc33262fe1b75acb4b265185ad592ea5a42dc9d96b2f46f4e5969366c785bb5e6999eab9410bd3ea55cbb8be96917667abe0519b355ccf17661d531934fc7d41572ea408b92a6679a64bccf9e685817f30c689835a4a38b4ab25d45f54b2a66f90b16929679a2e2b22ec668d11a65a4146ab9470cd16f2d65e85e9725d40a32f48d13e9286685d1322e4df34c16314697aae5a57b33cf7)
(br 206
(br 71
(k 8 18 0x1932160e69a174cc919a79830cef1a63dc3ac5dc4f9a679ade5fc3cc588e52fe6f92f1771e62dc6f8f73d23f22042eee09866356f5ac2167899f0bb9de34cc6ade5fc75a72030c971ca698cd2263dc624df5a411625cc31933464eca306197a4e45ac168c91ca859a6272294f71be6782dc69a76302564baa5e16e7689d95225e729d6ab81de42d390588cd3bc759e637d594fca086784e5770e655c6786397625e4e4eb30c1393acc36cc2f655d3912e3ac7e9a61623acdf067ad255d0b0d99be24d1701ca588cd5a4d09571d66f85bceb4bd131594fd5f0d33f267c34c17725c669a6798df1621fa728bd5a437c698cf226afa8e0618a33a677aee34c156779891d6798648b11ca7e8c09b335a624df0cf55d4b)
(br 62
(k 8 16 0xcf37c798fd0fd3247686499a19e2fa3b4c69753346490207ead2648810a31e64489113227410a928991e63f4a51642be42c7e9562bc2ea758ed1de38cc91b455ccc8f10798da7a4c91da0648b75a476bd26692a0cd42c7687197d3245bca59575d4a910b1572b645c2ec6a4ac946678ac92f12a788928b71c11126798e2ac16926ccd324ef1da2ae2ae324b715b28c2dcc73acbd09cab25a43246f9fa275ad0ab040a166389c92f18e5b87e97637c668a90892f414e44cbd3c4e5)
(br 44
(k 8 25 0x1e22ec5b8af1522645284c8b72825e8518991020c09755ec468bb14a2f4eb3245582725197a2ecf11da112244c7186274548494ad86d14644c7597a2a4d303d9831fa11a25ca33bc898f70b73cc1867789715e44c7b9a63b4cd0cd37c122b487915924a44c6f9e20df5acd33949b05b9763b4578bd1562824c85e9522948304c8f12825e87b8b70ef3d22d2bd8f73acc91592ea5a4114e28816645e8ac864ad2f48f11da668548cd3949504a97d1992d2564bea4a14a28cf332411a204ab0c92ec5799a17555cbe9472965487738c3ac2ae3f5d32f63cc898f71693ac850eb1b434c1e8852ea4a8e30fd0c0a4a5a47e9131e63dcd33342d65f4a391a6f82ea369fa2144a8f31c65281753ac8512a1b4668e32fa648692a4334a08a9312157664a0aea768929e20a333c504ba8c92dc638c313910b2dc272324a599e67ca334c668ac9393c44bced2f4a1)
(br 35
(k 9 18 0x1991ca2a40da2fa519ca3b45e95619e378790798b71466683acc316e2ecdf234204549e217a69842c3c4589d63b47999e19a2644e9ad1526f81e263a1644c759ca34c2f4529921223244e4bd0441b434c789ca6b45a46992f14a5e83a4d85e837d690df5bc9cab21bea58d98f317a64c69aae09733467abe4185a4ad959494518f30324b71862bc5485197a1b31e63f5692b2f49de3dccd0a097a1462dcc91772a4d30c32263ac698cd394951692720b75a4618a91d62955728e1475a54b0c919a3955938c37c798528eb27eab9410e51bea383950b1a6ac88b90b57ca70368fd5a4ad85d48118e10a0f4950da758698f30da234cf1c61fa57c44c798951ee6999a2fa5aca39be24a7885d8b73b431c4a8f31c6528758bb18631c6681fa52b326b4810b7254b1057ceb2fa45c7b8e327e6481be759775d4c49da5481692b25199e29c5d46496e55c2be4998e30ceb19a0a32ea5accf18e27c42cb734c55ced2f4a1)
(br 26
(k 7 15 0x1e6678df18e334b11322dc4e85f48d1753b4a914a18e30c3d8ab1a65e86f82deb9afa4fc2f4c4ad22d2baaae5043cc6fa8e1da1fa758df22eaf8694af8bd6449f85ea723dd5929c32657c7597555c9f96928251ca587bab271838c6f8d32146398d1da1ee668cc91718e18e2348b8fd25e648648ab3b46d17d2ea2ea6490208519a1b4c905baea7695205199e2dc618c73ac858cd0324a594644ccf18e21657c8996e698ed2f4a1)
(br 17
(k 8 20 0x468b1122294d68c90ad95928cb592f16e5e8214de89f0ba294c90a52a4368699ca388768d309f3241d26c1572165ed692d627e4bceb2be564294ea9955d4c910b3c4324ed17a15f3245e9a622e3cc9f8468610d23c45ead2668858c31a6334e5254208728cd1862ac78878a1634c7b8f30564d342c768699e645c7b92a4487b8f30ba95f2dc3686192f16e578f73ac3cccf15f38c4e47e95f09299e3cc4b9131ee6999a2fa5aca39be10a494f10b7176768428951e638ca50449be3cc332529f52042be5b8799c64a96217d3246f8ba9da54816e7599e52cad8f721606d2ea6790b192335250c919a3b52f2f4a1)
(k 9 22 0x36b321e23245892f16e5e8408791863c4699ca1692f464b5a0be99a408468da0a3174669ca2444c8ed13a1a63c43348d1da5487294a11a30c558d31325e91206d664244789ca6b430c9c8d325e294bd0742a46383bccf16e3c4e51a63b4214de89f0ba29434ca9324710728bd16e37d690df5bc9c8618a32163cc69aae5042ac758df0bd34d5f0d31525d5470fd1be55ccd98352c830821fa37c798ca8758a55f43ad7517d0d31e6c79895a55727e5043cd47072a1619269ab20cf34c768679d645c6fabe0ed1e6368a51622a434ce51c4a70102b598933c758664af99ebaaae4fc334588e55a437d410728c318e588c919aac9470368e55a54b38c282638798d685d3aa1b5692b20eb664caaea6489790b3c41e6649da2f416e468ab192204548bd0494c95a4acbd23c42dced3342dc768810f30eb2dc519922643ac3acb71325e8c09526985a4ab8f142c294c31a6334e5254214564ba9020bb8a333c618733cc898f70564baa5e579d636805d2141e96e3dceb254146858d32be7189c8fd2be095494408e31ee3f4204f334ccd15f2fa5aca39be1762dced08524a7885d4fd10a254798e3294214214a50f333403d1fa52b326b4fa90208507a5b87e8c91863cce31e24a96218625e55c6997519a38cbe99206f9d65dd753b4a910b0564b4946678af85d2ea324b718e146619d63341ee5ac8999e0f72726794619e3025a50b2dcd31da5e9421523c42945499214a37cb119a16e4e4bd15903ccc91e2664369de668504759921b4548bd34c2dc618eb1a6334e525416245c798a91da1da6692e3c4698c3092ad22ea799592d6649c606fabe42cc694a34c324cd1da2ea409d50c91e93ba6547699a4a82544090a3b5ad0811da368cc9812fa54833c33cd3296564a306246d33c9909c8aa1a4ac96e294bd28411)
)
)
)
)
)
)
(br 215
(br 71
(k 8 18 0x6f8eb22617734c75a720b713234c336759770cf64d251772be9c97f5bc2def3ad6ac8175366cb96f30c4bd13189186699d642c1d637cc30ac877abed98ed34ccf55c1572fe7587591310b1beab99eba8759875dd53019e3c55f093142548af8e52dc5d4c34bc2a4bd8cf4942ea5bcbf9572f6604cf4e4604fd3ac2be54cbb8ba9814e47e9d66981a24191357c6993b1862acdf0d3282564f758c0fd54d05aea5bcb1a960b730c699130ac8d3312929d645c7b8759e60d325c528eb1ca7e8c08ab8d305baee55ceb0c9aae858f749444c2c4c492530c699be0bbb2264d4b3cc3342967990b34c6f8e53f5b30cd16f2c652c7ba4a18634ca596337c0d33bd4b2de2966f9e655830d5731e5dca391761d690499de3ac7b8df0b797f1d637d593cd3f)
(br 53
(k 9 19 0x668cf1be3cc1e63f4b516e2647687e8b72c42d47695237c5d8368e51526685d4b4a4a18e2c4558b73ccc938c19e265390b199e978644eb19a7e8588ed19e6f8b79753cc3946f8a90a91fa648e24d85a8495693021dd495753245d4ed17a0da1fab499a19a7292a1572b26f8758f72c6978759632d234cba93f22e42cfd0b7aae264ac9533cc2b2798dd3122f4baa721591a625e6793f3ac4f8cd1be42c788f74942d655d6932a63435a57dc16246dcab8fa98d1b44a9ad1e2c08a90c49255a4b1afa24a3b478aea388ba8bd8d338a3f4b49892ea368324c71762bc8b8f71e23b43f4cd18634c951392f42eeba9892724fca90950bd8fd3245a8cf0c92bceb162334788df0afad2858f74959128451c3f45dd990fd33250aea504c482ae5b9252f472afad4833c668559e61e66fb320e6728bd1061ca4a82b24c9a630c758c70af16942c589fa07124a618cf37c33c16a2ac4bb32254d319a3b44f8df3cc3123f4549be42d172855b)
(br 44
(br 80
(k 9 22 0x1d64e434cfd0712dc18633ceb37c19a618ab45c4fc9ca163125d44e55916f51c5d5533cc24c69834ccf13c3c8978cf3dc8b89ca161a62e4669e61a60eb4bc7999e1e6668df20c2313903896e3f4eb1be19e7b86fa2e3cc2f22615f3ac624d69be5ac9c8638df2ae798799fa7185a4ba9922d49b08b8c337c9c8fd1e60cf3ac698b79e63dc859360cf3ac618cd1a62de798f72161181be758cf2d24da26fb852ca99593ac7b90b4941ba858fd17b2ae3dc798df27c33c6487699a4d8858df1e61e67e8b738c5ec7b90b15912e3dc9f1dc2f62bcaf9752dc664fd1a125e7998e2d28b8e28da192334ac8ccafa624810e2ab2204bebd22be1fa2724bc7e9d63dcdd0dd3342dcf49ad0f319a7e93938c950c92ea624be9520eb19e5b8c324a5eafe0fd10b33c13cd31861fa6488b8c4a5e1927e9393745f4ac8ed33599042cc48713ccc722e4a8325812fa548bd56c5f4b4830cc4aea634acb9e186625811391e63f59b02a88d0d318e7e9896646249c88d1fad689c97d312548264c4aae4e4bd0d41a62bceb16a1a6678bd1e23346f8679573662ad0b1ee92b2e302684e29692ea1925f4ba9521b4408bd1e90a92162f461b026b43cc7eb360dd11a3f5ad1753425485b9390ba19cbd0d5978242d66255728e07137c798db9fab483346e8bd4e55915f2b258c97afa2d658c788798fd5a44e55912f5f41696249c93689bee15916e758f12163dc6fa4a05bac66b4e293f564ab87ed815bcbd98d2d657ca09891cf41a1b4d29ad3aa2f5690858f338a625572f65a57d65dc1)
(k 8 17 0x3f46f8b71da759172163025f4f306d18e3244c8f144c08d2dc6f8f334431c31cab176648c08791e25f4a93bc3249503f8cf2d4548bb1927185d5532c625e3f4679263025f4f30789be4e479a260eb2d233c932c6326634c198954c624b496b2ae4e5131e6f28668fd1923cce37dc3cc1592fa7799242c54cf338c4aa4a15654c498f309796e37c5d4f33443349505b8f334431c8b9ca0df1e66899e2ea3f4c910b1da3cc951c43cc4aa4acb86647e89f324558af0cc9925a8bb19e37c5d4be99a1be1b15f4ba9e6688294668b533ce51252f4324be86484d99e37c66b3205a9c6679ca2f5e556c1d637c769170ed192898ac9e6cc8564af96938c758ed1bed682ad0b13925e2d4cf19a7284c8cf2f45ec859531fa3cc890b4975302648ba9da2f438ccd1ca4a833c559be34a624f334416a3025f4ac99237c6696966438c768eb2d237dad05a85533c669ca1323dcbd0678f111a2acdf1893ccd17957f)
)
(br 35
(k 8 17 0x2eccd1d63946f867aa63cc16e2ec428af3244e4cf0eb1622dcdf0a99be8b90b1ee19e2dcd69e64d816eccaea3ccc0842cc18f33bccd1ca4a8624d8aae51cb181de5ba723dc7595708999e6f8bb9e6ba8634cc97f2ee9cab20ab1893be58ccf37d6934419a3cc5a91707996a2c4cf192cc8678cd394294588c91752a59138c4bcaf8dd1a60c3216798b725e6787998e45c33c699ee2ea1b430ca937c38a368be9022a47105a4ac99233c5e9d62d2858f71be92842cc49751753124957d092afa564811751b59907998e45c950ed18645ca91170f65eab62c637aad8cc9471022f4c4aea504175664c48bd55cb1afa7dda90618c90c72d46d0d31be1d6769522725e82dc7e8d315e16e679d6334788df2163dd2564417b30ccfaea31ac490b2724947982c4648fd19aba9592045a43352538a1be3f5751b457c25e3f4eb1ee6e8cd25417d324769d645c7b95206397544cb7186494bd5fca1)
(br 26
(k 8 18 0x7589315633c79833cb50812dc558df1321562dc6f9622fa548bb0a91ca668be9812ea3ccc90c90f3152334588c966414a638cd3955b0fd06396a324811ad1b424a37ccf132334e50eb27e54afe7183bd2f27237c624d08558c91572d5750b7564f33444946385e8a90fd57cb7030ccf12e1dc669a62dcf30f30cd1b4549be0b49fa4bc6998e3cc66834ca984c986ab8beaf667a1608d16e3f4549be42d170eb17634c13237cd333cf70f3018e6787f2d4669e6698bd1522dc0bd9a6ab99e858f722e37c830eb18e0d31d65baae0da31c549be05eab254ccf4e479a261a64e4859891e61e64e47e9020c337c798fd1b45d46f95b2723f4a938ca1)
(k 9 20 0x3246685d4ad8ba99e2c4e31da2ea648be9993348108119a2ea648da08b96a3b4494c938c45cdf08d2ea3b4be99a5481fa1e4a51e22ad0b12f1be05b92e2e8a52d4cf19a7284e4cf19a3244c97a1be3346781b4cd24c2c4f30a98ef2ae859131da37c7b8eb0758e51be8999e3cc9b2242d424ab498112f1e62dd753245d4549da2f45a4cc8f71c63f47983cc97272f499a19a7292a33e5dca38b70ccb12226d8aae58c52cab85bcbf9e637d9f17b19a2f4beaee16eb1aea06f9132dc5dcf34e414a9c90aac82ac5649d95f2c6679beb49a21861322d27e9a60b731c6792f374126644fd272758df0931a6126679ee2968b8ac94b2a67982f4d28fd5d4a398909797abeb520d326442cfd1be2968b85d45d4b48dacc869917254f356c1522dcdf25e0d333d391e6898858979d630c638b71e633476830230ccf0fe27cf32ae3f4578f716e6985c8a90926f90608d0ed186368769892a4df06058910267a7218e52c6f9e60b75a431cf33f43cc7e88116e0429526f9391e63f41d20ce3199147604c6989282079b822d46d12ab48c4afa19969c78aea32a32ac098d38a504c4871481152be96965c58c66575102504332abafad48604be876aea6f4b486d66431c5785f25454ab63888b8b72723f4192d09e60a922e6f89f9e61be7eab618654c33cb185b9267590b1a63dc1be33c6d116684409e64d8604b485d4810979ba368a91c41162059935a1b45e852224272cc8bd15232936899a97dc2dc3f44bcb78d32dc579d60bd34caf99e334788549be1e62bc5b8b48beaae67a161be7ba4a31254c798e315342c45c63abe0b111268575139564811691ad494ee862569714c69a906fabe3f5751b457c3f44e4978fd3ac7b9ba33416a324669e64e47e9c64a8ab83b4eb5d4c48c89255f4a90bb1861d62726796e494bd5fca1)
)
)
)
)
)
(br 224
(k 9 21 0x1835bcb197713f28e52c56458cab93f24a54b2a6b45adbd6045ad8d31250416b366c492532a604755a155cbb9a328251c24a24ac9ade5dd5929636e685635f41e630eabb4619237c66a4a3f46249294b0cd714715d531a3681e62cb120da58cfd6b41d69297ab48be93f2ee6343cc8598d5a4216678c71d6125174d30692b2668ed1c51fa648da25e1811ee634cf19a42d393120d316e684eb216929692f43ac9f97d31254b2238a216528698588cd7145a458b124fcf3042dc531244d572c63c476a5e32a0c099eac97a2ee3c4cd045981564dd3126353905b8798da42c8bad27eae60bd0da9c8d69bd6247e8c49a12eebe9416a434c6196f1d652c272b5aa62a6654b5ac6085216ab8c385298f2c6af94b4945dcc796b3cc55cd09633f5691da1c534450b1212f1da3c6c993f5bcb48d29955ac3ba3cd812d224a2c6978bd1393b5a55dd5928208313225d5728e52cb182c630d572b2928af2be7589295f3aad0879925296bb8bbb12be89293f29654c759932ee3ee30d630c99be3265b8fd06fa4a6245b97757cb1892a960dfad6312c795f6cd571572ee58c92b0eb4858d932be5ad411390978ed3ac9f8af8855a59118f3326b4b4aee2d242c9cb02ac81fcc397716b3125dd5f5a4a0871497ade57c4cab21931323dd2f24ab194b5f5a3037ec993f6445ac61d895a4bd97d55c6257703dd6b25e5f55758ca082c45acf316e3f56951c322b587eaeea984fd6b2d2346be98f16325e4fd77565b50a9ac651c624ab87e9252d634cc695731e2ae51d810f328e2ae6f8d3625b31251e63dc6f8bd8df51cb58cfabe58cab14733e58d875a4768c886944e4eb326c8ade6845dd3f0f71beb19572d60d29cd495772aeb499531e1632de929dd1b54e4e6995605590b79bf132c99a71be4bc34c858b79d668463d6955ca0897834ceb216ababe51c0df624abad2a5afacb8a98b5ac61635dca5957342be9416a48f)
(br 185
(k 6 13 0x4bc0994e47eb262dc33cbeaae57cd312f2d26e819e5b8a906199e2bcd34945dca9a722d27e9d62de3f49f8ed02d5991592ea6b4810baab66399e699e61262ac6992f09c8a655cbd99e7b917)
(br 173
(k 6 15 0x19e2bc9c9a64bc6e85192f15231ceb0a98c0a16638cd1561925bcaf9a62c4fd0c319e6f86f8cd01025a99e2ac3b89719acc9d513e37cd32167985bcb49be42d17)
(br 203
(k 8 16 0x2dc2d6564ed33c4f9a627e33c338a325e2ea51cb796e146579d62a633234c5b9e627c549be0abad25ecbb8ababe6982dcc719e4bcdd42c15f37d692968b854d871564bc5eccf3dc6246f88d0c91863345a8da1c55f49c8fd2ea408698a31572dcbd1531ee45ca90564b49922d4699d6334788df2163dd251632ea6244097d35a3888e17728e5d4b594b34c2ae698fd1524bc33cba96e12f324af3ac3ccdf0cf3dc30c76a2e15f34cbd93f42c8f03510b16b33c5ba720a9a7267a5e3cc5a434d991526f8518f316e16e9795f1be1775d49c952238ba8813127a4be9ad1c513)
(k 9 22 0x52c665571535d4a095f3120c31e63f5a53125d457cbd3326f56916f10b6b5009c52beac8b59772c615f2d65dd892c6494a598715f3aa6f5575a4625411572a652caf8a95d424ab18baa96be8684759a61ba9c9c5565fd1bd1936b46b5691812ee7c4cc9dd62455cc48fd1b957d7538a31a6b5591d538abec4229651c54d75312504af86990b2beac857d63296be8369b330e55c57cb792a6b56985442cc49750d31fa42c16f664b72161547e95f31c5bc979250d0aae54d9927e4f8a5a2e2c8565252723f4c48d0aea4089793924a12f2dcb793f1a6759172165e854d751ba5f4af93f2a5e510b1a60c74e4e29250aa3f45ec618ed5d4c48da15f31c5787990b16a6987e93f334648324d3494950d996916e5dc899a645c1895d4d996e3245d4519a67582d4b73b4bd10b0c493b55ca99d64fca96441a61533accf13e1523acdf09f25e33c6f9ee13e37cf314b45c858624ac9692a6cc85587e8d32162ad9931c8b855ccf96f0bdaae4fb324fc810d32165e89293f2a5e51ac3f43f431cf327c9c8b496314b6643aca937c27c7990b4fc1572dc6fb326b4cf38c1ee2dc9f27e1753ac798f74bc1ee9789f9e66789793b2d657ca59be28e52c9f95f28238a7a4ccad2564710ab022a5e2ad990fd2f657c5b90b27c52d170d2afa326684be9592decc93f2043263ad2f2725e8be855d2f3ac9f952f28ee0d32f4d288d1fa2ea3f4a909797a694468978df2a5130c796b0bd565394022d6e29412fa5a428e3dd7b1e657d750698eb19a4a9ad1752a4fd14cc4815e6985e8b733ceb19a3c46f8f721692b22e384fcb49c63b43ccd307b27e3243c2c08fd2d251cc48dad683ccc09fa265e917d0cd2724683346d2d27e9a56642341ee679a645c34cc49d63b4bd0eb27e624a96ec34a6997b15742c5acb19fa17a7e4389a51fa6657528262457ca59575f5a9)
)
)
)
)
)
)
)
)
(br 146
(br 156
(k 8 16 0x679de568392508b533c9197a19e668688cd24633c33cd342c17ace8a11bead879ace58c19d56d0b1de6b46f96757c0c59de3dc7599ec7a960918df2341a630c639ca38cb51423543cc7186384096a6785196333e38c7ba4666b5a69405aaa6234b79a60a32ea31ccf3bc34c559eed697a2742d435a654810f256ccd0679de3542543288d102344eb2f5cd067848c6191a57c5dcb3bbac884a8799de2b66f9420cf1be5090212330c793341d6173126758c3146679de1866992316f08d34c559ee5e8a567559)
(br 184
(k 9 21 0x64b266659d19d734e48704ceb2637d7d01126996a31cbb8eb6b4392cb9cd38257d7d06499ace82d4638eb31e478638eb1323559d6956f0cd075b5a5a85888913abe82d48f33a225a56041e648c759932d6cb9850c92face8668df17d1deab8fa1e667c75b16ba81acbd1be2d648c638d13dc7195f58c36a644b10ef3127b9750d31be322a78f70d358c9f8c8abec584e9b53823682c455d751573dc8f2b40b50aa5897533c6a8fa2163cc6f98927e57d670779c63ac6f8ad0c999f32a664da8e2b4aac8f72ea4787b8688c996a5d55962c34cafacebe87590b13a0fad29672ea5e8a990b10b59cc996b05888ae2854c932ae2dcaf9aa167234d2b2a6686156f1911eec39932c63223225d46fb2617a37d6354c9f8858df57c1a53441c8c9162e08698ef38a55c858df1d654cc596356455cc99a5362ba824cac9a63bc919ee47b9a19a37cba9a505891a2acb78f31862943266797a1772d6c98798975bcc90cbad6ab9de1622f4162224baaae5bccd04b8c931c5d8418f35bcd51770a33266055738d0b016e2bc6b15723ccd2242d616e23d57334ba87110b12a4299206a8ef1ac479125e9a60cd11e2f46aa163dc6face5ec0cf3bcc31571572de859a648c24642c648d555ce31be5ed5f06699f38cab8d51ee59d3f31210a1be38ccd0b78d342c6f8eb1c6ac8f1aea59d5b67569)
(br 186
(k 7 13 0xcab3a56d0b186214764c799a3c46f8c495f0a51ca7e87d0fd322668e68638ef3f4c48399d65eaa61e633cce9630528cbb1e33a62d7d3bd77063d8b3bc6faa6a58478c905a8c92d2cb8695ad0ef08133c91bbac599a19a694369420aa324b49a567419d192695ad3347d14a21133acc98116239468afa2a61422d4a98d32dc34ae6834ccf5f42964cda5284b49de25e64834da51429185189306134cf72f559)
(br 180
(k 9 22 0x3559d2faac92e54c1aa3359d2a6558c90d534450853c972760971ac5099a57c25c10eb78cd2dd6702bccd1423259d0975f5592a615ead9a608d39455ca79462d62145b85e9aa08926ce53343a66cc62cd9b1e3a66cd7d55c635532beb380b2668d530a16229c4787d3959d0c98d33943eafaac99e2f6224234ad02ad5938615c6b1625e8674bd16e045912ab8224ca88b146ceab224c5b9866683c4c30b7334c708f14b2b2ce87d14208d62c2dc6194b674950932f49f9921562ae4780e22948d23c334f130c649a21910570e2ac953296619a618b37a3354f0c31a628d5702c5b355d531570c99d316eb788d0b78570e2df9a619a394588bd55d9d15a3660b117a448d129e729a55f5590d18beb7e6aca317d312698e68e68f1106644d297d64cd98c35dc6f55352ccf3bc0669cace8a12ceab8b39762a618f2bec599d06b67ccd2ce04a8b762cc08e5674c28678a15f55934c28c14623cd9aae678ab8af2dcbd986918324c316212e4fcb70c91592a65b94b0973bcd3066852cac9532b66682299269b32614cf1850d319a639aa1a630e4fcb718e0a319ea5863ab256d7d2ce2ce4fd8d344f307e8d31aac299915329623cb39a21a22a66695905ec448ad394b11cd16e66986779be17a55c6858d33a1a63bc64cd9aee2f6618f306f9faa9a960cf09d17a3bcc30a13262dd775f421418f6fcbbb4a5e89d1caceab275830c3249199a1b47e97d55c5dcc78fd52c234af8a505b91abb9852faac80b7674c9664858d51990af1de668fd25433c5b9ca3e9c615934c0f128c9f94b0518ad2f45585e8b515a55cb393e69b7e0438eb34c8f2fe1ec64cb59b308f1421a4d353d8933cc182b45e849847ad6a782ac4f97a735592966997b354f7)
(k 8 19 0x3bd7d33a1d638d931ee0eb6b4ce8142759337057d0e78f388d33c67d231d6d6837c798c918e668a51cace86992f12f33a3dd970778d33ac99b82beb32091b22664cd0679de25e7597a0eb1a63445e91e1d92f46f942be8234cc8c733419b2ee678c325e758f72f46ab3ad2ade1de3cc6f8285c334256c19a394ef5dcc717d05697d42cad9a63dcb50f197f25e5e9d60f319a42cd31c699b021de02c4e517ac88c9064bea316c8b26ce869995734604d98b7b26be99e37c57cbf97d38c33a5f4d33dc3023959d6841cd604d30459991a272afa2be7185a8ad1aa7ba4617a1acc595319d0e4b3a5eade75aae19e31c64833cbd2a6698df0ab1a235a31cd52d67b8e32beb180a32f4eb33c618ad9aa54cb1867851ccf18654ceb30a18f28e75ade06b15a6785798605199e5e8d1192758322ce9c1142618c967d773bd4b)
)
)
)
)
(br 190
(br 160
(k 8 17 0x67d892ea0d32ee394778cd1625e91719f37c382b89e6b48898ed0e51be3347b83acbf99245c85ade7e83ad1319a1be33c33ccd306b79e61895bd770c531642d710678e099ab78f75ac624b78ed0eb3227eaf6a792f0f316b60c31e37c37cf3675670c894231430a62a5e1e6b3adead8d297b18e011a4b9326786298e356bab4a0b517a26c6858b33c618c56243097b3ac8b8bd9ee17b3aa694cf0ea9755ecc997f1ad1ba755890cf2b662a2e067b163152f3ac698f737c48c3dc2dc2dcbb12f31cc93ac6e8e51be19a8b8e33f5631690b78cd3cd5b1ee58d33)
(br 184
(k 8 15 0x1c164c7257f057cd9b22d79cd3327055771442caf99f0f29d667da50df3b613ac996f55d9d0704f367467465cd992366cb98b986689d6759355d8106f9e619f28c758c9aae77833462b3ad28334ab9e669a9658c774eaa010cd39248c758ab95f1de66d0094ae68d78c5b92805b55d40df8ba66b3a1b544db10e359cba8618b5b7e568c58c59eb3ea0bae09b50ef2162c49d0c5b6619355dc1334d2b620eb2345287134a2759d0718cd114ad0a55d4f31ad18b3aae09850d69a231a588e208d2c45c9cd2b40ba11a1f4b1334d2b3a14a2c57537d69)
(br 186
(k 7 17 0x1d63bcbd22e37c76c488891a27986482c8d13cc6fa961beb195f2b61892d6cb96730e62cad8cf98b67557100abe1da5a4999c93b266d00b2e56c332294669d50713445ec22628718df0a2c08bb90b0f39336b50096965cc0b161996941c8568811c469c918ea9cd3bacc9ad0e6a5e5e9c96059d068a250e2314eabb26e425e5dce53aa42ce49ad605b5564d4991)
(k 9 17 0x2245899a52cc337e729890c32d657c9197a0cd3dc27627cef2c628c23c5195734c51c9d97714652ceb324728e30bd16260c59cb799319a63a160c93bd173f438c7590b07e9b518630218e62869b16b3a1638c758618669a26051355cb70419636243345c9a62b457c5ecbf95f624c9908ad652d1314b3ac51c3955737e6b45194b14b624112b595f31227ca5a263acc306199a3442e45685c9863f54b45cdf0ceb2e5fcd29130ab073112ce97f52c18ace98759c3bd3b0918d8956c987e89d6254f1ab22618f33ad998759c1be63db333e45c19ace9dea585897f2263354f167296ad85a8c9735990df22662ce087bdb31de29c6791752c52cc1ab6c286f98b3062c431668cbfb6630652c61d6735a1de66b826d453da56c40a78c5092f2b8262c3bcb152c898c3ace16a6c5b5624d13cc19d5a5972c61916355f0689993744e8dfa2518a7343ac3145d302728b7a0139264c810eb0ba5eb3a3026644f8394eb0d344cc31de19e5893232205bcb1675813b28442161b342daf33c19e2dcd348d913948448112312e64c77848cd33dcbd2b40b79a6af8ef1993ac6798666c2b4ed37d571932466d41de2c42d50b344c293a56c3148582245d14a3245930a19a694816741be55ced13a2042293206fb021a6c8985664614812b4f3026d0b1be2b45cd5f31c314af9d61e63acc9b3e634186b3883085997332b9b262be216c98cf1463dcdd0c89d96ccb78a31e664ceb55c30a344f30af17a3446f9d602f55b30ace8ad2ee346cf8ad8711be67c6b28c20c5dcc3192759573bd4b02f4c588f1caaf9d61ba2c4df1a531422eaf95a3dd634bd59)
)
)
)
(br 126
(k 8 19 0xef1d65bcaf923023cd32fe918648d33ac718df22eb184b8ce99228c48c16733a23dfd2250b15b3bcd307319231ceb0b11126a8d794129658ccb862ba62c6b981bea998928efcace1ff3a65ece19069cd402c98d88eb5dd472966859d6b408a2560b15f77cce95b05298b6dc6f96355d9901cd532ae858eb1de45c6f9ca15f35a2c66d5892d618e191156cf93e1673dd8f1af1425d462869b1677b263ae6cc2c45bb263dc75d750f75acdf54c5ac3ad5f2c65fd3f18931e5ac31238c6f83cb22e68624c38af31ee08c398ad6962153704c597f0b1624b59eea786f8c914e0f31c6778df54c37c648dd45d4b61412ace9672a6394c89570956640f4923314c18f71bf62d932d66455327ec2b2ab48b58f70588c52ce3dcc5b26a98b3ab60df45cc797f52cceb02037c5e9eee0aa6644b39832fe57c7056b33a322624dc9ad3426757532ac6939)
(br 160
(k 7 16 0xcf89534c779331d619d2c4734cd37c0ad6746296736ab89aa1f45ead23b42e2c48811ca272d69dd0e535a998316758f733c18b33ca116e778d52f4768cd062ccf4e50b54c7f56f0334df5a44e46f9d61da254cf96f1d622e6a8b7a5ebbabe19248c5e89184bcaf9893ac698d522e3dcbd734625912d60f748c1ee38c33cbf95f3545acdf775913343266f818ada99116e2be624bd0c531c6fa5e759233b563)
(br 156
(k 9 22 0x7598a2dc32e1ac7297a34c85b3a3344bc779da17a08599e638eb0859dd79db931a695931b934a734c2b3e15e99aee1335dd830b7216bf8618ed1853223dccf0678a316e5e9d619e2dc0f6734bd30ade8de8ad36a615ad31a3b5891333160bd31ca51a648c342e48d32ee62ccf42d532f60b73263cd771ad3423acca8a565c6350b01e4cf3343dc79a463ac5bb9ab7876985078879c99b5ec898b6f46e4c898531ec68ed54d6b0b53222f476ace1cd1ee5e8cd1da1676b476aa6b18fb874c999776341f4919dac89cd2e6314b38779231d6754718c50eb1a6246d193339a6959d5655f0c885508a668a51aa17b42c7597a332768788cf1526646f8bb0f12463582b45d102668654afb22144ed0e515933c698eb07a5eb3a1de734788b51be0eb1de7897a3b42b248dcd1da6698a1de0813bc6f8c89e66686a43d99e37a674cd2465e94219e3cc6facead85ec5a99e29406243d9426297b3ac5a99e2a41595dccf2a669865c34cc99d5674999cd564ef1ee5e83bc5a97b33cad99a1a6314bd9aa0b518a678df3cc2f41a675b160f2ce8c50cf1c65a9673b54b)
(br 172
(k 9 18 0xbb8eb0ca7f4d698d1573c4b49730b89e61d6978b884bc716b4669922ae342699e235ab48b898d1e25a5e565c3b5a50ab9b92d2c68b48774f325e228b4b5a354cd42c65c85825c452d2668bd34a0cf7740b76b45e9713259734a7698a1d61a61cc66833dad5a4f31a12d2ab8ab92f142448ad9be0f13acd093369c55c6f9ee0cf44c779231d60e316e33d231233ad570df2ae5ad69266af80ef33cf10f148d573724cddd0ef1a61d13765fc4bcbfaaeed9953bab88d794b32ad69990c32ee634668bd1aa2e2d6ad20cf1d63347ba5e0972b4679be1ee6a8d6971654f165c32491838c5b8cf2b448c4499aab9330b88e51aa6b4cd5a50b0764cf2e23946a9692f4798df3323b5a567477466c5bcd51d34bc6f8cd57c2e25cd572665a50b169332d28678f31a219d0a25a4cd1a237cef06aa1637d5f1713321de2b47694a42ce30bb9632ae37c918a21beb496e3e86d5573561d33b258ccf0cf2e2b49233343ac919632dc5c45e9ad06aabe42dd519a2d23acb76742dc85afe478778328ef34a32e694f1ad20b52d24ccf322ebb923334764528ef0df5a42d4b4b4a5b834cb53a62e2b492342c19ab49a71d65dc85baac58324289321b43c8ad1a21d62dcbd05a99e5a4788d11626698ae68a59331b931e5c4d6ad21d510b1ac5bb3a16ec58ce98ae68d389f0a5b4a324698ad2be2dcb53b4342b18d6ad2c687595f22e3bc7b8d52f585)
(k 8 16 0xa59872b61af7547196718ab88da2a65dce505d15f21610b54cabb16316314d2b2a1626fb9a1cd2ceb89aa6680fa42c5514b6957117731e0d51beb88e551caf95b2ae5682f66aae23942e2858e555d956743bcde8df0d59af0fa37d972e61e63bcbf99f6d41c4628b899f18a34c379be3bc2ee48cb998a79b3aa396317b57c59cd18df30aa9b5a08f19e18e33d572b66a82d648d572a66a9ee3bc8b8eb2f42e26d4c2aa60debf2154c89aa16279a16624cb9630df163142ab99d57d8d)
)
)
)
)
)
)
)
)
(br 160
(br 158
(br 177
(k 9 21 0x31cd895f05b4972866e8669753861a3396214529a161ca336c45835e6857d3749886c4ccb26334fd2da1433945585e8335a136e57cb292e3c5315d4c742c7685e8dd2fa3c41ca278665d72ee2ca1fc654c5adea19c30db1912fe60cb757cb692e16a32cf15d4394b690a1ca16e23c6d8664e098e64ade214fd3ac67cbf8b78b299a0b49b63758f199382b7876cb99b63ad7f324fd063b6a25c0dd1467e87f10a25cc919a5f46b4638cd5b45b4b936c78812628cb3324639d69789784bd751ba6b4be9c12042cc5c9690c93f4b69b66587e97510a5ac638b697d1726d86bca18db6642a64bcc95d4f49c12fa40850d752d63f411ebfad24a96e2fa1b634ca1897ada4c82da9794336cbd86d9a6ba97a7b82dc4daea0970a30cd2ce2f4f10b59a123c659caba823c509313164baca858f704292e75844c7b8eb5d4b2af60e20b71ca754eb216ba98b57c17a6e9670c997aba9ad5b52f33c16e5b52f2fe3b4ba8594beb621ba7e9753acb386d4cf8970ba5c88519a3f4ba9ee394df)
(br 165
(k 8 19 0x7b8c91ca33e394df1962f57f0bd9736b4bf9e60c59b62e677a2e22e59cdf1eea18335b1169262e28ed0294c5ad23345a97745c758778df33ce508b8cf1de4c4cb2f5750989c92f414a1de45dad12a7e8cf06499b2fe779173cc658df0fd2c434c758f72ea5ead2ce9a918315f0e53bc18b45ce519a19e769beba81832ce5ccc5ad26da2e0c95a4ef0df2de7ba8619233c698156648b15a4ef3cd9916722e2d437caf9673947687797a0395c130c1ba2e5b336d171d61b614a618d33bc2e4f703dc5917b2c4368b91ca6f99e0cf1b65c8cb16a7983bccb2f569624624754fd17a32c37ca391757d9118b03244c9175dd433bc36ca19ee33c1d66d8c30cd1caba9be2860c99b6728c99ba2d466a2e117394df1ee7e8b38bb9922d4499e6b285e9311665bcb38c48cd2ea2c4729be0b21696b5471a95bcbf97722e35a2e4ef3cd7d)
(br 186
(k 7 14 0xc48a98eb35e5dd4318967cc59672620cd3bc678989d61de45d771daaf8294ef19e15f30d2f15f1a66d8df0529474c4bb8b53168b9672fa728578cb1773dc1772dd433bc57c7b9470779d150d533acbd17b18b2ee8b8c59973326f8394ef1c63ac6981c6588cd192779fa0bd33abd869b3e658cf0d999719a729d537d5f064aee4c4f71b917a42d670758db1a65e8638ef3945fc7896737c30c6d8d33f4be8f351d69)
(k 9 21 0xb5166ca9fa32633dad0fd322deaa657c5e86c4cc9771d660d2f0d684ed995ccbb9ee0618b51993252f3f4eb1e6a1aca56c45c798678e1869ace3aca182d5f5162e0b7aa995f17a56d890f30ef312262d88779ca1d65acbd56cb2afa13b2eeb799d0c1a865b4cb98f0fd624192dbafe2deb5abe3cc1ca7e8f356c2de6ac7ebbe17ace95b0649fa3ac699de5ac898624c9a2133ad68b792a3bcf351c16a56cf333c38ea199f1fa56cb697718b1de5fcc995b15b3cd6f45c0cf57cea8fd2c45f4cd050a2e3326686245d2e4528da0a11126195f156294ad88b99e0db2be2e9722c85c8bf8c497f57c50d65055a6264d5b15f2b6418dd45ce537c366bf9771a519a5bc6cd932ee0c736c2de5cd932fe648cd3f45ac8b8db19a6fa8e7bad2030c639b618e71a861c514a3259d0ceb465dcb732e5b4ef0b70b73bd8914316d33a77afe11776c5e9b32ee17ab68779171b630c1a6648cd1b445c6d92a394fd0f48e53f57f51c16ece8618db51d6b01a4a1112234c317236c45c5c8db19a368674c5b8acc81ccde8dd45ce537c51ad20675437d4df1fa42d670c1a5e0859ad3f59d5a56516d0af9be3bcb282c4c997f714b297d394b588b92a7556917aad95361c2626a445c79bca6c4e28bd56c0b11ca6f8fd45c61c69ace38a3465fcb9a2119f1fac38c98c9b3e2c59d0eb1ee1ee698dd0ce9866fb66d68d69c51fa0ceb5a3bcd31c67986fcc99e6715d52541e2778eb1a633ce517aa3ad22b6ca99101876b5c534aa1ad256c5eada62c0a531671517066d6b3bc8baee1773bc978eb0992d63f4f75bd435940e530c718ad9a533ac481be3bcc31a6ed88933a324859fa21633c6fad6b499157d7b)
)
)
)
(br 182
(br 184
(k 9 21 0x38a4bc0f731eb597f59c8f92f37459c69aee6159f16725e2ce56cb98778d51e656c9792ee48246e4ad65d95f18f3165fcf115b085314e088d33a37c1ad324c523e2b6ce9063c44bc392334c523ead94f25c595232bed2a7e1a5392614d51be0ebb92638eb1ee5fcde83553f37a3acbb9c51772ed450629c14fc7b97f6946f9fa1fa306d297f675ab2860ed92eeb867a1647c3cd7311f0cd8ed6b4fa837c9733e70c2dc4cb22614d50ad34c1be42c9722e374699fab39c50d55cc3f4c2ad6a2862cb3a2e47d53286c98724d28cd24662839e4b98a3752f0a2b56bf91f03548b92f1d31026b4fd64c3f508afea2ace32663d6b018afc9fa6446aa8a1ad19a6289fa3ed2aca1d6375472be50d87097ae63824fc7e8c52ee5fd4f33a0f36743bc75ae647d5b31650d7b3120dd392979f928632656c9f8cf1ee42ab594335456c67c0e66d8f71d69789197328a9fb2616256c1864c8ad374699be22e3dc5a83d8b51921a49196266836c919171233229f87b8db27e37cb37d4288c519350da53f418e59c97b921d51ba6f8ea8c72d667819f725d736cb583dcbd63d2f64c36c25c5b98f4bcaf9d60d3b1e9794f0c721645d6756c32d2362563)
(br 94
(br 156
(k 9 23 0x16b28ca118a21667419636d9f3ac3b4c7af69781862cceb4bc66ade1b62e6778eb4fc0cf34e31ceb21697875b061de34c6a99a069bae1a65192f0f6624cd98e6da3e25e226bb836d1333c8585acc78f734c13256d8f25e758b59de19b31e60c539d61d65b87f0fd1d669828cc395b68c698b73bc31ccfa266d86d8cf1a68594216e34c1a672cc733e6d8698cf42c1b66987b11a75a3e0db60cdc86db0e1772b633c64dd57245be0562418e758ba075b8261ca10eb2646a8d3372c298aa798b0c79a61b601b65adc933cd364cbd98753d1324606d96b34ccdb265bc30a6eb0e7bace1ee5dcd28eb50cba8c48970cf32272cdd16b1b632d2f2b60b731667853c618cf284a198e29ceb19329e859230d30d33aa598326ea86d266509ba0e1a5e6d9d618f05ab79e948c37463ccf0dd18733e644db1e20dabaa46b39433dc2dc63825ca12e67b85091e306b382e98a62c18e6da169fac60368fd334ad8b59b64bc0db67d734fcef0db18a0a736c5d0cb31236d753ac5bc9786d8ef4fcbaa16af8b393f1d62d4668c5b7a2b67d46e96319a5ec3f45a83f4db1de368dd37ad682265abc2814debfad487a5b92f63341b63dd932bed6b3a18747c9f8f71de3167c4deb5ad28d497b61565)
(br 151
(k 8 17 0x1c91912ca6246f46a98e2b67e9b63721d33f55b16e51caf9d63dc0ab1467e9b614606d2ce4b9736246a99e3b431c063d8925ca30ad31c6d8140c78dac48d528c7247f06d39663baa18942c7b813216432b124bbaa5a9ba32212e30e5b8cf18ac98366c992ec482846116e7e9d602e6cf91725ccf74c2b42fae499334a6298e0c7baa70c9759d5b58c354ceaf61433ac3ac5bbd63341433dc6394219136c69ccf0d992e7581ccc89b6c488964d6328eba8ef0cb0afb3e5ecc98ba3dc75810b754cf1b43dc2745c99d28cdb1de067591694e48e6759320ef15b12e6f4a32fe6d81dead8e661caf8b53acfd0a32be3bc6595a3553f)
(br 106
(k 8 16 0x4fcba850d692fe2bc9f8312b49231baa1b0e1672ca919850c38db48c224679a625c5323c246c3a3e2d62c6195672a647dc90d28cd2ce375476741b4788cd0cd6748f9567b84d9430fd286b181362e4911124b8ab1ba5b828653dcb32e7b8bf9691fa13a1fa26c892acadac618a2c65d4b38b32b67e8c2ad2b7857cad9363f462a666d81eea188f5a4bb95b1ba638998b79122e4c304ccb79122744c92e12e7b9231ba658ce99e8b87b85fc6e9ee31c6795b58d13)
(k 9 24 0x674314b79533bc0db25d672feb180975a47598e58c3bc7b96332c47cb3946d08da96f069ad257da516331458ca30b71ee45ccb6e41d358c30e2ad691e2a7840a488b49931a44e88125c5d96e6d83acef0b32de7b91732c326146b496f284409bac4862469ad23ac12edb9a52ce51c6696e28cb2b3a2c65ecd286d8b79636857526434cad50c9f8a38ef14f34a5d4afac615f1eece8ad4fd6b025ca799f28e508b50b294729e5099d08f1732ec5187f0d198751c971432ce07a1544b9425899d5a41fc4b9661696753f167392694a996517f2deb1a461761765099d16625cab08f0b492e5bc1bcb788f2ecb5942649b627e324cb3dc3360c4ba8b10ba508b9a7e1ec40a694a105089b1cc419435bc2be20d475d42dd6327e0a38b73dc66c0799336ca1324eb18632cc705bd2329e1b923c3d92e2cc5fcce96b2e69f9420fe14c1ec48c1e91edc85392e4499a14353cba81fc558d29b70e798923d8f51d6918f16e1fd630d398954cb19752ca30e58d671472f6a1ade031f029b934ab49432d6509b6a79ee2bcd304b9d53ac142759ee2d24fccd1a118750c5b805d2244988f2ec3f8a9946508398bb1a6558a38f62866243355f25c2ea6696f1b4648be833469146154a115f19a4b962b48a1a66147312b496f2d6ad8a383355f16951d9d2d69f9b60a13ac668bb8f62acc33bc1872be58cc74fd0b030ca15a499869ca156c6483b6ce9ed61cc4a050c497d53d9336a18e275a51232e60d2c995b1866ec59856c97166c4ade2d257d7507f0b330e2ac5d4b98ab225691922fe5bc3f868567316ba8a348cadac61632de64d5b4ccdb45cfd)
)
)
)
(br 64
(br 194
(k 7 16 0x9782b43a8ba2c5c108b853cd09726f91f175dd0756d428a4cd7d6f40b937c9f91f25e2eb5214264cc5b8a6942ce2d431c6996716a2eab647c4e88f8db0cf0c71566d96710b2d442c558971a659c5a8ba2743ba6795a3c54f70425e5943c9a52d42eb729c8ad9ad2ce3b4978fc86d8b71753926657d890d0a3e0df16a0df25ef89b92b41be6e45a92e2ea8a1be5bc2d479b7276ace0ed5bd8913357d75)
(br 244
(k 8 15 0x33a4bb6e17f342a795b7246b5930b115a714ce86dcd4b2609f992c99fa675ad514514dc95f34228ae099d69419351567286674e289f8dd1770d29b53f4bfa7ea79472bee086b5c12ce56dc961c28a855670648b55156514514553ce2b82bd8a195f15f2b6778a195f1e68ba662fa514da8649c1075a7e4bc8b8df694fd42ab18768b3a3e53c1e17d4cd15a2be5a850b929f85a897b26724eb0eb23e91833ca1a9ede83f4b513a2e4814a29a933a695bd70539)
(br 254
(k 7 13 0x6254f2720c712e33d6329e51d2f1332c64e464a2625e5ec8993328a59d770c49a533afa88d6f41fa714c4ade312b1b4223e4e5231393125d44bc4c84bcc91627e8b18b9624ce8b79a73166f5391632beba9d61892fa6397b085aeab18fd07e9892eab79d64cda118929e3f4b193948dad)
(br 264
(k 8 16 0x2fe50d4f064c352c553724d284fd4f2cabd9332c61d6a28a28514df25ec9850d471be759232c657d7513f246514de85992308f90b64c9196ae489f9232b45ca723166f4c989c86dba650d4f7143269f96328a32a37a48c4fc9196adc89f9232b45ca722de64c3ac6e93f53dc578462c8f94325e57c30c224cf2461a63cc918ba366168a289a3b42c65bc5b99e2ccad0ab3c437caf933335750b32c648c54ce49ba7eb423ba6f415a2c5455f4da9a50be97b53c9982ee6f4b11bab7aa658c724fa8638cb2c54503a99526666b4a7e83f4b50fd33412f2e4798ed0ed16a2145899e4fd4f515c519317f2f618734e20ccd2ce9f84bda716e75a9e50c27e37d8f246b1858cc7a7eaf9954e5c1)
(br 224
(k 8 20 0x5fcfa8bfb421ba33cd5afa09f37a588174df25e234dd1a63cd9d0c319622e7d4dd1a67e86791f2ee9c8788990b951432661d455f4da9a516f30616210b69cb39934fc91902af6d6891afa514fd0cd0da0fd1e6a29d628a2b466b4234a5ad3f7142f63063b46798f1b69f84bc79b4e36c5b9d6d6a720f367c0db3ac919627e8678fd15a5dd396254f04e4db25e7592350c1e6758d31fa5dc33c286bf9832fa624918cf36d6f0cf5ec1a63c4374c79bea2870c7e8e1a7e34c919e61be3cc91a2eb787e8d3246bdacea3906858a8a4fcda8be8b916a0dd19ad095a97833c6da5e37d6b2861931be45cdd0b13ac102a5e45c4e9326eb4248d890c3156374699fa13f25e37c48c6fa2e7eb4a25e0db4fd0b1be12f3b45b8c31b6758b3a469cac60db162c482cdad075b06625f53f41622cc8b9233f59538a0eb1bebf8c9ad60b32c4fd51445c7e8ef4cc22e374759be3f56354c3eace8990e30c716a9f8eb4e55f)
(k 9 21 0x50ca98b392f3265ecfd060c97246798858a39a73067592319e0d5b0663cfd2fe9fa9e1d633c91aa6e4877a6658c334d093f23e5943f49fabe4cc29c6fac6d28798c9a5e11f5fc97b4218632c392c58e49661a6b39921be569faa287ad452a628a19a3cc85ace47c1be4bca3ade4ccb1966d08768f30b1ace6f95314547d930de9a1286a38d0ac657c8f9d648d75036cee9922c5452ca57d9d09f92315a2d56337a50c63c9f8678b73ad4f4e414f6852f32632c7983ada109951c6399326661d430725671669f9630e4b162feb38b1514fd0788b1514c998726650cb295f6741d64fc6fac63064fd4f4e5e114f1452a6ba8f58e316228a5bdbd14731e36cfd272674eb073cdd9b629e7999a19a5685b8eb2d42be334ed0cd63c788db12218f334a10ed2b53915f6753f0b78fd51ca19652a653c8fa460a1aca216e48df1867e9badc84bd450d0a8664cde93354caf848cf32ca09f9d72fe6d8d359d450eb58caf9fa16a28a2d56719a48c9f87684b8ab4bc48d67286b195f4e40a10bab388d162a29392beceb521ba37c51cdb1472c4978814768678cb2d475a5e05b8db44e051626fac619358c91b0e10a32648c6d12f0fd5bda15d453c978b38b33167eb7a1d612f1da47ceb53c36d5f2469c8778b34cd89)
)
)
)
)
)
(br 194
(br 44
(k 8 18 0x1831ab23e54d7f2d669447d6f38a3d6514e98a2a3e1be3c49996f0f7266da86f8b32666d5ed2beb3aea28a0d98d5b4254cb5bba16abe8d52e6a29bd1744bdc535a0d553c5a8450cf8758971566d8d353c5a8a29aa5cc5d0b513f12e2d4698cf53c78b5a3753970436caf8382d6a9e5fcf30d9a9e45c2bee08b32cebf9aa38a59d755a43b49785c8366508ab36c6e8ba2d42b66f9aa245690f74cc0973145c9b635438a6d8d556cd6a7207a2d45c92f1daba8b7b42c4965)
(br 24
(k 7 16 0x3252f29e57d3f0658df16a42b7a0588ba798f75a41a1314911921a63cc6f82dc718df28a2a86f8b71ee428792c42ced49a12d2488ba6a870cfcab606a9c118a6f8ba3cd6916b1173cd3362461ca286a869112284284c96846cc97b122de515915d4244448899a171447cee85bcc5192d0aea266c49da16a224509d52d2354dd0d519106a1b46292248c7888914237539)
(k 9 21 0x45c7b9362aca131659c5882acdf2ecdb0b389723ccb0f71a62ce658bb32406989723c47c9b2ec659221be1be4d96215f26cc59672e4d509793317f06d9de5ca725a45503885bd5f71454ddd6e46e5ad342ba98a1e6312719390f334cb50898b13cc6f80ea3545886a8d3175ed704dc9ad5141237c5ad3727b445cd995f25ee29dd5d419e3554f2b69c95a0b51663541aa2e991515ed38a6244bc7b94507159135a1749936c3224c9aa9c86fad26e853c9f92f312ea86f92f2be3aa714eeb226244ccb7aa6ba9da1b659c36c3545d5a40c5354fba9e1aaa2afe0f72be59cdb18605d514af98718633cc50c91b91dd684d30f736637d5316723eaf9aaba89f81e459cf73554507b9be4cd755ac1530c959ded5142ceea8cdb7a0db514a9b825a4d6831cdf27ed48e394f16f27ee0913316e2b261ed5156b1331bd36659dad3aac481bea290b59c77aea798cf8c8b2633eaf8e2ade0ba1d437c4d9aaa29890dc9aa64437d5f5d52f0db0f733c33c7998a0ef15659cdb038a624a11562e9b66290b15a2d46e86e86d8c79c51fc77932678898f33122e4d553c30c678b51ba0c72e4db0dd1b68f8d50c730e65c1d50b0fe5986add508f9aa0c736c6a8bad485cb127e4c5097b7260df712309d0ea0db2845d3727e428589314deacead9654e46d01ec4c89b1566d97232c34c7596a28a1de31cf3196648588b93542ce798679be1930ba5acdabdaa289786a90b1a628a67b1e5ac91aea14533c859232b69c95a1ee2b4514858db192508f10978c8a8a4e48515a4c86796a6e815f59cee9532b41c4d55d4ed0d313a2b46384c8750ba6f83ccd312e0cf4bc618c71a605d0a61fc418d336c6187537c0ba34c288c736cf328434cb32e44e4f116535a34c2e96a0eb18e6d91319f2de64ca2a5e648af8d30ab2d62b46195f1a68f836c4c8c915a69ace2e41326f8c70823c4649666a8da0e9a5)
)
)
(br 54
(br 234
(k 8 17 0x2f663c0d54bd8f34e33c36c67a7e0db3dc6aa46b18c7a8e2725dd5f18771450d5316328a33e31e9f9772469c8a39391832c651c599674fcdea5e29e306b19532e6c9b2206d9a764cafa7261c91863ca79b642c36ccf0fd48d6305d0b935479ad2c4858c999772645a8b96d463c31ea297b0f35a5470cf9b727237c6aa7e5a55f6740c730e34cb936c514b19751e26483f436d431beb186da726e85cd6328a5d4cf1a912f18a678b91d76440f737475a5e0b336c71a2e37c858978df33d630c48fd59ca191f54c27266cdb1e661cbd945322a7b26167514e297531250ca7819e6ea9e9cb7a036cf759ca7ac691818a7995f67432459caf8f36a4fd0c78db216b194f1e69c8af9633262f63cd397841b669c67a9e306a396372436c678b5172dca7e10b53c648334649de54cb38cf32653c9f9e604e90e3dc66a8e0539421a65c8f11562e8cd36cdf5a5ad)
(br 254
(k 8 16 0xa9939644d085ab12e485c833448cd55bc9f9390d212b7a312b4bea1d648cfc857d9d2266256971463c6a83a83dcfd1a66a834c5d2d5910bb9aace969514334a289f9920de8f73ac48da1316b78c79335ecb181fa71497336c3ad2a18de9c90df2b44c836c64a7e192759fa97833464ad225ea295f0c55959d0c78fa8db5bc7bad23567e87b92f3ac1b659d691d6c3875902ad22d4978fd58c36c7ea66c4865c65d632663ac4cd7b684de8b1a460b78b5264eb1fa4cd8905ecaf8df715a1192b4aea0db1e69f857cdb16a75811a67ac647d234e5ad)
(br 264
(k 8 16 0xeb7145bcc3867e0d34e7d4e29ba2cebb9935149181fa27456831355f53bae481ee3f4cd4160f753d937142c653d937d4167326f69c54bc354fd0c72163747e83265cad2374789aa1fa628baa28b592f1f507b92f28e4cdf5354fd725a1025e3f4890621242c8611e26a9dd5145dcb585bca28a13f5a109c99a284697d5bd1f51c51aaa28e28354e2a5e31e5dc6aa72a296b645b906a8fd5a5b504bcb916a2e834cf31d421c668342b4993246798e2a5e3a87992f174ad14717f15a2d46e933286e29320750ef216b492328448864cbf9f55a4b199a1f518ab49232b40ab2844289d15e2ccdb07525e619ba264fd0c321633c66caf8af8c3aca214cd1726d8b28334e48cf36d93216c78b1a469c8b18b4b8a19e48cc51391e60a11a65c8f33ac858dcad22e81bea28ab050bba2ad2f684995d5ad)
(br 214
(k 9 24 0x61cba86d8f72ea63d63266674324758b50648dd5bcb1b924c827e2ac289422143ac13f1744f9650a2509de24458d17314156144a110a274dd15e2cc4c9b605bc478c536d171de5089930c34c758a99660ab36c57a2e3bc15e27e14c4fd9f1bab38cfaa6e487b8ef5a47d4c388354f2a6e48ab7e4a10f21c928a598b39ba4fc2bc9f9de4c9927e8de85a4b197521630d1715e3f4e31a627e7795a33c33e2bcdb2fe38c598334c897f5bcbd99e2de7584f9470cd326625691892f667a9e1fa714ce84b9b63ac51cb38bd9932e65959d33d3f06e42e88911a6696f192b4853cb299a28d3f12e7785fc7796f0c91726dad248d173cc15e32258cb3172649471473141726498e29e51cf31a112651caf9860eb174b28fc8a7963724f09bd0b3ba66f467aea6481eeba942324b936c58cba99a28a724ba9de2be19319ec4ac66ea5e16f54c9f83348d132a38bf8f118a5d421cb90b30f32ea6989b0d31e26284fcb91ba4ca8e25e6d4629630cd6748d33c5bcaf9452c65d44682b45a47916f375670a10ea234b499a4bd4730c0692d21cc4f8f633c61845284489650c51a62ac9f828475aea4c9721661fa6753f2d2668f136cdf0c31e619a2d4cf05d19e30c4c8850992741144285d2ea372b299a27e10b64c9f9325c9b60ab2e4578c995f0de28ade99e1de85b1e02cc5c9b67b90b58c6191f48d39)
(k 9 21 0x13f0b1933265ed163624ce97b16f33a1e6b48992343a906906a721be38c7b8d32165a479b3a03dc9f9722e844c7b97f265c97b40d3ace9793920d366c9bdac88d081e5c90ba23e4bcb9b26f6b520b90f27b47eb421937b41393265c8ad1e430c02c8a196f41663742cc34c61ded30c63de12643ccad0f131567674d5027e2e84cb92f681fa4fcc9966f6b226a464c0ba5c8791fad09a96f4d51d41392e45a8c51aa2e97b0698c99aa4c8628bace862dc93da0698d5374990c51759d685dd5144cc5a848ccf1e62c66db920b1a460449fab48a9963725a11631ee4fd2f60c5bc9c84c889685771a125edc8afb0e62c6f469869cd09321e44bc9cb7a2e5450df1ee54c6981a6a2ace7e831725910b7b922de4e44e8fd2664c8b962457d9d3544bc568a99631bd2ee62da12d21fa58d9133a6a9920b1a72625c928a348e48c50f2274448b910a2646a8a996332461d771632a6c98b59531934cc26464c2854f3f46ab9218642c3554f2be48d39069947355456441b328a51d917b4919696e47fcdc9731735ac30c6a93350c5cd9306698b32264c97ade4fc14262a8a58c3dc7998b5a4fd6842c6e490b18a1866a9bd0065916f4b90d55a5891d5f5017f37cc98fd35446ad23c4a286dd6928ace9391e41333545a9321a4ceb92da83f42e98b356d09913260fd6454f0d50b78df284c98ba19219f1fabf9433542e46f8b5624cea013dc5fca38f344c3dc6395f3ea33e5fd9d335691910dd0db3ad5f24664cfc9454e5c5)
)
)
)
)
(k 9 19 0xbda7e0699ee918f327eb79750fd06f92ee486d8ed30e9fa8a0f32866d864c36d7f374919fa06f86fb26628dd15e2d4fd0db1123157f4fc1b63cc9fb8247c59c2fe6d8339d6629faa286d86d9d633c196758d32d410a274db16a3b4dd4e54f0c90c90c31925089d0d434cb51123740cb19e3ac992143dc9d0ed18642cb508592319e1a9729c845c515d56311723e37c28ade9930f7192315753ac3f48908b9fa32d2317533c5bcdd54c4fc0d444a72374ceabe1c12a61b6bf9e637434c6e89d0cd99f3262dc5d34a18a1c49d36d4302dd870ea30c3494213a09b32674ca186936c37d67284c507a4311d4248c507a4db1e68b8ef214c907b9d6374b53f42dc658dba8e3f4f087986f97f51caf857cb390aa18fd31428e14736d432147e992ce9755a458c5d44ebe2774ea9e11721631d64e9232664e5f50c52011d51be5c8ba134246508758df2e436dc1274ba8638513f56908b87b36cf084291a1d4e0b7a06a6f4ed0eb186234678979da5a86795f12f19e37c8b86d98eb189ca4619e2d476850d4f25e37c36cc70ed3ac7eac654d93067ca1ac63f5c9167755870db2ce07f67c63859d4f3f43dcb57242d475bc2b789c9c140254dbd06d93a19e1d48516ab49bac485c82462acdb0f732445cb48b731474cafa5e2e90a3b42846f89925e6e81e65fc6490ab4825e4b8d359d4517f57d9d0dd0df2de5086e93a2449982ce5c8ba1b637c9d1bab485cb7ac4857ca9967214244b187b94312f58caf9d60c58256917476c858ef07416828a2e9dd2147c4b91122644bc7699226aead0965)
)
)
)
)
)
(br 162
(br 186
(k 8 17 0x10b1de324614b49311140e89796f065a1626237cb759c4e46faa60d31866fad23880f24b86d1925a47987b1746798ad6844c7116e14734c34c4d8da1be51d6b12ace9aa0cc8e215478962284644b518a162315ad1ca0799a625e858ef1141be389022d2644e52b57d07b9771d645c6d1ad0a59a12ee7b9911de2de58cce9913ac6d3aa508a392f19238c6b4a105bcb38c74c42ce5dad26d8c32546f9621be324ad1771ad5a40ef2d26645d36cb28c922e2b4488da162b898a0f31664c497ace54c1a6538b39832d654c3244baee7b8649731ee58d2f0c912e8bb323162ce989f137a1171be2a6e6932324deb22b89aa25e3bc6f8ad058ad28b90b1a6729fa0568c559cdf1d65dc37c75a8e19337d2f14725eb596302b45c8c537d672c65dd9702266f91f615672c6764a3af605195a37c698c5192285533bced)
(br 180
(k 9 20 0x5083695a15a2c59d30c2f65685b9a55f4cf0314a11622ac9d36c44c7b82eaf66e8664c28a39672dd9d3da314d51c10d31645fd710b397d34c1be34dad0d37157b14b3067795a1be36c9d1aa6f41de4fcc912219e4fc6f98a12a5882bc638df5ec5b8d317733e7795a0d31be2c8b10c91de56afa18a4eb3a79813b36c8bb3e26c51cc30b298631c971171e4b10ef18637c7998a059b9a588793543545691a3746641b4c512a2b4589421b63ac29e6d9711623ddcd3241b63cc64b5a3746a8b17b41e407bae6a593f0509b6b39922b5ad16205dd673dc8bb6e1626f9a56643dcad82ce7994b1ee6a8ad0e69aa234b17a4fe8638bb6b49567423c578ad18a324698648b153c5fc27462a9e60ceb1c642c3742fe285c12b662cb385797f33ece9b536c1aa31cdb11a12e2ccc915a79a2e0675991147288d2c46e8c506d284df64cfd17d33a2547290b051c50962354728b89927e88593a374db1b51ba7b46657d30ac18664c2b3a33a6157d06e8b12e6e097112a6d4674c93f4f7021c5bafa6d47b8dd53cc399d1bd2e25f54744d6b)
(br 178
(k 9 21 0x3acb58e312a34c3cc7b8d30f73324bc798d3254174698971b4d50ef28416b33c648eb2044a9620648ba368b13140a5a5e759922c4718df1a64e5ad036826c3e96e75a5e33a081322599d65acf71a60578ce9731465b94f27e3bc813a625e4fc9b3ac8d0b32b610226c3e8453242047192e01ee408796f4c93ac7191a588638db0b794b3264090b17b3bc3dcd3053ceb27ec98d334a2ed9909fb5ac899250867599019275b5a508da7a4b898a1a60c3122325911b4b89aa3522ac18a978ef17745cb1394fd16a1a642c9c8979391be1be5ccc98cea725ad7b067a7237ca79a617331c658bb42c174128991aa06d2045d993324fd040ac98c91128346f8da7eb22cc8bd8362b789942c4c57b4bc6446190b06bcc5b8a874d49d1644993f57106d8d31a912aee9c50bbbbad882552f2fee6834cfd64499394dd07591a0b1326469fa37c508b916a2ce2e6978b3ad606790225e6491a1674bc6f8fd37462b3a1fac8b322e64c45c8b505cd2f1fa6e8c5664591c50468dd4bdb116766416a2c48d644b587791718a42cfd3957d)
(br 194
(k 8 18 0x37d6b1b48f9a62dcd5037cc52624bcc9b62036c6398a859ca3cc0e2629be27e45c6f82dce519e9795a1e636cbdafeb385fcf354c54c798ad2965cc97bb210b5bcbd80df44c718b733d672b5396b42f68b8cf1be1b68f8d306f8a1314bd90b1aa12a19e628d321656ace0970979426290b1aab3bba2ce27e56ad6ce8b58b705ace507134a6f86931436d0b6c456cbf96717b16753c77ad62ce326ec96f2969795a2166c41be4b98a3ac1be3bcf30ef5dcb992f06faceb595aceafa059cb7af6be9390b39ee5ac5684a8ad224d50d554cb70bdbba3ba3dc1885912a6a830c33cc79eeb38da8ad142a796f5acd314f05197b5f419331d9d774a7a5e859ba10229e31c7780e2314ad56ca99beec86f85bcbfa9e7993f16747cd5079ace47c324ef6c44fc1aa7b54f60ca986face05d37d135ac32631c5a8314df27ecb97b59c7794b4bced)
(br 200
(k 7 12 0x64c59c859974bcbf85d8df1b60dd5dc988df59cad94f3f429e58c16e375632ce1750b1de9784c88b9ba29e37c779627e9ca1da5f41be6ea5e3bc3bd7f10b13111e5eca9afe1de69485a5ee28b38dea5e5fcd50469865f4734d515a0c34bcbf86b4a792a4b96238a3545d8c21d634e7b91712f18e4fc7bace1dea9864cbface23cc593f67c54cde936649fab8939)
(br 206
(k 6 9 0x3f4c91621a12ee6e8b1704810e32ee1ee1ee4bc2bcdf6bc699baccace0d189f2fe8b8628ad1627791f6655b)
(k 9 22 0x1632b671429eb59a60b51b69796b176858588db12f324fd15b3821b364ca58df1623bc0eb2c4cf1b637c4e8d31da1a66e8b9705b117b1e634c858cbb9a1a621634cbfac65ccb794b1ed0f14bcbfacee095a25e5ac38abd96334a5b83cd6b34c990ad9861be31cdb1961171ee4bcb594f1172165adc172420831c859172dc55899174dd1732d653c4b967324fd2042b6cc8e680638ba4ba1634c3c9025a885962315b1059cc71be45c5d15b142588c9992314fd0c45fcb59e513a25e5a8ed02ec6f9ba314fd1bb10b2c6c18cba96adb9a25e32e0cb6c50b2fe3a606f93a265c90ba409fa2c637c7b9475acdd0b33145cb822c86283f52f5cc64d5b06f8bb3f56775432647c2cb820c32623825ec7e902978324bd90b1fa4085953c4c436c6192f22e2b4fd18abfac60f11ee6bc898ed4bd730c50768db18a98a5e18abf8d897f33d676b46cca79672c63741ba6594f1171de2c485b4e7e815b45cdb2167eb2607e9d633c1625bc3095a18b2043488d1fa2b4dd42cbd8df58c314bd86d9fa08111a36cd49ba33d0b59d2f0b7993166979731de37d6b394067b5a6989fa16b39a52fa7c4d49cd0c51de6c46c4beacebf86e8c526217d1b6d8b16694bd83bc6290b13ad89770d7a165ecdd262a786c5ad2fa0f11326e8be9b685ace97858cb3b82664da8ee81726fa263dc59d0b1dede9a50a79ba64d7d6c56b06d8f32263dc65c6f8569de5ec85a5e3161da2e4569de5ed7f53c1debf8b78f7326b5aa6e282dc3b4d37743cc6e8d3734225a516b3326a4bd9a56f4d50b594f39a715c912a11738a2344a9864c8798e31a62ec7b9aa3922544c8d31c65686f8eb1a6628a985bd532c69897706d4a792a6d8c318a3547192e2347596238a0638f76b5674fc45cd51de34c11a265672c66e8eb0f708f18a62cb997f3ac1d676c8d375b50eb1765bc8b8f718b27e2ecd296f18aa797f1931763dd53734c93f571)
)
)
)
)
)
)
(br 190
(br 153
(k 6 19 0xc997f374629b6cc86d97a3951756cba9690dd2b6b18c72d65dc1a61833f4db1a545d631175a4b59ee0cd1ba5bcdb18638cb5a8e0b919a38d172ee5ac4c4a596951cf3)
(br 177
(br 151
(k 9 19 0xb33221c762c5bcd5ace1ca59d5b30c558988644dd1ca2e4a7b1213128c294ad8c753c6c56531428c2cc6f98b64cad8dd3f4db1930fa18a6c56519a0b71ba71d4f624624e09912ce6f97b33c05297a1c4b88df30e629b325c61c3945e98a6386243957f33d7702d4812e205958b19653c971bed78a12641dadaaead286acc598f2fe53cbb92e61c6fb125b83aada99206170c70498b0eb7831640986314df2967e863830d8719e6faf675804b96e5e9d63c46f9322feba8408dd18e2ac32270497342374ad9b60ccb56eb9873ac788b58db18a6fb1208b9bec385b2e66457b44c3245997505fc97264db19a37c18e0aa6e8b936c2d46e99e17f25c2aca597329ec99772f434a2d4cf2358917319a5d4758df322bd82967597a14b3acc90a126253ccd1ba37cfd3dc0e219123c6692e3241fa668ad374c706e98e7883c4c739409736c729eb1561ca1b6d7ae616e23c8987e8a137472afe63b2604d9b63942ac4d95a63ab60f139a2d425cdb31c1b615a2d4f131cdd06da625399603504c5d5342ebb123161a47125c4686d8b519a3946dc832dc14a3126e8bd69ccb0b5020c9118e1e49719a7295a678334ad0cd17a171334789c117f6947e83c4971426958936d310e50b513a31cf10d8902394cd37419a75cc70d193b624c198f25cb3ab61d72b64b898b0ec994609759c479c118a18a3565ccf10f119aba8234e51c4cf22d0b)
(k 8 19 0xdb3f41fa6497305d4db05eb123346d57563cfd59c69459c204cc9e517ac497534a7eade14b1a630e6ccd798364cdb53c0cd704289d73122e6d9898a9e60cd397706956f3126da467eafe1895bc3f57f1af1a63f54f5acf70bf8694b3b1e5dcbd96b2dc6e9ee6783145bb123f43125d58f16760c34d6b44c3746685c85c4fd2d2669b67b8c337c85829ec98c514e3346ccad8b3b0e14f64dd30ce67cbb028d4f64cb7a961423246e98e6d8598891b52ce5e8529920db132b39ba7b8ba82845c8ad33c44cc88ab31c28cc31b6c48234669750cf396c49b3046946334ba986d396531415a284b4889334528dd18a7e8c8898aea59d7b37d17)
)
(br 165
(k 9 20 0x2fe594ef5dcb796716945c1a9366c78c345cc3851b2e51c37a7547299e23e61830cc545c6dace32e0fe3b4d38e3226b38db156a7859c7b94733c1664d8a39868b85d0b91626dad21d61b66991708f9e35a4bd8eb30d6f1310e55a4678c582d26999e45d672de568ed5d444c1428f94f22662851cb78cb30e619debf9be1e913a36cc50ad969674ba9a625c1bd2ea674cf59cb996f1690df1a6d28b4af6b887bcd32b640a8e2d233cb89650538d30538e2264cf314db059ccf32669902a78694de99d5dcbf8bb97119ab48bf975382b78b7aca2ee78c5398716f2d2c496553cef0cd0a71be628c91963125d46757730a77a2e79864c3f99f15b1ba5a4704c5b26a784d8f32eab79b617a1474c4bb8e52e2bf826b1645c32228ece97f2f4b88e556c2fead9691e65dc3cd172e2a786b59d594ef0c186a55b2fe62d473bca796705099a2ec1caad98a2ca1896ccc199d56cb49868b8a795b0cd132b88e097134c2c8c53ccdf0bf9172de37d671752e659d65011e5ead217ab39652e26d97753cf73f41b12f462b0a3f41fadeb161e633c3666f82ac6d9de33db70ef63c47dbd38e8b8c18ef3463cc3f4798b56cd9728e03f5473ac7797a32ecca62ad8539173a61853bc758af2ca799931eebb86a4bbb620c51fa6d8d59a93a647ca38d89ab5dcef56d731772e61ca7758b37aba8d29bd0d8b1265cbd8f31fa4c4758e9aeeadade2621c533ad4af622e51c759fa1db1863ad473bd7106f9fa314715850754629decb8c2862585314e3a2e47d5b0579e6bb8614c53226656553d2f)
(k 9 22 0x17a3ccb98e51b62fe5cc3cc7e9977bd1706f95a0db204629711713bc5e9fa66845cdb19a8f8d4931098b265cc6c4f3386c48041bd62ccc3312639d637c6246f8c53ccfd17323e3861ca599890e51b67e8e19a532cc71e68583f50b1be1be79b2e978778f705fdc736c34cef17f0831a6374988d25c4f721645c919fa0f719e698508ed60cdf0ef0c497f1facc9711b10d33ac91b821dac29b61d636cc4b22246c183bc6999e1747e92334a669e60d336d1f53c2268b96f0c706991e7b8898f719a05c8b23949d36cdf09d0df44c6d8cd3cc37c5bc3cc698e537c13a7996b31c8b9b62e21a65e99a0891626d9170db1d307a1fcc916434c7042b9426bcbd2e27b9faa7ad226248c67c226cf9db37c7988592313b3ccc2adec496b25e030d1f624cb8d321648c30ac49e6b7ab6b3837cd29971d63dc7e8cb8fd34ab7a9eb281b6c19231a67e81f5392c49b6246699fab387e8ab5ac53ccf872b12186324628b503acb7b3e6f4989b61893267b9a630634cef2f437ccb8c9b8234a6d4e0992b8837cb12ce729fa1ee1de3dcdf5ad6903bc698fd36cc8b8235ac49671132ce19564c6d4cb87948d6959f2deb8ad27992f51c5fc728e98e099736a38e6d49db267e835e9d90b26248cfd5bc5bd7f30aa787b98b5dc5bcd39935c4b2865cda9fa5bd670b39d93067e8e530a3265fc728db2ce6156f56c51c23ead99f30644c769be3dc5b9672cab58c29171de5bc1622e4759be18e5c4cd075a7631c779655bd4f17133a334b7a8e7992f61c312f2867479aceb48669a132e1eeb78c496f1da6f84e9a50ab5bc5dcc28c2ad2b59e61ee2625a56b30e7e8d69b30f7226c286f8fd22e3cc76adec9a9e4bc28e60cb39e619d59c779833f46ecd38bbb1211737c70ceb1e64063cd734bc4bd675bd5b0fd5957b05fcfd1be394b886f8f32e2b3ad24bd75)
)
)
)
(br 78
(k 0 0 0x0)
(br 194
(k 8 17 0x1d62e864cd4a9661cbd8afade2a8c986dade2ace516a9796b0d69ca0ce8aaa5bda1a65aa7214b06d4e5dd6f419d3dcd55a42be332b783ad5f52d2f0a538a394d88d98d313f332729326f82feaf8d337a369aa06a8df16a8f8f734c5ba726e8f302f4ef45c2851f11f0cf33a294df1391773dc355131962b46f9a6b386258b5bc32c5bcb716f284192bb86f9676cc758b88bd372b486a94b1de6953367438c52d6719e67c5bd2f0c326233cdf6b55f0ef22e2e26cd1f3ba0da6a8624e69ee57c1a67b95f1de658c48ef34233d392f438c34cf718a57c7781a6b39ee9c91f3160b36ccc599f19e6f8b79e6d6aa619f1beaf96b37a59cc582b42cc50897314bd95f59c2be5099d2de62c659de17b59cafa3e1be2d42fa5ea59333b575)
(br 202
(k 9 19 0xce9ad1ca02acdf1e2728950e52e23b6b38893f5310cf23e3c573095064bb6b8b3a2e63c4b887e8c5674cd5a4b78266c59ca0df27272b222de35e1ee3ac729235bd7f1171bec583acd7adeb981de3ddeb2ce2856f644fd0729d61ee918b9ad22465a4ad6b448d089331fa1235dc7b98f2e647ca3ad26f43947e971644cd54c097ade2ecfd1be72837c66baa794e4ae212f1be7295a7b442c7e8eb18b2ee6443f5232868b85a46a9231a64a8c919a326335d514335eb89ee0957746285d0979d645c45d233f4b4b5a22e294919692b5cd58c5fc448ad8e51722242f6a193f6b5391aa18e5d4b89691aae682ea6f8d558d91037c9fb32b1969028655ade5dc31cbb9732f63346aa5e1d69f967665a912f22e37c45c6f9671dea19ca0ea3345285dd6927edaae23ba0b1166ec8a539436cf2bfa59c33452ae2ad872845ce55d42c44cb62c89fa2f63dc5cc64d775a45a55b6743f46f8d52de1be35436cd7ae60fd4bcbdb1625e37d430d50d21d44089519a2d4a1b62b18ce8711aa2d45c49f9fa3956937565)
(br 206
(br 196
(k 0 0 0x0)
(br 178
(k 9 21 0xbf8db23e24645cb597b37a4ec8f9ee6ec1992d66a86edb7324f722ebb850cef19e47c6cc65931286d6abe44c30e7e91723ead836d172ce19e32e5c44798736c17b28c3e99236c2e9d61c436cdd4bc0e31ee36c699ba33d992e21436b42a97a18633c5eb4a7b4991009916943dc8b86da5e6699622e2f65dcf71c62f633d2f35425e6a8b10cf2041b65a54333434e294c319e6e9be06799a3ad2f08d45c5ed6708330e6f9e61870c95dcef0db2e659cf703358b36c264d545c0824c8c9019334264b10c917a29458b7a1922ee1f46299a645a50c95a5710c99ee48c7595f1de5a5ad3f54b1af12322e62d7f23e22e47ce99b95dc61c988cd2f637c6acbdb66af9732d62ee644b39d10334ef1ee45d770c9a2e47d8b1772be6cd910df1a63dc8f8cf59d710779432f6dc88f9931d6d99696b46ccb48bb92f20c48cd996947d9952d7502cc6d9ee7e9871b325e3ac79ae60f36cc7eb2219a3664ecfd0ef1e62766c4b4860c83376d2b2e19a2241fa529ba638d8aceb88794b893b3f46a8dd1645ec5296918a18a19a7e8c18af14a68db30668df3153b6646d0638ef1d6978638639de7e8678dd37c810dd1aa4a818e77a5e3748f8eb1871d642c669fa354bd56c17675812240b064bcb49b633c1de33c6da5e858859c635438cdf57d3f04baee36c3c92318b102234234918cf6c410244a056a43bcec88a0ef234639b1255ad07b8db2542e9750fd0bf97b1a67e83bd7b335a93da5d5ad17b0a59b6c19876c42867b4f29fa234669a50d31ee31c4892a11ade84a83534afabd25e836c679750d2bb27b43f5bd7a4bd03357b2f4f69756b4a101be618b71fa4b837d1f1de174d32040c33bc558f724642c8123422825c598b71541de3cc7b9a61b48d25409f8df28c3e9fa19e2f661cbb92330c552044a84508590248c8d285990fd29447c0da3342e845664a114a1b61b49912a2f4dd0638df06f8da6948d14a2659931539)
(k 8 15 0xd09c919aea9ad0c397f16776c36c668392243bc75ae616298b5a19a1123f5a517f3aac99ad5c436c698112284d33dc192669de1a6324eb3f4568d52f5690eb9ab6ccc597f0fd18a34c789be12334d1f0f75dc64c37cd3af628e45d770716f4cf1bb3b21476eccc883354ea88b8ad17718a6587b97122e7e8b89aa5e9b914723e0fd1bea39431ed59db36b56952c4e45b89b2fe1ff50cc7899afe2cebd8eb3a6b4837c658c89713f4ef1d635a35a5e8d5b325c452c7597b6cd6900e4cb1fa354cd143196a59a54cd3116944c3ac0cb3a6a19676b46a8dc97a1e559d715a43346a8d334a3ad3367c28608114a648cf52c33d390678eb4e5a119117f664b89da7791f2261c6355175dd5f0cd1312be5c4ccad259d6b)
)
)
(br 186
(br 152
(k 9 17 0x33cb4818ac78b758d1737c1677b467a2e7190b06f8e351c979e60df5ec5a9bb0d547caf8658af8f11ca97875c55a2e6f8b88cc971224114b1355632d61aa39533171362b281e637c4f8da6283bc85abe62cb996520457c408952ca174c90812c431e61d671471e6998b3ad22be25e37cd2b1eb18a18858814bc2f66f92f16e42d6762dfd0a186d8448a145cdf06491736c6f8f74bd6312f02541d18ad8ace4cce8a9625e6c5657c5ad3341bea3848d1758c8f84bdb729637d5f0714c91ca2be408d52b4204b107998a204b294266b9a34a2965a4ad1023940d99be3c4ad51c394668a5be2b3b5a595bd02f8d696f2dc519de0c9aca48cde93336c57cb29de8b816e13663ac651ca585b9d557ceb031d912cab18af14650d170b5ac62be0db96728c972de146668f158cdb42c77a5e2b40a318e6dac618e7594b16f0be334a59de16f57d1732c0cd26c5b8b298a3c48f8a394348cdb19e6a97a17f5a458ca5a5e1aa4bcf31c648c85862830d471b6354164b8ad2664b592f3ccdf0b11b65fca1861ccd17625c5c434cc8b563956f0df30eb48668db50c0cd4cca13d62ac5bafeaf86455f037d9728eaf97136cb7a9638a5acf33bc1d72fed694b2040ba409125a42d259ca3b5a589c50a112e528b885fcab16f1565c46f9a6b1869923156a58b8ad26a8b53dcfd)
(br 218
(k 9 17 0x11f2a633c6cdc352c9986f864a863bc34c32c449de37db35a40b550cd3a2e42c9792358c17f3125cd4715367cc5ad21ee316b48a552c5dcd98bb8cf1dea5aca1b628663cf719eb182865a4b8afe7b8558c912e5951732c22c33e31c67b261eebb81eea184c96e3145292e3c4eb58d2f04a96e2b4cf98b11758c3126d8eb1a633e8b8ad1de65832667831d4318a2dc789d6b186dace2252f6b4bd1690a1a2e2d233cef216728389aa7741dea99430448cb34c978d89671d6a18ef52c2ce62d895a42e2b2b4a5eb7a33e3bcdb8df17f36e05eb66c9ace1ca1ca2acb11126f97351c326bbaca22e37c64c71aca28e316bfad21ee34c7197f18b1b35a4df59d4b0798f754c2ee7ba965ac758ef4cc2fe59ccf9b612359ca199734a123326b3b1e1932ad7f3dc0519ee6ad9336c7290b1d6978c98f71a66fac67e83146a834d671d66f86a8df1d68f9431de4bd4b0ef4ccb584b82f46489518ad284b8db1be3ad892869792358ced)
(br 236
(k 9 21 0x5d0e233e64989294164c566445c919ca33257dc5036923122204588e51741ab5a4128e51862ccb1255ad02c6a19ee4bcafb326a8b1b1615f60cb799f18f54cb199b0918ab25e2deb2b726959307b93360d8903dd6363c3ac57d8367ccd8978cf33ec99895cc11f28ea1ad257c50c8b8cf2beb1b2e14736e7e8f11961471ee558b2a5e6cc35eb195328e47c8b075c91ac66cd930628fd25d8f2dc2be978918b196e6b43accfa5e2c6519b62de7e942dc863cd9aca0923f450b5a3948fb4a2c6e487591f0eb14358cb796ed8afe11f54c9991725e5bc2d2b292358ca3b165e81173f46ab16a994b2de595bd1732966641546940a9fa4a8b10d29833dc60d2f0c505b9eea1aeeb182864bd63162d88a137a6e450c40973316d6848d4312a2c4e55945fc2e4508b15a46797357ccd0a3afe62c8f8c59171be316a391f2e6a996f11758c13e32c628bd23ebfabe568b797737a1decc875847cedb327557757ced14b12f22eb195f39a3b43a67e8d30758cf284ef31645c0b786d8eb4bccfba66bcf72167e9cd18b45d6312f2fe186fe9ed39ab291f28e2ee0eb3f476b5e47d5f1391df25e7356328e0fd6bd5f23eea97a23e5ac23ebbabe1d622ebb8b7aa62e630d650eb57cfd0e28a53f4ad3da23ee683bd5305dcf6b5e3ac648aa6955f3b599075ac647c9c81ac5991f162a9b7a1622641a6778c71bea98919af18e37d631667e8cd39591)
(br 242
(k 8 18 0x1a717a0a1264e59b917f18b284649fa3b4eb16f1af58ccb9432ca918d199f2c60b2b66d883bc8b996728cfb325c57f050ca98af45d233a65958b5a42d25b92319a5c4ea8b7b122881fa2dc5eaa62d2b892f422c586cca39cacb96f2cade83664bcfd1cab182de63d6333e7e8f31c60b797f58ccc897066469c1ab1b3e7e9ee47ca3a460d52e25e8451ca67829c5b8c72be54c5998b2f4cc9d61711d62e25e88fa4625489342768af82a9a52f5ed0ed17a19a2f42951723e51d237342725bd531470e5062b396f52c2966856714267c728391faea8a98bda963ad716f591)
(br 230
(k 9 22 0x3acbbade14a2eeb792345c246bb85fcb9adea19ee10b312cfa3e17a1b6c486294316e3f4eb1a73221923125299e85817a3ad6f25e7e8d31aa17a4bd730332529b15fcfd6bc1a61f4644bf9667e99a0c997a334b997f4bd433dc3acd79430a519e7b9be2461be25c91b165dc5dd4345d6318b19a2865dd6f51c1de47d8b08b8cf62c3f57f5dc37c1fa3356f25e25eb99af0c49b6a19ee07ea46c594345d6352c0c745d9316e22eb18c498a3342c63162c62cc4c962c89fab882c651cbb94a624b88978a1644fd75406192a918eb1891f4b11231421b44b98a0b99173f52319e66b5a2e2392745ad1d558ced1440d392f17ab1afe79c32d733227588b99719b0779dacc9a52e26c48fafe14a7549791f6457757c6ccbb8c59972fe2ee3adb903245c8951546299ad882be3d664d2f2f46f8aa0e5911b46442e94ab28362d198928ec19533262be594998a595f23ecb9935dc60c3ad5f3260df23ee98cb2463dd9767c37d630b299650cd28e29233f43bc2c651db9362d78186b295f1de395a350cbd14333e58c67daf6b457c7dca19935dd7114335e27d990cd33e8fafe15333e58d1719751c8fae613e0e52e2b295326627d171be2ee45c5b8df47d8b5a4396bb9b33462e223e5e8d562c5bc3f4a18b762c1dec597a7546a847c6797a3545a5716247682cca397a39445c5dc8bb12c591f645530bd595bd)
(k 8 18 0x2841de2e4bd0a21846f86f9393543486a9923686a85a97b0df22e57d635c43dc2e2b19aa3bc5b9392f458c952240679de47d390d29126a97a17a72b421de3dcb79650a99dd6cd4b038d5f0b79dea9aeefe836c4bd9f3dc6fac61633dd230a5016e6d8c73ac69bba22e2bea58bb8d32be45d6375458cbb8d37f4bd0594e99922b46d664a107f4ea9dd25e6bcb99eeb19531be3668b9661b325eb184bc45ddd58d9333e09f3dc97aee16f58c7985bd532fe7ba46b383ba6da2e58ca98759be29677b167e8216918da0da2844e51f3aa5e8e57b43bc99963057c5b9123bc648aa6940d32be48c4199a11458c9516a1e63bcad22416a36942325dd66422616e75a5e32c0975dca596b112ee9de5e86ccbb8ef2c6448c95c4ed13306f9fa3342dec48b7a7235433e63cf71773bc639fa47cbd05cb122cc8f90b5c55316f0759de33c6fb5e1fac591f07b96f1be7e837cfd3956752dbd)
)
)
)
)
)
(br 126
(br 200
(k 8 16 0x6d56716679469daf0d8abeb786655b3965ccda9ad2dec98d796f33274cc5b0e0b9b3261c7295f4fc332da9cb34e5acbf9e51b11deb78b79672854f7b437c8b87b8b31b31c63592f199176da8df186d78b7861daf396090f5983115e506fba630ca1075dcb64caf96b62d631733ba36679464d676b4f4a961860b31e4a513236a2244b8c31de17635e3bc4c86536c35e6d8ef31c184c30653346994229658c7b84cb6a30cb32f453c7782f52f326a58c99171beb1b166641f41f452b5e14a1f4995c5a5)
(k 9 19 0x60cb5a9e5d8b59be1be50c599731d6979770dd96279422e3bc9dafe61c61d4f6b569064d4f6653f18b0df50d3917352c8341b63dcbb98727e4e5993628044105a4a518a638df1e5a517f12f296175b13c217f64c72cbb99727e0f720446a72d88bfb4aec98b03162baee59d4b0dbc32bd93f6f425eb7828cab5ec3bd5b27e3162dec7a720ca18426899695fd13f0cd2ac7b96716722ead8bb81d6a190274d2f13914358c69b660db1ace99bb2cead8b79633a6246a1c3a0b3ab69c96328664cc5bbad5859d2f1ee1832ee6acb9a5e63d630cb97b2e6ada7e51827ec19671ee9c8b9ac62e658cb38c59732eea1a5eeb8dd96712f784b98c5bba22b3213916e8587593f29637455a5e48c0dd36cc1ac65ecb38cb20952d1715b18a374df14b2724fcef3941433dc728c31de07f1dea198b764bd0c99231b4cd16a1b66e81de5e91212e3ac811ca1a64c8619ba2d5e10758d31de5e8b51bb028a18779ca28c9793f1630c91861dc72ade6cdd766452c50c31ea1a5e1fd6f27e0f752cb393f5edbd6b5a9058a5e5ec216a1b3252c32665cc5ac65ec2ce6bd9352ddd13f19358dad09f9be31e2c4b39dd52db505a87d3350a9ad69463c3dc8b8b7a4619916ab79a731e7597750c0eb1de97a96c58779921b62ce6f8ef56c5bd7b0db1a72ceada7e0d8962a5b6ade8b7850d6f62c63ccdaf631e9f811ade9c5356b793f6642c4ccb6a352d2bfa402334d6869cb7967316a593f1a5286dab7af882ee65cbfa86589ad5a571)
)
(k 9 20 0x694694e5296e6b62016eb1b162cce99d6c88e683acb7b9a245a50d292e67b622d46b458c0822ab9ad88b53952f1a52e2033c128e5765cd6952f3ba2d4cb1ad0d699325cb794b1de057c5b9d62d5af0eb5bdad695917b432209950c19158c42c75ade9796939432463bdae6b622e8a5b7a5ac22e5b93f1633dc6956f25e50c3062867bb4ab48a196b27e5a439a2096b695bd354286d687a4951ca7d4368735a50ba795bd05c9ca1d7029bd6b5a94e46c4d48bd9732ce5acb78d36640e2d88d51a94e5bd14314335a262978e21432d6cc9a926438c89a725a86a4528e222e52c70c758df2d6da9c52de0db6a43ac6f8e36b53913916312ad49ad6c46c4a58eb734992d2728b58eb063c52ddd4bc6586fad64c83f8a3325b104b93252cb51aac89ba17126248dcd1ba322d6898842ce52e23dccca5e5ac2e45588d1626fac661c1b7775a95ec50cb38979432eeee83bc3f869162b8b9a6454b0a18d99e65c45eb9ab480bd5ec639bd6a42966f5a96c4b4bd21a62f5910da39a2345c88917b3ba58da916337a172e6b62645711b108923ea58a5b7a1e6c885b9bd2c5993541430df1e63bc61af62d48d12306f9023685c8bd16a1b452c8d76424646942375f9047caf902d8852c81394286c98d99235edad17716e2d4fa83bdb118e18e2beb39435ec8908f92f1debd942ccbba2fe18a6388f8b90f2d8b9a0cc96f5dc7f30670c6398b6f5a94e4cd)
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
(br 145
(br 139
(br 113
(k 8 19 0x16e5b446a8e564be96b5fcc78548cf1e6354ba8b696e2f2604e997533a70cbeabe18663c2d46193e1dc4385d4669865dc3266acbaada38664d5927cc792e17533e3c5ab386af84f89731e57d6550c5d40cdada5c4b499a2e25a8b8aca4fa8633d530cd1aa19a21c2d2b395927d6d1b62dd4f09932225c19f27d432f633c644d1abe2dd754c4604645590c916232c32c4c9b6548f14d419b33a30c971771866684f9e636c2e5650c32dd4309717216e36ca91e29a866cbf93e4c5531fc09f0b50a967d435b42b478a6a29c5b49a96e6485485c5435b4538b133412a4f8a726a6a9eeab817757d872f6594b6a8653cbb)
(br 121
(k 8 16 0xab83342e625437ad2d69c12bd4705bd5b12a634af16f33455a9e0d4ade32c9704baca6689a96519a57a960625652d25799f52c559311652d25b455a9e5187e96d0af5f42bc4b99f18a1fc64a6a0fd2da76d4750c29cada9e2fa28cb285949a8cb3f46245c8cb5f4594cd0e6a79af33e1aa5f46695ea5808f2ce55caf2fab6a8e594ac95b0355894d4b4a9e29e29c6485493525c2fa9a95ea5ade6d836c668cb55cba94f28617235465a965ec989da0a328605f1aab6a8e16ea7aae0a92864ba965ecd1)
(br 123
(k 8 17 0x36c2dec68bd05784e1a56d3553555c1521665bada3c46d85b97b1130af36d571693aa2f44daea6aa8e0c4aea6144693535454a962da33e16f23c23d7f16e0bd26c5b97955c76d675b416f15e5eb362dcc4afa6d8674db2a659cdd1752ca2ae136ba9852de31661d652f45bcbb185324614b782f458cbb23d653548f8dd52c69cc4836c8f3545c5574d4fd0324b28a51e22f4b3374172c484b3361e4334bfaca6d81e4db0cd594d50324710af594db08b17617665cbbaca6aad20db55d870c4aae54c2e266acac085186fd651e2b4af61592e21e4508c936c4f8b70b29b66aa6a2ca67cab8334f11922ce3262dc5d8a31aa5957f23eb49b6ba82e45d85d9aab28fd0d515a3453552d43)
(k 9 19 0x1460c51aa1fc76a96ba96b17917928c5e56d33e2ca62460cbe9652ec0d511e56d792e25d8519712dc64ac67e8cb0a795229e23ca30c4946678c9079162324af0594b38cf5f4970a915e33ca12dc2b653cce92e5c4649fa15b2de4b8a72be2dc3243c95e594d555c0af595891691795955f16528c0f2564e50b898953ca315f30c274af4d4624518af152ba8c497518a6149a9aa14632c4788331229ec9864c3b8c32f4668ab5f41fc4396331219658d5f37a62d750a11561c72ae76d5f1a95bc1895bc8f62c5e4ad97153c9706194f30e5a43085d8ee4786a46697a2a5571fc1761a48f0628d51622858953ca30b784f15f20c971522d21dcbb14653aca0b11523958932660caf85d9ab0a317a328658c31463c8604bd1462eca15941562644e92e2ec33a6c4c9aca5eafa0973362a45199f325714d4fd52c146b299f05e8b72e2274768d54d5572ea988ba8beb122c425cdd9cb5b40b7674c4ada64c2f22bd9f04b97a3c6624cf8618be97a57b82314bcada5c5573f41fa1e21e5575b455d313545d46aa96a382da61d9303c466ada594a31653f47f17508f0f25d4a30a31ba3356515f2ca6aa3e1ba1425196e17333667c5b0fd17ae199351c1863f8af11e64c9755c32eaf853d6914231647c6899a1766041bd5e5df1695c54f0da9a96958f3f46eaca1575d55914f0de1b15944d99f2b25c5830fe17930e624ac9711fc57cbb23c60cb38bb37a2f4af4d54b50cdb)
)
)
)
(br 143
(br 117
(k 9 18 0x1762644b9772f6ac9472be1591864b89f99d31216a17ac69327b86745ea7e162b78c35dc6746d8a598647aca032e69c8b264bd1763145ecb999e17a30c629b6ac9630d495e33a6a4d336231472834cf718d564bd963296518539632de52cc314b23c2f450ca59462865bd6d11e6d8468d32be29628d9733d654e45ec1ee699ba23c3756d6140a3594bd1da5b41765ead20ba05dcc59a728cd31b69c87b2f55926219e57c61c7b87b09705192e19d971ee9c97a23d4b28eba8368e50b52d25e85643c8cf6746da7233a61dbd0c923c0af2f4648c350cdd04c89f36c2ee648b117a7b8788bd1b6ac8548bd0c51ba27c644bd5643146e8bd36c594bb8db1462e4f74e56d0b699e3b41ba345431b609d36c54ada644989862722b24e4c8aca5eb1a09f2ee36c2d4e52f476aeaab97d0af0b48b951c23c4aa96296519861570abaca1a46f52c13955ca196326cf709722c2ca7b92618752ca78f728c5785c8bd14e1ac578a594661812e4ecf71465e93e698a59ba16505a54b2626292e51c9d986588a794b06743f9b33dcaba860972f43dcbb15230d4b27eb282d2a393f16960cb115727e5a4f72c66456d324fd)
(br 133
(k 8 19 0xd50b39974fcdb2be56c28c334e50d11666a97115a33e594ac8c482bd99564f11a2395390d98d9aca72c5796e0f217a0cd2bca11c11e56d4e4db55c56c6daea13936cba95f2eca982ca5acbb96e1aa56aae2ecc2a9e4c45bce3864dbb55c55d9706683246d1aa3345e95eab8bb34e0be5bada066aae578bb16ebaa86051879355571760a1322ab9431592ecdb262618fd2fa16e0ba96d3225bade2cab18c78bbb7673cd3ab60635995656d2f2312c8aae9c97d16953cd3)
(br 103
(k 5 9 0x214a315e5f459c4d99f1652b2a5869ab657c3145c8af17a15eb2aae157326b29752dd39)
(br 105
(k 9 22 0x2ea5ed4b16550c50c9f2b25d8b29720b2adaab98f062d6918f062cb1b1e316c391e499bb37e16a37aca7e8ba9692722b5570bd957594ac9aaa58c785a58f5d4378d534e3da2cd5754c5b45a57717916f2e2b6aa64e4a5875575175675590368991bc4f8ab9696d4634bc98b72d6550c025c9f5bd43594b1a765e82eab285d44aaca624ac9aaa58a32624ec376baaa6558518d51a155c5b4ba82d2da8975dc3997aa18158d52f6624be9691fa58d3b2625b8c99571652de18119a16ab6aae25c33ab2ad2bb8a9977126cfa864c41fab79594ec23c6a953614c90c319a2eaa38af29e0a7b0e5e4c4a960bd15e29d4b28e63476aea19ab69aa2ae302244a586e94f55c14f55cdd2ea5baca33a6242dd750ae1c5690a99ee33668cc994f17533e61cb79932bc17a2e49b3dd571875a417cb75b5430c68cd2843c9a50d294328c2dce53741463745789b0f2644afaae2010f2c68a35642ce1e55734eadada0a3374b698d6142be56cb3b8652cac8768bd2cec6aea9c8669935f4db)
(k 9 20 0x2da2b58d17667ca582ecbdaca5bca994b50c27250d6d0ceada2ccb755cbe81323f43f56f50c2ed4b0a194b2cc98aaeb282a45d96f50c74cb58af33eab9532c6b69926e805d234911fa2f455c5899a33a2f44a9460a350cc288d1fa17a2549918d14a4e4832ec1392ec498a350cab9312965798715329655aca0a21fa624a1a9654cac854d912dd7509c97a6644e5592ce58c1a5572a60a66cc348ac9769fada6a83663353f29ecb95f3125d4a38ab8c485d9932dd6904ec4c9ee5e8624af13e3445d9ba0af55ccd0ba97a33419d132c68b628c53c15caf55cdd06915e5582ecbd1ba5096eb2a8614b2deac95b2be6246345198936a1bd6a4dc85199a6b46058d312509a50f20a32aea18688e5624af899375654e415f2f43c8ed4e4a38a5a6216e28628c5b99a3442dc28cab8ca5e8ac9530da4fc2dd571b131a624c394b2ae519bab29aa19f29e9f9752de16e2f5690cc99f5fc5fccface19f4e56f2d257cad80cd2bca11ba9c8579692dc0af6253967d570b753c1621d4ac8bd19a354af075ccd936ab99f02bd7f2e6ab93f564b49ee0c9936abb4e1693dc3dd6f057942ab96ea181aa3345baae5a4af51dcb0d68a915728c5d8c54e4ba8991750b39472bc55ca993f3dc6d354790589650ccaae6aa7ecbada03dd9f31a5ccadada624a5a722723b45b9535d5850a15f4db15f16e56ca18668142375ab0e6142594ac87928d6d4e4a99752622863554755c2b69c85a4b7132b78a19aa5d8375650af35466cbf99f30ea1a965f4c3)
)
)
)
)
(br 123
(br 106
(br 163
(k 7 16 0x19d1fa5a41d9224334f106796e655735a4b7b5a0deafe5b8679a61a659d9f0b75dcbd0bf8d35a4ab9a52f6ac8a18911fa34a31e5e4b3afe16e0e35fccab3a6cd43312b482f4b718f33478b0e1e26742d24d8ab5bd7b1672b235a5e4cead231eeaaea029afe6d8cf1c69f8788c886691a37436cf12f5570a195726c2ce5a4ce98727e55dcb36c499a2b6823434cf155cd28734b6aae724d2ab262525)
(br 159
(k 7 15 0x8f26c5b9771c633e6dada25465478ad20aa1793320917344c8db172ca9360c68d117adc9760b21b4e35dc1b64d977176d9a86b28b682aacab198517f18b2ee5ed432721692ca6d9faa5812e4d97750c6345ad696941a350d690da55db32f62ae17667c678e322c1766889919a1b45885b8db19a2ec5197a2b4690459361465b85e9b638c535b42ceb699d61559)
(br 165
(k 7 16 0x3f45945c8bc9fab381cf34d9737eb392511a5944dad25ec6ccbd85c85e9b64c49b2eeab817a625652f27e892ad21a6bd89895969c1772f4568de1a92ee379762d26da863b671c1365e8c917269aaeb78c29130e658c4d8624fd28617a9a95936c6143991338d7f0bb0bb9832eab49391570a65ed590dd5954309b2347b4469652b255d352bc2d2b397b2fe0bd1a2494674b2a6a4daae05d4ad13655cd32f4688d22accf)
(k 9 20 0x2deb698516336cb38b68116c5855b229a845adab78dc85b8d31a5672eec6862d7f1b916d31a2dc691a6b39462f21e234c36c5188d33663c69ace34e5dd790c79792f4695b44a8c49790fd59c3c82dd67375650b78d22fe1e2c69d53925dd9d0c6ade58dcd0d30d319b0ad1e2c8b3a13823c6d97a2dc695b45bc2356d1e536a6259116f16f2bcd9ace39a9caca9aaae2ee5fcd78b75d4b480f2c699930e63c59ccf18d3326acd69775bd3503f4bcafe63d392de58cc689cb16b285b867ccc98d5fc1564e58d5bcb58c6aae9aab208f5bc559b32d62de3c5575b4b4869aeaa98ea86f55759459cb2ad25d5310675252ca6356f06997b49569059cbd1769a8b71469c82b45c8bd34c674bcab25ec34c458cd0b71a6b785e8d114667aca16f2f4fd059d8d5bcbd8588bd05eade6986449b33c519395953555d3b0b6ad25fc9a84c8ad047b3e349b31731b45b40d10f26dde3674d99ad31abf8694dbbc6bbad235e2d23c42b4c95fd752f6ac817331262d7f6349502dd8d13670d7f0ded999718d5dc3723c831a334b70d24a86d0db1765e8d15fd6959404ab7e61c5f15a5786eb5e1066685c89a89b0decf8b72fe37e2b2624f11ba12a4d47930e579b60ad1922c4cd0952e4244b738c564ba83c44d97a2145d45e8db3345cb3e69aae26a05b8d22bd892eeb69750bd0da4d4634d10d1624352234bb976169244b71621b45a4cc99a1ad5a4bd0dcb9a6e92a17634c12a2f46eb7211a2646e9362f86d8d365c3c85b8d35ad9d59418759c9f1720b63f4b485b49a8becf8732ec5d4b716936d535bd43)
)
)
)
(br 103
(k 9 17 0x5a8b697d1c5132b28b693537aa997518411e458a10692da6d8dd0184912f4648dd34c578478d32d56f1352ea4285788f1a6668a595316e62462cba8b91ba3341325d4d99572f46e8d8957334d334a30a52c5283759d3445cb12b28c98df965634cf86658d16e3ad6f2e6392b582e8468cd93e5acfa8bc99d594bd05d19acc84689f1662e4578b73443321745c8d10d2c4b92ab83ee65d8f16eab9732d659c564b3aca1d6d6a7e1991a2c48bd2cab1ada1762bc5b9029a506daae2356508d1cb2dec686d88d6f55305188f11acf89727cbd4d5390cd37e0cdaae9c96328e54d6d08d0baac6a994b1a11395b41925f5bf0e6ac6a99894d454cb1aeaab9a65685bcbd15a3340533ea468ceaca19a2f45b96336d6d0bd322154da8ad34c34cf104896617434c7548d0369a64f97a07d3c4b115a9aaae19b5a4cb9352c62d22d4758d15bc36c2fa5c8b517a2b4d30b797d2f4588f14d5574ec15ab49651a716a3ac5a4b2ace06b2f4594b916a2b55734c2ae2ca4c8b12f456a6aa586d883ccbb1e39ab2ada52d3f066d6f2ce55c4f9a616734c758b10b797a3455727eb698951d25)
(br 100
(br 126
(k 8 17 0xceade1fcbf8af064d7708155c3ee479cb2aeb7aca5fd4b069ade55cb19854ec2e628623c2792e28d654fc1a75bcbfa9616f2febcaa60c893e67cb796534c57aae9a85dd6f15e15767d69069b165e4c885ead212e72d6f2fea5aea0ab9812deb28b29a65a45da861765fcb7aa658d6d076cb98bd2bc558b488f0f64b8835b431e284bd18131e55cb7ada69a8e17a2e62c4db062c8112e4787dce591eb78b497f1a654d432e613e9d81fcb990613d3f5945941e4599b616f34e55cb891e2a65a4ab8559066d8b751cb18548bd16629d3f5b4cd0b6a8e4eca585a49710a11a5d8d350c5bc4d4699a755c55d3f0d358c2861d8a354ca5855d6530a52cba90217f5949a93b25c8f04b8990da66454852c9f97a66454b7214b6a48159452d8505d4bd5a433ea3aae5945bd3f30a58d6d284eb059a7e6044fc3269facaab8aba762cab182ccb7adaa985788b1262b45b8ab51c15240a96614dd)
(k 9 19 0x106a185ec75864cb7b9a2bd5734a56481372ce8408dd1c433a0da694cea865e8dd26416f34c668dd50d6b04789533ab79dd2b20b7bb2685432d25b94b055c81172255432a666aea1c62ae0ae20c578be24cba8ab99b09fb7ee28bbaea4c96f15733a7b4b7acaa19630b996e67c479692dea9816f1d6e99b91265bb3a0b79d638cb75d5475b456433eea9a52de5959d0a915e2ccb7ada16d3ac07a214418af0face8bd55cb196e9a8758df8b12ee0fe64c299711a15dd5705d86d1ba36d3f15eb28ce8674d2ab2b6ad2a196303f88f2d25c5c52caa98a1a624ec34c15e2cc6d5b4268d89713025e8bf96e58d3506d1521b65e855c8f33a564d3262ba9460a915e598bb9a61532eecf8ab9772a6b7a860b355d7f0f68a38e28870fe5497167c6758f55ce32d62ae0e29525c55738c538a30bbaae2f4b74fc5b45a4d7a862da5e42b213e15d6967c6856f50cd31431572d26b4d32c69894b5d40b8977674c08c796f302b6aae69a6a56985)
)
(br 109
(br 126
(k 8 23 0x139262a98a9a8e29658cb383083f88f19ab48d1967047b465bcb3a964bb362fe1dcb4827eeb96950c3d86756f23cc38c7ace5fc9759459cb282a56555c4fc7b29c518ab0b794723c378c797f28d532f42241d4be95225c54cab15328417f1463f93f06b1eca11565e96628e4e4142a1aca28e2acbd2bc23c9889711229651d7d0a23522a4b68f210625cb8ad22842741a4a71460b486f1d6c79a752c9d861c479755a54725c20433e26d6951c379352765597a588a597d0ea2965584a95e6e8b48be8b13a25955716512e5e89882f2b2935284a39692f5532dc5a4b79710509350bca6a1d6a1962b7850895156668254c393917c5593e272c783ac398cf93158ca15fc286b296d3755316f4ec15369c2c5432c6b78759532c6bfa965d8a98c9a8e16d272334a112a5989104499a5b85949f089334bb0b30e267cc787f2641fc5a48f14614726acf87f13963d5319127259c1a49d9575bd652f4d3)
(k 9 21 0xb89752da2ea588285d7594a997a2a61423c4bd1225d85097217a1523343f9ba04bafece85714a62438ad21812de54ceb165634334688bd5a56d26a0d31325e8579ba33a644cd033448b96b29892a6132a39635b434cc482e5652d29dafa0d32f458a6aab80bd59434d57284b4a86143335315d4b7064d654fc9a8af1812e20588bd23c5789f0f2ab9875b417a374c0afeb28ab81b8b7172b28bd4fd4305885cafeb49315d4a3068827c6d2ca34478aae5656d0a1ada63c17f1469a8d3564675572dacd8518ab1a65b43ac698b714613f31a6e451afe23cb38d49b911eb7a8658ca58c68f68d61526348155ca134ab282ce61c5f2845d4c69a6614784b2a6aa997a0d16242f44cab258ccd817c610eb0bea998d34a0a90f25287517a5185ccd28612f436932b29ba0f150c50c5baca1675643c4ca991392ab8b72c6b699a9c817a5098d19a19a3cafe2e23456917919b1cd5956d1690cc9425a56533ea197d55c15e174588bd55d350b4854afa19ab2aae9d8a196d05a543334142334b4a865e87598d2aeb6aca9f85e4b69391a64d56558c1d6bc9750beb1234d692ca023d6534d8f15e28640aae0cd594c7a7ea586697d1d62da4d425c6997a2c634cbb67c33e9c95726a52caf05a5432966693514327268825d4326a2ec5b8ab2f57f5640ca942a197d0689621c161c63d9d166cdadaab94b51d25)
)
(k 9 22 0x518d634214657a869285d0af4e411623cd4975052ab8a1a8e1362dc1b4d489923c62c3688f6b4296564b49751594e48f2d60fb9a94ec4396d2ea47aaecd851ce399721c2725d4fd58c75aa62da11e54d755dc1b150c990b71329293904b9322dc2d47e8951562864e57507e47b96b28254b8b521432a5750ab94372cbe82dc615643f56951c22c1846d1525681dd432b22dc9727c55ca183f53554c27c4b8ad1b42ca5c46d6a413e1b4a995a4e48b1652b2153296488eb0ca9caea2fade1322ea9c9471fc28623c06f23c975d56917728e13b66c4f8ceb9ab7ab219336e605430efa86b7aa658c0da568b6aea336116067284644be981264518ca4f8c2125132b69752a55767c1842da6446d15a548d0a725d45e423cc99775a45dd750b387e932734c58b38b906a5a57523c08f5dcfd1fd651754e41cd132b28b3a6a3683f5655d4bbaaea58c89692729d85a4fd052d793f5351852ca26459d754e55306b4b39773f5751a716f152abada2ae92a8ec79a60a19595b5392fa11a11e4f93b2961535d4b6a7217555c5b4ba9535bc3fa86699e202cc6d3da2bcad33a4fd6d0a916a2bd651a52e60da634d28ac89f2ce69c2bd6b1dd352bb99b55c5dc469ad4fc564b9aca58d6d4e4356ce8bbb1659c3d8a33ee0b31a64c8a32045fcbd96f5cc33a1b4996d4174ac8bda7e1532b44cade4e56d50cdd033a54cb3ada62cfd0479935dc1fa47ace55c69cabadea58a39594ec04faea63492ad25659f16d2ca1fa4fadea1863d6d2ca5d5390b2847a8e4e49dade1fcb734ccd)
)
)
)
)
(br 163
(k 8 16 0x9b2ee2ae4947e8a93ac5e8dd07596227cdb09715236ce31aab685f4b888157c67c579a6102b685645eaea2762bc2fa5d5711ca75962334b703495317a759b60ceb5a0eb44c0ba458813343ac69b1255d6d1714c48d3a20ce9572de3357b5c4c48669811c915a55cc4902b68468971c95b4d12c419a6245696d2c5753cc0f22dd7527e7042da17269b5a344f30ab1e6089144488bd5d5131e26a8698b3102344b893f2ea52c19d2faaf8bc9a6ab857860571102ab9755b4e31570b704d8a734d6f0bc8d2afa72d6f5b5590a9ada2dcdb27e17a29c5aa96624eb494cf)
(br 159
(k 9 20 0x9c99a2d420c4c9ba3545883742c45d8a95b4c902358d25c589aa7185ecbca721391fcb28cb162b68d50d523412e5896e06938e59cb2ab22b215a22ccd2ce0af166568b738c688588af3c42c466868ab257cd519318156466c6aace1aa394b899ab2aae0ad33e644c08f119aab855cad59c354ceacab58635590d516e19955c6b5971a2ac8bf90e28d6d2f29ca166789c95f0bd1ba08518ac99635b4578172315575b466a7285855c35881374b68d2ad215916f3262d228d9718d59d6550c6ccb68669630a91b333565374288b2ad215250aae15731ab2a728596e6d8c096501e87f35aac8db0bf97b56465d4b595390c38be1467b4ac9ad16a5b41ac674951ca386ac97a3142f4b68dd2d26daca0728b50db2a49933ab2aae0c92c4cb05b46b2e66e8cb0ce85aadaac99e2540a12f4abaca27cdb4e4b73ac0d65ccd295967411ab3af663415e4b85683bb7e354ac8c8acaab8b48af07195e4684b59c2d21915adbf2ca355570ad1aab3a9eb686d4b5b8a2b46fc6d9912eeab86286888113258871aee2b5590289a23ac6d8a109c96ab68ce8b39cd2da674c89a2314344cf1c6468784b99a211a9c99ab296e79842d3914f5ac798858b28ac8acb26595c51aa7986a859ccf1e638cb8ab2b58b39a70f31c636cb74e4b195f5b5851672d66446d81aa71b265ad65193193332b298d2d6254c2af218a1b62a5792ce2f2b296b5c4594c69772d6334b6ad210e394588e30664b89ba64425d69594db019ac8aca6d9e60c536c4a9d6ab855ceb1aa2ca5c4b486ed6555cdb58c5a4718950d79ad18ad596913e2c46e8e336c66abe7e804325c5399aaf8db29e52c55ceb055c12aa79632ae31946648e519617a55c4f9b608d25416a5899233c3f4db38cb70dd967344578eb1b60910ba16a668a3344758518a136d4f02c5c12dc5c45bace6794b3cd25)
(br 171
(br 133
(k 8 18 0x7346459d16a2b434c478b333a0f11aa56d8f0a16546459d2be314cd0af8c56640a1315993c4718d51a2ac83c4b195f2f46887919a19a58c3c98a146114ac8af674db5b40c532a2c65eada6daf22b22b2734db59474c789970fe56c3c57106a9462bc3c451ae258816ec8946dd93918159425cb785e82f59163442ae22e2369390ce9252725e88519f1a662ada6d864ca31e20c534c78afa0ad34c648e30853c5711813265bd650c9ada3c5d703546115a214d31e2d797359c1e2bf872ae616e344eab221e15fcbd85788b5cc755915b4ee87d0b69913da698d5070db7604e52b432af69d57341911dce4b3a2d65ed670bd9712bc2b4d36bd8d565351651467242ce64417cd99631fcd30b6b92594a34d4b8aa62d6604508788af0f13143c5712c417a3c4d791e3140dae0ada6d85acddb921e2d986d8a31e21bd6cd915c4d7ace2ce6ed650b3b1a5fcc0ab2a7975)
(k 9 17 0xc88c94d4a319a52cbe97514b2e25b44e5350204a7ada26abeace2faa59756245b4690ba98a2dc4e4a596a2e44c49c99ab285389c99a3b44d4ad1460a74e4b527cd3066ad26443356d2ea70433a5b4c4b2252c0f5594d4d51592ca2ca9c826ab886929ec985aa725f4a30b72da1929a92e0a30fa5ec9aafa25d4b34408152c9cb3a5c41664e4cd296698b704ec8d2b24b81a6b39ba9c83748d0dd34ca7a961aa494b88f31ca66aca0cd296af8669251690d2a59892ca6982967297131227cad53c5bafa07d2bc5c8c915a34c18d59c970af1caa5aca4e4394648b71aa1623558d07f12e0c32a62c5912d65ece52b5594d438257c6d0b2ace4085fcceb2a5955906a88d1425f4af2b22c415e589e29a95306a8af59c588659e2a7ada06995980cf79db52d7538c1352c4970b294b162af82c47d4d4af16e13e34cc4869a725f43147d1750f25f45c9da1922c4af0314a5aca2e8852ea4e4b699a799b616e2d42deb28f12c45944d472b1a67c9c81975ccb2a6ace9715645947989952c1cacea4a46859450ab25e4314c88b89594d4cb165165564284b493536cb719d2e22ca5b8cea6a9297a29637e4957905b91aac8314ddafe644394bca96b285b965312a78ce9714d57d0b70da19116e588de9921b42dc5197ace8468c331267cc519d0bd1a23146459d09f7255916513e6da7238274ccf99154c6247057153d6d0c91b652cbe9da00697a624928f30da3b54b5d4eb)
)
(k 7 10 0x3cc4959f0cd4c4d58b58d3159162395251b619a564b28db0db04894e2dcd34d4f35bc2ca56464d355bc5bc9aa4a7581652da6d8be97159d254d4898898cd5ad6303f9712b21da1fcad8b3ae2565351892ce335653cc56c3cc75aca62429d6917f36eaf85a8eb69c595674954b)
)
)
)
)
)
)
(br 165
(br 143
(br 162
(k 9 22 0x1312a651c5a4ad9591da1692b6778fd51c3fa664c2ab611264476a6228eb49420fd2861944e9623b43b4589421652842686d11a564a325c1022e26f5473f4dd30c5d9be3441fa23412ea18fd37451cf12ccd512f32454c2ce374b48c397d56c519be4e4a191b30c54cc908d354499a609b2cc3f65396728c2845698a2e256cb398b2f228ebd8568ba54c51856aea0c29cb59cad96363caca726984b8a30ac8ab8ed2b20da569422aca31ca978b2a727799e12e15950c9914610e6f86f94361cd38a717d16a2c6594a19ba1a2ac821c62aca2d41713f4548c55945a986078565322ce91a374af1de64a5e18728c13a3742e4728c529e7e92e9792613a2d423432253cfd0ba3bc57a5e649620995945ab1e2b25c465cc307b4539b96f45c5a730cfd0b918a374df51c374628c91a67686282bcc907298a14677afa979390c91a67699e758978e50754cc942564284ce9435a410250b0a34e204b285955950cdd30c688788dd3543146e9da6f8c919306d1e2628186979463945d9de2cccf45c0375432cd2f025ceb4bc459fa29c558bb2a63bc688d332450c4c469aa660c979aa7b828428ccf192778548c92ae37cc534a0852a619e2eaac95b2625f44c9426285087915b3149c986354264b90a917256c67956768688c51aa50c3b49c9424e81864c8ab0ba2145d8a395e0951dcd28cd95e6a8f719e698354af31e64d43374db)
(br 190
(k 9 21 0xa32b2778f70bf98918f18f21d97053d8f5a45a5751895ecbface0628dd394458b915a698102d99a6314c30669c32bc6189b2cd5733c2d22d2564ab1ba618ab8bab1226268cc31566999351c1473bd6932269cb2b060fd946bd8c515930a624b48dd30c2cc618a92f63bcab45c274628a917235a754ab969334152274d119e2e4669562621a2778a93c42caba8ba93130cd336c1d661559312769be31235a154cc9a519a34a1de669920bd3acb564c1b63dc6f95257cdd1891522ea6258b1895e5bd070d892be3bcbd8b545c1d664d7b1de30d5756c2be2d4bd9896c42d4c49bd375850cf1c934a689750ef3662d4af97b56c1022f49d16a1bacc830cb99def699d34ac2ab216a57c714e4b0a5ed710b51ba2f657d9d15a0c31de28ccf1be58c7b8af9b6ba8afaf298a5e0b4a8e60cc31221572d2618694dd0a3334186174a32ae244b494e698ba8ab1a6564b28b3031294c505189115eb29712ae548b49be6d8ac9932b619225d692ae77a360c52d20814bcab95f1de5a4b89473245d8a73ac2eccd156057ca70eeb296930c5d9ba1470c528e28ceb30c559a60dd30ab29711a7382a38394b8a8e5956937c0b33acc91ca0a39573bcc334cbd0eb3dc1851ba6b472855594b89be3dc3bcc945cfd)
(k 9 19 0x2d445cad869ace64d690c34e430c978df1ee56c6d836ca316a5ed670d38a73ad5f028ceb16a678cd0d31de294fd15a46c204678619ad51cc79be3547b8ab91b18328c57cd50911423ac624afaae2b660cd398f28c698ab0af354bd36d31036cd319ec886996a2b571037c5d1125ed5716a16a5ed5b0c7baa65c7557b0d32d5850df0725852842846995b28cbd33a75ab20336acaae778f72b419d2e21a5ad14a678509472b2618588448e516261953334df1970d314264cdb46c0ab1ca5285aa8e619fab4aea17b31255ccf1aa2a46881bd28c2e8f693275a5e3548d99245c5ec5eccf143236b49561de45c36c678e50cf0c9aea6c4de9b66747286c44934a64946978698648cf2d41b6369ad16a34d752641a628ccf25e2ac32e29cab9bd16a678d10a334ceb1ee1018eb2ae7a4b394623ca11566da721b11b14fcc99692ae6da360f734c679aa5e8448a106d942698a919205794328ca996919e6d8a18d53dc37a36d2f1864e4eb0af1aa344619bd1526f8da1692bc2a4df1aa1e815e519692866d89718645c7b8cf0cf37c1a650ca3355a51850d30af2a4a19b633c8b8409431526f9ca22e33cb53742862b650cef1a651831e5199e19e1fc63ca1946374db1ee9c815e50c779466da361560a31062cc688e556c5596927e6d8558bd9692ae6987298a67870d590d336c62d692ea619be2f619e6987b9926a99a1ba1422acdf0930d637cd30a53bc2b63344392f3bc264a98bb3742a43f843983126284c992e3d662cce94335255ccd9863bc698bb0c3176af9d66482ac619be324d50508a518a6f8dd1811ba28cf49860cd37c729de24d173f565)
)
)
(br 123
(br 139
(k 8 24 0x6592f06925e508991e2324274b11726d8788df3442acb28f12ea6a83546faea5f43542c6354b791e1fcfd0fd1067787e89b16236c3f56337cab02fa3489d2f43362ac69162594cd36c5c8ad1be508568ba9aa64ad218f25e1424f4fd0cb4d426ca1ad26d83f4b499a2344c8a51761a27885a4cd196559be5982d2284fd25e025c0ae165f14224e942b49872ca754fd12f264224ba87732c7897a14a5a49786d17a648b936c5ec25cb986b097324fd14f1be9a9aac2812e658ab3bc1967e851465992a193535459aee2d4136658c48cb2f6564a2a5e25e27a5c4c29451564bcc929e2d453c5598f32c64c649767e89786492f3f4469aa1921b62d56503088d5952f16517a3f86a86d8bb1fa3556553c32465a7aa18514bb37cdd0a2a5e44cab80b29428986e96958d8937c6582ca5ccb79566cd7b28a978344dd1e24bc5689eae65ed5726c1a26f8ad1aa68c5f56322624d350659062ec2ed533bccf)
(br 103
(k 9 20 0x2b2598b49712cac482ac49aca5bcb986eab297812f514b337cad06ccdf15a59aae2e644c499aa0a15a46a851c515592cc5a4658d544d7f2ca1561d6499731595bc37c68966978b98eb0dd09e3445f49e9e259aae2d22d24e46888f2cc5a5732c607b15a2fab18cb3465cc898d55a57f1390dd0599bebd8b19d6b2a5e1aaa389e8ad17a3661fc5685995e214dd0c62fa78aaec493605e91ec585f1360911665e971102be8b88690da11a674be8b313640a8a08528ad68d2873446b7a7d56530a5d4bd1ba079142b29592ea668409752b5390b2a7a2344f4b919a2ae2d462472ccd8d207a378c48990e40ce358975644991e0575a4ab88d2b4bd0322cd96555d592cc08f2ce55ca11125e88508910a669b628a3ac705572ce625474942041e9852e211a51c51c5ec81172508973342e4469632a651c27266a9e558bb0b484daae4e4b31892ecdd0c49533744689c9892ea4095a6f86e86742b44daeab484daf61652ea4d8ad55cbd354d30df125344648689aa4e40316565390f4d355cbd8f123c28428478a724c8cb16512e5e4d52e25e8a2965272d68598698b11a25e4d2a4a14511a5991328e28a689bebe82e2644c09892fa5e95355c928409be354ad1251be9ea6a0c9156658c98eb19a23456832c53c45b26588c92ac05f1d69294f196c986f2ea5d9060ad19620c9e9220eb4e4bb19aa984d97733612c0b293d23d572f45588515728a5685955733539066c9b0ab94207a48897132478ab84b2b4bd1762ad2534cef)
(br 109
(br 105
(k 7 15 0x4cc7593d19a3742f412e2ccbd0b4ade6494723cfd0b39653f5930eb1ba05086f3ac9b05e91e5bcb30c929cfd55c2c6478b287f1653bd570eb51d25189336a18b783885bcab98928e47b1eb49311ba6a80ee62d571fa2ac28569132599852623542ae5a4b31aa614b91766f82f4538ab7745c824adc847b0a4e46f92e17a324349d63758f0bb1c54f)
(br 110
(k 7 14 0x2ca4f4cb1aa27e2940979325988514a4b9921651025c4be966668d517f0974bcab0530a2971354c496553c339767e83f4196978870f6d58558eb2aea9aca1896045bc9f97f3f4bea7a17a0cb19a7eaca615392a42e2704b495e2ec514cc969594624bf86bcbf95e4fd9b4f543)
(k 9 24 0x1310e68bac2a8a1b3614d6ad2294fd0621142f2594fd24a9a943053c5f27e3bc3788714e27e4987e28e04da66b49752ca778bb0b4a9e69ca393f3f45fd351351de3f5391ec5d41a56526a2d258ca796734e4fc7b50c24ab4891166ab85f49a9fa13f2cc9103b98f0de7e9352ec53014f0e63b87b25c3f81ec970a6d5953594fd0ef5652f0624a39362456914a25e2ce5fcb4a6658c970a1ad25d91e2e650c0dab29753f453d330348730de54cfd11e50cbb1364c97a1653f45d4b295327a7587ea7e266479521fa4cc2049ea622fe4f53f0b12ca0a997a1762c91e28e53d931ad254bf89b3f429e26cfd55c6f8c1a86b499a27a1be6cd690992fa37cef0b299a274a286244c8df5953d50c3ac428bd2a4b90a996f262778a78614c1ae21d61d43ea8a5a4b128e2e21061fc2c4eb5a41cd6766c23cc182e241a7e59d9313d2de59da71690874fca796732d6507b14a07b1fc4796624c65aa67e8b484087f2cc5a498996ab8d68990b88eb4d4d38d399b5142a45e8a51765a43baca7e85a5653345953d50c3fab284b8eb3bc3ac66a865145e4b889311e25c4fc4098511e0ee54cb314f19a4fc5494eb29fa9783269a8bb25c16753c9729c6585399a2bcd53241de4d4772fe3f409710e1d97314211e1765097a7e82ecfd354998b92943f43f44797a2a42f4c917225e2a44bcfd266c99662e24bcc985e4ba8cd27a5f4c49835fc6252f58c3354f4c45ccc486f8d51630cd97a37c6a93a60cfd1ef3bd7f1c715e3554729eb495626a13d6a4c7aae1355f4ba94a26a9984d4911594cd8528a25e55c9a9431aa2ea50ccd4c41debe9750669de9283bd7d27a6f8d5066aea5149ea86b4863d3d4fcf1)
)
)
(k 8 15 0x931de7e82fa548b30478b334cfd1babb94f2ac1762acfd5fca38568758d33f42cc69a8eab9430b29595eca2832cdaacaa18498b29752a42046e8ac96632cbaa86758ab025c55bae54ca2855c8712e1526bcc18971b51521fc4b926b29d60f6669667e8f10eb15677a5e14f34c7e8af26a1fabf8698558cb5bc12a55afe07b262439bea987e92515e26c9a81bc6f9561755a4b934d4713f30a2344d8954bc32c5d9a26a85dcbf89302cc3f9535dcd32acfd04b9a6a38ba8ad28eab94302d4579d63754304c9d65484b8730fe7e821ceb15677a5e05d09624c9a91e24a4d46f07e935225530b7aeea38dd27e2f6978af354bd)
)
)
)
(br 139
(br 121
(k 8 17 0xd1186ac96f2a60c0b0a7eaca4f44f46a8cb15ebb83147694617d28cd11962bc6a8bc87d37d5b06d8af2e42c4cb06f89d16232cfd15a6a837ca293a50cd15a418aad99a1520966cc619352862a4df10e29cb306d94a1352865693d2bc548cd0a31522bc65966648be96526a2942c46f8a9166688c51da05d5a42bd653541fa9e86a893594cd0d519a29c354b33248d027a6f88f334618cb0c799f2deb4829c6d594d53f4ac8355850af2dead9594d42745c86899629cef06aaeea182bccd0db0b791e4bcd53f43b4a90b78af0cb5e4d51869a85786aaee61c68a866492e0a53f44c8409622fa12255d3d2866d87e9522b4768594ac8af37c2bc6d94a5dcc519228631409d1657d5a41fa6d8ed2fa9e8be85d1260d256cdb594cd2841522ea1244e93d10a599a20b3344cd1862bcb5)
(br 137
(k 7 16 0x15a728bd15e628a289b3543f8668ac97d316334578d51a232cdd32618b3755f18a3225ec2b6c0a7a18a2a4cc89e962b2858ad215a2cc2b45d1023b4548d53758903698a2a5750bd8b3514b482b2af8a918a2ccad5d4c48b13c4df)
(br 90
(k 0 0 0x0)
(br 119
(k 9 22 0x2f450cab98628628ccb1da33450c6d91b1be0f62b4668c35f4c29450224df286618564bea3650cd117d2b25bca187b32c3f42f8d12fa27423c6597a2e4db2ad6900d623cfd1774bce50e5176a19862862f47699332c628628518658a32f45caca17a594658b94bcdb04e9461221fc51aea23637ca1ad2688ba82f57d5a42fa618bb18abb8be91b08f37c62b0a05dd5964ce69bd50d353c4a50c3055d7d06d2b4449866f8688cd1be8d8174bdafa9784e84bcbb97928cbd05197a3b4cb0b11fa62428d2f36c14f1b47e87b0cb5dc57946628579be0d6056af2118af37c5e52f0a315e658c512f344c32ad5b0ad897962558b494331214a50c4c9892ac9782952f3443f55b30c2ac594a2a3655c5298a3b411e2e44485c83698aad8b48b49e252986344769be1866691a0fd1770fe2ec7e94662829e5dd5b1765188f34418a36ca31da658df0a78a52eec98e51161fd4325c0b292e2ec0fd3124baca57c97867ca3266ac97561425c46cce8f623c9986757d2ea519570a31faa1ad22e60bc9693f54f2ea51851aae67499ab65e8a915e12f56c528852e4db0fd2ea25e05148d14ace8fd13a588a916528a5c9bead81b41b4b937d692ee6185645196536c0973f56526a1b630cdf29421cab85641556530cdf266ad9773145dcba82f4619573f4568d68d6baa5dca9aeab48146be97a0f6224bb98633a61cdb594cd2844bc8d8688cd14f27a50c688cd15a5889e8d12349792e0be95e6592f029e9a96925c5d9fa2866192f36ca532428a4d4409461ca18c33a5e8ad0b998a559462b65dcab98605591628d7b5d409b564b8946071234394ad30c28d535140c3234a781846d9852f458942518ba99ab2a5e2ec15a4f4769463244595732ccf)
(br 103
(k 7 18 0x28c57833e142594bd28a3b4a3165334c515e978c4aae4d40d12fa5988313d30d692de614a99630ad0a14f478aea5e4b8863d3d11a2845f4dd5942fa5146bcbc98b11aac8b38bc9591c3594a11af3c55709ea8e205890cd1563c57530c0c2579b33162ec1bb26bd8ac8235455f4334ba830c568daa28234c48da61565284c50c7af231eb29712de59ccf8b29a758c19d5ecc898628c59aae1a31862ccc491a6b4f14d4df)
(br 101
(k 7 12 0x3f4cd8d50fd1462bc4788961426c67ca7a862be2c4b79fab48e39b329e2bc97ab625e598ea863c43312b485a452986b786196664c28c6183f4c32cc4dab66f8594619fa28655d5f16718317a2ad4314ea792f0b4abe998b38c1945266a189784ca864d859943266514a92bc50c9e8334b39fa2ca4f543136619be6e826a4b8a73f423c628a330c5892f15f25e64c6e88f2a42866e93d2bcc9)
(br 97
(k 8 17 0x302b294525c5e49d3f43f4479462bc7885bc599353f4c902f57d27a5955f0892caa1847825c2789d176af9427ead21aa28c58c579594bd5b04e853132538a11360712ca8dabe38226cafaae354a187e87f1ca564615452869788d8d5286579ba17b146bc8b90fd2cc578c0866afa0b95f54513d0da3f466aca51c528668b92042f6ccab216728ca285ecd1b526ccc8aae565352842f6cf95f0ad13a2c41e45194a166a3b8e1462ca5d55978c334af01b4fd3341b4b92856907913a754ac87287513a2bd7d04bca526a7e89d08914a1d44e96206d2b65689d314a1069c368c53f44e9424bb0a2f615a0e2185750dab48be856ad21b5850bd97556cb49435145c4c49854d4f118503b8d615eb386244516927a2c9421653f4b30de9a7514af9892e240afa2ce1696b4728891329e9710b49faa2a8e1575ec62cbd8c19812f63356550d5905a57d1812b2695651e469c44a7a529ba6f977)
(k 9 22 0x172165204b108b0a325c5886d314b48a518928656c59975051c8b2861acfd1433b4234d10fd16950c9a9666a8ba828d5b1691fa599623b42ccb4a7a5f4cd2ac5149a89d0b115a2ea4d44e8312cc5298a09a9662945591a6897d3c43b4dd0c498a4d4594be8992e211428833a50aca5d4bd3f426c629ca2b2594df03f4a12f44e8df2c46a8af17d07e8bec985498a2bc688b91aa030a5eaca5d49e9fa3b4971622e4579425289e92f2fa1712ce57c9725e5f45eb0a6489a9753c43141567e8c5594ac83f4df3322bd35049ac6078b062ad6331651cdf07e8672ae538934bc25e549432ca57b265980b113a558b96246a8cd37cc98afaae17a8d8175893063241425e85e9a235466aca15f594de8df5d44f4c197551543064c1fc23ca18be366be9424b8e504b97d2849d2f45f437267cbd1563499a12e29c20c25d712c42c4cd324fd5a413326c599733660c29d32f4648c52854f1356bc559fa5d4b795f1451925d4af95e0624d8afab18cd1fa57c4d8af5952f08316927a5984f5892be2a457ccd05307e96726a4b8f7b125198a5084bd7d1aa789bead8978a710a1695949eabe0a92f45992f62446cafaae09915e34466aca4bc3254550c3524d87128a3c4d513d192166594d53f4dd36c2ca6245995b31418f33e60ccead26bc14260c57ad26ea364cd5f26a01f8b295b20d9330614251a9e21c5988d8a33262d22946e8c953c3248729c112154669423243244198b25c5991e7e857883050aca4f41563356553cb399f5a4594b4966375430cf8f62946144e9622bc36c5298a0ad13a6a8db0d15f4f10be9a236c6bd5b14a5587e94515b143514af9da564dd37cbb)
)
)
)
)
)
)
)
(br 119
(br 100
(br 163
(k 7 14 0x2ee6999e13527a27a5f42bd5b2ae54d310a994e2b4bd99e6985684c4af1722c44aaea4f4cd066a62549e615e3c427a36c4395e27a619d619a26a6c4a29a63accf27e928186b499a34c9f8a50a91a6759fa0cd11633d7506199a74cc8ab2494a2830ca93ad2f)
(br 171
(k 8 17 0xbea66578eb0d31c6b282144193632c57b3657c7bc399651962bc0da4f44a9d619698abe0719d656c78c7195b5946590215e15e1fccb19a34d9f5dcc302b9932d24c49b1961d64c4c354c1fc4c4a91a62622948b0b9ab64c45295e7982e61dca919a4d88b15b1d661a5e1361323365dcad1e6698588a113634ceb05c96511e4944d99a4599e1e622c28a5c4578a92ea79866a5e4d5310db11652822c2588329e11e5692534ccf29c06c4185e8cd95a698eb1960e65945a4be82e45d1066f5770af594d308daee594a713d33a2a4d11c61a6262548af32c2345c8ad0ad27a2e4b299a679e61a63ac65abe0b4b1e5657527a4d4be8cf03885e9fa46cd328638c33cf359419e38c3dacaaf87991b0f62145949a95f2d27e8a1a7a589b62b62ea988594f31365cccf17332c33ceb4bc97)
(br 195
(k 7 13 0x5ec998fd1e232638cbb0594c30c31525d89b3f49286da5e75828aa9a3630c79875a5e9882ac5d4d319a3b65cc5295e79993236ad93f0e327a5dc688f10ab1e65d497a624fca705dd4526a7985f4718468cd1fa798eb5dc9faca28664d4f19f57c142a18833263344791b27a3cc64c3f4a2a363cd6536c0799fac293f28a6d8eb4bc97)
(k 9 22 0x29e46cc788dabe0cd0833f4db2c434cc98b133c63cf30cf15e60caf91a0cf2b610cdb1961bcc18ab1593cd2f0b12ea3623f433c659627995f020caf3ccaf91a36c3ac2951b065adebf99354c3ac989861311d6618cb1569790e055abe30ca99962be54cada363cc2366d8cf4fc46d4f0ab1864c4678f313119aa9afe15b27eb98b29593cc32d534bc570af8cb33c6d833c6d99664d6518617f5bd5304b9b630ca99fa2b6564b28b28cf2b29f9533cc2ac6d8f318654d2f1dc5fc22c5d94a1b64b99319e1832be1ecdb2a68d82ca53ca999e4c4d32fe2a4f30b492e12e529933f410638c9e8b99fa6da7e19a0771567e8a9594af9530e630d2f29c10e6592f0cf8fd2f618871aca2ac478cb2a48d82646588d2a62f661a620509867e8cb3ac679a60a91622b43d98610e6785b236668758468d119a2ad2515a32c8d8315310c3106668cb3ccaf00c4b291a758a515611e2acfd19e1755a4b294f3a6a18cb2ec21c1fa73ceb29e23c6595246c5d48d8142558a93cc8d8cb4c4758cf34c0c3284549a64bc2d91b33424a3ac8f2fe50c678cb2ec0ea1b4eb19a578ae1a614a1ec569561a2334c319e1712a610208d64c508da679a62e2579e63f49794e0249a62a4669e602f95b13c564b4a3604f3cd930f35d42348710650cd31753345d02a457a8a798e317f67c18aa2ab203c956698bb5a4cb08319a0369a6798cd5a44f44f4f3515651653262ea1763cd937bc15665baa334fd17d24a50d4f078cfd17d0ea6594334c5a4e357c7583ac659c66ccb98ad1a617264c5a41a99a32cf333c3f419e5f4833ad2f25d77)
)
)
)
(br 120
(k 9 20 0xb9a8e29c0b156c98aae658d30a514e5d85a49f9252c45d99a15909791ad8855d69624564729320b12f22856914a4d5252eabe8564539253ac5f49293a11ab495b13505088937c9291a5a4b10b12a426aad8bb8ac93ab49313942b23889909d2f2929752944e428a5c53525e5a4be91a0df274a53159d05a5456746d1451573064e4ac94756c1622848915751cac86d5a45d41b4c28e35a49294a568988409315d45dd3924a66875875aea0b13ad7d02c47291e3357d28e50d6915f56c335314f4c30ba8db18a5286d05d51b2866dad20508cd2fa408a50af94e12f284658cd55cdb5d5311bd4e417525ecb98736c758c51a62b44c46d9960db3ad3961420427e8d94336c9ca7a2b64c437ab895950c9ca6a13f1d697a8e5e8ab95f0a319a17d5ec75aeaac8ac86d6141712ae2aca32e62b261afa2154502fa7287f35a469350b494622d3d2c4116469a22ec5a45d99a9280c5764369462844cab2494c4806a6f48701a29d752f414eba9573342f53d4e42ac146be8c318a17528cbd21c64c4d8bd18a30c5d49e97d28d5732ccf)
(br 105
(br 103
(k 8 17 0x514ba97d2d23ee63c369352ea2b2408f22ea3b49a9450811e4a10258ba0f266d4f1866281986909630ccd95328c204cd0970ad0eb05ea7a335650514e52b4508bd19aac91e18a3c663ca706291a33464d592b64b946bb8ac9792dea78438a71d678d5f17736a0ac9cace8ed51411a5e85e8a1335650bd4f5574e4284348710a12ca4688f03c9421fd7d17d17d234910c326465c28a7697d0b2bb81e4509753b4beaae5184c9724f435a754b4aea4e42ae21cc528c4b8b8972668368be9022ee53d8502f94f64cce95751451cab94f4d4ad3cc00acba8da19c2eaae5a4a10be8a155c439692442be55c4689126c9704b8cb9652ea369424c80667d56518654c34aae5197a17d2d228c8f0a3284ad1761122b406e30ca11e628c5d8a715aac8a995f2ca2245d9b62b26c54733525)
(k 9 19 0x2b8614b88329467e84299a2a4c51761122865a4ada7a5f4b90568e222cba8c88a108f1464d539286bb98506daae1352eaa39872ae6f8bb94616528451912ad828c36d3d4e49297d02343694e28ca39722fa51c5c98a7e9d60fd286668c54c4c302fa7e9473ac6d95b12e5c8a9079053971142758973f4c515a4c80851b4b89fa628af1721460acaee4f53924a2b2a191218a989865583ac98aae26250c2b46cd311d6ababe04786f26a7e925286af90e0d49752b6519573f423c568eb4e42b2594b78bb4d49e97550d7715b31e051ad2c7a360c7ad26151b2a6b795f32624a316284fd1460a126c25d6f10630c578a30ae759931752a64d531066c9b1867e8a356d5715f2725bc1fcb79333ac4e43ac9caca30cafab6c39b61712d20cb9425f5311d6619fa2b5472f414228cc315646c5e8558bd11b28417a5585694330d7730a4484d5792fa5c446ca18a12f466a6205ea3632c51aee176334629b64b9da19a11a628b293528451c518ab13926a594a10cd1520a3316264c31ac568b91712ca5648f1652b2a18594cd2857722410e2ee5098a2dece85c912c28a38618cd14e2b4382614c596f23ca197244ad205cb2eb495b0b28b291a5f440972102668ed5dc5dc0cd174d9aeeb2b0e2ee5f46581ac9e94326a5c8ad2346daae4b8c29711713b44d4a39715f45485d4519861575d44295e2a4cd4c4f3)
)
(br 75
(k 9 23 0xc502ca52b0a6b4594751b4be89d1430f64bc67cb2834a362caa184193323c60c9994311e2b8a78831751652d2e58b2afaab8f60a7187352b9aca4c4a1a5e7e8b495b2ae05399753cadb1eb2887014ec7b965f55710e3d98327e14f1d656c53aca14e55d59262979465e8be965051aea1912ea5188f594bd2a42ae2ea5152f0d2518a93b414326609787b6e44787a419fa0aa5197a588af008a5892f10298aea0bd3f455d755a49c82f56949456c21c228b11b91a569594cd026628cbd5f4fd099abe928ad9753124e460c4795f595872ecdb042a4a23c061264b997a7584197605e4baab219a5f5654bc9cb2e2fa604e09891692ca6759b19b12f5949ab46ab8ac9892cab98392ab97a2ae569392e6c78a28a2afa17a1b440ab24d44bced04d46d624428ed5cd7728c2b4e333c1623b4cd034845162594cd1da2ca5c99e7980d22c4a31c60691625c4a31c650d8706930e38c5894357c65d6f030a56d652b251b2e978a736cbb80a9234b113a6885c8ed32cf30b2a0733663c2b4d497d1da1a23b4568b28cb2725a54f64d7728c0e54957729e4e4e333cab)
(br 70
(k 8 16 0x57826a15442962264369462e4cf067aee29cbb02b41b52525e3097d28c2c4bb2f41da15a9a97d28cc505d8f333c928b290211222cad82ed252ae67ab22eea383f55b0799fab49590ba1461467999ebe8ed3342ca6693516210e4d4a314e0b2afa4d5870ad8a928abe95926aab856d4524a4d5470759625282b6ccaae0daa3ad26184d4a29863345d8a527e769be147099272578a33940af2c456a8e61c529be29c29c28c5398668851cdf1a22bcb90568fd24a7286893129cbb15928e1b4b48f314a4c4c50bd9ca12f3955b0a1ab251d692625e86f8a3262314ed0992721065d8a333cab)
(br 65
(k 8 19 0x57cbb1ca0a731429c5ead230cc98890db1c637d3165c674c987eaca4f43f4718df4c5870549a20548b11a29e89d2bc2b44e8d12ecc307f2f476aee11638c578df51c2ec478cb25e51c3f8a333c07593a22c579861743e8ad1e6588df15226255c4c8618af176528988bb146768a38a28cbad25d4a39574c41b476891176529b618514a51cfd4fc16929e1dcdb2ae4bcaf94714a7e89d1322c4eb31411428c538a91766d8588bb17d162b493130c7699a1832be16229e5185291e2659704bceb5949ab0e2ea146b48a50af94e1dceb55c2649293f0fea39b62b24d4ed2f417a47821d9727e0961e32a62793f21d770bea9e25e1a4a294eab9460b151c5382c4a728c8b0ab97a3b4539220ab9a32e65197a758bb33ca1)
(br 60
(k 8 15 0x146098b229a97b2742d24e4df17d36cb90df2b42b45c9da0db61cbb976169037ad26193906d28c2fa3a9527e8ad04d4a728e3d83693930c9d159262514ed02e8753f44e8a51322c4eb3145f44fc30d312042ec5d1310d2174f31da2c4cd040aea2b49c855cbe8ad3145893928c758bb33c047a8e10e519ca1fc578449390e69755a4ad8af51c2249cb0e6f8a730c11e38cad13a3b42c4db1be5d8ad931052b0e2d22eca728e6d8ed31415ebb8f30871be768db32c2ec978a333cab)
(k 9 19 0x34428c5799336c36d8518a08628cbd1da30c3cc768bd0db0ee3946598aad86d8a325e3cc2c4df1c69883693909d30c5e8a90b497b494658990a52fa5187e88f15a5f4bb394186be87f1462ece30cb17676aee3260c99b630cfd5949e8688db31e2f2a78bf91b57d5b13528656c5297d09d3cc5f4e31dabb83f4518274b137c5f4e330c768c54c587053cdb1a25d81e6529722ecdf089394a707e925394548ed0a92b62e456cd11fc3cc6295e14a56c1871ac8715a11ce38af30c3ccd137d470bb28e32c978a333c26a4e49d0368a91d628c6d9fa057076c51a6255d3537cbd9622a49d30c2745195a1751325c87195a76836cb905c8ed27e6db0e5dcbb0518870ea6147b17d0ea5ed311324fc2bc6194a2c4053946368bb06228e21c9893f2a4fd028c7b18621d5b1451524d53127e4e9b601ecdb25ead93f132518439862ac36cbb152768146538bb0a930cfd0615ad514be93a2944c8b13acc50c30dc9b65dd6528e152be89c965038655cc35959956c9f8bc9994c48105398a2ec5d0368ba204578bb9572b651c2b6ac93124a409867982b270599224de8db27e35a988452c42b64fd593b4cd16926212f1ec989462d25d8218eb15f30c5191b15f4e42644fcba94614f28d1b14f18697b2e27e17528c43856c5388727e518519867eaca13a28d3561c4bc5f49a8ad9313345493630c0a92a6538f6244619d646c4c82f29cab629c2a63b89c94e758baa6251aae01fd754c4fd26a4944ca8e6d833456ab24d4ed2f438c5e89b10e2721e621c9c81b8c333e5cc2fa514baab23b4874bd971594fc2f4be8aca5e4d4a28ed1df09e1fc3b45e98a18a2149921d7704787d1025e85e99a19917abe989272312c781b8c32caa98ceab9460873b4204d69391ad5942c42ea4a5f45384092551ccd22c1252f45690e0d2ab8a724413f25e19c2723494e31e56cbe97555ca32f4eb0ba95f54cbb33ca1)
)
)
)
)
)
)
)
(br 151
(k 9 23 0x16560c4187b12611e19d13257c549bd5f4146408ce932b28ac943152595253245c86498a4680e557d7d2d4628d127419c5195f28628a0a326565324dd0688e2594429252ea4e4a50629ca3c4508d104789710a2a48d324b10dd062892648469430a31722cc60d43324594ba9ca4c93905649b11a2a4c9494bd028a5957b234514b29521b4a199214531467c5691a2ac4e9aa0c6669e610e5ec668614368a31855149c98a17537a6244698a6896a2bc4b8ba9422b21463456524a059467262564b8868a8e46af61262643e85e57758d5f1472ca3626248d0ba62afa0c53446d046af63b8a284c87124a469ca1420a120c3b8e51226289b0b2a9e65c3585f1972ae4d94614612628cc916a659252f4284314a316a4e44093128a769d66782ae264bd17251c1465e8514be83b97a4b94212ea398a2aeaf9d612628c132598c31e6549432be579b605996a688d51712bc284324db08d08d1b4b31a20ba916368d11965a85995e62816a59985262be89d15a3b4a90c91770dc9852ae598a50e612e45992254d53f4a71750fd13a36c7697221c0b3234c32c41da61832e3f87689d152ad92e152ab84ba8e6d98a1723b46299e08d13a6284d87d13a2a4b11b678815f5657d0fd286a28284a1902b2986344dd0cb88708d29c56d473f451c9889714711a30ce3966549430cc8a52fa18a30ca917d615650c52ae33d310cd13f1d670429d8531559284f337c14e2ccb29920c3324fd1a233455c1fd5f12651c4c4515c93c6244a38ab83b8e51ad1422a4729ba15637450b0a4fd650594dd30c0fa5c4dd16664a8a7e82ac1463956528a56497614528ab95329e9893f314362b28d99632a6988c29ba4fd5f29cdb05499728a538af9af55c629962622ea5949133e2ca2c6564b298a3754537d1b)
(br 159
(k 6 12 0x35a0a95949e91b334c282356528e628bb1da16927a6d9e237417a3145aaca5fc192468b512e068b3ab49654f4c29e6494cf)
(br 111
(br 121
(k 9 20 0x59c1bcd38a361459c871d626aa39692e45d4ad185102564a3962618175614b28da164fd1592627689a97d2742ce55ca394e30c1b4578c32de1ecab9475a44d53122c3f4568be8ad1d4769526284086728e5642ca54ab62fa6b49ea62062b32ab9ad17d59c5d47ea8eb499a3320b16253d2725944085c9592fa2953509ab2e5943b45f4668691da45ace07697d22c53836acacc8b297d4d5571592627049aa8e6299e04694e5c8a10d52b4578418d518a1122bc358688be1a731444a9e51866867dab17228ca930d5b0ab81da329472ae4394e26421ca329e6281da61947284cd1352e233450972059c8d514514b91425689c99a408349532fa2e428ccd15e6d99e0c49712fa51ca994e1da5f4a331428ccd15e1aa264ad0a999a408a905c4cd30c264a961c1aaba94527aab86784c8af15a6a97d53d3134c0409fa2a47689d2e4589862ca0be902619fa2c459cb2a86668cf03f43f49c9026188d1312a4cd1aa29c5f49a837a8e2723348106b1865497219a33cad15b344d325c34c688cd0a5162538b893117911a5f45d5452621752fa68a7aad96f06d86693d1b446b5a5c434cd1166b495951cab)
(k 9 17 0x988f11633144b81aa599533b49e8cd34c2f2a29712d25954336c2846996919f1ba5a553286618ac82faad8a517d4c46e9862623c4b11a236c7f1392440b391232d7d2b2618354538b3afa4e9b6b4abe2b22ce0af34c62a8a5986298913d2fa5d45d4d98af3c6a297130c6aab627a1e22245d59130c116568d113a6aad209b2be618d53754702be315635f4a18d3098a8a768cd36d4f0832ae25c3b85a5892be1dc27a5494e6d83a8aba8a2344e8ba8992e4ed014617c9d2042293d11a2a651cb330cb10769860a1b1e57ca39571532ca0f6518c32a4fd0c32b2624989da0a7b5aa297d274db3140625397627a11a36cc293d2c428e624989da6299e0af34410ebe831458b2638ca9aae162315470da4f4cf0678db2a6ab83157d51c3693d30cf102625648151ca195f0ee618bb1a26e9d60c51524d425cad8dd1690da5285a4bdafaac9350abaca4d48113514a54abe6185ec628d166c5949a975056b2e10e6e9ca15e68abe0ad189394d31852d23455f29c4d406718c2599b63cd32a60cd4e4a990217526a568c4afa334e50568a11a49c92e2f62caaf9ba3456733d13)
)
(k 9 18 0xbd0b5514c28124c514a28437a6245a88d594bc97a16a768d985195b5945dcbda8a9eaae17908f1462155732427a728c90ba8ce2ca5f47757555c106cb9465e82f5575bcd313d6245f4097284bd11e69a9e9285f468aae2ae5e828d573141da26a5e8c555cc90b98e3146ab92e17d55c6296a6583c676aae56cd685a8cd1d6b4818b2d466aae59d3d1ad2e2b4afa0d15f466d792e2a28649710bab285d4c48539da3ac5696a2bc3324e45c5452d46a8eb1b619216a4699d3455719a2ea14e51cdb30a5098a1da2b454cb297b15a648c30c911a2b4628d52bc2a6ab9d69a82e48712e0dc12e619062fa4783495306e12ca70c311a1a45149e97554c624bbab6186514be99d0d2ac9021712e40deb39860dc30c5190606d26a618b917c0d2ea9390610ed54c4186967c26af39c90961a58b29c382a285a8cd1c12cea2afa564312e6aea201514baae20c929c5c8a12ce9a8be8c90b95c4668a205f2ce65cb8afa565e9205570cd1b30a155cb9069ca990e2359f29c15e2fa5c8a12347685d4a12fa564b382eaae568bd9b127a5f4cd20477055cbe98a538cd1722bcdb34c18a1f4a306491a22c6d8c52bc2f6624929a2204b50628b916a1e87f1b55c46248134c08d2fa5a94e32c508a51722b234cdb3b40bbaae1a4d3514ac8648a29a69a95a15a5949299aa79e60bd1566f4a2a725f415e3ad3502e96a624d13ccb282d21e45e9a6ba9350af0a14d4f351d13)
)
)
)
)
)
)
)
(br 120
(br 190
(br 146
(k 8 18 0xbc83329e91a4d46999eab8548b5306a781f5572c632c688186bdaae58d3d13d36c67a5e0a52cc5d8cf11a6f85dc08f2ea758b130c2ea2e87d132678c955c08f234c31b632458ad29e8d885dc6d8a530c5882c4bbb1a678e5192aba6a4cc28c324eb1b61710a3394b11a2284cf5140d13ac2c46199e2955751c14231cb796229468833cb12da6d8999571322b4c953cef066c97aae4ccb18bb2745149d89f1362ce2ae9a98d312598a533c2da9a9691694ec5cc6d96d51426a5b4cf51cb113d2a4514b89472d4569ee05b55b1d6618d151ca78a795f3bd1b)
(br 141
(k 7 16 0x2ae3bcc91b60d305797a3356d1526d86985b55b0a105ec7f394b11b6b48508c53ac6e9866f8758db4bc30c598b51ba2a46681fd5f1526d8c501fc871b6618c537d1751c19265cdd9671a66da621592f26d8c38af8a936d17262998248db0db2e6034ceb66cdb25e5dd5726225e2ad5b3bc3ad4705082a5471fc759632b2618ef37d3d)
(br 111
(k 9 17 0x33aa29712b25b46243e8235452624eca331456cb18c52da4ec9b1472ea624d30c28514a391a4c9892cc5d828c992bc234598af3444d4a504689b13e5196d04096d514a3966589ee38c0fe26c174c491a5889908d0fe5089a94a2b228aba8a29752c45198a758ab89ead214230628cba89d27ab49121475a49a94a6149884d48f18a2cc508ac8e20a92349d859a6a4c86292f62414757d592625b4a29ba4f4ba9d62f62ce56434c4f95955d6916d0c52f6b597507297116631d6b55c30e6ea5ea2813a728b31c5284dd1629ea26618ba9890548eb1c4750a220438a7b4a28af9ad5d4c48fa5885d82046f5351f4b1174b6823c659321745d9690408511c45d81ecbb174599a24e82ccd11524d4a511f28a34c9a8a927a729b62b21672eab49863dc6fcd696d0ba9466283b8146ad95a226564dd55cba986a28598c728a30cdb0509673742bc6186198a678db4bc19d2a4628dd19e1f46da8a9885b42cc628c355cb595f6744c9894d517)
(br 151
(k 9 24 0x9730c519b3226ab8f70eb5ecad87bac635e0639d6388478518f71d6c597355c6856716335eadb6207591e899731463aa4683949d19e234648e21ca19e28c4e8cb2f4648bace819667828ccf3bc648c355caf91326433c39430daf0a32c6bb8f7226ab83e857ccf32e3bd573acc9827c75913674b19af0c71a2b3ab6ba82be2a4b191e758f75bd3d089aae3dcbd9635c41863ac89aaea38758f71b66cc36d1353c2b60cf42c5dc0cb3ad7531d5f14e265631ee3bca3a7a98804c4b518a26c58ac65cc9718e0e558c685572ce5c4a333c28c639ba36d0b0cb05197333c6d8c955cef17307291a37413b2c44d99e27c6d8dd1423245d55c326174b9aaeb786e8704b1174bdad61b6175676740045ac65ccd696f20cc2b62564b533a2b2614c9204cf047cec8c50ba67830ca3375b115272a160a31526a5571c5564ef1a92b253cb19d638819e8597b2d43bc44858cac9ad3ee5cd0b1ee3bccf0db19e51c779d64c47d5d43ac30c8b8cb2a49902ee5888131c65a16322618639ba3247b95aa2989)
(k 8 18 0x9745c38c578cd3bc0a9324e33dc0813dcb316d1ba619a617716651ce31de11ab8881063a2e3bcc3018677ade38ce52c54516939234c7b8ef4cc15b3254553c0b119a564c993e26cef16642c61a762c610e1e45885e94610b13e28cbd162216314b51742ce714b5192314711356244c828cbd1662c4578713126d84f4b505d2c44c8dd38d5706993321c25c69858828cb133c618db51466ca28a31c634d4f10b4cc344589d936262456c5789d36c62a6a11e12e678c90a915e28d0b0a313227c0fa5e99ebb8c34f5573bc2ae9e96f2624cca295915636cc7067a6a1f4bc9670d489b1de3e8dd15aa293d066c5893328a598dd36c2f44c84c94528c35e9a966374624af16a67aae7b804b85d674b3bae27d3d42caf98918a1ca0db162ab8fa0518d35dc75aae1ca2f56904faae5bd5b28a9e9de2ae5146298e0b515aa29ee1a718e5153d1ee58d315d4cb)
)
)
)
)
(br 158
(br 111
(k 7 13 0x7d3445d89d0eb09f5a4a28a91d45a4510b49532ea5d8ba264638a1098aea2cc2d651d692da22455caf8af8e5565391696c42beac83fa364c9ba61857cb496d36c50c619ca2ea10a5d4a19452da6d82cc75986a389fabe54830ceb4d4b11691532f61065993515e68811a1f5352c4509d6394cf)
(br 123
(k 8 19 0x2d213a494b31761252a646828c4295928e4697b26a598af33cd102ccb3ada4bccf059b326593205b4992cccf2864bc638bb2845b42045d99e61cba84f8bb10228e67a4a4bc2cc539966685bdc524a4fc6558125e5d4a9055cb59474956d2d40d6ada275594e4978979472a64946599a2a42346596a5584e56f2f65dc0cf34d39196c8831a694bfa724bccf1af25e5dd6f27ece8ab963034b369c93f19b2e6336725592ce58c59ccb33d6d0d894325e4c8a112f1b6ceb0212f1a61dea994733d750b595928ecd8ab99eb497a2ea54c9d8db04388f5fc378af28c4fc4ed5716d1de2ac9daee6b42cc98aa6658674baaae51ca994513f1de235594bcc9)
(br 151
(k 9 18 0xe199333c63ae65dd570c30c59af33d393b232d7b0b11b633d3f04b99511659ccf0cf1466d8c758d0b09cb223162eeceabe50ceb2360216c9973186ceaeeab91b1d64fc31c619995eca19de15f262cc8679ca1572a43942d19a26246c44c638cb18650ceb1572a650cef0c98c342c7799eee88a38a33c33ce51dd10a7544a80e9ca5886796a2e86d8668c33bc67859c6797755c56d6342d9502eeab96323c8d8eb6bcc59431572be16f2c651ccf326478b7a86ec8d496f2c61d68d90b4c4bd5d41d6714a90e219aca86783bcaf8cb2f41466799a375390ab963102678e51b63bc8d9320994026e8e2acb1a0c88a16b4674e517336c6ea16139644eb0b13bc24a285572c61ca345c55d54505e98e2ae56cc30b999315ead8b1a7e6d8648db06d94654c2ee5195b30cb9aae77854c779b68d8674ada168985e8c71590bd5d4c90ce99250ccb3ac17a41815eb599555c1caabab24fd0b018e519312a6cd8ba92e336d797355cef33d81)
(k 9 17 0x2c42d69c899099604ba98615f2ae162449960259a224c8d1622ae648e29b692844a36b489d8ab9b6051aee4e55742c2de658714539773eab498d2ea9293957c970af2a617528e54d2527232cc316233a0c323c4ba862a62a6b696949454d1b32432c5197a7582b2858db0c997b2de3acbd26a65b3a46d5b02f5572a605e9b630d575d45d4668c95a4a29961b62ae54c55ccb32499066d6b0e35dd572a68da627785a44c8cb0a90d213232cb135a6d8c0a8e7782ae6593936ca38eb2f42d2aca361a72d615f2bc548bd55c56ca28ad8bbad25659d0e2639960639b6344bd1329ca169f86985a8e5564af82045995b55c5dcad93f2f4729321caa280812fece8691864787d2f464cd12da778698c72b654d7502e65a56713e10630c8f55c971570b984f3245895f07ace9312bc59c9c9762d633a5d826c97162ab855a627799608d2d4508648b52720b113657c9a8face85d4bd16a9899651ceb08f2620cd8971f59d2622cc724ce856d0b5b45b4db0b6a16718ef4e41de9cae617ab4aae19566d6728c0d62d45dc8f5b4698a105a4d7aae1565d55f23c0d119a6648d38a2c569072962c0945674ef494cf)
)
)
)
(br 154
(br 162
(k 7 19 0x3dc23c428e51623243dcd56442ae778991aab98564e0991355710f71a228462866c3dc6790b354508b398a3c87b8c28cf59ca39536b4674b16a4e4846ae2036c7945c7b9aa235a1143342167315396e407918ece81e5171a6468f735465830c5999e1ee6a8a14e5910ef28eb9ada1de66c58845c7b9aa2c4758cf0b11aab9ada2da4e472b225c45d0df045977635912e611719e644d55c47d)
(br 184
(k 8 21 0xa1817a6994353cacb1a1ee50d9d016733c8918a5890a0b9833dff45c991ee6a8a940a2ce628da3821862c4648539aa0b115e314cf1433248587b9aa42baa3aa57db11b10f40df45c7b9aa22e33cc51b42c4688c936b0291a1f406a294c30b69b13bcd118a1b6858d50c399f2b26f8af9e536d170d53dc9d031d6d0d51b466c529873dc77baa2da3dc6a93a5e85e833c758da3a6564ad97308d14ac8b3a65417a324628a924a36adaeab9a1aa31c5e837c718db45c7b96610b3bc8b8f75dc45c778589250d51322f4a5644af99e0a52649298f3ad8d55c67c1eeb69851d66f8b3a761beb794f0c2a2eaf8494cf5cd63)
(k 9 25 0x16233a0ef265570ba3acbd0ef2745cc17a634ef1eebb8b315f3065dca79d65ecb1a860c9b02b38322ceb26b5833264cc699b2beabb3a31ae6ade1621c57b35a58cdf0063b3ac6b22ab99e177294c28bf8bb8cf55c4bb227b9aa33649433c92aa629e59c92ab65641de679771d6a397f063bba6a4ad98b1a30a3142bb8b335664cad88bace0f2c592e0f73546885d17a6983dd593220c79be8b8db0a642d930eab3a66492aee33e0f41be6db3a75833ac88db2cec499956d9b0f70ccc0a754cf077b1259d5b70d5710b34231abba860ce92228454b225fca1b72065a1636c928c89593bd570678ef55d170928d555d475cc02bcb13bd771b6029ab2658d09be36ceb55d5f1430eb53cb395b0df1d630c30c928ad9aa42d9107590b64c6455b36c15b31236d9345d670b109d17a599eeabb0e1d667430e2a6758cf04b996c897364c50c62b42ab9251256158114f0830eb3866194755c5583dc8b8eb55d9b37222eb982ccf72163ace2b0ebd80cb50c929d656cef28e35466c16225c659aabb8cd95331e599ee3425ccbb9912b257c3554730a56d174cc15b45c85aae53c37ceb31a614af8af9435cd635b41571a22858d2e60d52b60db2f46ab22abada16d0c594f1acbd14f17a62ab236ceb33c718618db37c0e6ab94f05d8a72b642c2eccf3440795ddd50678dab689d31428cad834d9d322694b98cb15b29e55ca333cbd5644a856c19e56dcb126b68deb0e5e89d36cef0a99932f42d65dcbd33c0348796446894a1a267b1a2f4d517715729e67ada29ec39ee37a3446a94f0ab9d30e5aae53ccf18e0c3264a79d65e8d536cc19670ab99e66ca19eec48564559530da7b821633c4c89d0db59d9153c5fcb38c31aa0da678eb2e6ac97a2b259cc561539)
)
)
(br 146
(k 9 24 0xce9a55a49d28a6b5430b15b41622e650d3f5b4b486b54326ccd051ca18d253ccd34c5482d2b6aae6241992e2344668cb33624d3b3425acc1ad216260c52a7e2d6bb92f50ca3858ca793f12e2c652976468196c78ab99d5ac6dad2699aa0b9859973235572c61a220c5587f53c17755cb31262ad4709faae2c49b5b42ec51c51cb3176669a667857cabada51430e3dcbb15e2c56930a13a344ab85d0da5285142e6a2b1a15703a2048d5b4b109f9932e654ca796914658857c499531ec47976668d118d294cf1710468b22b422855d9d10a2b495334d68234588ad5a4c2824cb48cb10eaf8669ad36d3f04fc852c44c88d33d6d32416d31c5cc6399a4bc51aae16d4e55f0bc98d55cb78638cd11aa183d9774eca2ad22d24e58506992f2342ae5d53912651ccd33c2eaa193b294c33bc55c978b528e5d40a2ada674ba9466892f33c0ef55ca796d25e4e9b611a2bc3e92f18e649d608727c58850c758a90fe51c9c93a1b41aaa18fa6d816d36d691d6a195b0eb51cc316919616927e4e9a2334649393bd1b)
(br 162
(br 110
(k 8 16 0x6d461ad661cb89592da09919e19e7b8228db272c8b822ae6a5d50cf0c319e4c830c452b5710cf2165c45cc45564b4b8a0ac871045ce55649937c5c52f081284c31a21021be4bcd10e5264b899e4682a6e298e34c658408e52e22ec5b49c96a234cf0bb36c5d11f27e30c6f9131ee045991684a38610e2638c32b42862e9915a46443926456d3ba15a2ce1eeb9b9215a7f4c692f2fec89591b436cd48a1b4a7741d265710368630f75cc858a397318642c255c4ac8b20f20db45c7b9320ad3dc2b51f34c45c31c67a5e85b0a23e05f1162ccb581d1691c4c70b391731c5397685836d1f2266985acab9a62342bcb8a867b92a2861cb12e45ca39be0de24cac81bd63126a197630c8d344d5)
(br 86
(k 8 15 0x16225e35a5898e1913bc5394f32c4c8638ab38c564a79a6061c6f59ccd8b687556cb49be2ea0892355b03d96228c36ad277898a5e618ab8ad98e2b251c618ab38c2863f89887511a15b1025896751c2cd5930cdf15921630cbb05885d37cc545c4ec618b68bfac602cc851fd7f3dc5fcc729e4fc4fcef38c6841a634246baa7a59d55c0ab2767b88a204548af32c9799230a5b4614d69322da614614b89122442c65c52f2ae648634790c21c5590a338261cb9ad6166166a183898a6f81bcdf22e51cc310b15947ca19a61a626c6f9ee3682b21b4c89714bcba8b593f23eb698e28e37c5786389f12e4c4f72b26983dd6d07b849b82795ad5c5430a18d3126564970d32cd8d114126a189b02d6c395331a858e2638b30ce8971126345d9ee11a1c4ba94f42cd3254d5)
(k 9 23 0x4a841097973272b38b9aae0c91622a557775d50c319e2c4e51131ee25425e6ad773b270cdb98b0d0b2e73d6f6b43dc779391e94bd7306abb2d2ab20931aa684d1152394dc8d68d51391ca859a5565910c31a23546496b0bb9ad1aa3dd5950d690689d518f13f3425a5436b59d07585a1a630c991bee285fda10c99be3dc4493f19eb8822ec78cf2d651cdf0bf96b2ecf7186688342325572d68583228b96b28cdf09b28642c2ccad99145c14325c558a745c3c99231c42c9136c1911866f8c72ccb4a2618e4fc679ee369aa5d42166a8b3063cb98b333c6196b3448d06f88599e3dc6d2645082ce3699e31c6896a10b19e3698a9c82d46d90b18a9c833c9911703226d9a12d63693251cdf0216369c32656733cb30698df59c34d133146385c4a3b5a579aa2c4ba89a0b51922c4549712343d1960e696728eb48b206d354508cf3141171564289968450c4c8da64859ccf192164b51620eb2d4649020da3225a8558cf162224d55c45d5b40d268837d1f19145c644b999e3dc488d135435a5b4f49711ca38cb515922e0c8ab25b53933cd10579ee2ae27625cdf2e630c8b96635a5c45acac9a20c4cf3542b21bc992c48d6340f73220c5ad68433c688c92d617b3dc8b8cf216254d55a41a3128952162c4648a95e41c6084249b633c5086b472a165a8991c519e6b4e09621dd0e26745089933c5891a1a137cbd84b8c71968597302ccc742cbdaee0990da858df33cd56347d)
)
)
(br 194
(k 8 17 0x2f4b58678eb17730e2b4ef050877166678a515a7baa61ad15a37cd331ab383dd5358c1a6314778cf9973730697a0b32ce284bd6240db624bb8dc9f1564bd7342f4c1847c979932f59b3ba61d9d56d3907b96b5fc7784c95322e8d8e282fe63a1632c678f72be6a8b595f37c354bba369f9750dfa3e2f6bb9c92661d56ccc6989159664715c10564bd1ba6783dcc983f98e42cbd36c17a2b4d33559153cb781fd593a65cd3f08599363d87036cd519956461b667249f98759c42cc3ac629e5bc6f99527e0c89466787910b354146639b68f86d833c85ab236d1f2cc17aac91330e62837cd312e23ecd98759d5b4e56d)
(br 182
(br 156
(k 9 21 0xdd06989b2c65594327e7b844c55ab64fcdf16757c31eab8c7a9e1574225e868879315591595d40692f455cb595b66cb9946668bf8c68c75bc09111ecd9a620c336b59663666757355c72c1dccdab2b393f2c62ae6ec34d6b2b23662ac688cb15e20d9b53cf705dca356c9f9572be8f8518f71a535aac8ad8913542cc579a2314af9be38c15f2d4234116369a262828c6d1965eab20c517aacaea7599e0d207f0d333c850ba1b49913a0b31ba4fdc119b08a1762245d6643749f89fabe58dad33416659d5b1d64fc678b38ab174d10678dd57c5642d6e087b2b26783dc9914631cdd1d6322de855c4c9de31c6591f56d9b14f0a355c6383827d5c936666cc3aae53d930518b9aae7791f30e19eb38c7196ad83ac7b993754c691b07b91f1b49937447c1676443758772c63a9e50dbd624bd06989b37a31cdd17330e46cafa7e0d315e19b26cc747c6f8d156cd536c0bd2be564ef0d347c2ea564af9a6159334e32e667aee0565910cd6cce497355ccf05199e25d1f28658d93077867cc894632ccf1aa1aa6db320db47c28c28cb79b677819d645572ee47ca31aa3146599e5e8bb8ef18e32cd156c0db069b26c899e31d5737a31e2b233cab8c71b68fab650cb30ad18318e6d836c6d1a2ac831cdb30658c718cf57c18e6db4a15a0b3354db1c6c3a7e8583ac6a8811a22f5591912be668e31571432be36ceb02f4628d15dd5933c06d95928cbd33219a5694234436d791593155b16f6f4ef2ce0ab8ef2be36d9956c678628db102759bd37cc3)
(br 159
(k 8 16 0x5e8b13bcdb1c63747b85c50b2d221625d8f1915dc2ee3bd33346314b1abe5cc70c5dce19de0c742c6796757c7b9735acbf8ab8eeaee05eabe8587131c5a4f750ccb02ed4319685816209f162c384b9a1162af98e85aae040abe2cc57a16a19c63dc6e8bd2b458c718833c66b413a61c639692c4369b66f80b13bd5f28ed6a3616b55cac94302cd911833224b8ab89361c1e115ac398350cb5abe63a1614e2e256d5f0712b64b9963262ccbf99e11a1b52866db0e6f8bf88d2d650c58d7328e7b81b62c445ad25ecdf46cd5)
(br 153
(k 7 17 0xc91b630c3746d8bd19242c990c39473acef0dd16660cbb9473dc53c7798e066caf8dd2d2a18af8b1192a9a2e53ce31a6069a86648ab1627b850c618da2f4ad9de568e495315928e57d431deb582b213e7595b55c639de14f36c559ee6588584796f2ae16937aa19b627c89a2e0d2674558b4850cc71b42c8d12240bd36c65a864b8bf94f374f735416951cac98615f0715a5472c6564ab9b656ca9850cce88504c99d2865e9d66d95b3bd1b)
(br 167
(k 7 16 0x1d6a98d30d51625fd6937cbd82f4669b644c7191746cb588583c66d90b55d9b1631beaf8a38ab2be1672b22c4bb15631c71a2e15a354355172a6648c48d542c374648d11872f3088bd36d6915930654c54c6d9895a5930fa9d55a428e7b90b35455cafb12bb825c639c92e261cdb3ad43)
(k 9 21 0x1752d25dc2b62cc6e8cd31c204ac9de618b89620a134cbd0264c4966314ba8e316222e6899e2e2564b796737a5a4ba98615e2c4ba9b66f82ce2c46d9be8b85d4b59a689827c559a67b9aa2b65a4668548b30fe6d859c3cab221c59c0feb390e3acba9862b65a4628d52c4162b48eb36cdf07b0698d52ccd198319a6da3e8d845c36c469ee04d9b651cf72f6cd98f55c51d6f34a58c2ae2ac55cdb0d531c57a2e16317a36c6a98e34d1f0afb42564558a337c1aa336354db30eab8c48875bcf73740df1ee59826c4b88730e599b623e3bd0b069d1f36c47ccf97f45c77ae6ab88b8d385ab1ec388fa16b1b266f447c19f30e57ce345c8f82f50b175224ef07198745cf755c1a12ea77abeb7aee058cdf18e42c176d99ee6a99d02845d71426aead085a8cd1921ee6a99d2c6e086d8cd30651d8116303128b8ef235ad16a3345698603d9593bc8b95a2345a9920a32b26f8d33542346a9ee14219a324ab1663dcdb1b435a11a6186397542c6d8b11aaac9630779961b45aabe01b491354589b61aad0b12cc836d170c31b625c649de0911126d8c928e7b82ce6d9aa21cdf34415930651cdb3dc8d8de8ba95933a22c638c915a28e6a9ee30d171572be32d0b0859f712651d8919302f9b630c558c71a650aea2b4ef2f5690ac8df15951c72ca3aea162639860c39ded39bd18e6d9d6a18598dd0b31d615aba97f2ae6f85e8e30f715a5d42e8db1626fad20c567c639c907baee2c4d099b55c55c699792ea315693545a42cc6acba96930c3acdb37c5a51746c28e0df1661a4f73a65c5a10df1dec9aae5d447c66c699de37c2ee5bca39de1b68f8cda2e0c310e348b11b66fbbe2de51c8f91b22e1b651cdf2ac21c588db061aae62cbb9ded9ad216f374b48d328e1b65a4724b4ade7b82ccdd2365a461a2e08937eb49deb9818eb791b2ae779171ba0db5a4df57c51c638af9be75a8658d53)
)
)
)
)
(k 9 20 0xcd9ee45cc98778f75dcaf817b324ad19a718669bd36c32c6991b2f645c74c6597954c46c2b48919a23665abe0cd1c6658ce912ab9de2c65645c4b1163624324688cd1aabb9831635ac1ecbcaa67b830e344bd42c7b8634a13266d8d3089162668ad47c804d0860cb588a07130ce52b4df5a40871b661cef18e5e9d60cd33c5fd7717719325c6ccb59590bd334c70972d6334cf56c0cd1aa2945098e2beb3ab66d869a861b62e65191b0fa50ceb068d7712a36c0a16bcc5aee61d530cf31ab587586dab6af9430155a10db734a1326845592f430c6d8ad96f2be54ccf3342b2638c51c635a6184b97a569de19e16730c3955f2b46d9be18d23e5dc3665cccf19aa98ad34c04c8cb54cbd19a679de15312e58c669b65dd433dd3903ad5f3166d4e68678ad5cc14a204658c342c628df1aa2b26440d668db32b236d9d0ad1363263ad9b6f4b397a17a23666ddd0aa1a21a4c53355b03dcd79733bccf2be2cead8eb54d392ae5c52f0cd15f46c5bc8d8d50d50a2668ad7346b5dd06a92a5e4de8c31ca0478cf34c8b9aa3ac36c69a365e86a8c53356951c1bec483952f31eb986696f15e3ac5bc8d8eb30e2d2669de0c7335170d537c5aabe034cf7354728df5a547038c779861ee6a8bd45c634c48bd1ee6d833ceb1a636c354cd51d5708b8eb1deab8df56d31)
)
)
)
)
)
)
)
(br 110
(br 190
(br 158
(k 9 18 0x2ec34c858c592e57c812d44488d1171423821beb49a908bb3237ca1152ab86b4cc942bf8e98635576bc548a28a937c514395a962c664ad9f75bd2f0c9a5e37c548acb165a4a312f2d62a452a6232c17b1a623aae15737c2dd2f57cbf845cc59695ec18133d5718e35e61cbd9454bd0b2beb380c9a1697a8a1d62748babe4081b657cc742c32d1723637ca94c5b11c40cf192ab9ee0d889f0e330c514b6aca5baae8b8634af94516430cb28490b3275572d62ae2ae57c57d671968b8b3394549be12e394bd86c55731a2daa296336c518166cc8cf1642beb38ab19644ce51526f8b7827481514a39570cf1922f57b19731651ca91a12c65156d3dd2f055cb7b2e38ab685b55751cdb1a614530c769be8d9320db18e9788995b1a22a4df16e1132e6af9d63dca38394db19e30c898e2869b323443883895212e604f09b10249023225e8a9284316858f759cb51812e66a4bf8152605af5ece597359d8d10b09759c698b31d67282050b0e63ac548f7274b7014236d9331c678c31d61423ad132ce9784e8cf3dca311711a344548a513a2ce2cc5289d142154c31da6f8173634a90aa1324eb42132e5828c6349710b22e3dc9d20445c679cd2d413ca50d32642766d86d9325496665aae02a4b696f36d2f17318638cb7a2eab9651be0c722e37cc31171be76ab68d8294d106b45e9428ba3628c08a509be0d21c4cb5a589)
(br 157
(k 8 16 0x2de12e34d5905d334c48728bd19a184ad09719d15a6694606dce3186b392e65aae2ce2d21ccb88699135bc5946d8cb33454aae7b8515672c65942a5570624db5a4b893153cfd0aba8a0cea8ab995719a5bc5697b564a782a4db030c4bac635eaba8a4c4af94f058cab92e5bca10d292e59ab25b9d61c32e2ab83822b4b758d4533e5bc4f8a3058cc99592e2ab861856ac6a292e2b22ca2b5571630aebd99a5bccf42c28d134bc16aa298915a64c669591b6186758564b197b2dca78a93dc2b627ca39862ec53859c6687942cd3051965514b19ee7e86dad68f87b83dccd8cd0f253d2f2aebd8ab9853366b4d3050ad258ca39570aac495f0724c88ad3f446a8a2d2335472b228a699890af95b55c2fe55d5f34a5ecc4ad22f65fc979a55151305b8990dca288d38c2ae56d2f2b21591ac98abe759860d88bd95a618d2a5ea295f0bda5e55d593b4df)
(br 163
(k 9 19 0x1d33822345486397a1fa194de8df0c71be1d5334e30cd1ee4bd730db34ca904b8c4991285d510209444cb512f1ee5497a16e2a4668df16668aae0df342784d2b3a3f4c08344c33343ac7b8ce8fd3526698155d7b19d0604cd8fd33afa9c570468aae312a781867e99d312faaceb785dd9d0549c6568991ee08b9926d8c33f5330791322b44e856cb392e37ce50ab8db22e31c718ad3246995205692e37cd31675ec324978d31b654b223445bc44d572d616736c89a3616725d2f16737c1c4d16a545047cc09c171437cfd1816755716718615733c4c8ed1b630dc50b399245c6982deb3b92619faa2ae22fe5ac97830697ae22feb395b2d6a29334c457c2b56d2b616e3246191f1c62d436ce0ae22ce729fa22e33a0f6cd8c30a114a3945eb126d8a79813263251346c33434cc49670af2cc7199e044b3a57d1b0792da57d7f3122e247ccd30cdf5a422e3347295f5a4a2830cbb9933165ed8119d1322dabb99b25c2b4cd0688e51c6678c31da6faae1be6dc37da519a5bcb6864cf71c53ad7b4bd59)
(br 153
(k 5 11 0x1672c65acdb18e564898e30cb3dc15eb3a361c515a8d8ab9ee42d4f)
(br 152
(k 8 20 0x80458cb790b3f4bf8978db1be2ecbf9a51fa0d08824c9bf18622e3ac468c31eebd8fd1a60b719e30cc58db1fa31d2f42d631915dc216978f75cc10b18e9786f902e097129eb788b97f1e53fa5c4dc8859fd6654f5ac37c69885a5e3426e56b0cb8c346c9785bd2f42ded01752f42db12fe12f0348c34bc65b6e62d0b1c646c7b85c56f1762a4db3f56751451459c1a659c624cd90b3f4b58b237d4f0db2f4a10f2b48d88a917a366694990f2b1a604b4b125156516319a0fd1b6b1ae25ec19232c7e9b61e42e2b599a37d6957c3347147eae223eb487e9b660c42c66454ace0c347c8bb0636d4517b4bd5b)
(br 162
(br 126
(k 8 15 0x2b4519910518b70ad0ba64ace63a168f8759be0c337d171a916d30a644d088216628c4989f2ca2ac5704b96f326ab850a9e58ceb008c4f9e50e24c9c904baae58cb38a1644c337d2f0c71960ca2ce5ccb292e16661465ade142614bb32458cab3dc18e04bace56dc930c8107932228845c651a62cc9916706b1562e99202eb327245906a42ce978d1a2ecc859cc7186e092e0bab78aa0ba2482e8f240830c398512049d2841962cc5d89945c978b39e3194194ab2a4db)
(k 9 18 0x47c6795a62c47d9d42c15271a2e056b9a62cdb83162d4e51024b99e858eb0729cd31659d0b45d590679020fa4c8d113a2a4db02dcc71b62646196f45d1305b9931b65dc618eb47c0a115a4ba166794619b5ecb69131a67b8324971570ad16e2a4b30578a955c5dace8b8bb8264bb96e34d6b3dc5ac7b4d898559cc997f53ccb1d933a342674e2ada0453dcad030cb73ac71068ada468b98ad1ee58c9b1a32e60b56143dcad33a344e2adab781c333d6d44c8f8b68d118e75b2609d0590f72743e96e2344d97126431c5a8af2de0b716a408d13ac7169453c75866ceb5bc60cb99ee16e39af60ab16e5680c26143e9420576dc9d2dc1db25c572b4c70b18cb204568b79b731cb50ce94216333cb515a07125c638db64cd2946858388a30c90675676dc7131c1008e233ad8bee649d636ca94bc1ca978a9056344468bb0a1152b28af13212f1ac8f8d30d33941466c4490a31848108b1561165997113e06b1fc388518ab2dc6990212f23e28c89af634ce526419926c468899a6228538b304bdc13c2ce828d2f264564b308d0fe5689240942344cf19b15914644d570cda26b5831c5b95a6c44c84d996979da2d60c5aae5bd2f3065ad970e09c51da1a459c5095a0b725c55932e482283130ac8ada22659c67855cce8d62cc508ab30e978cd9875ad7b059dc930e5bd6b34cc337c60c7191301a6e485b4b72f6c1986b39be1be31c5b4ab82644697b59c47d6337cc34bc2ae2f6b1a5e09718e54a3e38cc9061ac61c660c618618ed5b4bdace8b84b9a52da0c32dcc991f26432c8f95215231cd336d1b)
)
(k 7 15 0x322146113395896c4cc86459918d624c59a51cd1b742cd29f736a18e3ac6fa3e326695896c56304b8f7336518db3661d68983ae8fbda3421d68f86593a2d5891b53f563051a3e12e6d4c2ac66e58706db663326156330eb3ada075ba631c8fac611f36c342b1aceb68b299637d1b1d738abd87e8c1a3eb88d985b96d64d59)
)
)
)
)
)
)
(br 175
(br 158
(k 8 16 0x715692ae634b69b12ca13e3b5390a193131cfd16d1926589c8850af62ca181fab793930c688bd1961a56e4284813256504db166a42187e9d527262c5d5b52f19f2de1a1312a1ada5649fa8e0ed284142224c30ed294590a11da36863952344df066aae2642fe5b4b29860a114a5d8e51c6079294634fd3623822dd8930d691da6f8b2826259497b8e50cd98af6dc4bc2cad79433f4d899aab9b616e55c9896b09895e31d2f05b8a528e618b6aa66f8cb5bd170bb9692da324fd0ba0db19625cfd05ccfd36c718cb55d1719e2ee594b69b1065ac650cc1a7e2c65b4c69892b263836d3f10ac397b0cf2e632c638c355d2f42c072aae618cf2fe3b4c484eb621862dc5a49f152509be0eb15e508cd1861da6f8c5ade142b1a5e32d13)
(br 194
(k 6 14 0x11f1d637cd79713165ec18e8d90b16b2362163ac6f86ab1633d2f0e359d6d10b3325a4678b79831bece88d92f2e6b3aca9f8c3aa616f2f61731be979674fcb4aca9d87ea6625e4cd59)
(br 198
(k 8 17 0x13f6bc559171bea194f17129e06f9327591b23e5b836ce53d2248758cf1b637d3b14297833d3b44c668b994309fa0b50db331623e9d957226ce859d392c6604ab93f6a43ac6f8cf06746aa5e859732369f86197354c23697a9ec882f4718b74fc59ccf23e1673025a4bba868b89fa5e11b196218408bd2dceb0ab91b4e417a3550b4fc77036d173062c62bd2f2b2a1850d174cc9c9560b48d51dab386897156497a864e43553f1711a24bceb37c89ada1aa2a407598629c578ab23637d2f29425ea1b6663c1be978cd2dc1af3ac8da5e075b5e4e4c719a9f9b645c5c4d5594fd)
(br 126
(k 8 16 0x36cc486cdaf2ce9f953061a5e5a46f8db4ec1d635e6d90b1be9f89fade56c332a1aae2d255c8bb1623e37d3b061a5e47d3967425e47d3908d9b659c718df0b39bb31d0b4fda90d519236c6685fdf12a659c34c2868b91b27e6d86d8c33ac6fb320675472866d9676b56908fa7251d8916415e0a7947284a70a1939284ce956274c736c21c6d8cd2ca08fad2a3b5a6183c8c335453c3864fc4998e8591f0579427599236836d5727e3ac14336d8127e286d2932b88b19713726a417f31c6fa863565fd9d23e266b3b320baf690211728e6849f8eb36c718df2a56d)
(k 9 23 0x72a860c758c31d432a68d93911b4fc33a4fd1b196355690b73ac62c4fc98b022a49caae3522b6c48bf98715729e3baa1b12d8850d9d66442c8d831cdb2de8b88b9be0c4ade6e4cca8653cc38c3a7e4e4eb0d49172eeadaf6d2a5e2fe50c9d93f0df13131cbd8eb4bc9c83adb133219d3ac6396936cd4931395ad11b072bba1a56c47591b2e69fa5e2c6ab95312f4ed910715e912f3953f2a6312a1872b0211750c6586da7e3546fad225e394d78a10db1d631d432a653c9cb5a1be36246c978df12f6653f17761c18e6d92f1c637d391391bebdb3ac18b197b2de46caba263026744fc6f91f4e4bdace22e25cc19670c096f15e394db0c48711326da9e1571866da2e4fd1b1b72de2f46189f8d89b3394758a92652f029cdb1c633c994e450cab8af27e1b644c678d35bcd50cf31e6f8da272099294759394bc4e56712f44cb5033cdf234204b50c795718b5a54327ece88d9571c637d393341431fd170c31b6334c71d60c09b644d1b16737c45c45cd08b737c85831c579c323ee988f93e32cdb03d335435a437c23e6d8df50c89ade0c4b0247d1b56c1ab37c37ceb50cb7ab219f3245b8b4a8e0a196967d4736cc888f8e2a863c62fe6fb32ac91355c2ac6691f1beb185a4df1172362dc59cdf3342acdb54c31c8f8b71d637c316ccade754bb9874bc36c6692f06d826cc92b43c6a19aa6384bc6d96b58c5d99e8586a9be28605d2dc638df4bc51cdb3ad3f01b6a190ecf9c31433acad88b8df0eb2b245c6fa86147366eaace15950d1f5a4978c485a4ab25e1e4f18df19aa191f58d4f02bc669b61b659cc746c31cd50d50cc983564774c78af13e324cd0d51321566584c8ab2bcdb45c75a86236a994f06da1646c59ccc9aa9fa6627e2dc4fc999b634c56c9f9be17f16e6f9430548c71aca19da16e6d9d62b255cad8f186185d4bc6d9d68f8cf4e56d)
)
)
)
)
(br 185
(br 162
(k 9 20 0x17631c25e4e56f27e1715b4acaae5b84c95219b4e4a98a98539326a9a613f2dcab9870c985d7dcc750c5bc332a18fd3241a52de598cb3252f0ad0b898d2dea197b2ec47cd316a9d86aa8e1162643ea354b29fa649561911911fa745852e24a81f53f22c12a5ecbb39251c659a21a205d2144a94631c6e4bb96508d13b34ab29024b85642e8a111a2556b1656e4bb2de0bd92a2b4d5614c92dc5bcd29650b386b166d79473445ad692e26142ae4e4e49652cc17472599116614a1316b68979575ec0c7115391026999e28e15e1542242914e5b42bc9b1a62dc5644c8c92ac324638d351cd503244a9aa578d318e2cc224bb142228b487e84a9921e4d517459cd28bb272097b325592a5c468aca6d9ee02dcd55fcb385b8d2b0a5b5393dc3dd570af2c633a5b4c70a398e18ebd96d33d2f44c12f6140b718e97b2634d6517131eb186a953097b26cb8ce85d2ca7e94359cb49570174fd15250d672da5a41fa2eaca9f9b68d85bd8327618e6d8769391772da18ea19571fa618e485d15250c639b68f813d3f42eb8a3b4c713247d4709f8af2de5b9472a60b7204c29475fcab82ae4e553286e282e895594db3dceb0b298e5640ba31cb7ab22a6564db55c2cab39fa01746a9b5322ac835ae24b8b890a5bd5733c2ca658d523e1632d46d99e2de159714b28d52ce3682844e96e392538a936cc74bd0b)
(br 194
(k 6 14 0x1695bcac80bfb862fec98c591f67cf72263ad6d565392c60fd10e31c8d8db21654d1f38e45d5b26611f36d3f)
(br 178
(k 8 19 0x9e90b2646a99d2d666436cb399d03cb4a334f71d69c969064cb49772f6578ce8fd1d73164c4b699960c2ec6585b8d89fa63477d6936c6aa76b78c58624a936c6a85b8bd16a126638b364c6684f5cb0b699772d993124c56f16f326bda5e7b85b4f78c98d79932de5fcdb196b198e8591b50c5bc1d6cc9632f69c96912f2765a4b78344368bd18e34db925e5acd51930c1b1a31d6f2361973dcb791b5a4db06192e31c7b8578c736ceb0979832b236cc998e85a868f81923ad6f3161395bd672627b836d2f1fa50ccca3e46c6549885bd432d646d1f19eb4aa62725ecb491b26254c3624ec8991f58c5797b23697ab60bb9ee42c25e5fc5fcc736cac82fe3352f36cac9eeb191b2f6a187e91b56c27a3f56f236a9a2e06952f19a3f41762896b354324c1ade1761633f4b48ce9392d266bae1634bd6f36cf71673ae5bd1b05bc358c736d832ee75a8633d3f)
(br 198
(k 7 17 0xab81ca32d0b55c8999e1fa68c13215cbd32ac4a2e46cb793f03dd435bc2f45b88d11719e0bd4bc678a77ddc11c562c16e17a6db925ec898eb0eb1ee33c76aee9c9331170b717a7b89c95336d4316b19523e6d9771d69faaeb6833d572de4fd67066436664cd0b92c488bb1ea193327eb6ac60714c48cf294468b78492f5574f49d9535a4674bb8eb0f725e60d4315754d71)
(br 182
(k 9 21 0xb78598d31d642cb78e299eab9692c6332715591811813aa664c4aae5a4b18ab9692d6acb2e25e6043f4e2817d2f19ee188b96622c45c1ee6da5e33df712f38a32a285892ee53aae312b49631cb19955ce297b2d25ad5970474c72cbf85f3a638e302bf8e3ade599771812de2fe7e8d55a4f70bfaae5a5130e0ade2bc5bcbf8f73f4eb51c55c6a96b4cc05d36c156694cc942ac8abaee354f7064cdb06db322f5590ab2ccbb9ee46d2f07b8b34bd632b69c80e29b6e0ab25dcf72363ac0c916e44d7f0db5bc15a7dcf733c6aaae1ee17f3dc66ad27e96b17b4bd4714722eadb3a1573dc565170cc8b314e36d391a13324e436c8d8f727253aae9784e52f58c9994716954d8b1890db0d39b65bafe56403545f5a5472c633ea9ade28e5dcb59530b1b120b72bcc99aa54cdb5fcf723642c6fc17cb49b619658c998c991b2c66d8c485b9665a4bb9eebf8b18cb63d1705fcb885bcea9b6c49933dc654b889742d634bd4302859913a2f46d45ead62a4db1990d52de19d62d5736d592ee3ac1ee3ac55ad25ec3dcbb8d31d60ce5c44099f0f26daaea18684668649173dcc78d31d6a1ac60a936c67ab61566cc18eb49b634c1b6ca8bb36e5bcc09eea9816e548cd191604b49b61b675a8e8f828e0cc9b6ca9470b5966b8a5e23e6a8599b3196bbaae7b943067b2a62cc7ac61973165ad2f46cad8177235572c65b8db3ad3f)
(k 8 16 0x7e9c519ed0aae10a18645cfd2aea3845cfd236ad87b8ada8e0c32a65fcbbaae58c3f54727eda82d254d4723658cfd362d6b020b355c9f96328e744d29ad09f97755ca398b5a5910db2365bc5bcd896b2c67b8382d3ade5fd4727e33d9516f22e46c3665acf719e0f745c3b4cf1bf5fdb555c54c70450cbf8fd6d55751c2de46d1728ead82d431c619173f5ad17a344428cf2d6326604b78cf55c33d5b5a497b122165bc7046047112f645570638f706695333c57aae5b8a317f19e6585ec858c98e2cca5e1532dc2f631cb72269797f5bdc50c8a5e5bc3967054355c28e5fc42a8655d6976433c14667836d9917a694b72867b8eb4e559)
)
)
)
)
)
(br 200
(br 180
(k 8 16 0x10b1ee34c55cda91b4fc989aa03353f55cad96b26232d0b061ad646da5674131734de9aa594d88428254d11851ee6489d355a51c511346c2766a86789b66cbbb3abd830d1f1be6990b51446c59c8b8648cf0d32f4ccaae5681e4344c58c930eab96659cd50b79a51be44c68a8e2ee42c3aa0dae2b827a42dc8d8d53454732aab88582f4ad10aa3a662eea2b3a29e1b6a2b26b6898834d5711746c35a8b9be42a7a28a54c9f89f8a56744ec1996744e9aaa2ace2de28c6693b28a3e8668a522e8f84c44b98e1174f4a993128a61830a6394a1748b9b60f713af49c10c715e9f93b354790a78f247cd689d96716753ca99456143697118415ac296d08d0f22b4c2a8a1ee1b4858db4ec10a2959935a9e99227e46c528c32a65140538baa299d2dae288d064b3a5ad650a7aca4f5ad0c928ac28da3b24fcca9ad2a61861eecc9ad4f483545254a13f419d1fab2a7651c30e6cce6aae5953d0320e589)
(k 9 20 0x6fcdf5acc19892ee11f33ed99c53261f57058934e312ad889aee63d5708598331c758df09999f1b68591b10b1aa7186d9d637d574fc39e4cc6cc50b8207936d9d31647c3dcdf177334c0aaea38c792f30a25e858624978d536c8597728e8fa9eb687158d0c921616a1aa42c35e549a536cc9ac62ae6fa5ea7865d6f18953cad83dc98b1aaba7615b1933b656ca79b64c45da1646c46c1ca635572dce30ab9b61467e92f3ac6fa7eb28978d13821a251c55c468e5a72df8b18b1ace978664fd2ae85b1e3ea2ce68b065dc1b642d2f04d8c31ee46c5b9923946993225e12f5b5991ca2e8cbafe326ab8619be2161ee468858b77342dd8d19d1b4b686758f32e5b4d13541be36816e7590b324639521862a4e53f56512f2ce6ecbf9930a98d31862151b09f08a2642e9be4bc1da634b310b25cad71416e3090a9120619be64d6d1673266990b264d50db1aa2345688b8c31a964cb78a79656949908b90b33e648c72a4fd5c42c637c9f95b10b1a63dc42d5b19353d1f1933624bc7b57f216b39aa0d37b4d89d93b5855142160c93dd7755cbf93f2de1be30c85ac638a6045bcc087284c8db1427159955cfd0665573f58b2626946bc619310bad8aca036cfd26242d8145c42d3f56c6b5470618f71be34c990c908a2a42a4d29423942aeccb167ea8a624c687e86693911717730c85c1e3821a35dcc30fd25e85b9a30225cdb55c63cb295758c37c8586f8db45c37c7756c0f232a595c355cb19dd12f51d8b5b53d)
)
(br 205
(br 180
(k 9 23 0x59ca78638f71be9f95303697134a6c4669896f41b6324fd1be355ad157064daf0cd5fcf723e1ee6fa8656c15e47c6fa8656c8da7ece8c49872fe4fcc0b0a1961a68d8df3123553159437c1b6354649bb1b417b59cdf18e3dc33469a3e1aa60cdb50c3546d8fd16f0c330e45c7b9be0f737cd51b57f1c56241862cc579be44c5582e8d536d1b0898df1ee6a91b34446cd296f0b79126a97aa386d8ac99d65436de31be0df30e2f4c09ee0c337c6a8bd2ee63ccaab23354755cad87e86d8c73668d8dbaae0f708f9866f91b77c59c55b66a195b54c23e8d8fd2fe1473dc718c90bd1568b90b11723e2bc5e9b6a1a9e6141aa45d570c08cd0d536cf722ea181b6355472a645cc72ae8da66b681fa648c31ccb783dd431fa46c451be03dc4e92e3c9b130ae09992e22ce564d10f73241ee4fc6896f30ace931254d50649fa46c0e23f4953547b8eb055b26698df19e32c34cb6837c679126a8c92b45a8ba22e1922b4559ee0ac9a26a9be1a23245699e4683dc8f8f09a239450b3a3f5655145fc4a8388af46c8982b6d087136e638728af2da63cb786183354316630c6495e18e379fa1432bc639966d8648cb13e71a2e28c2b2604db1d69f832cdb19214519a638b313a2946582359935a11aa38a5324fd3dc42cab89733d3d)
(k 9 17 0x6197b1ee11f36c7686491f4bc858bba661ab1466d90b59d4f0ab25e42c324768f71b662437d8f55c3dcdd87ba9ebba8611a624334c0aae5dd4708f9574e49991756d6d0c31a206193337eb594770468b5215b0d544c6fc021933245a8bacc86185195a0ed37cd29aa06fc02735990e3262d286f9a56d4694b39bd3fa64db110464cab9b5131694950db1c63ac69869ade37c31cb5175710b597770437cab9e1382cc818e2643b4d5804619be694b7ae2c683f4951862ce53c64d530b337cd50ad89791b29cc907e92a2b4718df35447cd316a2e8f69d93b5855145b45083f4bfa8a4ed1f2720cc9fa5acaba8a1562f4c49574e4f70859b330647c579b63ad3f06186396b3548da8a8b844cb318e054d6b366b38b6aae9c93b28a618988c345cdf5942ca0cc8995fcc79b628d5715328ab79390b794554ca39562da594b78c92f4f723616d1562866d85798617f31d0b3f41c651d7f2de31d1b45c1d6b290b2869f836c1d564c76b2a5ed5728651d6d4bd3d)
)
(br 210
(br 180
(k 9 17 0x31221619236ab584a8410f28b9ee0508bd45cdb1fad68e68b584b9b67b8df1df2ee5c51760c1b66b4b89fa66a860d31d6a18a18a7b5a5bcb88bd3dc5accf1be9d86f96b23608589b1eea1b9a4c4d51fa2eecea7e19d4fc9dab629e5dc1be30d6b674daab217f15e8b9772de1a26f85fc5e8bf9a2c488509f0db22e3dc71afe7e8c48a70d98de4c444afe6f83448d2ee22e1ca6f9facba8e2d61b6a38bd19e42d3f13f1beb1837d430cb16b3169f96f18351dc55642368b89f2de1fa9f8cf0619ca624689beada7a03a86935aac85ba8ea191b06b46b49d344649991832b255a8662cd50b70fe32436cd50d256cfd1590669592346a9a2ce8bd5b453c36c9d84fcdb1aaa79fa5658508f87b8e2648891422d447c859171ee10a674898d346c19e564d12ca30cb89be2e22844a9fa468388fd05d8c3254c9216236224508b5595c50d113a5c4e6837cbda263246d8121172ec638f707bb3a4488b8ce9ee6892a09f1ee4a9718045ac2eea19853dca3ab20579b638d1727e3dc6e4acb0a7047935545)
(k 8 18 0xdb63c9c8978d69a731e5dc8592f50c3542e2638649d636d2f2ee42d1f53cd496b5b4059b1e1eebb9aab184c4e0b2e12ac28734989aa2343aa3dd3108591a408b530a5b86d90b2fe71a9eb88fa87e4411fab888f85c4bb90647e011421e54f5b45bc2fe1dcdb4bc7b863c411866fad6a28979814f413123ea296f5c447d81312a388b93f0fd37c46c37d3f266236a394f061a365dc5796f22e4cd9d06da7e8fada23644c9ea7226251d8911f61423e5dd990df33e3b48fb0aa2ab606bcf723e44c3065b9d631c6fa5e25e85ac621660d6f171132354688a116d29e23eb89313721523544cc02208d881c571316e693133a332b592a3623ca8a28a4c4c497b2c69d85486ab325fcd8a721b1276f48d10b335e63c6fb329e81329791b27a758649c63544bcdf1b630637d4f4fc2369f939034cd52da6d8eb1fa3348da3e1aa6f8354618db5151756d65)
)
(br 215
(br 180
(k 9 22 0x59d3b53c0f727e4c4cbaae0528e536c698e32dc5651711f22ec186d8b51927ba8638864b621313341844fca18d133472b3a468ce8a12622f64c4cf1430e261830c8d6c4df08b8f7226113235bd1be3683d1b7276344b883dc8ba86ce985634d511f1ee0d53dc254529b6a18df29e332614a16246b4b882ae5b8eb4fc8b9b60c6b3aa18c6a9e30a6d46aa7e7b9fab293328e0eb1fa59cb722642c6191f1a62862ee5acc93dc678b38cf15930cdf0c192a44d1b063cd0ace30aacb3a1432b5bd1171971b72dea18fd3dc3f50b32475409f224acbd2ce9c137a22e33c9f8f72b2c28f20f72744685dccbb3aac895344d5050dcd684684ce8d556462cbfa260bfb9a3f4d899d354f77142ee6655919360c0957a59d07ba86cc889354658ac8d51426f8fd595450c19176b4679472d61ed2ded19a131e62cc696b71458cb28d0a8ad888b85289d18f1168baae33c12e215ad17a3454762419a4a9993120c751dad2ca19a9f8d685298f664c91c130c3350b0b306f3241ec2ed891926d8c30b295b31d0b45cfd051cdb45c3f53f46c312689ad1ca35a594335b10f7050a2eadb12678362b3b06594ac96b199624c337d3d)
(k 8 19 0xd993153cad86a99531a1c60d44c8fd1171866f8b8b26c484bca7b2637db110b6655730236a62d7b14f2d6b7804b9b6ab96e30663a163ac978df4fc17f36d5727e18937d534e56505b8c30bd0685896d4ca8c35ac85885b1eb3827db5286bbaae197312fa8d89170db6249fb2a42d5b0c335a3dcbb90b58c3ac8b836c1a993362265893323346247bb021893dd39063d936649c9813f5570d898142d3f13956c2f6ab8d69866faca6353d0cb810b59ce53f4cb8d1675b121136259cde8fd04c8f890b324fd18f6c53d1b76746ab324e444c8d94315a2a4979670899531042e88998313e54ced1866f853d8322637ab3ade0b71d642c63a5e60cb3b26b883245d07b96e133174c91867e8203685ed5acc7b3a4e42cce08d0afe19711b6a4d09c15ac42d8f2e22364bdab07ead64ed7f59c5dd4f06face2fecf92f54cd50dc8276f6ad654c79355f511325e5eced61545)
)
(br 220
(br 180
(k 9 19 0x8f96753c9f86ccda9a3332a183086d37c50c2863446d1ca2d4716c41ad1c4ac86d9ee45c192389961866fa8646cadb3a19e2868b86997b2627b8df0d117ade8d69e1634d50368b550cad94f11739a4c49d94f30a50b1219d1b423ea7983614306a19ca7eaca51c7149f8f68bd10b1a22f5c550c0f72b4468469a20b78da634892f54335436a2ad7f2ee5bc998428689bea395b67428e354688b717ab38a3a2633a6da360d5153714cc8da614fd1470aa2f45a8302a18df38a3698517a50b12b680ab2dc52afe5ad172ee5bc6053f072b122146051b0c499e30cdf1ad12a394649faa388d83c8c93ca6ccfd59c3623f53f1beb1845d1b1bead828685965715594f433c8586791a1433dcd516a08a15a4686f48d3cab28b510b06d23432646c6d594c906d3ca5640f715ece96d1c4c9355991b50822245ec59d431fa13e6ab3a27e3f43f51f0e696533a5dd431315adb706d90b1fa8fb26cc86a89eb42ea92a18f16e3f567044d1719e3c966c28678b539545)
(k 8 18 0x2c63dc19732a72d6f54cbb9633f49f823e50c69d772cecca9e51cd483551b56d6d14f3863f4a38e59672b60b3b5a2a4daaa656d3d15b0fd46d95604bd831ca12ce50d636241e464a622a61527d4a19ee56c9f815227c6a9b61c52852f27e5dd4f0a91aa44c718b59beadada67539069d77664c496363444c59cbba9ec28c48d9a3e62c4bca78df1aa988bf9532c69d84c4b3ade58d3d07ea5e62c5fcdb835b167ba725ec47c758df2165fd3f0d88c727e9c94f13f46c8b831d6b37d5b59458c548d50a106ac0220850d1734e4bc5d27a5dd993520324a1174fd0822eece9391867d40971763b9531464a86109785ac25b623887b9673f4951e41b44a90a1a62dc3bab3828d676747e92a12a30c978db18e8f9126a865db13b276b0a1ca0c918645c64c728a94bd9d6642ce8585d236d88df018e4ba5e4fc6f82506d175991ca7e88f8c316a37d39059d01b324c4e692a6aaca51d45)
)
(br 225
(br 180
(k 9 20 0x8f8cf023aaec5842c6d9972368f856517142334df1591b642cb5afe01bc339eece8eb4ecb590b1beb7a8617b2fea195b2369f842c711aa3f48991b53c47c9f8ceb5a6c41bed69713dc0f72dc8d16a284cd1c560c6a9894c40db3661fcb38df77c55aa6183684c0863b121863546481d6618b737c6aafe0559fa6487195a37c37cd550c1ee6f8db286c486d8df46dad06aa86334428df1d646cd10f71d62de6a91b2f5471430a38ab1c6a19aa33c85a9e2ae5fc6a96f0c3aae53cb1b1e1c63f46a91b51c46d834fc0f7142a3953216ab83554750c60ca9a3699ada2b21fa19e6f96f2369f862c8f9172ce7e97f236a7847ca78df30e7e96754c99b0a1fa37c324c314f2b65b553045196858ce8a194f42c30e4c5a354cb68ba16f15e6d8e32262865ac2ed7f13e143344b89855bcf70f70f75bc57a7e33c50c5b89d0ceab25b4d137cd50c787e9bd60cb5b3204e97625cf71be30c858cf684804344e0b626d47eae20a19bf5fd9d0a1afee6ab2468cc8a1844c7134472b3a0f7324fd5954509d9ee26262413e2bd1727ea18c48d359ccb0d694250c648ab9452b62b650ca38648c315eab8c736d171654fc6b4529891ad59428ed68c7b32294c93dcfd02d6bf98f36d1727e8d81ee55ccc95b624a119a13652851dc52ae684ac91b3625ac6b4ab999624c337d3d)
(k 9 24 0x3961ee38d6b31e3525c4604c31aa3ae67d8951c624b89cb047cdb6ccb598f4e472d1b05e9667ba5e0833dc6998f1c644d930d528e30d330c0a8e63d432161990518cd2666dad663c2866dae28591b036cc742ce31be9faae0f76d4b5876a3eb198516b30623e46c6fa8e4cc51d3f216ad85597123644c7598330251c85a9eb693106faae0b693b36d1f0d30b589b30cdf1c623e59c2689b3dd574e45ad1b2de25e0f73a62d4c2a72b38c08b38eb1eec48d32163553154c2ae5c50b23638c6f8eb4fc47c8d9311b12de33425e758bb3f4c92166054f5940da9c55accaaae58cb3b522ae56d990699be32a65cd69672b61b630d5711746c36c6fac67e8d6b621ee9c90b6041171ee7d5b511b6b5670b3b7ab795b32a042cb39b6978639cb13650cf71beab95b5b58915b27e37c0d8ad6204db2767b92f1be45d670c498632485a623326558b594c6a7a2727d4d895b34e2de5fcad8c997f59d531671b33ba685c75ac19f58cb59676841fab39c16c476b1e1aa174618c29c10c92163546d8950ba7e86f5a92ce666010abb52734bf9b531e4edc576c32e55d2f30644c2013bae09856f56764c382e686a5972fe6155329e1436f5675bd710c30ee9c137a5ed675ac774e8b1ece829e37cd32161dd0724a96e6a88b92f3b463ce396f5c58d0ee9aa30cfa8b59d530a6fce29831a2d48978c9aae2c65acb3869cdd9b512ce0a5e4f438c698bb42d8f6644bc0ba6a8c337c37cbb11311359d935c56d0e68c18fd216ce9ca844f483249c89910425e5ad8b2ce4a89c96b0db1863ba5ed6b59c37d5b6743542a44c8c91041dd156eb8bb67475dbd1756d0204c9186978f727e37d3d6647443f4eeb324c43f5b51cd6c57159545)
)
(br 195
(br 162
(k 9 21 0x18f4bc775bf33a69cbb963031cd537e30c30c8134e3eab194770468b5208512f1744bd397740eb3252f23475c6d88046f8963dd2f38237e56d089c15acd518602dc5dbae6d93d1a6c7a1613d2723dd572b6bb87b8804415adf566467c5acda9ee44c44d6715a1b67e8684cc9b519943a59cfd1043164bc4cb8a3f46d92a54826c4c8ad354234264a993135459c2ed132a6768821322e8c337c2a616a36dbd17420855d2f15744cc183552f54dcd12f09755c6cd6705d6a56d0979572fe28660d53734b39312559306a5bd1b114354ca7b9a2e8316a797f35254dcd2624a8c7931382c6adeb88858d09921b63242b659cb5b32264176b195b2ce648ba7e84bc6f91f58cbb94f76442c31ec98df4bcbbb3a0f723e2dc4c8ba9c87e986099192d08b58fd5c43320d654cc79711c43dad09fab385910b1fa31d1f0e31ee4c869ca98a342c5d97b32495042cbb1464a81223e0b447cc71a133a0b4b705d9fa2dc4d859cc596e26c953242d6638b70c71ee47cc92b45d056b8216b0c90ba7e90b59cbf9776c459ca79777442d6675671c644c4bcb5a1626c5ad7b684793545ac7c5390352b59ab276b391f1dc34c9d95344c7904afa8d49b10591420df46cd32f65b45d3b5850bfb9a3de5bcdb95b08d0c31e46a8c93f4cb8d167410b2dc6d8c91322082658b2ce4a864d2f08b8f765d6b23e402174468519972166d59327eb385186f9caadb3a1aa099804410fd16a3244c8d508596e36c6f4c93d22659d0dd98f675e11756d04fca127255cc70db45c6f89c9b159c1fa4e461a5e37d8b4f59918b0415b43f5992622262ec6f8ed9fada8bf9676c5715941b60f722ea1992a9854d171be47cc30ada2e47ca7a160b3ade27c57a2e53c674bf9433dc2d685a7e06d174df35433aa197f1a15ac8d96f0c337c1ee4a8d11b72de345a121630c698df3544c4e09b55c48d0fd0df3265ad991131fa3dd9d59569)
(br 158
(k 9 17 0x16b1cf30c6d8509ed37a40b827a41ee9c97aab8eaab632a56c5eaced483ee4fc719430b542ac9aae2eeadb2a19256ded272cc88b81156d216ab88b865caf0f763cbf831c61a2e6faae7e83f8df58c1be2d68b95b28e7eade4fc2ae45cc32166b5b11570bf9f554cf727e9cb02037ce598625e8586d4b3a5e63cde9b6e083eefa87ba72e097a39664c704a1b2accaae56c0a504254b7a39433eb3b5a16f1fd55d6728e2a65bc4ab2e0df6655b6543461b3704a18bd5b4bf96b55c22e31c6faaeb383dd574e5b5605891a932a3da80589189664b1b1a19f25cb791323618914315ea395b36c5fc4f98938d170c0aae51c3f57735a9f83f4d197f2d6a387e98938a335571467b827d4713b01c5c551dad2d6624c337d69018942d67272ab9b62ae62c989d61d6d8863cdb2de157272cc96962c988bd3dc0af132c998119a46c36c618c73f55745c1caab81e4448cd394369ad30cdf10b1d6216b39314fc42c8d88da2e4e4664df56d65)
(k 9 26 0xf72c654d690c9062cb742c6a9b635a2268d836cce9862cc8fafe0da37d8906da365fcd111b2f41aa45c7bb6667422707ad667c34cc31c51fa2dcce99a16930c5a5891aa6d859a3e62d5751c1866a47bb66236d1913014e65d9336d0b1d637d3f4bc2361a915adf9771aaaba8e998cf86a87b9be4fc36d1f5ac146b58db34664c6246da260996d46a9ee1dad3a5e23e44d770e58d53dc6fb1e9c8356d6c2260cfb91f19a14767cc78d3826cc4b9251cc731e6ecdb0d51b67baae4bcb5a8610b16636d170df63c64c0ee354cf8df3dc9791f326b582dc978db35476b1e9c82e25ad0b2366d82dd0b38c6fa7eb3836a7b9b630c17171cc7a5e12642d1f0979563dcdf1175a54358cc28858df07e93f1aa46cc723e37d472662d660c18627c76ad66f93f2ee9cab60ea9b6c4836c9796e8583da638df4bc6644f92f1aa60cdb11b51c85a3e0bf96936ac49b631228ecf9aa1471927b8eb5dc36c8fa161ee97a8609f1aac190b0c49ad30a2aeb89b637d2f59d4f5b4988c4864cdb18e37d1f0c2b32c5844cdb1beb38604ec88b8eb1ee2f5891a6a990b1aa9895b0df19310b1933dd2f2fe18662cdf55c8f86f8fd5bcb18625572c65a5530df56d3b089ace62c0a918eda9b6624f711f1363f46981b4529a216d5ac4d9866f8e31893621344d84d9b67baae0b59866fab69c89795b0a31b323e46d573061faad9b61670db55cc196e2bce318325e758df4fd65)
)
)
(br 105
(k 7 16 0x16e64ca191315a1b68d8d528a0fd0f2224c295b17a6da9e42c14546c16ea994750cdb15329e514aba168f8508cf814ca12ce2dc3c8b363c51ca79570ea389fa0e22cd4314631e5e82ac3689f0b7a8a4a91228e63cbd354f70b7142312a391b22613e1e4599aa344df13111f1ee5e8e52e22b428ece89e90a2ca62466855d9d3122dc8d0b59762dc5d2845147295a6f8ab8bd354cf)
(br 85
(br 235
(k 8 17 0x1472b67e91b0fa06a9be42c4f8db45cbb96f29ea182dcdb19e234858f71fa8f830c639be46c6d90b07523650c37cc321611a678da1fa515850718db0493dcfd0fd2dc8d88525416e6d8f72f4a10b723647c1be8f98b5b45bc2dcdf28414a284df0639172dcdb50c29e47c9ea86858b216d354b58ad1fa2ca56ca3b3a1be5bca7a861ee42c7ea3e15a46c7b8cd04db9e6145b87d37c3348b89e98642c4a8a2b0a7e94234851cfd23617f27a36d172ee5bc36c6fa9ea186f90b1ee3f51f016e5da863f4a39b63dc31d0b1be0a386d5649e9be42cc30a327a67942388a193d1463542868b94f23e6d8cb1c60953545141bd473f4f719e648a18cf06d14a2746691b37ca79131433128f88f93d42cd1)
(k 9 19 0x7b8ac87d5149d87bb1628e45c0d68b9be1b6718bf94f42d4303fea1ab26f96b23636c7b83dcb73f51f0a293d0cd136619be46c6d90b08b94336c8d8df19e1171ee6f8a323646851cdf13327a638d6aca3a8da276515850718db0493dcfd04f0ea0ba294bb2dc2ed1b2541892dcdb1ee5e94214a4f4354ce98d30ae08a18bd16ab685e8fe29e47d0b05d0bb13a6a91a0db2dc7185b8c337c312214db1868d9422c81eefb87d5149d836c9ea2e51cb788b9bea183f4f762c3dc6da3e15a061b9e369850fa6f86fa360c736c51c9e986254515853f4a11a43f48d85951703697145cdf1c642d4301b44e8a530cdf19e5ac8d8db1ee3f51f05d850cbb46c518fd36c7b90b1be08b8d621c519be42cc30a327a679423887b86d94719626671a8604a9ee32cb70db23ea19c15ac28a15a5c5473dc4f50b3f45948fa36648514d52ca33c11a27466a2e6f8b2a3e0cf5acb691b44c1aa638cf23e859a20b28cd50ca986da7a1b6ac865a262864cce345c6782b263cb596f4f417c6b02e94266a2e6f86d99533a5b40a137d3d45c7188da26a38a29590cd1a26f86699e46c46cb59b736d1f11f3163f4b693d0b31362dc19a254529b67e8bd28412a6a8a39fa1fcc93de13)
)
(br 75
(br 255
(k 9 20 0x3667e87045e942c49b1159684b386199f19e18635433d8f1b46883697ab68b689e8fd2aebb86cccbb5aa382eb122dee28625b538a528d995926251d8f1fc1d4625b50d117ab687a1672fea39592ae216e292a37a3066044f5895b55b2e235a15b366618e3226a38a3a6631255cac97750d9d0e08d23aa6a8bd06f917624bb9632b29eb1a3c622e53c7b9fa2ae53cd5078dab35abf9fd0b568ccea8613d45cbba3644d65042c8d0c9983664e0971354b29fa1e35fcc99be1be4f4b291346c22e6658318367c37d931e336abb99d50d4513f0c19592e2b3a8a4ecc4b0a1572eed09c508bbbe6d437c7ea8ec4866468b123f56513127a3be28665d655fc53d8f312d68c49b10da9bd665651771b14f4c4b5ad985a8cd1fa55d711891895955b08b8df50cc795b67455c6f9891fa22e33c5b8df2b29eb1a216312d68d50e211a688bd08593f189356a39162eefbb3a2b253d8f0658ad3125e87a312adada03a0f2704b88d11be6a859d7727636aa386c4dabc6c186aab2306e2837d431fab2860d4342c711650f732e3f5713430888d87b8df22e7e86aada42d8f16d216ada8a1fa56432eb3a8a306b6989615d7)
(k 9 17 0x3065656527a55c59428e7b8c73244fc6747b8b3594db1672622ccd506fa8a4ec5fc4f8b551cc33f4236a38604ac94f5fcc985fc8da8eceb5a55c14732a7e99230c67aee2660d40f2d0a8a56c6b4ac9666aada0df302bf98d2c64ec7a5833461eebb86b5e30d6afe5bc6aa8e65445cf19ad60c5bcfbaeeb686f8c19aa64c3ac7baeea28d18f1afe6546b59d5954316f0ac9674fc9d8bba7aab88f93d19ec9831cb89832ee9f82ea2e306ca91f50d0b09d16a0df59ca195b4f44f565030c6d8cf51c33d4f6b4cc8bd19917a25418633dad17aa387159956d3d09eb323f56530a5086f9430f72b650d3d2ca46b120df2dea294f1450db0f23dcac9aa38a674c9b5a236355775b42cea28b798351cab818f5151727e6d8e31ee6a8ab94f59451cb799331ed687b85999230d773f4037cd5685475fc78d830c18db2766aa8a306ca93d0df22e30c6d9b327a27e65d8359422e4ec6cd650b7a8e36d6d5fccab5a14727a2dceb0c5ade27ca38a517a7baeea189e93f29e0caada9f93b18f2ee62d3d55c67c2ecb79b75dca78c1a2e47d4342c2f46188b9a236c37d9d19d59498838c678df55cad8f74f45bc30cdf15a3547e868b2aa3b12eb8286b69951c455c60d473f43825c4fd0c1b42675431a10f260cacada654c685c51729e56585354234564d532a63cfb8a39670fd2867b835543565450fd4f5770bfab20df564d8a7a46c50d4f1fad68c183245a8e26582e94604d3dc53d17354294df03b68b8f728445c8936c5149e95730c6a9fab28b793f29e1595b49d93d55c36668c5ddd74fc75d171d747d4342c5949887b90b3061ee6d96550c15b15b2167e9428b86195b37ca18f74f42f50088d8df4f4ce8d51fa6554762613)
)
(k 8 15 0x58d3f23e2bc75828d5733c226638a1931192192598388a536c899ee19255c658852367586da1633d6f09f99f2ee53d0b1c647c2a61aa36d3f3dc8587b8c747c8b8c59892f65b54f50c18522ea993d2b6b7898a9e1928f9fa0c727e6d91346cbb050c4589f3dd6f15e2dea386d8c296d3dd1f0a39aa55cb699ec982cc8f90b1b656cfd1992b46587b8db50ccd0a11a22b254cbb050c9894f27e5d9ee28c899aa32e5bc44d452624f45b49e99d2e25acc4aae1896b4a297151cc308b93127e4f4c4ad631264d4733cdf)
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
(br 105
(br 175
(br 143
(k 7 19 0xfd1aa58c03c8ad55d593bcd685e8c53ac6d8ac8cd56cb385dc6a45098e46d5b1592c66789705e9423b4d49d623cb38b75d459cfd0fd1d65d4d69675953913119e0618c917aac8549872d26d9d68d86795a1691d646d752ce7e8d551c595530d399a25461d3916e9d8b688dab25a4b28ba87136c4b827236cb4ab2b686d8bd1daba8fd3ad43)
(br 111
(k 7 13 0x3345c8a10cd30c4681869c93d61c5f49e97551d5b13b6141fa6d8508a90ba6693d1322ad3103a8992bc538ab0d24b84f49cab64c4ab9da1ca3542241a23548950cbe9b637e2f651cc32a653c6aab66143b4a9a628d830c6aaae56430c46850ab62dc76a7a53c9aa2617b2d65bd3b27a5d4cf)
(k 9 21 0xc08cd87e9334c4b4a9e4e45b419236c9eb2e14c539fa2721331fa8d96307150c9c95b36d4f1967582a51b19612a4e4ad05d44b8a927cb2a36649c642c15a284fd03344b50c4953527a0439592e2b493350c9a865a7a4987e96906f55d3b25c25428665a7a196ac9d61c110a6693d17532d310ac93d55c6384eca199a254ad1320e25d56930a1390e24693d0a112a4f49c9fa75828e4f4668ce5acfd15aad82e22549e99a394fd4c4c302cab4a861694f4ac9964b91b06d4c424a4493130cab06591b24a165196a19472fa4957521c2b4951254f427c2988f2626685d44693127a1a95d49ea724c8255a92fa09dafa27d31334fd24a2b4c32f454cb298f10a2ea7e87119b24a6245e86489f55c9715317a2ea55d4346c15e5e85c8af17a8d825cbd4e4be93d0a11690b292e24c2f9425e847897314539fa75866cc48fd18734e495534cc9db0a1424f4264b88a39332ae5d4bd15e2ec5d4a993d334fd0b497a3345a57d2ea8da620890ce30e2eda73f44b94756cdb0ba8baa864484b97555c5d5530cd53c9d97d0974d40974e4ab98923ca1a7a0658674e4970c4a7254d1b56c3685651b2eac289ea62769de2625a45d54701c4359ab28e6d9c353cab9d64f41d6a793d38cb702856516a9e8cd2da08f24411ebbaf65ac2e4c70c50995b4b285ca7aab87117b19a27aab90a7794f0508728cd674b8aae1592725a430d5704baae6d85d436b3a9e97a27a72813b2844daae2d6174cbad22ca4b97a29c64885176669de9285a8ef1ca3b466816a7297155c358ef494e31250abada9c9312ea19a4ec5b4c7a6a0c74d4c68cd4e430c9c9535d428464a4a779672b46a8b715908516a31c728bd4f42f4729b60ab9991746285ba6aac9792ca06c4c6902d996a2e42e4bd1de9e89e8bd5d5393ac05c56967d7526aa393b44ccf)
)
)
(br 185
(br 143
(k 8 17 0x2ce25cc88f726251c1930ba96e30c9559c5189d9d62767ba8a1ee1315bcc0b4e2de3dd7554ca39fa0b70ad1aa30c5b87325c6d8a9ade2ce5dd9351433c7e8a98c313128a6a9b63ad4755c1a15656f32612a1752f55919a3dd630bb8db51467ace0fd1466397756c07dcd19ab7d4e699d322bbada1b6ca9a15643dc0c851625574e415a3b4cd13b25c28a4ed7733616e6a9533dcba8a99661ee1651862ccb75a4db07e91a04a92e31ca3ab2618ed017a5bd6569cf715e31c428ed36ceb50c50c2faa296f2ae50cc79b62dc262cf83b55b1b6778b754d1b)
(br 119
(k 8 18 0x28a6d8c30568c728a4ec5ec638ad28a79ab2679852d24f41e69d9890f313b27ac4b2e30c5149e98ead82d2799860cf10e32c62aea4f4c702849d9793cccf1d653aa650c514c088daa6594b483cc768cf3264b86dc8d23664c798ed17a9c98119d1e62f4b6ad2ac8ad9812a6668cf8933262ec75a7abb8ad9691691d6a98b4a861425aca98cd286bb875a7ac38bb9531565d4b58a995936c54c519451c919a9299e7b850c9eaee27ac496914317519a4f55b13d5a4c30833ac60427a539d65a464aa61722f4b484d55b2d2314538d20af1467596930c14e284eb54cdb19d05e8811b650ada2b262979028d532eeac8a99b69a8d78285591eebb81e986a293d33d570c893d1eeab8fd1751b62bc5d4a10fd2f5690798db55c2f49a9fa15a564c515926abcab60cd14e1bdd71ee26c192234a71724f41865099a19a569e62ae192a2a4a6782f454855cbd2841b661a865f4990538c915e6d8639ee4f4fd3ad47)
(br 123
(k 8 15 0xfd0b19665a56716728e64854ca38ab3f40de73cc08cb34215ab493154ca3a8614554d571890de2da2d2b294716754d431531532c651cbd19a7e898aae0d24c9b60b29594ecc78b695754ca3ad22a64eca3a626aade0b2a7669ccdade2de1a54516f2ce625470c096f19a4945c8bd4f409b2ee568b76bd4728aab82ee508d291a1675d44693d54c5dc9293d55cbd0599572dc5699a9c8b58ac9674e4ab85a5752daa38b6a8a4c43264e43c95a2f4c7354cf)
(k 9 25 0x7e80bcb75bc5386186190635429854c3f9d63ae5a4c314e112579675bcf30c32de3551317d0a2912644116c98972deb685c4ad24a21d7d5645b45b4ad1e42b24baea3342d6b68394284cd674b6ab29c8648b51ca2b22145a85e8e514e9c93235e31c5e8b319a19a29d750a71c4395bf0b322cb74f42ee355930a297b1a5342acb5a354c496d1a154c28ab3a6ab7830c6ab3a6cca29715a427a4e4a11770c985f5c11da734a12d410a2d4be975284cd1729e8e4a8e16f2725a8c9172a28e0a62408b38628c9102ac856cb94f5350e38c564c5f4acb02335710bba725f4cf85f4cd1162dc5a8b94f41929e8a34d45c46745c9694f419a9eafab3828498b32ba8b20b8b66df85f1972b259c624be8cd2f25c5bf2042b221c6693d3322b29a902b78c62ea09729c618508cd2d45ca7a2e20be1e48b4d408b1ad9319b5bc62a8a36aae0a118aac829d9d2ce0d462a8a5d498855c284c315eaca8e28e5f47690e28c16a76a7205f457942ab84f2d459cb94f4c73cc54c4e4c88cb8c708aa98628d217a2da5b88509710a9e85b96f5140f4728c519a2143ca7285aae6d830d591b65d4b69530f3175312605535bc674ba9715a40c75bd532d25b8508b50509592ea5ecc50ac8538af4f4852d4f315906b26a9284955331225cdb2641022d4f30f325c309460bd17225d890458e529d532ee5b85e8a31b62da514b933a1721465e999284bc811a9a8e517aac98a9caae7585bcc744ccf)
)
)
)
(br 195
(br 180
(k 9 19 0x718af2260f35b438d3d226cf84f8c9a7a644799135bc2cac09770be8fd3cc5b4eb1892ca5f4a9ab62f4db0ad1aa89a9e07e9e6a997d36625d6704f8e315e3cc89b0219366cd9a9eab8b394f16e036a8e50d6d36c51d3d05c8d118a2b5451933125d5530c50ad0ad4ec8953cab86d96b50c172a295715750c970cd0cb8d15b4be9b6a386296b16e989e638c1b46193b00ea368a14f5891862346aaae13b36d4f44cdf04c53d286b594f2a60c256c56a8e14717527a988eb3f45182b4cd0e6ab8448a32ea4f4989be6182860d15b54722429e2c95b2ca988973342a662461a8e25cabaea7985b49e8c29fae296517a14f334578b91862ae5d4a38a19fa56cbd22428e9e8629fa2f4eb08f1ad53c2de3cd6551453d4325cdb3bc0f23f42dc5d953224cd06d244224598ab28429e5088908f2de53c4496e28e2a6a1867d472aeba9fa12e5197a15729eb29532e451c51c9e8b364c1faa385dd475b4a295350c5145dccd95333ea1aea14327c479475ac0fd2e2c09660ad2da2a86d11e5d4778e605b8fd63cb33355732455cbb97531e54cb794f09f4cc5ac2e4569be5bd450b7ada53c5d4b5a8aa38c49452ea4cc29e59d3b2ee5d5430bd09f5d4a2a8e4b86b4bba8a3347e98519f1bebaa626a9ee32609d946c9a8a1c34ed4f2ae19aa38ba8f750c6d82e4be8bd36cb3a360e551c1b4668668b930cdb37d1f)
(k 8 15 0x4c44f47195e44c66d9f2de0c48d3aca51c4f9d60d227ca3ab66d967262a78a29652c614730c4ec4eccd92e5bca789d9da898b39c92ea79ab627a05498aa293b3ccb79474c415736c4ecb744ca39666f8bb8df1462ca1da30d3d1b6a2933061a7a25c4f57714527a27c619d6ab856d3d35a3ac98a8e1312ca798cd9650b297a0c525cfd3acad9b6a79de0b3a165dc18a769b6a28386b695b2ea6da8e2c65153b47c08f9662255716553cbd075aca224b930a334302bb8a293b3f43f54f157166a3866d572b427aab9675d45bd6b14f28e4b931324f7)
)
(br 200
(br 180
(k 9 24 0x11f31e262b395b0cd35a6348f80cd2dc2dc799716ccc499e3f43f4ef0d13126faae19e3bd7723e9d836cdbaaeadaca03cb3aab91f5641222e45097a236d683f95b2e27e825431e4b8f3624b585a8a10f2989712b67eb0a1ee3ccad0ab8db2d64c4fd6354f0c68ad6dc635670bd04b91a33459a16ab85b8d137c0cf334b28bd18631e6daae778c49650932ce6a8db05099e36d5718f58c594c796f1aa1a21e450b3aac9ee929752da15a16f31eb6a4a1e67e91b0929750d16756705688d6642ce8d9752e41a4469a2b68fd37c5bc5bc98b2e2eabb9de0b69aa36d252ea7b8ce9750518eb3247b9751ca7ea3ea282f46d9771844b8284988495df2b65156f3b62aec08bb54c262798bd1972ae6da9e778ab96b1b67ba6616e1423245b8cd42c428509f50c9674989e656c18ece81924699e36c7989f09d99b146928fd30c704ceb12ab94508d17aad85acb298955ca2a627785c833c6d8da3945c8b298911e2ccd155cdf1250c497a2e436cb598f2ea6482dccd33d5728a7b8664f306487955c3cd593bc2ae7e8abaea33cf75dd3d1bd19567455c668d52f436e4cd59059cd537cc0a360f3674d10798cf2b4ce8ce9aa34466aae1c11a25cb121127157503beb78cd55cf723e3ac47c75a365eada17531c67812ace8c32ea648b919a33a2b6778b7344f317730225d1b0cd1c1166689be9e85bcd2b3a15912a79831c648d13cd9d64c2343459d2361a25ecdf4f419d15a6fa36b697551547)
(k 9 18 0x5e4ad8f30db1e6638f70cf23e3dc6f81928d88a4947eb0a11a264448cf0ca3b433c1ee649665686391f1ee5aae22160b38a342c5aaae5d46f99e36ce50df06190b28cad10e16728d252ea36ca90f3345451972de5c4b19891fa3ccbd9330f316a5d46f8fd5153118d3326f43422b45c9fa6f5570893120b955c2de5ea4adeada1fa5c4f09b95e459c988778df1ee33c1fcd983f9fa4958d55d65030a92b7ab68b34cc19d28c5996755c55c7ea66ad86d967042d6f33c6f8678ef15237ca31b6ab8778a32ce37cfd0cf176344f7515351a112e5642b47904b97a27c5994636c2f45699a2ae2aeb29312b22b2bd82b4f31a2a296337c594bb831266d6f1be334cf09a8d1152478a13ad572620abb36594cf1be615593dc2b20f23dc6699eab866ad65ec6b433d65514145284db2b2ad9311572b6bb9de18936a30a5dd672f262d650b3aae5ad710779711d642d5724aac87ea6215724aac98b2ce4c57b53c28a7ea3e9d89a8e50859252f4799991ca4b87999a13b0d65dc2f4798cd33d570cf152b582f4cf19d5dd592b61e6989de0af0f32843b4b30cd33d572626f8784658b299313e334db0cd2244d45e99eab9453dd3d05dc6d9893dc564468db33c6191f0549711926684d4cf3dc30c7ba2625cad13d2b23dcdf55c1ee19e3da2d53d7049a8deae2ab9315ac2de568990df2dedf9ad2ee27ac49e60cf4f42d472b922dade8729931d6c087b959166bda4a17733662557262ba8bb8a90f72b45e4ce9933cc3bc7b8678ad3cc989be0f71323cceb19e928f19252ee6c57551430c4b9251d61d6798ef262998604565935dc17a509793ac53c7988f25c5985d4eb2ce3351f1930cd1ca344c48b356cdf46d47)
)
(br 205
(br 180
(k 9 19 0x2861b639912798e322617a7583f4ad8bd36c9703863554f0ae5d44792e2cd1b0e65bc2ae5d4254cea7a7e9d6a381e646c92ab24c53d2664ec0b94f4ba9593cc348a98568c54ec19257a7a4f82549f18a5e824a5ea7a4cccf94336c634ca97d14333e0e29eb020ae605b70ceab254c988db27ab7986ab879829dbb2b2cb866850d9f36cb58f355c2b4558bd31d4f00a72344f9e64ec61a7a67cbaaae0f36bc5584b87f1c6a1ab22b2a7aee2860ab99a64c72aea19a9e9faa39de2ce354ab975030a63466a4ab3a9e5dc5f4494c5b665c45f59d2b61ed2de928f31c6b38ac8d51e6b2aae9d83945c8cd0e2b323948555d3d1252d6a286b4d51d6a399e17555ca294f1432ce53c53c9728c2cc11ea394f2f4fd0e214728a53cab9fa1fab5931027c9d95a4b8b50ad2cd430a792e518988a79651565d49732cc9053c39a8663ca3b2628ab784f8ad14e668a796709519636d451672eea184ec6d91e64d4714717a4f92e1452b4558fd4c4d51472da5d453cb38b799355c9e945494388568b90b89362ac5699a6a89d9460ad19353ca2a4a4b99e7b83551b1e60970ba6d8d504b97230c578ad13e172689e638c234568c327689ace2fa0f389f1a2798368fd36d670b3a362b5535140cf172b39e69d94e02e4568d1514bd9893cd6732e4c48dade2760cd53d9718677822cb904f95a24459ca79726a8514a78cf2e450cb336cf70564f35f4928d50cf3dc2b2798b89aa33e25cdb166a18b28fd4c55702e8a11753125cada1561d4cd0f73f42245c8ad9753bcc30b39592ea36828a369727b9aa1722f259dad33d4737c34a42c3248599a32653cabace28a7b9fa15651c598c32eaa18db0ba9863bc2e43897d17a6da3619a28e55d590ad0ad99a508b930c334ab1ee1891d42ac3a99a15b0de5c8ab174db37d1f)
(k 9 23 0x59c6c4b38f755c53c8f8f71be06cd6732e674c599ed78eb55d5919d5e455d710629d644c3cca79be0688b918a75aae77817a344548df36c9daae7ba6a26a624b59654c43ac39416a1e8bd1ca334cf166ab80f4668ef55d5b1960cf55d6b0f32d6bb8334f359c196ab9ee9e805e9ee3949eade678972b639275a4a2ae6f855cd6ada59c4495b3264c4fd51c53c4956508d19e98859cf31ee3bcd99974f42012645697155d596342da7596b2ee1135b4bb96b51cad8b2a621ee0cf55c33cef3425ac3bc75a8e28eada4a3324d4bb9e69eb0215724a59d5930a5c437d350f31ee2cc334cf4f459c9ea8e4c57b075aae04b99e0a1664779e632c32cf755ca3a7a5c498aea1d659c898898568f30e50792b56f55ccf0fd226a38a7828ced15a0451026791a798e328e6f81572b48112e468b505acb307a4c467ade16715651cfd25cc90fd36cf71671ee17536c7b9be2dac9855c970973dc6f9fa8fa8a159604b59672ae1593acb3a3e5d46f85185dd4f25c5982a4ba9d68f85994f37d450eb12e33a55c7596b3bcb38b34f41b65ac4b9772ce15a334df53c9ea628d830a56c9f1575dc89a9e12e13e614ad8f353ca39313bc494ab96b3dd33)
)
(br 210
(k 9 16 0x13d063879a6263c65a7a19a4f53b56c30c6591b1e619d4f5775644c46483349f131594db0f32eeac8799252365ac8995931d4f0bd2b244cb714529e2349e8cd24a5d4b199e2ca0991fab28b2b12a79be1650ca36cfd24a18936cbb96b19e31292a9e4f453cbaab27b8bc89291b5c4b697711b1be3cc6787597b16e37cba91b30c46cbaaeeac9892d613d1be3d2a2b7e5dcc48728bd60430cdb19a44cbaab6a3851d9d14521656ca39fa624baa3e0c91729e8f716f0bb91a2d6494bd1253dd3d05e9713dd3b266ac85ac3cd595dc6749896b0389925ac2dd5916b5d5773dc6fa86286b183cc9d8df30cc4ab6072a6256d9736a1ad78d7908912a3f59d05b8af1dea195b1aa46cbd05648d262ad8d117a1ad3f5795f42d4508750ab236648468c316636c214c93441fa3a8649de3dc951ca09f2dcbd4f432e7145f5b14f411a68b3a3541ee4f495142314649fa5c5450df05edad6054311b6742866ccbd33a56d7505f55919a2f59d1ad17aba9a2b6a8e11b1e6be84a86f8cf1de25c85a4a214be99a08d19e6a866943494c2ada21611b2b66db1208919e7b90b354bd06245e96536cef16e1aa324628bd31c64c63c419aa5ac3125958f36cf73f54f036cac9775946696d28ea18ad94712a2867b9fa28e50ce288514736c268fd46c3aca39632b64c57547d69)
(br 215
(br 180
(k 9 19 0xbe9932e25dcd98db17d564f31c62b27591312e15735a668a7ab244c56cc99890b38f3674e08713122b5575f40b7335571b609f16625d5711e3cc6dace9297502dc428e567412e5b89f14266a161922d45c9e60b53cd5b4f4a299e2362b47982f4449b67e8b79932d61ca64d1b19d3f47995b4f4ca85f5935140eb17a4f8b50b52bd935d416e2e428a368c516a638db3cc7191316b0cd5d45e9aa67a8e28a53c1c46fc3f5774ec5694750c286bb9655d46cc9d838aee2b4ba84c53b5955702b49f3f56b0ad32c2dc29e6f453cac92e929654ec9982ca5653b2d6b7a8a19359cbc94551c5d4a28a2a8e989aa38663c669750a127c12a2849f29e2cec4a4a1c40a791e5e9421c4448758b3324fd0aba760b725c38a9e1fa2f547354db0ad19a28aba8354b284b8ad6254f2c64f45bd454941422b5b30a38d2c997112560465cc4adeab99e7b89e826c578bd4f4a998e4ec4b82f53d2ea1fa27cac8b90bd4f462d43594594ac97554d5715916533c6d8c4aae7b82e45789f4f4a993363c30c5bcf305ea7a5e42ea64a86ab83cd7527a5bd5916f514a9aee1752f4578ad99230c31254d930cea7ab79e627a2eac495355c2b2ad8f7112568baa86a39de28a4f47984698f0ac9162dc1aca295a2bc33c4793e31227cd13cc7191359c27aac84ec9e97531267ace1426d85bcdb2d6a19ee19f1de0f72b659d895f425c628a1166625654ec36c594f71e65d5430cc91a3945c83a8f33453d55c0ab354568d13dc2b4b895b3cc624a98d52ca635311533122b2b296b50c3cca9a8aa79be15342cc794702b4c93bc678bd10a42c5b8df5642ae63cdf15742ccd08d85daea1566696e1b46f9b60b2a86bb95715663c63cdb3dd1f)
(k 9 21 0xbb9653cc4d4b891b36c4d456a265642b2b78b29453ccb1859d0b0a125c6d836cb394206b1421a50b1ca05ea7a5646b234972dc4c8e30e094226c2e4973cc2dea2825d45564ba8e32b41e4569711b61b63cc56a6a308175992e22dc7194f11e2b4cd55ccf061859a7a2dc7683453d3ccb8aae2ae494baab258c2ce344628ad55c89a6a0c355c08f18a345672b24393d3cd450798594871b6c499e25d4f26228a2dc4f93b2ae7186195929e31e53d4546cdf01ab59c970b32ecfd5dcac94f0cea7a5149daae28ab585bca113528a334ad1652ea4c8594aba9e2b49a8b7897515251ad27a5944f4cd37ccf1250cd0494bd33c75aca1fa37c67b12ab84ecc7acaa79b67b817b5dd1b1be9e98f2662ca1312cabba7aa28f70ce87991b515771b633ac78bc8f32b69d9335643dc31661ab25c43dcada8a4cc5947ba6a1d65dc678f34f5573bc1765bc7b8df5143f53b47c3dc899930eb65c15a6c4ba8cd5dc5d58962c15aac9895e4ad8ac95b2ae31c33cf70ab99e77a4a15264c998b38ac93d5ddc11572ee6b59726a2ce3347791a27a4c5893cc5c4b395b2ae16f59c7b993514fd05a95e25ca789f23e3f42d58946d47)
)
(br 220
(br 180
(k 9 19 0x625670c21fa16730264c89262798e31593ad530d50c2d98cf959226b58c096f226bb89707e8ad50cb587e8cb2ea5ac50c9888f2a66a90e2a63f4c79752d609528aa7847b1e6a92616513b5dd432ea31eb58668bb12a25c989aa4f8a99451532b2b785ad2553cab022498945286244d5254b714f1532d6a18baa7a5e89d93128a28ac78b584c5852daa998f0649fa2dc5ca8a5656f075897326c7a9e6d9ee28a24a514989aa2f419a614d69592ce624f316e18d15a368c9a8a928bd53ccf14513b54c665591a22a62b235aa995b3cc2b2668b91b67b80da054892b47e88d04f8911b4c50bda4a4c49e99acc82da214ce8fd354bea8a2764955907b91b51553262c28e50ac93e234a99a2b38988b388b33c172a28fd19a6d8970b919a2b4f70628ad1723341d363d452b2b39e61722b4f71b44ecb69a2a79be1ad312a793d1331ad19a4c54f098a9ead99f2b231e1fab795951463d3d65c3cc7e94329e5d4c70cd17215a32cc9053d4354cbd2d633cf70fd12a6745691b2ea5ac2e44f4cd16f276334970cd4c4f313d12e5f4ac8a115a3141651b44292e3f4c92ac5ac5597a2b23f4ba8cd30c2b24ec5653d1b4cf5dcef06d8c92ea0951ca6d8c93ac719fa2f65b42e53d2ea0c90ba9e9952ea4a8704668a1224334508c54c4ef1930b918e234891d625c669a27985f4f4b3e53c27a3f4b915a324be8e517ac084f8db25d1b068a9e3946b4ac9675bcb705b42999d2fa5097a05e92e7e96b3242f42f5430fd624ba96b14f344b73dc514e08c50b918a6885b46899a0cbadaa99726d8468b32dc7285c8ad2b24f4ba8cd07795a3145c9ca619be1ad1bd2f6ce84f48d624f3108ada6d4bcaea33ab58e517a67a8e1b63dc6740bb514c494f42d671933dcfd067cc4a8e28e619be42c5eaea2ce17a4c4db46c2ca6b4b69ee2cc7595315330ca38a3aea2a64ecdb50d1f)
(k 8 24 0x6cc615890e21020c293130c5ec5991a6b567167262b28b3b1e58c30a5c8c51523956f37c6fcb298e5dc34e28d671be36d1f0ed18a5acba9de2de114b584692533c6d9eea282eeb68f71faa78799de99858ceb06124a6786d8972626f853c4b8b337d131453dc16d53cb59b663cef4d437e6f82ca7985ea4a42cdb2ee44d4f08da8a8fab638a30a1931be569021de314e5515590bc824a5acb29be679771661928facea285bd672ee53c8fab624aac836cf723e56cacac69d81a2ad9e64c4564f72ee0f3276ac8bbab628a989de9e8a2875ada5dc5dccd22624a2ea624e596b24a6785989723e3dc67aee26698ace1751e6758cf18633a5d5775643265dd451671e6334675775ecba98956d47)
)
(br 225
(br 180
(k 9 20 0xa73163ccad8cb98b05d33279a7a5c4a99311891891863553b1652865c4ba8baa623823453d3cc719be0e7aca6242bc5e8c4a629e93316550c4c55355c13171ccf94554c9eb2e7781e6b59753bcc71431fa5e42b5852da5d4999450c6a865ec1b333d930e0aae684a28e0ab2b7b160ef262abaf26153b1592a61124f4bc9712a64cd575ac4f4b8813e598cf1be67c779894f5572a62d649545266c79ee1e6594b595317a2ae4c4cf0ab9e66f9ad1ad2865b83d22f4a136a2fa628ad33c65cdf93b2d6a193356455c50cc795721c54c2622f8973166a96e2ac6347ead60778b22844ba764c4cf3dc89a9e1cb2865f4db1864c49e89e9712a60c517234456a8a1452e466a7a2fa5149eab250c31e64d4554cdf0568fd63cbe9bf0cf5c42da5f4a715a2ddb31a2a78953cc7183545688d1574ecdf44c44ca78678db9aa9d85c96f0a712a9d8538b327cdb039aaec4850d6d19e5d45d54554cf704c430aa66cd4f19e25cc759c3ac468f71de1e6bd8bd91b2d6618bc91b326d68b395b2261be7bb12342604c497b0779591b659cf305b879acec083dcb3b3abda862de2b4beb1233e14f63ccf97b37d1b6b41b6a18624bda8619aab9ee2ae7791b2f43cc428cb9892fa6f91b3456d0f318f3dc1e66798f6dc334ef07e8ad6245e4cf9b52cea98c307b58f59c76d7b11b5c4d537c1beea9cd1fa54c3f5892fa13159dad64d751ad0f333c64c7e8b6aea32e5f47e9b619d59d590d14227b9be2ce06d2e2345672f2254675591de7996b5bd4503bcb919a2d48d0d1382394509b627c1b4df91b1e6648624ceb5a27ccf0309e63bc4b91b19a33c334df30c5ea7aa381670cd56d4737c8d8eb30c5d41971b466ada5f45ea8e514db0704d697b3126f8b751ca794533c33e3dcc4aa65944686d89717a2dd1b1fa236a7b1e0f72ce6498919e36c2de4b8db28ea1a7627653ca295742d1f)
(k 8 17 0xb380b937a468ed15a7999e15a27c50b0a2ca9882ce27d252ca678db3dd452b6061a765ad5b19e63c799de0cf1d6564f30d24ec3356b066ad62b2798d8a76b290b53c1ee36d4529e5648da3e3126fc998c70ef5ac3bca7a7642c8f8c587b8bd05bb6266aca5c4314618ac8c319f32eb88859cab7862c6da16595930b913e314b28e537d450bd08d192b38ad0de8c237cf74d41da2f47292e3346fa7a67837cf723e33c36c67a160f764c648ed18e56c6790b4f43261cc549ee37d3526659aae11319218a494db2cc2b28d9d63cc9887789723e066975684f31322ce47cdf24a56ccf26211f46c798b71fa5d4eb30c4c424a69cba99e28a98ace64c5bc5ecb7b263ccba96d565ad0b693d2ea679932623ac60446d3d2624d55b62547)
)
(br 230
(br 180
(k 9 19 0x18b2b63cccd19917aaca7610b2f45c8e50798ee66a7a092aa63cc9eb2e4ec2fa2de9e89eaca6253b0d99893829eb1e2865b4ba933262a9aae2de5d49e98e77831e4f4db1e6cb82e88d2a60cd1aacc8b905c92e689713cc718c48c31aa89aae6f89d9a31df62c2ca6fc9f16e3546d49e99e36d933022ca32c7e8a298554c54cab9a12b26a862cbc8974eca299e1fa4f4a29b6b78b296d2665159705c89112a0df16e6699eab8c59ad312614bca7658ca9945266c79ee27a4c4b88064a7a4b97555ca28578ad564f32a62ea286ac9532ac3f4a98cb15a5e87e8ad1e661854ca29590c91729e9e6679de15350c6a855cc92b22ac5b8e22ae5146ab1e2a62a6c9aea13b27aab94533cf75dc0a18bac49251853125c85c9aab6818e54c8598a509fa31e55c678b718e5e836c7996d28655cb29253bc5b8ad8ab9e62dcdf1c642ccd05bd452daa18b2aae08716e3f48b0914c4d509298922ca999e1aa254db16d19ebb854d852f24cca2b1e7b8778d51ee17d19a92a7646c5dca98f350d5915723689a9e19d067b66cb99362412a3945eb02618192ce8bd6043f4678f364c0fd815ad1a22e45e8c23357704fb3a35ac08d6b1e6256f19d1936255b0688e516a1e664d8932e9e8388c91d633c79a9e5e464cc48fd56d7d0adb3a3f5950c091b63c1ee2b46aaae5e9ad1a215763cbb86daa65bcadb121a2624624d6b02a1ada1ab5bc1721cc5a89f4f46a91364c2b26f97746d4506a99e56c398f717717754c65d5b3343e2ce9b531254cadb260691aaad8488ad1bcac9bebaa8e15951ca78a988d3121891b44eca999a6d865d4728a4ecc337c3ac2a64ecf71d664875aea32615c759b6a18a394315a5d45d4c79b68d8ad94f2ae5b428e5e8df2a642d750a2aee54cf73f51f)
(k 9 19 0xc49b63b4618f33ad57025d575dd3d26609e9d662d571be47d3b06d93d3ac9d91f1beb187b8a284f9b62ca9d8f33ad4f0142759893169e9970fd2eebcaae5d453d710704c591f3ad575b5470f08a22f41e65d597366ec9810a2b3a2b4baaeeac85bcc79712c64ec79977216a78f716359458d5961427c2ae5d4fd2361562849d93d1b65e4973bc53c7797551c5b49e9750f328e61844c61aaeb29be19a28e37d591b68fab60f74d49e9470bd16f1c69e84f50b23e394db16f3dc668668a2ab2568594f713e30c719beab8ac9350b519a9e82d55711aa382c94f6044f5453cc5646f55731a30ab194515716d36c9e9597040612f46f8e555c53d6362c3945eb3a928cb8332ad9592e256a8a594754cc8bd4f57533c3f4ab85bd5736c19a4f55733c0d14f4db1572b24d4f737c2b23f47b91b1b6a2a3e2de5dcba8d08bcb263164ecbc96d5dc19ec59756255711b31215abbab6a396617516f4f55b2c63dc9d84f9652163343359f1eea78ad97551d31)
)
(br 235
(br 180
(br 111
(k 8 15 0x1745d45b8af33472825d6d2fa3f42e98a1461561563499a508929653125d4b90468a72a6284b715e2b4125344890db0c22ad532e4c48bea62314f308d14727611a2b4f32266282ae9e91a6b4a784b93127ab299a116312928ad0ba594b933c1de928fd2ea08f0da20c4d8710cf234e508a1d4ad06d11a5083cd4728a4c42849731433cb930c65c28a4c459acea996b1252da5140cf63cd9a8a28a9d9532860cf2b43cab2b39e6276898568b294f4eca195315319a3f4db15327cf7092a7624a3484ed9d1fa6f57155c19e514cb8b35ecc998932a19d6d4b39535d45d57151cd5)
(k 9 21 0x19f3665ac18b2de0ba6695942c6da4a2b436cf30ac8d542d6555d3b09110a6cc668cf866b3a7995b4f42ed45034853b3a514b88db3cc89a8e18953c9e82625955328a31e9e8975bd9702864bab24c4f32a627a9d84f4c9050c9dba66492e2ecab0cb1fa334bd07e99a2ecc315933d7716f2761a43789e93e33cc7850cf313d4ec5e8b88ad33d770bd19ec48648f32e2a98b28bb96f2b6286ca8c533462c7330d570619e636cc983cdb703cdd35dc4fb265f42faceade9e83f53d6246755902eee7af6668bb9532f2c9aea262172798dbaeab582e45e8c32fa9e97555c2f4558b7b2a624c9a860b699a5d45e9122ae624b599e56a8e7780bd1caaba165ac798db4ec8981dc48b3a3953d16b514b70a985713e28a36e38aeea18bb88b276a781b4fd51c54c51c9e95314332ac9aeeba85996f0c5ade39851cb3335571475ac28a564b59535bc5bd5709751c54c5bd452ae4cd8f18d1fa12e4cca391663d4f16f28a64ca38bb14725c9f1532ca3347e9852ea989aa13b2a64cd8f1a133e27625d8f5bc25c75a9e0ba1b47e8a119238877aea2d65bc38a8e6d82b4b69455d44f43826a96553ca29634942d6ce96f3265c55733cf70f313d3bc85836c713ee32cf72ce0db2a6b785d4beb3e0db1e65dc6ab3a654b8adea38648c33bc2fac999e3085ac6d81563cd932d6ce9ab51c85ade1472a63dd6f2ae778e602e85699e32650cb3ade7989f22646d470cf3667792e63854ca795706489f64d451455d45d5471d628a7b9fa2ea2ea7584b9533dc5b83894736d430eb1b612ec794746d1f)
)
(k 9 20 0xb59135bc36cb78bb58cbd8cd0e51b71c953cb715a1922b4f303d1751b625cb71672f225d0b0bd9cb2b6b3a031b625cf35bc4f46d8565792b65b49a85b95b1e662d3d25d930f32e236c394b38f315a9a8c22ca14e1e6ba88f4f47194f15a66aae098aee69c9d8cd05ed311326a4c4aee9eab60675c14f56f1791e69d9335642de4f8b7aca2624cccd2b2a7826a5144f9d6224678b78a919eb29b616536ca316f5dcba8cd0f30f333c4eceb2b69eaae7781e6bd91b59cac9630cf11a2f6c4869d6f594b1a9e0cd27a0c55149e93530c4f58933c718ef55cdf0972ea5645bc79a7a2da3082629e8a356c1755bd7756456430c79a7aab9de0a29e62bc6d93d5bd6731c5dcac85bca293b19abbaae53c4f56b09716b53c326b298955c53cb7aee678b596f0cf16f3acc9aae514db3dc0b725c78d6f1b664c1d6e49673268d85bc51ace3dcfd1bea28b396319a53d3b47c2b259dab2d627a1b762447d7762c5dc6fad62eeadaae17911f62cc4aae23e6255b64c59cac8df19e3dc5dc678df1663ac7b95955d7b15707eaae67cc99975dcd69895d467437a79ace5dc9895915929e312b3af632ae58a79315ac2b2bc93164d6f0cf9522cc8f8cd12e53cb78df46c2bc4f91b1ee53c4c4ef4cd47)
)
(br 190
(br 245
(k 9 17 0x4c4b483addd0e24c4ad96b09f1da799b60b736cbba2628a19a64ca29e65bcb180a128d0b071a9e23cb71932ea568768ad3cc970bd2ce16e3cd3d15ac088593b2ce5d46d93d5bc5a4b28db079aea9e8e33355733c2ca36cd699f514ac93326a0c53629889719e0b4b2e4f8b49452deb288d92525cdb1335654f16f14e224679592ea19a56cbaaee2eac4aae2b69e9de079a8a5644face13d3ccb4aae19e36c58d350f31b6b68b4a625d41b633c76aae5d472a7ac48ac859cf35149d8a7ac6d680cf12ecf8dfaf65bd450f34f44f55959cb19866f815abaaee564a7878c419752765baae5ac53c9a9450cc93d26a265e32eaab8408ad1ad334df33c13d19a4ed650eb19ec4aae13b774c7a9e514db3dc33e1eeb78bb326a2836d4f46c5155b1be2eaac85b8f737e36cb79931beab8b495b2f6514ac9634ed1f0b88f31ca2f41ee56966b48e98db2263cd5b16b1e69885b9252365ecad8f33ac5d4b48ad89f2bc56cb49fa17a9886f8b3a4a6789e9692ea36cf31fd3aa4c4ed6243f446c37c79ad24c53d2ea5c45656d11b15919abd83cca2ad2c9a9e19d2f63ccbaad228a679310f7624e5aced6844c7b96b3965ed6d2f256c3ac5989723e8d8ba96719a7e82a56727a53c334a29573bc4b8b7040b5a55c1999e79aee1e60df46cba96b5a41713346f9de5bc8fa621693cc9299e0898f35a498ace5dc970bb8cf2dece9a724a5d5590acaf65bcd38b73ac2f65dcdfba644d5b30d47)
(br 255
(k 9 18 0x6936cac8c49630e517238c2845654f2dc5d4ad0ad3cc0db3cc928994f4baade0f310b1e64ba7a53d8116526a2b4ba8c20f35d49d8ad3355733c28a4cd7712eb38798b32b60b915a284f30d39e64b879a764d44ec9a85ca7a62ccf0db2cd5716758c2f667d450975651b08daca4c4c4a9e6f82ea7eaee564a784ed77166ab96b0b7a8a3025d45686f5352ea308cd55c594669be6781d6ab96f31e5d4a2aca19a4f9b67b833c7996d564c293113b3124f4dfab60cd2ea508c52f212e3cc568c313d334cf0c32764f4eb55c5ac7e91b1e655c5bcdb95728a19e7b9595940bd36d652dac4a9e7785dc678df5142ea1fa5195932636d4542c19a7ea768f84f8db05b9921da6d8f33ac37c6d9664c464c5bc2848d88d96e3cceb5644c5676b44f43ccaf2de1fa44d4f0409e65ac7191333c55cf723ebb88f85dc77aae44ccf05ba7a21c6d9ab3ac9882f6ce9756acd391332ead9860778e355cb78b7ace4c53d2f233e62cd59332de3dd6d62547)
(k 9 21 0x394db2de2f636c519e656466913024a2b5a153d672b25d49e8a296726a5d42dd3d1b60c94f4a789ea6a79ade2ca4ec4d5670ad186ac97518413d664f337e53c7199aab89e97b13b13b2d6bda8a58c166684c489736c5953b16e2766186d96b31eb48c480d6a293b56d6719a1a29e8b29895d44f4b89755a4f355c55d590bdb122b6ab827ccf1b5594c495b1654c4f353c7185ad6736e69cc79590d397b59cb5a8a8d9be079a7ab784c4678c0aee594f303895b69c799b615a33d132b2a798e0fd5bc5dc19d5dcdf90e63d450799891325ac65aee9eab62ea2f24f4b6adeac833c4f8db2e251451b762f25dc6196d564ba9890b79d633c4ba6a4cc5dc1bc7985e99e27c6ccc3312cea7aab85acabad25b4b29c913313119e53846cb2b1e4b8bcaae0eb27dc936c4ed5953cef0ce8ef2debb8d9a9e564276bb96555c4f56b16729e4d4a28d09750b2a6a5bcba8c2335570b290229e669be67826a5a4bd1a459c5a4ac93d2f56514f1fa6689f36cf70df07e96f59cac8f717746cc98df0ed2de6c4ce97536d4515b2b29da3e15738236dab2f61ee46d930891b6ad88d8c91fab485b8db1da11a8d8fd3ac59d310989123acf30f72b23b489833cf72f247c8996e02a4ef5d4b39592247589719e7987994f12e47d1b0ba9ee59c668f33f57715b1422a427a564929123acef12e1ca2f659d5b2626f8ab99e1132ceb6971067ace5657b16968d6f1592ea1beb395b3468f9860b73ac5d55b0df2cc679690678f34f433c59ace44c6f4a789f36caf17519e3dc9996938c59c7b9753f45a53162547)
)
)
(br 245
(k 9 20 0xa2b2615b1d6a98728c93f45e9b62d6898565571670c7a1636d57494ba96d0b705b9422cd0b064846993664a126279a7a1e65bc5d96b514cf032efa8ea2f53d03093d28ac986744fb5a2f419d59dad312b69956059f0c09b644ca2a9e1434f4355132ceb78a296f2da0ad2dab39590c74f46d81fc8b33464ca2ae2798e305d11a5c4728bd3accf51c0f2ac851cc359c5b93d0c2aa66cca18a195335667d470d11729e9b616e65c54c9d99d2b24f4a1863cac95364c8d97b5142bc4f8d156d670628b9396d68ad19a19d5ecb39b35d41fa6d8ad5142e53d14515ab883348912e68a8e27a5d4624ba8c5344a997155cf31c62365ac9d93d186899be18924aa789999f2b21ad36d4565c638c795931267d571572b2326a2aee0ceab25ad7732e63d7505c89511233456c4495a2f4224799bebaa8e1ad12a32cc91ca2f40ac9e6db8c32ea685770c917a3cd470db55d434f4ef0c9a8e58cb294f2a61952f614c4aa8e514b28a2aa64ed430a1aee326a99961935dcb29535d42f2604cabc65b49997555c22cc7ad628a27651c4face1ed514ab82345e91ea3b3a1756745d4951995154314516d2f25d4c9a8e28ea182b98f4ec9716528a5dca38a3aea989aa2ea2e42f22acceaea4eca29313545946a9632d653c5bd454941b42dc5946d78c2f57555ccf16524a2446b58132a61455c2763bd574f4a795315733a64ccaa8e24aa2b1e2ce6cccb99f2d633e37d575d42ac5d84a9922dc2dc5d86d3447136cf719d1632de65d5321663c9d8cf8db0679be1892e4649b63345ea8e236adada28659c5bcf71b6a281beb395b2f654d472ee2a646c5e8fd63c54d0b5d51f)
(br 265
(k 9 19 0xc3334ac9671771bf3268585a8cd17279a7a54c494d696d53c494b5a8a0598d625d3d186354b696728a0b94f450d5913b37e5ec64cbd8ad56456ca994563d670d12b23a65ecac98f59d6f3cc1fa334ab8b793b36663d672b279a9e29e5acab9c631e31e30c2dea79ab186a9ace8d9be1b656462472cd15b4668688e55d411a36c4f9a228466a7a28a5b46d99e38c7591351c2ee9e87145e8cf2de9e9952eaa38e996b0cb96f3cdad01cd45302799251c624ac6ace56cac8bd226a798e07e925514988c7a7acb89e98e09f1655649ea763664f457ad663c17a2e53d624564baaa6ab81b774d3d0c35d55728a54c6dcb7ab236e64cb78c917ab5854c2de5b46d514f333d770bcaca49465c65d5736c494bbab2a78344c48b9234e28bd065577334c4827d7b64c54cdf5d42ee79879a8611a6fab2a39de2a651cb385acc49be2ca9289e9471562cc5e9fac7837d53066bdaab8e398951d750bb1c44f427a5b47e9715bc5954f50c2b22def6866ce850d4f32c63cc98db27631e5b57732a54c714d899d16ab2aae2a62aec7aea2de4f4a3ad6648db89f0de2ecc984ecb5a865645c5452a651d6f0ac84face9d96b16f54c4ed5717151cdf08d1fa5b4326b6851d6d28ae098b2f2c7a9e2ca5d5313542e4b693d28a0ab1762d45b8ad3346a8c928acc8ce98d17551c4953d2f45d4a7b5a679ee2110e2a191b17719a3dc6d8b398917a335475b436c2ecac8c31b6a1a8a13b5942dc4ecc931e51d671533dcfd0cb99338a5ed472ee16528e6f8fd63c54d0b5d51f)
(br 240
(k 8 18 0x50c5dd3b18f55ca78325572de2a61b54f19e36cbb9ee44cac8564f31533bc7b8ac82bcf316e37c688bd1ad1a22f5671ad2f26d8f767478ca99592eeab86b4df2dec4a8e2b2312a38db2a62ee7987b879ace5dd9d50d6d14f19a29e33a50c8d9beb38639435642caab9592de53cf74941a1396625572de9d8648cf1eebb830d9d3121891fc8b51c5943f54708d17711a594c90cf28451ccd674f30858f362435ac08bdb1246cab99351c67c8d9930ce9cb67d575dc11a6f977312605652c6d9855cb7a4a2f55903245c9e6778b71ee4a82164ed8955cbd82f58933a30d472deada7a06858b59ccb94f28e2ca51d7b0e29ad5b47eb1e6f81a26fb1e6b5ed2ee382344568bb95350c565255bd45)
(br 250
(k 8 16 0x16b2861ad65d5327605098a394649fa2f45b4d699a1435b492ab227689a9e28a30a5b4a2aa627a51559089276494678368cf5ac6486486d36d4f3dc5941253347ba76ce87b9432ca5e8ad0ddaca7e8a193129ec68d9ada0bd12a56d6b2762de715650b71b62f4508b56243350b4f5570a99b33cc624c989e8d529e3ccb6aae38c8999e18a36c5149e8578a99724f4db19d2da4f5591bf19e5b9e638c899be09d8653249f36624c324bd16e1894eccf1530e2624db3dd670f315a354a2855cb59a128a9e8ceab2778a293d2da1c14ecb58b715733c713dd771672a655c8d8a193b30c4ec6196e13b15a649a116e5e8ab99e19a624389b61452ca46cc9056986ac8bd16e33d7714529e55d0b47c3945c86b46d1726245a8e517ac087e99a35a3ccad98964c1a36fde331259cc9ade19e25cb787e99abb8ce8674382ce91b5bdad2ae56ca9b0233ebb8d68ad1c135ac096f6256d18935aca84f59351547)
(k 9 17 0x2ae51ccf1e624a618a196e66835a618da6556d0229711ca678930b5ade2ec394df30cad0688b918a6f8668cb3bc4c47589714227c629b61ca47cb39262ea1caab9251ad7042e53d03cd450b26cdad5b4cf15727a858ba1be0b914e2ccdf36c438930b919a2b4c321619a2b485a3e3dc7505695b16512e6d9de2a630c8593b47c5d4f713d10b27656ca994f4945699e5e86cd4f09daae5d4b39471c644ccf0368db2ea33ca3b267b8a78ba99e59ddb05e9453dcbb1b324a5141b4a284897b675ad1c131ab89be6a8675252625149e91316705b95b59cb59e62a68d84f4f32b25ad6f0459aa2ce5acf353cdf0f30cd27a678e31d644d4709328e1722f53d15b19eac9de13b15a388fd28e2dc55d0b19e8f8ab88b0aca76514a7a4a28e5dc51cb5916254d50ad12a344713dc8d0d1142314b28b88a19aa4c41aaa390b2a6ba89d9bd494cd066a4a286bab1a33a334c09b531a1722d4b298d14f42dad0da1b6728235b55c4fd0234d137c1745c9de3dd3d0668b52b2f496f2f21b4858ceb02b68a22da33c7782ce2b4f324a6786da3e3dd6f18f28e5dcad85dc85a7a50c4954f6dc9711f2260d98d2674bd1a27b8bb8cf3bcbb15331a6b4ba8b70db0ad1fa634c316f594b90e0971514ab93109f1e63dd47354262ab96f37e4eca398a1654f4d137c2862d5ad1255c43cc951ca2b45b4c505692533cbd6046f)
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
(br 117
(k 9 20 0xa18bd16919d09f17ab4a865953d0810523156d23661427c548b19732da5a53d3f404b314218db50c61d83226226ad9592361e310c498c54fc44d5705493112e30c2f4428fd58c3322e8c32f6b7a7a3562a61cce19855bc1ad574ec5d45a8cb13e0b293d2da39ade2e8c535ea18d585496d27ac18bb981262b18b296d18aa1a7e5ba5e15301fcbd5946fd6d58cb753c3067e91b51c23c8d8b98c311eb297b0b71366585ccfd17346c5bd572e24cc4f0ac93d50c6591b18430c6d836d7125e4f49f0db2bc4d82ca6193d13e7e91b25e43825e644c29fa255652ea35e2553d2da5b85d4990e25f47ea8e5486144687e9b60290ba5b9574bd6d06d9fa5b432c5baae9a8a196f0da4bd750ee8a55d42fe5b98750c7e92f19112f50d6d4f48519d2ea3f45892f0d5a8618138d570fd46c1b6a198316eb79336bc4bc36ccf92f50c32d3512f4ecc51871752da4f4c3ade16f2dc6d98727a53d83143276b98a789f4cc16555cb738c5d25c05d12a61cd896e2654313d2de27a4d4a79752dc27c3d9b64ccfd2ecef18327a27a564cc9d530227ab4957674d88719530bd50cbd82d5433a2a3aea09330e60473049b466048f16d2a45c46bcd19432b2604a9aeab1825d3d27e15d570388d899d174bd91e71d6f4bc29e614308a92f4564cb8d8a9ebea3617550c35a2f46d67435ea793f5942f5691621c55d452830aca5a53d09e8cc9a56a56506d0aa1745eada5f48113f2a6c282c697b5e1762de97a864d435e379a753c2a450d6f4fc8f0ba9425f42049a8a54f4589727e98e1fa594a791b0b4a36a39571651b608f31c3326c5653025e4b8ade9795950d1f16f2a60bda7a3b48515e2764f47698125c0ce96d814b28ed3027197325c57861081214b707697554d6f55c5b405eacaa7afa55c9f96d10a4f4baac62ca5d5530850cb97711ab797b4f5134bccf)
(br 113
(k 8 17 0x16501b63d8571962dcc092eab813e2ee4fcad55c973343357b16d125334428a79432ae4b8cb4cc5d4334be94f5944fd592d28d8928d884f5e92e261525196b491b0a712e99976778bb93f02c4a3a7e3d8a512e928302b493130d5705689512eb49a50929815dd3f2dc056a62334bfafaa79572ea2d23345492551c9f8beaca8d82956915a0cd1b4c2a7e4c50b31c2c64cc971332da5d8a50529314cc5b56326a28e5f49a93114aab95a2d21814c55730a5b81daa1a661772164b96955ccb17528e4cc5b49893516953cbb3545dc5a498aea6151b45c4fcab82ea3697113d1de9292e6697b1ed3025d4a397d26a49455cb731ccf)
(k 9 25 0x5d492a8654c54d5b02e4a730e4985d24a9f8b489510a5ac11e2663d9535a410a498b74fd2504d8952dc9997d46c2d25bc9d92e56c9993d3f4bb13d1fa55c9983d92f56c2dce0a62618a793f15e0d294334e7e96914355c2ae7e89f5bc9705b4e89ad13e4b9fa9984fcb49fa214bea362664c434e34e5954325d3f07328655d2f1652ea8d99a1432ae4fc50c8f0ee28e539fa0b12ca9fa4a32e2ad1b2bc266314fd1433a25942668d87b11e50da725c2944b91b2624fca72ecef0b90478b92f47f1312a44c4710a393f5a4fd31c2b60b15a53d2ae7e94329e1fa55cc388da9e50d2f45c46cc39692ae5b4a1a3e6d85a4266b48f6928664369335b4be9752b65689891727a19a5bc9f89e93f31caba5e28653c97850cb189311e638a718a9f89fab67e82da9984cc4299aab9de4bcada4a6da160b289f09f9fa56c9992f2a45592e778ad8ab1528b81de7ea8653c55cb490b4f46bd3f25e579961864bc27e085494a50da57836d5712678c628ab0da4b9330ab31c2cab487b1653629f84cc638975a45b4b2a7e9284f53f2de45c4b9965d9de1590b49de5d8cb16a5e877afa8d85b87793b5f51f02ae9e99656c9795e4fc5a86597624a63a1668858d2f19621615754c4998e153494ba8baaf65d9de47ccf13325e55c8da260972626393b06689515a638b69769f94f056ca7ada614ba9b68b8b70c747c16927e539fa4951b2260a79b67e8b6976659aa0814bc1965d85d51b186668a93bced)
)
)
(br 190
(k 9 22 0x17712f152199226768679d6bd90b075aea77aae19d55c46833c6dab2c98779d6b78494c0bea5dcd0ada2eab582a45b97b0b73b5572eeb39089e15942166d8eb1eeb18678c71521d6b6832cdb42c2165ec579e628c674cb2368b9048cc99d302ba8cd3bd5b04696609755c6399e1b11c492825cf3196ad82e25696f31c5d8c533cef0cf23e3f4638ef0c723ead89796723e3dd8536c09755cb799e3bc12e67a2646c8f9da2da25c5ec65ade15931e36d6f23655cef07eade5dcab9ee1fa8f9d6a288580af18e978fa6d8eb1eea2a621ee5dcb3a6616b5141b6778799464f5572ce13d55d174d412f24a3f4db1de3b412e4d4f322e3bccf0fd334d8aae0ef0cf1de929b155cd295b1591b155c549e630655cfd3ac1faab9ee15a564b89b11fa27a9ab0204d9bf18631c3f95b15e7984f4ef19e47ceb1eeab82b466875a4ac995b5657b0ef17b25ea293117b564d68a2ad63f4d2aea59c0c31e64bda55647e855ccab26bd9350b15b44bcc0b42342b39315bc3ac1fcb39fa2b53351c2b256c2de51cfd3acef2ce1475151f25e0fd2cea29472d67b83dceb3261e64bc7bab259c4947ba8ebd892ac69d825d5718b266124ba85d45c2d45c8a531c04b9ee2a8b11f425c9e8f723431ca507989331c126929766780f22c9e62f42ec6195b28e1e4fd15a669de16d1ee5182496d2bc1643a8a518a79853cac9573bc518c746c5c4628790af1bf162315710f72365ea8e0b2a9e55cf728e3cc61a767e8a7853caf17677a4a6d89d8234ab8e246c2dd251faa7828a4ec8dab2b795b2ae4cc33ec9959266a79de2765d4a294f1573f4f70a294f3f4ac95747c16e3151b0831b633ab88c33f47986383089718e799a2a39d60b211b2346396d09e96a2842d45d8ef234591c427a1f4cf1de928494abada5681625a86111a3885d957494568cd5c45c58538d69)
(br 195
(br 180
(k 9 18 0xdb1aa7e9432da0b685699a2542550b354c098e2ec8d860cb58d542c15e294fd3ccb69b613d12e5b4a30ad10b334c71767180b13f4f3286b78bb05e89553c9e9573065b9d69f855c7e9d63cc688d519a27a51414a6a89516e799131a20a117a7e8528953cc2d4b88952dceb0b72f65b42a9c663a8e12e23c8d96d0b72bc2ee4b97614f24cc187331e1753f55313d2ea27a2c4638952dd470528a13f4ba95730ceb03087330207a5d436a7a5b4c70b72144f4b69767181265793f08f14e5d84992e7e853cab92e2ed1b0589fa54cf336c33e31e9eaae4cca783cc718db55c2da798db216a78ca8b151d3f19917aad8ce8a39ad5d49ea62669de0c99c63b63542a99a3f45ea8e33ea9850cad1763cc2ed7b21616f18e799fa3bc2846f5ad162162b89b6345450ef36e3347e8d165419363cb19775145d5570f31c60d13cc7192ea38c197528e4cd5b5b433a714ba8db50c778674e297538c6896e1c135a6d9fa9e816f3cc2c4db1de7e8c9adaa2931615170ce9752a6758831262cc688674baa7a5b4e317527a2345e9b133a5185c4c2a8a4f49d85d4bd2e2a38294a114559418e28ca5166a985c4750f22843e96216f0fe23c59aa65e9b617623c28aa985c89f51c24cb73ac368a792e778a795328e669fa17528a604e32b450c2da51c669952eaa1820c5c88a1b4fd25c51cce94315a529aa1c51fa9e9951470e6b697507e8b72cc6a99aab9ee1651b68d860c518598f713e9d9473ac859fa2b51f)
(k 8 18 0xb291709f9772eaab95b5b41775b4b797550c47c30a8a54c46c0ad14a618874bcc727e14728aab96f09331c13697aca578ab9432a68b9e613545c97a262ecd504a8d12dca18fd2da7b821650c7eb02ab9630b309795e47d5728e1462bc8fa8a156b2b2625e6b46396723e18ea9b0a13d45c8fab618e28a50d1b0a1ada5151f4fcdb079a5e0a94fc579b642cbb8c302ec4d4973f4db56c4f46d95b59456cbbaa62b613f5dcadada27e929752f25c4b2953334ef11718e4fc5d42dc7d4a19e6b69792e24c4cd3b45d47e8f32b628aa98bd8b52bc5d47eade05896ea38514b73cc6d85fc9e96eb288d96556d3f17508636c998a28bd1754f5532da2ae31c9e897236ad836cfd13228aa9925594ef2c60fd5bc276a2aca5b450cc797f58c3bc6d95355cf706d94755c51458d3b28e7e91b47ceb)
)
(br 200
(br 185
(k 9 21 0x16926a594694cb8b518e42c55d350ce90a1f5c109716e45d8b4f41a14f5250da5d455c1b4a918ece85a8a362d6d08b8f70994c4e0a7a33445cab8c706d0ba1521fc8f93213f28e368bd67428a62dc55d52f19627e92ada1452ae578a318e54c4bc4fcc2a8a54cf704fc59a8a9795346c25eaba2e7e89e82ccad8cf55c28a7e98e9787e8c75bcb3831cbfaae8b9332a647d0b05c5c92b64c55728a24aa3a6a6d8234b6859cbb985514ad9fa5785298e19d19a5b8b28c72ae54c369fa116b69ee2f6334b68fd47c064cbb957514af3f463a5e8d87b93145c5b4638f744c31c59cab8c293f29c638f72a603693253a7645cfd36c08d0c715ec28578c75dc98a5e2ed4527645d0b01fa5796f55d174d4d51352ea1a2468ad14715a5d4cd09310a334569fa27ed684fd6528a4d454c9a9fa26ad687a455ca3ad26b53d13d276ac9651992d2595751574d44947e88d8f315a4d47e8daa2b3a3e8594cd1b60b4a4a5d4cd2542ec46885344658b294526a2a64d4fd1356b419f7acbdb267b4e485a4a293556cab90a2f69d89a9652b25148d92f1e6234d11571475a4b71692ead0b3a3eba60fa969342ab8b495719aaca7a5c4bc953704169694b297528ace97915a24a54ca393f3fa668ab8cd2a67e86793f6b4b6b1621606d2b4f31ee2ec55c7b9590ab9fa578a90a724a5d9b628e4fc17aa39335b42f499aea0ba1ec8daca669422ae46c7ea3e7789782e21b49a89718e5dccf22e4bc54aae26a16e2a4c75bc8d9e647c2ec3cc5d51b334659de7689a93113126acb97f16502e98ead81acb71b633cc0aae9f8ab85c43693517f54cbb9e66797503e8a11744cd7531c0f65e4c715733c5e4baaa692a8e10a46c658fd06d9fa2ee4fc638b71712eeab947674675c10a39572f47eb163e81525e85e88d5b52513328a8d8588b73f4a13bc51427a674a29752dd570d397f2e2615450db2e2515573f4f70c71ee55c9f91b47ceb)
(k 9 16 0x4945dcb2947674ba84ab2e12a24a55c695752f427e3dc952ea9e9d604288d6953d344514928ad19a6a85652513f46c578f71e605d10a8d8688853cc344cb0718c355cb2945494594595a53a64c5754f433a5d51b04f49dab2d2a4a05db4a2ea2a8fa194cb2f4664b88951425d455c1142ecbd4f49993f2a653d2504fcbb0469e64b92a27e5e96e6685d4cd0aa234e095a778718336ce91a694f319d37a8d86b5931bd5fcb58704f316e2f4adb3a33ae2a7a654c28a39455d4614a285bcef4f4cea4abd818e334f30518ba659456744f42a94534aba83bc5185e8d108318677a7aab96f2a64cca29670bd37aa7a4a117334d542c1453bcad1aa2de9e82286d0778da568d517aab8c7823d8f55cca83ccc592ebb83ac8d03fb5a2346a8da2f54709f96f1b545326ce8c796f03bd577045998b2c69e9452ce0eb2845596719ea78c18d52ee9fa4a2ce5dca39955d56d0b29951eeab8694ca96330a5bcc72ce5b40ef594ca925335574fc64c64ca31e647c5c48f88f96736ec2a7e1a536c5ecb89de928ad9775b54f06d9d630a7b91f54c2de798bb16e31c664c286d3dc5bc3c87d0c28da508b395b2c6429b612e2ecef09b03a1f4c29d6a286388514a07b5c5284529c12d66d8da2c6d68eb4f4fd)
)
(br 205
(br 180
(br 102
(k 7 15 0x1471ec1dee185ea8e1069f862d653829e9b627e5b48b82c4b889531c4d8ba9ad0bd906b296d32a57855c578c728458986779e614f45c9f9462da0f66195a0c315327a53cdb3bc9f8162638c33bcf349427e6d81145d4b93bcf31462b4cf14f0e299d2ea654b296d55c5657b1434cca79e60fe3dc77855036b3255ca39335b4ad15709514e778a7af64cd2538c2f68b8f70ab18e18e3dc2e4a38dad69995b49f85ec7e8ab2e27baca494d5)
(k 9 20 0x1064cc614a28c287d17a77cb89c16b45c4598bd15a51ca2b3a15a6546a8bd5b4172bf8bd14a67cad8ce9de9e98e1c1614790ad14f2b65156d0ad2f4196389754f4af09f29e3ac7b8cf28c1ee51a7609e9deab91f28e3dc24ab68bd075b5a294b89991532f4779fa3545698e28e2e23454532a5942f63cc65b3a9e8cc9711d62f4fd2bc42cd88fd15a5aade2e2051dad17a9eb3a2b436c1b53d14328cfd185811131aa3dc92836d432ae0d119628d435d45d58509fb3a9297a14f38c628ef24a568778f711723e3dcc1a8656c31c53d6f1d62ea7b91f51438c6d8eb51d6d09f9173ccd28cb2ae0579de50cf30c715e15e174d09de8d8cb674157294cb2362b651da52daba89f8594c73bd254f43dca78c311727e3dc67cab91764c9290602117a508410f2d08628bd5b40a1136638af51c618a7a7628e3dd1f3ac45cf30f715714353c559712b64f4db3bc2362e2ab89f0db53d1728e4fc36c9d8ab28e7b9aa7e92e1fa0db3f4d68ad3cc8983f4b6ade5ec8d93328655c36c5696b53c3455345c1b62f5171a229e5fceb51c42cc08d1023c5e9b660cfd3ad3f0a98c71462cc2cea294f2a60da2f54736c0c451ca511a2e4d53f412e694cb0a295a5b4a78cb146718d150cf714714313d3f455c53cdb3ac971a12da29e51ce31fa28e30c9288f3acc70491a22b4af3bc7311b19616632c16f514f33f4d504d8b125cb787ea364cc1bc558ad99653caf36c16a9e96d1a146c28d7b0c7ada2353338c1c63acd6a7a38a2949893b29e798b694f4945699e27a2b492a7e29e1475b46895e2ae5d48d8b6a9e1faa994724a759de15e344678db47c85)
)
(k 9 20 0x1fcd989a8cb1ee4bc51c6692f26c4d5d306d33d9d19f5c467d2506d9b51d63dcfd51427a4c4d0a8eba8ce9990859e63ad3d2ea4943b455ccfa7a5ecba9332864ecef0f31da31c688db17b1da9e8665572f6779432769782bc638ad19a7791351c354a28eb30a7b8758ed47d5909791f1eeab9352663ac1fa75a8e1a15646854733c3320ba3dcd3b2676cdb9a155d771993261a933ec9ae2a29855b45149981f5342ceb029e8dba8a26a515711a138a664a29775b44c4d1aeaabad633e33e33c36cba96d55c758ac9de9e868497a7a494604caada4d54727628e5bc3f4aba3ea287794524a614b8a7e27e45d3356c1da5e47e86c4c9b5ab8a8a65415a33c7699d51585051c7b86a35468a8aba9351572f65bc8d8f71995d53d59c35ac0851ccf2de3acadada2da1d6aba4a2de1d6778a74d4c287e83acfd1de9e87e96d342ab9435d455cb698f23e2da5e49aade1d654a8a32e31c8f8ef1d68daa606898e2bc6c47e9b618e7593b19e9f8a99313624fd6f0fd0db47c5accf0d89992e27e84ba865acf75141455bcf75d565)
)
(br 210
(br 185
(k 9 19 0x7e88f9ab2d623e5a56f60c2deb497733416960c5157750cb59ee44c5bd750b68fd514baa5e19a5bc8fa622de9a8b792f28a9d80ef765452decc850cef19eb4a7a06bc5eb0636d9d254b68fd177262514b6b5a1de36c7b92f33416f764d18a5664675694f53f16d0b79b6a183f5451754c476a5e33c3b475a3e2628b88b96f4cc9a86d8758b73f43dccd1da9d85fd432ea28a978ed4f432e704b716d0b296f3425dd2f50c6793b3dc8fa7eb18658eb0a293d4948dade5d40ef2d65b8cf5dcf70b78db1ee5dc3cced1de9e8c9876ac6a18b1a769781869e8ef2eab48ceaee6141b64bcb78ef1329e94a1da9993512f33d1719d28a5b51f56425c6381e6a2a36bb83cc8586399736c2acef4f52f0678b28d531cf30c73ac594978c73bc63ccf9836dd3f07ea8a4fd1f0ac98f11ab791b45d5b0ef06753d1de759861ee978d513d5144943dcd54cc5ec6687b8f3674d883cdad5d43065d4eb17a36cb89fa08d1fa7b97b0c73ccd55a41aa5d4f716ab58778bd96b2ea2649298624abb8d525e057a5e60cf31b63ad3f56d47)
(br 85
(k 6 11 0x5c8a50a545ca39ad1ee5b414f45c7b9aa10b12a4f51729e798b724a66828a5d4638f735466ae27e825c7d14a23e5d47e9b61d4bd)
(br 215
(k 8 16 0x2b22ca1062bcd53dc928ce9a10ac8d16744a94a1d41e65dd991a2b284a88508b90a8d8f37143dc8b9475d44fd254f456450cd98758ef1e6345451cf254e290ad682dc5fcb59ee6a86b47b9715dc2dd171ad51d750852ea9e842d4f1de9299a1bb594a28b29774f4ba89e98b24b008bab2a13f3346d92528a0a550cadaeab8851cb294f17f17728e8053d514b88b2d686d93d28ee0832cf70750fe31cd697110a6d8627e8ac8669ad3f40b52d65b9631b67b812a75aeea39170d696513ea1ab256d7511b0bb9de51c8daea9e87795b29e42c6da4a5e86b4fd33a51585)
(br 225
(k 9 17 0xa39fa28e56575079b3a1e636cfd2eab283cc8524a5d47ea1617f3cc8d87ea2e1fa8f9861ee2ca6696d1fa6a87e9750f31fa8586b4669fa5d5650af13e3348f986508cb83ccc721629c8d8718cd2dc65cef4fc17b3bc7196d33489a9e27a4fcc19753dc5ac7793333e50cb194f45c6747e8cd2e26546b5750bda86704ceada1753f45b97aa3851d1b2d63f51f20c46c46c3cd4f31c438a799e19f53cef0b719e4fcc19753dc5bca78ef19e8b86796b1b646d1f0fd0fd4f4b697517530664cd8b5a355470a39fa5d41e6ce86d9fa5d56524a13d1e6429252ea3f50b0b7a2e1fa8f93b30c16e494ba99a5b4334fd3549711c2fe5ed4705b8fd51d830cea7a27a7e9952da4948d0bf9933063bc6d91b51c8b8214eb1de45c7bb7e4f85ec32c79ade65cbfb3a0f33ac20cbf9b67e97559438c6d8579de1fa8f89e8fd45c4fcc742c3063dc578c72da9f97f19d2ea5b547057a8a50c4fa2e6a8b6199372594b89251590f2b68bfb5a4681dd3f0cb3dc899171f551cd6a7a13d2ea28e60cf716428e7b8c71e614aba9aa10a314db3f459436cb29fa2caba9252f46f)
(k 9 16 0x1655647b88524a19d5647149283b97b6753f1ee33a8b95b19d2eaa3a7a38ad68428a7a4a1aab28ac8d68d551d7533451c8b94f17728ea28a19476744f55b5b42d66b5451b3674e088b9471ee53cbaae218e47d5b05d93f294428ef18e189fa29e514d6b0a15b36c529850ac9de928779475d4bd0518b73dccf9131e64945d422e798cb24a3b91317751d3d03448d38a42b5a35a28e494799ad1aa469855b416d1de42850d955d4b29e62dc3bca7a4a1171ee4a9aa66821645d4328eba8a793f494bd05da8656c23e3dc47c7ba8e56c51d4f164eb0a52e222e429b614ac286b4db28e5c43a8a391a5e8d53f41e69f97f23e1774fc8f96f56423ea192558c45d5b0fd30a4954f0b68bd5646a8fd1b65d4c508f8b69254fccd0593f59516d2ea27a2f46da3627a5b47d48d3cc36cfd0fd2da6aa8e23689c2617750cc588b91f56c3cc50cf721633c3f4a1a2e47de307e94327a8b8798ef1aa9f8658d51fa7b91f16519e5dc8592553c7719d2ea33aa28ba8bd5b41b62c8bd3f43f4b69aaa382f4b6ab23546d97531419d16ea39e646d137fc97)
)
)
)
)
(br 215
(br 180
(k 9 17 0x354d13326f4368f302dcef17416b2342a9ee6a99a2863ac62850ccd2b22b265b3a36cbd0d6a86075aee42cd6a865e88b90b2ce1ee33c778bd51d930ad16aa987190a0bb96722e28543154629760d52b655ca9ae60d550d0b17a0bb8f75946aa864cca38bd154cd5d45d456b0a36a17107b2541ed333bc594b8a7eca8b2aea2ca5d4bd0e097a56c56b7a1430bb866216cf8db0718c33346da76ab9de2b69fb3a9282b27791f22642c6797624a46c899d62de3442bcd53dc3dc45c6781ded6b2663860c9da867b9c618e1435bcf7354ad5141b755d770e307593f51cf36b4345029650eb19a38d4316515e38d6b17a13f2dc1c45882b2805991c4a531c28e758d694336caf19a79b3a1e66dc15731edbbd231e55dd517ace81e6a196f565ad71415719e38aca3aa798bd5d41d636c77b5a0d9ab25dcab9de0db45cbba865ed9d0b727e31cabb8a5d51b031ce317a3450b15919a19d2ca6cd7f32e63cc9aae514664e2ade77967068ad6664c79833429fa4a9e864cb298560c10627cd0a7651cf706b4972e2a3aea27e3dccca7a08f51c594a790b4fc4d8d68b5aca3326b53d30a7b8a38ada7a53cc2a2e6d8b295712e2eca9856cc795308d0fa1ee1fd472a6d68b21ee594cf975175495713822a61b69d88d27e51cbd30a759de1de2f48587b97117a42c10647d432a656c31c5ba7e77aca0c722e508b117712e55cef2b61dea9aea09faca2ca56cef08acc9c54f4cd0a388d8bb514c2a2e2ea6147048b89fa165889f9662164d98e0a194a23cbb1560aa2ca5149732cf7354fd)
(k 9 16 0x1432de2ae2a45797b4d42263dcb3ba26e424a1b5a71ad3dc6aab24c54506a8cf1e6a285bcf72ee47c928f33ac3cc7787b9d69f84c497a8abdaca1432a642d752e21252d45bded2eab28ab85655767492a6a1595d4b2b5a5e812e4195331c9a85bc9a89791f42cc719611a50cf7354ad1cd0db0aa332baab214755cbdae21aa54c778a1a7eb299a3064ec6643ac63d994fcba875ac6a195309f9ee3cc1e43e98e2ea1961992e2b296e51cab9ee75a8a2665bc3bc8b95736ccf9674d4fd0cb8ad9dea3875a860d69e63bc5d8a39d6ba8a92f20cb3bcbd8d5362c2a8a2ce44d712621d628e6791322e2a477a6a768cc8f08cc9a76741bf216c9baacaaae1de8d87bac65ec2d4754d39d31ee16e0ba4fcf32b67584d5572f66784299915266b3a34e46cb195b2de15b51ceb1433bcfd6041de33c689a70ef3dd9d51408528e655572c63dcbdb42195306ea8a512f2f581074cd3b9aa998f342ccaea1fd3da5d44fcb7b3a1e65ecb38ef27e24ab7bc2cc9315953d)
)
(br 185
(br 118
(k 7 15 0x33a2dd1718eb68a3863ab6ba828cb88971024d426d7b55c2eeab96f25e5ecc70b698a5ed3f33c19a8b8c727e6a84bd3f32c3cc5d85c8c317646c5d4a1a7a668cb1527788b85156317667a262fe0e2a7a5d5532ee05648b54cbb8c73cd4733c604c1a7e47ceb)
(br 106
(k 8 16 0xc75b428c254b701c93f2dc2a97533419a2b54318e34436c4b8dab689f8af06d965514a392e097514a70da31cfd0950b71a25b4bb234f70af16307ba8eb49775b4ad953066b5a9898516d4d5170a2a5e47c6291746c3347ba2628647c5d86154526209b58c6ad454bcc70db08f98e2bd432b654d1709795e2eccb42c50ca296f2ce083116a38a397528aabaf60a2ade569961355bc578fd1431fa978b297b1fa9f98e0c714a236177514ba93155c971471853f463ade9794e057adaa392f26261455d3545cf3)
(br 117
(k 9 17 0x1ab33a1e6bd9a117515328a5ec5a9e62ea9282844d8be7eafe17f2d4af06756d5a458844d692342d57717554c65c9aa4a0a39593cc4f4cb2c41b326ab68a65c4a28ba8ccade6053d54c5fd7755ccf05b8db50c99892a8e1252de2655916255c5dd1b23446c6d0fa1652daa19251655d4ab8a19470f655cdb2f42b65a4bda8e2d2605772ae2a64d44993b67c51c25c61aae6d9fa2d246cab9752ca0b296e69cb6969664c0861953302bb957022c952dc7e8af51d4307ea8e15932d437053d3bc0b712adb99718ec1828a5b99760c2a5774f42865bac6183236594c756c0c09bf1625dd9d4f4d89835a492a8e1993022eeb4a7a36d574fc4f458c0ba654baacac182dc2f44c92a51465ade5dd5305d4531755a4b751c099196b29455bd3b1530ae2c4db50c2deb293f16e0b7b2a28a2eaca6d8bf8514b75bd530a11065c4588284c598f2fe5b8db54d473f417f1de1989f97f28a3bd772dc0532dc658fd28ab785493d3bd5305196e678598af1de6daae7b82d49919718e6d83065659d5953b28e2b631ca38a29ee7e826cf69c55b47eaae46d1f)
(k 9 19 0x1752da05ba4a9ea7e46cd684b84685d56d2f69e93555c714ce8238b764c4ba7e5184d429d6d5bc50cb49652ea5b49a92e16528ace9753423e98e11a31c3e9521452ae2eda72ca3dc2ec428af12e13b28ece9711471cccd0bba861fab791b59419aa3af619a7bad20bb18e8d8f30c72a64ecb293d3355b16b2ca56c31c5eca192527a286b299a798a293b2ed3f0799656742e8ad9695d44288d17a5282ea3e85d0ea1432bc5494a3aae0a7a1ee5e85daf265985092a7e5d49e9652160cd14726a24ca11ad19a595793cc4d91f31c558cb0979967b84ed6f27e15b674cb2eccf3bc27e3dc8f9532865189297624a638fc96d1523322ae05d55d9d60428cad8bb564a2833c5d8ba42c65ad242856c28ca2b72cc96909510a2d2b68baba814a6549a8f7214af1522ec1c4c719d5143d4f4146428ab9812da0f431cabaea9e89a04731c50ca30b19465bc63ada1a750c8586b4a9ada518ba34e46c518c71cc42c9f9691de3c2b6aca0ef08512eb6a5e5941455b5c93261532149da86519ee3687b9652d20bb5a48509796567421439152a28664b4a862d27790b5d47d19f07327e5947b9522164fca195e4cc5d85d4a19ee25e8f9462d22a650d7530a1b11744c8a9aeab2a3615728e28c8daea9283bc7b84baae4fc999521752da50cf722e519965e850cabada4f44bc2ae429a72ca77a4a46c31c3bc678c7236d385a53f236b29e615718e7991f13b2a41fc8d91f15ea19466682b650cef2d2b78b2a7e0bcab65a4979533bc9faae2cab388d9631de2369f9692ae32ca70af51c54ca194527e55ca398e1574f4b19331712c6a18ad96951d1715730a59ca38a2859aae51cc2a5e0b792ea296930ab283f86f54cf73f4db)
)
)
)
(br 85
(k 7 15 0x2b46691b16e44c2da46d6f12e1535d42dea994f334899aa0c7adab18c7a664f4e30ad9fa26c9e95928628aa79b68b831c579e61751865787e89b3aa639aa15917a314db46c36cd10c744c5b8e351c6782de9289e8db46c7e9760e22943685896536caf02863892a11b0ba3694a6896d17a2b47e98e778334b69aa3bc3f8a297f28e4f4779fa7b91f)
(br 75
(br 235
(k 9 19 0x3dd4323649436c2ea858f73545dd250e31aa46ada0f750c8d8b3a4a3e8bb95b3161dc89a7a2ea4942dc479de42c46cdb2f45dc36cf6a9e59cad9fa1fa1aa7b4bfada17f3f53d062cef165306bfa8659c60d475d4c282763dd7718e45c8fa862ee564c299f31e9f8c591f31e2ea6785e4daaee63ccab3eab8abace1a259d476742343e8ad1b65b467c569fa3321c6cf88d1ad2da5a8b20db18e6a8ef13f1de7987b8ef18e7e8da75433a4687d1434f4929a21676e4fa959615450ef11729ec2828c77a165eab628a494cf85d47792550cad0b72f436c7987796e9e84fc779c63550b255b70629952164ec4ec6d9651774f5573bcb382bc67ace58c3f55b2ae4f51708b96332e5dd432767b8a195b23655d1f02fe7e93e26cc715e1b64f4f719e47d4764c31c5b8514c187332a4eca39ee27646d1f3ac27a564c79832dc8b8f33bc858594598a398660cfd0b28ef30642cfd50c6151b0778ba799b60b2a1655cc70798b7216a294f45c1fa65851ca29fa6d9ee6a8a289f8ef28e42cf322667ade2ea1b345cad97108f2e27b9fa494798495591fa36c50c5ba9e56cab86744a96e858ab8952ee6b4ad9e677885833c7790a5d4f313f1653bca7a4a2da1de9295a71810a1459d07a5946d2b62cab88494492ea14495354cd)
(br 255
(k 9 18 0x14530a13f15e3dca7ab2d9853c9f8f32dc67aca1635fcb796722e3bc45c9faae1c6a7b1e13f1ee45c8fa8a5643bc89a7ac18de9672ae50c9ea760f73547989f9713f43f4ab9435b433d7527aa38468ad19a3f41fa3bca1a8a18150c77a7a2863f4c19935b4564b1aead687546892550c628fd2da6a87e8c52da47cc309daae27a60d3f17516e50d170a19de38d4f23e858a18c51aa35a3345e96e1ee758cea3eb2b9a0f328eb68cd15a3f43cc6291b14729e7e8ef0ba8f1ae28b8c99752de5b54750dad0f714750c628fd2da6a8b691723e618898798e33bc2ae5e98a27663cfd13b50d650668cf55c19aab9834fc38d4f13d28653d1723e8581637a2b251d6d1fa17528aa18c50bab426145b9fa5b4d511f30c45cc7830c7593d3f45156d51c5b55916d58c3f54f0b396334664d171752de5b54750dad1b32ea6b4c0845d3d1574fc7794f63c515712762de47c9fb0685819a778e32dc18a779133447586691353c4ecf723eb2c4e1de16f2dcb886793f65c4fa16286494ab93d4ec5c51711f22ec188d99d1435b430d3d033cc71eecfaeaa39060ad1144a87e95914750c798b6b060625887792ad683accf1e650c4f4bc9854ed650ab8f3286668929b60c7aae798b738d0b11723e619421c63c634450cdb1c615728abb8ee2da3343788993e4fc44d6f51c36d4f31c5781dcb7a8a55ca7947099ada42c8994f0b72daa39c62ea0b88baa29570b151cfd2866d8d145c2ae758e3055c7991abb9ad5b44fc5b8f342c36cc533c3542ca515830eb086bb93b16d27aa3a861aacb8286d994517453cb28ee2ee3545ba8e7e9ee27655ca391b47c51460d3d01ddb33ccfe879b1e4ecc18ba98ab2822e53db35fc46d8f07760dad3bdeb)
(br 265
(k 9 19 0x36e27c58ca79596b429e418eb23eb28db91f22e64d0b3021ee3bc2ae859832de9f93126630a60cb398f4ec45c678eb53c27cd991750c7718130a62c9d91714f15729eb2b1efe856c3b95729e7e8929572ea8589da8613f33c8fadaf1846d832ea59cc511f1b350cad8c594323e5d557654314b68f744c65c7e85eada6542e23445ebc630d7527aa38778f71961e6678a7879b1e4ec53d6536c2865b5771252864ed4f23e75842cb2aae3bc7b83557730663c4f8b199e9f94f18f17630adb96f4ec9983bd7715e1de8f8f713b1c760c9f0bf871aeec99713068ba863b8ab94f14f27e2ce798ba4cc68cc7a760d09572eabbb46a18c7ab6fe836cc18b715742d3f2661963dc3cceb19e1fa42c4d9b6a288f8f74ec0cb3dc858db1d61ddb72de6044fd8350de30c193b3bc9f8ab9b642c6a8ba99e628ac85d5772c660cb796750cad931266ca8cb8fd06a9a22f56d32a2e23445eaea0bfa865b48d8fd5dd3d51c55ce29b133a5bc7991b44deb)
(br 245
(k 8 19 0x798669935fc46c8993e226b78b694353d472160fd0a395714a7e9aa1fa32cc313d29e858a7a866d91314311b2ae50cd53cc27abf94f3aa28e2ee44ccab326156d16d2dc63c6394f42ce311332a68a2e0254d531c65a1651c28e354c73cc688b298328e5bcdb10b29c57a7e14f3ac718ca85685d32a2f5770a296732679b5ab68ab92516e3cd0b0ba8db55cc533c5dc67451cc19775b45fcbb9832dea289d94738a9ea860fe2c622e655772ce51d435d45d46db2e16f31e4fd6519a31e5dd4f1451625dd4714f0da594a39aa7e9ee14f5dc3ac6da863ccad93315b2de17499868d7750dfd0cb13f50c2b4799252deac8ce81b6e59c550d3d1435d5570c79773f45692553cad8ee28a1b67e91b2ae1575dd753142ee55cb7a86614989332b6ca9de21633a2b653cfd28e7591b2ae5b51f)
(k 9 20 0x28a704c28a19fa28a19e4fc7b94f565b332a2ae4fc4fcf3594564b793311f22eb389fac62ca4fcf18d5266ab871a9ec781ee45db723e64cb7a8a56445c578ef2269eb0614f3f43bcf328655c3dd3d4ec1ee6a8f31713f41b455cd117ab69950cf5d49ea8e11a2b4668fd0758cd3f464cba9b322e4fd4311758c5b47ea9ed6851c6d93b1fa7b8c70fd3cc3f5173547782da2dcef55c2daaba7e28a2dcb19332868b850cef1c6a7a162da45cc30f71de0f7344bd02e9de6693d0c1ade63ca79d6b28758ad47dcd092ada2b4668759fa16e2ea3f45ba2e3dcd511711b47cc30f32ea1fc6291b05893d2ce3346d8f751ca79fa0bf94f38d471932de7588b9b336c5bcf350dad1de28a53c16e718ab9e67784fcbd27662856d8331e36cfd0e39b72ae9da86b2827aab95b3bc2b24f5574fc31656d3d2868b871a9e47d0b02c11a51d6d16d2b4114cd0eb39a7e8d981d6799faa385d56d56446d6329e17f29e8b8c096d32a64c64d7551d436b445cab88da3e494c305b836d431fa2dd472767b8c71473cc50d1735460ca294f0e31573ccef0758ef2f4c514f2767e89da8647d6504f4ba9972daab95b3bc2b24f55718b50d3f0c5b1e5149896326650d170a19de38d4f23e8584956d19a2b43acfd05b49e8db51c79a8616e36cc50314eb19aa394f3f5ad08da3e45cc30fd23622e4fcf311738c60cd99ee6a8ef14f0b71573ccc1898b2e47cef0ce9752f4c518f23e7e855d3b50d650ab95b3bc31663d572869f863ca1aae5bd170ef1c6a791f42c0b89c33c8f8ef15727e7987791f14f2c67ba762b26551713f32e47d8311b33a28660d6d1834f43266b59f5d54720c07b15a36d47366a181b64f8cd17aa394f3f47982b44512a588ef0cf1252de9d8ac9e650d650c199a1433f4928ef36c3cc5b9c68588b91f30ca1)
)
)
)
)
(br 65
(br 245
(k 8 15 0x2e256ca2a8e55c56ca2a9e47c54c3f4d6a9e398a38759de2bc5b475a9e33c8fb020cb18e6a8cf07b9fa6d8eb16ab789f91710b16e6a8216ab99e4fce31b647c778799752367590a0db1743dcd50f71de30cfd0db1aa56d6d0ab90a28e7e8a34f42a6778f329e92844d473be2ae5ec999de3dd7533450cac9632b6193594a28c2a4a5b54f0b72d646d1f2ec1debb8bb9575d46759512a56c3bca7af633e4fd8508f1ee3bc55ca399e19e36d1f0e6c9851c9d9d633cad8d50c723632cdb5bc28ab78cf1432de3dd592c61a35ecb89830bd5e4c296d4fc8b85e8fd2da8f87e9452da5dd4f2b65d89d8ce9574c4a789293135a24a2153d2ea4a8a194f5c447d5b335d7)
(br 255
(k 8 15 0x16d1fa28eb8853ca395ea2854c8b9de55c5154f1cc1e63dcd51de33c6d833cf3196494eb0f32d56f0579335144ab6e2da59451cac95b12a9eb020b73544f8cf13f38c6d91f1de2e23cc8d9d6428568998af3cc7e8a316e07b9aa4956527a332ba92a09b16a33cc594f59451d755c447d5b33433c07b96ea1aca42c6783f5854948b9452daa7842d6b0cf9ee3bd4324ab785b91b47cbb1171e66849893f0f75dcbd82c57b2f22f6baa8e06d8ef50ca7850db562cceaca2624fccb99361451ca195719ebaae216e3bc758772ee51c70cbd8cc9833169e838ada3f4bb0cf1d65dca3b2615a4f43acb8a8619d1c5251fab785b8af1de28662d6f14764cf31475d54503ad3d2143bc731762f4674d699a13d2d43689e9253348d05b89249424a55ca3b3a3ccba99a21438cad0b715a5e8aa4a8a383ccaf19e8b95709f9fa6391f56dd7)
(br 265
(k 8 16 0x50cef86793d55ca38d696d2b65147ea9e35a8f87b8ef19e36c3cccb94324a758b55bc5bc184b79d638c67b020cf22e354f313f38c6d91f13d3bc3cc7e9d64285bcdb0ef3cc47ca31c61433dcd519e28e14d6d07790a3f53d0ef27e2daa7a4a1473bd7533419a44d4f14316e53c679753dc8b91f2ec3bca78778eb28ea28ab9472f647d9d077a7a4a8316a791f3be2982cd2527a5d4951652eab895b33432c5b91b0ef13d4c48da7e1de5d4678fd3dc3f51f22e35a514b698553c46cb594f7b4bb038c528eb2dabb9de2ae514ad99e65c33d1713d0bd5d46799551c1b6c18f747d930d51b646c2622dc6195314a778cf2ec51c678f33ac19aa19133067b8388851255c4ad860cb89fa5b492b0a15b28ab684d19d2b69e9a208d4f45692a5883dc7591b5ec674ab95b5b603046c63b3a65d4329e2d6a29312f211b664d6a7a1d633d251f4495335bdd7)
(k 9 16 0xa395713b6cc3f55b057a8e67ca7a8a28e55d710f31de17a3f4a2a9e39831c7e8f7354778cf1b614315e7e8679e6494eb0b722e5aade05bdad33ea39835b41ee7eaca19f2ded695b17a2553d604146679170b73545eca796d28e4fc28cb738c6d91f13d3bc3ccba91b3ac850799573bc5189f96f23e53cfd1c61433dcd50a38fe56c5eada14721451cfd4f427a4fd5718b2daa7a4a1532ae65cef33e3dd7533454c3bc67a2e1fa17150cac8cb5bcf70a196b19e42d651854948b945077aa6b6a9e16e46d1f2ec17a2bceb22e2cc514a39ad2da67867a3e15728c8f85b91f4fc9984fa3608d3ccaf1933bc55c33d470ce95b12aab9476dceb2142aea78b71b63bc759931cc51c7984a8568ef16e3f47d0399fa58892a66638568778da7b41de5c4f30d1495450f30e63dc9e8ef3f4af0a50f335467851ccf23e7590a35a5b44949e8fd10a1cceb2d56f03548d861515652b6046a8a929c533a56cbaada0eb5147d15933e19e42cb59834fc7b9172b69e850cb68aa5d45a97a16f50ca295b29e47cfd2ec4f4bb94f1ad4c40d8aca5ad992266555713d1664fd5928ece833a5b8fd3bcbd077a863f453d250fd5d5710b70f72166a8ce8f31669283bd2510a9e97525447d5b335d7)
)
)
)
(k 7 13 0x1a2254146798af1b658c51ceb33c4cd1723e196778678ef2261fa46c9993d45c33d6711b47c5d4b594f18b2ea7b4b3a867b97616d31c2dc7b9971975fc3cc9d95350c53d253ac216639171762267b9aa1ee27e45c619fa1d62bcf31966dade0ce95751c54d435b43f56510b2d60db6b4fd4f581)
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
(k 9 22 0x35e9e89e9ca2bd2f15712e2846294304991e152658c50d65b8d98a52765f51f13e0930864794323e6389e8b923ea3814adb93d27656418914a4795916e9e9535bcbd98110a0972deb19535d41795dc63ac69fa5e09eac630cc092e2a65cd6f1752e242aae39a234c68ee8c338a70c4994f5b4ac85b9595d46942c6478b75b4102509a91532dd8b12f1262ddaf4f447cbc8bd27aada7267810e4089718e2c654d392ea0c32a6cc97155c8f09713e2f49918a0979425e9132dc2620c288abe8188712dc5e98e97831d6d4fc538cf13935e4c4a1902659da7591704f9852b63ad6d0fd27a3b42b2ad96946d47147169036ad2b68bbaca4c49ea862864f4c08638ad3024f569262ab8564ed16d2c4898d2a7a65854851d7510a8d8be95a66a2e05ba0138ab698e9f81c135e9e95928e4b98155c1da27e66436ada6bcb2a7a56cbaa7244ccf38c50c58cc296735e9795b27e2a650c50cada5e4e44f4528b12ce9f98e0fd2c4558a51965d91f0b48bb2acc505295e4cc2869793315a4e4c723e6181af4f49c91f29e4b8c758cb789d96f272ab93f33c5644298119a5c42d259cfd19615e604b115a139564c795b2e25accf4fc58d4f0b4aae8b9c608123c139294b495656c9f89f8bb33ccb3450b)
)
)
)
)
)
)
)
),
(br 162
(br 118
(br 109
(br 161
(k 6 12 0x1930dd5649fae62ac5c430a9e54c2e255cac95337c5b429e6aae26b49786e97354cac98e0d52b2ab9531d661cb3091142304cb3c422eb88788dd2f2ab9732ea1a16b455c8b8ab5c45c4dd5654b)
(br 105
(k 8 14 0xa98e51aa314394628b68c5354b30be941314cf16e3ac54c6190f30e354b998215218aa98ee94730c2b243ccd93e35270c8797354c11e508dd30cc118b2e65f4a78c32dc214368dd0ea3ca5b42ccdd2643c83c98a18a489aaab855cbc95214f2a42a62d9ba1b31d6764a92cc6290a0b32a42445998a3ad7514f1422cc638638b98e653d530a927c991860dd18e4c89134a6a853cd295730e52ccd9472841dca38ca1522ac5b94b374c146c2ba4886f82cc6eace2e6574a796e31d4118f08f66c9f08930ca90e08dd2a44f9ad2642ba5b472932244d51792b25745497530539)
(k 9 18 0xa095217f504ab98a0c56dca396f0629beb38eb0778cf1665487786f99e2947598aa5aea09f1752f26148b87d3bc6d1531143ca614095741bd63cbaaf2694ae9852a4c10593324c837cd518e17f28eae8e2ada53d1b1712b6d88608b30a0aba5c51b1aaa597d06393f46c60ae61a146c518c730a5bc2a54b2b6ba8ad8cf2362b6a5a7255856c63a726ac31c979d65d49f85cd2f1aa6942ce4e57930a5f4e152cbf11b16e0b32a4236a09b13145f90a2da2da56d5332e1ec4f93214b29e8d8315670dcace438b728421cb38ca608236b396d1d656cc51de1de564b70b73057517d2ea05c95231c62ab60a959ccf1d63056d0df10a2444e8c318a708ef0c119e5ba721d646c6f9592e232668c9f0df272272758c130c1523846299e30c598c154d570a31be2fcc2865c9d1462e4b31821852e2528418c708f5fcaba7e132598c1314d543c2e25cc879822ba9c85085289928c1cc498a11462643e982272264ae98e628b395d272272be97106287597e31d390c72e25cc5f84fa1e60ada2362ba5f49f25ed2854ca0a3627c33c3fa5ecb9520872641421894618628c9d12f2da19e429b10ab4e4d29521520b3ae2f69b930a56573304b705b8c514a9c85f8c52b227485196709ba18e28c598bf0a993628eab9392ea608dd0a090a2645b4c70a590f2e6a98cd9731ec54c9f30437cbf34a30a5d52f2a4f1)
)
)
(br 135
(k 9 20 0x3f4c8b0e69caca760b359cab863c615531662ad4b15d2aecb9a50d504b28d673141668d9390f11aa0c8b269c953182354ab946b38518c55d56d06f89f564b39c267819760d632a655c54d7528c08928cb31162a4ab9532ba6789c80d533c312ee1dca365c7089f564b70b69671c29c8ba9be0cd96313667966ab8a79633f4bf0dd17e1a730eb68e11fa438b196e17f564b1a7655ca9852d1b2722a46f8bf1aa0d51821db5dc51a72b39750a32fd6d34a1632765195929655d971391392a42aea5a360548a159c8737ce133cc30a306e90e28cc315656c192374b7156a98b39590c89465655333c5f98e15d4e4ba957066cad064aa68dace0ab99eb3a723f433c9caea3c8ad859d1b3261863f424a725d4abaee32255c6095d1be64cba86a9733f55328c4e42b2ab9750acaae5d49c96e2ea2ce5e454a723f4c35dc16e9c8df1fa26d8f2fc3264e45f9636445ccadab267d3b34c2b658c2b2ab8aca9656d9b33c644608b69975d42cd595dc46cba94b139574acb062e656cc897f182564b1a7675854c649a63845685dc618bb9a630428269cc737d5305d4b6aee698df55c9f9462b256c8727652cef)
(br 119
(k 8 19 0x1532ee3843055946c6180c199130e68d5b51cab9866f815a3152f28c8d8ab33c7288d8619432a66f88d88728639e618a70368a928cab8ab0ab9468d99e5098218633cae851855aa6574ada2e2ba5f55732c55c28cbea5e64454c978a332c538529be27c28cc19532ac971970f646c978c31972ba5fca988b92f25c3d9572b64c4cb1c233cc952cc68658ae95a50c9c99109c9862b637d7d06795a3049cab26945f5870a1644a31591ac1752ba608cf2ae8b88d97517555c2ad310645792e65d55733d5305c5792e6745570c15d5470bc95b262305571be4e4a1986a59a615316e8d8ad88564430ca98ada3623665a964e45fc7256d19637ca5aea4bd41)
(br 127
(k 8 19 0xb395b2c6366a58b71019d71960bf18631d8702a45a98ad88ad5f48056d58c2da2dabe98eb387596f564dd00c43688158cdd2b218a5bcac9d618a659973c417b30e64ceb7141755ecb68e118632cc759d4105f4549ba1467297e30c708cb52d2f0c71860eb18e7a42c6dc99f6656d2de18e30d672b25757d05f8cb18e7596f064cdd17e63ace0bf31c75aba56d410c70cf1ca4d88d3c428cb38cb0cb38461a969c84e4df8c3644b985f4574c38c530cb99bab380f68ad614bfafa30a6856d0c76456328e0b6b0e66cc998e32d671672dab99ba978bd8b71c2ac864c628cf2e2a795b504ba8074cf1ca27c708cb2cea5a362b21772cc658e53c4564dd1735b446d9b12f53c6b4608db8a322e658c352d43)
(br 139
(k 9 19 0x28c0a92a623452cd505d272439e25198a2e460858ca9982286598a32ac0ba644a58ab25c2ad31182648a58c91aa25e598c53741521b4734e09435c4684a99ad272ac95d0972f2ba9853045c4629853745d4bb89f02a49728e59931156285910a9ac62a6166469820fd1365c4d56144fa9612e0b55dd391675d4ab8df5f4a30fd29650c54c58cae85e55754c58d430fd6154b0a59b92fa61d6359cbb86fab2598be96a358629572ea4e454c538c5374449311e4d30519592ea6987b25e5b852c970fd1362355b17d4c43547044695b58c6cc60ce0ada788732cc6489c88d2ac0735b4629666e8264d510223414f66cca8bb8ee4f862d4b2346a8bb8beaba394691951ca35498936139296568df3855705993118c4c43c4c124c4d94635a27cb734cbf12f09704b10ec394614a12cc19630d528cbf0bf152648374d533654cab0368911922a5912fa09f55c55d4f2c65f95934cc704594325e28c2ce5c4c8b3e6cd531ca2cd4b0518cface5d41265689916a5faee0974e4b789f09c8972b44c8b52fd9b17513e2a66e84989f30459a96699961e214218a598a99a52f6a594632c2f6a595614b28c559920b68d6598cb3741521b362cb88c5af6a5aae1712eeabb361532e24e54b146c982fc25854db332e4d85f2c6a585486aa96c8aea09f39615acd89c9915dd57058d7713e9c946139336a5b265d42ae9c9932dc3364697537d7d34ccf)
(br 105
(k 8 15 0xba9592ba65c15abaace2ea59cac9711165ed5733c2a6234a915a2ad47141058c5f29e64c630a5bc655ce5a8e678ab14b1752aead8aba62374c303f5672b69c99f2b264ca1a760cf2ea2ad4b2865055328c5d45d4c98ac8b69592b6baa8e17b1362ccacb365b55733c5046a96e1912b22b63057551cc31ac14b55c6e9865d4c78b38dd1822b25e55b4ecbf062ca3644608a0aea5644e423cbf0a9142324a319b304cf29617e564ba94b34ec7832e4fa965d46185f8c517527cfd1db34a574aca36a38be9ad2b22b2a18fd4eceb)
(br 141
(k 7 15 0x4e54130c4f8cf06eb260b68c55f4c898e5dd6328e13261d572f29797309718eac9751471960b3939316645635f43267157d306b694729e54d2f0ab0c33364392f1470cd9862ba59c41a8e5648725e5d4c50a3ab654cac861ace7094352c1b321c30c59aba54cba97152c3ad2f504df)
(k 9 21 0xbf30c9d8c73f4a1869ccb9873f465c70a7250c5bc2fc4bab212eb1a5e2f61962b258d2f5f4b885653963ccf0cf1863142ae5ccad97d324709fa0b35652f51d4b13916d3045f46384b9870628a95f4c758ca185b57d5bc15230c62afaab9590acade58d4b4bc5f4c88aca5e50d3b055d6d2b297a8e6e866d472ee2ba205391392ae5dc409962b25ed3b05488b2f6b18314a955c615594bc2b297a867882dac1aba53ca5861c63993306b6a5e5d541060c63946978628732869d8332354c28815b52f2cc558b688118a61864c59a8e4e4558bf99e05ede3306b69632ae5486d0154a9724810bd8b6a72645630be3229d966166ac85496d18a6c49c9d6166314cb4bc5fc27655c3997e5999366c5fc569b118a4e4c35f418a2fcd68d528c314b31912f25d42c64e4ba9591ba43b2e3865d4c393917e4b8b89750369575e4ac975322ad8c11ad2e255cc89794c46ea8e618354a319630c5d46b4c30c3166cd8ba8d6946c794228e69ccd957324cf030d915f43f4a3af25bc5ec30a70d7b186314b3564a786c4c9b0a35abeac69781632ba19262afe5192f65c13128cc318a324fd02e942708c28c295d2e2629baa982b2575bd2621325ed5b51cc3832ca39fa5ec6a9535d456c67a7255897a86a58468d516610ecd85fd830bf1d92346a8a928c33cb30d52ad4716717e2ce51d7b32650d3b16310231c2f6b19523fa5d4b383955730a59cc3ac632252ccbab21022a5a528c31c6142b4e5314cb15950d2f06482cca91923556d286519af06298565c55a96a99e20508a9314d093909c98a1b4ed92e61c419861a556c5b8cf29e4ec51c5ed672762f6ad8ad95661d7f16d54ca30d515d65c2cca99c25ec9ca960ad95d16eb6b065f82dcc895b2ce518574b394660ca9a9661d9305ecc79462cc32e67986b38b6aa6ba85b5932f632c9d9b316f0be5985b4628e161cc30c99460396e198728dc51aac9985366b6a9e52d2f504df)
)
)
)
)
)
)
)
(br 126
(br 117
(br 112
(k 7 16 0xbf0df2de5b45f9e514e31d8302ecb7992b4864cbb53c06e965124812ed6318737c1876d45099b374c70b31ba6182ec63ac65bc459771ba5f9570d698513e5d8df0c91be11cc30a12ae5fa961651862fd4b2da53cfb4bc0e560cc9ad256cb98d32ae17e5f437c69ab65cc6dc5f8e51a63256952d470528ee58c4a8b12fa16513e5d8b11a6254f728e56d3b)
(br 88
(k 7 16 0x574e55f43944aa8e32c5bcbb85ec508ef2044d82edb518a64cc8ae208558d852de9785fdb533a614c885c4c29765bcf74ec26c408c32e2a385fd472de2fcce93b1eeae85958318a2fcab861c6f31e5dc20c50caf3dd3b18351d7332420425e6289f3c61b533a614b4a5e27c97081152ab8204b89663bcf70c317e27d4732413a1257d39465a960bc963102be8c90a32e25a4e495d2f23254730c28e64a7627cd3)
(k 9 19 0x1ad028cbc8f66f89f52cbb88d8a32ee6cc69cabae65f818860c5f09217125c24afae9877450aca16528c2ca5192ebeb721a95b4fe827c5d8be595710bb16611431c5d8b37a4249715f437c59b364086d4beac65bd851871ee3065e425c62c9f09724d8734e3c6314870b88812ccf75942fc314ce966b78599a317eab9850f097e24c5c480c3e9667bac6a58ce89b01a87d0ea315b50c8bb6ce8a119915e0f6a196314629646c2a9660936dc6298b7a5d306290e2949b164235b904115e2845983d84a2142e8214350fa1d41762cc850ba1663a89d5b41d5d939a0352143e89d675ad2047f40ccdf9ba6b4de8a194f18a18750cb1b7e28658c8b6d41de2cc4084696f0c5f17357119329e05531cbeac6c2ad230e1712ccf71771eea785983dacab78b694f17e27cd989351cfb4bc61cb195b0812ba43823c8d0f627c9728e173664b88ce8d3ae6ae9633dc2eec88f68a95fc2047b8b358d2f4ec1baa39432de58cad861c4fb0628e32237d873742b65dca19473749709728e19125cc95cc1de27d5d272594c89633eca30c89735f460d5d3525a42ee6e96956cb18be8a155c374ae96916937caba8e5f86e86e93e1cc0792e26eade17732e4b9af50d6506e8a131cbbac60c5106c59972c661cb7aae30e1395dcb796330eab9651635a4bf03956f12e21d653ed2f051cfb394608cb5d451cb1851b2228eba8c119269839668cd992e366314f68e510221d8759421cbeac6191594d09792deab817ec8ac625cabae21962745482a4df61c61c274df3c6314e496f25c0962956f13a724a760c61c7d4d3b2ecd8b49ed2e26e4ab8ad9710a717eaeb4e2d25e4ba9732b634e698e61795fcc19871835a46995727d4752cc3)
)
)
(br 119
(k 8 15 0xab987306372a383d93143c4bc8310f234558a996f18f2f6378a585da5e322735690da16f2d265d53276c294a14b54c59443d532ac4192e14b30d5b27e648cf96f32252c1775d4c511a98831655c3999752d4730454cc894b02d2b6985644a589b54c50ccba764b84588d17625c30ca3a966082a652d4325c559ee649a615b30c19352c58aa616954cab0a9ad25d8b498616221ca9ab6648ad8a312e6285e4c931e5d4324aeb0a224b28c794706447baa652c97324baad25f45a451986698b745c24ca998536651cbb85745ca625945bca58a3a626985bd3143cc316514b2ae5dd0f22e528cb05293143c979172dce5)
(br 123
(br 106
(k 8 25 0x1bab896716f0c2a76d289db0eae9570dd2ba66d532960a2694dc8a99760a53baa9854c5c94f34a1e4970b9ac653ca98fb9065285d91a2a66b4a788d4c4b70e18712c65748d304fb05b9f628c588c129c0c292f2ea989cb58cb72e608d0f25ccb7574ab01e49710a21c4e8e1614ae8a998f2ba5d8498c296e574c137443cb392f52c58c2ea498ab31ea982c6d2aee12eba98f2dc2c65b8932a6574b8a766982ba518ab1365b95e1a52e25bc9c834cb930a26d5d0a31a64b887b1e5b97e4a85384f95d296608b91922fc978af1be368ae9712ce1563ec2fe5d9baa98648bb1364f8498892a63eca589f192978af1be2fc771962ba53cb989b163272574fb1921913749895d0b75cc65aa666c0666ea5e63818cbb0d32ac5285f0c10ceaba5e458d8532412e3744a9a618d8f0cb2943aa962dd17)
(k 9 22 0x16934c5f8a58a98ab05c8de6985c9461026747b5a4734328ad0568b11b454c8b614a50d3a769f9922c63163ae63cbfac62ccc1a5e674b28b38630bb4bc295655f410652b22264578539171963045584097627c5f83c991102352352b88cdb920c20f418b22ca9dd15d7142e8574b79631533225dc5f655852da332b290a31612e2146d06f8851b59f0620710be6a41882e9652fa36bc61662b442b4262d7117d171594235b51572cace9021a8598fb13e31c6f84bc9d13e5d88a10223432c418573162b45990a10218829e97977336be827ca110a2e8b1b2a0df176caaa6c28a59572c65ec2745689714631d9f16d2ce54cca99d615d505c583276df8d096954cbbaba2a88b93b2ba5dc5cc97b0a07123428879142dc95e27e5cc1b56510a5b4306df9532ca5dd5d1f459c979632e6674b482d15a1762a64585d93e2cc22d9f1a511a15367dd50308794bce48ad1535fc16b0a34e5fc1e5917c40a88a5957102cded214a58459be31c3109729638a4c85195e62c58da50b79bd34a19b9a1632769786f55369d851d530abe99d2ca3e25944bd8533ab48b2529926e81664098510a29415627cc90b315627d8515a0e2b822e8411773927942845d14ac287a57713ebe965204dd05948d1652fa6142a8af284dd08315e204a5164bb1221172945693f37c2e61732dcbe956b78b2a7226c167274509ba294bb15343cc71630fb15a37cb7045059cb1a96569b52d259a2e5f863cb6ade6942b44a8e2a862dd690234be8c29652d250902325171560591d44a96e5985b85a442b824085b85bb4ec286d012481614b697d0bf1b4ad12a6e9a670975)
)
(br 111
(br 165
(k 9 20 0xb905cad22cca39a632c2c6ad8a53140b945c408d35f45f53105f8b11962b459afac28659655a45f4698a90e409760d7d1bc2623284c85991a5c8751312d22ccad142d082b62a51712f2e458afa5c430a8bb062ce55d0f1425281bc979315f445c54d3110f2cda717d6cc284cb1854e45a56505d5175f4c19652d243c12f22d85284a531417e2cda714228c28cb28a12941962ba5c58325ee4965204dd0ba97956cb896909134c56cb49423742faad97f2a6262b38be9832feae97105f5a157420571375a751cc305688712e1026e828cbaa2e5286f28e6195622e35aa992f29e1672c65488b8c31172a6156e58c36440622048d6d57108b88758c3d8c896734e619536143ca32cc32a6ae8a9991186b29ba0a38c322c51ca9352b896509728e153374d4851a2e2b4a39795c5931711b425e5fd630d397d31e66d1759c32632d172fe69cc899754d852945f4102d08c56b454cc79ad1dc54d5d0d314630c54ccb191051b265f58533a528dd45c53863ca999b0f6c98c32feb38c18d30baa3ad21a730a0cb32261afa2c6c7a2e0b128c6985f5a930d4756cc90c9040859152324cb1632fc2c4d345c558528bf4bca389798602857d192594c32c68b82fe61dc11ca618619a6a3ab6058b9a6845f8cb45c5582051730cb33842ce34e644a50d364d8511a11a1dc60d8556c14a5d8d30d4956369ba0bf45c29c5fa5e05fa1e52986234a39ca17e58c23452a2e2ac618dd2ccd5)
(br 135
(k 8 19 0x6396f0a51722c4b305c946648e106389b58c418639aa2ec55cb715709b196398bb062a6256cd32c410388160c870eec39b731e1a762cc39b704090e63d930630ee69ace2dc31c6a8b732e30e65cb398f04eb2e5bb26b1808716ec19ba68ce593169d4f28c2dcad8d514a29e29ead89b28cb1812d6734cbf42c58c594b1a1616331cc786736e25d5b2ac0b72fad096960cb29751a70a317e4b8d986cdc32de5a58321d670b398e65c31c358bf10e59d7558cab9860c8a16354216528b7166324b131c67c2dcb10c32cc6eb4e55c192374408a921c34e4398e1f64b8d31660649ba5a48730d6714f0c9bae1863257f29e638638c9a1632437464986b386445b9ba2cda728d53058b222cc53867cb197f322518d51864389718538e097166bf94636ec884090e5b8b295d69d3b)
(br 125
(k 8 18 0x13b0c59d738ec996312eb394619d20c4fc6856731c28ca997204cb0ab38a9314a516530669c58c5a462aa6438995d412e37459cb294a62a5e29e58c5b93f1a618cbf15616316954cdd28e19359ca78858df96559c42d6315e21cdd1562c62ceb2a7651ca304e8da9460b39b95b4b28e20f4a90b29712de4ed931dcdd05d991375531472ce45a5e2a651c5c45494728c2f6b38a728e28e54a5e528b197e035b222aca317e51d3f3242e45945117e07a5b88d0648b28c92645594728c265751670e65f98e16e2c64bc9d94613c2944c97e599aa04bd85294c91a61a65f8979664fce1)
(br 110
(k 9 16 0xd0947354b28b894a3423e2b89b93242fc264d5053ca31672ec55ae21676755d30a594c91042ec418204a317625e0ae51b0a6484099518e60c5f95b2ac31c31c519926a86aada5945d1930bf2cc558d30a30e514664cb3976314698bf1631b32c6b3828c8318a31d2f17e528638bf05f8c758c9da5e55a162162acca814a85b062e259d2f2ca518594a364c1575ec4bd4f59c31824aca32d633243ca67421c518e630a675392ca4c8979852846cc70d6f02fb862ed9f09d0da1dc5284e5a7264bf1831bd2deab99f1769787ac859d359cb896d28dc930d7d0bf1ca2ca638d30294b32645c4c73541462fd0b17631c438638972b6558ad9654ec14a234508af2ec55a2e6485f87f10607731cc90de14a5b4b2942618508a909d05f2a4728448a12950b15b2c65589919315b2f659ca312f58cc90578a32ca0af0ecd38a312c5b9323062dc31cc92741ca5194a14650986beb220c71961a425e60c812dca11872ce34c8d0891025284598a2a621654c418ab0712e22b45298e204a304514a07650c5946f1061061f50b146614814bcc90c917d052ac664cbb00deeb8ab58ca99765b85ecab1432a65d9922cd2f45c5942946143699212828c97985142649a118514252b22618528ad0c898616330c638a34bcc92fd69)
(k 9 17 0xb34bc55828e60ce52c43166bcb90b961c32a58ade51d2f14261860c978b72c4b28a53141861868ba5e29463a1614a1562945b95a30ca39c222e14722cad87316728e7098628d9d0a39864ecb180da4ede328cb196f0d68cb28cb2a7ec18e999b0a39651965eca360d930594a3116c194f27e295430c7ab651cbd993286ce82a663dad33a2c8284e9b5a29ccf8da39a28cc997f5c458c6b59332ac2b222c678c658c333608d0f62c4c394632c29462c9733685b2618a2b452993216ceace3d631c538bda8e6bccd8a98b296742c64cb384d8b92041d4c728c644b28c530c971e90a31863164d8a764431d06b9a0de60c5186285d1424b8c88a130c56b0a52a5e070a8e5bcc317b28e5bc458295b50d6b18be9712ca51cb787730d2f2fcc90618b7192b394f1472a653c3428b98f16e3959108b947322588b722445c2c5930c951c3787299d1465b815ec9962448c359c31eb39531472ce64d1719130e618ab16ebaad232264cbe8be8cf98751c4c8ab1aaba84095307712e61861a8eb3ab61b92c442834e1bcb128e3698a3946aa6217d2ce264629752c46a966061d755a49895730c6a98f19f2c685830c5b8e1172b49572c68b8b32fcd3)
)
)
)
)
(br 114
(br 139
(k 6 13 0x2c4c88c32fa2dc970ce85e54706d2eac7b2619ca196218f64cb70bf052053b261bd8f12619ca19622e4895a41396ecb29912c6ab943061afa644b737422438a2dc57962384ce9755a42869782dcad132698cb3750b)
(br 133
(k 9 20 0x16f29e594aea1e58c1721674bca7294498b72ec5bc5bc5bace2d2ae823d7558cc302ca53d0f2dc4992e1b45d8b31324fcc5054da70c29792d259db52fa30a5d4bc95a5cd931cc166b789e0ae264166c997d2b65e5751845a45baba0c315c28c6a8c314a4389f96e4b84fca9852acec98beaba2d85bd851852eab18c282db225e4408c896e16e59aa657416733a52b223229faca064d8333a528c568461dc5186b48288b1ace5ccb7afa7d98e0a51527084b88f35419d25c5494a30c329466581cc811260ad2ee5f5670b728c59ca795317555cb11570c51962b57d56c1e9196644b2b265c864cb13156925c2ec5385f4b497231c5396238489058b7632cab825c63962be8518d089959c2e66a89915a255752dcb334c29c264684b497d59cc709715221e20d6732c17d55c5bccb59cc30a90b78a92c6be8ca85dcc7b2655c795cc5f4ca85d11a3156959cb70990d22fa43cd99631b333e58c4394a6388794f1462dccb15d28658c18ed39435bcc360c12630ca79762e62de528b993204cb524b8bb30cc74bcdd)
(k 9 20 0x5b96f5dc9d98605a4b3294b286996e24ca397e274176c88bf2de2dec18e12724ec2fa21c5991b61412e4e4b7b0ac193b1631a643c14ac892ebb8274b194a1912949910225e69cb78815f4dd59ca388796752c342b39312960d098e25c5b99159c97859c9752d850685852ee3c90697730ac8aeaa984b94b05cace51c51c43d5352c7300c4ce85c936d09c52959114b17670ad21312ee59cbe8664ad375a73a660c2cc6ea72ae858cb794a2345c88109a31467462ad225e6e42688118a6eaca619f604b95d08114a5bc294bf60d6705496f59d632ae0de0ae538bf52c172b38a728cc32766582cc9d8c35bcae84c4bc9652e45b8e1024c9714a61859ca51260929797e18530cc717508db065dc5d4b7aa630aa79632cac885e58b2ea097614bbbaeb996e3c81e5852ca7143e85216729605998e2eca554c294294bf4bc54cb185bcb19530c23c8db93a245852dcb2b226645115351c39a674b996637674cf598b1a16757700c225cb7025d91296e693b2944992a3c85291213112e6184b96e48b0a0b725cb794b1850b72cc0d4c294aa9af23fa6a4ceacadc9f61cd2624a87d0d089316e54c52c5ba8e7daf216f5dc70953122c896523412e23c598f22dcc793b32cd5)
)
)
(br 186
(k 0 0 0x0)
(br 125
(k 9 22 0x2cc518ab29d2f2a6073062594b189528c29640828d8329d0f10f1fc3b820cb29025d8b31821a5294a384a9d31e55948109511a3044c9664b81a117f5a5c351cb28b496754c25cc39a760d4b0972ce60c608bb5bc0972eeb399129651a1e4f82946484f10e3064f8a323614a28c8d92ab385c52f146b295e618c989f11b2fe15d46cb1b060a532a5cd83254c30c351c5582ca294b193930d8328cc70af18664c2bc439dd186b48b1afa2ee2ee2f84295e30658c9c89f30ca305194a264085654beb0a66454854b7264b2211a59c529630996449c92a0931462a459a362bc54c57ade34a6f4b79869796e2c60ce5f451851976146648b797d2e658cb7186b3831d6714e18e648ab186cf8b78cf9632ba59c598b197b33e5189f31c28c639a90d2608ab0cf98e648d38a32c661b06052b0e32627c3246189f61d6717313e70d6f2eca7a5e8585792f1661630e6bb93f11b2cc1c3366594b3192978ab2bc4997e0b727452c17d59d6f2bcb3052d0f21ca38a716e03252f16eb7ace579ba618858a713e2dc57815e59ace192b994f0b754d2f04198b204c315313e5f54b0a52c611a2944f96624cbf2ece102f9693225f4684858b72c66194759ccf8b39692a6a585985996e51c5bc429392f24a8858c328e5f8a38b352ce11926986988d9664fc52852976046c932cc5292e3045185389312e0a99926293e5d86449f34c21e25c1a6b39632cd852ca0ae27c4bae21852e659ca3574b70d319f54cb196704c94ac88b3953087aa658c30c438c159cb709f0b708a4b8b31765286097324c54c498dac2825cc28b88f216e684c160ca5aba4a844862ace3042cec194f043932a996529454c5b90b32459cb18a79732c6324aeb06518ce95d51cc7374d5)
(k 9 21 0x12e274d384b94613e2cd7759c29d4b0970561c44188b2fcc316e2ca01f96e548452c42c4ab18618655c9f102152638b4ace52ce10c32ca58c69cc98932844d84e8b29a1336979921652ce58ca52fc2865297116e326ae9630644cfa1ea993f0cf8c943d5b19f32e614b8ac62acbd8c18aeb3e30ca196361c25d7d28c2844e8950be965204c316f2ae64c598398a31666289929414a519b317318328cc32c664830d732dd6716f2f62e62de2ecc359c1850fa5096761c5a4ca9715ccbeac60c914ac9859b0e0e6b99631b72de61aae9784999f2c62c65197e6e830c548418d595258a1e0c32a46397e21c14e27d0f1b316654c9709f64c6d452ad20cea1e4b8a702b94a2044f98e518724813221742ae4b991336b390e0a790658ca92d21466397e6e9968585f81dc990f61f42a6879261832a6c294a13f28cb737409f614791632ce2dc28cb393e6e83c96665817158cb2a5e0b730d671632fcdd5cca59aa0ab99325c5f8b48b700fa50b0e5f5630be99f64c6196355d2f17e639ba0be6aa2e3262fc27c1b4409422b418e27c6d08b8dab78bb2c415ab49a5254890bf52c4e42dcb116916245c951b52e65f8b488d0c92fa4f8bf52c8d9661aa30ca385dcbd9532ca5c4b71a7326c782b55d12e4e45f8991bb2c60e2858569632dcc31c2be82165dcb764c61ad20b2abaab99361c8d83550b2fa16f42c8d97730d0f59c22430c6a8af09c9865f9322ce7084a942c88498b7156085ace46d5d2c6694c893930c30cb395e5184a8bf2ca18b2fa645571a150cb19862ac63cb29853554b374d3)
)
)
)
)
)
)
)
(br 114
(br 186
(k 9 23 0x39a6a8db1722a4793223365cc778bb97358cab8859772f6b39e21aa1aa7d96a1b65dcc88d99af095172bc9b12ee6450b0cb3bd0f1930c89963556f2ee54cbda8239a7d4684a505a5793e22f698b2a054cb492ec2a825e456cb3953286344f1295bd0fb25e3c4c19476746846e45f94a26437259d933b652c25eb39cd3ec390791432f62fca51a2112655bd38a6b4408b15a437aca8991947d4ca8d537a56c0e9691325a8de86d4390b49312044cb5a6556731aa0bf20d78690f22d4cf2ee5a5ad38a1535042ce60cbb96f17e52cbda82528504529aa3fcf117b5a41b9175411e21b9174bdad217b5a4dc8d217359cd56b585033e093ea878216dca1e5a8fb0a99aa51c7f9e25a5790ff1672ae5b8504788fb51cd3051cd35047d8f13aad6865cbda82194694c45e459c1de8794b6f4d99436e4f89d57b403ca163bd0f1f6195b905ddb1354f107d5b9332c2a820915046963434c7d90f1de5bcab9430ff18f43c5f82c47934ca1ad2052a1663c979aa3fcf1674711691e20d22621f15a5bd734ec8588678ff5a478b3aca8990ff0a08b525cb496e0d31b952c9c8f21945a99e33a4c8ba628296dc8fb2823c5c52a4ad0b99a33acd79b30df6c4bd8b29ad6e40d4148c51a91e4315a134615b3925bcd317ed8b3a1941943626182d4878d328c1b62e93937cb113912f2726d8c32e44898ae699105ec66d971573bcf10a92d43526c4cb9410d262a1e6785a4d0b3a644e6828c5999e548b3a823ec488b91a93225a8c507124c7dc5a96e5cd0b0c516a2c65a4b70b9a5e52c789a233c59c548d14e4ff046ccfa1e628a51521672b6549e26d8fa0f156c2ee6dcb18cdab6d89416ccb48b4b2e3720878ff1e56717b56c859691e2d09990d31e20f155c3c5732ced99696c59d2b57d)
(br 161
(k 6 12 0x69aae54cb189d0714b714a36cc89ba0f13fc528b71ba5699d5a454ca79636342dc25ece85b8619fe2010bace94a14a6dad266c30c6d86db32a582e9172163fc2948d644dd01a6264a9644dd63565)
(br 151
(k 9 21 0x2a5912726740f2655b9332194314f12b44c44c8764a5081272385ad03796e6a95a35af69dd5042dc67813228cc7186c38c98c337c39eb99b934263cc1ade8583265bc99654fa98a1bd6cc658c70c73fc6cccf3ba18337d175ecdd59ca582ecfb0c75cc52d6f54c0a509d97736285986c38b7031c9915a8597b31eb99ba1baa5ac619318685885ae60db1867d8bf33a0df2ae5b8cb1b61863fc6d9bd31455c30cd499d61d0b19d0a33fc4c9bd22ebd9ba061b6665d8718b46c3c4ce8ff27245d7b614097336ab837db35ecdd16a2fc7897333c5ed7759c64cbd97317e18642cb983fd831a75cd7b59d6f17352c0df30ec1acea7845c679ba0a51d631cff22ebd83fd7b19645cf109c88d2c4658a914a2b4196382678ff2a44e8295a12b4dd0ad1ba0c4b542d6317318e32cef5f416e644791b60a516e6a8df1913446291a2163fc678fb1aa17b1be6a91aa0842c678fa3666a4c50d11322942166ccb7aee618db3ed7d0734d53ec7357d2d42627d862afa5f8d99731bd6a4cc9911910c89d65fb3aa58678ff0db9db27264d1b2e60df30c658db326b79572dc4e4175b10db16a45c36ccf26428c63cdb1fe5498a072d93186b3b3a362be868d7d734dc852b5238a53d4102fa6592e54b22326326b18a91932ed7342c3166d42ed7342c9c8638a31af2626f99e0af2dc688c53fd7b375650859ba2740693aa628713ec384b517e1670e26150b5f410b2dc788ba3444e819e2e8f2629bad882cc528709862dc858db0a3b2a5f4c52743e8708db17407f8db1e44094a2545cc9d2dc2341a85d31459cb9a166e8678e116e296b98a39865f8644bdace5ccf167417e7f8cf0fb17e31c6f86f98632c6796e0518fb176bd8c33fc658df19e62830a5ccb32fc2ccd10bd9f65d852cfb30c658cf0bf0b337a5d9fe1950bf2cdc307fade52c67ae664d9d0b30b330c6791a1662dc5d8c319e5a9c20a51867d831cff3c4ef2b569)
(br 171
(k 9 19 0xad17e6fd4b1e213a67433a6f89d17e4e4132628d3374c31730eb058ace6f8136589be4e4db34c59c6db2e1bd59d7b0d31665cccf846d9d6442e6878d336ce10df0674df145672e621e34c9c8dd36cc366c0a31b6f18b32c461832230c679a66fab65cc758bc8df1e2778df99b5ed47059db33963225b9a656c528e10628cf6cc132b396313919137cb79ba698ef3ba61861836c67ace6986f5675ed9b45c2e667834c78b3a1ba2b6ce946051b3a69a72c88196548b50b513a5b8c33743e8ad828cdf2ded0828cdf2de6e8f10d336e5bcec8d89ba3495a675670f10ba5cc6982dc628ba6e93936d0b5f417d3c4b79a630c5a84684c8d32de4e478afa63434cbd9bac880b7366be9a65ed912fd77065c778de28d4b1912cec6aa610b132be8bb9792e60d2beb3e034af269d531bf2a65eda10c340271418afaa58bc8994024e418aceae845c314cea165e57d05bc6d0c532e42cdd17ebe9b62ce7340db6cccbafa6e8d564442c374db0cd90b37a674dd2b6be95309910b1b63e8cb86f8b742c6d9ba35470b22878322cc97b5f41c20da698bf5f46e9b60b51935f57b1de8b95352d65)
(br 141
(k 9 19 0xce93a2344c92e37c37417487a96678678eb2c4146504c316333e679fe38669c528dd2e63fc29e7f8cf28c43c468cf1fe5886382a44697d3ecb498614a6a8cb0fb37d672dc2e62caae93217462ca7a1e37c34632c99172548d536c52ccb96705f4931d651c971be0a959cff0b2a96d98ad9472fcc313915a65c4c54b1472d26f875a1e588185262cb94730d831691fe32c6face5b82a64b8a728e1867fa962ca58cbf33c167654dd2fa0991525f5b1594b495d0684b38d254cb29baec82d24e8910ba2a59715d2c59d2720b1594bf36cc515317e43c59c0dd37d7d0df5a456d791d6a381c4c892e29cd9aee6185cd671530df51cc32dc15b5f4c68dd64443cbf15d2f25a430ca98bcad2a3a9667837c4c9621311d6504b48baae8314a30691661cc619326e9b6698cb9772ce51c28e5f90f5a40ce9366f8712725889c96a18e2ee505851a252865cbb856d4b32ea386199716634d676743291abe82545a91ac68a38c321e1412d27f8cf0b4acea397e0bc97d51c679be3fcb106face1a6ad98f05dace26ca39fe1be67a961f63fc8785b8ff2542dc2dd0f1fe58b2e16e16eb3833d4b16259d4773c17e2c4a5ac62faadb665686f8cb0c536c2fab39f621e51c7fa9614b5a4ada822342962696a4e9c205f89d3ec6996e0fb2ce1ba5a8a32822c4c70b1b6e314714ce983162ae86e9652b6505392fcff059ca396e7d9aa0d36446e87f9472ba5f99ebd852d530644be962698439b752ccf14b3fcef)
(k 9 21 0x8796360cfb19e2c41762dcfb282709170a099143cdb2f6262306708a31de3065bd970b39860c56c4db194165322a0b2e3bc970ad1aa0b130cb38d51c28791a19743c77a965ec31c296574519635ec6cc4695d314cf0a32766a8db1de788708b197b28c3854b0b296f2a6575971aa0ba709b67d85197b06316618f28d7b186a5917374df05b95a2f66e9770698bf1a46dafa03c8d35041e4a50708df0baa08b76b4314f12b4ce82dd410a92943fd871867d4dd06d8d9b3e6f8c716e386b788b8db19e698598cf3840ff60c698e119e15a59b42bd9775f4374bd8d30d599f65c33ccfaf6beb22b380d35047f834d171863fdad2b4ee99d0a51fe30cdd0cf1662e43ed970d99ab33c6d9a60cbb0a678a53840e228c5999e3fd7b5f56752c0d35f4bdb0a33cbb9935cc3c44e9770e113aa587db221f63c4614d335264434c7daf619111a2b4b10c560c658fb1a685afa18617745c2b4ff186be9bab1850452cd31e21fe1e59d2b43fc678a51866eab62ce2b659c7898352c11730ea58f116e1a685ac60b517e708b702c66f99e2ccad34cbbacebe86846d9dd3c4a587d9dd01e4c3336d09775f45ed910678d3234f159d9d5e41bd3265cd4b30659cc51a91fe45cc19672f23e81d6bd8df018a734cf63d4b2fa6991a14a5f42fa618e13acfb0face82b664c9936c34ccf1fe37c5b8254c360c1871beb39863fc6794b65c2dc679735ecdd594332a08684daa823ad830d522e33c5b8ff59c6d813b37cbb99e56c59a82187504bc9b66985bcbba8222e33d7b3865f8618cf16e36c6a4bd98333ab29ba30a2ce1863558550430a5fd411e26d85b8db374759f60d32c46a8b719ed7817e3ed9f654bb9651852eeb388596f60d7301e3314ec881724ee9cd684fe9e507dace36c4e8b138a2fd791a45e4e69ad5957d57539)
)
)
)
)
)
(br 106
(br 123
(k 9 23 0x78ac6262b99769795717e17f54c5f8b18a31568bada1ba3459717f2ae52c2ca58d311822623ed6d4bc5cc9893f1561d4db2764d8b18b795336c505a115e2e6374136c197357443cb9ade097634ae8f69ba5cc6158f18e45d636945bc4ec0ba6e98528c558c71b6b984f96329e5f8c88aeb4a058d85255831a527c6bcd13741ba4a8c71a2608db3ec61428cc1aba5cc575a55053915d0b25dc2bab19531410f20a330a609ba6d91713ebfada1ba254d6860d412e66cd5d0735bcac96767428c9d8c12a61b11f6bf9b66f97b0830fa2b44d82f633a734bb156b29ba54c951852e22542956536c2c6d289316536cd797b192688734569a25a82ee24d8b19736d731735bcb68c1a9e2dea99f62e22625b46eacaa0a5e13f5ccdc85f93932237ca313632cbdaae5b85d8d117e13a2b4a515317e08973cc70c70c627c2e63196512659cd12ec52d9d03192a12413a2b44115e5dafe0852745d9f66e82ac4d9412dd3f2ae7084c4ee92a0b6a623758b27c192608a99ba8b8ae9172dc3ba734b6987574c685b9ba6d8b99dd16e1928baee2ba15d374c78aeb0a4a8374374c163c5bcb745c2ba2824a81adbb264c79ba6d8f182f2468dd63c708bf15d694955dd390db0b75dd9d34c1a131e36c5b89b6141674c49f5dd6d012ac29713c42ad3134c344b714a56aea2da34cd780aec8ae21b6b69ba14a276cdaee2da9f827ee5ae25bcb196d69432a2546396e19931a5b5c32de55cdb16334c3244ec499ba34c639836bc19f2ec6894abb8d989b16a58c5d8f12ae9fae635e2f2bb9571b61ba5dd4f61c3745287552d43)
(br 112
(k 8 18 0x678bf286c794716e3262ec5bcadaae30a59d3909c99315634c6d08a15e15e619a22ce5fc4496d31ccf05695e34c63996878126684ac98e4fc699ba18e87a160831263385b2c61662947309e5bc13e6e9ad52c9f86e859c8d1642d45293e1591264685a8dd2b4d12ec3742ed6d2143443698524451c5b93a2542cc5f8cf1ba0c29ba9d90b4e4d33ec322878fb0558fb674c68d30bb43c8d09d21eb68564bb2b42b6a388b85bada0b31f630c69aceceb0a634cc965504df)
(br 120
(k 9 19 0x1be5693b0978b1aa65d85d8b333a3749d851a5e6f8c38bb1665645d4ae8baa8e7d98e6281463ecc55741c43c95d374cf0ac97b4bca984ecce92f344156a392f5ec3b9be0c51761465987737ccf23419eb39752721662eaa39be19e4e46f9832356d1631565b42b4a316616d322b18685a90ea378c914a4d8988af14a2b459cad9530ad89772cc18a561c2944695d52ca304d9632ba9c9472ccc545c658678df0cb17e06d1575c4389ba33eb68d12ba5d4cf0deada5d4abaa64ecc543c614b68aeab62e230a568cf5d4564c88ad2ba2ba6797555c2e2ba9390b39573752f0c29711734bcce95a55c336c285f21e6e95d5644bcc90c6817628d672de6e86d1735652f2eac294a6385883b8628b128c324ab322694df15e2c654c6795d2ec35230628d672ba56cdf2fccd8b315714a63a2e31a097322b394f4bc9c82b2324ab8e256824c51ace55cdd1a130e5c55d31c12f1263895a374bf2550b0c116632457845cdf14e4fc134c70cc0a32e6a993f5fcba8be1712e656c9c9ad2ea6156d1591532b2ab9a55750b14f2de56429c4a8a555cdd36c1772b21cc9918a2b585059cac977614dd35a2b4bc92a177126b38db1852ceacaba32251cbb85f8d59873225cd931916843225b451b261915b5670be6e8a389f22e30e644cfada7748d16d2b4193374ee9322358d5c46449885650b674c68db25439e352674b167c5f9591792e65eccea9659d5d55c2da64cd684d3aa15915645d9d31a4a9712b57534c2e6a99632b21d4d48bd8ac9c131a4fd791533521d42caea37422ed6ada0193744d8c8ada35a5b4ad5c4df0b194b1773523046e8de177644a58c1325172766981ba5b4971ab2b57132c0d2ae66eae25e4ba82c5530c8aae54d710c76b56d36d43)
(br 101
(k 0 0 0x0)
(br 111
(k 9 18 0x5d90b05298610630cb297611a55a5e0c32da60cb89654bc69851cd355cbf0a5286314a398e25e2c6c78a315630c5c4aea8e294b30379762cca19a206494760ca98c556419251d8328c5f90b05b93b17b30e6e93f28c3266e8c135e4ed630870a53155334416ec191b19e54c7709d96e51cc384684f14617c5646cd5326c5653b4bc13659cd79632764fc8d2fcb31532fe18a42c699921446955d2726d828aea7d85295315a1923750b0dd31434c1125d44cac64eca318f2765f8b12cc32e42c9d2ba3146996d05753114a628bf324db0c91b616f29e5b8ad9b6d2829e63cb728c5585b9a136d973450f0a519228c3746497615b19e518bb34469c9c96614f09259c29467a2e1dca30dd2cd7b064c599f64688b9852626484bc6794615659af64d86e8a3aae324ba833cb19532b22ac8d1ba599a63422b24e8ad3261a22ac618b32b26ea86192564262304c9574a199136d4b06483b94630d67296098b86518bb14a1a528c971ba2ad7f051ace52d391b3296698614deace5bc63c5bada5c5751913ca5d46989b17529411a368cd85f63c5b4ae8cd936314698b6aeaa384d94a4c81b49b13a1c913a4d85f51c5b85694a58851cd08a39535c45bada574b92cc2fc9797513a13a648a50a5057274598ad1625b82c85b8a52445898a638b795b27e18e61d93019258859614188c29a55c56d07d8c95fc2cc638fb4e55d3140878bf274891622456d33a0c40e628c5fa7e2cd5d2dc574989390d0a62ba8aeb1a56cd336d41)
(k 8 16 0x14654c9d05b97531d3116d21659852a9614727664ca34fc608599932824e4ae9a62ca5bcb68132305853141e443cb765c5757b05ba1e31cb195d5b45b48d60c1a66db362b2678b18c11853220c6b196e306b396f1851595745ccb3aca3865956334d3b0db0b19662ac6d87331c5d862858cb796eb28519855745759f0cf985574db1472c6a5b4a10f31c25cc319e2c62ca574a39462c6645590c118621cdb2dc2b258cb79912dccf8cf2359706493f2de66cc3ace67c31c31d0f0c71825b9b6b697b5fc53ca38438c514a3245ccb696e5eca3ace18612e29c58cb38b1af65192a28e2a613a15cb9ace5b98ec185d8cf2ca34cd298352d1b0468c112e33c1a52dcb3ade0a32e65baf64a85b97b2a64f8594ac89f5ecd12ec0592ecc52f60b9aca176b3953254b70bb33c694bd9a28d8678b296f03312eb89593154b4bcdd)
)
)
)
)
)
(br 90
(br 110
(k 9 19 0x24c20c4cac654c12f2a641976a197f2ae11b32c28d3909917f14652c539963441c52722b94a1464f97e548132558fb31c7b8a303da3624c4c8872fc608b78a90b1a5eb49413266587d8a35fc3442fc7d8cb1a2be8b2b4a12628d414e4b705ccc12dc31c9f0979520b1b2a5652f2da4281ccc719650932099764513143dcc896d11b10a28c60aca1d6ac8315711821b455846c658ba2de568851a24084294ab48638b999b264529e2191132658ab52d433fc2a44ecb194b0831662bc6294b4bc18aa985489316d54c598c54bd1b3ec8b88d854ace2365f959296296629fe16e564d333c2dca181d662d43564ab8d32dae28a18a1b164a89796f2965fc52cff2b418a23669afa50c31455cd317150c36c1a1f62544e4ab9a6146254c519550ca10cc92a2ae46cd32e22045bcb72da296a1aca4c8d285c5c550cc2850a725298614a2c65bcff0204568b30ac96f2da58ca1264ff0b7294c702ac528993fcc732c132639a530c214d897d18e6786598712a30c5f4cf28c1961f4558a51c45697605b8936c4294ac90a30e1747895a5d9f697820c6599eaba161a63dc052906344628e25d8731520d10bab98810830ab176b9855dc15b5c52152f0c515642c7f8038906408d12ecf71fe5ba860cf1850c360c979f62ce33d171fe5ba721262545f4a907fa5e2fca59671f617d3ec878d319e5ba7212a2745d83fc878d314b33d8502e942cc8d112a9c8e21c965452840b8a594116c8ada33258ce48cc879392b69654e48546c0dcad256dcd31a5b5c5050cf0902e68d10cc9760832ed432aeac98d038a5ec2b2a0c352c5f81746d1a29c82a44385d2b228452cf7704dc90b55d7d2b4e1)
(k 7 18 0x17529630c332989392e22ea4e458ca311e368d68d6aeab68511322fa4699e1572a4d28990a95b4a19921924e827443c7d86f14b21e0b139acc9e13b26c51b5f53919921419e4e48717e1162e95a3689c88525e2dc5912a7082ca6a5392eabe8d69692fa569a216d11a6789c9864ecd302625c47d17446a5e30a9c8979923725b4cb1a22b4f1)
)
(br 86
(br 92
(k 0 0 0x0)
(br 110
(br 161
(k 8 17 0xb725e598bb976ce9ee30c6990b5cc085715c13aa61c30414225599715cd1c56f41ee07f9ee22e6fb7e18ecdafe12f11a7bae6ac9776741c230c4287f8f24086499d254a55a41eed78345cd0b992a6d5ed3626756930eca98d01e23dc8d0ea88d1e4a5804294f8bda715cd1c111a52c30c7f85d66cc3b7a07b94b735c56c4cc80f75cc64baa715cd65461c78b1a29610091ae69bd5a5e51870cb2d2649bd0cb3fc5a4de96e0c337c7b93b0ff1be5b8d22962962ec788df29422baadaae20ff040b8ab4a5e38a116b88b73dd6d)
(br 133
(k 7 18 0x2babe8a982c6438ad9462dc52b826757d30eb39be2547881465ecdf0b318663b060c72cc618df6cc14ac39b9336c98788cf18eb98654c9b0e6e41e2468c39b56557101172626f8f17042a8a53aad081c5c130a6bcd1973082ccbb2be86f8e15b5630528b71922a5831763421becc98339e5c56353c1a158cc984086d30cca9713366f8f155c1c12eec5870478bb2675855f42f65d8bd9e25bd735652f)
(br 105
(k 7 13 0x45c678ce2dc5bc4a94b55ce10a596d17d16e9c9c22acf716f32e61c2e97d1ee66cfb1820bf27270996066c6b146296a9aae678ab0890e65b451cbf14614b17e8ba72619be0a5a2e2dc659c23ec2e2a59bec9817d296389867d8bf1be2ac0d6574b499737cb98bf33d1b)
(k 9 21 0x15e2fc6f82bca7a5e46c2ccb18599761665782acd1102519be6788d9391ee34446ccf3fc4bc6486396330c4bc54ca09632ac5982fa2cc398fb10a294811a2978599715057b17e30cdf04a97359cac8b395925e639fe12a878be858d7b0c78b617c57992979572720e653cb19393fcf72dc29c4bc4a98e0c72ccbf0b310e2965d82f9462362cc59cb1af67d90f0bf2967f99e2f61463ecff2ae43c9f0ff1768b8674bda3655c33ab38eaaba55c2841be46d67674abaf6be865cbe8fb684235b539ab8831cbd85399637c3297f5f5853242344bdc51730b31fe32c154fb4bc438b387d8ff5ed830df2fd7d2dca907f8df4e4ab8d995332658c6586195328c7d4614e49b95f4bb91717d2ee618b74e45dc234de9868d818632d175f4a98f155d670c31460b39be58cc346c9cb062a617d2a4a3156058c5993227cc70a318e648599631465fafa7f91704c8691711e440afa6181661962fcff2a44c88104abe9732dc2ac60c379632a620c5b8ab3242c6638c117e0cb2e2be96e7f8ba085204618a90773242a4618519027f91a0551527242cc5596ebe861a8267837ca912e1062ccbb15e0d394f204870aa5bcc91fe176619f69785748d2fe2a610a37c5c48d4bc28cb795d55cc909f1392d2ae96e7bada2360a516e5bcac94f30e52caf0a902cd6d2a4b199e30d1b0c32960a70b714a419022a468a5e5d85f45499e30c4589d1769c9f655c1764e4bf32c8b815252c42a362acbf11b17e564cf0bf0bf2a4cb0cb30a09c8a92fcb32963ecaf4bc1526593a7f85788b16e2da61408713a52c8317b36ab19532045984e88d3452f2ec274c917e1732bd573dce1)
)
)
)
(k 9 23 0x272574b125e0872ba2a4a319630d4b19209d324428691822161972363bc3b992272858c713213942cb725c14620cc7296678c10c32cd5d018ea09620b15f46501a5412c4ac9422fd0b0bea8214a878b333c14629658afa2ce56c529472965a4bf0989420e5ad0ea17d15c43a1e61845c438a528c8d822d31171294c33246d01dc6790b0a3504c90d22657d09727e1b47513119e2725f90f047324c32a4df04e4a58d2678c31922a60a91423488d28c1246794706d45cb10a915e1b45899211b0e623655d5b1b42a45899e619be698468bb182011d6928653ca337cc904d99b2a66793b10e3bc61a1e186699a219e7f85497b27e31c0c92e23694a14a5b8b30a988331c978b333cdf0438c94bc518679be68837ccf186699f616224c4f8af1223ec77856456d7d1b417f1467d40e47525c9f9521525fd5d07d216369922ae0a11628597f2a6c29692e2529be0a31422fa654ae9851bd56cd397b14a649be1850a55c4ae96d1b4b11568b80a55a4ad94654cdf16634cd10fb1662ecff3c43ec2848b93617e284c319e1625981ccab9391be3887504f9f6348ab9392fc37d2f0fb25e2fcc285f9425295e2140df1662953925e17d0ca5a4a5565850b314a589222960c31fe97ad243c07321c599f643cdf10f2ae37c2aafa2c4d10488da1749d0b32ece1)
)
)
(br 82
(br 110
(br 156
(k 8 23 0xb38d29431e27c470b3a0658b7704e117737aa181d643d9d5ccad963694bd8644a1b3ac69a2046d7b3fc878df19b282629830fe45c6d860c59b3661ca09c22825b862986b383569796e3140e2844a09c2b397b5cc1c265c3fc70a8230d6752c504bd997186b78c98de8e132e5ec4bb06306b7a9e1be36c67c2cebba3670867cff306bdab6173384bd8b70c532e62cc32eeb1b0a2b20b759cacb2e33e5cc8baf66942c6d09592827084501e4d296f614ecb4280455c58c2aaf65cc6db2254853caf1e233e5cd7b2b26a4d15f41b3282b38d28b3af650de96742647d98d565089d51a26a565)
(br 76
(k 8 16 0x23600e2308b22687910af6ae21ee32cb89850ceafa615591852e23c90218e4a85dca097d2ca8d851cdf16eab8175d52ca166678b74bc658b2b3a5481be6196e2147f01c12fcce8cb23654afa5c4ff0b88594a32a4df1fe678ab8c8baa33a0b5852e2594c95ec6846744eab211b3aa615c90ba1c95f42ceea859d4f615a132ef685bd2f2aece9652a45bca58b715246c9507925e4ec4bc4d5c4c50a0859ae625c6198e1862a44099337c1be30c63b0e5cd631632e6ac8645632f65dd4f0df594aba16296382654c6991564d08734c918632c408675c543)
(k 9 20 0x60c7052f1712faab87b8204ff1763ec618cf4bc15da705491718e3fd2f64c658bd8f755cb70a91572550b0da98d2ca979c234a63430c758c91fe1fe57ae25954307b96e3145484b8df042cfbb0a1b52ec78ad2bd8638fb61c5f4b49beb396f0951c2a586f8f710b6144a8d107319652ce15641a231485bd2744a08812b22a5654bc2a4c293135259c1e451c7592ab498d0a95951b0b994b564788d1372634b29d512a4c454aae0eb1be52c2dc6f94b1e2688955654305b8c91c22962ed1b5a4ac8b38df1734bcb78bb96f3665cd5701d6b9a86c88c5594a90a31971c20a35cc4b8549beb38b994b5652f0e89a12eeb387f8cf56d1b6145d1412161ee1d67090b0a31ee18ab23c430659d1b2de0ba9783596f0e2ab8286b9b226f438aca157286c8b1a548a18204dcaca59cad9591592dde915955c384388791526351b25429659d1b06b0e2ab8bd90b1c20f25b9435a5d504e8e1564725a90df3c4d10d59d02f6ab943564322a19935a48d9a22a446d850e128621616e42d7310b2cca1ab22e6ca803297af6384a1855c6f96e2962763ad732eea1ab2688696010df28636c70b222e6d4aca34a384a1baa1be50ca9028c3c8df392978d09832ee8dace14146d5b0df216acb0ace850c709a202dd2f2a6f6b2e0cfb226d60d5ec322a795706db226d55350d711711432d27a5911026a5650978c896e322a19a21924ec5ccb75c55971485)
)
)
(k 8 19 0x1b92ea39a8a5711a934459c708c32ca2ee0ef0f23c46db823456905a4a31bee0ab25952f06f8519e243dc10a3345570a58f21a4648b11521a230c2e630c97b82d18e21411745114b1b65ec9f46c684dc8e69a95c41d6d49a2ba8da033c7d8c31c21be6dace1b942cbd94b1f63ac70ac617f72467c1ebb26f5591675058519d3446d4e41a89905191b12f3ac7082c4678e11c42c86937c296758e10fb37d591591be60939017d1c2e08da1be384e88b7186488e222e60ab20e2589a22365943c430d69342688459c24ab3a4681692822e9be36c50499674392bea72282704615391823682b23846f9395f4b48c9674d101bebeb3aa09525c49d)
)
(br 78
(br 110
(br 202
(k 8 16 0x2ba286ac84112a1672b25b8c50b398312e37d970df5ec504c89c28d864cb3ad26142deb99915652f15d051ae62e6beab24c4c8aae2d2a1b3a18a6444a84a8724be9020bf25e4098530c5796e2d250cff18a42c254e10f238b621b62fc614b71172163c8675432161692b2ce99167c322ec9b1614c903dcff2dc3fca199232e50cdb17b62c8102046894367569095614e106f96e23636c658b73844d1691c125eac8b4b225c48d214262674b8902192234850bf1c112f564593326c44bd7131446cce9571912b2674ff1417157b0df2b255caea1639a564ce99150c99)
(br 70
(k 8 16 0x45c85aba5c46884c8c513e5c4598d130c70810a1c4214d10da2a52f67432225eb4b3a8d8648c309a6f8574a19fe143134c30bf14e30cc92640ee284c902530c574ff0c52f642c97ab26081325f8af3fc618df4e5d3046c5497e2dc578c51a27f8978bf1fe55d0b08d976314e119c03bb3a5387b97622e578bf324708519fe050ab26f8af1121e41572fc41871182284df15b4e48b1c23447d986cf8cc9a92b20df16e3b837c5b8b3186cc95d15442c7f8d10df16e3dd591c23884518b05fb32344d488d8bb5744128216e4bc6f9dd5648567481)
(k 9 18 0x362644132e09c90a0983272e4aba19b216385730e125e42d6f56434a42d5931e1a2c885b9c2b4b3a2da1c106accab2644a102dd9d2165c559362644690c10a92ba348e10940e156463c858e1286b4b3a0715a462d7b2bacc9b12e21924e5912541854bc4394b1b6ee8d49992d212417e7f8c32ae37c7b819254b226a4ce9694bdc50ce88243cb48265712d2e298218f3d2574c192f71461a72b687b8b882044998ee295217f38a5499245d7b0b998331aac9711715b41775659d2e2634b6bbaa18714a198e3ec3ba0fa648c31323ed2f37c2a55742c4e421c3c8db1854e4cb0af1c90cb102e2ada1a22690a708ae8106010cb0ff1868d9931a5352978d29a9305c51832ee30d395b407d9826c5dd4bd0b0d5ada644a9a8616d2ee9c8c898d714d89c2fa88a2da56430c7f8b73b2349d51c20df2de55c44a16131204b718a0859860df59cb772425e85ab2388e08e095234867ca09690e28d8c53859d10b18a0b72a4216e49021e471071385b10aeb8a4bcce9571be05658570455d99164548548b1a5e55c30cdf346d882a4df674c51672ae18e30c4d06f8b236627c65957574c52dc28c659c10a9714ce9172ae1576747548d9f628cc95ec64439664c5bb22ea83ac2883f8b7644d4aae56d9d5b4990c50fb2dcbd8f4ada197644cf83926f4d3ada5ed910c56c5851e15746903cb62344ac8710da2dce14e57d)
)
)
(k 8 18 0x2de5a4b8a5ea58518c143c6393f1a92fa1824e4a1034aae4e50f0c12727d8d118e0854bc2d28d9b62dcc93bc3043d8c932c4e4574c10609391ec9f8b33ec4c460a1e2fc28242c2e97d574174592dc33a2d25c45b8ba608a20b303996619460a1e2827d9b64c83043d9161dc8d0852722fc5b8a593225c46a2e07b166234710a20f61cc9919632a43c46a72618b49311850922a57d3e21ad61498898b62428bd8590be92e4c5b11524c96d0bd94630c30c30c6d56ca18de8cb25c5a4a1a7ece9926f8304a08ab92f2fc5fccd8b8aae879b61a9574ac86896d1ad2365055d14b2faac8565f15a426c97b7a2fe50c52d2f2aebd8b4996ce836c54bb24c82864c4428ba2866f465b3ab484bcceb666957d6c40ef12e5f5b11696752f12f1b68db0a64809a688df192192c28cb6740a343ccb1b64c9867581ec53959382428b48e22fa9c81923add51662ad9d08d4e42e8da14b0ba8d8b70af214ac939254e1)
)
(br 74
(br 110
(br 156
(k 7 15 0x2a59d3221a47083045f8a0aba7f8cc8ccaba2e650d8d322618e12342a4a197b1c222a251171740e15cdcd0b7ba2ce8e98a597f50cd28429a2734eab623a21a2d8b1a08d9735eca1897b2ece87f8558ff21e06643cad9b6ceba6cc859c3ecc39b628c3fcac85d1522ac628db0a9385990ad9433fc3fca19862866dbd2ce836e54b1ae6b72b2985)
(br 141
(k 7 13 0x1570c518f2ae698c996950d6536cbb836cc52f6978a38db19134c1cd4330c10a2a43da429463665d96e3ac638594b3b3a3044c8bb9a5322699867d8598d118e185644b295d29e2e6b39412dc264db941392644b895d5ec10a25d950d29d539a1a5b10adb3accaca16744261599574c50c9977594a594f50cff07595e34c3d8c716e2a419d1a6e98816640d1674af19d3ad6930a0d35a5ed214e1)
(k 9 18 0x564574f718645c8585b85d8468df881594ac946614c9040aca68831cff1ee3ec5ec7b9761992d2614c9061ca098e7f8fb42c3ac2dc7b99242d9728c5d0468c91d6628b89852a431c5fa161e9234859866346e42bc7f87f98e16630d6f1b93dcab959674c684b862c694d1594ac9766348107f959675852dc7105b8f71862bd970c719d3143fc7b96e45d7b0b18b8b2a6394f2b21dd31cf11f685932045324688e113261410b34b068813a6f487082ec4396e384811bf74d99069468c0e654e78cec882ecc918a38475ad22de3ad590b4bbac2b3a0c91a2e29b13c27542b25a59d2e2ee99f30a368da9b11852ce55d9d0c509917e8588134a38595197216385c57b4854bc19734c629b62dc6190b0c7b4a2e2d0885b8a5645dc372cc86485d5a4d095905bb6ab8b163365a5677743cab89b56343da5b83ed6f2c631caba1616e2c685a9e2cad987f8f70f763d9773458ca59592a65a45a4a597b175854bc1f63dcc296e30a628c698533e45d7b1972f6abafe608348f68ab2ca6483242b98f7159105d94b2d2b29596742ecab80c61ec972ecf714e31c192144850f70b663c5d36c5590b0214f718eb986489752cff1951fe22c5944695718e389865183ac578db1a6a58639e218e2e6628c90d630c40ae21d3314648c71863dd6526452c4b8bb1a63c4ee87b88d14e2cc638ac95336c858c35a4c687b446b6ab88549d307bb8663cdb22e42c0f6184bf89311ab99fe25c3fca5986b29820d28519b911accb3a2fe02a992418648a31664bb6e0e2655a50bb93b6756f5a4c6836d735c45c4b4b227b90b0b19c32f65bcc9aca564ff2dd43)
)
)
(k 7 13 0x12e3043a61b4dc96515917652d99342649d6071564609a13440a394646ceb32446c609a642d690eb19225e42d693c43042b67f8d30d3a7e4c4db0d31fe60868a7277869ca794736cbb8ce9861927f9393ac5cca58c91473ad570d119278aba09c875a36578e21ece1)
)
(br 110
(br 96
(br 46
(k 8 17 0x2a65c45ccaba1611b36cd30b4bda5b84bdb93420db55c22d53296b89520b1a5e675692a63ec5dc3c466ca5952296564b393e97852ca931a56539159296a19fe1713146990b2861e2ab95b03c59b67cb38fb09f28ec392f15342d6d0c521634c54d435a4db10b15216d32e42ca9132518b899b296a199225e54c8d90f037c85262734c2ad2b88a92dddd1691321537754b2e61c438ab49732da448c29af1531feb994b2a43762d2859b60aa6485c4b4bba42cbb9fe36c1a0979be55c5f8d342c6742645189f5c4368b69526481b48d8a92fc5b9fe46860cb38a1973236d8b3a3069886dada75425cb98a32d21fe2da66cd490f1925a51b0d49fe5b57374c32406a5486d88aceb72cc83ed0b0d498a7f8c902166f94e2ecc912645c35250cc53fc1a68d94336dd35c565)
(k 9 19 0x6d9923e8c282625b6013fd710c2b0e1b6a59322da5c424ca913e264c910436c55858c59ad255ccea16332694ce8b88d1192285691e2a1ab22ee17f5a4c786184ab68b498f774326186b49fe3246d0cf9e53fca90d0a86343069dd3443327f8b73d2794794a96342165b99f04d0df67cc30cf84a64878bdab8830d1b2aeae8858ff0978653247f843b3eb682ac6499f5b46d02dccfa5e59d9926221ed09520b715667cff3446658d0fa9a13245dc9c99f3fc85aba02a9430ec67c188ca6484d04d22e5bae2208bd8a19861576750b1a504f8b3116a1ad220127255db55ecbf900a213724e428c1acc842c221d3674f2bd20f12862ac684b73fc55ca18ff16e619a20878e9ad2dabba0858c9215b57b41837b543694c682dc618d222e42c4d3dae6ae219218a5ed7f2163fd5d1d92ae59cb988b887ace5cd390f11ed5ccc6a86faab24682a4c92b228427c2a4c918632834dc114e284648aa0b33ca574b882a44589f104c9186b683248b952bd9591732de31c3c55742c0932e6ab91b36c36cc334c450a12da3fc618c916e288115c108588ab88a9973216ae85edc12ba1862dc85ae65c4bfab24cb8a2866a442c1cc578a92e2428c52dc5cc991571a20fb2a5b13526d84983ed7111a7f87f9860611465a4eb1f66d8167234b688a5740ee3284510a54bca648c594337a0eb50d9d17b1a636cd12ba55d5974c104438d306f8c74bcaba161435fc7d9393a617e5fca18b718a469fe1566c4b88a90fa22428cbf9711524c9b63383686ccc319233a5b46d2346cc134b71e52da6c4c92a4794696e565)
)
(br 156
(k 9 18 0x28c2f87f28627c2a4cb09d88b2acbf031c7d85d8c71756d2a428cd336c37c518850978bf1b68d8a599628c6982e9be5499e0db2ba19e5743c8db2a444afa0ff1b6548ba0a930a2e90a5b80b25b943154c30ff0bf1fe30d6709331c1747108b1a611627c2a952658189c50ba2fa36c979525b832c5d85f8b7175dd1a5714ac833cf2867952cc959594853844bc2b26f871146618ff0df25e174cf0f11be146578e10a330c6d16e2b2186518f757425e52c2dcdf33c15628cbf16e3acff0cf1b509797eb69a1214e12a48d066ca722e52ca90418931465498e18e1b442966296a188d0a31662f62cc5b4a32a4bf0548af2fc1fcc71660b62a429cb317331cd316d2caa19b60ae9e2458bd9462fc57845087a7627c1633fc6b2e63ec4faf61fe4290885f446845754e6b222e63aea085d2eee0811b235413fc8513eb69521e210a1145491a174d333c37c57458d9f1be6147f09f1b60f2469a61fe37d4330c2a4ac8b18cf574c296e4c81c2c78c35b46d84385d1b62ca0db5947590a234e10b6aca5f42cc6d83d30c4f8ab16e45c996641c21b4f28792b20c41f6708be8c78da6d8ba5085f48b8ba4cb0a1461e42fa5ec8d2ee2fccf17d0f233c990bf1e28b85f4209321e56504c9d66daba11b4bca582cc69afa1bcdf0329652647585b57333e46cc78ba6d84b95d27c559172a4c501acb984d21436aca7040bb1f6bd84296e67846ca59523ac789fe23670834ca30e22dcc3234d1)
(br 76
(br 161
(k 6 10 0x638774c736c2ccd319d07bb8ab886d8c316f3dd6503ddb725cb88f15657319d0b18be36ca793b5c5870db2c65ec0a936c55917186ce9915946d4c98b28c3165315cd5c54b)
(br 141
(k 8 17 0x10633c1f43b8cb68c1746456519642815228c579f6648b399643c2acdf093146678db2dc29622ccf14619e7f8eb23461810af6b2a5f4b281b6a0b921e4be85991a5955d0b1883346be8a0aba214332d8aca5498a0af16630d4b1462fc758ab94f2e66d9a60da614ae81b61ab227742fc5585f87f1b60f25b8ada82be8ba030c7b0d59136a46baa314352382ea8ba724fa82fccf2ba5c48d21453c6187f8549b719e5f8a331ec899f3062b66fb8ab68578852ba3ac6782ce7257d2a4c98c1aba7f8ad86797e2dcc19657157b)
(k 9 18 0x3225f4bb91717f18a50416e234578c528c418282644abaca519660b32b2359531466999e2da31cab0b6aa63ac16e29655aa60772dc1ee5954130eb685498a5ec2dcaf28c75afe6483321cd912343280ee52c6d2b25788b10228cd316e0bf1243f873166594c530c564538a91463c4152204c961d0b10b051d9154c43cab97d2dc9d8c3a165189f91760c2a62a62cd7f33c6cc870af1668ba96c99be2964ec1025188733c8b8c30b71a62a630cdf2163ac17d28ca58bf2a442cdb3c55732c0a31566f8cf1b61063e99219e1ccb30ab91720419ece86525ccb0a7861b0e3ecdf1fe195196b19573c418636c5fb0e3ec32461993504329463ba654ab9590c92b2b298e8585497119d5f4216504f2995204679ed1571bebe8ba0a084d37c7d95246842d73173594c887bbba4296e1dd31c51858c228b31961f66791707586a64afa594a90409652a4b701925788acc85f8c92ca5491a10222e33c66437c8128e5cd675f45cd4b31a0679f6ccacaceaf610b186234678da6143522e83825ccb1952c99855f419e548504b89a93245bb2646baa0d08ba725dd0bf19e4690a2de61cab8b79e92ee17730ce19730cf0e2c9aaebe85ec54a825f4c39990619935f557774804c8973152b2b3ab683fc6f9662ac8597b02b258cb8b2a7f98e3ac3daca9652da12e5cd85214174ac8922c858cbd96f2aebe8c38518df28e25c6789f5f56717d4ec3aebe971594a93152f)
)
)
(br 80
(k 7 14 0xc195235232ca99651ee21632d590baab87b8af17355c55d592dc1be32470a96c98708b49731c1634b285bb52352b68ba72452c62c85afa5cd594bc2feb49ed31a5b5430b486d174ca8ecb5217f04a714c8959664b2b7a0e28e2902b4b82f68a90af1fe21c339a5032c33b221b45d1a12047bb825956d173187064b925657f0d2bb26859337c56452d5732c1b6e487946d5d19522e2ac5b91b61485)
(br 98
(k 9 20 0x1d60da1751b06789245cdf16e17eae9921442caae85930a14b5a42d2eeab2784a083b8cf15eb2867e0d11a5955d05d6159d15d04a10e2e9718045fcd0859d2f2362e97111af682359d056cac8b2ceb0a1d6369c24285f92f04a1040dcd189f2ba3685785d384e088d95730a5c4ac8ae8310ccb3aac9712346d5650ec98525e2fc590da3ace1214710c290a3486f92f0979852e23490a788d49692b2574ab825cae9b946c9791a50c7902ae3c91aae86d1f423637c978196324e59476845d3321923fd1b050471324df5f446c50446cd2afae08d211b59cbb83fcb3a360d3174b790b37d7d614ae83fc7d8cf2ae37ca1b32b2b3a5481162eb3a69419e5fce085d8c7326324cf95728cd2a5e025c1d6cc558ba3fcd2a36be8388cf0a311634c42cc95f4df07f8db46c6f9651a4051b9a7952f28625e6f8ba39264864b6ab8803a34cb3a3669442cdf5f5851711520b714332434ae20eb0db13e708710d297b0aca8ce84bd732622e8ee8d238565215b1)
(br 70
(k 8 18 0x8b16614630c5b8b30c325c3b9020618a7204a311b2cc6d06f94e2cc14e564811665185193e1be3fc758ba2a8250a316637c5d85f99e22ecf85f98b204850419662fc578578bb12e8d89f9be22b3acc8408429be33a1692f6ceace52d1b574b8837c410ab23619e518da3c45b8598538fb1766791708119e45c33c8d9f65b85b9fe0a31f60a33dc6f9665bb2e1fea18d31c2429a22ae6946f846c41594e09433220ff1c259c64a36192ab94304099250c698679566f85185191b3ec398d30d337c205572dcc685f8df0cc9431be6f4325b96dc45c37ccf1922fd8b0d5650f13ba1d637d572b61832ce8d9575740824086714b2ce67897a820cf7a41be0c4cf6659159485674a9)
(br 68
(k 8 19 0x5b5c5644ec85cca18cb675b1594c2846c4b99619d1a6678bf37c13e2ee504e1216be859c6d92f1461be4bded0a30da2aeb68df7546c4368df36eccafa6341a6b38859be0daa59732dec2b3a06f8cb55c97afaec8e09b933a5b4b8b8a2a81d67b5910dae282866854f33a54dc51be664b1ada61417e33d7306fb22322cea36b290a1962fc33ccb8e130ad88ca2e808a4bc5f10e6787885f17e52cab0fb1fe62cb70f11763ac651c40be9e25042ac879b62fca59960a634cdf16d3e26c4c2852c6dc6db32be98d11b25ec2b3a2a82fad8b825b46517481)
(br 104
(k 6 9 0x34dc908236ab880d627cd8aface9653241576d464467ae6b295d05789350c5484f8cea8623670b2a3ca64427cab9c250d653248515906b1fe21cb296e38481)
(br 66
(k 8 17 0x2e25dca98409dd21638477455c55ca9b8ab69852a52f04bc812cc558af12f2a5430a09a1177764b883aa9784597eb6875ae2e295225d1b04399e15e2a45f9926f85cc19eb69b53ca64571714ec86f9436c467450cab99d64416e32ca1b32ec897957196d89c20b3941674268da8da5b59906fc0250dd90f2051a5e52c504b984d36d9d12f1b5b120414315233d06b327a45b8384679e1714a1adac88362ce96d2a4b88f2067b3acc9915645742d25cc5bb3a785592da40992b283e8810b71962fca30458fa384ab0519572dc2dc5d88150c9f0de850c5fa5e5043c5536447b5c171459cab82dc658c90c955c50cdf0ff14e2dc678cb4bc46c658df1464bcbf644705a1714ccada0d359ca59f13b25c5852a40e467440ada2110ce33d9107c426941322518cf6659d0cb865a861642686d67461cbfbbad8952b28ba0af46c1962fc59a3655cb7216392644ea99950d95)
(k 9 20 0xa5ae26648b85c4c69b95b4cc9d916d7052f0b89652faa5821c409462cc75a5e42d5707f94b5c5431430dcada2fa2a8dc9990df62c5d4bc5f96e19911411b16e6990b7057d045262b28be8f20ff37637c4c4db0dac88cbb9a1b60cb1922dc5dac631cb996f2ae2ce0ee08758cb2946978d337d0b0df1b68d97f0cb2ee504859c2be8658df2366bc69da33165fc3c465b2e296a183fc64a8665c11c3b8bb0627543587d155cd5c45d0ad9672c61c437c04558c9733e5cdb34bc21d7f0b76957d615b108706456d29cc914137c25e1315b47d12f1b57d664e084bca59b10f2174cf1b12ae5b859c46d5b0cf362abafacc83c99914b2b655c788cb175d51c4c68e087911b0c18934bc8d8d359c59d771742828dae63625fd6f61460d5d036c730d624c698c194b1a659c7146c2eebe94b2ae68cb387594b0ba65a5e1b632d4305999e10622c5f9926f88a2ae12f3965dc5dc6d87b25e8dace192384679772fead86486b2de34c498659b625e1746996e385575f4c685d8cf0da3243486f8fe8ab8df286c6b222ae32c6f836d7350c69b6212f6dc6d8cb19e52ca18a191b36621cdf02fa5e62c1ecdb12675b322eaca2825955d0d59d)
)
)
)
)
)
)
)
)
)
(br 174
(k 9 17 0x595872f60fe2ccc18564c954c60c60d592dc8b85045d0ea694594a99420eb34a518bb152649b6bf85ed4b1e20d198351c549922cc694b48549926d82cd4145c1b68784699261afece9be0b190f324b48ba55c45cabb3a65854cdb16245c17133c594db52cb9aae6082f65c54b046b7e2c46a5655f430e618cf0cb36c58855cad9b633ca9a1e2a608d28c61a8264812ec18a3b4e5ed9752d7f37c11aab9733047f9322ae19ea59533062c634c2cc549862fe5ecec99e54cdf0ad99d028d7f23460cacb3aa3977324564cf1832ae56c549867583244387d0d21e45d0cf1412b21e46d2d2b282825a485175950649591691d42690aec9b619e19e758b715337c2a66f8b98b10ba5a4d31562fcdb3042dc4c4599862c42a4cf0bf19e2e6ac8b13ac2820e8a08c9142758285a928232c758a97643e9b62827f836c46a96609328d859ca30a130416736ccf1662b636c59ccf1668785b8c3058b0a234b335e1a159ccf061d6532a31cdb56d410609650ba6d88d08733cfb37c2ae33c594c136c304d28fb564ef1b32fa19e19e7d8b15645bc639a72ae43cdb3ac3425f42e64697d0baac830abe973564b38c12fccf0b3afa564b13c539)
(br 182
(k 9 20 0x1be5fcc90f11c2b38992ca01ed0090b5a4789f1175a1392ba82ccc1864986b396517b2e6064b5a6f8db59cb28eb4bc5044b8618429b66f8b3b268d851cdf25eab94303fc679421deb4b26050b5a55c3299d36d6f06b431c75284599b62c4df10b35a50c7f9e2608c795706f962b387917d72417e3bc70ad23ed2f0b106d8ba8d92f305ed06d9473bc504348b481b67d90f174cf2848b8a0a160fb18234d691d41d45c9861415a4b137c5cceb5d45046d9f50ea30c2cec78db675391b459c0d31f6509b62c4df0de8b719650cc91221692faa398f21e0cf1b66f99346c1beb399f2e6ab86da8636b3a26467cc79770e11865dd6719f1b67d8d34e409f186508da1a61a631e5f9be3ad690a39d6b9837c9c8c11b4fb5d59903ac8d96f36c69854c2d2a98ea6d98f19e07536cb137c2d25b8c11d61b62c6758d304bc5a47b284589b621c2a65099e6f8da15b22e6f8eb1645d5d45d4834baa824c86d98f28210f6e43bc56cbb9b9504c7bba2ea720eb1631e224442cb1282368594e57d6141417d5751a1372608648fa1f668409c9be674db1fe32541153342194bb8a9a823250f1a13c5dd174392685410fa3324bc1922eb42ce8758678c33ec699414e57d033cbb8ef5f45bcc39a536d390878c337c64b32b29520c99633ad2f1c93526843e96537c1746991a1be1e2694cf16e3fc43cdb30571)
(br 190
(k 9 20 0xadb3a58c5d132d09bd19d2d2684f2849272688cb99d664d68324df0991666d8b20ef37a549691325d5711716a405d1a46d8c9132fe97135a665310b1146162834b28ba366564b38ac8a9594708916743c42f6b49652b2324df02b2e09465888f01e22fcb11926fa1636c594eb1733bdb11747240c3146649be344758ef6c4488a10a21a23ac30c518cf19d324509be588e2978674eb19d34428cef1b60ca38407a36c649520fe22cb1174d482e8691b630c0fe698512c42c47d122ce9beab8758d117e3ec3ecdb13133a56c1f634c750eb2c41a63a8a90a12c45d034ca14c42136c34d170d0999284488a93da2c42c59d0878d36b4b8b52142564a38e2084c31410916a4ec8710a914251c5d33c34c67c7d879d47674cf5ecdf5d410f282758c1b2634c9709f1a6a58db1bb32670834c4b959674df1222846c460cc29c13ac096589be764a90c98a9296678d30eb36c33c438db37c37ce11422e843ccb8d33ac56c6d8b4b2e6f81a6f398f33c55cdb1be778548ad9bebdaea8d855c789de43c7d8b78b19593421a4c30518a96146cc599631e2588390f11462e99e6f84395714b0ce962549850b15641c85658537a3499e758c283ecb310f2e675b662e62cd0b36c21e194b11e26882fcaf18e43c58852ca0b0a509c29c8da13937c674e10564dd8b352ce11a6326758a08f08352c4859590a398604a175671ff2de6dd5970456410b6655b2b2abbaa6f8758589be978f09671631bee683accf6a5391b43842c81505916627c698b49de3ad1b16e0b49926f8eb4bdad0df2e64bc7889106d3d2ac8588df0a312e34c6d070ace188f1704764f0848b5267539344b88164df2648d)
(k 8 14 0xd11a61a72ded69921d61cc9795727278859d1b3857312f2de754dbb360c12b63ad7352c2cc7082c98610f33c5d8c39773bc564eb0cf18628eac93f37d1b06fa36608344df2dc0b318662cdf1b47583c4b99de10a708eb0b337cd14bc2fe16ebb973565435a4382b9864c51878a5e689435a59505a426d99324eb0c19d7664e10a314b10e37233cab92f324eb0a5a3655cd308bb2e4bc858248ef324ac9be32650c1a82bca5a36cc891100ab2324df3846d03fd991a675bd202c9d66491713916e878649a61d6304ff085272304fb06d09733c8b9be3325a4e134565)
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
(br 134
(br 117
(br 111
(k 8 18 0x356a0995574bd94b19b5d583062a96c98b32860549651023748752c3755917d4e46386e8a551c61cc886cd47286a5a8203157551cb29690495854b1615645845294b5045f56f27258cbf30c5643154b2862ca5042c2628a92fcc331e1ece10c543c2c26258318655c1665943b98a30c66c55ce5aca10e51c9c98610a708c128463d4352c36660c0c361c638b6a8ee78c18c366ca13145bc4296529e52c18a295892de50ca78c2a96594a1385411831835bc5c95d29e52c66d57272879b615d504619632ea564cf)
(br 126
(k 8 17 0x588a30b49572c24b8ba94f3aa4f96352c9d852c5192e1068a329d4b1622fdb734e10ebb85a54b55c2fca58a74fc9d99612a2fca798e51c0a334c528b08871ca28c594b133e918dd306a195d17e2ea2fabf8af97158473c34ca31bab28b097f66c2ca538bf1b3179352274b18bd29d5f6dc614c596117e5bc2725843946e9230be24c8729c4eabed3821c5198b594b185fc4c92eafb2e0a30d98c1284cb30e13a6e94e65d8352c5f4b993916164429ca1b069d8ae96915d2e453828cb0aba5a4bf030e578a728c5fb060c11caaea9650cdd51cc30a38bd5a408b584a3a4627c6195f2fc2d2528bf853ad2c2a962c417a2c45f82846e94e2fcc352c9f93b59457c619475b4e1)
(br 156
(k 9 20 0xdd11e182698ac94b28265814eae89732260432c5fab26e8e50bf15d12e2f55934d3b0a5b4a5d49f1732820cb14234cb1058abe6154b0e51a65dc9517e5386e85d4729a56e55f0afa8258da915250c5f4a089321eb690e1ba28234c688bf23c282564bf36e52ccb25c3742825f94b32c10e2955f21e60b8e16329650d8328c39421c728629a61dc8f14b2ea3445898228da70a5899159286518cb25c2bc7285b4afab250cdd0508dd57d4b21d970dd0e511e3055f31cc30e5058cb99c55f4c5564d298d0ac98658d751a518a5b4ae9751575cc6197e18a1ac508b197e2e629cd395b2ae518ba98269857d5927e56c36a655731a628c62aae878d38a729e57c5ccbf0a728c63a82678394688b518ea7959032c768e51a221c810b111e254971865a84d8c32fd5f0b117e152294f75040d08e55d55f286614a71eea59fe17a3745f86e8162505b75f4d3161142a594633667ca086794b2de30caf8e5172344d323c2865b4574c53745f8314d317e4786e8a517e6098e0b12de304a594f34c5054306090a2e43a83f9bab69ee10f2dac887908798a5085b50f2fc6e843c5f98a1ca23cd35f4a58c496d1ca27d5f55cdb)
(br 161
(br 96
(k 7 13 0x10e0ed62461aea67c2d4b10d298e18f3266dc6ed57594629426d8d148c0a730cc78ed5d42c42147693e6d89d9ee698b48db10a63436c950c313b0af13e6395736d6503fd695945a9873dcdd1690871fe2c421cdb02846e96936cf75cc134c35954b)
(br 76
(k 7 16 0x438b11ca1cd3222d56f14667cc18b12b216f10a3b4ac9421e4db1df33a3b53f1ca9185a95f0a307f2ae6d86d89730d65193193595710972c6ac9ba0cc9421da5aab23943746443c8e51ba6d8c35954b0e50db1eeb28918c352d41)
(k 9 19 0x15730e4fc28e6e8d1172b494657c246b29691b6699411951ee52c34c60c69ad24fcb18c1a821fe30d4b28d6105a89708730c698ed0d434a6196513e25c21c7298f48c12ec78c334ca35d41692b25d4bd1da2745a90e2462d4a594133a5885e9ee2d209d10eb493f48c5a8a39832da5641024aaca6e80b329c43b3a5c4abacaa58b496116a39476a82518921a952cab8c32d250436c55c7b8db59451c68862a4634d69282c4830c528ed48ca38e50c53fc9d8308bb0812aea59b6b087f80bd4b10e55d2328eba8a60b11a45e85e93a2ca3146890e58c34c9f09d3dc36d4712e4ec1692c6629ba48cff14b0dd14b16521c4ea465e8fb9cb16f2965d4ff13a4f82967faea5884f941296768528e5384cb1740cb9a234cba97a9181a6b4981184ba82c25994e21c81c4faeaa5829d2334e5d9b64ec29c6d9fe04b8bb21c29ca314b3b4588e148c1df184af8735a43eeb29b533ea59fe4eccb19c2eca58a389717152cb1986296504b114113e374ed0728b55a4ba9232967f848cac98357cd29610c31c2b494109f52ccb1c42ae30d230c312e1c25dab20acada595232c4a08ba8b118669c38476aaea586e9ee0c32ca58d7306da8e1da36d5727e9187ba8212318616563d7529c5955752ca31ec23417aac98a27c5887689f34c7081ed6936c28c15e6893b08314b2b24b8f732ca097a1961fe688bb27c19639523142588bb95734c2cc69c871ee55cdb15916270aca0438a31629197a27c52ced04f8af14e15d2334c728589a20a38f22ec5c8bd13e918c7965166699b6ba90a0688c51769198f063ca75944fa9628452d4136c69cc32761b648cff05d4ab96228ccf95948ca58504ed16230cb512325c384d332c8f)
)
)
(k 8 19 0x1772fc6d8f72be0c32be2f4d30bf36c2d26d9eea5867a7e0d298aae94b16aa3869983034e30c398d329c4b8c75bcae97ea095b2b22462465f891ab231d3f09185a9fe27c7085198653a963dccb1773362c47b82a4aea466580ecb7aca3044e8ed1c20509a63156536d4b0a58db162ae8a516aa3aae11664c1c454aae57443c5f8b50c334cb485a89f2460ff2f47682fcff1dada95d0a31422a45f9865382f43b59748c4f85a47287f1462a59730c971ee6585a4db1da1b31da5752332d5752d75)
)
)
)
)
(br 123
(br 109
(k 9 18 0x564a986a8c1574b74ec1612baa7a1e5f40dd1825ba9e59cb98bc95d13665450aaec4a721aa1932c2b597f2e659c16654d0f1533756f0dd1aaae83346ea9eb496ea08c92960648b4aba72d652e2ab9850b31822ae3048537c6945c8dd35455c3544a9ba30539026c518c95846f9663746aa8216e59c2f4a31732f2608b9ac254d3b34c18233e5bc61ccd97d53c5655d2ae6ea7254c4e45746a99537432965504b49755b418e6e8c92a60c91a6375650d514aa9a822dac38638d358435ed285d1b72de67c6496116b565952da0518c2334a517a3166043298217f2dece9e12e631653c52973304c9594654254c914f595410b29a53745c8324c0aca5b4c1284694518c1060a9e26cb996f594d35a416d142325935ccb2864d6519f3165cd530ebb26334608df66c624a10ca99a5bc6f9a6b4aae16d32ab99414e45c4488d30912ae2e4c10dc9836d4408d32e62e650ad209a6ea962ae5a41892dab4866d655cccf98219f5a5531692de64cb99666987b5d543)
(br 111
(k 7 15 0xab8698a15a45f8528ae9533745a4b95046085b47f15a14e20c5696e34c5042967e8518658a3204102518cb1d4dd0ab25c2a8c14bc27e154a317634cb70dd32634c6c460ad2a9aca1652d22ac2ac468a9196a59414bc30a2ad4b45c0bb52cfd2826555315330e66ca082c6518bb4bd6550ca532453cab9171a62ac1a6c2854c4894a34c36ade1baae8c1a7ea0845cc90b8965294294c7956b19830dd54c375430c11ba6995752cd5)
(br 105
(k 7 14 0x334398b35a4b750c615391563f425c2ee58d39564a995729e2b22dcaba861850da4b866aba14f2cec78ae8975dd3950432c3f55352c0b7574c3a7650c22e4689334a2d54b30427c5589d82faa64995905b0e6224b731e0e48c70ee538973044a8d216e286574a59822ac711871825a89d94316a4e479374d51851fa52c55ca18b5304c9)
(br 104
(k 7 18 0x52c2b9960ff294294b316a5b89f0658c13162bd6516a234bd17628c2caa18a916e648a185d85a82764fcd08b63244396e519ba0c92ec5a95e0bb3745a98e16e5fae60d295d4fcac86097153c5753b08965ca32f654d0f0b2a86564c795352c5d45b99626cd5)
(k 9 22 0x2cc286b29852726089919608364cab81045798906688715e4a8a516a5d8b35a5432de19d50cb7a825741735645294f6144689534a9c96e1326c40c2aba54cc8a7652cfd13f2d2205432d60af2a45e8c132c5f82964fc5b96631c658ab2d6204fd0c2baa1fa32d5d1991f49905786d0924cb623aaca15433432c9793b38a234548e239a6dcdc93f1536541564197725e5ad6505a48316655d2f276be829e50c835a57134262c53c5195e7e854d65392564992941532c6a1ad206756969436a8655c50c53da55ac304cd102b2855cc15749532417d16e5ec65aba9d8794648ea654b2a820be86d18e548d296e9c83f8b497b2dd2f53c19a5ec60885302312304a3594ac9391652b214ab4ac60c4aca2d569336564cb50c50d4b3fc2d67e85b49ca5e2ad4f2ae2d64e5430bb93f2ec276ae9390c62f412a4e4b5a7616b594b8a8615d28d592a65d9ba143272574ab9ba5782725b8fd28c9f91731c1592a65d93f374b502f6aea760b76653f374a99562b416e9f89caae2f69d97eb989b19613f5b45f8bdaba18f2d65dcb3a72584b997b0b39612fe45ca32d6112bd8c75744e4979832e6b796e18929eb796d2f62de3125ac55ac29f89f97b5940a3694e8a7eae9362d618d2dd5d54c2c2bb8dd15319f312bb8cb1ba26d6f50d410b70574fd4ec2726e96e49816e9daba5657314f0448638e65bb060bdb065b9060c74fc4b9613f42c218c9d94f2fd632ac2eca0aa62c655ca79412a619231653d6b31e54c30455c9c9bac48b095d2ead285753905b4fd972dc1925cc5acb9a76ae96730e58cba812ad2987574b3a7216d2d6584b896e574b198753ca99fa51824cdb8834fcab82442946e90624c6317a5b99687815d2cab186146eaca979533f44d9762a626c979961ba5d54352cd5)
)
)
)
)
(br 127
(k 9 22 0xad8b10ad9852d22c4c32f62f65d8a316931456ccf16f1612b657d390695612cab7939152978b793950c975041a525cb49865ec30d39286a58628b311a5dc3156927257c5b97e29e0a084d8f263aca166b48995bcbd94b48c29e5fcb396b2e63125f54728c658a79434e418ea195b2b210a3054714353c56ca194f18357d395ec5046145f446af6694afa72ae816a57c3fa7263831ca7ad2978c361c0c72ee978851592642fe5ac14a315692d6cf99731ca32be12f19a6395f2ee65a86574ad85f4afa724bca18cb4ec61c4b8c72be067152b398712e18728c28d6931d2f2d619aa18cf53d6305b96319a5049c95b2ba564c702dce515b6153918225e57cb184e4b72c666a86618595432b6574b1856d854e4ac85b8b54eccb5bc2ca32cc51524e4af820461996a1828c6198a2a49c95f2fd4b3742722bca09952ca072a7232cc757c32cc50538c7594a78304b78830aa5ccc728ec993950c1475cd4329e574c393928c146539470a350c9c95f52cdd1362ecdb0c299651cc19592ea53c294a08ae96d61c728bf0bf15630d5f4e4146564ada722b24bc65a761592be6e8cb50d6305b97f2be9c9470ac8e54e44bd4f58c9703262cccb504ac86e92f1925054331ca7ade1864e4af94305191718262861abe246a199614330ce552ced02ed735ecc19931b653c2b6a09595bc12f1235856f2ca57d412b2658198c9196b18b499f05db0e36c659474bd4b067497ade21ccb91732c4bd4b2c6a18a082fd4158450d5f0c48b35bcbdab6564b198e0cd5bcbd8c915618e21435a32c57aca48d6f50c196b7abe564a78bf276064a82b09591234ecbb2dce1)
(br 135
(br 111
(k 8 19 0xc99bb2d218f3840c631cc331636cc19b3575670ae8b59865fccf14a2cd390b3ad6bd87685a5831a60ee599b617f05946a97e334b72cc52b06618b48c1b26b5ade028251b06438518d359c1c2c184d946639b619b36621d6736e67ab60dd30ab682dd835ec19eb397b2b669ab258c11a21c6a8a566cb5aae33e5bc2ba66b4e16eb482ec698c36241c2315895a4d9acea9860ca99b634c2da16121d6754cb5ad2306bd818e61cab0c114656cdb60c69a72a7838430a5d46146e9a730cfd1c2b395754c6cc2a62cc7098aab8abb2e694db2f62ad4b)
(k 9 21 0x5b8cf366a0857cce99628267ac22ba5a416f2d657cb72ce61d41584db1612ee4ed5b1c51b611ab583665b96b574584af92a61c468d350457d5b2c66a8b796318d06aa82c4ac25ad5306d8ad5854f2ea16e2ce1e428cb704eb095b0b094f2dcd54fc37665c28ccb97b59cd999eab812e5195f2c236c6a996a5819359c4daae518ab186177584b196b2ae06ea466e58932eb3a7e0bd96630c8d16e1864fca35642dcc885b8a35653b2a606294605a90e61a725ed6716e2c24e45b97ea085043745ca9e5645045c89f56c294baace9c8314cab12ab94b1670d255c6e8990f216d264489a50f24386e96e6a816e9c94b6940853156d37450982139304a59572741665d4679572dce536c0a517e6a9b62b4bd81b6ae97b2be678b3867c399c73144d9b6ad82dc6a8b333d594e403b9ba56cb68c131420c5196e3264da72a78aca7e6386d8b72ee57c08d3546bcb51362f4cf17719e5986a9baac813ebbb7633c59d932ae28d5b0952c21aa6d8bf13928c57cb75041b6304ad9774e491a9e54c0498b753d612ba58cbf0224598911865ba726155906e95b19e3053932e6d8574b095336d934ecd33b405f85281ec44ad2619b65ed412dc67ac21a6b18918bb2b20d12ecd54fc504334ac99e1612ecb18d3354ad0675672beb0859cbba4657c52ade19f1632ee67ccd06aa466dc5797eb0a7e1692c25ec9f85531cbbab62c25ad590326b0a7e5b9631612be58ca74eccb048ccf86a8e530d6132e594cb52c19a3142da578c548cb1996246a58db2a653c69aae7080f228cc948c5b86a9652d617748c7d563584ad9c20a717e25cc31aa16734ab48c31aa0a957d653854b0ad9c29d82d4d5152294bea721864ec5944a9c25d4d30e10d52dc51858ca712e2ce60caf986a58d327654ca79ca264fd)
)
(br 111
(br 160
(br 180
(k 8 16 0x2c217f1a4e536a1b552cb5b160619c23152f0be99369459d9f58466c618d331e60d5b06d9d722ec496b54d850b08d314b62da53aa27e5ac67c61a9656d8567421460ca98624d29c130c678db67cc505698636c11aad99e72aba3121cab08c49615758d18d0c58315f4584dcb1a729d534a2141ca3246eafa0e12f6b08b0ad61533858929431e568a11ba325ad615bd14b30a6d418a63d4b2fe5ad9d59473cd299731617b30e6d4a998b6c54330a32e0c55ecb896550d9d06498654c699f908b99f61cb79830cd12e64a862b6634c5b4ab08c19610e105d3154702ea8e5280f4679423944083945d294db62595017d33d2f70ca598728c312508b736c36c51b1a30aa986d8c518954cd30c48e536d430694a36c4a18d35954f04bcb737407a1b464cc1a012fe794ca8ba508b93141c20c94bc324bf234694913156119a1c25844bc348e102d36cc521418666c3848531234cc56756d)
(br 159
(k 6 14 0x3060eb8bf3b41aa16732e7686970d8b574b28354cbaba5ecb296b2ad830e11da63c519665b80b39b732ec59d560ca309b31d5d03b46a94631cbdb0617b35476966b6a8e2fe5ec32cebad663ccd8668ab2cccf)
(k 9 23 0x18a64c36cd317e1a6da8b395361464c103b8664ccf1bac4ace0c9a8ee19a75fc18b59cdd60c62430ec199367c67c28ecfb0630eb38e1b26b68d356c18922eb697118532656ceb8975fd9f54c06298665ca98ab37444859ceb83770ccf67c1b56954730ec98b75ac6ec56cbf96b67cb399719f54de728c5b4cf9671832fa19315b28d17306b3b123065f4326794be98a3926ab12a3819f60c3b59328c66adaa9baa0db0be96d366ada8e0c570cb29855acc30db34c6246e98554c6ecb31fc09731469ab60c536c5f9664885fc669ba33c0a1624558cd18ac18418c91566dab60cf06795b20c5f98a30c72b3eb582a4c316e36c67ace6384b8d305bad65fcd52cac6854c871a62fc6acb3a5e2c254c5841432845b1066d8b725e25d9329436c4bc698bf5842fc8b8699b65ad5d1850f2a99662a660c668bf25e6e86d9170e13120d531d6d0972cecf98631218eb68db2cc1b6c4900adaa9859cdb34d5b5bc45c558bfa8e34c17ccfad628e56c669662d6334598d333c32c2fc979661654bd430979068b8d35bd7b0768ab30e2c2b796625c33e61cb7b063348b9ba33e67834c9719e0c33746a8ed0b71aab58db0d318e5eccf575670558519bac18d317b31a67a9e195306b0a860db14a1ec6798a1aa2da31cc319e6e86a8872ac2ce2ce9798661c5998f25c63c6797b34d5b4e409728e9797f56c0cb98628cbdb0a8b8db2fe64d672a63262b63166cd9333e6282b68bc06bd8384bdbaa7280f2b392e2ce5f85f8b315670875472861aced99a677451830c69afa64da50c994634c59af6c2ac20adb4a2c256c59c188856c44cb0a62897af650d710b91853260db172628e16c49104b91764c62d971a6518b896f50c2057b59432654c970f62cc67cd395334cbd836cc52f654d7f5754b)
)
)
(br 165
(br 186
(k 7 14 0x518ab1613f4bd8a228417e694bd9da394698ab0698ea372b39aa1b134cdb61436c65cbd8fd34d9307910e55cd285c8d0991284fd0d55ec69ab60bf1aa31e6c5431a64895717f5ecc115918a51c2b23f4628d312ecb97f17d32eb394730d69)
(k 9 19 0x19728e36c618c98669ad3f4bd9695842f625ca3ab6ac8b38b34e41865ec559572b26e97109799b01f92f334379867e867497986628db5a40db4bcc964db515917b2c266d5b1fa6d4c9b8a18734e34ca3ab61471b664b260cf8ce99362d1717951cfd12f28e30d61147315690315a158d3969451c1a4979575a42bc6d8c312e56c599a61126e818a6e98636d3939418654c5f4428e50850c9754e12f68b8974bc0b31767ea2e1ec6db2629cb397f0774d29a730e8b98633acd859cd50d366c55b1e0c31ab6ccb485697e5ed7d4bc0528e11a6b39936cc7e9922ac322304c939ad3aa61fa2fc22e5fb663225a57b156c1ac232264cbe8c9b4a1aa2acfd0c30c31a68bad2b885e58f3522c225e1ba315b30b1b0e5fcd3b4a65d7d30c2fa699b69c867cb496145c2ac122384d6a2ebe8b1942d989c9a60b34bd7b062ad25f4e28d534e6744d8d32725ed97565851572d258414a1ac5995937465cab8ab8b49972b625ca990e2ae3d94608761ca19532ecc94bc0cd17e2b664902978d30d6708324c397b18738453a5e558628b497e035b162cd6930a698ad86e8ba326154b394a30ac59aa8b815975472b0a56cc51c230e2fa355b106294ac08d3ab6146284c08a518b204dd3f417d22ec59632b297ad230e2fac28c158418b2c6cb9595a462cdd0dd5bd4330c142519b12d22fc61ce10a9b6228c6c48158416656c551c22d240aae302324698598d8902b48da98230d4336d650c2969182648a98e530a153314c9179051992b8983354b2a2e0d52ca8b9832ac54c8b8b31ca2b62ccd50a99fa2ccab51c69cb28d38cb88b22e6e87b0bf33a59b0654c35456d7d2ce5e5472d20d511a394599fa22e698d0ad228ed2ac205c4970f62ccad98a2a54709728ea9afe618598c914634cb49530a115e2a6324c116556c54d69382ab97f36d5d)
)
(k 9 22 0x1ccdb17b0db0b760cc796b2f6e384bcb69c25796668c394529460fd1c27282456d2c2384c51891fa5298615636d4f07bd8960cd19634fc21c2d650c21d4f14f2ec53cab5b4295654bc28cab9430af10e2fc66aba2cd471572e22ecb28ab2b6574a3a2e19a2fc5b4518cd4e4b796325e50cb298625e2aca386692f2cc166a392f29e29e33418928e41a9ec982ad4f54c5996e5b4142294a315d2ccc533c27451c38989294314ac947147312529420a519ace912304c35a4dd13f2ae5c497850cd52ac4fcbb0d52866196516b2ca1c330e294a31b6f88b90c396763cb5855acab1828c55b2e595530b09533156d1590cd3362ac6d828d172d631c6d9865284685198631497065c4b9934bccd863ad660cfd1bf3266c47133a36c6095959460c4b9532c2b6a863c618a5b99b16535a66ccf4fc5846d85587b3362bc6d8c30c18bf3ae61c3d94630e6198aca86189b13a186ca9a567430cc998319354d5d51d693240b69890f63c64b946678ab374234c485b56731e61c31252b3e079166629bab483f470b3e2cca78314c31666e9ca0b30c496667ad2bd875cae8ed28d930af15d0a911a599baab8d2967312baa8e3060979462ec55ac6097ac6ab95d2cccf01c43c89928c5998a18a33da53b418ac296f2c661a720b6ac6294a31765c4ac85c8db15a07b2d6518ab58d690ac8c1862afe5acd88e19592da68d9d0a364db516114236c5c81b660d2f18666d9f295a508d186caad255d473257d019abd82ce3946966c5198955c3662859b564cf062d5745cb71560cf1a4db186be855c5185651716e5bcc39861ca708629921651caab8b285b982654728c5166a99b60b318a3040aeaba2e6d867cdb186acb36b498f50cd3)
)
)
(br 109
(k 9 22 0x282585431415740b7504ac94f14f50c565bb34ab7853b0e1592958109c9412dd5d3742de6e89b2465f86a9232865584485749115630c5f8b335412a6e8a119e5b9a62ba1aa9c9751420d33143e8ae862a726e8a531cc11412da654ae897b0a4e851ca189d374182b99232fc13e29d8b29e26c598b995f32a5f53934d571231362dca785b8c134c29e1a53158737433c6e8bd18269a72272ba816ea38be82ccc55b53915950cdd0baa864bca10b31ba2fa9c9a6ab9463620c165c558a12862864d9460792b63745998a1aa50cc31422f4609a60a134cbe89d2fd4b0c531255c2ae5a4619462ec10653d572dc16f154b98f216c5bc6699f29e62461ad22d2a098e2bd4304c95e1b329e4c98e18e5389c864c6794f264a398e28e574a996555cb70654c994f28e55c9913a5b89c9692ae5194b17662814f264c716e053c815a4b718e5dade61c2bcc68205bb595570c552c61ca58af18ea093950cdd0d514129eb789c92f29eab8bb296176628b72fc18911e31c62a4654d691ba0b12cc6385899e375391571612ae5985399e08550c9c9ba5b8ae96f29655c2de52ca7aca4eca0a460a09722ccaf56cd534ce5047a9e59450ca99730f3a8250caf1412be478a08a72fd6f07f2d215e2fc5088f45ca3a9615eab8c485299255c5f98e14b1172ce97829d6f50c9d95e0b28a550c7295e4bca9aae2be24624679d6f504ac8578375897f4b29d155c9798e6585d889166286918a08cb0655692ed433745f858448c978dd3ceb7a821ba2ec0a1595e7376b7a861423754731c28253c5eade344c080e2b48c7374918e5166a19a613619aa78730b29ba578429421ba48c599a62fd572dce1)
(k 8 21 0xcd50c12a54cc797152ca19aa2dc18f3227ea9650463ca0aee0a0832cc9a961fa9c94f6149763cd505b0e21a95942481e4b192e574b10ea2ca408af8bf2ca5f4a191a2ca2fc930b29aa57a96505232d2061c972c629cfd272504a30af96948d4330c2d2a18504ad4e4b7055d3915750cb73742c664c5f8a305b8bf31228d7d55c2ba77d67505392a6679ca0dd2c65f8b312218b5f5671af3425dc6eab20518e517e6a88d13e57cbeac215f5744f99b09f146beaae196ac8608dd4e54b05a95f5d430257d5d2b2abaa63565dcb18564791571ba314b197e28d7d1822ae564be93952d4f0b324619f48ca32b22c65654b50ced0b4aca15aac8b29622ca7245895958c1ca31eb28bf3f4595570cb50c0af14e7287f12ab48b32b2568d552c2ca394599962dc6a84a94b1962cd6f504e1)
)
)
)
)
)
)
(br 126
(br 186
(br 152
(k 8 18 0x66c1575e4c792e2a435a66d792c607518a28ca717e27ccb0cb17e72a96758cd1f634a5e4628a50e99a534ea39a614752cab0538b915a2d55f3062ae60c439de87857c30a2d55f0a512ec18b4a8e72a967d8754b517934c0b517272b4ab484f98510208f2fcb50b509714e3a85ab52728614a70b51026255732d4b3ac2ce55dd330e25e30a2ae51c5c942d38ab32232d4b0588205d31cd691a752cd32d643cdf30c5b8f702e4c318f58c2be6192f3ec30cd305c9a531e60c5aa467b94718f28e6fa966a90b)
(br 161
(k 8 17 0x1d632ce51da3346a83bc7b982594c982de619de0cd16277aee25c72abe0b52be5c4b298675839437c89182a39a106f54737c4983798228e75986b49a61da072aca8bb261d745cafb4208116a394a52c2684769d62be1cac58935a54b034a4bad2604b7853a966184a8791464f84f8810f28b4b2e2febb8a716931c871465e99616f1965fc5cabe17228d6519319621cdd94b5a4b115705bca58c32d4c89a6b09da35416a12e618c73ac12e458254971622eca59d60eb2f5935a4e519a1965950b05fc5c97a6644a8a30d329c578c7354598a13dd23)
(br 198
(k 0 0 0x0)
(br 151
(k 6 12 0xbf3ac394b69be3bc66ad2191372204eb1635a4779170c885c4a51cab288130c559be2d21765e99a19337c7b9aa3b54b)
(k 9 21 0x29c758d38d9b0ebe8759a72d427cbe8f71861a6778558c1971354df0d519134c779ca8b843c7d8c105ab66306be9d66183acc290f30c4f9da1f63b4d557c27cbe81556331660cf70a332c6186189f0a717f55ccb3ad2307595b0e529c3b23147d8629ca7595b57cc31d716637c2f46f8d556c72a2e0a317e618d52c63161625f9a602292e2fcbd19714621c539961862ec628bf394eb1d70bd354f748d65025c3c8bf48c599862ca2be0e548c810af942c298617f57c6993e0bfa46be9620c3395833ac2ca57cbe9ca7d8b289f3dc1a6379de02044a89915a61a462c4778c134c66a2e16534e1ca594c2a2e619be069d8312361cb198b30c4f8b198b625a503ad232be618b093e6257d3b414e34c3c8fb0b296348cf7193196768df694d557458c29c2be63ca758cab9d643c7d8c59ee22e63cef02c4d32b6334508ab45cdf5a42d2758c706f46054b10257d7d1167587588d97d2ee67da5296b48918458bf16133e57ca5897246be9d6ae9860bcad2de855d9b146336589770c9ad2c78244a304a81a4bf22cc5053146608e234a7444514b2d2246aeaf2619d62acd311b2dc574b48dc9695e427c399a769452cae9a715d2d2699ca77831664d4b17d574eb055ca5ab66189f2ee0b517a27d4b2da142142beaba759a61a68d9da17d1621932ce5cc97296b49610c489f316918aeb267686e4b4982779a68b83055d066c5898256cbb8930c130cd314a7791b18e668312585833b45c4758ab081574c305080da39b121671cce52c40ae1fc5b9ca5298652d6932618733652cc307289b2c455825cb89622842ae65c971ccc35a4d31f66f83049139a2965a8e515d3ec394d299337cd551c19b13667cdf1de27cc98b51f6b49731da2d23b47da461911d759cc7b2630c3dc87a4630a3bc3dc24a05181366c284db2619630d2364418643c699ca304918699da5aac239aae87d90f0c328e6f8f71173bd6952d53)
)
)
)
)
(br 174
(br 123
(k 9 25 0x2769f860cb72765ac34c5e53f2624ed230ce895176918fb17e4c4a7b0e17e55ca993b0b6b985e9dd0b90b92dc57032baad4848c5b9634fca797ee691a0b91364a82b93e0c158c2c26749517a2c24d99a2d612a2dc4488d28d0f2fc43c2d65f96eb9826c7921e638cb0bf3ec1365ccc28b99772d6b085c88d624d483297a91832a6252327e25cb919687812a2f58b0f2614b73ed3b05c96e32c7d8448ce9712545ca769884a84a8bd02249517a5197e32c7d8c74fd391af2f611216e7da760952dd7753da50638974fcd084f8951f60712464aa7655c5cd5313b2a6a79823423c85ac5195729e54cc715e2fc99374714558cb34204926c4b8d2827cc11622e5892a66985e96513e5da46a59aa2ca4ec615392ae758ef1be1832d62e62cd771e140e5acce8714815c5652d20b8aca2ee334b2976428c59731943a8cb4ecdd1ed10a698126595734eceb0b393f2c65a4699614ecdf1d11ba1b4c084fcdd13f1ba34d230eb165375730eb1be5958709d97ad290ac285188716e16e14624659cbb1a69d93e6a85dd651aaab86aaa60d98c1352b2a76584a99571aaa78374c58d32ae59d651812e26b4d3837da72fec2aa6354bea9664809b2346e9aa919732fa0975f46f8c91ba1a939658c5d8b198b6245598348c60cc93554b0c934e374374659aaa98a596953d17)
(br 117
(k 9 18 0x12e658c112a04b8a72e612e7d9469d8be8dd0e6a395f30c68c33ab288d25c366be8973522fe55c5c89548c2fabf96316625cdd19f3762ca25d5734e69869ca70a10ab94248c9721ccb075132284314b9182478b2983196778a39be61a960d3142bb8abaca2c64682fa538970c28deafa9615752cbb9ad48c9884c8df1ba0cfafa548b93954730cbf0a394630a32d4b0952fc548b9052d232fab2817e91947166a59a65e93e0872726297914b2fe5e49cb0a59417e4386598512abcad20a31a6628fa9875944a9421ca25c8d1570ef17e17955cd31962ae12e728cb48c7246f89760d4b04b957306628e54c4614698be9692e691a761b52f22fe5e5690bf1de29c8d3946fa8e619620930ee5784f8a12fc6384b8b298334e9185e9870c55fcd3abea58594bf86a4bcacaafa965dd5718318352cafa9e2ee09f30ed69772fc2fcb10618d322c35a2c523186144bf1a508d97e37c61ca36ac2fd77186c185e8ef52cc551c21456cc299721c594429613264b8ad832a62983614870a798a614ce96525cb14ecc912300f66498948cc39730698a951cc32be6283153f6142a46188d394bf07297e4a825c48caf9a60b330caf99262860cafb4a34e624afafac2830c65a462fc469ca0b3314df52ced)
(br 119
(k 7 14 0xa315330c6fb06878cb060cc55a44b93f32425c6193134c153614ada2e55c61417cc91852fa5a45f4892ca8b85955722e6183b58504f92eb2aa608918ad2a8e6981625a5852b68b83d93130ca39be16945c588be8ed28e34cb295b30ce552c1866296513b1262d2225472ee02d9421e4ed1be1d34c4cf9866289d947186ca96534c11a9f93b2b654c4f8a59865950f018629cc110e56d4b5949f947324cd)
(br 118
(k 7 19 0x16d2fa6045f96748c34a284970c954c4685589196329cd5064d2362c4d857cc4a46a793e14216709b2c62b9a748c669461426597e1aa4486489b0ea09f1aad298a6082fc539536ccb1966a597714f34a9c82462cc448a716e9d99a59d0f34c13127261a7651c668614970518cb56c354628cb2cd170c954c1a6628d51931569fa8ea58334ada765ac9ca1e6f91b)
(br 111
(k 9 21 0x53ca315685821ca31769d99245ca38b28594c2ad69c9310e551cc30b390b2642ce5fa2e08bace28d6b2ccd503786696e2342b64b8cd26261825c1466989730eb39862ca669ba2b6614ab4ec1a959cdd55c5f89895b53c0a3314dd51c0cd30cdd02b45098621c668ab3754745c2ce4b83a96519a6e830cdd51cc95f43145082c47296e698bf0cd162558ca9a33161a667c61d8319d59d3b2ae1614ed4f2a607b28c6985d19353d4718e648648dd1622ac112699ca8b859c6756519f32d3b2ae1ca3a65f8812aea3986b482dc30e0e6b496262a764c49f88d1ba2ac2c66e818328dad1ed472a62c69f9923062cc638b12ce6a9f60d542c29c262628c31aa324b112e36e69c5196e3162caad8d53353b2ae0ad98a3357d0c51ca5b8990dd3542dcc39a73254f0b754d0f062845cd3b0aa99a52ca6497d0a9992a386498328e55815369dcd1e44684b9920d356c9fa8e6a81ba8b95315322e2e43a9967284b8d9a2e54cc506e82a4971ba6598a648d50d9b3a69c5a4c2a2e54d650ad1c52fa08e72ab63554730d4b)
(k 9 18 0x15748c5b97e64c5a4beace2245f438861b4a0ad28c468bd1aa2c4bf1e1224157326588b95e56906a92e53a962ce13e51d4b0b398127c5385330c558d296e6e8c998509197d2e6b3aae9c8539670ad30c1f44b856986a58bf16e2ca35a594be97e06f5dca3065c919b325cab8a70932fd4b30c5b9ca16e2e416e9f8538974ec29d4b35ad28518bf1126e9aa3345889d9672be2dc619530bb9ad4e4af8c327654cdd34d0f06596e19a2ec69aa62ee29c2fa6cc5f4b496eb39a614669c1d45a5652dc65865b260d497d3765a4c496e354d32c6b3853c5195b43d833753b1a503cb3eb482f443b062dccb0c90c519f48ccb98e08518a5b8c7334b386a86498e5f8284b719216e324c75a410e24cd518a2466242f97f2ad873753f03c97d31c5d8c31a69ca1628e16226253cc75a43288d025cf096959c878b289760d3b0539874c4146d3b0654d4b1d32ee48d470d34e4c30879630c992e2fa5a56734c2ccd39869d93f42c13f166d08ce9124a89110f05ba7631ca3b066b457c5989728ea5b4a16e53c9c8a38a70792dc9117a0a22f4b9734589aa16f4ec6386846859d13913e3c8712543861e8b18c728c38982276599aa28e31cc9018769c4f97728d0f2c69d8b99854e4a39860b70c31aa6985ccc397d4e443ac69d86192333e34d470859473553f59c13e30421c4f897182c198654c08127cc351c30a54cbb3254b374fb)
)
)
)
)
)
(br 182
(br 163
(k 7 20 0x668df33eb09671890db8df1b7584c96b46940f625cdf27e25e758d30a10e648cc31de31c3bc9f06f8ef324b716415b1cc779be1ba34c77992368778732f4c55a43b51b06f8c945c758b103326fb7ab49a71da09d30cdd2460a937ccd3143bc75a5eab804caae6191b0f61696044b8a92c59f0d28c15a49f9c9302c181922c45e92e1ccc0ad2979d605f91b25e758604c3375690e11ba9f9f65a84fc6e8973ec768ab8fb37cd5)
(br 152
(k 6 16 0x61c126639aa8595716e6e8fb1ee3bc76859c6a95f322b19732d23ec246639573365ccf71860ab1866156937c5e8ed1dea98eb)
(k 9 19 0x39e648df1aa42c624c9afa57c18731e5dceb1ee37d9322e42c31257d63385690ed46c3547b8bd0699da3857718716a25e57c7d89f3543dcafa2e6e8af8fb3ac12f57ceb1de37c1debb86a98357c37c69a1659d0f0c79be43cdd05a98e59c698659ba3b52356d390e123642c3846e8df5a42c47092f1ba25e2fa43d673141a6b392f0d333e3ac9796ada86f88786eb1257cbb8f2977312385c10ed6acbfb321ee5dcad97a6a86e8df0eb1ba7b83dc758612be6ea5eb289786990f665954e5570384b518ab495f54c3ee63d630594b8ac655cdd1620c92d6264518bb37431cd53dc3426e9863b4778eb5cc157182778e118f3745dcb11d61771922cd173dd7334c594629771aa0d089717655d0b2ee6e8ed0b79b318abb9de6686e8eb30e3bd2f57c5dc978bb99d30ed68648dd0c33327584bc638cd3326ea162f4c505e9ee30caf8d318730657cca8c13ac6e96ab4867c5a8c738455ced14629e59460caf9912ca589d616f195284b49922ae594d29ba45c714e11d52f62de5fcbdaca54c13e1cc6e8b917a26cd355cd53dc18a638a3055cb531ce142d2350c3bca18779731f60ef5cca1aee1a93ec879ee17e2ae6e8e11da61c9f5ac3342cc27cd53dc2c65accb0b58f732d572e66e8c1ad23b4778df2dc1955dcc4ac255c18931c5eac2312ab9aa1651c2598ab2c66e85f83dc2e6b097ed282fc4390a3dcabb921ee5dd6f3242d42a4c29925885f8751622c655cc396a7086b4c189f312314bf3b4eb07519a354624bb8639aa55c599ee0e119a659ba3b50f0c70f70bf355610b597e19530a5f8d5584e11653123acdd3ed23066a1e32415e5a98e3220b32dc55906192628438c527c18a6696716518aab98e6e85e8c72fc43c0fcc48b531c19616364c4b9465bc5f98e6e9aa1ba7d8638c498f102b48a78813ecdf42d3f)
)
)
(br 178
(br 165
(br 112
(k 7 16 0x5384e4c49b10df1d62fc334f729455cc385cdad1f4c0992418204c49733dcabb1606f0b32ac6e9ee30db74bc2ec658c29b73025986b4c098b3dcabad20a90d3614f721e6eaa614a374a985f8cd2cc16a6e8bf18f2ccd318632c5f4df45c614ad81f6374c317e7596929ccb8538bf55c5a47299613e1633aca734cb385fa360a713e5f4dd45c30c6595b43d5f)
(br 106
(k 7 13 0x5f88930a1dcc38b948c6e830c9f06d25c64424c69b264fce53ec27caf8c31ca2fd0f0312918c32c67289f43ccb036a463745d89195318b2ec9f0c109926c1729195334cbd18f19d17a614aba463ecbf1967b864c6694a30a2946f18514a19a619663262fc8b859aa621e619ca324df)
(br 139
(k 6 12 0x18725cb484d8a31963159d1320c51724b9862d2538316c79a630c52867569186729de17d34c658a51567b8628a50c2ad2284529020e55f4409630284be94a62850962205852d2619be0812862fa204df69cdd)
(k 9 22 0x2acf71963662acdf1a60ab6cc4d8cbb1655cef01873526289936e5992e13eab821c4bb0e55cbf3ac8d84284087d10e5d8a505090227c1dc614bc8997e4db966759ee17666814e26c1fb0a5285392e56c358ab95b0c398b28c26cab25ca91430dd614ad9690c2ad2c59026f829c5d86f15650cdf0ab17625d5319a5ccef4bc32c4f89717e09732c27cbf3ac66827c9734c2ae3792f14e2ac439deaf8528be9a92ce4b8cbad207955cc398b064a5e092325572fc6147285bc47b2e61c6f18728cb992e1722fc509a766c2de4bb0614610e5f94e75860cc492e29c2e2c096955ccb09709f21c539672a618121cb39570b3182538bf69c3524b98b1a914e9795317eb98cb3746680de4b8bf34e2c669ca73acd30548b118ac296918225ccb9671a754c28c609922d234e6e9672ae658cd43c021db359da7614b48a98518c2bf2314c5b0e18b30e5186f25c754d18812d256c6eaae978b4b361061bc628f4b162b6375872de2b6d3b066f811e97b660eb2b6c38a321cb985718711a34c668c11925a4a70e51812d2b88c09892fa65cbc92f30e37aae7798627e2ec5c4c38c118a3740ba4b818ac999d25d8717e1764fc548dd17e7b840aae64828c409922a462962758c38c510e3365f9ca2ac2046185198917e728f71562c50f48c17c6cd531860d62fc64c7b85097e2e470cb781749765c5bd5732d23061cb325cab81b12649313e599ee3bc036c39572fd2f04998b18f1462be63c930c7a8655c6f25c0fc508971964f86ed572fd2334c2fc519630a11722c4b48d394665986758294409866680c557c5bcc3b0a6f57d11a2d4eb0eb21e5995b1635a461c2d48720433a5a591169614a50bf02e9962e421cb498a1916ccbf3ad23394bd)
)
)
)
(br 161
(k 9 21 0x14e31d692ec8d81423d662cc992ebb86b45eb6e75cc74bc0c76bd2f60c2bceb8c53069d84ecb792e31d733ac0b897228459ad2759ee05e9ee9d99642c5a49f825eb99667b8c30508bd4bcb99d632ce10f718e33a3144fdad1b42ac25c4bd9d2ae4286520460ca999333a42c9dae26f8d508bac61772725bcbb1532cc6a9173dc28c619d62c6051986334a51972ae31cc937c6446b4cd32c05992e31d2f276648e13ac0758af194d691a674c922e2845a8a53dd693745a40e9ad2c88c13bc708a304ed695dceb0304cead29d9ee6488b95363cd30ce9d60549923845e9d63942ae5bd9d3bd9118f03f863b3a6e8d542c8d855cc92367799a1912f205733a6a49718eb79d60eb1ca3ba6e98e5dd6322e3bd2f57c0da0b2638af17613f5e4bd1721a62ec5cc2b9812ae31c5d88136a64917374f709714e4e427c5bcc914e2d232e2e45099232d912c427e5bc5cc408408fa5099d19d2ae4fcdd324f705e9692c4c33ac196314638c33ace5063a7e55c1fce542d23)
(k 9 19 0x18132a1beb1b2260cd39772ce07db263dc3dcbb1d6418b3a46326624669a61dd2b65acc92163846f86e99a0c164c2f5893dd6904097d2ec152648b71aa6f8c70709ee2fc639d657c18e3160772ec6dcc398ec99d616e7d8cd07d86392e61ca30c710261d6337cc918930e2fd0b1871be31c31ceb07b1ba2fcaf87b8bf18e7590b58ce15a412668cb19d60c758ce11ca3551b4bd4f025c5189f374668e50409926f8c722eb495f07d96e37c7b8528b89ba0f7624cb897abec2ade0fb4bcc48a796f30a624f75a53b54c193324d19d60b4987374ad90685aae2d22d67b9bb3221be31c5fb0e6cc0c7374659ee3947d98764c354648c70729963dc70a1e3ad83028d0b0bd16e2fce51aa658648bf3ec75a461ee63c8785acd29ee6ecb38dbb221be27d8764c37c9d90b13b59db30f70b59ee3bcab0e11de5bae61796dc4d817e64aee61c638f73ac85a46b08878df0fb1d6918db9832d685ac60f721e5b859ce51b73ad230638918cb106b399137432ce51be85aae1c737c778c89830ca98731cabad209930e1ca61d8331d0f42c3222ccdf21e25d3b13b0c18a321d0f196b3ab69f8708ef10b3ec3ad230598dd34c918918bf9ba7b85ac1b31e4cc9863847bafa6e90f10f1ee91ace05297d30c6a9be3ad2f55c2f23bc85a5e48d5f167057cc71ca30d8325e858ce8c396743c979be0c32f6af8bd1a6758ef56d39)
)
)
(br 198
(k 7 19 0x31e1f637d5322e42c57c4bc0a517a63cf73855324630d692f69d8a99710df30c858ed085ad254cb1a76988354b38bf2161eee682f53b2d6c89870708659d63b5b548d611ba123585694fc1f637c708b51a63ac694c88b54fc5eac23753903755700cd6cc48ced55c2ad61754a935ada8759771ba6b5a54e4b8885ad21a62f476a6216a2f47545e8b52ce5a4e11da2e2b7a7665453cb09cabe943)
(br 156
(k 9 22 0x385772466249794b56c63d4f1230d50a556da13ba6b4624eea9e3ba6849fad6d284fc9d9833545b80c39ca6ab22518e142c6182d66a9833dc628c31de37d0f10f34c18e2f4f719642c204eb15a918639771a63bc91ab60da9aa7b8eb1a517a3845aa2e1233544fb2260c61a96b08dd0c59852fe919871f632661c0c3295851ba6fa2e14a4bcf71a730e0df1de385853268b81c2539d643c7ba46b088b92f5cc61c45d851eeb780a1166294408e137d850d3827585294df1c26e8f745c38419c518cb34c7ba46b3848d9921e42cea8b906f8ef0df3b45890b1611de5ebaa2cecc97f314f483741c23add51da918b52d618e37d0b2a5b50bcb32ca83666188912e66d6731214ea59770628bc8294ed152234588c3644bf48c6e94b14b4bceb052ce5834210d672c672ca5b663c9866e8a59a66f8628ce84488d34c5ab2237c97a163bce555c030ced3acbf3946e8315bb2163bccd0e51de42d2f0728c51966982f410e29cc30b9624979ca2946509a17f32c25c778a73959d0c596139455cb09a6629d60e530c559baa5abe4ec0e55bc5ea162162167d8f718a33430e22c9798a384a59be528ed028c859ca314d321e3847baee06997e3155f25e7587296719a3dc0b534c758ee3ec469c228cdd53d7d)
(br 152
(k 7 15 0x6f9231d63b448c46cc32cea58758ef57c2d6c18d334a9d83c8b51da0f72cea59be6055327e14b3ac9d8a59a63eca983bc65d4b2ce728a59be3ac9d9862d6294a9a16b4852843cd18dd152628d1985294df1a62d25e8ed0c512e34cc385383c861d713acdd0b53ec6687d9a63bc6f986057ca769ceb1be76a9618614f37c56c6f9a63ed0b2be5ec769634ec1f61ba1360d31d322c6d0d3115691526f98a18119a34cdd2d4c30ad9d637ced51d7d)
(br 76
(k 0 0 0x0)
(br 184
(k 8 17 0x18728e48db539a147324c51a6758da830658d5b30cc537c32c6f8d33b403517ada85498a758f72d54b27631e62ca78690eb2f4ce8c58c18c32ce45d4b0df1a61bebf82958153d4717f12f53cb1a76da83c89d94f2966d4c514b2b66059d69428e59d5b2aeca87051498a6d46d4bd20d1026e96ab4837cf71de3ac7690b2460d319230c7b8628eb9926f86f8cb1ee6aa2e3ac34e5fceb21e3dd2352c6c4e9923366af869d4b2eead8859b32463ac34e759671aa43c7d8f71bea5a9e0d50d994a649be322768ef54c694ad9632a60eb3dcb39234fd3b153058d6714a5f4c937c7589187d8c4ace42c778f754c1925f4529be58d5b4ec193325531a65f4c7923064cc937d1719d16a2c4f718b1a6304628c33bc5e81669799275a962162d6a796f24652d3f5a585)
(br 190
(k 9 19 0x3263ec0bd2949f17231418e204bb302b19d633461464cc537c728614a51923125fa1634e7ac4b837cd3bd6c3832461830cd33945a83ae6f4df30c7089f1ee52b0a11a156224df1ee384b3028ce518a1b369cc31922acdf56d170d30c398660c4f9d60d8b16342c39866258557c23420455ccb05397a34cc53ac668759c243c2fe709ee9181de37cc31c20f201c4837043133a6e4c915f16270b0a1851866f8e11b432461812e6d52f324619d6336624e12f4a50b32b617a45c7d95b1d6708e08758ab22e619ba5a81f637421ceb65caba5e1d6af9230918509a6324eb2f4c50ab8d1b3a56d5f33663c55cce8cb8e13ac55cd32b6918658569c22e41c22f59d34c77a2e0c08e658c5a986979cab4a9618335a7583246f834db52d42a4c507699d30e6185f9c2729d634a75461861b52ad85e8e114a3352352c1be1d637db50698c33ac66d5b3954b19aab807316a7289f52cc38c730c648a58b7384314a589786e99967cc09860e664c3945aa96708184518bf2965e8c3102649d60c31462dce51ba09735a5f9930918c9186cfa96759a632658453ccf993395170568dd30c30ce129e16220406a1cc578dd30c7d9ca52853c6d1a6664394cc82fce51ccc318e629be1ad1cac09de0758971b73baf39bb2f23ba34c6e9be694c315b1be1cc67567384e56556951c12359c7b8b399f2de3f8c998561c3ac6fa5e38212ec180de204c31c3102648d337d671d63bd5b0bfb065ec3246e9ad37c778d30dd1de324708bd3340a73946e8fb192654df59d475a53b)
(br 188
(k 7 13 0xb588786bd6332634a919ee216cf96719b33e59cd6ad2b08145893a235448cafa1e3ba22ec4b2659c3dc5096718338ac9ad2a5858dad33e3dc0a73ad233061ca28d1752c6b49f96b5a54f18f1a159cd78c990f2ce3056954c35aa99632962fc638c30a795f37e648c318e7590b1933bc31c5f8774a517e30d4b37d2f)
(k 9 18 0xdd31e5acdf0dd2d628c6f9ee1ee31ceb0fb1be0f72dc4d8eb22e3858f037ce12dc638f722eb5b26246354117355cd2fe246c1b261ee87858ddd36627cd6ace21e3acc889722e6ccc30758f748c0a2488811c28b83dc69a4645d916246dc8b9870fb59cd9abe38a0c10df1de97a2e65d8f04ab1256d231e9091b2e45d9f37a62d831ad10e45d5f11715b38e67d8f1171d632c45cebac6c186299d48d9315f0648df30d9731e48c7ba1e1b73163dc62a461ee3ec624cdb163144fb1e57d675a413ee68d6ad231443c6987dace66c65ccdad2af864c62b1e979a16054b0c91f60dd13e7d9c2176638e505d8ad14625cc937c1c237c878d51815fcf70d3b2616ac19632be8b8658f70658b33843dc529be3b4af9921ee684af8fb645670df00a25e8b834c6f8bb67c32c6992365d931ab1ab62c37cc086e61762d972de7b90f0fb1f51927b8cb1ba3046faceb4a96a98304f732231e48c60b121929786f9235ac3226f8eb1865accd8654c931e48d6756cc18c49a519f2de18a4a8c15a4ad87b9695ed6115b2ce5bc97abe12f0d30eea5e624df59c1766e8df17a0ef176979927bad2a9863cc198937cb08d78192979be71c878c78c93dd6954ccb95f58d3b0c71ee3ac6e8c12d637c8d8152b1a1e0d54ecc49770fb1aa3bd0f3dcb38c98b19c216742ce51de36627634ad98d09b52ad633267db22366276c9b360d9b22b597761c35a42c6fac6b485ac34ace16a2b4fb98904ab126a8548ad16a2f4c71f71aa649ee17e8585f99617e31c628c93ac76a46b09730b79871be71cdb837d3b312b3ad2ad8b48eb52d3f)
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
(br 118
(br 182
(br 106
(k 9 20 0x15d4e4b8aae32257d4f2ea18e28c3345195d2e2ab9611baa38b8a862824fca182ac5bc9c9932624fcb717e4e8f104f82293a1f4dd0ab0fa789823143c421c4e8b25c4fe932638286504ab31c0ee54c5598229c5b9a61310fa114c298e46c9f9e24880a72444c9a6c88598bf0d3114f10890b2274dd11b18e34c2444e95f3c55d0c71a661c5cd931932ce78ae2ab8609411a63c437431d23166166698788d30624d85c8dd1a65baba13631469b0a519b617e15d2242fc7916a668a333c1574bc558c3146598ae82cd471565f8a19475d4b38a393f2ce6d80be59cb3326136a9b325c4c2b3605598e1b631cb317e2c8ab9635c4c2b227889893f0f60624fca331a0c54fcba96f0a31b61462fc1dc9d1922b49b0a31b662aba0c4c7019a5f97518659c891b6ae8a3172598c185c9b60db18a638eab1a9f8aeaf646d71504df1b32ee132cc8d9851aee698ae99f30637c8d11b06385997759ccf99e34c5acdb57413e334438db18eb786dad6b08698db57c2beaeae2a086e95b2ba2b627c574d35dd5919b3225646f862869aba2dc2c9b6ab8518ba9831b6ae96f0db5c5530db2d63125acaeab630434d932ee16131a46d6f504b8a9e05b99a598a30189461662ba518c13ca5b9b61b609936cb198a2ccc74fd0f)
(br 90
(k 9 19 0x28615a16648c6ea861231cd4729eab96f091ace2fcc89591122ea66cb38cb08abb8678dd27d3909c95230cab943061b8a6054714728658465b060cf57c7888d87918ea386389f50c5bca19391ad30ab0a82ba82cc63833c6b1645fc2e8a319e5ea721b712eab97551c9fab202fa51b4a32c585955dc504af98e9c85dccd9912be5653927eab856d392b258cabaea51c234bb89f2c2614ba939304bf062a7205e8c0ab66194f3069c9632aeaf98726232457d4328e19e2c2b7872cad97f2de57cc70c9b4abba721e757ca19475d5414bceb0b0a82334979672b64c4ac94f0978aa2fc3849790230c09a32cad17a1962f4810cd30cc74e425e6acbf8cf4e4ba8cd25c53cac8cf28c19651cb08c34bc2a4d699a5d43aca393129e504438bba86af856d415cc33cb38cd3c44e451ca7a5e30e51ca33751b078897ab69c95f15f50d633fc57cad96f1d628c33cb71a51770cd14159cdb8b996b5dccf1d6ad8a09e935ab08cd8c32eeab8b38af86e9ad3322cda55dd594e42ee64d391d648cab96b53c46cb7aa60bb8c16b4668b72c656cab95933c639834fd0f)
(br 198
(k 0 0 0x0)
(br 186
(k 9 19 0xcc85c8852ee664c48513aac88214ae952204791bd2ba6290897710215acc85dceb1be629e218e3923adad1a1326c28919770c19a330a3db4207b37d8957421ebb923043c6399e48da717365c46d776842cccfb12b5833a79d230d35ddc90d36841666cd6b37d6706d90f18e6786dc63b424e4eb0c31563c4698eb5dd5f5040d2aee6f4853c43cab20c528c19e8d9913342362ccb72ce31cdb0c732c28ccf90f2de7782fed09913345185196718a6781b68799159c51b0a6faa655c3acae836d1b0569c9574df11b5ec75a821d4608568cf8eb1991b6c491b2a67895f2baad8758b718255d770eb2f27fccb8c72c22b52351c3425dcc29730c71b640279ceb57cb596728ea0a5e1235ec32c4d8b33ac6389912319a5c83ad4119a0c10db3ac699e21d66b478a8242834c5194212234cf1314bd0c9b42714d48cd34a0a2284789631d65dc2145693948dad2041b6628cd2a41d6504afaee2c6c981b6334a955d2375543)
(br 194
(k 7 13 0xe298918157c1892ba6d9672b28d8cb0db2b2b08df4fca98604978a30df58c60d5d54d310db2d63526e52f2a627e0ea6ad6f58453ccf83a91b25eb79532c2c486f8b09b61c73127c4e0b7a684dab060e18ba6faceae8d08428752f6d69f925e0755bcc3b22d280f6ae85199f46cc8b1261cbd92f75541)
(br 98
(br 202
(k 6 15 0x5cca39232b2ae89fae205f8db164dd62456872557211342aeb8a0b999f43c91a7e55d612a64bc5c4a393f312988b199d2c22b2b8a860cf8c3574dc97d0d539)
(br 226
(k 8 20 0x3121964f8a398654c1ba9c8990e21d45089c8ae971504a990a3425c4ae9821de4c43aa6e95d3c2152dc97d624246c48f603ea3650ca92e21554118654dc90374a90b62846f90a21e70cc39c9372de95d1743d2284a92e20a1504afabaf28758c70c748caf87349f33630ca9a1ec18518509d637c5c4c16b4db15d1422645e8a918f2ae53ca38ad842bfa37ce09712bac48548df15aa086f94127261b3e0df1d61be804d2ab645d391e351c9fb0627e1be305616b4bf14727e059182508f15745849c8a12a4cd0b7897214668142fa8e4b42a08348a137455cc92a428c1486517228455cc92f52f)
(br 210
(k 7 12 0x4fc51ccdad6262c98df95f5fca192f11b2b22365653f25e2b2a1828a82ce8324df15d3045e8a919b2e2574305ad36c08d2bad687d2e4708a93344fd590759922f52f5843042f4eb18e45c30cdf0c32fa186e494136c3843a87d12210f36c504df2a430ca0abac186d8488b20eb57d5d0bf1b65eab217e1ba549414bd39)
(br 242
(k 7 12 0x2e22f4815410911b6182374a90788dd624bd0dd5c43759d048c991225e82c6c4a7254c97952504857544e455c9c8548c4a72eaa466e430630cdaa728782f5471590ca0f5395f5bd08048d3040f2505391825496133455ccc96b2c26b42b4ea9393124c54113157d5d)
(k 9 19 0x50ca7b92c4941374f09614224e4d08a921d0b08ab9f962497b0e5f4a9b9233a4e47917d565bd0ce9992a4ac96115428e2fe5c5ad2ae5dca7b0e246879732620b89a121eb58c1a36cea8228e5041d6a0b061526dac21a9504505834e43ad5957406f91a3c4c110acc9610778df21e468b95745f4b08c12a4cd04fc549828d8cc95955c4c95d00f6ae9ba43cdf037d4746c8796327eb389faae50c43c2ae6e96663c6f9411411be9f8a0aba6d82faaba8e1be5cd3f085504bf0598429532b64c563374a0a5ec488d8df1815f436c625730609ba3c58719237d3f0dd4bc5654306d8cd46ca192f5059d08d12210a0eb214469ba2c8de8095bd5f4ce9c11671232ce5f47b1670f6bb82e88a31e4f8b3a5e6e8dca11504a9021c4bc518e6382548e1214dd2b20c49526e97d2b23c5bd2f460d008ababe5cc804e4a11504acaba9cbaa15736c7f9cd16119f55cae9592a62aea38df9894e497ae6091b5a59c6da7e53ca9a1e17155cf085cd591529cb360c0b7aa39395f45841b66859d2c22fd5d15d4e497a8214727e50410a2a4a198f3741553136c2ba6f97e0b9ac66e9414bd891891ba5c4604a92ba60850c549e211437c9f837d5d3265ed4125e50cdd37ace8cc9412ba31e2ae3c59b2be37a8457d2115056719d17d664aeab20dd2a4845414bd397560506f858c851229cb920788df755392de4fd5919a13f2c64e5c13323322a867c25f00b126655718950cb18398eb0aa2ce4bc7355b15f6e4792869c8afa82ea85f4a09be28c348c1334a91591b61d47243c867a725489f8a90609529c83eb3a6688a0286b190ac49612de2cb5a1bd2ae428c92c61573fa10ab1b12122d483fac490a32601078563624a08f16b5d52f5f5)
)
)
)
)
(k 7 13 0x35a0cb50ca3957624e2833e43de1585a50f11a532258cac8f16b53916319254dd51571be58c2c93f13f1a6c392300d48d112668ad34a9cb322861b6c48c4953714724c917328632481163664715a515ab881b6c38758db5cc2b5234fc2fc6492351c306564cd4e55d1891611426447890f3346e89f86f8cb286ce99224431)
)
)
)
)
)
)
(br 190
(br 186
(k 8 19 0x694684c0a96728d28b1a96b88d0862832c5bbc6d28ef5843145eb52ae852c6f9d633d59033c8b97b246362b398f0bd61c34b666054b14b2e26655966c1176ccc08678eb37c6851b52c52c684c0b6a2f6d4aba2c22d457cb0b5e6f5596b42362dcae9a648d77030cd294262836b0248d890ec86295f0bd95f3acb5584c9a96978d68c59875ec778c58619c71fefb8d0b0eb396f06198948c30cc49d671d5f17f34264cd68c492f45c7dd6758c6f4ce9611616b4c089797f665592ba9c80fa67462a8e5ecb390f5846b469c2d475b0ed987dcb99bd38e53af63bc36ac49971be0d348db359d4b2de5ac2ee7559734a31664ccf8628bd5ec51cef048cd9bb2629b52eed2ac20ad1522e5b317a2ce67cbbac2366b9b425c4cc98957541)
(k 9 21 0x6f96e34d6708bb1246c4c8548c94227a56152c9887058953c28c6da7616b704bc8991e446d590d69a92821cca108d1862cc9895a11a4c814643d4b0df28e5fd6718b30a805592b421ea595907b13ea39772651b07f95f21ea5830a45c659b6715c12826f833cff21e1d6614df34aa7837cbd8bf03266fb16264265e5095d5704d2a8ec48504df0df0df276b38bf2b432cb391b6244c8c19931a767cbda8eb583a8389412a4c282ce6cc5997b22e6f95b1d6276659a627652cb3a1e18e918d204c8b91225191b52cb38919b62fcbd064ccfa96bd8a5b6651cc4b02b081c45ccbf9976fdb50d9b7e51d611a1402ea8d4b125dc27cc4a9eab829e6db4a1230f66cda13925646e881445d4f684acb7e2d62fc0b9684e4b66b3a82da97731217e59da94e4c51672fe55cbb8d2ac22c22c2bb9934ec9883b2d09e12b2724694e59505051b2b428248cad0bf51d6b1c555c35aa59321c535a568328ad1ad0cafa9c5704504d094f615890699232b4684811e2264314cd0d32a408bace6995a335794e429651c4c8a394b624d4a36147276504619a62fd6116106f5e552d892ee53d572110a9314788d695a9c97a0549c530a62b120a0952204e4b6a9c83c4919c96d4cd0548491228d9571a51a62fc5bac208111232a725e86215a714bb9892d61932b63ad4b58445ca3aae17b1d651d612eeda9a918938a6a452d6136a5dd4f061ac25dd3b604e5)
)
(br 194
(br 186
(k 9 23 0xdb10e31630cdf1963fc50431e48ccd97f504b8b4a1be3bc698f29d6d98c5af62dcbb836c7fa826445dd7b59d612e619159c32c6a8db04996e638354431de25d0f18f34c0cb21c63a3675846cef1963fc3068d9d6bba82af83c51b5ac6946998358c0ef2be8799313ed28bd95f1a6744f10c196732e12334ee8b163a2b19e26958906ec910ad284cb1a72d66f8429aa2ee33e2dc2f4a132c5bcb59be1b68344a9aad2874d6775452cafb8a2d632ec18eb1a721e48c15a315d931c75b6634e37cc19e72e6cf8cf8eb5dd9919f7c43144a82eed29b33144a942675d10698ef43c7f8eb0b58db37c37c6d9aa1960db2445496648c759ca1be52dab6cc366b397b2e6cfb4234e60cbb8d39a139eb7ac2a0aba2c261cc095f56c1de0b532c518df1aaea86f8d543ca71d121e355971d545d59045c519e2d385a8b3abe3bd6116734e25414b3546591b1d1246639b60c359cd38b38ba6fb6606790a6a843d6737d8b1895dc69c1a633d1b196bb9de1d9362e99bb046cef2557731eafa820df1a6d3ab2a9816e36eeaabe5ccc996b2cea0875875abe69445d7b1de18a3bd975643bcb0aa6979a9)
(k 9 17 0xc51662dc61cb992310f52caf9530ab1461e448a8210f57cf136c8b815b6cc5bb066a4d38d3acea08d39932cea5822e54cdd0ad0ea314f11792c669da50baa5867c69cd9afe0e1bcac5acec19532f6a0b1261cdf0196324ef1d62e65fc6399736c6fb06a09c90878eb1e26ccb98658eb5dd834fca78b995f59c3bd590af8ff3c457d670ff2a634eb996330e59ca3057d5336e65ccf1de36c57d6743d4b46c37c65d832ce5dc1666f8cb0c99b643c65d3b3163bd831b33161be28d872f63867f86f97b2be87acea083766d8bdacea0a620504c71c961da50b71b331c59d0f1e2c49b60106d3b06d2865b12a08f137c77a7e1de4ec6f9732beac8a0aa6b58778c197718e3063bca59671b6314cb0db2dc1a6224db2f66a85b90f14b3bc7f92a0db296e2834c62ba2ce870cb70a917afcb7a7640bd20c2ce7f5a77e5bd33ac4bcaa089d8b5a8207fb4ea09a12eecf98713b2eee489d94148c34e43d893427254b69561)
)
(br 198
(k 8 16 0x1de9f9612764e4504469731a602dccd18e9f94f262374490e28d8a08d316133a504bd1412f26d4759722b26d4dd4e5a515334a0ce89515a1950f5853b0b72ae48d3f106ac262437c5f9612b5413940fe96b695611a4ea8568b394f1c136a6e887b4a564d31961230952ccd309557c2644a9ba1ba5b9b630e1bad29be34a584754dd8353908d993755410df0dd36caf99f1a50df2f6b595f4ecac9576742e431c6e8cba826d8cb17f3166fa7e6a831c67b3e69cc5887816cef644c5aee143322bb98f57c57c50cafa8217e978a096a1b321e69d4116aa9ac22e248d572ce58c5dc3ad5f5643aabb94335a1c4c79a91a95e4754af9ad564b09674e575)
(br 202
(k 8 18 0x665572e2584918b990f19e684cc87890f12e34cd284bce55ec6458910f1ca778779020ef18a764d498e5dd9956d3909b1d61770b55bcc89575852350c3548d82443c9aa0c70f2154349aa6e8a136c658659d637c5cc13e624dd17e284db19637cb7030674d772d61ecac8db2dc55a1e7781ba6d8b996e59ccb97b354779771960b986fb4e6f46db4a87836da548d614ec334ce8e512a1fec19731b556415a2acc506d8d356c5ecc48db5fd230698c7166315c11973125fd9d61c34c758db5ccf10789a93b2244b098a79434c6292a27418aea8950c50c4b96953911b24660c43d3b54c5ec69832b522eac59972fe312704d48d6b1665cbf9ba5842ce2fe55cdb3552351d5d)
(br 186
(br 160
(k 9 18 0x25c6397b0cb2d454d0f0cd2ce64cd78b38b72865ac59d5308312ec99be28e698a596743c5ccb08584c764c51c973fcb306d90f54c59c3bcd2ac20d5575470e6b12a999ecf834c61ade61cce9a3306644bd973193306a19891730a139a6755f0db296879932c2d99d615a0b0b266255d2866397b12e19d28e54ca19a531d9f19f14650cd3034db52f6b38c89a32fea994b2c2878eb48c5eccb9432d654c2f6b09536445759d0d698e12f2cc438cb37c31cdb0b743c69b2618954cb3b3e15d31cbd8970c896717e6db3e34c27269a1e91863d532d665c14737cc79e734d6733c2f6126d990f584eb6f4334284db1476747f8d387799351c1a65ec6a8ce98aa596159c5857306f5ad2f6a3971312ae8354d19935756b0519be3bd530ae9532dca3b5e678314a31aa1892c2b38c4aa6698b3851c9f17226c5f8a7354db15350c50cff48c18ace89327217e4bc4b849b2643d613ad8b1612a61862ad5f0618cf2c2b38c898b312585530a115a2555f34c1d519a67d532d657caea3615f2ba25cd361c0cf57ca39a62dc50af65bc05192e1e4cd1865b8ab1a6879de15d19e5acafa367f850c2857f21ee699d193584a395d3ad77)
(br 174
(k 7 15 0x19f352639aa918584cd18a254608d552c315591612b2d69770d9a960c52968d86299655c9f1832e257c171352ea86934cafa8e6a8e2832c6f8c12b5a13ca18ad4b125dcf10668d52b664d4b1473529184a86d9472466a4679aa29632c314cf2b2d69e25dc79157055cd31965689552cd48c554c354352c489f2d61d6628bb9a6788d49e53ea3a2bc8f215f34aceab29c891837c6595a7882bec4a96845a514b16e4a80ea758db3c46f8856a4a1)
(k 9 20 0xd325e3acd68314759933c4eab122f2c182d4d31b93142f678b12b3843cc730e5ec16a2ad0f19661c9186cd0f34c0cf43cc39916757b152bb8ef2d63465ec5dc628711362f61c4629ca78860b32c4ab610f5e4ce99131268443c698c134a12e1fe43cc348db317b6bc21ecb9a72fe758bf96771c3aa7591758c2de43cbd84bc618eb352bc9bb0e2db862461b52675c731c3fc87ace0b50ae5ece513e35587030d2f6dcb38cdb0e625810ea82d9e2ce83ac7790ee6887b4abbab6af86a878b125dc3c43ce639872966cd232ee1811a62d4c30b527c34c43aee75abe5ad4305a8cd132f88196ec9473acbb9dd1dd18ae8b9a18a7359d2f219d314d2b421aa6945083c59d56c57c878d55dc18627250cb534ceb2541325a97917b16a1aa175cd10f2863acbcb5a4ac220cd34c12a6697e43c34c7f86b5cd57c8796a01be62b5e5ddad734a11b40ea19e4889a0d44a843db53b24c8890eb34a1961d6678db7ac18269866ca59b63fc6997750c22e698cf5ec5e4c7abeea86d47d33a074268a50a509534caf8d2668668db43cf10a19d93a2305ad37a342bc8e689518a764a3b4a5097a18214b6b4cd92f1f751cf134a5dc1532ee628cd1441be4bca11b456c9c982e68a59390adbea304f1675995641b6ab845d430a19d6e6845d432b65a8adb4aa585fc34a60a86302bbb9a3c55f15f2ae87ae20356d4e6858c1ab6a1b632c7d0a914a155cd0c710a2e4d55c457c2ee54ca934c879ca06a8c52ee6990f69419352c9912317e5c8a386a8eb52da521eb881d645d2350ca386297b1823ad4b14b43dad14433c62cc899f32658d5304d10a6a857d435dc50c334658678bf1022b57b286a58ad97757cff034cc30f65dd4325e1a92eeaf9234e451d9309f28632d4b3ac5bc18a67a9654d0f2d561)
)
)
(br 106
(k 9 20 0x5ed4b2ce19f334182788c91ba2cc2cc5399a2fd4b2ceab8ab96734a6b53906754131ca581e23749f3042366e95623c09148cc719a374a704face4ecbf04d8dd55ca0966698244d317e31c166254428a3264dd0918d3156638bf1e41064887905392263a826281312544ea82304a394f04a9ba504c51366392312307296731d1b34ca586088d8d33755757c122262638d3166a085acb8a7e54c9d941374ab8bf0624bf9ba638d32aeaf96e6d85ed4b0a99892ce374b8a965cd572726785dcb315658c2346e9412b20a0966cb8791ba6d96e30c1562b45b8b933c6eabe048c5b10e56c598691323743c9b6518b394b25cc506e9a5314624cf1415ecaf98e1771b52c26256733e3126d95f504695590dd55ca994f1792825dc1325f8db584aca7669a1e0ad2cc0870f6264c729645ca323630c2fc4c9b6628504ad14e19e2aca5966182112599b60dd166a59312728b9a615b1669c93135a1e26943c47517b0f2668c952c1a6314989b62cc2b4c73aa1cabda824d83753b2ae54ca782cd6717e16666834c59b863146390f36d412dcdf)
(br 114
(k 8 17 0x5b8df02be9188943ccf1de22e34c8795337c0ad166a9a1e8da962b63ac2b64fcdf2723acbf246c1837d9d0d6912b09393341a636c6396b2364c4a3abe0df624bf91b52c23619a678b32dc6d8ad86dac29d8afa9687830c658cf1a645c4ecaf9b69ca46d2852d5708d2be7f8db21e19a36c698ad46c57ccb01af33c6d8ba5488113227456b1214b33c8d062a96a99be788da8950df236568548b595ae28214dd8b918b694f69dd314fa9b306998e67cad01b6628d361d670ef32eb98d2b06daa720bd8ad2a45cb8a1522e42fc6593912acf8db296d28698ef30664c5dda56d414779462b4a1c5ad5841025e8792721bb5dda53ca715a916116716e2cca917221e19e4fc789be2cc1be34c87ace21e31cbf296fa834b8a568568b91942e4764d6b4a0d2f29773145ec8d92a03a8652f5e518a685a96242542fc548699230ba254549223ac8566541)
(br 98
(br 234
(k 8 15 0x21c758cb29e5ecdd52c51cc3843a2e54cf116743c4fcb194f6943661b6cf8c359cb8a8219e61cb397316751ca98b38a9ae63426249152c54cd29774c460c324c397b1932f6d4ae64c432cddaee2eec4a828d8a59971532ee59da12b219a59ca3b5217354ca395f1532e2e29e5352744bbb0219a59cac95f19332e57d4b67409b45d4b14b48cbb8c5a8e16761da91b3784afb12ab8d085ccbdb7e12a61867da15dcdd043c6f8f2245a115f13eac9e206f90f60cc999f59c60cc98c1b3eb98c99972cebba822eede830cc1b421e2ac865d83505b51773161bec185b9b633aacb4a2be19f19a57d7b5043422145c99a59cd2aeed4848c658df60c43c6face0a9132152a0a4657cdb62539)
(br 210
(k 8 19 0xe29866fd4b3524c49f8316c19ad366ec9315041ec3f8793521a46a43ac15672ccd1b6564a5b421a454bb21b32ee648793525659d2143066ccbb9a92b2ce8e21e260c9f9592e613ea59828d88794b0e5a966f8f10dd19f22c5ba8e0b710a6fa821b6d4b1218b37c65836d1b19637d3f2b233e60c8d95f51c10a0df60c668db7659d38a21e17ed4b12316714cbb42a0ad616b64cb1864a761bb2a44a8853b221e27c659b62fd410668db3052309d8c96b4cfae60f8b5a27d932fe61c244609a117b1de3fc758df23646b12246a08fc891afe72d4752d610bb93b3acc38c71be45c504af8624dd28257d6b2e66d8e9821e21afe5dcafb1250468437cbd8c71e4f2b82282da86e85b8f237dc91171d65edab60c34caf8f103cae67459d56539)
(br 242
(k 7 16 0x27654c625390a39832b2cb9712f60c0ab22f6b8b7e54d571830abb2ea995946c33c6599729e46c1815fdbf3c243d9d62418160de138a54cb89895854b0d48f1624325612d615b6253948c70ccf8ad99d27e4c44e4ceb2e6cd7f17f59c334c5ade0c9665832f6584714ce9615c4284548b962541098a3655c32c6fcd68c321cdd0a9aae4e4f111b272a08a596b3255f)
(k 9 21 0x5cc36835272296d0971033c8b91b52c5fb1254c0cb67cdb296a0852d1b2d62fcb89813245d0374e398b52c6dafe53c60ca598146c5fb5a2826047899a14b1231ff15aa5947272df84fcdd1be4e50f15f2dd890f10cf1392ae6eb164f8788521446188d9572d64ecc911b17e34e624b58dda364e4a908797b46cb58b725456a82ce86f8951e218718e43d6b08546c744374c3282ceb321e29c9bd1c16b42961e29c8e1ad655d8b2b62e64e59f68478417b504df17448cc394b18b51ca0b3ac4bb206d94b46c658b9987186abb420505d937c5b827d97214569421461ec4f8ad3c2374fe98205b92a6e9327059902364a932284dd1e2236e08b5bfac0a6201b4710ea214c49413026d94206d90a5e875264668b90df3c464b5219f296bd9b32e21bec48b90c5891a825fca998152c30c4f95360cc95845ec1be4e59d17b2e6608b933448d831812f60bdb5a21b066854b0bfa96605591532d63fc1b6c397310f306a5a362e65b85dd572d665845ca98c352cc38a937c3cedf8c34e4dd08b91b0eb1a633d571962ae4f8ab8eb30c1bebf98b2c2a9a9629661d0f075aae704bda465ccc906f8ff1d627c51cb89a6df9970c115a2b25ed1b6b41d62a4c115a32d773c437c4e48d867d975acbbb9217762cb9967032cc39235acbbb3a3c80df1a6d9b0eb38b399331665d730e1acec1a722ce5cccb983255a11b32e659cd0b5a10ad48a596b1be236548910852b49c89c92a0ef1e2bfb5acc82146ccc5b3a2b4df5c4075b7637cd69b633e3ad4b39212336c950c19522dcbf6cd61505b5)
)
)
)
(k 7 13 0x7f8d32e64fccd13f21e31cdb0468878c93bcbd99a3ac6e8334ef0dd36c4fceb21434ca58db0853747115f28234ca597962428251cb599a36c75ac28d81a6b09892f233a7885995b18e2fc9195f1d65c8584d0a825e4ec9892a4db2b215f3325659d37539)
)
)
)
)
)
)
)
)
)
(br 114
(br 186
(br 174
(k 9 19 0xbcb423c8eb116d28cb86f58b604cc8c0b6a062b0afa0db3fc6f8ad99e5dc326c39aa788758d557c1b6d28f11f691832c6a8bf14717e518c333c28c26c629e2598a395f25c1aa30cb31fe7d82bc5f9b691836cb32b633c4d92305f4c32c6678d51f636c32c4ba46af8ef43c28e594cf07da8e60c34d232be6a96115f32c2ca678ff162beaf60bf30c919d6a5869cafa9631657cb08cc9a119978c3ac91aca2ce6ccc38bd39a65cc5b12a5afa1a7246c495f12351c6a417abc8cf57cc5947354859773c5570d50f210f6cc599850d397312355c36caf8ef43db3123254f152d53046ca5a1ed986ab3e2bec382fcaf90f0f217aa5b66658b3953306de8858ad09a1be46c36ccb10b2a65fd0f18e5942dc7f9475edb32cc12e146354b719657c778d343cbdaee2de15a614b39a630a31d890c73ec3ec879875ec1930fed09992cad9833eb397730621ea5b66c28d9afe65a46011c692ca6f91b62cbb8bb9996d4c296133c2c4698db1de1bd3666985d34e624bfa8e5ecb98c297357c57c5f96119e52ccb3ad4102f461cdb1fe91b4a1833fc6a96b1b6033e588bd69c334ff31cbb8cb19e858db48cb99e236662c5ec63b0a0ff0f637c4b98e30e2a46f8cf67c6157b59c2ee3d691b3eb78eb2bea0a7234e15257c3d8cb1be0e234cd56940d4abe388d3354f1059b5a5ec2a462b4a34aca8d997b0daa1e28c6397b65c1dd2f50f0ba5ed8568417b59cd1b2a2f4366c98d99c5614d2b42658ca8da8bd1a524478b426a81b3684cface8b861cc9b42b59be1a317b1aa37d67654da836ccb1aa2dc6557b16b2ee52c4a8668955ed973462f635573102d085eda11aad2bb215a174ca8d517a0d32f619e1b645db337caface18e5ed731aad0ba20d51fe33c7590acca8256c15a6a8c355d31)
(k 9 20 0x1532962866c4b0a820f4f685f94b0ea5a852d891b42d2dcb5a1b61b654d0f1f60d8b6a4c5bd50452c32ca91124c425e658b4b4a352448596b4b51f50a81622a45289aa593105dbbe4bc32c9795b52c98ad211b1a6a18cb98b52c6c4085a8643dd92041249114ad2864cd294b2445a48177470cd89311d65489aa08978bf04d95215b30e50d4b24436931134b508312e0b3216a187792e1527d85fcc8abe87a8229610b32ca91224c49c96a3eb9a0d31b6ef92f1972aea593105bcd18d350cb998b2d2e68265d90eb326d6ac24c54131416e225691661572f6b4879157326c8a4612e1e5b306aaf643c2b6e6830cc543cbd87fb4a3c8448511de0ef56c9195243c34ca1946c8862cd318a55cd689537a56d6952c979311232f69c837d693662d2a185a57757c6b4de843dcd5dc67ac203f9722c454b9a3ba2a49564407f43dcd2d298a82668758b72be5dcc782dc2dd775a41915bcdb08142c5bc619fe66a4617e34c87836cd32b648c3fd7b0c543c790d321e62cc992334a28d910db2463acd286d21e5e82465cd8f65cabad2a593106f8c739a3ca72ce8bb8bd075ad2918978951a65a8bb85bdb150cb48af90f15f2a5910b7b2633cd89af322b0a8216919130cb78a917a6252316aab8c986d91748d53262c680c9b7ac098a0d19b33ac32d233141de37c97a2eadb526443fa584ecb662e6d18759733ee5a52f6d4644fb96167443cb48d32ae57c1813726258b6f42c2d3997322c9865a46d983acc998a624af8759de36ab4a5e34e55d5b0afb22584366dbb52ceb9a17b6e4ad8eb1231d658581312c3a961b3314d282a477a96c88daad26c4bb9995057d)
)
(br 190
(br 178
(k 9 23 0x3ac8d862593037c679f736a8595f326695b1068db11d6db99331a664d2b12b19ba31e694664d2b1264d691693ec6a4bc87b58132266499053d5b804c8b1219a1f4c2ac22f2584b4b3a0c79a733caf8db43c5846796a1616f55715756c36671d0f1fe28c56cd9b4a55cc5969674584c495b061ac2664b52aec3a3607a65cad96700352c2fa8896ccceaae5a4d316643d9b1690abb262cd0f17e19d0588cf15ed9ab622459aae5a4d336c19a698598cd16934cdb384c183755734e09755d6706255721e34c6d2d26d8c396160cc30618db624bd8ce98530e698c48a53751737c2b6c09b9352332714f699d65c2d271433cad973584c56941627850098a37462cb1b22c48d39971d63fc8baf60dd18a1c5852d260cb1abe18730c6f9de97a9625e53c4bd990b7afed49b516b31a0759b633d1b11b64c97b3212f3aaa598d6440d3174c8b66f69321775a44c96f6c46b4c185a8eb25e5ec3145e9fd1e11f466b4aa598d5854115f1a60cf316629233346cc45c6db166e8b50db2fc0c35acce8db22e6e86ccdb2f691ace0619171b6c59ba5852f1812ce34e45c375971de978b0b3a61c17934c519b60668dd25ede99e6f8d99bd3bd5708b9a63ec2ce7fa466157b0619fe32c6792f0ff326326709f65a8c498112e55cb0848cc50791f4c291e2463745e99630a3bd2f0b12e6584e385395762d9d3ad4b0d9b5265ccc836645da937491aceae86f475b5234e25c48c5aace65db30d21fec3861c3ad4b352d98c2af60fa5dcd68bd69561037637d8b32eb396f6a475abaa0a722c61a532e2bcdd96e5dc6cc3f8c2b0e6f9675acce8b38ad8bf1852b6b39bec48a095b2de58d2f0b18dd1b33ac1be2fda95ed5d4e418a6157b5853b)
(br 192
(k 7 15 0x37cdb2b659ccfb12236d38adb262ceb59b52ae35a724c9ac22ae32615a2c5577d443cb48b9aae1bd2462658b32e5cc38986e28879696b461cdd867cdf058bbeabb1634e61da30e4ba664cd9b2e1e56f4ad9232d2b38f28b16a5890b4b1233cbd8ff5854b0e496746cda9610af9b648c8b8ff52d4f014f51d9f35e69cc395b2ce6a58937c1fe36c7f2b634e59db35853b)
(br 52
(k 9 21 0x12e3148788d15a13a264dd05e4c597b4eceb90f59ccf0bc8dd67cbd96952c3ea28cb1a962ce0a369c6596952cd6986426a38a396e8b825d3b11711734c34db319f58d6716753d0b15b0c533c13b314b32742a47d36c0cab425696918b7147d4bbb125e547036cc3b5a59cd3326a7857c6db2e59ca38cb8aface8796952d1b0a5b8236c33c6d8858cf69ce29be16352c59c6d94b37a6fb125a4bc8b49791a3624448b7246a3afe1b637c43c1bae09b537c21ee09b51de1ba33e679be56a821be67d69061dc10d99be66a8267ce4b8a32663443cc299759ccfb122d256c598cf2ee8d860c33cdf2b4306e09c9714c4a8eb58df9770679becf845d8b0618cb2b579066986805a10c58b3869af28b8fa9872b659d23035684e2b660d99f57360167d8952c34cd086d8ad48c468f288d45d4f55c2be42c55cafb1610b67d73684e28de87d1ba3ac1d62e6774cbaae6194f0db16648d0b0b98cface3c8a950437456b5ad0b6a077b3e17619f32eab8ef30c6ec5992342ca0b6a725a140a714d28cfb2afe8e4867c6796219a1ba549ad1022b5a16d5d91b579406d8c5152d99cd17e2e9f51cd1e40db34c6e97a31456b92d0b0a3922fc3c2a797f6f433e3acabb1668df538a0ad1bae4b0ac482f4eb19e1622b45b95f0c4b3e59d5748c33415745cad30a6d56735a31c759a6342146918b318e3acfb5e539)
(k 8 16 0xcf5ecb185ecbf985366a08c9ab61d634c5f8db584cb29e1a6a594716b15b6ccc59770c19d633cbba8e32634d4f0b32b60b314cada1e1ba2ccad94728cc396952d1b0f19a115a22e5ed61056ca3b7a685791a92cd8952c36c91a9eab81a63c46eaae46c5048d9d66d8fa9e10ab9ab36da90c71d634d792c455c6399a2465e478867ceb2fc1a155ca09a948c598129ba6b4db0cfa46714f29ad33458c61455db32be6d8ff59c7f17b189189794d2a8257c698624812fc734d49bae486e98917912e1de568c71bafa865c77946167504c72f6c28409ad695874e4bd)
)
)
)
(br 194
(br 174
(k 9 25 0x16e6a4b316564d7f2469f96f1871b34fd6b23618946c6aabe141354cea621b3095366cb8a7504adaa613f5bcd3819637cc31665b93f30eb5830ca98952dcd9ac29d88b8a712331c75a722824fc7f858ca79a531c27631cdb82c48cfa9d65ed39057ca08a08f16249d36c69470d893ecd51412d2b085ecc999721eb583126950f1413747897336c5050b0b59b642cc4b4248d3f02dcbda826a9c54c4b0836c858eb4fcbda72272a78a085ece39972dd6b0972e63ed392c29db6610b10f2d25cd7f34e53cc70eb1fe42c7797b5dc8bab606ccc739a5dd231796943ac77ae69f836c9c9731be6e9a54ed9d60c27258415f2466d8f22f4d569442c46d8327653c6f8c48794e4ca9bae485ecbf0db43c6986a467883091b1260c973761a92c46d9f62de5ecbf5040c49625e98e2ec5f8cb05f97a678918b136cf105ddc92f5a505e9b63ec6785e9526ea7228265c8b97b078a7261c272c1b4a4ed0b0db34cd50619621950de5f8d513233da10cf2762249c93136cdf67c3125953930e5cc5ecb28cb1be9d85e8585952ca2f5930cbad642de70859be354b0a1e15b3668780c998a6d8ff6ccc71a66acb799f0b32b6bda720245b3314548dd59436c5d37c1be4fdb32f6b08488792f61be4c45992334c684da92a56cd570c19f6ccdb1fe1866548b9a110f27e6d9be2c26ab0e0c399f6ccbda72b9a820c397b5ad4157c4e54f09f9aa0c3b2a3554137c8d94f0bd048cd517aa097734d393c4071624db1835848d95f5a5671832a60d3946539970ff2beb382ce25d5f19e6184aaa636d0f2d28d83144e8dd1d4679650ba2c4165504b49a531443cb395234cdb37c1b68797b15f2f64d854d6135246cd33554b)
(k 9 17 0xb09222a5bd0a593925e2c24cb9a2045bca5842c21665cdb2f6d89b92a5bd5045d14112f28252cc4b9a2de6c452dbd16a58d392c4584236d88184e14e417b6cc990c2205615042c69c8d56e5ad1410b195f2b68d96125e262a985cc7f3266cceaa82e68584b552ceeb22191714504418b118a1a4489ad10a6f5b11db5ac3625883225fa5ee6b12b481526f52f0a537c5d16925421640b5a2161f1604754ccb225486d1021526f5d90c56b4850d497b3028d96b3b27e4504a5b324c82f429e5051b12e2e9520e21522e8f20c9a9e978d98b7a9ea08d9a7e12f32261c9937dad1872d229e5a5412a64ec3666da7e0b731433c629526fb9ad88f8856c4bc9552d992d211b1beb1875a96075932a595215f29e97b6229656c4aad2e68a597b2b64bdbd058ca9352a593f13f6c4b4b22c4819e36cc50cf1b6698758c56a4bd82c651b9a6a58952c36c678b992334c59d892f6ada726e89f94b0c3a721736c4b4a7e0cc98ad490f04c952e88624a96f4b4a9611b2d2a5abe6eb3a2622c29f846c9925e0db31ed897b57c1322e9ad1b364461de93f2b0834d8725e384d5504b48a7825e6a55f5bcb4a8223658d3f058db14ec6993f2f6ec99d3758d)
)
(br 198
(br 174
(k 8 19 0x1870d55dcb28db306d285fd836bd0f1a310b60d690b59b62a477ae61692e66d88d8272e66797e0d536cbb9f61a53125e4d548c1a4c98bd16b2cae28b29aa0db16e2b46f9ba5a44a8cd1aabf8594389b6334c185e99f3066aae61ad3ea22f0689a0699b62e65acc397efa8cfad25eac2a08d79692e60c9ace5e50b0d516e6d8eb48c5faae0cf584348438c71ba17465ccb2466d8cf98b2eec1aa62466ccbb98353c0fa374b29b660c53ca994115334cbd95a2eecea621aa33cbc96716719627e7d8ff1de34e4fc7796737d6b1412f6694b494f19e34a6ccbd83ecb736c5a47db06db8166b796b2f6d28c99a60cd17e5ea823ada704a99d5a5675853b)
(k 9 17 0x46cab8145b350c7d92f17727ea08c88790da22416f4bcfb21e48cd56a42342c69f94335219e979aafe8b392f34ac480fe6d96730e4bcfb0ff19e4fcb395f2d461c9da1eb085c9410e20bac49c54c4282a187793164418e48c87a7e55c504234528b9354b099a2fdb30ab9d90dac886cca19734fd613121b64c8fe1fe087a16c88bf24660d3f276c385f82eeaf961504a9ade61c3ad632ae092b4a5ee68a19411863443eca09aa1aa362a09694bc5f84bcfb2465a4db0a911a30c28243ca51c22de34c8d3541aa3690f16ad8b2213235434c6ab22ec836cbda8234c4eceb09d88d43c5a8bf4fd611fd11a98850c584d31b66a99a4a86445e9122545a86d8572be4bc3fc55cdb50c4bc6dd912626582042b96e6f9521f661c1e350c6fb62c183f9df27ea08c98a093b5bcaba5e23625c69846c61ad6294df1a3286c08a0875cd996e7149712f5cca911ac89fd12f286306918b18619732c6a18255774fd911432ae6dcb7b32ec89d86dcb78fe37c58ca79574bdb16a4990951a52a4bd81be5b8af0731be3a633c25174368b51a2d8b5232ee28e231e7f4b18d2857254bd8d315730e4bc4bc55cdb1744bc952a450cbf8a906d99323628d431bec1853d832fc29e57c99053c9958cab95297b9a2e66c448cab93b25e4c8d16a5893741e11dec88bf2ce2ce645613069f8b78eb23655c0eb23705946bb8bb91b57c24635b6612335e645c734e4fcbdb0627e18b1e455cb496f34a6eb226d86686d8eb1fe91b761b73266bd692e631c6f97b4bc5bc55cb7977644d350d9d)
)
(br 174
(br 106
(k 9 19 0x55c7dbea2e643ca59a62e685867abe59451cd68cd2962c616dcd15f14b5ec4ecd343c43c9f95714673469a1631260cb394b10b2242d69d93f2ce52d0f0d30793127346924453ca5af612242c69b3e7d88793f28e2a651d4b37c8d04eca323637cfb028cb73ecdb19a0b73ecbf09134c3ec9fae657c57d4b09197327685828ea5ac269b3e1be0b751c9c94b3ed7b048cb713f1f68586dabe3c8bd19a0e25f8d331c2c21c44688917b2beb5a7606696eb08ce8b96242f4650e22353f15f52d0f6940cf52cdf22e3ec52c36cb59461234fca994f31c52c2966dbeaab97b26c54cb39951232ee59d470518316abace1d5f56245e553236a593b0fc97b624ab9774e4d30918c736c4c4a5aae5ec31cfb0af18e2350f12e21e6957719eaf83b8973065dc6957b0c586faceb58879675fc9c8bbaf29f8698b599a3766d90f1775ccb3aae38aaf86d9232bea7953276859e227e2cc918cf1b667c6383e8ad12abd84c4950d2ac24e5b50b08f22c4388bd36a664ca95a69848cdb2ce5ec17a5949116217a568a60312449f8d396b2fe664b0a1e2ce3ed7b07931cb292a5b82f6d097f332988cf57d41)
(br 111
(k 9 16 0x1a61ecd99312d618959c1bac4a764c49c94b2ae0ad2c269d4b54c3424b8d31414c487854cd35a4264dd2045a44ed0f1390a3264dd5ac1cc2cca082c4ca89b625692fc448ad8ad8e62d2694c59126985689918a6ea8e61818937481504879690cd5ac9c850451a7e5a4b142c6249f90f05489915ad08dd05e4ab8d2d0aa65954b02446eb922a4b4b122cebda822f60c562470cbd9932c2b38cd34c30c5e4b397b17b2b6b49a6a5828c5a4bd9a6a5b4a0ba1c42ced983d2b6a59a53c40a97d59f18e5fcb48698b35ed4151c43c20c5489d89b43ccd2ceb599e2a662c5a5830d69830ad5049c99a6e84199d0fe0fe1bc518619931463125992ea0ace16728e2cc98af654cb784eca387f13b32a64d9d59d6934c1a61894eca396b30661ad25f8d385fd532d64c49d94f3342d29d8e4aa653d8343c1fcce95329e1461e4dd3ecb70bc96134a3c89d96113b296d2a1e2762dc85854d572c218ac49a6b48c49872d217419e32c59ace2d24c46796e31c4ed8743d4113934a342a085c8d318a16652c9d8d36756903c94164c2c45c9665a53f17f4c4fb04e9313144fc6196962434a3c9410c55a4b31a627e5a4448d3174bf028ccf1664d82cc992f26943baad93f166c499d2a40b126c5d0ea264d33c4db)
(br 141
(k 8 19 0x2ca224a3b060a710e878a32d251d4b0225690e669cafa8eb39f62be15257d4b32c9c8b79632624e456ca39bf60ceb0538c331455cc195357c54d730a38952dc62ad20b398a2dcb586ccb718ec1a7e8785b8c70e214e28c5b9322a43069f8eb1964c459a1ea08c49571025a469caf8aface65d0f52c5cc2c4538e22d257c5389c85d14e3c8758f3ad24c45996262810e2cd890f2694a0a1e5481cc7904a9ba4c4c31b30875ccb32dcbf028cdd96e43c2a4bf14e6e8b9b4a2a63ac892d25e4988d98eb2ccd30bf16665c5a487abe34cf136c778a38ab8b72d615b504b595343ccd1732be4e44fc9c94f6cc1466e8bf16b2be54d0f724db065d5754caf825c878c4ad2cb8bcaae34830cbfabece9472b6a599e2be2ce17e33c5a4c51526e8588a319e36cf11832ce7d8758b4986afa8e17b18e3ed870dd57d390bf0a32e65845bccd1b6d6a8218357cc48ef18919e26c988ef28c59cc49a51deb498752cff)
(k 9 23 0x18336c58cb717e48cc72ee59c2fe6d8b732e33e32e665e52cab38678c316e3bd7717f6d5410cca1e36c9fa620ce21c5b9971de9d8a092354c186858eb19e28252c33ad096b30c504a58c736d0f06195243c8b86793f36cbf066a1652cd31a52820db43c17b5bcbf97743c342b398ea09660b334c879732f625412e42ccd1b61f6b3b3ab486745336667812a59a1e31c679692c6a98b48cf53ca3858cbb81399e3bc5ccdb43cb38a08b319e5fa7e5bac21463bc15b04dbca715b3625231933165cd530e68f12d2bc9bb18b57cd31de0bd5fc5a43742a4628b31ba6d86e9ed3ba6786d95f2c25ebca3423fab48bac48bc9892d2b28778db54ccb52c19e2f265cc09b6659312eea78b38f1085ace5dd0f1de2d242c5fcb396b48cbb9969f81695e51716669a8e1692d65dd3f17e2465dd4f0db51c5cca796959cb755c5dc8b90b2e6126196918bf1f61b66e9761f619636d0b1de9f865ac61b63bc5f8dd1f61652dc132c49ba1a72ee9198742c5f8624859b67d87d9de9f8918fb1b6374af09f95b48c2767fb0e5cd6314f34a504b99a65186d9cd06745eaf25ac33a2f4ad146c39a542cb98588cf2fe5ccc5085ad63fcef3c4314bf16734c18a144789b67d8624c52fe5cc7d8618ff56cdd09938a2fec48b134a3065cc625cd36a6b4bf9a5056ae65fcdab2a348216568dd7d4d48bfb4a5e8d49cd595411a12deaf861d892bea798e2820ad3c4468b7334c1861cad9831e230663a4669448cbbabe0b71622fcc707899a2c4518bf33d413fc65828242ccf11748c2dea095f2dccd2ce69834ccf1871a6ad9de3ec50418e519fe1a27d9babd8b583c50b1b691836d652d66e891862cdb374bbabe031cb142c56cbb98933c658b992336cf117e3759f031261d6536d231873c4b597359d570caa82316246504cf98635a678b11fe5f85f9a718e3663ec6e95f30c57cff60c2be6e8bf069932694c719f55cdb3ad39)
)
)
)
(br 110
(br 206
(k 8 14 0x1731b648cc99870c498b30e6d8eb1beaba721874e461cdf2360af216334c997b21e61d670d99772d285b22aba7e37619637c9f9bb42c7f8c314a15f272d89992d20c596e31d69246dd82dcc9ad2ab9b62de2decc8bbb4a28c9f862d0b1fe30c5aca31a536c1fe668c31b63cad2c889f99317719ab797b60c0539b625c578c75bc36ec599337c31ceb5a442c63abe5ed2f50c5ecc585ecabb16de9a50c5b1e24c919730eb21e55c6cc8136c36d170539026185197b3fd990eb21e55d9118f14e376ab91718f37d691172ae37c2355f0cf0bd19e518c31be32c8d9a62f630c2e8619322f4c56a54b)
(br 230
(k 8 17 0x2ec519a204edd32948b88d0bb33ca58ff6242c66cc75a9653cc39572622ae50c658679be0b719e978cd1b63e8698db255b10919572dceab7a0cf3a261c8b8ff52cc19b90ab9430d66d90b1fe23667b62c09522de2ec678678ff1b6548f20a32860972dc25ca342a978a18a360c2166d80505a054a9296344468956248117455c63cb519e2ae191296b19872aee988d93f33d8928212f64c645892aed488d850c56cdf30ec89466b40b52dd6f30e55d2f09f92f2864ed6f0812de549b6d88358b718633c0a948d4336c236a1b0607e33c61a962862ae254c3917186a58858a192ac1b12c09321d63fc3026d8b719a4a89796a2b650c61dd331633c15e6d8c319e2d45ccadb52a58d488d6b42e66286391718633c5bb1257cd6a5e4c817c458b762437c264db0a33fc5bb02548678ff34539)
(k 9 18 0x19925e1a21c5a905bb5231461ca09522ae50c53d2f25466b6214f5a4688bf91b6a4d8b5a1990e4388d11020e2c083365e912205b117461cbf94328217b6b42ae5ed3f1414bc55cdb6c5a91431b6714352a596f362d68dabe2cc852da92ce2fe50cd8b5ac09320cd59cbf891b020db08a16e3e88d15f1b652e1d264804d10a50a31b652c991a22e811a6991266b522f658ca186cc6da9677cc3b0216f35eaf85ed6732e4bd4b6a5ad4e4264cc92f18104cb025ed396a430eb498135230e604a08b727e50d396b5fd08dace4bc2ce1b4db186a58518b714a15f59ceb86da5e52c99102d4b122960a352d991432962969791b0812143324bd9315252cc49324a8264a18c3a96cc9d12824e6010a58a1b326c4812722a4cd12f0db25e1b62054352cbd853c6888d1be40ad24e4dcb5a1b334a3353f2724bca094b0d997b26417b52c994bcbf8699414e5ad6a44bca5939046a5e37c9cb5afebb20d314311a33cd10f242833d8f1d64c85e8d10b18ff2dc67829cbd19e2948918b234851d306d95f6060d12f09fa362eb627644b95207f96e1fe6790a2ae29e61d4b1b115e9f95218624b1230e50424661db128658c6bd934fc2dc6c435a1650d8111b0ad99e30d81286764c4a964cbbac8812a5aace37cd28cd18110f22e3fc624a5254163645b12f63e2645813b22e95225e254234d29021c5ad4c40af2958936230e5489c867981362548bd1042340b755c519529c84933425d06871036d4b34a30652d43605394023c885817589272468b509794b714d89392243340b72342e98a9c8b514a3cb520a787133c7f8db174348175b110a59c468246cdace236c198725e6d589282694a94c5bd)
)
)
(br 102
(k 9 17 0xc70bba8654c9c8988255312ee50d572b62aebdabe69819e7faf6186ab8b327e036d7933d570df22e17449af62ccd352c08a58cbd967296ab846a720b735eab83543c9835bcc707911a33ac89b93029f846a728582e814ad29812726397f2ae3c8a336c31c1462dc8d4e4ff48c3548d8d2836cb5b26c89671872f659d73584b18c78db306354af8c30c31b6b0a961cd33ac89bd11a0c08f26d8c324657d4b55c56c9186d86d9aa5853f53c5845992354c56c658d50b707a2146aa9e988ad87146da7e60d612d69da1e0a9aaee68c51232f2a192f048c48ca355c6fa7e11a1fe31cdd8ba11748c459a6a192f12f1be63d4b6746449199d048d9117e9f9531813165bccea96ab89fafe6b42bc4689722e3fc2462dd171c236cd350c53c98a5e42ad216f2d2d89391aa58456c6ccb9ac232225eb08d55bc25ed4a722c21a6b996f52cb4b9a0a593f0924e5cd5841a47090a354ee92a0db16243c70879362d49ed0a7ad246dcd030c6792317b34cb10f2385a94e40da6c4f68f22a56131541)
(k 9 18 0x1b62fc6a9b11a5804b0882179104b10d49693fa1746d5ad504161224709b56b4b50992720996b4d51c2468fa0dab126c5690a5b6aa08c3b4a1a5112384b51915a41c525eb49612146a8996d5ad0d42723542e8f0bbad486d92f372d29893225a44d161272504369311616d6151611626e4099585412c66f42e5a5372d68c39c536269432e4bcb136ac4ad26282a45889a2944c837a129911341f6082de89ab08d514b35a9c899234584644d2a964bc1b6b089785d5bc6a8979a54e428cb093952c4d50452c9784e4bf2961b45281feb09362349c95217e17e6bd390ba588c894b1624889a264b51a52c237a5844c8d55bc352dea964e425e40865952244b50a599e4c48d1f40996c4c1ade4fc4e54b099028d8f2469c8992c48d1616b4234489892726f5a53140f4468b10b12de5f8d31763ec42cea9dd1892963e8624b10fa1a4c5175697343bcd28fb24616234d4325e62c43d4b26211b17755cd6a7e09128c62c699b64bd4311731e46caba96b488d8d32ae35a60d231f63262be33d0f10f10e25e758978eb62d8f0b399709732e59d8f33cc186bcada7259c8791b57c5ec5f9574bdb30c991e2445191b2d27f8698146bd9fe2f26fceb4e52352c17e43ccf1de37c59cfb10f246a5a7e2ae988ad9ad2be4bd3b18f13f2de9185a4bd8eb48c778df3663fd4b3064bd432359d)
)
)
)
)
)
)
)
(br 110
(br 182
(br 178
(k 9 23 0x6591b1be36c758758c3993312eb98514637c43c6d8ff246b3a720f8b4e32c6f877d6f27e69434e32d9b16f2f6be9732016959916443cbe8c5a4668c2b65cca334e37d991735ecc68da34662c77d7d31e5ecce89fb4a634bd06fb32635854e430a63cbba1e10f246654c1b4a6453f0cca72644c2b1a09cbc271da533643cc28815ed6b56430e9cac619eaf817a359892d636cf71d632ac890b0db1d6c38df18d27e75422e3559916e6f8bd1233ce2c62a46a4bd1dc6f9ee2fa67430c4b8879beccab29caae34a2de5ed730eb2c637c3dc16b334c337d8719eab95f2b6978c39a51f65cd3108596324633d570811aa624919915ac36cd18a346c402c4875d57101ba66e50e98d37ac497161cd28624abb0ec88b199333c3ad5f1f697a9e06a9b93dc6fa62a98bd8ab9d60d6624f719d0c11633dc5bcc691b36c5bd2f272cc8978eb31a60d8905dddb4fcb198d5c43dcbdab2b9848c7f9b63326692f0bd9d6ac8b99ee655a50f72ae46d9b1932de694a98d2b2ac8866957163306bf88d2ee3ae5fd2f2a6af8df50c50c68cad8c8ad6674bfa7e29e50c50dbd5bc28cbd8b9875c5d17ad498733aad85bdb935a61d5f4e541)
(k 9 21 0x324df1820a0b3ac49a90c3941805b559c684790ce9396d4cd100b125a48d96b342c18b88b49716d5e50793da05f92360caf96723589392312c0c1a16333a8d8c4a722e2d48658d0a36da97a1be28e5a4ac93f05b8c3182a38db2822f51b6742be51dd319e58c30c858cf37d896b4272b595719627e46c6f8c4a72c1836cb9a7e3129c865a82e48a793f2a6504509831be67dad1571be1865051b1392ae2dccf97a01a5d319e4c8c146dad2fc53cb5857cc34e4b9ab20ff1b6608852721fe3a99ae281773dc758cf216ab86da3619e6fa7e2ee714ab9890df23636d87246a38d38c1b3a392e28f69ee36633e2fda71963dd890a38c49b63343fcad6b43a86db068da82ca8628a3ad646c46c1b651dc55ac469821822a437cac91a46c5eb3a53c6fcaf857cc32f6ac9774e5a50639f632c7b97731218342cdf23618330c1e47d4bd5dc2b63ab129c834abb8c32ce5cd395644e48da9e54c312ca96b2364e40a331667c429897d506b82312ea9bd07b88ae299513917af48c491b5a5e550585034a2fcf72dcc68c691a10f2ddad0f75dc08d3dc655671b567d6b6643dc8d87b9772c67d86d8bf61c2fe234f75cd710db1ad1b648cf11be3dd894fcaf8638f10fb1ee2dda51c32ee3dc5bafe37c34a8786946096e34cf72be0ad1e428cc13ec6fa72ac84e589342654ac97333e16e1c4c38d33dc4fcdf2beab83ed87386694ac8c19892be9c8df53c55c18e9f891af62ce8d9f634c5642ccc18a318ec39bea395307b9835cce186f8fb61c24655cdb1ee57d534c41ee36c9d15a0f71a7008b30854023dcdf26417f3dc6f9a9804890312d6684c90cf90a33e2756b15a14631c368f7265c9504d5)
)
(br 190
(k 9 19 0x27404a4ecc49be3dca794b236568991b33125ed390cb97b4e4a58f21994e5590c2b921b4ac843b5a28e1d9234619770bf1b6a094b46c38aa08daa8eb5852c6f87930c4f97729eab9321423aa37c2893218b6b409952ca084c9be29637cbf1b60bd52d5709428237c9d932e4baae085eb522961d539a4c86f8f1795c10df53ca0b0ac486a4bd0d215930cbb9890a9505850d08531967a4ec8ab67cc29c975427c2cc1be34932618e4a825edb54e4c518930a1832b21e2da98a9cb4a04ecabb922aeac8df8f24c98aca86989d8cd57c23640830a42ca31b446c65abe5fcb59572a4b50ea0af88d9bb52ca0baa39a23633cb56142c6a5ae64c4ec952324c5056ca0a7653cd48ac96952d2f14f4025756b0da9beab83aa6b5310548629beb1a5ea78bd96f5042ce8d8cb1bea58548b53b2abb62388ae9570eab32634ab95d3025488d0cf1b61b6ab9a62964ec548790619593ec8b8b72d4c515d2de33648c97a962c65653b5ec1850b521e8da96604fb31a5744bcb71964ecab97f57c991570c564cb48df1a9634de8da9936942a42f47547146c4c8d29a92ba658feaae37c23637d5d7946141be628da2ea960549bea5b2234a604b48b48610678eb1ee645632a5d54c437c7552f2b659c3526f8f7574c8a76c48cd8bd98962c33d970a35fc624b98b9b62a59590f0ab2d69412ba0df1fc59d2f33265c224c6afe16a2f4918e5ae62466f56752c9d8cc8bd37aa08334d69670b73ddb30f718a334ab575a908b93b37c7098f2c617a1b4aeb122c6af8574574c5152cb8b19c257cc4afe296574ac8c9b1257d737340b31bed997b664b18cc9bd56411234c54b326a55d01f62d4c52f638467b66a5b62625854e4177664a91c20f25649c8cd30a5286d67565)
(br 194
(br 178
(k 9 19 0x1835ec3dcb3b1265c6ecc48b49ee9fad618318ab49872ce6f82ce9d9be3121be61d3f5ad5b2be2d22144fd5d13232e2ba9f9820b595b1829fad2644879be31a2465cd5d3326a86d4aea7e5cda705ad5d31a37d3f13b5a59d5640df5bcdeafe604ae96954c2d2c89831ee3545a462437c6ab7a9f88116a6356b53c3dcbd96f2ba0c5352ae9aa12e5a4bd84c8c51527955d0deb6aa79bea085ccb4989574bd8b70d9abe1932d2aeb0656c5a5ad0bbadec8a8258c326b48a30a34fcb3a9e54d1b01758f18a18a5299e3548b814ed398954c14a629862a410f6ccb89526784a87f0b3946c4833cb557cb49fe31e2ccd305999e354558c31a66f82be3fcfb2a6b38ab30e70a36a586dcbb9692bea09592a60628c91becb98964d4f073cecbaa64c362db993193625690eb57d4f2b254d630b98ee3ac634fb2d22bea99bd2c6b7832e54b62152c48e11aa10a714a787097b3123ab7a31253cb1bba3121bd624a316a3ce1b734ec49465a45a98a22e3dd7b173236354e164c304264e2b32624714c490a3166ccc49cd754a105d8df69c8b8bd8eb3843ad5f6a54b4bc1b63559319646c6f84eca59b630cfb14b1be67846c609b64bc25c58d7f30c264428db1aa1b6608bb3ec6f98a1a656cae8a58df33c1ee6d95629433cbd1fe5485cc7b90f564a093f2dc1861ad0f2e658c46c59c3691733c30a9610a3ac5a8cf504236355bd0eb214564b556c07db52d6a9656c20832d0f565dd38419e63db331631e45d8124629433648cbb96760443d4b12358c3858d564a0831cc693f30656454b32aeb2e09948ccd94b3aa28261cb1a3631ab98ac9af30e6ecc1ababd82966a5dd40a6c4850fa95b1633663dc385b17346d75424652c9d9522f5bd13b1d560d5d62539)
(k 9 17 0x6a8c316717e3dc6a96e16e0b728c7b8ea409c9296061d671eeca9c550442cd29770b721ec4812a4496e57d4135437d591931ee1ee6faa6153314246629593554b5fc2ee65cc382f4d512a7b8df43c61c7b9235ec095355a52e6c687b9875a4af8c690f1be54861cb38c12d2858b38ab1922f4564c49aa7d8c39be17a32c6f9522dc21e5ccb48992dcf74fc2f47b8df0638bd59c7b8ea0c737c7b9aa1f631a7b92aa087baa6b58314db16e0eb1463ec6d8624549f64ab06a09670db54ca787f9831a654c1767d8df19e2a46d8c495f54d0f1675a54b46c2844c9730639a548c30ccba825cc6250f2f63a8bb86248796611218460885694b19ee5e814243c6f8991d4c30451413acdb19e0c313236cc49411e2758cf2f4c50cb9a55640e4685a52541f64a8f20c68c73ec6fb4a608042ab24a89d3ec6f8f209d8e67d8df3044c98a6a8504c3a765dc9183553b0229633557714145c759ee30e366a097334a6d858da52462c65ec919aa27659c9f1632cebbab269836d4118318936c6788a1fe48cbd2a539)
)
(br 178
(br 111
(k 9 20 0xa596f14b5eca92c6978ae9634ec6455317b08d90e62c156408a718e97863ad60d13dd3b5a4a5a8629650c5653b1714bcc514134e59ca5887aae4e421e54d6725e2f6a58db82cd8d26442b22296334c8b4a548978a331e1464bc176c79630962cc2ccb198b15e52a9654b1216628c2cccd2b22bcd314b13959c2cc2e8cd1464bd6b15d31e378879412964bcc909cb4a7546694a12e52c694bd9b3296aeab26299e1711f69784297b32e9f8bf8ae9469d8b48c193b366aea821b1182b4aa60d15a543042864cc5a9e29ecb97b0b355d2f0b190a54d5908125e294cd5a44e50f2ce16634d4133c324638b3314b710f0cd2d64bc4ed59314574bb18e19a504b883a93228c34c5d8bf11223466902040932428cd1dc3346098e0316ce91a305691f6429a21992e2a090f2a459c63863899146ae98a5b85b8a70f20c3a9eb1941053ad2a1a5e0ae2ec6446518e1d4a317e10a304538a1152669922766442055928254c58cb795b28297817438ad2a18344dea5ec48a19890538e61a48115221c8509794363c4bca710e32956016331c6588317e4cb1a334d2b226e4408b19a533643cc1991624a907109f92f3222bb126894a858a187b8cd0d104291a22c60b1620c578a150cb70b8a86528cf0655432dc6798f2ce56d410bb15e58d4b30e8b825c8ba8634c50c574dc96e1696b5590c12166242286d286b582b252d5d264669023a85b8324af1466249c8a122c25c3a9661af28252cac8a35749931410233d71294c316b0a1ac6286ac8a1ad6598ac94331c14e21cc131430443baa2866482d8c786194a3040e96618a6382e8da325710a0ace564698c722e21e304b7192ae8878fb27e19143c5796e05f90f234a312f2ac21ca542ca5943344d5)
(br 117
(k 9 18 0xc486452318636c70a961ee644314c49b63853f04b96952c36a2d2c49fe7b8d294b2ae14a2d252c548a12f4629fe07510a204b304fb2e438b99693dcab9b60c8ae2429cd10290a4ec314bdb4ace9921896dcb194b30ca31b1159322c68c78bf82e9465e8ca97f31c629b633a12ee984b9026485bd8d3aa604a598636a18a6196a4c852c6b0c79595cca595f14b14e55c5bd7348cbd0f7296564990da8c50ea08c5bcb498ee18bf9690f4c79b60ceb4a0f5b90c774cc9060c8b6bca583d30cc150c50c19d25d431d757d7714f31c2ec6d8e13dc0c636c36cc550c7095b64c0c12fe62d690ca92e30cc4b22196ce8324971b631d5f50cacade2d253c518c161c50419d3dc63ad2a1af618e182215432620e11926394f57c3dd3b2b6565630c390e19c6d8bf1fe18330e648549fe4b85a4658671b6102eba8610236ca916a1b62bce13dd4b0e131217b2be314c91863854b55d2f1b93520eee58c19595cc6a55d05a95214632c528bd0a312ea594150c25caeabe7f84495710e3a64c8850c9ae63b8548c525e2ba624995fc1fc3faa18d33dc6255728cdb12f1962c6264d32862ae3b865879051aba4c98a2ae50c6296a61852d630acafe65973385390a09fe2864c49f94160c186a18a7262af830d4132255ca793f2fc18e29d5f1834fc30c30caf8d30b6538b993f17f604ca98ea185399153c61cc8aae6d85fc4b9935047d99131a61cb496f2c62c6a79574bd1b)
(br 125
(k 8 16 0x4ab1a34ab482c643da928cd5036c7b8d316a989aaa995f0ae96f182b5ab20b7b066453153c06d4c535218285abab38f7322b5842cd29915acbd8e15653f05ad7b18a34d5d2bea094b15d2de64457c6984098632e5ccb895f36e678619fe28cb4a960ae98d312a98a360d3105a9a733d3f46c34a65c4b96e1971ee2d2a9a762ecaf85da82b7812a57d6f152a98214628e1312c9a9e8d9870a316a03b9b65186d2d265c618cf0ff2d4c505a8c5352428d538453cc5abea58b796917609f2ec7f8cf52c5cd595ed2f17b06939a2e659da90a115257cbda82ae963028c6a8cf59cc52c69f8978d330657c7f8db1863dc19d352c49b62d4618d9abe3fd67046b4a6a410f6ccdb19e62c61b3ab9a9617b6b462cee97b2e6cc9d917b0d117b57573694c68de95d1a6314296b9b4a3859d56539)
(br 127
(k 9 16 0x17b1965a465cbdade56ca0864d6953cb1862d692b6504624629871891c26d82f461cbf5a428cc7196b1a9e1892f65a4a305ccc528cdb19630d4b4bc56c4bd415fc53cca97f2e60e236e5cc5a82d4b325cc11cd624c884b8cd674f706692f0e2618b98a736c21478cb71967b8bf85c5cd6543144ab3a1c45a4c129e63ade18e1731465986097333a63ad212f306c494118a65af6042ad2655d934a804215b117325e6347b8cb18f08d1422d462ad260b9a0f75a589085316625910c757d63032c32665a9e8b8970cb3dd691b717110e6dcdb1922bc6189728c46a96a18146628e15a4af8b782e8a32ba2b62b66b59d214cd16f2ba6d864d7b32e5bd2f322a08644a097328c2f6a08c12e66686044296f14eb49b6a186787f14f28659ca33265a54b46c28261cc71832d46244b9930da46cc395f15d2be282c398e1562be6592f2b2bd832d1b16e17a6196abf8c48c328257cc998714146c2bc8daf646835a4299a36cb3959296678ac8d29431ac31d89186276ae8a18a150469c5ed6712ea58504a59cd2a58728d39)
(br 123
(br 112
(k 6 11 0x52c5a97633a2d2a994f2820e2644248b519d2142154150c6046690f55c2e6bf8ab18d505392dc61ca094b09f10f2f4638498ab17a21c4f96a294bb09c9d706720ce286d31e4a8b534cd5)
(k 9 22 0xb4aba58cc89a31594fd6b1734bc9885cce699d5649f97f4e430419236daf156978d553c58cae8c11532fe32d571571469793914116a17328254d5d29e5a4b1ad60db96f54d692829786f4d998d1953029fa466bcd396b25e25ea7aae05594632cd522e5fd392dc0a61c412a6a8ba12355cb592f65435441860ad21fcab1391025749f9571325aca09665b91acb82a664c55d312725ba2e35253ca98326a9ad2978b397f4e448c9c9531af0432a457966ab8ab9390cea59b60fa2fe4e4ab9632a6688b397f2a655d23195644b99aac48b39591aa4ec979732625742feb5a822ae5a54b5ec214b486a96917a5a89c99a19a3548d0d99b630218266aae35a9c85a866cc58d62d4c138a6256916916aa58a5a82ee836c55ca588d1665e98216636ca094b16a54b7a1a528c304b30b18a096655c5a96e16e4c80bab496e65a2e17a764c494a0cbb12de86d31a1530865fccab1a0c781ccd139504a5ba22e6635e710208170c52865d57272918b7969505bb14109515c2648114a599a536c75466899102694c9028cc114a5b88d0c92e66f4a0b722de48ca59b92d4d573462c55c4fcc99572b262d7f28252c4ec12a1746894a334b7182b485cc9d86d37a21c5d28c254deb2a6d86d8811a2264658a71660a318ed28b3254bd0a312e31c1690a315c7118e4ab4a2042dc408a5334c9059871192334c10c49b63244c94a228bf8bf9713326249f94b5ec4e4a30334db15e91aae428c98bfb1a28c6546593f5ec5bd5728252cd567455c5a8b9aa62c648cd2afe312b485057f2c6234ab94b19d5a5af05a957214345891aa10ace9716559150c16e194599b628c658a995d35481c5a8cb1aaa5862c6b10217b52c715692c607329eb48b4ac65ba2e33454c6381e43092a3356910a29eab8148b78d62d2564a5ae6608991466d858c9509a2f44c86096a6aa8612355c8787709922e2ac2862d9573548d0d516736ca34e4d3)
)
(k 8 17 0x19d19a5045ccaca721026249c99628250ca59aa100b7a125890eb9592be5b9574e45cc6756f1434fcab86b5a90c535acea3614a5d8509a638831246c3097a2944098e14a578de8bfa725499627217614330e54cb997630e52caf36a978cb04395e1dcc3a3614331e5b9a6b48648bf8cf2a4578d355c8536c6a48d9cd1cd2b65ccceab2306af865aae1b655cac9732c69f858ccb53ca98272325592c657ca996e29c2fc3c8953553b054d572ce8d8a70a70bb33cb4996a5a1e28605499d1a6428698c71c4810bf1432a66387f10a21e644a91a6c48c332c3125cc619762de57c30ec4a7e638d33550b)
)
)
)
)
)
(br 106
(k 9 19 0x2ceab8bf28e1762f42ccc514632c638bf43c31c31d0f14b3aaab89c8b397314e518b797334a63857c5999526251c6755cd333e6d861c91860c59b0e48c67ad6246aba7e53c9da162f64fca394b0a59b331485842abef68304564bb1b6538971a731c449232f6cf8b394b33c176a083865dcb72c651a7651c10e2ac564b3a166389f19e9fad61b659c18a9f96730654ca0afe52d891a61830cf97b6d487a1162d590b71a657d990d0baac698917f34257c5ccbf98d565cd28216733e9d9416a539051a823aaa397b27228e4fd670a328e34d4b46cfb0eaa8e4ec4ed0f2b60a3af67355b61ca0830d9f3061669d8648c343ca097e33e28c6383d1391924ec30c859175ad8721eb38c596b33a59cab97f5640d3186c48b351c648d152cdf1571415ac20c6589d93f27255d730c9b1679cb882fd8b4fc638ac9c117e6a5392fe2eea7b4a2fe1d32d6518c769429e63b5e55c3169f93b29e87b125ec5acbf8b5af6324c4a825b8c394b2a630e5dc2762d9416ec5cda52c69c8df34cf7)
(br 202
(k 7 15 0x13f21654c1965ec7ba8243c51d871a52d251ca993b5ac30c28cb498759c2dc6197e3dd8937c5fc314b58d6af60db30662afe5a5472e60314ff1bea38c360c69ab633ab38ada621b6a981463ada71962ac5b8c71b61ccc54fd1b031467b125dc85a7e1e25a54755c27e5b8f11d61125ecb49a51b5504989572a61b62dd3f46c95)
(k 9 19 0x5d8fb9ee5ec42d3f0c72f6a38ac85baee5fc3dce99991735659d0ad8a92359f061ae653db513f5ad391471472d25c48d15b29e52c5fca79b6c497715b30c0d36745b87151ca593f20460c9cad68d836c57d672960cd4e583684304e0b020c12558913f2f637c8d8cc9a94e428c4294b1422558969410e1f45495b14222c5f98237c1fe609391be66838992302274248254a93822c8a12640fb1fe2acdb29627cc1027c638b736c5acc495328cc11921d6124734a32644116b1393ac4e58306d982cf94b25419c37d571535ac30cbda72ac837cc13347571418319a564a5b3a304c49be045a8ec193129e2d2a5a3607d8eb5cd594e4402618cf0c4b3a2cc5ccb394f8344aa361bf2a66246699f2ce6f8a59d6ab86f9890e226468459d8933c33cb74e5d504cb1233a2cd1b0508df132c4c1a6040bf1d67f90b30442b4af286748b885af616e3994f37c2f645a3623655cc109db42186c19414e5b52341247f81f44a94b32414659c4a8db2841a4e499d2a5890b3aee54ca09c510f2a6504a90ff1b63490a17328c63851cdab06759328d832ceb16eab830c2645052360c28c4cab209218cdb3ad392f433a264264a3196624cf09f83ab125b95942c6741cc6593217ec49860850922748b3246cc14cbdb421feb49cd1a729e3c4264508db32e59da962469c5b8cf0bda8e57cc91e22ce5e9731a93666253f1a95059d1472ee234a993f30428260ca999229e504a589f94729e758df0452749906f89d2645fc84cdb17ed481d65ec8513a1149970462c691e2c4852c9f992ce83d953305c50e2b0232e5fd993661d61b312a4cbe23c45ec696245a42be51c2d8926493f31250434b3a0692963d88d305e51470cb0ce33ca38bba9e69d973d673ce989f94b28e53db3067a8ebdb6a0bb93f764cc90a28e5dcc108d116305896951b6b4c5)
)
)
)
)
)
)
(br 123
(k 9 19 0x2d64f99f1462825e8e79a722e0b1a1e3ecb9a7e61ca0ad6246655572fc6f8468f128218748d6d22e13f5cca79870df12e48ccfa82246504a5b123689f89f8d29735052322e53c61c69d234eca30b18b586956d2f27887948c37efb8bf5cd3f2620ea8892745e8995b54118753cc7064cbf88d624b5a4612336c5f917262b9891a96ab93616d2fe09f12ab5827cb28955acbb2e64d84d9614ec33eb598e918c1262564ab898a9e0bf8f134a2b49b48d4b5ec1852de59dbb0e2695412b253c9d816c6482d8bf0e23256750431d631bb55c585530c298b1a5584c6aee0b61b56f2ce34a614d7af667d3b03c4649616cce39532b2aba96918b084a95908d17a51a7231c11a919771b6ab89d91753ca98918bc9b654c64a9660836d0f18e24636c74d772dab394b019a64ae60cd5330e1b32e65c55352d572769886f859d232a65042ee59d231924a8a7a2e27ca301731bc3ca2e2ad41126b08a9aeacf92e69855c2ca9f93b624b68ab09f9772d65fd0f2f609b48d576bc224608ab2f617e5ec9522e1f65ecd15cc8d03c85acc297317abb8255776dccb9462d65cd7b046a4633a5848930a87a764c427413a2f4bf28c2d6eb97f1d52e4688344b68b95acbf91a6150f0a31a232cc74fc27260ce993130a87a9ed280a32544fa1e55c63a7e17b43c518d113f2f6b5a762f655d4f3242744f8ab1a52544684397a1775c45785317f2c26145792a27e48cdb087093224bd43c594694ea93a2246848d05b334614bd1732ee2f4b2972c6848c5f89b15ece9710ba97f0bbb3a5fd6b48c95027457a46d79736142e65fd6727698826d6f45c5eaf61964fc9183ec51a461f644936324c7504b7)
(br 111
(k 9 18 0x28caca7e51c9d86db0609f98a3c93b2cc624c196b27651c9d1831461472fc51c9d946598772344fc0b34fc7936ca3856c70c41a7e4c45993b5ac8b85b5831660c760c59a7e4ecdb059a2e21c7d8ab1b6a39e21460c49894f27658c02b946c9a7e304b193b3ecc906253b21645c2cd473c4d361c10b36cb596756c1665b8324b5ab6c385bb4e9d9572620c956c55d3153ca9a1e2622f6584c916e51c1676f4c997b51c3b8b733c18a26ca31835ed5b0cf2a61362bd472d61362746696e80c5c53b02eab8866956b59672dc2d619c73136a38af19e16e61d3b5ec5ac2fcb76340a65c430d5318534e3353b32e5b96743cb30a994e2e42ce698f156c4c4c504196e3153f0c53aa3ec788b715627651ca993116756cd328c36659c7710e1661e4b743c06ea386254734c4396726216772c9898a4e59f0d327e21c8b85f96ec69b60ee0fb36ca394654c5985995305d36c7307d9462fc2244e99a13a64864c5187e6d96526c2b4da8a30b3146588648893344fcdb0a316630c6dace5b98ea08cb898851a7e304db153192688618acaca3c4b309d21ed282ce18d1716678828c599e229c3a8c536c36c87b4a1756f4d38b30d1166789a551d891531890b3953314d134a11259a8e27e649592343246d9a50a38da0da6db1219e3246d9461822eaa38c90c12b6182c49b6ab861ca98595cd1e2ab93658cb334c07b15659a8e36660c34d4719218d175ed4b)
(br 120
(br 133
(k 8 19 0x34a5cc18e6146958c48cbbade069d9f2de918bab0e1a70c233d7533eb58e09893aaca8c39b32c667cdf89198769d8331c28c6696319e2fcb99870ee3aa69aee18e19e34d770bb996c192ead95f12319631c678db18b3aaaf86d97f19e5ac31c6dae65dc5acad97761d9f17f31a14e2b4fb96d5ccaf97756557063957564ee97719a60c36c60cb18c2ad65e4c712e3265ad5770c09570d832ee7745f95b0639b62f266afe17e33443c0495b17e17e5e98eb5b4a1572bc5385ad671392e259d8333e638389760c736c5ad673ec2cc4997ec3a7e0cd1f6b5a622ee0d32be6d9594e498a9e2bea98b98bf2b25dd3b)
(k 9 24 0x2ce1b559c6396f2f691a8217934a69d230bd2da638694532f2bd8b386795e51a8e146a581d4b38c91a9059b6667d892a691a960ad2e2a5a9e09f2f65799f31605999a91adaa3aae028dc305b5ed412ae57d67048cbd244518c75d4d6a720a713e5dcb58cf15919ed28ab1731265f92216b2545f85ccc4a822ce5d56b3062c6ac95329e30e53d4731448c17548ca39d52543c98a2fcacb4a638bb93b13618748c559772ec34aa094729e639460a3959314c765cc685cd670a718e2fc2cc9b16733d4116b4c4a78678b32ee48d47296bd8a985ac9cb3e36648ca9aead4850431c5db3e60cb114f28c38b2624612319ea0b3a1a425cc113961d675b433c2cea094f2625d94b023d7b7545d5a912359cc757c59ca58504a793f59ca597646857d41296296a9846d7716633d472724ecd33ec658a597707918e658538c71a2678498bb13b2cc2fc9709f31c0c717a58d231664c4ab94f0974eca30511665894b32c25c1461f5752443c8658af10e2ac51827ca348c599626798a2a62acaf85e8564cd17628c439663445043c8daa966299e46a1e0d292a1062de918934fc7f5410711122f23687d19a0fa5eada6388b8c715932eab95e2b64c4a994f0c39734e55728c1663eca31231232e265ca355c67cc2afea58878bf98e55c5d41cd573a691813a658d11762fc676bc4ed6b06390f4c585057ade262ab8aba964d8638bb29646c26d573055f0b3123166a38afa6228e29d532960af17a29c5f8ac9892cd4b171262a78ad8af316a3aae6341142f466af269425455c2a97a59a7228254c2bc519663051b34cdb)
)
(k 7 15 0x30a4c53b2ce42ca78c99732821673aec9973064ace51c51d2327c324a094e62859ca742d3f0a32e61936cccf89b28e189193186b093a16ee8a46a083d827e51ca7a463c93a27e4484d8b70c25eb4a087abe64c54caf96f1365ba829888594f27e48cc931c2e251c32e64dc7136599833154b09da1e6349885d3124e4d3042c28c9b31c699922dcc1)
)
)
)
)
)
)
)
)
)⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1.result
