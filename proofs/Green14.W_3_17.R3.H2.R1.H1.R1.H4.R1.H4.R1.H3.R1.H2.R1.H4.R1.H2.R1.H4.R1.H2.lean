import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2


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
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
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
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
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
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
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
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x45a2b1489c4a231087c3a1b098441e0aaa542813c9a4b255289348239168944211068240a00fe7e3a1c0de6b8642e0d0481bfe02f57ec01f2f77c3c204fc853e802fb79bf9dedd05001daee010300c1d01834101f04849d6177281c0af105ba83014020a1e4200706c2c270c8444a107a04c44f60a83dc4e316bb0461e0d39dd21c108e85224193a05e261a8c4702c6c0b9c82b1537c663073385b4db700d86ede6b344683c1eb707ed9218e482d71db3da8486435480cc3d1d59a4469929943e45341a485211348a984631d92466721c9e9b4eb1182b85fb2cf6c22a9608e496325d1a5a28a48eebd431391e912f9498aa33c978ac9956950f8505ca88b24b262f174533eb00dc643c1c96e662ea9586b357af96ca13b2a4b868399854e9f2b989569c589956871369a8d26c522b16a63572c164a62d99d7660

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 31)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 13 else 8)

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


lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState 279 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState 279 (a, b) :=
  branch (s := (a, b)) p h1 h2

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
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
private theorem sh_0_r : ClosedState 279 (0x2021000508000000000000000000000000000000, 0x158400a84200000000000000000000000000000) :=
  (br 82
(br 156
(k 8 15 0x7a4119835f40209194464b3786f9f0d1589c4f4112c0ab389492a343cf9e81556c78f4ae125a3d9ccae7d298cc2fb3da081c57c89c12329e969cd9c1522836540dd054e3103be91e6bc681e27b04c249e5ac21b8f576314a8127b1eaecb57c7c3359cc20e6d0be5e33411dcda1154d050ecd1982495545487a776536853410d1b42789bafa567c4ed92d43fe00894da076e848c80e2d5481a091dc1a3f11141bb265ab43e22a0b6a1c4c531e83447848347e203ec904cc9f5f5b)
(br 162
(k 8 18 0x5b0c9584c159296c34130916c320104c2704b24799492272283f90fec59ef194be27d5229582f390c406324f2d96674032d9cc347f097341f0c90eb24f07987f612862d832de1f1a61a0907d8ac090689d04aec6403a62b07e85646824654a5b2783903338fcb891390251a3210d1632a55b0fbf838833b0a8be5c2533939a5c7329aa8494307f65f09298c964ae399653dae0f54d161510c3412731f01a0e5f33c9eb27b04cbe2a735b4101203af9c84a011f07d642a7393)
(br 166
(br 146
(k 6 14 0xde56ad218545e874f03f423412b969fc0ff99d6a75054ce75011d55c7c831d45ea00cfa4c2d24868ba7500c783f13a9d84987498bc5aae7229cfe6e2f0bc044a0719)
(br 125
(k 7 14 0x2083d5a8bfcce230119c2a4e886412483f4340fc41d0e1f6b9d88703e19763c7a723aced6a1533a9d0e025d658bc4607372ee4c67392d07a3e9d43ac80eb6608bc02411e99c1e8ac5a02413719)
(k 8 13 0x7610c5b2e21bf9261c5e77856152ec7a7c462e868de873d25123064315a3c192aa497a0f969e82ff219197486762d12eea3b2cc785e218b61d5c2d3d390321f2c8f7bc77104f4936a16aa4aa835d0fea19419650d9d2c9e0c48d5a8333a3c190a88c395700e09141f8a4d22ad2b49c4b413f8188f5b2a95e94450695c3b0aa1a0c45928bc9e57410074b0a9741a433912805fcdc4c5399f0c390832e320e00a1cdd262fcc5e13cc1c02671b896825907c47cb350a4c4fc8a0924940047c4a4620cb5755a4906e1f23433d33)))
(br 172
(k 8 14 0xeea68f1b90c499d2233dda9cc6f3e43010cd022d8dcb443169ce4c7a0c9546e3d22437313794d0d524501154b61908632930fb9b776548732231139b8386a1cb60687edc60f989e8f073341a4a861b8f5155224c1a892a8dc7a868d0dc7a8a0256438e4f60112a2da8048672193d976b61fcd0025b37071ebf80793459fc3b6bb4c460afa6e32b119250c1f1b96c467b4503466499f0fd891249bd0c4e199267c438f07a8b1f450f98461ea2c2f9199250c0fea280a08537f10c8a3e118de86453f9b829f185e286b91995)
(br 176
(br 119
(k 6 10 0x295208c25f9f2c88f12faecb3956da192a614517c37c43f61f88ecb2f6031f4381c4a9d3ba18afb67203882432555)
(br 161
(k 7 12 0xfa989cdd2783e3865b2240fbb4cc8c912b13ba4032f8cc16c8dbf3a89db53433284f2a9fc9e5324edad8be371f2b8762789c9180f91acccd76df5e94f0c0f96db6a7133e618ae725927d163e8901f5db5b45)
(k 8 18 0x620319a7cef1e7b07e2c9f7f4aa24bf0ed93d9c2671b804e63e159293c8f2fad86e25158c8ee1fcc4663e372da749e250023e4f3b85f656860ae1cf625caa3733252791eb6459140e681bcd3a6f409259c76aa7f528d9228acf76a43449c96a188ac4e8d279baec7cd36c90c1f5191524521daa941f90cad838ced903ec86469297cb5066868d0d24f9530cfb98bf76219e8f8dd5983ec4e81c3f16f1386439013115a0409c967d1e033d3721d5cdd366744e5f5b2d)))
(k 4 7 0x931c8ae0c3b573e8068a3e37))))))
(br 92
(br 124
(br 166
(k 8 18 0x590fa460d1621a08b46e09d0516430b5759c09e4d5b066d0689d0c7c97212ab2c3a60b748637a0c2aad2182c460dd91b488d91b3aa48da36a590306ad411d467008f8bc673717e69f1d2d130863e550ea4c16cfa3486169242a9f33eb9746c1b4990c844b10c6c421f41331da1f418d9d59e27c1623068dd189e227b9068627c1636433ab3d240fe987faa76093c0275469687f34195)
(k 7 16 0x67837aeef0b42caa16904460064c82f68d609b43fe7501b168a89c09f0416ce616d130b41f3fb3d96972a88634f61a08434ea17b9555b3a06cacf8fe4e9fcd2413aa541a4a1059c16230a8052a00869825a360cdec5a6d11854020d0183566ad329c42a4125e9a7c672a3e368024f130672a0d15094820d1f3a9b804e2c2a1a4a015543))
(br 96
(br 172
(k 8 15 0x2c461d05e9ae526231c89904079a7c469f1193e4168fb098bd320f3329689f1348994562ff01e6835c94e54933793fbeb93fd4878665da641b371e9580bc1449bc4cfe19ca862e94faa4350c8a5503cc1ec507d5529f24c73066dc12a91413c4c3524523cd2a3a0e9852a0f0c96848e24f439fd9aa10dc7ae94a8f84a96914823ee9bb06e4e341c9145f54a90c123e7f1263e614383e776557b)
(br 76
(k 8 17 0x7f62d22a64678fdc2f71690c1be7aedba329693e43c3a0a47a16651b44e6ef781f1a95681f31b498f4ac522d07fc8295650f18a331e8f94d3abb1b4e45a9504f91594d3a391e85f4a1e095417f8cf27c8de3ded30de24507fda61a95548b41d077741d27c87fa07b54b47f60de236556e816dd2d2909182160f2283d430380f748250c4341c10a4ca5a3e208ca4114e7aaa65ba049d28232a04b4763c0ca41bb229160e255087c47c1e834fe8b03dc823e031b498da45e98d)
(br 52
(k 7 12 0x7c5218474ea372ac89b41f8237539ecbeda7b2fa348a8f078f8746c07e09543a07a7c554527f88d0487c45e53950da0d1f07ccaa1b7b114371e8208c1a2b2284f7b0b1f0823e27a986ecaa1d930dc3e2f0e44a87b149fa23c107dec395543)
(br 208
(k 8 16 0x5a8d17d5ba9306d0490c5627b904e7053afe09f7823f9a352a612fa9cf64f1ee4c5b7611653178bcc721e6d2181e46254720f332ba40f295488c3fe17a3d1604a3c86725c94d2e660de3822d4b9ed1ebe218c52f2a16368a686299b43c2f139063d1a7b2281882b337a2ca6395c90f051a1e04af89e2995bb1f03788a4248b438790c1fa1b27a1d4e5f3fc1ba4098793c52da159fee70404e2c3c09879221241835cba4da078ccda863fd13ee8a13cfe250f3682421c4a1b0387c43c126d47fc69b83e3755)
(k 6 14 0x1ff4fa7c47f723d3fde0e483951eaa67c8a17f9bb9e7b0bfd1e723db093e1fd8adaebfde1265254f63d0ff40b01e70640a28f4248c04afa648a0fbdb6839dd2544f90ff73c5a1a1f5)))))
(br 138
(br 156
(k 6 12 0x36409228aa9474fe1f0f746278817b2450167a310a8cdf46cbe179de072789ebb23a1f0da2b7504ea0927d29aec54cb3e091460712e09d51a7d1f2d)
(br 166
(k 7 13 0x529ff6482a3018daec0f1f1761f41658be035fb9edd6433d0cc2d4a3607591ec0fd8d8bdedbab21d59af6ddbb339769d2188c671f07529c840839ec4f9391047c2aaa11b343341806cd4fd198a314fa9406920fc46716671b0bb1cc5f7854469129c5e920e248e49f127bd2226153380f892c8c2a13333bd3e2307fc3d04742f9e94a0318ab80799993c269f0bfc1e671d2d)
(k 7 15 0xdfa361f43c469162b2d76531d0a8c4188d875219bd821b0b528b4947d01bd39f15119b5b24506d9a23548bc3c0a87994b4744c8d609647d2943a910f07165ecea2305582a511a18b4adde1b748eb553e17da341ff07c07ed761f656716865d916964743c460e8fa17dcf832ec85f63a8a2a7b0b23ff3d9545a86820e964108393cfe912c8590c5a239d)))
(br 145
(br 166
(k 7 14 0x2f41fb81caa832090c5ace10616320b25e9b3c82ad41914751a551301ff0583e40720c74b3221b0321f0dc0a0af4a50e99c165a33a8cbb261e1592cd2070bb2293219073c7725a44922b0f12554e40fc99045a195f)
(k 8 15 0x5f2ed9a69d50733f4362d1a61a2d0ff859045485899390f82d521a2f43e56152f954a424a0d2617b8548c0749d48ea299e0c85a19bb0da943406c1c843e2d0ca08ea0717965461f4380fdb3aa4ee871b7f146072d21c6c4207fd7a53192905f9c1069140ab3f49902d4db6ef0691a0f64236783a4d061b33ec87fac1dd00f36e9bd4564517f81b27a7fc1f9139697a49ccb74670ae0a96a4743c54952e17f3d88cac0f498981f1419dc345a0194c96825543))
(br 68
(br 100
(k 6 11 0x423f99e3ea55dbeb74a6bb3f909ed040797c614b819ec3f68ff36ee9fc251e7b219e8f74a364694af6675dc999e2f1ed1f4abb070251ea99d)
(k 8 18 0x7e20683d5a43031eb04297513e1a228a87fd3aa191a153387a8c6c1f46895754ea354acb23519284633519dcf6993aa4d968b00f745d3b74dd65bf9ec9507d28a32094ba40fdd671b5d8454fa9b2126d1b49b3582bb2ec7ac14307b3852114a40c621fb17e4d91fdc1ff6a9ec8c7d5c218681a28e540c821e5d8c41e2a2280f9a4c0f9e756090c1e61228f04fa6095cea43090691a64e45ff92ea720b3494527b49aaaa45ffb55226eb6516410767a8c4baa0fd878039fc2fbd946b74245f167f7b6c07129fc2fc44a1e5329a90d36081c07de12dae9244826c9f533d61a0ff4fac10252a1fb06ba50c076089cbb17db283c121848bb2f8490cc4ee3d1519))
(br 75
(br 166
(br 125
(k 5 10 0xf5690c1a49074380e879321c643637c1c7a1b62bad2e192d)
(br 146
(k 6 10 0x2bdc46a73aa7c6d7623c13d99c41cf0a90ce43abac3c866e7f10905079e5deea34641892302360aa951e0e0aa08e8366707ab0c824f0d8544e1e15f067c678d2d)
(k 8 16 0x16d53681aaa3dcf914ea4310c162f1b954428710e8b1b0395445411690d9cad2e92216451548c8b43b1524ee43394b0a8325950a8c7a1b80d07ea4ecd422590d045d219e92837256e9ec0340905229f0a88c7452a7c1f6c16aa34ce0e36669d45a9f122151187ee3a571b4383a591699c1e5ccf468ea431643a395283a4a0d260463fb41c892c86824266115c60311855fc5e1ea9d0e375d976e3468384e2a326711f28717ac84600d3e153300e2d0e361181e68b0a97a8b25a283fe9f411854f9a66aa49f66a972d160e3abaad1182c0ee354a4506336f80e4c20a0ccd0e932129d76670aa94b20dcbab84acd14acd1dcb2ba5c7a272d0f)))
(br 161
(k 6 15 0xa52a8a431143502284f6665f01fdeb0d0ae1855021fd8a407a8a492cad52997c1fd25a28420b694b35929869b2c11d0f0b2450d25a1817d94ccc4e159523)
(br 151
(k 5 7 0x522314cc4fe4510d267f7714c467b2e073f97c45139fc0c4a3d6d)
(k 8 15 0x7a5c80ca654a44a6bb1d11878a62a3105fe11965f5527b2f8664f918c5520bfefa4f98188c3d52164cdef4cbe3622a7c16253283a553dd4c8836252789f28d3d97e4c01ccebb1feb654a1e12bea34be5a458be7d1c88d4a0e7f41a1868668148a648a01e60e4f076455a450420e1281ea21ad2786636ee468754b521e3d9524591468688a09c1a3a7ba9150365306878151b452308ac50a885dc7d018b46e463154a1ca897128c84a658e8491d0580c426718e983854a580f14be20cae5f2318ba6ad033300c4e494797cc46c250ff21894cc22a3aa52b84e3d3700da91180ccc164aa3cbe62365a1421e29a28e97c5a3b94c8a27259329))))
(br 166
(br 125
(k 5 10 0x190fb2d9abb164160ec14307cb2820fc994a0703f452931b)
(br 104
(k 7 13 0xcf1f5d83c213f9772e07d9246f7070ff1e6d4f9240e8beb1e27bb77341511e093cbb75910ac065922835ba9766ea834b2150f25cf6590181db417b87bc10393e2c0ff51cfa946c0713a4442cb508af712b79226f71ed4a07f8da1e4c0798342a2343)
(k 8 16 0x13cea6ecb06245a5018dd26751b5d8462543ea67030a852253724eecbd3d1f22c626121e0a746efe874b9d6cf0a8ea61c1468385e970573d4266b648661c11f25c2107e64bd94683dd8c89701fde338fcd4b9b4c24b03ec4bcfd31de96dd65e1842118548a9f2f3042a321e078264f55ea7a08969111a7c07987f2198c60c4ca345a29169f151b4299766815149b41e24f60b08f8d86d1781e68b07ee4b0aa44cca50a87eca7c772594a150f956788b1f4ea1d841c2143b2ccd1b931d07c9e0e8cd3acb9307cc0e27ed2e7b308a501c5aa42691158c5fc3e01fa1fbb0b2dba3a071b590a425248f44211a099803a58a4623e2124b0b2d264f55)))
(k 7 12 0x6d220d2aa2dde5f0b04c925f293f8aa74da4886f17b2fa34367c7d14a7516912f9065f49a34348d6d22cbe57230ff93a0ac9e36d30e9642c7f1517ca63cc10ffc560d2f89fb2caa6752a3b81f13f9ec3566152343))))))))
(br 72
(br 104
(br 172
(k 8 15 0x2c8a435d96a3749b8c1f5219888621a9a048a498906eda4316c864548868f40493489b402452d9d2230b5164948cf93eda8f2d898e88a7d9130ed42f51190cc4bf21916244922a3cdbc25b05e20bc4aad5433691404ac9f228c27b00c881607e29733be98533b63624a194c7b224d216bb1b8f64601077f154bd45924ae8acf08c92c319cf8932b348db23334308a309162c922b5b2bb6a082b5d24857bb364b456c14f1b884742d5d335ec7ea4381d2e013b998234f9b93e3a2645090844e1d228427f29918a62186c843a2d775c82281e6b94f1d1b9ed32cf0195)
(br 180
(k 7 13 0xfedb6821b4fa4c9f2aa184f0bec24f6010687d42789542f5169fcf62d0736cf62d1f5d9f68c3f8ac7c7f0fb6e8cf41f3d9fcc1073e9092a7f3d9f55c5b0f4ae1fd87c5e24a93c476d413c842f5716849c32a0137442572981ea7db5d5)
(br 164
(k 7 12 0x10cda2bfc07451d6a8fa6910cc41d1bad9de741b18a44a63db56d83e20684cb6ba9129a29b45318a1bf87adb36ba5821ed6a671361835140314d14968943410de0b1fc6d4260d09d0d222a86e7f2aab886423d5d09f54134509)
(k 8 18 0x16c2b94f3cfa994fa1a54134aa2956d4430bd423fc033e4507fcdf121b6ed59c478f7bc9f51682627488b67d7e17d914550ccf467a313d0e2d570865e7f21067aeb38b43ea0e15735822d1db50849e0700e2f2133c9f513c78f45aea1d07983f21227d4095d5f93fb6178817cb0ca6459f1e88f1550ab9a491eeb8d74ea55f441908f50e2d092285f6ba4182f941a7c923321518f4a6864f90f6c4507d41d32830bd46677048bc84453d27ee5d6d41f911e5518a7c7a2d034aa6916a8c7a53432276cbacfd216036414f038bc608be4059c0f36d))))
(br 110
(k 8 17 0x14824560d90d4ecd4bc38d22f438dc043e05c7486014e9680d0a8e9c486754b8eb4a0690ceb0e3a96ed97e0ea745dc2753994e5213e152f7fcb18421bda9c8f91d4ba75841dd914e093a973d85e6a1cd00f730cbb2cf6ea9e3f9ec37b9eef46c1b2189ecf1beaa2ca64bba8521b07ed4a1d668df2e1ca502fcb3081fe9e1f0da1c3f11d2d17e23690e94069d1b9554e02261482e17aa05d6f6db1a4740d4eb6c2e06a3d0df40b8e83452cd0746e1c1d0b90c7a0d07e65cc2751f438bc6e0fba74b4370860fd80c7d0ea74e83ee37179809985234bd82a7b1ba9d3afa479f576a56e83eeb94e8bcb4da538235a85504bb17d4b47c5de9976528b1bc445691b015f)
(br 109
(br 125
(k 6 11 0x4691eb99735c1f1458be64b7b15f6d7458386fd36b04864320e087af645152ec063d1b848f64602750e22b36a3d0cc14103aa83d10c4cd202410ce06371e8b434ea177d)
(k 8 14 0xa66994a2c822e437d1b452074b808161eb151e12432d1468b219051efa553987d4b81f349e8d01004120b21a3cb4c10429338838e9d41a17a81a86620aeb9040de17d01d170a90f5c2f570aa80d090590cb4e7b2262351e9f1d0bfead0bf2690b4790c82fa0e94c0fc8a45ea5183d0913dd2c1f307c49303ed82970703e282d25a7325d1a030dc061a0590cf4a75317927728f024fa431e9045e8f67013322c263489f68f098d8124fb569ec66a73144b5c1c7b05ea7ba302d2c66127b1d0ddb26907cfac3343e3ae17ac6867720ac7969ccaa7f61))
(br 98
(k 8 15 0x1489852894bd2aed5c19c4d7689973088d03ef964fa55f51ebb970719cdee0fba8cd70711e69d03e580ec207f8c2ce871301c0267092ee01048acaa7a4c11a12ce96339f4a328d263f93ec4a1c4c9f5dcaa2c66363a47ae47aeb0389d414381fa01fa1f734b5d9c950189c2720898e8260907dcd2d7075c8f40aca99c4e3d014f40807c4a57640cab4881098e9d4c53214626811d0690c7a99011b37)
(br 106
(br 119
(k 6 14 0x2b209153e673baa485961086d0e0133948da3f121d5d9e2605b2d9e610d9a4e66695d1a450db3e650fb61197269298aa7c7b0a86ca82e1185c2b064133)
(br 91
(k 8 17 0x35c022093c4d2565362a5c535e8be53ecb178050e2636e44fa53208ad3e01331a4a68795308a83f16f29bbc82490693f23f94b8125ecb4393e09a7c249f0d331bc96530183482298a914022f95002cf07d9c584a427da7522412494d7a33029eb65a8654660fb016d777ecaa41087e4932a4b99a64bc8c45b153b9a7b0db2c428713bb24154a2c42873884f37b9902712536bb088b093317)
(br 105
(k 7 12 0x564139a3d3d4a34a2c3f13da1c693db6c177d01fabd609f4050ece963d8054e6103fc0b22eca9d5a07fa78068c5683586f46593f292a347c3898ee8124903462b5f402813123e1e540aa351ec246a3d034a149a5f43f12b9ec3134c3998f614fb7124139a55169e0199)
(k 8 14 0xda950aa3d9e5da5c2e07f4269744b0a8430899a52af69e0559e9f0b90be8040980516951520c8cda048bc38178700b885fba745732090dd0e0ac5a3c4c4e8bbbc460915a580f30aca8cc3092d2a7165b761ca35da853c2b27d2a2a34a2824dc4b04c58ced73438a3e64c23080a541236978cc1a0fbaed2a699904908dd2e05704e68f00c179d5e80d918b29a8c4c6783efb2a317fcf68f9902612295194c5615954f41))))
(k 7 16 0x19cda0bb3486124348abd20a3c4c2087fb2921330acfe39b3cc8813162a050e5da50a908921a8f952fbe82421d85fc07e91aa751a5d844c7b608dcfb2a8b19a3cbe990121d1633023cb0bd5d6dd03f32a3345bd8cd335da265c19a2426dbb5748a4dacf4a0c44c41337d571b))))))
(br 77
(br 162
(br 161
(k 7 16 0x3fdad95daf2213fd94860f84f134b8260e450f9781a43bb0303a1e07094543e07c544e5501007a83fede450f25a943ff0921834229390c1207161b899144e4b15bbc1a435b2b994e6012ade8e6372d8645b171cc06654f95c345f099d)
(br 105
(k 7 16 0x14874561847486218c81a2b991c8c49e22e96c34560916ca4ca73a51ec4a9e1935ce6e199d90e432a73d81e4f013849f331e7593d4e1c809ece127b5e668c391899c036280b842a3b80c34128c9ed4a13165f)
(k 8 17 0x22ddc97010042465ba6e97d96b67b32d327b0c8e8324b1486f3a2b17e226a317a9e193297c03435a008c4b6c5709cc6512898ae452d85cfe194744a010c4642e742e83c8b060712bbd7e2ef5caac5652b00c033987f4b901899941e1a2043c2abf3984c26441582e1a721f1944c5669069ec7c9e555280a74712fad824188044e5600ce8910fed9d82570900fe12a97c12ce012d868c809192d87dcd0c1a4e67b99005842b049cc9474be0341d762b508246904a8d423a721c8bb01af8747273011f93)))
(br 182
(br 120
(k 6 12 0xd8b188ce950e0a8ead28918be889a53eaec2a5a4483ee2f438c433c3bf8ff76720544b230492812952d370a7233b8249554188bdfd2e251915401bb95abd891b8c5f4f6bb1f)
(br 134
(k 8 17 0xbaee16848adb66d8dc261e3e80707a84341f7676db547f604d32db3f885e20987fe17864a9d1b87c9c82de04cad14660587fedb1bf18a51c9d45a12993ba7d2c2d388cf09754cae9162b4fea707e32580c3ed400ed464168ca9419ad8b52a390ca5dd4240309834827f0f0798538c9549ea53f805dc279cb4d520f86c04322d5297437a41dd22d5d32e85b282b19ad824ee3115)
(k 8 15 0x384d23e9d27882770a825ae720120c3619ce44a9d17bf8e133be9cc7c013e9685acf3e804bb4eafa5c6401b4b3cdc9e011f4383eea55d8dc13073f81b9cc7c2b8613599982e3fc5bb40744919dc3209a243c0c01548650611b8c0645ed2257e45772b066b62e8c97d273a0fd0d1144a33064ce0b4f63e5b4c864aa02458ccb64a1a1ecb6bea52a803062da284807b4c4edb4f9686a0c8b2a0cc0e6e939da7)))
(br 172
(br 155
(k 6 10 0x279543a0f2e8011f1bca82f5894389c9e0255114bab6372b0043e37099dcdefe2f87c564f93)
(br 159
(k 7 16 0x36c092d53f2e016d86caa99a906c0f903d5dcd367b16fca96da45a7d2263a1589f736da5da60da4c756a3713097334484c8c1819838ad7420d165fd31bcf8993e5d54859da4589a6473221a4b807970ac9d5a53c883abb4c8e4f6360f90ac53c71e10e2612ae08ce415e62307eb15f4f699038643e26017f)
(br 167
(k 7 13 0xff2023e0fb8dc6528c7cb65549a446f4e390da5c82679c896aa9005533e460b3290e24cc236870133cc93a70f3b8e8ca4b9a4e73eed2cca4551ca64fa53ad9cd74162b0d03a99159075c1a1ba9c1b870908ddd5c06e9e440f989994ee0b8f)
(k 8 17 0x6c0ebb1b9cd045209009dcdb1cc4cdb2904e286e329c80449b149e0f96d8ddc60043d8a9532a287eb1a08efc0222a5412654ce983efc025e6783c233080dd97623cc02caa98733ccb8a04c98e80fd704ab88a1312352120b32c785f2aa288b128f2456c34ac54da81fe129ec3e3d91804e682a7004342287849dc0e8dc25d207eb804ee1b91a444cbe003aec021e3a1f41d739aa441915761e9f54bb42491132fd68a90d049dc5d2b89e2c588a096b82bbf0bc4d7450496d748f004e61d9523d948f3949c887739539180248a4c123abf538014132966c35383e42b61c9a288a658f0f81))))
(br 192
(br 110
(k 6 10 0x16b9b4c0c660fd97ca92b1fc07ec97c5a1a43a2c68070d41d382b3b8cc2412da868fe29c641c3e1f1eb9)
(br 124
(k 5 11 0xfb9544d3a7f093282c04a04de5df67c4a09190f9ecaa930d307a41fb9)
(k 8 16 0x3e92e254a9d7651e8b329a69431463b2aea74685f9a315e3cbefa3625c0efecf2fa4c3fa5f653f26174bbd8ce7b7d024997f67a4c368d825fb5c9f0d609123b92878bb0f33836544f43a5c255cd7b90970934ba994fa078f390577b309d5728f609c9c43617ea2e650352a8f39149c4b92bb385aca8a46ed289757d1f0fa2b5d8d84a675c81f887dd7226810e51e6f33b5c1cdc20c1ab9696b87e4e2673a8f969725711a1a574782494250481c7d543b4355a0e815d9fc0f0693a292a835dc073fd4b48078f0078f37aaa5b21a8d0b9892e9d3f8945a87dcdea10dd385a0d3383848095774ae54e078919)))
(br 202
(br 174
(k 7 16 0xcd5a522b0989e40916260c958e848c381a04390f8662dfc191693d26b376ab40d422b278e87ca407dcd2528148d3c181c03cd76b6033f87456b85c60652678f03f88b88c743ff15bbcef5494a284983f083e393741f934a7c74811580cdeb52d2317e2e1a900e7f2281ea46030c89c01c1f2977799d9823b322aa407029f5ead817ca4e057a9f890d0fe04f5d1269b51db9)
(k 8 19 0x1d2b81fef4186d0ec54eaa5263a8a19479495807e0c2fb2f839830bee567c1ff235caa51e665b4084c80c8c663a0cd2e7f0d80d5a26aeb903a230189d6c4fd0bec1ffa9748413f91841498fe25769918e99c032a949bd145c251885d1681158b67d3984e3985f0c0fca94a532571fb99db25a07fdb2019bd3e8909988ac2f6a4501fd2767c8c06cf14a24e6820b432734a8ac23457d05a55318f05ce61967ade984a1f2a97e4c349d13d9e062269d1705e2d7b52d5a62d2314be9cc7473b9039e9b7bb406bf3115869720bede621a279f7484f3a8eba655318f0b))
(br 62
(br 232
(k 8 20 0x290beeef01c8b2a5f270079a2a5bb8cc2437a58c466271705a1201b540e394ba2cae4f5e80c96128ab9177780f30ffc3aa301ae4652a2b2240ea75c97ab94489ebd07f5268b772da2acc660392a07996d1512076a1143693035e83666521e074d72f29c62331b278b447bb825123175b507e4019dcde199161e03094e8e97e8ab9171ae729916a57a4aa039f4369503cd29d188eae5d232274623a550c948581cdab1407fc3d14620b24466b562e98b82d01ad46e1e4f67089b50ffc3c1ff0810387a640d8a91d32442c640b598b4a4aa730d)
(br 222
(k 8 16 0xca952b2fa28c4661ddd22b5f8ee8b2a3923408135740b5506b902529133ba28b8033788d43aa0dc485a07dcfea54a8a55d4e08c32e344da8ec181c539281d1a5b5397c6d54a2d48d268b1d16c9301acc74a52a8a4a8660387c66ee17d149e1303b50e42519d58f1fd2b721e3993b066b8c49345a7432ee731a5af026b9996a1591878e83e3f9025e38c9a75163a03f23aaa3d87fe118e9ca289e278e9a53a95399fee42c251b8bc3e3b96a9627ab96b1e720b01e5704c1e9e461985f60fde3d0617b948e9cc13c1e3952918a56a3a2cc8c1eae5a074b40e0b1909)
(k 8 13 0x17d1e8d0d11841da97c52b9748b9975caed313379dd6a950ffc07fe0689413ba04342f44c1a2e951397ca5ae8a2443465835c8b9d73ba248f0697dda076a3a80dd68950852958303a3d73aa1fed54a5a8e8b5035c895021a294aa287896199193d6a0cc72932317d83c6e752d1793c32ef0ff672b5830fe2297783c3af7a944e3c079686427d48dc20f0ca09676a03f25ae1d30d00d02bb62a740792c8c52b51d2f8750f394509)))
(br 212
(br 52
(k 8 16 0x3b80613135f818ced55a1317b94a55da5b0a57e0c0309c783a953fdc9ba1d4a8a4b68a1e0325b2f9560c7243c78996aee0e8e4aa8a1241ae4030f378242fb1d4b591148b6890f3ba28b88201915c61e18abb3c27be8bcaecb30accb62089d2231ed07b87fb1ba87cb138e87fa500b84e425190047e5c0dbea9457f9c96d7c34570087c33538958a1b49926a3cb3758474aa247040dd3a82c51d4997d474a725b23)
(k 8 14 0xee311148d728134c5216c7452466f3b883b55cebaa45c812445ce1b4d136b3e231bec1714a28685b1683ee376ebea640295458d1c8ca8b194cc9303386d43403f2451f010be1b0319a056e3c3908c8aa1251d47d5c01ad4662e29118e92a7f16a2e611db90f0b61f30808bc322d0bb2d2fada546e932a8643404c045aeb29375760d192edd4ab1e17d6caa8a24ce646b523d4320a6959ec1cb19e5f96089e619611d09))
(k 8 16 0x17caa37455f864ac669f3bb28138f2285fe0201bf88a4a13ddc362595224023b6a3797a8ab319948036ba260c9540dc893458e8e515943c6e956d43a0ccc23a370fc4aa5f2901d8f3ab77bd3e1c8bec6419128dc4e5573090c50239166e30f4f82907a24746e551c84c18810917d8292f95472120f006b30f1cb283fa813ba293e092285f6129d43e399557230650eb540a7407f8c5163340803458da442bb544a060c27b28a45f63a275163a5540a2801fe3abb2b4e9fd94329539dc858832285f6dd3d9fcbe9d7d2a80922a8d5ce4b6b917))))))))
(br 98
(k 8 19 0x17627417d62e4487e56bb2479964e61bc0f1cb141f687308de5f3bf5c8a8e8b3264e8acde276ea1d72057ac740e75371640e713aad9461d6e808a3139b965126f1c56d26294b273d900fc8983453b207e4e32a33151d16c991501a7126395ca3c04b223cb69907da247293073daf8120127456433094a1a4103b2d1eb6570bf234b1433594084c1fe6b8383ee1bcbe62a2ffc4f36b83382a538d38e8e6bd45a04563320c9928e67d6e80fdbb5c97600a769c8603b7596bb0d0715907e583520fa8a502538ac780306b95b1f51a4783ee7346aecfbb6b9026614aa98ad16335c80455ba0c84c3fa92ae76474725797)
(br 119
(k 8 18 0x1b2d26d09a254e33879a576732f98ad9e6d1ce9e644a8cc993a91b482b458cc74aa12264f63ae64a12c393c6d5da2419b4a247b22c24d24111928e9d4c23e5f224820f03cc3481faed1599c3c660be63309369cc9404d1a1c6671a71d5901c19a0a55a434ec95576dd0381a2c87ddec52a65a4748c910acba3f1138ae0bd5ec3a460f9b7407552f9b4249f142263a14c3ecb2faf43c86154104c49c8de4105f3c13daec0fd5f33954c29909f7607392c8ce13dccecf45a64db4e611d01)
(br 161
(br 162
(k 8 17 0x114f68f219852e1bc881ee4b894fe7b07c827c84dc607292c8132f9485ee8a1b83a070c8dc3c4e2e098689286658e410895c61e390f8acaa0f507d403d5257cd35e898aadec93c4a714ba7542075d82a597b09226435b0b20725279c97cdd08a432da48ac2e729d2112c098eaed4c5f2b1fd70be26eb22802fe1c804fe3e4bac93c0c108940e370f07d43752914b22603af88a2289dea0c228790e2d3a17c3eb26a84c6486960309)
(br 172
(k 8 19 0x4fbb0fd466074945af4455e885120d2b1fcce0d3720e041cc5a244621a44ca892b024b702331fd8bf53d8fe126595502b63f9ec86952307c325b44886452b83d9e6fa2d955760e884af829e03c12ce7b3918426391bc4307a3c7ea454093d5765f3dac87ec13749a4ca4503d57e7c1a17db55336a4376915661332a4912d541994ac238b08e06fc09ac89f093e8c8ae23391b87cc04813461ac125c9761039c5825b1d01)
(br 182
(k 6 13 0x78ccbe9de3679924667244be93c4a4204ba4fb1e29a2c3e33018dd5c090cc9e1f39008947b591b8649f201924662634b5d127b5d9095ce4fe590c804458f99)
(br 202
(k 7 14 0x1c871448e89432525900c52ad379062174eb8b91242692c915763e294841f7392d42e389488c3fa5c2713ba3a370e4643c0e92b84379156a1e9f2a9c87c7087ac8210f8654c56454faf62417d8186829279a4353e498f027c6b4d4c078f41da9644652a341f9118e914030e41f9234ab4a46118deab20fa80e9d0183ea321a0843c4e8ea2c8c4e0d175b)
(br 62
(k 8 16 0xc964812999e6d50b21f0d25cd23a751d4a514339523034279da8107ed156a971d2c8643e1f1207c3a1e0fa8a75c0fc8426ba0e94ea1f3907d647697c3c64245f1983f2a811c864251492f134a7f568bfa8b6b8e91a11a2ada3c321e0a5145c11afc2e573901f5231d0e5ba5f1909178819148250394b556dae1e95018d70f018b8254b16c6e5a9c80eeb2f8c8780c0725d14065f0f938481fb12ed327ad41ff0f8913cf6392f8480caa1a4fd)
(k 8 13 0x17d914aeb301f25f01a2b8cad3e33294084f4bc183a372d805141283d5023775c78785291929d4025f08ce447c8c8495a2340b5c12270e4b61e2e1a4571486a2b041186cfa541f2c80427fafc46951d07c1f01370f03a1f1e0e965ba190905c891f4b80c4a8d2fa286a5412a5c75765f08e2446a6334089c7c320e48cdc3c392a80e3c010c97c010023727a8bd51e75390e564243f60f3))))))
(br 84
(k 8 15 0x9d4a96481390ca7c591294ccd1e010b2d853478941fb2b16c2984c8ab64a2fcd6447c96d52dd197f0450fd89a3cfe020fb84392354806543c5b0940713f56c3c1f15808322543804cca421379142c8f8dc325b7f04287419fcbeb62d8c949525b0cce8b80e8150c7885061e330995c37f88fc1256ea1d063223c0ea7679ed3a335b0fac80f30104a07098dd3a42570ba0f507d63ce4240940256a74a8785c191ca2c6607b8480900ad9eea48913a334f8bf48459438dcfaae2245d2a09451343)
(br 91
(br 182
(k 6 10 0x6ba259c5912d293a952fb880489538051efa7b04ba48409450794eda0186a244c59708b246d70094f133200964712f8041ab67ba9)
(br 162
(k 6 11 0x1ae016eb396cbe2cd6bfa497c0fd65ad82a83e4b2925f0916497add70beb67f01130aa7b6ea5c25ae5feb1bbc22c9ff5c7f0199)
(br 172
(k 7 16 0x488cd21081fa953f89ea13496283e4131d2a87db6711c8276ad58911a9af407d97e2cbd1481e131b97c72120981e66c515a056c3345918660d1182d4c1d04a04a7ae892f981a8902464b2391641f78f0f981f71c464b27d164e25f5ba71c5467f01)
(k 8 18 0x29134517164021d1c87a052a03f2eb0f40864b29d8f13eb6252548c2fadc486802596e848e2556e97c951c9543a1914965f4388ea9432e9c10e429549fcb2a1698f1fc6589a9c2e4519878b2190b9bba61ab7b67b0190d21165fc5248a5cde0fb9fc64b27b0d0b8a7845ab4b847b592303a590c959fc1d2c864342e0c94c487f940b842e0f3feb86dd688c720ffa9c1488d144c3c5aa245f29453f8b94a0fa81e261ab61287cf65f2d4e4ce538460f33fac83f1608c84ec8092511a3d4a205152a9f2b43c1309479c9f43f8345c7d2947a9d6c9d0e6240d5b0e424640263d4eb639595d))))
(k 8 18 0x7b6c9c53a4f4c99d2a0fdc49ccda1507dc065b048da730488c2aa74913a4615369cc125bd9024b71e39c59c4740261e0b70beaa4e2fe9d048c8190ba94248d52a2c8c13855b412e63683d1e155b2501e133d96db446331f4b67b1504a5404593ea74f615ea6f551ca9494390e39ebb013e8f89d270a9b8fa388c8dcf6877f046090f81fe8f3d92aecd72aa64f672479ccf6497d2108624024fe027d1f002129d194490e8913c096ba95122fd21748b6008cb694a7d571311e5f5b4a8e6237485404298fdc66a42aa3c94028999c143))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_b : ClosedState 279 (0x2021000500000000000000000000000000000000, 0x158400a8c200000000000000000000000000000) :=
  (br 135
(br 115
(br 106
(k 8 16 0x7b08fa6735c027d150128226308040fb07a702d39388083cae3e2281c8219cb40e47369d22341132942d6ec687a653c22cc402c2338a4b41e361c75c32290716d98fea3fd9960082455d63787e54a19009f4720fb07d12d820f584d842bfdd7b2612d4f0b42d310b75c0e360682c061b1381e4106f58624111824b6106b43c722ad611c9c9e6b0d8f9789436896030f1141e2ad603da43f52131520f0fe43e5e4f0d91823c7ba5522a6f778721a6d310460d878a93c2ad386c9e2d130f848ef3088c248a99013b)
(br 96
(k 8 14 0xd93c1f38aec72676d549ae2d099766b1f0fcfaa91ba30b4b66b37429609fa783faf1a0cc6c9d6b9c9c69c6d13ab4823eeb85ea0348b7ea9290244e750a4ce756d1d4367a1ea0dd2a90a9948e345532cfa39119544c553f052662b4e6a1c89e7a22846bb578f8bee1681f64a11b5c526b460a4291f1ab881a72250a446392da707c6a231e8b552991fc6c28c116d183e2d1cd39f4b65e04fd0d1183ead50f586666b1c9944f822a354d472616d9f01c4b6b308bc2d1ac6a2711e0b486c354f3aa18614cb742b1a39450521b13179a4d608a975e3d17b08823d0f86ccc076083e2b4f259baea2935093b)
(br 101
(k 8 16 0xa9b486468b48c1265d281f316ce6823e8b4e65b2705bb2618d13a4f96ea3899d4e7d5509d27d739a3c83322b9326d03ee349d0488cdfbcb4f1cc1a6d04a3c6c15238a53a0d0aa8d5286ba48d5202b3255279d50cfae619866ea690d88f4681ce26b675527849d8a5090b75c460ed4b1a690f980f999ce4fa6c9f4d68d3b551b4764b57058e6daa945a3c4c118249c968a610b6341d939ad1a0b168f81dd4229b40fae36b9cc9a8da17cce4527d47a355209f74ea9228cc3b0a8cc4612171a51ecf358ec8f19d3a74561a49a2da206a340fbc31cce2ad0b915a5b5aeaa2d11e613a2d1ad16d5982466ea47834da094f85)
(br 151
(k 7 12 0x19a0e3b1e8130a3b05b381c7a5a451047a721781a0905b34643f5b01b661705f46c2069d9c88f5ad6ed01a6d85048fc8a10c8e1706c284d9c390c8ecea1d4d229098f6b9b41c2f5b35104563d1a8ec121f8628d17838d56c410c456090d076a75998a35ae09672d4f)
(br 91
(k 8 18 0x8f193a9a43098a7a9c0f3696c462d8b476550fea32125783eaae90bc1f64f0db3062e94f1c954b4b62f2a865320f3286857f969f4aa198d259b44b0a615a276de03e607d90ce40f996824fa1743496090791e29936e883b07d81eecd1f2701a0fc44e134e01b4e467227dd325a5b07e1756c285eb6993a4653d042ac6932191c95415c689d6c345b3b5d21a25a082c753342f1f6e9d7042469558f16c15aeaaa65b40a6147c048ada51aaa46ba9d9a8d2d702fab486b3dae721f389f40483cec4ee9024b60f7691c3464271fb454a5b1cba88f1ad601a41390341e8d54824ef84a51c9f5d603c5209d960b74fa1f99da35ac9ed71b)
(k 8 16 0x1324f368271506c321e7486821c8b4c54190f36eab581a53f0aa535551549e1b1e8c81ab52d09025cc18a4c127675598737d1d8d8fad74f83c128f1d81b0a5a711ab6426736bed824ba18b5c540985190bc0aa3acc82a93529c132f3b3eb454f0ad732dac7abf196b36b429f9696635748bcd63e2bfce6358c9aa0fb5b5cb48f359cdf468985acec6e8c7d1a9750a688825ea765d187dc24d3d663f9e525b))))))
(br 119
(br 155
(k 6 13 0x7c6a538b4770a550d4e6552b1d2593985939bd86a94c8a9dc2a939bc76350d168cd220e44e551d9ab0cac044680944660f549423b17d385f9351d)
(br 171
(br 161
(k 5 11 0x660fe9b45332a16942f306875140feb550c042bca7a60fab6b981fd0a994e932ad5148c530f)
(k 8 15 0xce390e8041e3e13d32bbe91c80494c25507e0e8fc4fa41d19f687e333121d54c23981f91f2c9840ee3129546903984623a1fda11540ea2392aa14ca06078ec520587f48c03098e87e2fd0751a673d90c76e63690d8223549147655090e43ac13aa34ef07f41246309d95404d409824e68516d085e60a8161d1d9c84c7e3e04805874e4ca4f7070868d04afd1e24ba21d8a11d1945a1a4356a881a0b5d2155cd49c0d45eaf07d42af7351a31d8b4ca0ed0626669f8cc5a657b0354a09468b39a19c12e6762f251cc120f018a546a1d447631771d0ec35289d49e61a307476a52d011b))
(br 187
(k 8 15 0x2dc22f06a9e3b0fdc6d2f1f9c93dd633378b86ad1591688cca3b510d5546194c53273bb688c2885aa41b333b89c6a32954e63b1a8e5b48a1a0219c0f13286b52450d04c991b1ab688c990d8ee1f130f1d0740095c7c761d132a8271f2a9f8cc07e9541f70b43a01138ecaa0e6a17dc66bb0781fe36120fe2466098da0107350a628c49f8671d97f5521e2f1982607351f02607449a9bcee3a328cc650089aec13d69c622283d9b13462bddc1fe831b29)
(br 203
(k 7 15 0x88b2569378a914da610d8da470b853152285cee13c0542776d0707898361f2bc764351129641cc2550db68610d878d474130d8d47655452b84942038ea243d805440e6a1785ed201250ca3a6d07f2470bf45f460f1b29)
(br 91
(k 8 17 0x66611fb44de1ad11d8a512333117a885e44989c8131992aa85e4483c66530b5a8f8a677144cc1e17fc6d2f393094f323a1bca69123875323307d85e5166c48ec04a3008aa0147893c0fd369a94203e2a20985d562457c8aa511686826db0a13b2c3519aa848ea2183744333aad47cc40918b2c729e147a2a707d8be64f1a80ef80f198ec345219866cd13b4919b44f2a84830c69546a27511d9d425669cc483a8d0e5446f238cf347635010661a93c4a1a174136866130a6f9)
(k 8 13 0x330483cec74418b416023139508550d0483d1a2d26472a2198b614950e3a8a43f3281f6023e128e402414f0cc1328c346caa049cc354323449cc126d7b4106d03ece69d122a8bce26a1d8d54e8b528d808a3351d8014129c7635a31b2928c820f4580437d0a4744a31883601079dd391620a8dba6d2f28c6caa04a3404d47446804ab4e10b1a095107e4ce0100554d42ec05453c1d86a1d87ee8ca40494742338918bd8094481fe0f13188ea2c13c5461fb011bdf61))))))
(br 101
(br 120
(k 7 17 0x4c9f451048f8126d26544740f19ebb0d4289415d8a4ee4317e4e0f9aec2a332283c24099d1124894d121e4719a0827890d4e8ad599390c2a0f19abc277c46d21312c260f1688a0d1492c4b0f89368ad279045a5e0bd5a3b0ea943d2c4e5529eb8650eb68cc262900fedab448aa50ea587bb83e68a44862196a3d2c3b1a84c9d4a55092b)
(br 174
(k 0 0 0x0)
(br 114
(br 171
(k 7 13 0x770b0681ada1dc74ba06b6df90c515fc91552bf008a83621b9805b4cf231a68a5d368043594124b944a65d1db34436d711445e3b07cc69274eca285178386e3c4347804650d258ca536d41)
(k 8 16 0x3685c665e11423a7170a8cc150906707ea34d5d635c286b669469d0a0117c86885092399435058a9463c150488c744ebac1216688a95e1a536d611aece0e99d12d704c6a643ba851a07da9ce21f705e63884eb8ce8d38b59d96a1fe59c66275a20fd611c87e20b8da175a8347f25ab0e58da3386986642db643435869c424648f32ca7131b0a36a3ce271a7368ed1e8d851aa24165687ddaf9a23e15125b4682a330beb9b4bc3b6b8cc4f30ece46a610ba8838da0542e4327238cc468257b0c23549be4ee08e2c826622b6d6a0fe8cc8ec26524486d35482a1f4285d52a659d783fb47104cf7c3417059dc473a2b5124e45ab476860b0a88cdf330969))
(k 6 15 0x1202653d8759c66008bcac3a804d466d20745452009441f88cc37be1a4b3b820a1868742f12b054a20d1a848c8822b6d854a6c2691a9ddb552231985e1a12c566d2f1d5b))))
(br 151
(k 0 0 0x0)
(br 109
(br 91
(k 7 15 0x851db5ce22b0e82c0dacc8e1ab921c747601333580d3b669ad0ace1ac1fa1b2d8052ecd0ec69cd19179a80fa869b6bf2d83ca6527105db44ea90785d73aa2fc82e090687d44307b35c21767030a8a22bd4520d0499da427a86ccdc13a808bfe11c355a716b0b0ea123a85dc4526a7ebb)
(br 156
(k 7 12 0xb5238da96690242a048546da60d0acb61347369a8831b2394c1a660fdc6a7507c40ccd41fe3d0cebbda0b1a8483c00a8c1e235d303004fa5b16a3cac1f11b02d0a351e8a24f008d40c831ea151e563596d9a7718b4a39f8f62f748c45a8d62469298193c4634bd874ee314757)
(k 8 14 0x5a1b238fc289691cce438d554722fc5c2313f0b106651e9150c8ea91f86c543fe86db43b2c8645a1d86d0e2d3301fe06b9a1c5a260b5b43627971e89f7c26960ff5682fad438dae6552b349a83c2d13c6a2d7510a2d177b33854fc24692986c09b681a6d0905b385e47138aca606e34760ff235a5726a6683b07f9a59c091d9aae5547201eeb96d0a8cca6471946714594ea870b11c54ac150550c362d5c868ea15093f011ac765b2783f903c5422b03fd0e6b01a120259c6b0e5b35b98d89e069d9695c720f1d)))
(br 114
(k 7 16 0x43a340ff478de247894432351dd4ab63b3285f91da3432d62884c650cac28713228a8308981cd6a2da098474898914466d6103868e87e199a8b60e0a8323b070ea5c7f1e0e8da3d0eb38a27ed612368d730d9c27226d28a5c6d618e91c1d236108c2a390b81a6d5b449ac1d0407f81c8f5d0760e653986a6150a95123aa2092b)
(br 92
(k 0 0 0x0)
(br 118
(br 91
(k 6 12 0x8fd0020f7611c9f4a346905ad4e3384c5452dd7b3e916058482aa57be11c8a561011821a8f539f51aa36b0788026a5b)
(k 8 15 0x181a838904b040f7cd6e8b4304ee0ff037442f30356b586ac2528f46a870c4430325ab45c28b09ac5ab22d8aa9c6b169f4353ea645ba6a51ac5ba2619ada22d5086a6b16b0d6a9ca40d0780da516a9c7a120d5856cd6832e1d584720bd4a34c81fbc26b53987359c1f5141a83890a9acda52971e9d42a27db84faa70788e160959a94a06a3624b62d8cea51696ca45b757483c475468ea125b3561056ea5b52c3bd94e8700746a55103c46a138af9199484c18c79ac5a270908a5241104d6d11684a0d2c23b468cb66990d04474181e31e2d2b1a3462a0ff0b6528b2854ea2cd29e9475356101))
(k 5 8 0x480c5641218043520c1a7d133ba5cc26a07b9f45e6b1d5b)))))))))
(br 115
(br 159
(br 121
(k 7 12 0x10a049f43047f2e105486d2d61d43e68135c39cab85f0188f9603c2b5884094a826925b38842756b12d7cbc0742a2d02470a8295f0ea55325e76321d807de187f613ee760e6b392d85ebb1d0117a4c4c2aaf264fb02076889634c09d9243968875331e1f50272990a81c0fb8b1b)
(br 96
(br 92
(k 7 16 0x26850d0e4be27278a896133a93db402ce45a0fd3a9a49e1b4c83e390c86cb345b49d405ca8642a9f828627a440b41fa19a715e2f5d83f47c9f665f20c7d265f16b541fa913a8a49ede33c5e8714af87c9e4e618544e4a89f2dd054b41fa2f27b5872612be2c6133854ea5a3612152266913f5c6079f00e3622c6e0c190d0f848124615e26699150342a996d8d)
(br 82
(k 6 12 0xb3578488dd22722d22a70e41fa431fcf8a5bda20fc525a7d6e886729927408687333854ea5a198d015711f00f374a18342a72dd6d)
(k 8 19 0x255029968a44de5f4eba4308ce9ed14083f434671ca64663a098e4c2996897c4368b5b68360986c2486234a84315e94e8d61793d6c7260a646d0213c9cbb1f5da9cce1f30fea3f4f01c6649d106c5ac25deecf8af1f1a62a7e57838cc264f8b01f9218a9a615290b0541fd8107e90217d4e670f983e1b1f8e4aadd8b0cf44158107e92a3f4f2f883e5f5d83e4f4582d034e1b27f868290d11812549f8cd32bf156bc682f99acd28d5f1f815c76b9c839c72fad9ba39348db684f1f409c403e5a4cc2470d91ad7331ca6454da3a0f1)))
(br 106
(br 92
(k 6 12 0x184563cfa236c8c2afd039a502150911fe957d0c22b1e361f582d929368ab0d9a614aa04dad20ae78c86b614a845e3b34362d13090563d3c7299)
(br 72
(k 7 14 0x11ea59984550234a2e4c2fccc26947aaa2c1c391992cae81d10bc0e47498b47c070f8548e2b22c6166c89161181f6c20e3799c4e5a47131168f07f7350f321591e553c1180fb17a541d6a1f33a0c2e9ed1499089e168d048ccfa9514ec8527d494f84f9b0b44230ac096866078b13261158f1b)
(k 8 17 0x54d90a9ad1aa523cdb3230a65a55413b48c813093eab986951589c02d3fd7b60931db48e2625765166d0722d0e5ac791f3261154f13ee6713cc1fb36a95324ca553c57e8241a230a9a604af8b1b17e16e90257ec70b93c1c01858347c0d811845ad900f9168588df49207ec160dbf00e1a0fdcf96cb514c7ed8070f9ad02992313ee2974a7c2c5e25789f70383f5269114ba6cc1a3381fd7497ed221788a67ce94fabc2c4c1b0ce36cb4396f4c1b638af5cae66108be6a79915ce4548d0551a091c54a8d9f1305d2ce94686664725b6d2f)))
(br 146
(k 8 19 0x8dac23069acb46b1d9087c119cc06b51f91ece0432f8b3ed825bc46b59f4c93e990f858680fe7d321a576f4711e60a4351f0ab334838acb4429e30acd9603a799a3e5f0169e05c09db8631d6a128d14d997c1f641a9c5ac718e9e690d02e0427bb502b50d03ee16694703b588d076ea0cd65f00ffa7c371c8676423207c2f812343e810fc868a4210b29c4257434c80b4ff9acec47d28ec5e19699f51a990ed1b024f071b)
(br 151
(k 7 16 0x19cb6390d272871681c7ed6ed1b42e070482ff868218edbc4e7c4eed1f8685c12ce5a1b40ec2090a40e173f5b4f2f9d6396a87e60da7203ea1349388cb4c9e23077597843193b15e20fd21)
(k 8 17 0x2a95c46a144e4fb4cdeb504c7b654e4c9da7968426b17cc09c8e2a4b8f2b977350a32125b2bf1f8695e9f549b25e42092b9529f059d8d807cd322f34d39c807cdda2b07d89d1a1a6d348f9a20f8cd2f37a9c4560fb0774e4f5196b81a2b032272d45a94933e0b0d02a5a2b0cc7848d985d6daa0b05e0fb196d1319a5b3201ab64796c29fa78432d85cfa711b4ce29ccc26390923ca4294fa3434644601bb2329e5e10d24e276420fc3b003e4370c1e2cf392da341faaad620664ea4c909ac8f3a8a42e6b45be95410d553e1a04cc22a758f36a64e4a51a6124340a4982dd3eb58616e848a48e9f8f03ea098b469d834c354a42d140eca3407cce5331e4f2f1b07))))))
(br 105
(br 143
(k 8 20 0x15c2aef4893c7a0d07b5ba40f3aad4467d19882db19b84da0f3946a649e0e07a83f51992c151182c3c0720a7808fa258f405fca5278c2027d03a647425a441ed61693c2423384d21f8ec85582722d27aec24aa7d4c85bae4a03c9ece990a9a4308a92217ae02cdf021f138549e123a02c3970918670e8782c2baefaa9309c23933d282a2388c8615d79904bfe6875a94720fa89d1a0e1a1501fa030585face058f41e4b708c246157f03c0b0ca030d0587b58cc2a3a258cd1a9907c2a410f2650c040b1382a3f50af72740924060b0f1854a812287c5d670e90d2c2490d2c466612760fe46e8461b46069329682023690c2e4507602e16b82455fc4f0735)
(br 167
(br 96
(k 6 11 0x751e9e82c260fda9c86169f10f4cfc2a410f148ad3f11b55a41e24ca343276c246a9c7aa3578a475219de881a0988c1a7702d7)
(k 8 18 0x4fd92d4e3b61528ea54863f1281c1592c4b293b1fe883b1d1f9081b021fb84c306b3426ad0baa4c369a30160f3099e21f2b25b0d020e410bd425c08e818c2cd618ed022503472a51a8ec1c250943aa51db083a3b2102e05a48c68968bc420bcb4396e87d02763f95055392f07ac2a535168aadd169db38a715054cf0213052c3152587c0d118ab02d2762b8af02b5a51d034ae751e82603ce045a764a70a9c7e610922fd20a5842560d0e7b5863507090920b538f424ae8ac3401e2769961408868e542129007f90a04ec95cc0a9de1213078e8a4098e8a4865e35d7))
(br 175
(br 138
(k 5 9 0x1023d3082c1e4503ed826df151d054a48601)
(k 8 14 0xfc7a8cad5e9f1f89f1d5290c7f2a4790c7e9f0d076e124f789c969f184969f69a32905c17185a4968afe1c83cd2ad278381e6725ab43e071d031ca64ea4b409868dba0f895d15529f2192cc2fe070ffe0b07c45654943e3503a781d2b48895843f8a8974491812052da48c378ea8fc0c4ed1a3290681eaa90828a3d0f497472a03d44e4b068269127c9c96464892c0c74270703e24b4092b58430d468f447a89daa031192c0aca8b4a46b1685a3aa31e80c3ce90b034960f24a183c40e4567d321a93c96294c9d514160942330898a4833e81132dd278905fc061e01c2b8299433b0102c7f1484e7a0b9f0011f0a84cfe569f13a183fe8173))
(br 119
(k 7 16 0x3b13d19481ea5783c0b0911e60d4101122d2014c8e80f5075323fd1bf5a831375bf8fe3f91ab4219da94fe76751c81aa45a1f278cf5a3f690755e3f0ec3a21a316848ce2d1281a76097305ea56879827e1f09982af4f1855aa3350d48d0483f2c24f0f83e67602560bfe9503c4ffc220834ca95730e83f87a541fa03e8c75a73b0181)
(br 163
(k 8 15 0x4fe005840e02c478675208e6232b259fe8c990041a1f611695ce61f3af0150f348095c691d01e1a7395bb0126b131580c654b3a48c3fb69051a03d5da07c4617be184d2c824c95d18c37f4a87c3e75e169ace6e13ab5eef3447992c0fd1c86824962b4a895a46d0a88d32e646f08ce02e9072615299c56070e4274612024ac4611a582d141511be8ae3381da4e6228087cebcec2b033b24920872456b054920b07a9c97472a236b84892c160f888ebda53220882af0308c1e1ad60479a03519152c1e15d71d02a697092c460fa31cc1217e4eaeba31bcc839a0eb0bf80fb072f)
(br 171
(k 8 14 0x7d0ecfad24673368dd3b09019d430ab4d27ddd749d40442fa9927a945a1d0740400b09a4424f67c839074c8763c00b0874aefe2a53215118050c0f8087f254bfa2895038bcd4a033f848454a87ea131e761f92a466956874a33f8742736bc1d4c802c200a64e43e2d28c5f98545aa3090fa6734cb7634c2c1e0e41cfe462a83e073fc786b462d0c23a430bcc0e7f230e5c607cb440f53f8b40da40987c741fa307c3a0e551a8e45a121d885462d732f)
(k 8 15 0x1fc7a096b805d26d2307d552398684b3e17b878483a673ebfb5c540aca80cfea712eabac7e0bdd5ad7131080161039a5322d399f43a011ea59a68cd12793ec99528b4021f30247a013989f60ffc4e6fd085465d09cdfa0f51cc022d2b99c3e610c121d2151b49dd783a4513edb67f308a31ecabaca57f0e8841ea3f9047f20baf541f14b03dd8489f6bca44f054261203410bfe0c33e07d81fe12d7131d026962b44c1ea95a30e75a3ac642a450ea3d85fc0240c844fb0bfe8f37ec2590e98741f24f072f)))))))
(br 93
(br 171
(br 97
(k 7 13 0x42b92155c76079cc26d70aaa47304b354b266d6090572325549a94bc452aaa4133ace5b16cc22d87e2d82bc3da1b1a6e9d53a9966a4db436eb93ab693b924c841c5b01d827507cd260fd3041e768d01)
(br 113
(k 5 8 0xb6874981967a183c128d3b182411904e387c823aa52d8fa068ea94135b072f)
(k 8 14 0x769541f243002852d52b34ab26334768f048e96e74451b5724543b380bef21ec8865a8f01f2fbf0aa4a1f4502d0c764287c871eca01f34762283469bf479291e5a438ecc9270a2d194160fd03fc8e5713d4943e0b614aa027e4e0a87cd72183c16092d2d865874e91d76e9194954761abd0ebb850aa86bb46a3c120f3b2502bae17dd6c3e3b048e8b90f024150f3b01a862d04c28c216c29f809e815af1191d261d8bd26730080345168648673676500e0d01a1ab4da450ecc804e65a1f12a14760e80f11d80bb514328f08c022549a1ca84a5b00fd85469d404fc471258646010f41)))
(br 177
(br 151
(k 6 12 0x219cc11d1486ca3516cfcf552d52b8675c023f0696ce66196ce68261c98b6c30c834e686da1541c03ad80e5a211a804aa7e1d09)
(k 8 18 0x11ebf2184a7e1f8657e2d21cc88c3a0e80f1faa083507d8841c0f5076bcbc0f2182443251fc382e290b41d9e1683c064c07ccb48f1228b834e6af56a3c7a6d049aa2339824ec17a85cda3d04c2928410f114d64153824b6ad130279a0fb8ed4e4168cc8e81db2c1e1a0b7490d5a260203c1a0909abcc920e13e024556a081c7a6b160aa640e5b09f157783c74ae451307e160b4043d5b0f2903e46032d854239f0b90c578b34b6990f41471daaf3297b0d2674a7d521da943c9357b68450f1f8d5261a0205a4717ccbd1e87133bc1547b3d7b0d32071db9))
(br 97
(k 6 13 0x109554ace5b3054e75011b4aa01070bc2d071d99ce63680c987e624c3c2f7216db552953b009550acd2296c7e0690cda0e23090da38634da0f9568395c5e7446809720e9d47)
(br 113
(k 5 11 0x25412a93997a1c2f3027b89978e815eb6266507c97838947e9293)
(br 161
(k 7 18 0x1fa995b6132ac796caa190e99cbfb33e417eba41a6d21a7c4db6653080f11a3c74b627dc1a1342808fd4bc7e0fc2fb092187feed3288ebc1d1cc0f94906b0c46950870a0722874433f099d0340d490335473150688c020081c46cd0f8b)
(k 8 15 0x24c2a8ba54133a0e834da0081c3e2c2a2bec0f4703e2c2ffdc924250f98122f92542a450396c1e5e02c0d6d4a9da94e61d1f95426740db91cd52d74ea3a2c1f6128fc0dd51fb047655090bceabcafb901a2a0f4aa751c0f8b27ab781d9d45a57133047ea5e1a5241a16c4c5fd058ca462e9501a5a730c87455009f84ce80c5b0745d2b73661bc4099d13b2a5a5b1725e339d9147e0203d2bd61fe51603ecc065e119d91c4c121d9d209b7dd21f122a3a2d862a3a0248f19d5d91c39b0e2d3a473b256b))))))
(br 87
(br 177
(k 8 15 0x29c6b0a17983dd693238ad321f5f4568c1f149238c88e6b598f80911a355dae5a59e796ca572048b41ab93b4b62d8a532048ff6324256d10be6553889241048c96c5ad1af23a4c1c47498ed0e04c3e0f0a96c4ee49209ad05b724b22d9b588ff5c96c274e3582607ca9ce21ad9c738fae9321046092b0791f44740ec3ee43a22834a3068f829a370834d46783e4c0fba703ee4237d0f985a432281d26135cd98766d06abd4fa20203d43f503ed6603ae402b335358a3219275c37f849b4ae41219d)
(br 189
(br 96
(k 7 14 0x1593a68a05bc3907d85a393e96c0fb41a72bd3a4768a04238981f9811d0bee7607dcb58da0a99454120f38a4d85a2c1294190a9958532c133c08e8d11903914c2760f9bf8154281d824ca14aac16d5c83f471a735)
(br 114
(k 6 13 0x9f693074e95e21c96dbc048eb84b6394103a39b307da1e9c5c8cb050e2a41226470a80641811d2db58416b53a4d051e4707eb595c729909e6d2dd53a4e142a348a41f30735)
(k 8 17 0x10a0303dbb2a9d390ecd65a35bf849408cd5e9d230562a0a9b604247457a1d3a85a70bfe9d6b23db6a7351ad9aa7428d43535a14a4031983437f84a08133ace5b02ffea8bcc8d8510c54078a5d66b0b90821035700c1e1a9d7d1ac61093ea74edfc34872b642656d25a355295353f8da412d95e60f8b34ac85b90687cd2485a24cd383eecd56ae4df5e8106f704908ff627bb2d9a2e41a69b3183a6714690d39991d3a0e039fc5ab303d1eb96b2041d898a48ed6061d85c1fda04da2a9d1ac4ccb07091d19)))
(k 8 16 0x11e3066d6d86406ad4c92d5e0348a02035f668023e5b004e25707f35d84804fa7603d021536eb88c76609f404d9091d0351a875b47bf813dc64aa458d0b60fd2e87d1a693283c27b83cd2654c80954342181c3e15208c9825b014c955b400855f48a0d0796ee40f981203ed0a4ab5ad73fab9a83b0f218860336b4872ed1a87c49070912a86e6027b2391a83ad8325b1c8157d2f85f7351ce3a6407d8d44f31c83e53a3307e8dee5a8641e0617ff3c4f8bf86a6d1983caf155b0701c3e5b6793a7287ae4084cda1ca748c395284bacfad75721)))
(br 75
(br 177
(k 8 17 0x250eb6c549a87caeb442d1598da430488466bbcae251f1095d783a1f2088420804ae4a1f1095c986d219248a4a018c8da0f218095cd685038fc1e02190a8031f83c04321a3d479142432b685cfa0d01a0e3208c955c3283d32156d0680a08255a914ae2a4c838ec58328f2182e529f27d041fa3cae5b2b0781e070a96ca40f41ad0aa1d0080d047f161f83f451c0707f40f7128fc2180a3dbaa3428fc5a19039ab340d0e6764a1d2d88c3f03b2c3a029900e034e369040e2d356680709068c95c8f16069943b0c92ce68639c98012b9aad4494b578fc240e80a647ecd16864aeb53db39d)
(k 8 14 0x15eb44f74e864c20c8cd7c578b6c2bebb0dfe931985a079d809295d045b16ebc0f5688aa015dabc55c315ef964a7a15a81390e97cb602578763e80b08c87ff74abbf8ae55094aa014101ea47309e81fa3e04a3f012b83f4becd488551fa38ccae6d004b5b68caecd9d114ae5b47154aecb330f97dd220f9d68768d06855d22fdc8e41198ed22021280482aac26a0d55ce91ba666a329321))
(k 6 11 0xaa195f438022dafbb5a27a07ccbed12702ffa1584be072d808850081d8465fc83368432db6ce99d2a27b9748b61a23a1cf464a316d264f71af461f3010ced78d69ae506015535))))))
(br 119
(br 105
(br 163
(br 159
(k 7 13 0x1440207988cfe2f090048e3ff0765114477b22d0927c5069154a8a9cae3a2a4127536abc2fda37f072a202260eb7e0fff085107fa24ae3bb63f86d01513f0735d548984216472340b2e9ce8c512d0d95)
(br 171
(k 6 14 0x3d83e50e15c74ceca2d0bceabbef2e83f642a23438b424820bee095488c4c1e52ca9078446b2977460e6ec3aa530a882fe88c06ef068783c41799d808466d01a308a80d44ceca9573)
(k 8 19 0xcd831ff87645a122ef4c43dd8b544bb750117f2a6536b984c1304db682060391fecc188ccafe074ce1e03418901e5da8868660f2ca951687168e94a7b43bf80f99287e287066466d2a81e9520d2b045a7543a8848ea1612776d5485c2a0062f9578bfb4646fe0bfa6da303e716bb251999c450f03d052bc23280c328ac88253320914ca463f8ba4aa3019143e24132282a451d4fcca136d02b82590f0722d513a9183ea73b0105d0d11a881a23131980d36a0c4c24829573c3)))
(br 171
(br 173
(k 7 13 0x4222d190ccd6588a5d2aad4477ec35685842e61d5a80e8c4d760e88c52031fc3a99bf08fb61836d4ba03a30f1996a0bcc51a36cbd8ae0fcad41e671d0fea2671d8fe6769819463ab5690ea2788f80d6aa50e99c1d3b0114abf11aa41aa26721b9b284a078e6a235018680f078abcca3a0e812e6013b2d)
(br 113
(k 4 7 0xd31398244100c75d6d209513841e287bb)
(br 213
(k 7 14 0x2d76b50354abf7b3f83f5dd19ec665f1c9fc0c069e7507945c60d4bb07ba78686a036d528be95018cca20fe6c681f3018994307a34d4fe761d176595a8d49eac752b0808da0b15e1d80874341d03529fd443f8cc34da954373)
(br 203
(k 7 13 0x18a618026abb0c49e21f52385b42bb0e849cc6201a5146022d2b831a539804ec0f9985426a2f367881a80f4fcb08bcdbf2bb03d1c1ea188bb05848c5ecca2d09e23a3b3991a07ccec3a023e048a40047c2c120f718a4ec5784aa462291d7f)
(k 8 17 0x91228cc733b03eada571deda230ce6fa18480c0273351745aebbb19aa4761d87657098484f12bb49b46236b9d097ec5d8d5145ff83e201419ccec09189cc02daa36103db6352a69462230babf0f2aabed4a92188c1e0612a54cee69e1d9fc5abb758fe25095b52a1d15e6df5d91c8b463307fe3f91d7c6a95198759ef4233abc2300a55d61d37cbf6266733dcba3f019a7660c00d5eda0d7b39876fe950ec057c3536c1e150680474cb3b2d003d7f26a5fb0365b0d5f46c248802a10bce0c06c357867bc180d86af098fa1d3c2c3f8199c76a55da847fb50e87628d446aa5610f823469a8c22534944ed4a9e026c81d51d09845280a7a885789b54a7623437365)))))
(br 187
(br 161
(k 6 9 0x2fb3495cca1a9f27c8c9f04c88994f0e8cb162105f20ff02e0911b6ce4bed24e048cc1a8bc3)
(br 121
(k 6 12 0x69bd5ae30f0e4362d5ead6c84c248e07cc03d5b43b9aa3024ec3f6c22fe80583cbf6c21183cb31607d6b4e19066d06aedbed2890f0484e441f87e2c8ead0e84cc434b5532356d77)
(k 8 13 0x512a8b44c7e332f81ff9887786916103f46552ed7c66771fb48698339a64732d329dc17aec66653b9a7645af6188b42ff9954532144ead207f81ee7e731aaee8ca41a93a4586230485684a65122393d18d3861e3308e236119988e68903cc30b5681ea656103f207f909dc4c745283c8a3f0d148a235488495e4f148268d5e5f2717cc5220f7073461d18544ce0788ccbe0e9db49ba4341976a703dcd25a15e12ed7183d463460ff051a34387cc9118a797d067497c6d0697cc46a0683d522c2771301)))
(k 8 18 0x4892a5103fd427f0a5dc765f310426544ae8ef8675989984e15e7227f0e9dd06620e87d06213297d8a6610cc4762745abd1c3284d5e5fc303c02774736876013b9b4331d31075fc1ff5a30c35be61abd8a09a26b5bf066fb28460f0087426df410ef2e9167c8c1143b12a939efc8a38af910e83c09df23c5803ff06e9108767c16260340d0b136ab7a2d5e470857e0f8d78ec4212266d0bee2a335a90e7c57e9b0c661605c88010ecf85c168e8bdf244de47ad3161))))
(br 159
(br 93
(k 7 14 0x159facce6012b80d95008020f0a1581cc25e3b284f60688e544e82e5407d8984e7e564391c0cde56c2964a6de3b0fa8c8ec209a5416a2c1f647309bc3447b84c7e6137b683a887b038ed85541f87c7f20115f63b0b51742d26f14e59668bc1f68b6100f9239bc35b26c8be9c179659a1503f41f2da0e720f9643da65a4c2875121d4e5e0fc45e590721)
(br 120
(k 6 9 0x334484d2a274e43a0ea240c9581a716484198183fe1fa8b2879514a2d9a891997a9ce2871d1f)
(br 114
(k 6 9 0xd90708674a64e9160e215105f068b01f6be44a8808a25394ec2cd0a664cee208454525ea7338ec2f64098b1d)
(br 102
(k 8 18 0xe25089c26be4484c0d022548f42560a43ae26d1d8e457959bc0ff01afbf9022855ac244818ad7c2715e889f10687f3531d856da006534883ec764743c08ac4c23ab4acde533b4a606135f08ca60d957f2f0761f3026066f40acd120080ce4665e713aa0c0607fab5422b5f00602a13f59a54b31d19b48a117dc6ff6907cd847c3b09946771d42e156d298da0d0ec1bb67221c0fb01a44de470d365b4fc44e580cee26fe034fc723b30a1f452a330ecb42f4a8742661198f83851bfa85122646606d25e03dc4183412131d2943e53129d610177109bf8bc3f98e8ccf6958721)
(k 7 13 0x760590d4c5e751f8b45f3e994eb4d3815095184c0fb15a75b4a75f00d8b077f0c38b29ab41fe1fa5604178fccac4a8cc1fa0e17c3ff19a9acceed23e1ee54a6333697d641c9682d309d9fd9aa5090262a1f4581e31a951d)))))
(br 93
(br 171
(br 161
(k 7 11 0x2ba14a647230a82a809485403118e56a910d451cc7c72d2032a8040fea545fab522ba41f1236a80d1d0c1a8083e009555e607c818a207c83eae6da0068e5501619f821ed0f8bfa1788ec5322834d51a88cca76b5010f)
(br 113
(k 6 12 0x7caa120703dcd40f132807b9ab98bc1f63d8b2a20788a259398f8b525bb07e20ed203c44e5517c380e01f37b03aec2c1a0f77b9)
(br 97
(k 7 16 0x2fba307b543f9658e6da554695c4883f4aea300207568bfa3e551798e6e1511f8e4aa3b7b338040e1fd07c80d7b39804732ca968c5e071ecce01038f84f9390040eaa1ecea2d1f981ee6103802aa391798bf45fb07e63f0080fb83fae9230189ce606a34054415c3ee3b0791804e4a900aaa38ce0d5a9823b228a5c1511c89c67608ed54042e835b401569144e3b2a8583b010f77b9)
(k 7 17 0x10a1f712c68059601a75c20ea22896416391a4047ccd55083e90f85e20f03c5a47129555962d66c3a8d72048122f2a87c8ea30b118ab6a853987f6847682c8d52771b4043e73bf01c1d858f9cd941f2d17e827a83ec3903c45e61c470a884e755a0fb071cc7c1f2a10723f1f288ce65a116c380354952e95a91a142a8a57219cd1c2a9c2ee154729117c8085839450f8b4342ab5b927))))
(br 155
(k 7 16 0x3b429ed955a5c20f8b6141443d6615059a9b4a2a53f88e4762d328e2aa4e1c8b56b2248e19bc916e8e95493a456a0b0ceab7e4f706a7f505e3e5928a949e8c0f1d96868080be405426f0b0691c1fc835debf114650b772393ce84554b0c724e210079f08181551010f95)
(br 177
(k 7 16 0x7da8410d387d4c8e0d49ee17f5541a4105826db6d538be4ef3a1f09f301faa255178d404a561aa614eea60f85f20b29a751c42098aa39013b8846a4704ef8385f345826b41f2a89d289a8b50e9504c7dec1e23d192a021647e2f392888429a0ab43f47618fb484242d380ff4e4f6c1e1008b4a228c29322a83ed5ec110b483e40bcc0fb17f47d3ade07b35529d470703)
(k 8 15 0x1c368fc1a120ecda655781cd202161311ce84f10041a0e733495d1c03978766d01007eb081c3f907d882d20f510fc073915f607419aaaa1c8e063481c5e51439080f1c85d04ee3b83c846f1092a01629cd043e3987305a88d4aaa901df610040790c04e404cdf2466da503ecd2471644665410151004bc1faa4346d0a89a56144680a14da6a210a4de6910b0ddc1c3501f60e691cc843f5a0ee8e521790e52421443c2eefc310a0e079d98013928ca8552186a7d2a47410353))))
(br 87
(br 171
(br 120
(k 6 12 0x1a8b4a4e3430e83ced299750a7b13ee9509a292a8632a05da1e4619a54845a5d9a84cabaa03e4aa0f8d689c068109)
(k 8 18 0xd40e1381f338bf905023e1fc0fd678b45ea1385e235658b70435091d1a40939afa44508e81d726d0083e6005151a9136ae6942eb98e402233943b14c21fcb0400afe88b45fa1a0e4da8d0ef684c074884cbf6066a0f897201c8e1d0a9af6ab4d21bf52a2d1c97c6286a948e1d569ae890a7304d0938178b99a43a07f2a51dae8da0107cc130aad09af8120142b8857b690dcc1e5084c1f3219155e13b2fe2951522692988a148541ebaa08aa60f888f06270e6bf44010a8e95e83e3230da29d13087ca6914081a0852c71386f74387f845d9fc3a3eeb5287241a1695c90a88270744a460e819b5a5c2352e4db0a1a894f6850100faa8538942be810955))
(br 177
(k 8 20 0x44912298aa883cda2aa945f074d54404122110e268917c6a891f3b476720fa25a41f6883839070bea1fb87e346e17583a340ff2241fabe44e689fd0a51d126f1f0b3466d03ef841c520123874de89439aa88411f1c81f6876689f70fb4a14121344ab882048a4ba8ad517c0e2689550d4d21a8f81ce64206458b50a3543cda17e809cc4fabd443f52a86a151d0984884ae6284c3e2103ad006654285542a22d28c0313398b4756a10aa20e01eb48eb3130103fe455aa842894c056a2a7395b9)
(br 189
(k 8 15 0xd1669fc8553a2ca22891404da09072b8009c4d442894583984448345a5735668ae428b13224448755401039cd3984132b9448504c10d50a951160f71300a8bf8187203efc5a830915c420339ca942260784c2a13094cb6d2a650a83e9ce32537a098209254233984c06894387ec8b6d07cc02a2ff020d473214183ec6f750800c082d45fd5e6f11fe352d1fe2eb400868027395b9)
(k 8 17 0x4c524137a24d442208f9fc2a8fe1c83f54404426d072b809544af1244d99bc34261ab06b322b6dda1e954106f7132082a1e6d4a805fe047f0a41a13410ce2411ea4728b45bf6c5417192a992f9b402fe082fe875103909bdd66817f03ec4289598817f414388272852e8817f4aacc0d36a08089f40a2505541fa03cd2a1f408bf62b8a624422041e474a97d45ffb40c17e8e6017f05fa4239b7d684f88bfb078080cd566171cc0bf4d4be17c84d8b125553acc34426f0726aed1097c2a7395b9))))
(br 75
(br 177
(k 8 19 0x2752a42a759c5b4e4703ed0e104ce2316d381f6871d03d64018691d5a2b2088ce61d17c46b91591f342b11ee72671f95b2a09851f13a7368c288c764a2fae46f75781a158b208ad7c0fd3ba7407dab4822d42b3f448ea10717472a328c72a11dd66a145858a117cceb441c47267441c869b67614e6518e928464a8a456412394cb2060aee4a61607f2f6e63d9dca63a3e0f90a8801f33a22b541e8933819c8844b4eb91645a27a8e50b0e3361d8225288fab91211d138207e944ce4e9c5124729c28ec09410092ae420886760939129088220a9b34014481ae69c214ec381203ec2a410b97223449ca9ce20e875f55)
(k 8 19 0x251d9cd0e1f21d844283a1d7cee03a0cca1f3f2f9cc467b7f3088541994f61d7f30e68ba85035294a169ece32a3b1420e1f5f0bea854eb0476c3d2329dc0488dfd06bb51904426f700e44bfb1a2b5fc0fd08efed1a13b817f5fd422dad299dd464a03ee1c8261cb0b9039cab48d5c86d219ca343f85532beb47c76469c4943afe0b23ea6d14130808821287c73d2cd57085252fa0e840092a0b34c21ca1c4a23c4093b072155))
(k 8 20 0xea090ef3c6a0e2e40e6a3a8710e7e3b251764116a942d37b81eea3012742304e7c283ee09d09dc411383fa03efb55a0f98240d2987f53ad10782c8cda1d00f703a983e6d10114daa135681fb00b542cdae60907ca84b901ef420f987f21f71822db97735354a60e841e95315e7025187cc4e0fb284a64113a39dc945089ee71048751acd07ccd4bf0e23a1d85445083885a103eca64a5083a4a820086d850ec0594673d83faa18301f7b2413555))))))
(br 143
(br 125
(br 151
(k 4 6 0xb639552d9fc322e3d)
(br 121
(k 8 17 0xe90ab480f1611440271468380e0343cda151901cdab65e00c698186b6ab447a9240d34b540c3c5d5d81e0c81809593b03c43b012db08d33d52834fa673f7587fabb036913f75a00db40f3b4683e191c6ae19bd5e16efcb29200cec018597692da01a2b14240305eca19048d42f596d1d9156a1e27f45c8e96362482a05d0c2a49873f2d8e41bc0ff2997a1c02063eb5568512ca48542c87c0cbb179652434493b1b31)
(k 7 11 0x288ec3233328548e27218c4508d232551cc38b2349246a7e36188f817c818ec0117aec7c732ea607f82f9005549c1c341740d84bb69234b66d1d83832c2693b03dcd507b6914929607ec349a8c8cf109a1d543f229646cb605f22d510d816aa712d83938072ea26703fc34aee5c64f6550b4af3b46ad45ac2bb97008f9761908c16d30d0588c0caf6f6116c1ee491b3109)))
(br 121
(br 159
(k 7 16 0x1d5a858322e3bb0c3ff068590b0a834744615fb02071b990496c409642a0f8b481a090a944af0e0ecaf02121762834465a8a9dc06d2bb0fd46c3e0356a190bed8123ff15aa2dd009df35326d073901ee10c3412152f248af0205c0c2a0b528e56a0e2605c1c45f051a1502c2a09d1873a8726b2ca8cde8d07512d87c33808757b071d44b868261cae8d511b3f)
(br 105
(br 195
(br 166
(k 7 11 0x2308c350788c0616433b0061e1ffb5417e83c72920fc3ea390e71c2c5d1a8fd0db4eb1711dd965c635628ba06b5450d41fcaec0f1004d55e2f7512e5eaf590772490dde8d6959009dc78192cb74bc7637876cd0b24b098a49351d)
(k 8 14 0x3558ac1d71c804762888ab601af004b6392cabc760e81e6ef32e188f9164ce39c3697720806652280f33285fa075641ff32eb8b2025bbf1948a3b2181ff1d90c04b6822c806ae2c8e916d43c17e80207894474ba08b5fae013b18e3390da70c9905eab2511aeb9a57786af0f96405b4af47914351d2c8ecbaee4701f1cd549657e1e07cb2ef6a165483f90fbae511a8ead42c208e9156adf0f06a3ab65f9323adf5a8d5dc5c37dad45a87ab96c47aad634023b23))
(br 201
(k 7 12 0x47e0900332391f996061d96174fc722311ea230f3acfa0f119a60f1185fabfb81006830f21d680b02e0d46d181cb69004de010f1e88c3f2305a446ba479c8023a2d8c73f33d2a648f010ea8c1e20683c4601049db080f11ad4da727b4687f9068241e232ca88720900cde010f3b07)
(k 8 14 0x1defdc6b5152031d9156ad2df0d03f503568bc244196c023085e75e1c84a48ca2a0fcca39030d1943f5776d2fcb5b532b57bcb545492081f2249740f9771e8092db5532a90eb081f2776f2d417b9bf60f93574c2f0bc5aade061e01a454907fcee811140c3c6386ad76cd565579181ff05efc1aaf0fe60d5a9040d1d87818068ec161ed2460f1190c1fa8d568751e1c8470207c81e06bb56e6872ad478754411b283cec045a803b52f288782a475a9c88c7eb62b576030f328862308c0e8203439d83b9951d791)))
(k 8 16 0x17681f27e5b870d41fe1acb2ad010643a39638056a214061c6a96d207f1c6a078b0817ee5a1c511ff4a3427b9c51a592d9443e020e0784c826f03a2e0993fe0edab443d2c578a82ccf12293feb50f3682d2da41a2d83c1a230581e3e07898188e2d80b471d6580432734b01e321f099040d8401054da0d3e8ec02321b43c2eaf09ad8382a07ad82c3a922a455020f36804760186851035a4648101f62606409b42a61288093e8160b98e88c0bd4da450f0987446b722092f)))
(br 133
(k 7 16 0xe6156943834068e14509069aa65548f0e8056c1e004241a473f2bb4939840481fe0483985541e5740834bc0701e6412392d83cc29e3b8910976dc2c200ceeed07709980e72350d02e9761178749e350a272eb198384852b4a354ea3295ec021213b1c63b4c3ea1f983dc21a99070b472274390e1230824940d07510040e6a7e0cc691d8bc9434624b571b)
(k 8 18 0x73411287a08ce6aa856aa083d3c009c43a0b05c16339755071dc664bbb2ba1c0d06d03e1478744a331b5557682378397a98331cab89e8d4b5abac1f96b876f619b393c242ffccec70a849fb0a1c3ba585f7572d8eaec022d824662081e2673f5d838d81605ad44c2309ad4240682d84ce3a0100e3625c2f917ab4360e0f92588ccc1508c1bd44332e4f17a1c4c240233731c807d42a6746868241d0e7e5731))))
(br 151
(br 125
(br 159
(k 7 15 0x14c2e6d0fe5a20f9a8dd63b4c80636825244956ad4acb23211c9205c8629e38c28d590d1d5b4fce6a22f0d26f24d08432b0bf4265337cb8d2d63214d2c1ad31185649c70ffe5376a3aac387511a7c7605df4b2a7c76893efa59c73db44ad0341223d12b6865c0fd87cd4ec2a2390c8fa0ba94fa06abc93421353a896c725ebb21)
(k 8 14 0x1835a26a392c8845a5b3f865762e06a082da648a920b37a1ab5a20e4030737aa8b4b20854576b67f01fa5b1917034550349ff5fd81c0d971c819255a825e3d02c12069b56c0928d44465b2a8da062904ae4642d5b384da095c90d54bcd5861d204e39d65a473f51398bc0104b0ca63d1d8d4640b355863d1aa191d561c238b546a23500609512e40fb0fea722f9a84e27dc301ee6aaa768dab9c31aad838c53ea881e22c9d4ceb5871c8392336ab435093996cbc5b07212b))
(br 121
(k 8 15 0x193d0688c2e0c8339a3a5a5721d6e45b4688c3a751c91a76d2026a212b1dc1e9dc05a4c2b90024b66a5ceea2c72d8843a14229b6825a404ae72570e1640c92ad1f5848e00cd486b57184a485c590b00c348e3211db6c2b62ca55aed50b2062d82fd4148a488616daad182215142b5432612d8ba980d432885e28d048a2d7399b41a03118246a3a284748619288d484db06a1459355b2b2f00d3b8d68e2b09722927ea2cd08ecd994a8e96c6b51891238754ceed297391b41a0915846955685cad6887c406c52996474994a85e6425b2f31)
(k 7 18 0x1c8d30a1c5f735a7804e619175257e7120bac4699271c85c9e6b05e6c2aa0463b691c9393d5c07ee4123a5839091193c1c0ec8b08ac660d5507212332c94c8e2b56ab9780f10ae0f751cb8cc0ff0d672331d96c1c47f82c83e6bb4b43a9d44c5846a15a8c0e3e8d42736838183f30e44fb0e8331e414b3ac0e192b0912c57a9ca1cc2622bd5ccd65e42cb)))
(br 155
(k 8 18 0xa763afc15059255eb348a79ac5fe964667d0c96c2f27a943c0b2bd3c350e560e52984078ca7ca25ab6c260306a7c2a17c70653e0d078542e0e5e0541e5e31c325e17074f1d08faedd07ccaa6d04e0fcc1654869aa383eea6d0116809cea328e973516ca8845b1548e0f993b0c7e03cb6c316caa21d3238fd4c340111e22f319984a6470b30c34daaaa12c86a7e0088eb51a8a90a1a2736ad8b66796d8a59d7212b4a83af8c7392d8fc5b972b8b6390185ceeed5116c0ff4ec71351907d5a5f5125c24879b4e46a5b2ca942da387d444212544b671004b65aa985ff470f192b077f)
(br 97
(k 0 0 0x0)
(br 159
(br 91
(br 113
(k 8 15 0x1021a360b99fae6b87e4533203ed8412174f0f8e81d6082d1e06824dee15bea789f0d048d9c81d0f8a81e6176388ca6aa2982e3a7d0ea7e0b8e9f47214cc8de89fc06be8124b95834640cec8da1547cc8e8a53ab3cad3e1d390241a048c83a1746c64cc02764654ace17389ec523a27b8651e439905c2185a94ac430d1ae5d0687d426120e8345fb21b3d331e731210c439912546265b048ca951efe5e3894a0c9745216151184c1a12148343fe0da186b1b012923217cce744468ca1cb2fe7695)
(k 8 23 0x4914584721c9249e4fb027880cec5f33369358d61483402693587d4fa991b544fc325b1d52e03f31fcb6a35ac1d4fab50b8f0482ada36804f6470b3b06824fa1bf5a247150348c6d751b45d44e423d9e72a23f5b179c5ae3452452a500807bb44b29221d1a88bc013a9a5d65181eea22f6d12c34a8b74fb462c9f42bb22788727d75e08094fa05269406d1009d813153a8a407b9d4b27d14855440e4248e430fed3e1fc9b68425a7e5402ee290a80da2762f8f1b026950072a153684d24ed9a3457676cda319c0f99b55a675a8fe5a2d671197f1686b3889ee010b1185412238028d67118e47ea61476c035a89a547e1a0c99c723f6d1f))
(br 121
(k 8 17 0x1a40ff3d9ac0f747925328123c123a1ad1e1504b4a049272479d492b64087c0f7389f9a2293a8750b0195e49d15f1dd032a0b82eea150de2e75248550c0d048a42a49d117c6b2486a39fb343688c93a2171dd1c05a3a04b32a3a5b1d446150b82e1511a1846150b84d1da272a205c2a8629239faed456a756684fef68afb531b5dda281391787d3da191c7e811f3448e3aae2195c028d0890b0a804dabf1d9908e533496a023ebe5bd7089338e5b66f88fc89d51fcaec4b09a395d2408e16c55f4899f2566f08e6f2ba444dc692032fd828af8e53292030a8ff443690c46962fd81d2b8992c7e92ee2a55e260b0185ee15118e5a2471f81a5b048fc2a2349811b)
(k 8 19 0x1b3a8afd0d8a4eb327b02c2e75158990c511659c241b0ea9ccc7e1543e1b2b0fb2e1b538b29f0d3a9b54ea27e7b12ea21b550dee3ec3611a47188f541a1f9b42cacde448197ec124061a6d510c223d081fe7d515507ff399f4765603249ac64378a84c23fda0a976138191cc26f24868de49294aa987d608eac15397924640f88fa2f35d8fc6cb21d654f6290da890af95c770c92ca2972d9853239008fc249982f324b036922f018a2574b09054a47e420fc32123903fc19295fd1)))
(br 133
(k 7 15 0x15c05854fc0f15185e6392dbf9464212aa31d0bcdfc4a4a8e135a89cc845a1991428e4bd962d804eaa31695c3a393a9ac02093f30b2d3207264752a39511acfe019ae8c725e15f66917bf884ae4b3b1b)
(k 8 17 0x13d46caa3f2b2983f1ca899cc20e96c638583c122306854e404ae16c04420e401530bc8a895e5c570e944b695074b695c71083589944ae3a5b42c8978510eb49cc288fc2c5d449cc340d1704c2ebf0f07454392e9cc0f1c875827676010aa5c3f14c874e617516527888d0eb495ccf70980c1c8fd406730e817eb6a54120f1307aa4807dbb85fa019dc7ea32a0c8e398bf44c2f3348d728b4c2c1203d506510bf44cd70f118268e96255f48a091c8fc3f098830b01b152c1fa8788f4c0fd43ce615118bdf0e8c6dfc5acb))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x2021000500000000000000000000000000000000, 0x158400a84200000000000000000000000000000) :=
  (br 123
sh_0_r
sh_0_b)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, true), (127, false), (117, false), (122, false), (152, false), (157, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x2021000500000000000000000000000000000000, 0x158400a84200000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2.result
