import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2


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
private theorem sh_0_r : ClosedState 279 (0xa1000500200000000000000000000000000000, 0x58400a80000000000000000000000000000000) :=
  (br 146
(br 166
(br 192
(k 7 13 0x7b9cd7e32c710548ba83f2253f69a044a0f885ea1a7502817bb39d40a231101a17b8ff51a433b025178292dd41f91dab96846c1a45d447f97c5a9146a1c4e76075108676d3779dc12a1ca23bc50150e1f14086afc27570d4840d07fa5aad5f814a2710719)
(br 115
(k 7 13 0x129c71c164d4881c494291abc16b13d6996ab71981e6d34086aac8c92715882c6681112d2b8ae33268460d05968412bc18289e31113b2dc7a87039021a1d858c8cf3b0bd47a07f57e33059c4fe3d1143)
(br 108
(k 6 14 0x5f93b4d5a413faecad436a891639049d5a50a1d2da4ef3b90d060b3b56a4fab4c340c0505a1ca24315cec871d814352434cd6d207e86886ac7706c084e813b8a24f40b4c421a7107)
(k 8 16 0x77b38b349f575b4cbb2683cc331381d02491788233324aecec754310aac13444aeb221bf2f0f42208a483417b87a8246a93b8927706aae443b12c9a232d05f2a925b580f362a1417c95fb504a95a92d8a9216b3d8271bf01c7ea24e108347a258bc8a9155dfa192823078894424180c5ab2910144a331384a46213b03562711645a0db54305a07489183486a2160ec02491fa1c343b571e84b127b55ab33ba288d2d2497c3449169dc8716c28ed5c773d591cc47981d655642569aa57169dce30e0751b7))))
(br 180
(k 8 14 0xb5768dcc55abbe7c1f517416168a6a2013582c5f22d070b6acaf6eee2e82c8ac300b141a97a35a45948c68ec8a017d114c507c48b0616930b50c0c254988a027d8354b0ca6775085888257d095865a01374d00f8969b80b115eb146e9a633d2f457418027d452c93b5407c5f4a29312a681f9168049a0737411abb6775482c088bf4572701c8483411b95a411b9e8bc43d0d50e01619b95a570689c7a0a0708884274182c96211e9040ea33e0dcf5aa034333)
(br 161
(k 0 0 0x0)
(br 176
(k 8 19 0x13819dacb0d62f95480cca4e0bf54c1c299690eac9103fc139ffb4169321818d6e31752c06050700e0a0390d582d7d0b42c444f939fd244fb4c0f5e0112216d635bf9b98816abb90c52c914bd2c13a7c8aba01b9096453b858893e3f235527d18c18168645374d0df605eab169d1e3ad4519111aba0128ad4864b5d49b4c934d2b876a203c50a38e7307d5a6b537d835139471cfa079804fcd346ac9691a9f6d9440613dab4c0391498860c5148ad5a692665b84e5126e393e0fed2c9a453bda8c6867a4b8640259288cdda6f80bd5f5ac7a571f9443e25a1689ee459381)
(k 8 20 0x420097b345a17a1b158e4253245140c2846b5a5ed2164ec8a214b09c421f564bc030c8fa45013f82d0c964cb6a4e0b72166e40fdd64ba43264b01b9ce20107f207de68de7d207eeb201c7166d47d2d096a2078b9c025d16c9888453e9dad42d2e9fee4226e9a5a821075090c7e455d18dbbbdb60a30f6e8300f89145f29f28dc9390cc7315d2b522a7e0c41b7fa56a869a53589cedb588c58307f5ce9f6dda9dd8cf4076180e423d16425c16c8b2255dacd2e713f165627b8e0b5644326430bfe251b842117d04d37673a9693e3221acda9987ebf289d4625962b0c7a268c45e1e96ba40f5a5301928dcb58a2fe536191644062ea875133aac0e42919381)))))
(br 118
(br 115
(br 103
(k 6 10 0x9e8c9b0a871895417dd5c29cf7d37422290b49c2411290b9b48346357528c0fd9b45a09710166d21d18449e357501)
(br 98
(k 8 17 0x63a3925861f8e39748e430093848a4ca2189c1fa89c0e010b6484e52662182d34471740892124a4eaeb0b328c30b2e8b8e20fc9d429eb632188325bb53e16090b87ee4305cd687149c44938a1c869ec6ce1742c9f2e93996c643388632185c3f29e4d2509e75b5328e36330cc64d0b29013d096270fdc9b3e07c74c02a901241072783c67cc61fba971c0f30c40227294085cca1a0ed27b182c92527aa92689a1a810348e4d17b90359217209824f13cce24a3157)
(br 110
(k 7 13 0x418ea01112144aa5009e86926da98dd65281e38e810d0fe5ac0fb07d5d627668f42203a1b6b244d1994a7500ab4f522b90020e271eb6b049f3691434a49121866ad6310435020490c1a810717)
(k 8 16 0x17252c76b4393c2f8b058e0d31f3c5767c68a3cf1bf44103c6b5886170480d318251d8eb3219ea072c41365822799a434098d519b5d602e094f51a1c9a813d182ce096d71551350242a0924ca2193cd6413d3242eae1ac349b1afa658f54a194826b409e8d61a0fd0348641a31b6340494ea1e8c49a094534a42a3404fa8721fb40fd694d2852493c6a1f34702e6da302c2f33d6d85c8647b31b42e3f50fe48d4f6b0f4d63387750534602d979e8d01ee1718ba955ac0fddd4178d8712e3817a311c3f95cb0c4ed63e8bf64a4f0709a52172181c3682c7ee0fc82fa9eb673dd5479a8111))))
(br 99
(br 140
(k 8 18 0x224664d1e91416b1914a4774307ee175b63366e7ba9540fe40a292c8247a532683ddec6de78ccf74a0396858ba2da14f6513d14535da0590ccc2d4285ee124a16c1eadba8b58c1e934144e07109ac3f7135d54a16a92890d1a45e709453bf169d431bf8d49e77298b4427b6e99d4a856c87e4db428172ca233aa8b4ff2a15fd88d6c9ad64ea2d2a8bcc3a8590c593a80c6616bb83486c621a15768353268fdc531141ff12ecc47f8cddca6c60912ca6330b268bdc01abd664b430698c0fd50c0ff7198c9ea6773117)
(br 98
(k 6 13 0x14a4f269ba0a16850f65ad28050a4a3d12b2c5f57b0bcc0e85e70be20752be9488f93eb9c2f3750240253004a4538126b381ea19bc43f706821e59281ccec612c940e755117)
(br 182
(k 7 12 0x1d4756b6689a836689f0cc1d9c9f7566da85f700945942c2c98d0b6a75199940f37d0044d19925526301fa41fbb28059c943142f384a335d814cace0fc94c4744aa9c79615586a6db4b318af4d449887cc298cd2c9e45238141c4b5993cc79a59994ba35a0ca66d311e89e53637517)
(k 8 15 0xcd0f642cd358d54251008585cb6a1402ebce50928620d19ca5f4b901abca6e318ca9591499806273114a010b4294a4a0309062ee655c8661605a98b8cabf4f8c49a015099aa5ce5d2693c62168d0483b994f58c6253058bba85b0bec5c0f173974035cb25dc096d938ba17268687b073a8ea078abd749a4f0bcdb51d53e2cb59921149252c903425749459114a592fa095d0a7240665268cdb612a1d4414e59473425a84a7662718862d63507145d42c513a403829444e833a8580788386692c653ce28954032eabc9a4b06942253eaa94429aa9d4a51406a5934a6830c5d42c06a0d52d55d1882c834b091747))))
(br 135
(br 113
(k 6 12 0x3100c251a3b8b80a6b259945b3baa41292355cd681a17034198994ee0de6553281a689c7a1d4b2676d3bad412db3ea4a1867e73e85c9a0d41)
(br 114
(k 5 9 0x1350cc6475a89e641e11040e439a87a0a2e67)
(br 103
(k 7 17 0x2d9b228f4076d3343452271acd915064d299b47a3a8056a354909db66db913e2710701ee03dc89fe0d2cbacb42c313ac9a073b974a486fa4112e52070d5b46241e722542352081d723d17)
(k 8 21 0x104430382c12eae90873681ee71015f858076b62b35061a75679f7842d4894c870bfe41618f54d2d5a695c8534b468c41c5c0247a839b1880e02d6278f73401038ae12172d0061ca45ba28914567a38f57225b0ca6b517138f5a6cf26ec91c070ba8974621609e8c4720ab9c41612eba2728839ae6c7a490909c18ae89c1c8e832494a7b4b81cce1fb96904340b94e8c62631a40ea1169675e1a299259a173d431de164902e2fdacd42d65d418f492354301ee431383817075692505b5641ab6ae41eb691c410d0f4a6dc2f8f39f431a345aa62998c82db21869b47ab9175b))))
(br 103
(br 164
(k 7 16 0x312995c82679f46255470a6c636aab4866692f935d486c72091c5a1f91f45a411f98475306884da621a9b442413eaa81833189081f24123838830689505225318955d207810db6374b9c5a070b2991c1a513e922533681f2c9a14f1c420755b9)
(br 122
(k 6 13 0xa698c662d1371c0e81188596a8c4eb52485a7d3d6681c071f4020763b9109498e86413346a3af850c82076d)
(br 94
(k 6 10 0x1afcba21b75640f170bbc6f516acb848627334894c9a31b5174420098dd5942c0c42c02b2079994af923d89b7b75679ec9f72adcd649360e03c416c9429740e5a0129)
(k 8 18 0x8e6490cda921889c8e0e4d3480fa80c7a6903a04214081c5a3d5907e42432a181db58ee20d40f17b28ae436b2b3cba078b884f500e68c97b18dc25d71471c47b00f0a185cf0bd994434b80b36d4c900f750c8ad7344d1ea5cd2cd5aa187eeb24d89b7281388da4d652fcdb2c62015f98c18bd804a43d4093596b42eb29651cc113c1e2316d976d422daa1ba81983c40fc9357409437b086123329935d44359c71c4695cb2e8450ba954e242970701ee5926c626326947420101ba81d2e2e5d41f9759659251712d0b134826d0b50a7b690824734bd8050a2c96a48830203dc42410725))))
(br 91
(br 155
(k 6 12 0x1ce06b70aa52711442ccc6aa148b4c2cca51198344f276d40807b944b27127c892c06ad4d442a6c317)
(br 113
(k 7 18 0x5c708bc3a85ce05dd4e2c97d1f46d0b02c3502170348f909db42ec96c831b689d92623f727837fb74f6970b2098c2ea11387e43ea6485c1a5fb0c49e860a60d5d47982d9352b205dd41a2341f952b1b8892273bd0b9cd433b65c5427d1b59243409c50f76b2c1139b2c9553d82ec93daedf73ca98d14a945d81ee2f34f25)
(br 162
(k 6 14 0xb2920b138ce1a1709c1a38d6b4c2c314916cf61a0593ac81ee7b35aca94e22727929542c85c4ed68712a887d4860b9541743a8994ce3f3017f6cc1ee8d349993c8227cd)
(k 8 13 0x1552d664f66aab2c963107cec94a078804b43fccbb84ce59170042403316b145a702653b4db17199024f2992add04144c62ea62aad44a6318c5c34663b9042e00c637717699054c592880434661f539cee031390413e593c0f10086e6d18695d01994a607f4672c9eca28a8e3333ccfe103c4ca011059ca90fdd65021a22e48e2471285c272c9740f10099c3426346503e45501a394207f5860fd48e4e1632b0c8e27293304eba47c87ee554282d0b512d9225d1982f32e8b48e4e6b25090246b512a8ee032891cd6b26202fd6b0b03e21a33819b))))
(k 8 18 0x6a8d359385fa5d71a0d5e912380f731a441f5469b5520d5310c5a631989ddc893883ee9e10adcae1a9996e5d36b24f43d5311c32586630b536691c5c0d6d1883fc7d1280d3f8bb4cdaa6d2960588e61a7986a62e2709c550fcc5c572921bb8ee0d2182c2477330bf605c6a1f999ddc0d3107e6138e3b8250c66423ab346613c5cca86da0602ca51a31d142ea3b0ca6c716858342ee491d0cc67a5a8b53d4489c3592291090ccc0b38b248677310a92d21db8aa2890b0d220d0b128486507b8ea592d9b64b22da92246dc514894c2c198b5f4a42d329a4aa0b28835224702d4c5c27a8d5b6e4170480799dcc466ef66ac96c4a55004ce5a2181))))))
(br 125
(br 115
(k 8 15 0x4f81a860960a780fd6e90ce22090cfa4d3b354382e29048eb1a07eb0441049346224b0c131a9e1d8131ab9350d61cb4439ead9d4ca9e7a0d169ad968707e8da0bb91545a733a8ea85068281f960b59426b2099caa452f439d88736a79d63404ed9a7570b74fa1db74246d411881bc59b4276eb5ca34fad68705ff04b2d0e32a521404fa0a15e28d6a8860d6d136e423eb4f214d6b7648cc5efab79e1d4ec5f331c8e0133b5afc5fee834d6134528e41553543875a143a950a4505a3066413b46ae49e368d417b95b2dc925d2780452b92d07)
(br 91
(br 164
(k 7 15 0x1d7d7b21fb8846b0fdd15ba37485361fb8489f3649b4ea1fbc69362f4687eefab25526c4f148689ed574a6d0c6490d3c528e1c50cc66d535b2e4635311bb21fb90d640f12d3280b01904a6fa09529b4141fc81a1643049222cccc8a910d1193cb94d8d51c7d1a91d4fb44f13e246a6b298140c0186994a66d4151)
(k 8 17 0x452783eaed06a7ca2031241a1490db8519aa2496ba8e0a22ded0b2ec2fd0185502ae98c5366598faa2052dc486b0c1742cfb8627acd85e0fca94ab0fdc273d1a753e81686b2352a86ab62921332994651b2dd6cdc5004b6597d2882fd29dbb258615421c52f086dc5a052891c25047525d64aa050862f50ac954495129ae804008bab26528a495e030d29db827a443ea35a859af6450090d6437eaa814d09ec7f235510b6d))
(br 123
(k 8 16 0xf54a2e0116a6cea7161ae56ea119b3c1f7177d0a6822d0cdd43120857f82cc67aea18c98e26717969b53c75169f522310194cdad6b23eaa8525d966845f3448ea82008eab22d3eb58c8c14f07cc06be8ca8c330ec1f33da8d049e10cf482337507fa31049071d6484219e82462031980ce4f3c024f29858bceab217969043d5f90c1a10486762f2c848c85a2e07682b55c8b4349b177d05)
(br 119
(k 6 11 0x1bc56e8d1da84518820ff5b80c0d5b85c8f726aa2bb28ca107cc1fe3b0080c2d6e4706dc93c62875913ee031a8b40226b0ee4821705)
(br 95
(k 7 14 0x6d0138e2d3d488cc0d47ea213d368c41fe5b914766d07f9119d4c58633210848ec34f02821359b56e1a650ba98184210c19150ac5295b93ca6433d0862293d45fa2aa353c5eb742848a6ed0bc867521311763d1a8848a86da921142e0c9ea254c1228a78cc030569)
(k 8 17 0x28c7d1a93d121aa583dc8946a4a84d20a4cc2e06b35b48e49b9668b65c0fb35a8d124f1a853893a8d52c0fb835362083ea8d6d07f89e4329904ea3a83ea5d6d49002168d02c5c923336dcac8fa4b8d207fa868d726aaa1d564322d0046ada0bccea6d1994c2f360b434ea4724dcad8a52d9eceab935134eb7512466ad26bad05f476422385a7a413e8da9b068fa0b26cfa2dad3d4881f35326905a42e0128cb229e18dd6d3da8c023b410ec7d0bc29a83b452c908185917b8942cb179ccea76e16e9f403f2762128998868210d8cf4daf6214866185f231288b406167602920842d8632e2442c33330cc67a3e8b45c07b0b0b87f6858722216db905))))))
(br 167
(br 182
(k 8 18 0x15607ab0dc6ad2580d564971b0ca24b9b01d5aab211ee2844119e9b8379a5a46dc2f1baac0e9b15aab3d258445ed303807ad25cd96ae896c3248ba423d1b93410a6d2c374db5134760ff9242fbc71ae4edb61ab4ba4d650b01d9a2d3e846036d945944d2880e0964d17ed9b88bdcdb28b290a4412c465fbad0586aca479b2ccaa63059e8b80f30b87fe9f3199c160182c2e0bf412df1bb0cc7aa2f7355a60799cd5a5d4882d2405088914b13a89ccc5010c98d942ac0a6e6f91866e4907cc3f50bf4438a82da27d2c4627008ab4b718f5678a2e945a61737d85fb4d02da64d5902e24b31b88d6e59410d)
(br 166
(br 161
(k 7 12 0x1de11d68fd55621d5016242709c845a0e0d4084bab2892448869241c4e47ed09312031a8840f99a64c49289cc17e9a617e97868841f142f038f58a355981adf2b82107351ea58922103d40e058901d1c642fc8347adf61db866c2928ea6a128d4140d816183fb1ab4ce60d0737)
(br 179
(k 7 13 0x1642fd02a2405c3598b32f30cdd135a598343540f169a5d690966ad42c48389cd496210090b0e1130d0e6e0c82c143713acd861102c14b40509ea426182e6c1a0f6a0fe4ce8509c1989569784e07e50a1a0eb3088b3114381cdc0b05c712d521b82cf4d51bec6e0394d9907128e0871915cdf556a6a03718bff06aa6cd86b791)
(br 152
(k 7 14 0xd4b577abb7c073d94410d68952e4c2dd30fa8ed211e8b8aa5902d594b2a9e886d42dc6021ed03d564b601ad17425aeacb146e07b5288ed10acad45ba762039bfde2fe85d112bcd5617ed665d4b038ae6f6a4e57b15065d139de44418f45fd439dd7416017cf6acccf12ba16ad47616591118c551dea9ba44050747)
(br 197
(k 7 13 0x599669b31a445f5a030543b488476c485fae30b5a60bdf1bf227b85facd4b07b4b931790acc062259884e316888af305ab02f262d778bff0d58a460406e388c2e1ab3cb69100b0e84af31be1fd096ba5b2b8049c6db361ea99e672b8aa5b009ab350f8a8137)
(br 98
(k 8 14 0xee0511c592eb7c174b40b1436cc5d3b93ea90d26f7c4b572a4449c0b31b7d5a4703d4070882c9c0d23891660a2b714d26718c460b2543814dc5a92d5844f4c31383585129ba0684162f7188c8e5592c9e6c3b7549d020311014961648c0f35492c9d021a4089681058680b2333814455b122bc42c6b56a0525ab00b12225691c1667373d47d9365092dc659a244e1a0eab49b7c7a448d4160a2ca1502678710e7aa94081c1a9169b0cb761ab9b97ec0b289c6034ba24891161efa44b738b8c5944a38c646ae21cd5421161b8c8f3608c166e31d593e2307d445127a2f7)
(k 7 15 0x43a84930d52d5ad205819221703ce04271782d026e428d5c621071e90d585f2570887a6e46b35490e0761acc2ea17726ceedf59818f61dac954a2160aa514faa45f2b3111b80c0e9b47369660bf4af3631e817ac9cd742e031b81d1c5aae858b501cd91e44dae22f7))))))
(br 198
(br 145
(k 7 14 0x9d5e870288e9363e995c0f107fca25a2cc1d054683ed34c2da5ae4425e93c50b9472fe46f9ed17f56a495d1cc112edab1457108440e0bed5b6a46672d5dac563c9019a6038b46403108f48c3ddc8971c738b4f427b9b5004fa510d0b)
(br 208
(k 6 13 0x1df9248b4ec4c92487d5b6d30c9cec4ef630185eeda0fe433a383ea32015ecc78e1266c2237b5288596adb08506524123)
(br 199
(k 7 13 0xeb0e4b9b5c83a4c074881ea6e920fdab9498935a6917edab24ae6d03cc523184b352683e5261a1fd08c1691c312c34ef220b00fb0dc7699242f7b313427e97f2232696924371c25968deaaf64c89936a4e16cfa7b118ba2751da9735a0e511544a5193210525d1388c1b6a7a1940f36d02d2d8975cd2510734c9a6e1a3d41)
(k 8 16 0x2e42fd5588e7a0fe84991018df2936d36c8e0feacc27598cb26212cd042aaeda86ac4e72a8b5557b009f4272d61924a2b306858510c806c52617c85ee0b6d04f362946995921449dc6036d146466d18d93625a88c2c4e42af30705f6ef549361272f0c8e013ea3aac57b508944f442ca1979c2ff632dacc0bcc44553d96d1a1aa1d441d5659aac420716904e62bdabe89159ad41dbe07aae4dbabb70732ddb21634411aa95f41fb008ae4d3b2d9b82947638c75aa4b7d26ab41d9884ca13dcaa27ead5567aba1a13cda62934c8c93630ca6361908395f242dedacc10b2842e76249904347ada6fb))))
(br 110
(k 7 16 0x2764803fe1a290798bea5a21388b2820b8d71483a840f152908df243d1f4b2a1599788577aab31085c82b14490277598a435920e03b54dc408bb9c6ed503ea5223b20bae46eb36a966d5690dc410dd70ffe4941acc42c908949ab181496434c308a048cb4e2b124d4822876990e116c83ccad42a1c91138d4838ab21905f2c31a8a58c2e34c6e51418bc9322410d6d)
(br 102
(k 8 15 0x192e9664b699a6ba2ff0d5895a350b852015b918ad7b0081ec4b1328175b805a65a59932dd1c4969a0c2f221b52208b2db0ffda6ed138064d0e112841c074117f866c4c52ea480e93208685db425936b4224704665470d4757109d964c5c81ef969b2a89c460e2d7b14abf908cfe223865931e91d2c4e551ffe78325919459470b4cba6966d269543401fa0ea14b1388c0735010b)
(br 94
(k 8 17 0x32a0d1c82270d2488cba7ab11381e22364b6c2758b241a0e34c359322353251c2e9e80c46698682f5c908f5cb4820bcc1f98dd02220710484ae169672235cd25a374706a07d8175cd2571ba0868651ebb8355ac9172e46a21042af3072b714a45fe314f4cac31081c57985fe56e281fd13acc1ca56256ad442370081c2392028dc0e822f16319592373240417c096592e71aa24024d17f8b1649c45e652490a6c2338804ca0d4d9274c1c63119343722445366293434b223d32d139720304f72b311934960b88c440712b712c4e234d839246e8e438dc9ab9068840ff49336b9068380fa9342ff5d59b50b)
(k 8 13 0xcaba4d5a805921706a2e738340f30be7839e391c35623b91f2574230b45f0d8c55d701a6361c88e659415685c7ada0bac4df2b8442e85fa2307d754039a49406b9c5290ca813d018bb1a84d44aeb3ad4ab507498933b69f3992ad0de20fde395acd268bed526b22cbad4a078934225a498b4042c1381d0ac56524a14940a1103d8954b232859a62eda087245d1d868a4aa224766b144620ccaba1a230687b9ec959028b806928440aaa01296308c7a29d701ce20291e983e71c8e0d49ac995ce1c4d40406acbac226703c4025a160f4a406e998d642eda1ff7b)))))))
(br 97
(br 202
(k 8 19 0x48a28a2154aa9bd903a1d45925237d92cb68a8e0522503f6aa51d721a23adc422588c420d510b0b54b4748a1816c65b95a515f94b242e6492d5a8324ae428af506521724c287c41bfee4551dd692c23125c96ca24f4d8a38ebb5e94d5b8a3243ff58892b9258696dce634702ea23b73e3a281124aa9d4a62d13a6cc6867a3e914b63d6284a279a4bc2117828854b0fce4c5994c9e21518c8d28d2891d4685250ffaa32f0704b07e8174cdc352200621bf2306b4c2f11fc5d26aa18960356b1a445d041124e3416c10829fc101ceb1ad3190228a17da7d5c871724e7505c98440ea2034642e115b6d)
(br 188
(br 162
(k 7 13 0x14d5bbb4c642a494c7a0dc129a940a9f3d946443d1b9342e0c9461421179a0844a14393d0ab75c802165b894364c51144ea1b924c60a1149d08026343ac614b1179a18b9c152801b19f2290cf65107)
(k 8 19 0x8b4a4c7d8702d440b289f50ac5b90bb3e3e85a38c5370dec4bac51288d5a37a93ea7c8e23a29484e890891d26450d01a1110beafc11510eca20d450b0223b1685a140f5434d08c8e0341c9ca65a94ee40f5b70292d2e44e8f3ec701ff2b6258afa0bc6fc11510b02223bea7ca58c058356eb973a38a38e8a62afc44939758a1663433d0147a37288a22123a5d8a0e2de140e890196e03038dd1407510d410a112a15ed5c0713ef1a5a10ae4233ba357e25a39051407a9dd8cbafa1926c427b08846111ebea44c68614972113bd0a1419075117))
(br 216
(br 162
(k 7 17 0x52a4ac4c74217996459675896c5e6314945a692530b8061a0e271d2023b0388453550280ea25b11a4aa303ea0e2f5914c7a0356b545d042a9441a07e92d8b6551e8b8173f8a1cbab28605d344b1d453deb101d05064e00d140e17509650c00c5d0506a10d93)
(br 164
(k 7 13 0xfaa88b68e17883703d29fc22ba0d4701849f4b329b9d92ad631235a630847a2d88ac85547074482d4d48eaa180683a89f4529c4ea2108a8964120631a47242bcdaa553e8154c4b548b44b0d4d22407223d430b)
(br 161
(k 6 10 0xa60525ab56602a397e1fdad4fa3d4307d4273144b274911c0c8649db84915514b63fd0bcc866e5184e420e121ff42f9bf0307028c8a60525218499103d4a60323db9f40716d140a43370d)
(br 169
(k 7 15 0x16635ca7e248a595a8ba12635894c07c858ba0bc9475f81bc192425722929b2416bf2d02d62589b966b437884eb126849662712ae58f1c8303d55a37d8aa5b3e85e28a15575d2011682e240103d55ab26343)
(k 8 15 0xa259b91084476453e85928f48645a86168d244c5c72c91d265fa182c8a1a0b6d4528dc90dcba93044bf33a58050c030b08514ae96ed1b8522207d48ab5033b403753b644554b08e4afe4d8fde09fa5d289681e6930d044969149c18aa511097512bf7792c08daa242d0c9c12c849f5ff790c9c16156fc36dc3b49b5a0b6b49687690192622289641d742ba0d2229d516caa8a06839b80f30196464191485a388a57238453683448178954ec5e2abb57f1a5bbb46e2d574d90e44c5244779276c190d8c03bbcc78ebd44914519f2d55c864e5082d7eb769945da03e25ad3238456aae434b4909)))))
(br 195
(br 162
(k 7 16 0x15c64766702e6eb906e1f55c8f6b5d4220bf122b3ac45e632e945241a531449c1c1799674c37577496cd2514901934071bafc9ca617064d3172c8ec3fa95c2e6e1a82508c54d0b0abde8306afc9e4c175627f7191077e4ff80c9a5d06f481a2e5943)
(br 164
(k 7 14 0x8316ae80c2552192514149dfacefc1ff6a9a566ad2cdaaba12a9231a65d4880fb49aa90d17a41599e80d72c659842114dbab4c47048847a0d5104219835aa6858420bc6a40d26b9d22b701d9ab4839b17ec82634319283018591c86a900d8c43419048e230d53)
(br 155
(k 4 6 0x21212f2d444fe160b42d5a7a07)
(br 165
(k 6 8 0xa93a50c8359aea3a44111daa50c7a1242974b229884bc2259a44dc34550655a2129c190c3f994cfec5a90b)
(k 8 16 0x239157e144ba1a750345a765d0fd562710743cd8442ceb9d4a24211afc225ff7aa55c7108a44323734c185d1faab41fd59bb4c12a82d6b92191d493a121fb4d2ad834731c07c4b442ba23f7b244710864d306ad3d1d45a9121c377534c19a6862709c865511a886e212d7240f893aba48483556a922301a28752724ab4a2422d03f3492e80c46ae569e84db962531bb548e3d319da25cd7a31dac8760331aa96ca28a2d524a2b74980dbeb113ab8f50605e65e9310c4ea307210901c86bb42acc2980c86a30703d4650628f5cae692f3ebb4b3370d41)))))
(br 115
(k 7 12 0xd2b98d62830b45751a46840a4e23cd2207068a51ecdc71c5a8301f34641a3b2407aa18b15d46d69e8163d6490d8a5d318b891628345a0f705217058b51e8ca3b910eb53448adc861a473b49c0f9a8c155a3d41)
(br 99
(k 7 11 0xb90ba251a07c9350a0045e854d4484d44ae80d0aea862950bb89d3e431dc242bc5c4a2214dc714c86a1139b4120e17346030385bb41203d5d2430481f2a917471b49a551b407c91c9c9a162d5350bceed93)
(k 8 16 0x2998cce97008a56e4136a6d1a15c0a8e5e23c98ee47299b482ad2f415121794c1209cbc2d53874483dc0c0314c169bad03e5424b80f93b39c324705d19f4aa9b082c66d26955375a1da140c140550978855b8f452ee89419748505299b4238b54c0a8903876920c8a2a8aa520528c45050293ab58a55932b546552f10a691c2d519dc8ead3d0b0c69b2d05aba5151a4efdb22f0d0a62aba4a206b70b1e82d5347172c4a614432c191518c683779d55ac501c985835b6e421ad45fd270b70e5328948c6532e90c5c8d4d966c50186884242729ab5b512499da272996c3ea8d21ab50407ca38b69f2891d6eb114c1a276d0a2164717b907)))))))
(br 110
(k 0 0 0x0)
(br 188
(br 76
(k 8 18 0x439e85c0fb03be9b51a8163864eb8edf4029f0ec168626a042f1a5a17a8bf81629a6a93f95e0492895d1140fab4c9f5313915076c3d54916dc34b50895c923076d6e272ea24926da29e93e454d2901b026b90ec75d3d26ba4029b39d142c2e9e93417a8f5ae169b430865acf0bd4559e94c8a8d7d1727c7b4521a350a22a350211016d25364867b1edce8d3b0bd429570be217408340d4126be803a1be9b58e224204db906b7c2fb1e8585d7e44a048217db07f9636ec2bea342eb04027a17d934db0d73cf8408920d07bfc121c031ada00d562d03a146e63173bd8226ea8050a636d4319)
(br 162
(k 7 15 0x28ae6440eb9629fc0d009fe0546a21bd99142ca600e1f16b1442207b33acf6517f10a48854b0964a0528806449c7a17a01490b89c7a4a210280ea28273864222589d0aa213fc7a2708adc32530143)
(k 8 23 0x18abf2ac0e53c95c88eb32cc4292ba37c2c9c05a4a5d56b9b718e4731916e50616afc2ff87e6495182af4d28729845368f3e633d93ec55bda8ae2393add068a522b48eb57d3d9445173a285829828dcb42594d151f2424b0d5653c95f98d0cf4bf1268a372e91a0d6249298f43d07fc2d3dc1b6cba3d805448a160c60b2492d06890f896915261b02628534940b7f6c4fc93adc0391d8ab340aac7a4a2f48efa43518287a4751c94110c430ba7a913254df42dcbb76a57b175f44737572528c82873ba4c8627c444844894cba4323886822083be8283d41ae4b90b7d324ba857b0446353432d08e868d190877e6da0c879e37aa14f62451ca677295117)))
(br 162
(k 7 14 0x219d62f29934baaa57698eb40a151a5e0370449318350c928165f79741a122e94d471a0e322e914f6649c5de868d3b10d1a3b0bd4ae453da147b0e6090cea8d09a868d19010d687910af5490b9ec1a270704ea13fa1d2e160dcd1e856e483fe8ae90b835040ffc5c66abcd5e0de91d9750d644535a7c020085d0d1a5711)
(br 164
(k 7 16 0xc9db73859b63d54b556ac90aa01b25f49fadb23ec2efc5d298c9169342f57d0b5491c3fe11c1a53250180e9149e49340647d8591c1a06aeac8ba2385ee7d11551ec477d54f3a282d49912b3475d0ba1ac3033182d6e1ee48484d7d3183526a30844a23b2c1c650e03dd46269098d2242abc35640d31968fa03110a6a9255287d03115543)
(br 166
(k 8 16 0x1248e633b4092863cf409743f13db996e8e0b24b5cc6713b41afc4d5996ad3488580e924731e48c6032291c1a69dfa0d7422dabbcba8306a1ac89a7543a043b26b25024a418220fae490d6404b73887a9b2fc34634318c7603c6ae928ed5988b141a3d314ed026e5a21a4d061ed6e713b5f97eb705a19749402aa2dc920e2d31a0c77b549cc6835b95e150e5690e5a570b60d7eba55a1cc13180f5b52e934840b0d4319)
(k 7 16 0x22a3992491de08806e59256e6da91d8200addb78e31969e82d48beaa57e19748ba8b0203c4590c897a4ba7d5aa68582da6530fecb56a8323a444e4d3bcb22741314d703c505723d2680f16dc0966fc6da080c9381450f49320c18c4531d232823d22ae4afb73e1a2d42c5d29a0c343e80c44022d738e745370ca15356e169642d1264a7dc50c9146eb30d4143)))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_br : ClosedState 279 (0x25000500200000000000000000000000000000, 0xd8400a80000000000000000000000000000000) :=
  (br 163
(br 176
(br 119
(k 5 8 0xb27b1141eca09e6ba078a3574ae0b096d906a20f2d)
(k 8 19 0x28962452e83cc3fb3987d398f96442113643f72883f2322501e3211129bb581e4b02975942c814fc12190794524660c804a31e124dc5e590cf1e2e94eadbe1792965bc1e051986e0a81e27b4b9461cb2128dca28f05c303f438c41f6ba070dcb201c64f65987188941fa0bd6432ae088f4d30546a682a1912a88053b3390eb21e1f12d15e876302817a87e23187fdf42d091f9257460849ed5c2f03fe6e17a81534151d9ec5a2e9f47a0a07513b5826509fa195d5bac4b23d0f0bf2248280fd7d87189ec02512b894b22f088320b762d19cca1507e44b820ed741f918935cc032120fd902b04ec3f81c1fa3308895f47e0a894663b0298404252d37d31b))
(br 174
(br 115
(k 7 16 0x12231a0894198dae422258d698248da44c35ba09d8650548a34cee1199d8d80e0c050cc0a36033d5c88d1b117d4788220b28cd0e035704b4d2ec444a071b208091e029ac5e6700a08fa67008d8fe59c786c1c64af50966dd3b13c4dd4383e64d19208468f4be22fca44762a1920808d6875c83894652eb4c6637a8f23d87672d)
(k 8 14 0x2e4b3779622d832083e473a0c0c7a1b05998160ffc0e4c0846c5a0a6b0b61c2202d664c0d8b414ef67b34ff0e4d05b06b79327a8bf40099c225716b28910b03d46a80d2d66c3b7769d97e0b59033d30713e4d91b0ecae67268f4b4643fe3483e212f01c5ae7b132914f4337785b8c0b4d1c7da07db0c9a07ab9c0c1425b8ccc92ef1280addbe896fc75e7164ea1622b701c11012b8797159044ae5b275a128141509f70b7f5db35c64d089146c2f1d4d5e35880c14513a8880a5725d86065b5a71bbc067f06d149b220f81cae1fd4ea07995cb48a2f935d))
(br 166
(k 7 13 0x2b9ba5906ba025923c645acf28926f22141c8844066f22ae85a110444326054d150116b029c55a2d5d00c664b22857715f8b4970ea19126bb8c4b10063739f78fe6f178a8068a2d9126a48a2055b8cc4bb103c5de04544e6418ca4c5aba8f0b)
(br 172
(br 119
(k 5 8 0x22598d1094c162c845224110bd822020b5fa694cba8a1e40f720190806225351)
(k 8 16 0x28afc2ff1f91442ba8f25c42332eb190e370cafc4f76789e6fa0fc8fc32ba0100ac57d01e2051dbd8cd8ccf1fb05aa0353032ba5300a8e986f87198bc335c9bbe9ccf677d31eb4b19447318c4a9b0586f03f43e277178be83f1178940b7e25cf60a8742a8837ea1ca205113f5d34d5e6b4b9a6252f076022f054d1342203532d1a6871b9f9dd5ab15f915c61b9cf4da58c0508422fa23e51a732d00fd46be8bea0fc9ed8276195d289763fabcdc1eb2abc8a0a9a364786653251086c020da286686f8cfe6f17e86f1788fd750a2a5ac928f45875693457c189a7f12ac63c628d80d14de446334c644a210d80cc1f507c80f0d8d2245699b964085a46fa60a5141))
(k 8 16 0x2f9a687b6b5d0654586830ca6ac462db31974a2194fdc62122ae8c49a3d050169f9448aba1f512cbab16511750ca2f9749441f9445e217f9145aba0f5a17dc8356e18078be987063322b18c4718b5bad91789d88422fa044caea078ba4fce9455d13ee21418f544110460d346ca6569b68356b29142f97480683c31893441925f4eeb11f915741d989946f5b80d725d8741a88e326917a4ba7558a9c88108bc4bae77b6d8076f195d2592132c44a6a24593)))))
(br 169
(br 155
(k 8 17 0x11e75e0782e1c0fbd085af016d93414af0287dc02be90e0528d3c641503fb44d27859e56427b395eb21930819ac864194f1542c39462207880f26859f41ff428290eaf2341e63a3589b9698a37a9141913f6b21173d180a43c6a78c70aeb6a1bc175e3502ccc3e9ec9c01f10b274fb280ceec3079140fb17501eb1579342d867d2d050de0b2b8021eb12d37ad00fabbc027b632725ab4fe17e859bebc660b29e291643c2c5119870331d9c4a49e5acf0086418d9746b12d07d42021e6e19845018443c05620d22f90a8cdb61637078658c0b4d05c7)
(br 135
(k 7 15 0x3dbe09f2051a81924a496b10490aa33093c6416a124b6cc2078814b40780a4f292681e680b5921c6442614b0cb2911896a1672d37b501629a7c3f23281206533082c23492c8089d34c686198660d490f8023b3710c4319229bc6e1236048fa6a07d41517f41f569df22b9c3791854129203dcde710c8247ec54b0240f2d5d9f4219688d3c6a450d83ff0508c124b013741)
(k 8 17 0x411b4384e6307ac4a61185b48365891904a629318341692438186a1f986d9a0503c2a0a83c6c494325ac79c1224aec943f2890c2c456e26abcc64dad2198dda4b17ea092692f155e4f04a9a0a51c3969fc4f318143f29c71344d14d1aecfe1498c1463af1b18c2fcf685f20925a084fb82a1e5733846520543c46631495ed4b4589d8947ebb02a1e4914809dacd02be8d81221c02ef790c82c3c008fab4a4631487f6b13fc703cc62305a1827f584b43f30cec236bb129dafa051840a0235413337)))
(br 157
(br 155
(k 8 16 0x30cb23f2d12c2c2716aa6df138391552ab032591f9448b0e16ee05e3e0115eeb251751b90e2f29a84b2512d374429704e321d92c02b22d28a9a1c213307053019bd87b2b22d2e81e2e728c9878a20f13c0f19109454c530641f6a4e2f10fb141a3305b4c49bf3d9445d619449c51531bca6e3248cd861e5a1688aa62e8fb4c421aa88ba511a838425e37c704227f46aa2452761b1466539315)
(br 119
(k 6 12 0xf0d4541529839bc53ab0780f9032d0d40e03c0d65421b55af9943407882b25d0329895ce610da281bbb508c42fe882061b188cd645e4217666d22309c1a330bc4e450f0357)
(br 115
(k 7 14 0x1f01c8a1e7f208ae07228fc3b03d414c78fd5f225f96865531e3b5d2288c5422ad6bc7e4791455040a9fe3c1a57228014507a87a491aed03d40b4b07d76071f816fa8703c16431f9a93e071faecfa371e2303fda0b3480fbc8ad4860fb30fd1a76d9e180e47b08d8685a254386d5ccc2481f906c663c7e57091483646e90bf5e490fd41fce7c3207d87eade01e7cae367f0d31)
(br 123
(k 8 15 0x4161104a32f3b01fa021fcc1f7179680fbbeaee1c3ee9a16ecec1f703eeeb51969760fbb0a340fbaecea8d7109e1c1c179d914fa03c38340fd9dc1e7f3a86f2f9854ee0e01c3ce682a60380e1a664a21986c505968e28208ddc0603e434c40b06998f8fa039d815673d9f4342f9168fe77748a4461847c0e1a623e80b1f0386999146c01c5e60d19882362f7d5d80c0d905f476250241a1894c2c02d2c0c623f907dd768d071921)
(k 7 16 0x2ca607f86387c345a27ed3782ca6d5198184e7f0da48de97610b2b577884a60fee592e9c7a41b2e9d63c42b5770b0a6ee460d82dc633d1a4f168cc788c591793c84241907d416012c93c015089d821b670f9425a0b6d402593b82c4e0f917996ade1b14f8c5f205ad44e1b4907c32612982dc66f030d07)))))
(br 166
(br 115
(br 96
(k 7 12 0x364662ad628cc9a2a79258c425879992ebc9a07886cd3c1430589b22bbd5018322d268ab1466e60b16b149a3e85833b00692c55e8c54925a69e514d307b0c0f0303ccc9a079869a487f7dac5268a866861a13e2c342c180c6a01b9e2f230286f150f493c87e6201924f2154d11)
(br 118
(k 3 4 0x1ac70bd42a57)
(br 108
(k 7 14 0xca915188c7d50a92d0c164918a92312090c2b0676019bc9a0b56ace3b4310d22bf0b01c86922becba4d158f01f58503cc8646f682d66ba4b18934923bc533d0a4d378c51a3e150d10a920d8b43442b38cecfb54357)
(k 8 18 0x5f60e05279ac0610b624305c787e41a17e421a7cda69f21999bd746362493882c2fa9620b068fdc3f10fa9dad44307d48d4790ed59c03cc46761134c341f0f0ecc49f8e208b51185eebad31c5a63b163c6ba1e666f1a6460f4906934541fb893466727c3f71993492150d18706251993420ccc924126d199c4acfc506c9a41218f886490cc341c2478c0f311999249a2a3b49e2549453b7306a1b129241a095050e11168623643230cd0dd8834ce66450b11f028973d0c7f676b557))))
(br 121
(k 6 12 0x2904921b2085e67607028c8950e8f088398650cb22324cd83b2ca1925221957045564d2486c34828f31)
(br 97
(k 7 18 0x1606fd3bcda840f517b4ae83d66178189c0d439840e38a445b8aa3598549c4511a085d62a6a7d840f5ae30ef5d0789ecc4617c9981506d983ea4d03fc06939353e0bc54905a6b596e814152cb8884038b4ec0a32077a1c42fd2489c2c5e225685e010581ccc220895c19ac884bc0d0b0393)
(br 109
(k 8 16 0x191b20acc4e2f12d768303f44e6f92c4f421b0bf31b23c9c06162f1104d431182c1ac22701b8c3c8189e1c0b0c9bc06862e8cc2c460197cd89c288c8b40a2f0d278387fd09c166fa102dc45e226201f18335d09bca32f208478350b5e83104c5bc6b4790c2c043af651a75428c41c0f010286b1885aed0a8d2086cec645999876c54182cba4bb33c9044e1b33378270d86a3cde3baf188c96d58ba2f0deb25157228062d0bec3417262d63d26599bcce0107c4d207faae84152c80e76e22c8ec367534aac0e332f1d5363b076d927a1acd1a078f0683b4d87f2065a1b358c85a0bdccd0e4310e3c590d0bbd)
(br 103
(k 8 19 0x2c38d6b481ed4164ec35d934c24101fd5d4180d0727269883bc9da6d35a17c81ccc579305a0d39915064e20dde4ec33302ddeac399382c9a92114c241bd498d317e9a6ba273308c1605de820a1de89c42730734eacc4ed11b143f505a481788c2f90598b083536cc0be461cdacc0f50646da41912a6eaca126c36ab5d113305446924d034327103e24d0b59924c78c4d4191415399157485639d49a590385a014baec0fb10de80f2720d58ccbc591658b5a06c98fc8626e38589b971390c824d1903)
(k 7 14 0x1a632258348a9f5781aaf2293906f4b10063c1a27006ad26213315e329206f75d468c88ca227109889305e216450b5c4113ca5cbd645a6b66a37b407e8345b2ea966ae9044e9faf3acea6b5da34ed0a09c5f25d068b49e62139aef46411859046b18aec64f2a2061b))))))
(br 172
(br 155
(br 119
(k 6 15 0x234d40c378cc1a537b13a1c3f916a350a070335515080e5d7380fe8341fbec54b8bdbc9a3309a2f74bb9c0c7c42c309c019365c4e29934220f889dbe6ae2114f6270380a179c42a105)
(br 140
(k 7 14 0x9a2883787a1565ced3289a81a842cb7974762f17b67afd820bf0466330b37a84b47659738786f137934fca23e1345326e280c9f862eb9ca2c37185fb2e079349e6a21050a63183c2c9a6f597f033c10ce34042841fa4f8d698631782c0d5e6f0f6296833438158ac6493f37)
(br 98
(k 8 17 0x2c8a2062881e6731da83e20f6980464a2060e05e60fc81d0a6a5960804bd42ab0895e064024f6f234c6eeaf0d20d57ef83e24f0e00562f266a11f0be207c56a07d98b2e6589c9a6ae2619344f424b89ca14b8466d56fa1a80f8a3d624ed326cd40d0a5e0a07d178df94850d7a1c5e05bf0bfd746617a85694819bc3301be8deb1329fe982c13d1f5ab5030bdbd5ec615b5e5797816fc1a0b4d1c68717a0c0a06589980e0081a4abcaf6f0f37)
(k 8 16 0x34a5c4e4b89cf25ebf7732abc064f0be45e17e9344e0a1b88be87f7d0064d1398df45e715182a149e327082c4d13829fc9eb20ec8ba6b5004b24f46bc9443205e0a1f46be91a0be341b6ad3428c97a0ce9a8ae821089497a3573ae964192cda83ca1c02fa7b5e8198ade33d363000f19745fdabd3c81879ad6f015243c1928814510c995fc9e1e6fd1e0f288183cb88bd64de8501ee20d428c93ed410864a3c233d3531dc0a4f3c80fed5f9bcba2894c5d0fad032707))))
(br 165
(k 7 15 0xdbe4310834a61a83e23b3781accc28600f06444e1bc7669ad197144e07f81506f410978bb1f578bc6c4a220840a1f612fc5945298840c23261f59e8d078c8fc3b0107ee8f0682c863f0441a02666e7f)
(br 161
(k 7 19 0x10dd201436469107c791459914143607a81b7d0cbf88f59b7cdcd2749becdbe0f489b9680e6fb78c8df3705065fc3621af2fc868f00f92f7d619a40a5a6012f372d34c648f229ec14420756c50c6030501f1e6e23331765a83ecc146f6291e1f500e5946d6b144e2f3079a827d8638f250dbeba401f5632183e3dba8dcf74b34647e0100446c303e4928a6f7a198068a2193)
(k 8 20 0x39c0c01878012ce38079b819686c477c250886e6c1da07aefb0cdd561e3f3d9659b06514990c42530c203248bc020d2d038843b108345e3610a845e35288a3ce010d8944408beb9d1e7143884de2535be8ad7d428c8041c2fc41e321101ebf1783ec8f97052d0760d3783cb4c2835780f2d046d4cc7c569383c0d0883d240d399980d331f1b0537d478397636ff56910250c94416ee45298341c359bc8a0ecd10c8924037144ab551a48cd22377a007969f59f7ea98f13e201738fa7ecf54a14441a076fa3617aa2a4b3403db6a957ef8888d9a910fe3ca90d333714c1a4562a44de068845e061f9329))))
(br 167
(k 7 21 0x54b7d62b5e313bbc1a213092526432981f24b00a5aa99441ecc4303145da711398406b31f03507dd8627df018f99e2250713b96b1c36433b10c34421386c5e1f9888283f7a1092c3f269a29a0c966394c0c93c509a4bc53177c0f4201b149a533504dc50794cd45fa1da1c96c703a4c9c4372038b34d4b58804863f3147f86c737)
(br 159
(k 8 17 0x3faa5d1e61109ad661b4890c966f2485db9088f87ff59b34366f370920fd256a366b5d0451e86917f09fe4f6794c53b54988f248d8199f47da9563710c8a4d74590841fd62a3cbe4b9149818cf008fcfa6e43a3d56fe052980a7fc53bcbe8f169cc4fd03430d03f51cd2c9afe0527acc3a41a3fe30feabc1f1219243b7390c1a125f46cd601ced727511a88a27d197f12d7211578861a3e211d25110838920a1fb35d37c4207f8451eb92777)
(k 7 15 0x71ba47ec54da440ca22106843b3c40e4907fca38a910420a87488189ee4051d5c26f5138a8c0a06490dcd834437a1087c07c404422705089fc0cc781fa215190c5c93924dd2f07c4020a0025b728f0690c7ef4361798630d746f1405669acff720bb1e5a2f5a9142f13e806f4dc61108143e0d07c0a27b90886c97269adb))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_bb : ClosedState 279 (0x21000500200000000000000000000000000000, 0xdc400a80000000000000000000000000000000) :=
  (br 141
(br 163
(br 161
(k 7 12 0xca790481925838f43ee7330f4661f17abd658267168ec2d60c1823e70681e6661ff228784799948a3f630e60363150ccea46ad02a0fb9991c46b306afc242e1e89423419c6fcca5685fb62e150f05)
(br 175
(k 8 16 0xb9f4326d8543e25318c1f12f0553f03e43e26205e603e6a10b47d287c4440f338c50a1f8701f2496d8585f533039840f90f8cd30ec81eec03d78d24440f3080419249aeec0e1f18c38221798020739b08fc320a360fb9ce111183412174790e0508a3c134a21d940227e83412e7c10fc0ae911864510c87d0eca0fe4a261478642365065276c5d21c5e010a2e737ab2812a9170f2594e0c2ce6157f184121d40e2d3fa3c443c1283ec4f53f3992c3f07ed987e632991473805821516994bc229d562e223358b4926538c544407fe63e358ae94e1c3d1e629cc73ef198b4328f0979)
(br 203
(k 8 16 0x39c3c511705999ac479ac5a074ba44421e5e07a87a2fb8f20fa13f83ee1f094e22ca84fe7d1b17984ba10247d1681c4a1eb124bc8a107019f48403ec010f98f81c2f31b10aca49388b446173d3315fa170493285fa362d335fa3c4a1e1645a366b3f81f6165e2213fa5d0b418921c4b2bae90b3f119e41b06c45845e57311062292263168f48a8361650b119dc12b917ec0f5619950607cb8c468f210bfe2788d8ba2303d4f4cc5c82fd71a941c03751eb8b0436232fc2eca12c78b932b0968785a3d0d85a47a0c362d0fa85ba41e86d0a1f3653f05)
(br 189
(k 8 17 0xc5b52566230b854b93386ee43651439742c674903d42e23298cee315650490e20c07a617e85f2165711a58bb1443617128b49f30e19ace7f16d586c07dcb2150bcc5a4f987af018e35d3f827eae80421179b8ebc060a01a98780fbc38eeb9a120c0527a92c1f901ea93e88d1e0a87c11b4eeb1258390839b28b5c60ad91b330a64931668940be42c8a059840f7055f5a43e90f18b4453e8d80f7225053f)
(br 105
(k 8 13 0x167e233c924c2a5009fc1fea10f9842d4a17128b2d62f30021f35086f1070bcccc0785894075285fa2d332f142b21a4ebb2157d00dd86f1249dc162bc2c927741ba988884a078b4aece513c83ce9ac47cccea19bf1f4b6c619848b4bb03bd812170a9b4322d670cc92731e467060445a2788559f8cefa6128d2673e9ac23760b8de6fe3c8387c57424bc9dcc61c7d108ed0e17ee2331b2864120f18b0861279804f6070610f31c18b5c7a66618d95ba21168cd0fd8f45abb7d3f05)
(k 8 15 0xfdebc0fb9acae5e3103207e81de4676b8707e613d43acc146b1ac452eb3094b20f19978c419358c49608c1e655f9243ee1f25bca5e1c970505fa02a1ca6ca21d9cc231ef0bdc2ebf328594ceeb34b017ebb924c5722511e650b128b414fc54924ca87608a82496f225ae46d25a1c531f8bada07fd2f8d6225bb90a14c65a67892d62db779951e49790ca3fe3973312d66e32981450a5ccc0a05a9aec9ea870f07d3))))))
(br 155
(br 175
(br 164
(k 6 11 0xcca2673283fe0d16b2257d68a2caed1954cfe07fdbc3c5a83f6d9db5973879ecca07ec62a21654835294882c3e26f45)
(k 8 18 0x1753ec5328143f51fb9ce70b044b64903492b16f0280fed859626316a3c92a90b73ed83814fcbe793122a0c4e2f9e46505eca5f1949c6fa88bd6af33ea91c58cb2419dd1574631397cf23214cd45a838bc321f31b8ccaf38a08f38db3294d14c6de2a3c876d09f414222f5d2980e5100f391e17e81e6536f0f07702aeb9d3f29f014bc2f9814df2c506a1157bb4ee071fb18c5738bcc73e2ab12bc0b552b20789441ca9a105ea143e3ac47d741aa94479c3de42bc440e1e07cca2c8b43e65d50f5d0c9cc1f00baa3f4f87eb4b5831a77d0e196b49ff070b2733))
(br 172
(br 140
(k 7 18 0x8717b15560b079854c66271befc665503e4ca53079145510804a78a1985b9ca26f070af0f194ccc23e212f03066061081ee510a2e2450b98e1c5f8a6a38e5c511d9082f518196a17e98ddcd41401814051a014a61e35590deb27ee77f)
(k 8 15 0x62705089e5adce61199c477298c44e8505214449204e162f378f808d42fccfefa39e78165d0bafdc4de2f590499f5fe09ad1a7d3c98c8f711903f98d40af6aa5f809ba33805b616e7379f8853c9bdc5b66db5924befa0bf5466f0f1957e793e8c98a6f13c5821a8c2a631199bc7c6f438d432f2198b805474c1c2f07c41bf45e0fc866791939d2e5f13a88381a8422ab09c066f699c40f3489c226f289f87e07bca8404270f88f8c2b56f80787c40cee533550b0c0327052d))
(k 8 18 0x5e178945b41a25999242912c660eee5305f0bee6ada1707986450603f07c521330d54c329fad435337705359bc4e0d5460a0f89bd46bd28838bcc211578bc6aa36689d2e6341d686aa3c70548b694c1f944319f8bc341cc48331cd45f178af12f8390998185e8158a4b184d60f5a8709cd687c76d184a620f1c012d4781c53350fe90e0727331d4c23f19988f8050640b8eda418b94c4947802ad3f317f)))
(br 159
(br 175
(k 8 17 0x7c0bf42c2e0c86d0cba0f880c1c538727c594941a3c440ba10caec3e21f05d226703a8c6c060fb883ad01b7924568bfb4de17411de07998c8fad4192684822d83f6cc8f00ba141de81c3ed624a3ecc2fd07d052d847f35829a5548b52958b7aee841b3a964fefae717552b33a8b486cb28858753056ca3248d9542ac230584060fe5427d018d966ec3f7a2481b495d0a83ee705b144fb288fcd462d42c2a05955c4288a9d79ea41c7d04506bbb33f90414fc5305c3201a082a857c37c5ee8f2f8b574b50188dbe01e27337e6a8c2da96fae8383277aed761c0f50eeba2198c03cec51579)
(br 121
(k 6 13 0xb20d4386c2249478091b03452a2db147a44bb5ac8a56a710b1443603248a8382a4338829f8bc0880c922aaf79)
(k 8 17 0x11d42dd3589452c7e864905d49478b4a614c645a51614b0637704b8d757ea921b6cfc2c28884227e791503f6f43718a4ba0d2488c4138cdef25e2d5194c2d35b0b557e964956838ac94ca21f50fcc527e0d998583f5199e4323c9278cb3bd668a81a1cad1660e87610b603309ac2287436fbc8060d149f8b1792099817b9b41c220306c678a6cc3607d88a1d84292d434da7e330b1660e3c889040cc1d5e3619de818a8f97c4f880ca61706c2f365ac4226101636064133184220a834077a0ffa0636c725c4b8594cb4e3c67e3090ecd3e8bd46190b8d80682a15f05)))
(br 123
(br 169
(k 8 16 0x170483c660782895420f849095fb6d6402e707d182f502895764f518c79098504a5217048065f3317d960b5a049e42a23046bd332480cde1f308c490901a15d41e534306653193385c2a2d94d2e85712d80984763e0da0f4b3797ebc66226b14cb6655d8ce1c38cccd742872507fd32998bf192985d7c1e0b8e0a5252cd787cc12bd1c4332983d2c089994f8c2fd3781e33bd1f438bd43e597c1217052d004a359328690f980f5532514cea59bb0975e5328c3c7c6605d7c1ebd0541)
(k 8 17 0x4e4b090a98a29058248207e9e4c29217298bd6d19984a6078a4022d66865e416666129866822a5b0ccde1997c924bac884bcc22f4ccd6611909034397a1762974a61380e276d33034a0bc83c0d7a530b5036290de4c24133150bc0fb6282c1e0f6a1674b5fde8060c81d5b86974189c8266123e3685c1780d7d96bd4101ebe8303d42fd43b8c2402c4a7132f1d080d095881e6db21bbc0f92701904cc144b3b9f4b21f3c96c79248485c0a537f))
(br 121
(k 0 0 0x0)
(br 135
(br 169
(k 8 16 0x10dc65fb5994c8e410021f11b5983eeb529369045183d5b68e618d4cca637b0c1eb30cc24a64111c12b185368577d84299941645b5194c60b198d85f14710e02d741fe6159da867cb09dd1c246183d951e07c8ee63078bddb423a8a5c36c51b4d4b22886bda652983fd052c0f9aec2097edda1043f934d1ac6cca66a064166607f91486db0a974dac287064092390e84318a6ec293a89ea6a6d9046a152c9f41ffda2c4fddc6d242940f977afc466f5ab28567c1b0c8158c6f0f1ac6a0f45066493790dc4361a81464244518c6a3b1b6d03)
(br 161
(k 7 15 0x4903854079a90c3203d243f503d456cd5e33298758c8942e1b66b09a40a8a78a1706b48a60ff05232048b8541e3f61350d4b30fe4de60b894465883e652531bccded7b60fbd685407dfacd61b1a81beb430ab08966605c9ea1ba3187341d1c02ec3b6651f83d1cc51505)
(br 164
(k 7 16 0x29b0c1a830b33016836d81f26a65c5229dcc202e45d2b503d4de530d466a30700e0528d287db66f0fae81eae9118cca62f7ad3b86a6d8390d6a02c3e22737ad43ea9ad6541803aa5aa0b35613bb14218ffd5e090f88d6328393a5a38667715)
(k 8 18 0xa0195a490181ea053f475483c6f06fdf01a39f8de1e4915294d62cc461fad69a83c0f52cd2c4512fbc1a6f03006a303cd66b5a900d0c1a4894aa486b506a9406ba09ed4c6290b19a0e616f3f01616d66a4deb311ad57406150f07eeed33e417ed698407b34b4717ea474381b5180f751d9854060e05206472185aec14fc016b407661eee25806270a83cd524240301c7681cd4eeaf17e87d1c1fd1080fe81cd403003d587b4d45fa274712e0e07b8bc06471f093300c861b138cc37d6b140f91940f90361606ee61719865933071860e1981fc83d6938f8ca17fc9cc20a156d))))
(br 99
(br 169
(k 8 16 0x3699dc574389a83eebb17738942562af7783452232483eac7510dac49617982f35b5d004522de71c5624b7d1b4c62317a1016635a9f4090ba388e86230d8bdceb7388ea28700b28670fd4e38e00d1cbe64b009685687f392c1a1700ac41f23e1940d194928eef25ac57684fa0baca13f58ca54a6d21ad563ce5a986636d28859f82f99b416e207c86cfa0588c1a07c9b2a125b186c5d6411cf90c2e0b15)
(k 8 16 0xb8d99642710a8581a23219aac4164e3beba2f174008277cfa070fd46c6a270b10d5e17058a8f817bae87d1b5a8767d352fb340e43790b403c41c5acd710920c5903824ee491b618ca23210a85818863f11854c69f059640eb1177c67702a2e2f1be4163f2c81cd45fa1f18c07cae833f47e1e1f77d6a0c962c88ca2162503d42428d681f283258b93807289242a1e1f8fa1e7b049c42a2d2ec6aa138af8b40f90a8e35a491be49f27f10be22d1c56c7e625ac4ee2705684460fc562492fa9284979aba5dabc964a1258c650094449169f9c475e38fc7c3c0fc0c8623e319e2926315e77947))
(br 187
(k 6 14 0xb69298be5c23368590384978b232151b0242a077117b497c364238c6ca78607c9f48e7781f964246a8e155d1642a322318c1efa7a0a8f5860690cc67d2f8c91c465341)
(k 8 17 0x1dd06276d1bec5241618b16988cd542277784a821f13ea53514aea434f9086f8c24171f416b892a842f2e33c1ee1798f97cf41b508f43e1720a3b690c2f36791c820feb85ba8752bdb3c820954ac477470a83c52a7c242a7b6791d74a6e27d04eb10920929a647219a76ac703e2f352b3db42a17be438a2090545fa1046ca687ef119e9420644a4184834d45fa1f0bb5ab157864ca0b0b93fe233d20a3b0897086844f552e282e4325c8c1adfe3036516f87f44669b7c3eadc33b89ca61612e1f6ff18494ec417e8ca53e30bccc23b94f7c1641152942e17e80f9489953ea12758827c5414707)))))))))
(br 121
(br 159
(br 153
(k 6 13 0x8f232b88fb50b6735d1bb1b9d1d3ea6b3548646e1b0373e19b50e1d30cdfa18ec598391ca6436486d8c512ba08a853218a9045c0a37e22370cab8bc828f09)
(br 123
(k 0 0 0x0)
(br 118
(br 99
(k 7 13 0x3f142a951abfa30a80464935642a65a3924e72248e0d3682c5c0a365185f3d1ab2078aec1703dc3f251b38381652552ba430b36b9c07c9b45dd5ec670bf67747ba854c924a3a046751aec028d1b871d416070059e17fccedd17d41c1fb0ba513690d52161775596b)
(k 8 14 0x432581a8f4b4348857b4a67723853770da480b47ba854491b3051e045154a34510c15dc3df9041fa288a3521fa30d39c2e07f2c6c901faa30d0fa8c63f35790c82da408520fcb251c2a3a812b6870a8d99e3c1c05c5ee8f249dd1cda09fe1a173b83f92d924b251153683dc8ae0b22f7174bd1a440abe8beb1ec9248bf509ee07b85d427d0740ae4e9024b9471fa85525ec44d1847e85b250a158f268757d60ab82b72e2039f5020111ee4816de705))
(k 6 13 0x1a6d5ca8d4d9e89388cb2434f65aa1b24436d46ac8a307e9d46c1c0d2385c05ae5f572163b06b85ed1ab22b9242e370e4d15c409da346ce28737192767151a1cd6228f))))
(br 155
(br 175
(k 7 13 0x5f6c16ccac3da1a6d85c16b13b4354c65a896c5f11f82a1ca25b0cf6816770a8094abc2f9804320894402192954a055eb1791c6111521cb28f08da9060880eb25bb5cb0dc2fd00fda870a4dcde2a810f4b36e021e08814ca0440a650c94ac4650f01ff9bd563b6450b3d02e047907f5b607c87e17f87e0f9294498a5d44b28c5051a8dc875b8f1563)
(br 140
(k 7 15 0xa30f190ba942a7b02e1e7b592d8fcf23503d3b428ca94b6172cd58020d5c48917069b43f1ac7e5d06a985a8564441e8c9ac226e03c04cf3743c110fdcfc026183d131a1fdbac81a0114d6e2eb63586a923d5b844e66f0e08953588f72c1b8aafc0406630f005946a853d87b0b14c5dce4d3f05)
(br 91
(k 8 17 0xfc8a631b832511b85c0816d533802bf3b83f30d1f6d0d5463731878a4a30fe45fa9859cc6e289a8a81f99bc1f90b618dc5c298a92de428ca5ed00a9878a55e791941e353c9da630668d0a5d53578a98a0b02d4d5e051758da8637680d86013f019a3636187f40c96dc402f2655318c7edb28d78a92c07f22a30d2c0227ddb80206b1530f0a211f1a1f30087856be041e4554c3f540bb8cd509f974c2cb05ad)
(k 7 14 0x8d068040f11dd46852e9e5641703c56e1c6e002a52cb18060083e54a1e5d3d579dcf6ab0514d643e0103c61c6ea107ec6656d88a3f738dc3c45628fc2cf40fdb9c16857702d3402b182c1e4d298b81baac3cab1726adebcee530644488b2d64a3461961f0235558ab0f0b9e94c5303dd34ee0b5aea6d))))
(br 123
(br 153
(k 7 11 0x3d64e64116cdc2e19033ba8cb38a0f08809590dc382ec7454281ea9f431143ebc5918e8a52927a07c88202464b2870b98e07112d87d0c8d90c1e7a062a0bcd1e112580f887cc03be8061c922fe8d8090a8dc965e174181)
(br 174
(k 8 17 0xbd4628c6e8f6787b7054f41b849740db7448ce6b03ec221b04a07ddba2422152f07c83b17db836111296425124107a80e1516e1507a9b5668c2c81edd066d04c3a48197597506cdd90a81aceb1010c9643deb6690db4fa07fcb21bc181eaad05e19373381eaa32c8a9471203d4f5042f5e209b4142f310e8f3700f50399e1d5e3eec8d887174ee0c4602a282f71decf5e0522b6a3e4448acc2a835797814b707aa0c081601adcee6d910b8f45216df4b205009b476614102cda17c75a96e860a8321f009647615b758a0c22ad5aad3b702ac5068217ad1520fe41edd623d0a84303db87a826d59a353)
(br 83
(k 7 16 0x2400a8d778a7a1505a1c222d44565118a8246d328bac91b5920deb0341ea967b5e06422af6d05f2633d0dc197a1d461121c5f243e1b5c256e06a09f441a2b0c63c53d4b05e820bb0e2f5b6d618476d2437890e6f07c338e4348845b42288a1f07fcf5b5120c89435040581e20d4b1753)
(k 8 17 0x28c0a1b4687a01fb630b8f482450517c082e4308854d6a6fa055240d36906047a17191047b25438413187e3461798d8160a86d22458114d0429bb9487a45177d14c824944a0429c09147a0d2047aad1f6ec7854cd35be922530d9d634041ee085dd615069f43d359d634640d479ec3eacd57865c757864f5b4fa1e81eb6e8910c0cc48dc35040f9a1c1e8358a1f30061c6ca62f31447d785c890604179d4bbb217b24ba1f89b5edb6cf218413d3badca65d21be8645d2d9c125b))))
(br 163
(br 103
(k 8 14 0x8e0d4194c226900d9e0d2f14d047ee112b9741705974a63d7503b1be86c1d4ae3d632294df4cd13ed7e412383544489b4dc163d8f0533b01f622021f894cae111e9c58c02fa3ee08530698df453018f61650499e5fe08473422bf3685e7d1b06904dc04b888a765336afc2c1d8da1cf51e17e4228f368a2e70b93f4ed0bb9d7e6d0ff86fd238584acd06a3cdc34a09e88e0707fd4f2c0498d5dce6d02d9e7d739d876020d88a3ca6c21e16422c10694d9a0736a3c8206054eb1e5d184ea221615d5a3641299344a873d3f)
(br 95
(k 8 18 0xdfa17987ea530bf4c2c1429cc5b288fcc6e28a14e6611b8088d4b309ccae3e110d174853bb291e674b630bcc06b38540437092bc2e0b8352c02b659288635d0090616175b8dca61e258b705a5976bc0b0931854fc2ee48246e15794700216530a9242e608a69f961048fadf2983fe5d0f08a572993d4ba850485c2a7e0051a032e9f85e0146b3a15642bdc2a7d2c8794ae93eb242a7e175b1b412150585caea32203846e48eacafa570084f70b87b3992496082d06170a8f45705e94a20b91a3d27abaae817ab84934a5b3d804a24f93f0ea7e2788ece65b610be2379894253d791b)
(br 99
(k 7 14 0x1bc9ac9388dc468051e1e613c8fc5e61842d1e429297896370bcc3788dcf3a60fc44aa13c8dcbc1c059280e4f707d846e058f55a1e7903f4ec3f25308bcc922bd40fb30894bc6c0f01a154c012896476129f99cca6356e485c1bdd8c3c1203fb476238947d28463288d746f2988f6c258dba4a253830b15e4b6723c13ed9ebc3c12793747)
(k 7 17 0x1735ab834163d03417ba9059ac2793b0bc04095f83c5e910bdb476713c8383381c3c127613dd1a57269a41efa3081cfa0204a380f039e49a577d234043e630978d87a4d6183412012087ac24d76a84da3b06ba47ee1b07e46b010368d7d009043e75e01ea7963748240219f6c6e936434de7920824e6e70087cd1c942087cc2087cc2e8e190821afa2f01a4a170f0bc0447795b))))
(br 175
(br 153
(k 6 13 0x7a49821914a690c364b399d9f41501a155c0219414396c0ba4a1b450c96ca5620f3d01557439d982230142904b61909)
(br 174
(k 7 14 0x479245447897ab0600a281c2da0c043257150928d1432572da3c542f832186e8aab8047a2f91152d041d9846c325b0080f5569bcf6dc0f887fa235883e2252da7d416079975145980ab455d69a0252c325b17)
(br 97
(k 7 16 0xfe94ac4bd4657219a4968d01a0a44054d00f507f5a64bed54ab40a1225834125b1711e528d549344698d3e7657478485cb64695dce3192df48d1ad345202172da28ff44b076969acb5b88a8f2d949222921c1f354a5848fa5b178506402b72085c52036fa52410bed9344131b28a802478447e6174c68f096b88ea45b1707)
(k 7 17 0x32b50be486635882c5e914681a0c94ac5062a16cbcd28d03894250d8be5047d170b30d64a698c0364a0adc19088ba1c27c4023b0c8481233c41ab5779acc169a178fa2f13437ac0282b716c321b17614b0ae524b0382d9243339ce1f31d8d89f6871787ac601058290a4641f3059780585f4b70ed6e41153188e351e17dc0e218ca8423b2148572c7d1765))))
(k 8 19 0x7aacc86910be48f508ac4738296d156e2f03a1d0a1523cfa6318e438505f28a7ab703d4413ea3c8a43156503feb1c862348abc543f5b73182a730c85e355b6d05f283b60947fb6165bac090fe41c03b08d83b26bad868422350123d13dcae1eb38db2c3fc9a8120b508120e3211a302f56d4780235038480f6eeb2f07ac21e8d5c2b611874b13f60703d482a900a07ad081c25d601c04ae710c96cfab514824054103d454ad146ad2bf6b041ea13dc7ea87b70f16d0e4b26a0c0f506422055463611bb0561cf43f579))))))
(br 156
(br 159
(br 167
(k 7 11 0x531798a7c6bd1cd6a9aaf31d9904420a2b5660e014f80d0728d481806633b88f9b320ae47c91006cc0d2ba087e8f1b3708411108387c030f85fa462cc7c9c9209f7d226789e3c1b57370903f648abc34af233b846031b87f5665729817e9dc6ca29321b7)
(br 125
(k 7 14 0xa31387e64107dc42064423b06544b62a171246f1105884248312498c64e0a6bb903fd0e358885c27f82cc6ed0da49bc4941470ea51239bd243697518eb560ed474ab593b711c273791c6123924df1eb70496a1c4f3b0548e2217612753b1ac44040788042e234137)
(br 118
(k 8 15 0x532e8352255153a80e372480eb9248dc826f472441a0da4adc371e0508afc926eb9108bab94b818acf85983fbc6b51757a0d03cc0cb92b834dc546f1b8ba17fa8d545a7381c06370510411168381547b68ec61708f46249bca5578c3466b1b529b9ec3e0557968ee497521d4411c0aa51b7b3754a5a2386e7f76eb5838895e052486f6283a240a032d0bad975bd8ce5a01d30672d439ba247beb02c886fdb019ec0551aea3868d635839695407358f83ea2a3448176c03c4dc7703ec150e02a1d449c139b81456e4519d40e06895b908580a0705cde8e07b854922bdb86b490b9bd0e0a8152d678f2b9b95e032e8ba27210b09)
(k 7 14 0x14d52d9b70d5a955b221b908a8c2fb11ba4115134c342ca3569042f74191f617d8441bf4340fd5c844ae837d0e216a28e4f86e5fae955f42995eb5be875c91c224151151bad41fb4fa8c5e1128cba11635b8a61a83475f8a6c1176d5721686c0a6e51158f))))
(br 155
(br 145
(k 8 22 0x5a5e3f3ed781eaa349f6994a2066f0fd55639ca20d5f5b251748ff6e454610944aa3f0d5263f910881859746da4c6a066f2f86922ad0a2050f8a8d8e0ffab6bc052fe87e1f828647b1f8455ab76a1bf4a3278781eca0b61c0f93f032707e510b2d85f67881d5e8a1076a01f28308ed85b54de4ecb3287a380f5016e707b6d3e5db51746a1f83c6b467b00e38970bad050889e0082884b6192e82e1f8042c270f0ce3c386f0cefabd466937c5fd3afb42f90504e5fd11473d29817d9691d6a2b54c7a4700ea23b3eed9a924d3498855b1e9cca2055d07f70110954a1510b19c657c038ed0755a1d860508a7a8ed40376e9853a361c98928e6f0f15)
(br 169
(br 175
(k 7 16 0x1fe011f2d83313bdb6c14d207cc9e01b9c041fa9846a77871f98011f16ca279110287dc31594bb3ee70b5db77ad7b4fd1e6e192eb158c2e419742c650587d191418f5c0f907ab47fb65d07c4020fc2c0b6322939424579af)
(br 140
(k 7 15 0x37eb183c8a2283e67e852ea943f670096cf622228c24f3f2d9bd788a5b5285a3b00974325b3728e28f65b07944058f944fc513b9ecce4535874b86cad87b113f6300665370f3336c660047c1f1529143c4f3a816f64d3f05)
(k 8 14 0x5e865af5e809ec1f70d5563280b6c15467e192d9152e0296c7ee16d2f0e05089386442871ba15f54a5bab0d40a3751e58a3579b9bc1685738086fdb16cf647808926530c5cde7e1bc5fe65776312506db5789cee2fae8589f5ed79dd86650f2d000bc9de1c22611f0cb2c973bb0c3361938113f0457c6661012e92f960a044d7466f9b6a00622c784404146e05c16cb379fa152e26e29868aea314ba39c9ebc2c06773781fda82db75e6f0f2dad)))
(br 175
(k 8 18 0x276b837a8fabc1ff28f6bca440a1941cf8af0dea9f503cc1ff1f2a8dd4a0f980f95b39cffb5e407ff540f56dbbcdb3f5a9387e2d5aa0f36db163c0f90feb18c64ffb55be0643e076332abde40a038791f2bcca7e6e5101c64b5e72709dc69f41a44ca6a1e0d174deb5008af8bfd6c3787ce3c2d9f4fa273c8341cb4dc0a37834d4067ec61da1fd632480c1f12e8a26baf9f1e43f0bd7d3fe3c83e4068a4194c534f9155e9f524c7f73c94406e324817b4e36d9b60eaf6f0f150582700c6a0e6f510aa05739ecfc8300fa52253510b2d805a064fb6d569b8c5e0e6f00550ad5da4e16adaf328786f0757a8c0f94517065ce11379740a174dee70749a8c0ac60b77)
(br 172
(br 119
(k 5 9 0x7b012aa88ec76f6de2779228f2a2289983c7cdf18ccc1e270508a51079a81e513303)
(k 8 18 0x78f346276d8c32e1382807cb0c66fa5b370bc3d8089c33ab00c441f1288f86a60a844d3513d18040f1a89e5c14cd18ebcd647885f713c38cc5fa1c67821861c2f3028ccfc7165984d62f0f010c303248935e1edb198afb65b34667f466e5a00a4e774f8ccf21bc1fd028cc045e5de31f0cc0f93703fac33caa407f5bd8c678a0dc424f4bf69da1fd11449a92eafc9d866f0306a210289ce3378791e479754c3f50fe842662e8baa61fa9bde40c22bc8773576a9af43ba9b781716b42f5ecf8fc1fd4b804d205eef2354be2817bbc9783c0abd03e40c03c0a0607ca7fc2fd718d524c33c8d5dc0fc5ee5503e40ccf4c353780fc95a6e1f310d782d24b6cbef25e108281f7a1f107))
(k 8 13 0x29a45b45500a8c763f4d01ddc519542221179855179764d8e8a089f8e655008ca5d318c944ea7d62aa4645a2aa1d445c1ac98fd8abd7707031be13ed432e01519a861074bb7c9a4201f122878bcc913f2705174fa0445e9a272d54c0fce4c0e1177350a6da4d28b08a6273b934a26d3f1dc63819394d6a1e3e00ebd0e3562815464500ede051a9b602d693887628c81645b4054d37)))))
(br 135
(br 167
(k 8 15 0x1f0b47e6e6f90b8e3191285caeee0b47e1b374911884012084a510725c510da4cd4420609ee836f8da4c7c2da0b34df1fd86c7e0137150b535598fc0c82910f037222b1e23054659105fa0fe8564d6603eb666511a08686e3f0fab8074987eacb31067c054edc2e98c5fa412680c1fd0f8d2c67e3b81c64b67b0f83e355d8c2f6773acfa0e3607a880e195ba143e031e05a362fd07f4d2415987e23490547ec620acd1ed91f9476c34e72e83c3e178301fda083fa7b3559b74ee3f0f9455d1c150fcca1ab0fd847d37055241f1f8b637010dc54425186b2e831bb518492e755966af119b995045b0c944248dcfc6c35009f4d2831f473d)
(br 174
(k 8 16 0x57b76f1d814ee832482d81db8b4fab3570fed1e836ea38826d4909703b7248bc4bc7a531046f22924b603054075a01916cca66505a388e01a9b34160f8994f4eec61b854834bf63db70f5c6ee6f1b81817c9d5869748a8c8f22a4c5f703b700ddc4283ad1ce04a941d4631a29d9d61951b3437258f4182c7a05470dc21a312834ee05491b2ec0f8ec6d0e051286c94d436e158f06838c841359246c212514c1d9afa12d2849153694d060d0fa24fa21104f56cb50b61f59a9836dc120b03e2053d2dab)
(br 118
(k 8 17 0x5a7b4b99c6e36838de2e94796ded4a351b81d466701c7c17059687e43d047078f368f46e495b1080e0b96478a13d249068c0e3ae5d766d3ac0f15a80ded0ae10501cf60fc82ea11b968f882971b81cda1691c0e3717fad89242c607a6d5d07e55a21c7e6f61e8b65c3d9e82f303fedc6b46060586fdf3d20ab420a3c1af651470f68d842f9904da17cc82f623a846b4692068f42a7d519b88e048563c6523d420532bb905b477069068c1c6c490187c2d370480e370fb686a3d11c8a27f89f287b74188fce06a7aade7508c36e071b0f8611b0c27a5a6f4613d437e914136e058f01)
(br 188
(k 7 15 0x1240be4addb1bad4933e375f5b68a8e115241a4737a6806470c98c5c030933ecb47773688a26be8b42ccb0080cce975ab0aac6e0151924db42238fbb65d24986071216814f60b06546050bc4dc920336f589f10b4ba5706cec2f5009b59c7c24a091d14f43d1463601a102c1c6937c924b9e93cd342030f8da0e6aeb51)
(k 8 18 0x321f1636fa0c1a454711e3211e3ca6478c92884362a0b0b97e9f63778ca3dd23b51a1c429723c6c8a053d3686d59839120b9b41d2ea31e8d94d4406db98c4d44a986c82019e80683471db6e37018b41b6848a48c484a48da210b02c1a413d20c07a9249a5d2d8f514c928c6c5e57288485c168e2296cad24e59440d22947a54c7fe150fa45288151c4201a5d29cfaa7057e4517ea970dbe944547d108b8fa21030edb427d8850e1b4780c8a01d18072e7bb66a77)))))
(br 123
(br 167
(k 8 13 0x3197c2e5d139062489ecce607894efc60a05c1c0c13b69b8370b85f646273b84eda3e298340880d983ee010ce181a9300cb9060737fce63641052ce84c1046d5267900c1a731b208f91e6e2a30cca1ea1249042a02a6e5b3da846c03d6cce6034149868367503eeb30bf425a50750908efb3054855a07e7c1e07410864d4edc850047ca11bb6c1f5a2e8dca3233149223ad319695e5dad5aa8e84060b65cf6a50b828dc0f718fa3b233291e83b51f1b17c371f07c8537234100ac60deac6b6107da770fa84a49ef5a84a4612db03b3896c066e691f0fc73d)
(br 153
(k 6 10 0x9ce63e2105c5e2f8f0b915be0e0637419f4228706d14dc2d86cfa8a062141a4c5407cf1422870db7c12e2a1d3e454900407fd6895ed4631f19144a36228971c5a87af3d)
(br 125
(k 7 12 0x5acc1a110b8294647da9d58e034da8f150b87c4dc192a96e240c202338e1b2d81b6702816f65a7a0640a2d8b4dc5421054dcde1b0b9ea08ff3125e6b0127a1c222261c5e7b2d2ec6c2f2085a152250a228f010516c12078b156e870d91e0a47844d65a0e9210a322d3d07f501438b6dc2a9316d6e8716838071501db41a162f478086482170553)
(br 174
(k 8 19 0x126168934d5a2d0687fb44edf07cb0c45108341ea16c9db8219303d5dcdf049141a831182854053d06fd0f8ad55aef59812b559a8dde3e891bcdf378848ace1086625042da29bdc6bb1bd12e307a80f5873d07ddc0b5e578b50e0d0439696e3c8a2a2708f9af43b682a0f5069b81bd55684e1fa97b7d0ea103f5411683d6dca38901ea414482a49b2db37cce73e9120e6c96a783fe02c4a6f3dc72264c379a46f45039281f722adc5ab51f0c88a0a0c9bcf5042a0820707c9868a49f18545b6fb716c2a7a05ad53)
(k 8 16 0x21e25defa0da2a3cf44fa3c1b453d0581863209158e7a47b69262aa629816dab50b86181e288aef5ad78193e8b7ad4cf413d5dc92020d599b552c50b926b529bb95217b8580d9f5482c8a936e2485d8312229058e8f1693e034b8822d63d7a1fac5fb08a825d0668d0e0ec4abb10865045ac743f5a99eb3882b505a24479bed6a7a4503282ad00a198508d14f451ed9741b12a796ca09)))))
(br 119
(br 187
(k 7 16 0x2b8443eaee0d024a35244a981ea832396e474101ee1c45c5a0d0b0491c7fe13f2895d9443eb70b06817454fbb51ce725e7c2c8e0d2d47cda057b1ec768ad9115440e6a4f9159d949f318bb5281d9eeb511736ed80a31f39d451b0d6e362f2d01c073506b466f1b5109d8e656aa0c15531bdb48a07edc345e03a2444043c510782117093280d1b10db91cb74133)
(br 167
(k 6 10 0x2fab7c1e36b7c072109329041e1a20a9824250390876a5208b43eaf6e054126331d777c4a05e0e259f3186805ad30aba38350341fd074711)
(k 8 14 0x1611fe8940e6b8a1f078449a610681d44762514402451f0283c222a08994568ed822a8ec8a11db351457c548218d043e2455109146ab69042ea93b9a804549177d9422482355483a8aed7c0701e941a9f0fb7036f20f00feabc5e2541a2d180f0498e945e7b571454a732a815a6b42b8d954550d8143e2d20bd80adf0f63607a8bc3f604addcfba3ce39068c1aa88b4aaa539c140584011a8a20b00a1f92eef8ea0105a28f2d22f3b13e450b82fac4105530d2c73b8bc02dd028be46f90d0714c0907d08f26507b74eee7008387b177186dcea107dc141727f9ce202e8ceaa207351147)))
(br 145
(k 0 0 0x0)
(br 115
(br 167
(br 162
(k 5 9 0xff65712c8966030f2458c63c53883ea91ef0fd49cba2e96677f6b18061e03f1c364e7a0d)
(br 96
(k 7 13 0x57807aa39244e1265078064fb199403fab3633f17d8ef549388eb3490188c2416dc45e5a070d8a8887d2d8ed1c1f557e098cb67d0883ead31501aa4410f0d082151045a493f105f476c6638684e06e08c2faca2310a2fa3bbc36c6491240c461271806cf70bfc470f856bcca410f3d)
(k 8 16 0xaafa3e2a9aa9435052d806e5addf412a51d9d441552503e8e220fd43e0f1b27ca11381e17aa7cf7349f411b2769f3e81e2a51b2d847da91aa4151785d525b033285b03d63c3c0f0d154f40f32835524e5f31fd84e4fb6c02968d4fa5b2aa1f7d1c7d0d954545b01cb46a11438151d8caa1b10e42d1a393c7863a5438fa4eae2de7caacf0928ec60f138684e36d4aaa0789f4a55b471da8ee32d1842f50142346ea3ca8c4a37a89c6c319256bda827a7e294256e552e89f476d8b69f03d40a2d84ef8887e2da383c34d97382f52d248360beeb3579268ccec6ef118483f630d865961e5b3dc7)))
(br 175
(br 96
(k 7 18 0xa54293e4164d0bec2ff648925f649040f6512464b79249482af3283f40a006c60f3f0482d9245a33d1f47a4964b1bbda6492688c2427d455a64d45058af598a87a7c063e935940f6b43f53f1197c1eb33283d42f529146a713e8288807f546119f16d1454066505869de2301c5abe3539c6b309d4b5763d22878121f3a9ac5a35c13b)
(br 91
(k 7 14 0x1eb61f334c783b150d138aa1b09f6f23593888d2cb2787f2a132812453e9d81f3509e40f9b2c9c4443f6a855a1f36f4885fa74956cccb1e3f35191e4565a8cd22f98bc4e4f0bc1f2711cd39cfa30b654a5f63a2942528da1cc6112287836410797ccab38feb)
(br 71
(k 8 18 0x1686d0e73792f8146a3081ea49069949b1e0557cf21252b3c0f1738787152b186cea4d650195c76610d9d5158252cf8e6755281e2122b865e41ee706c228be41e7a1ea680f115076c2a032ebc87cd9e67785c6291a94cbb60d04bb2715295c36049b23f72b9da28373e1942e5a450f1fd8120d2a9171c3d334220d07896fd6c1509d6cb6112596eb0bc282e411a82555760481fecb0920fc83c4631383f2cb417112ad281703d59a5a01829d63d228d84e7911753f)
(br 101
(k 8 15 0xc90bb542a577d1bc4b5b27d2aa463cc920a291e1f585973e0b036277d2b8ed1594b6091d40f99d6842a43c29a85d0acf82731854824d7d135543d5b453245a12f23b4c61381ea233d2ec44761dc787c427a10b5d924bea84b68a388ec309acb5665b67c7914543c5b1143c138e192e7eb6c9ac0fdb0aec57478f417a8a9741b26e4b9d9cb50a9af85f4c13546f5db5b9243d0681f2c15d1b71e11c9a518cba091a41f98f32cc61a6689d96230a07b96d31fec3f21f885ea4f294d6225732c92c9eb325b2672785407e992e7eb616687cc85052d3f)
(k 8 15 0x886c035825a1f92a86d844e0886c6b5a2681feb88ec4407a9347c9f60f2d60f9aec9b5a0d04f3110c93ec0d77c38650b8f9c43fab1c7e6b110d8645a0b8361d9e23f366801825bc1a650b8f8ae87669c464ea438887950b2c22276687cc11872d1571c3ee1acc22f7d03c12c73b1861cea7d0f99c54a479daec5ea135a1c44612844f439e9840fd0f99681e652e9767a320c6093b508f4221f3186ec6ebc2a9344e797d18c0d2f749542fb4798576767501f9a273c9b2c13b0f694ea3607a3c645707b1c76a5389a9d2270d4d71e0f2d41)))))
(br 153
(k 5 7 0x1e43889768757178d844b68703d5140dcfb1ca30db18368a873d)
(br 174
(k 6 12 0x15e2f3781c4e0313f60f50572557f6aa49c026f179684e2f072285e5722a095e362a11436070fd4bd0e1383e22f07adb817c80844150ffd4a3f6ab69528a630b)
(k 8 18 0x179ded3089da94aa120d059168ca32520add0e0ab0e2f0884adc820e1150eb52d9e8b4032e9b49a910b10e5b7523c0f32b96a94aa910900321e455e419f228a98c22e280cc6af09268de5d2086c032e9bc8bda7a3391522c5759827552b69867a4d0b5fd8360b0881ea6f2289c0386e3c05438895c242705a680e670db688a823f53f01c190b0760461daece5a1a9bd0eb335aec5e1107228a80e03c3b0cc359d7b14249a0d46a83e67c5446b52298d04415685f287599e8157c7380e7e3b154768ada16b1c828718ed45d0b0ff28a7a02c7a2722f5dbaa40f565)))))
(br 157
(k 0 0 0x0)
(br 99
(k 8 14 0x138a1178385e5a018d8ab1c3b96dc65179285c62fe934ee17ea0c6cdb7781f2b356a0c9d1c138f86da3b8cfca25ba113ecefa153d0020e1bc43e071b06c6a4fc84fd5b6cb89258db65d9d4271a83fa83010f00f92759839451cda0c68e07cb8cda7e1f0a81f8bd87c2d1d9d5d746367bce0465d03a387c232e81d5206123dad446db36946af633d1702d5a9258ca20d0b824ae0f38a38014771b0c360f09217ca3b8c021b5a9f854511f8556a71bb3d25)
(br 169
(k 7 12 0x18c4aaf59854009ec6c855688c4a8e8317c8ad59a383d4a630f1d061b238c5273b94c461507d693e630a9f40d23b1d741f07e8c677da4632b4ad7d739048c7e73b17bc27c2f91f9cbb7c820f907dda4147031c6cb1848e026903e5c65762e1ad48236539f08ec72ead4fd8c5a88cc78a3f0949)
(k 8 13 0x4ed35a072d4e6921181bc310a49df8c17a49dcba249398c0f569d9966273b885c61b078b349138c9777c038646d66c30b8847e062090525be07136d4e78a5310813f56a920f926d98a60f6f83f00968843692068bca607dc841f8ca96f95c0e5498c1e078f0e22f07212983482062a24b486d9e032093543be25105662ce7d24061a2941c03be87b61349ab3c5fa5781ecc08eb5be49ed01a0c78360fd04955c6fd18940e4d2747)))))))))))
(br 161
(br 115
(br 96
(br 174
(k 6 12 0x2bc9f2922585789860ebc5f022ac9b66813b11c18193288e0434da52aecf4c2662192cde651cf463b29774b68a2ce8cc306194fc3e7a8e0bd7666491147aa526a389fb8105)
(br 162
(k 6 11 0x3f652587e9b8aaf0be4352f11ee4d178284f352db8bbd1aa33a99cfc977a57814055f2bd2eac753097c7e34cfc54c41f03362430696f4c616a8170c7a4d33)
(k 8 19 0x965f3ca69d4247e1f8129a1f86123259351c8101d77864d3303fa0948a0c2a33019883f4342fab3cea2148a835d93c5e4d792140ebe42aec8a556113c331f0db745ace147ba8303f53442a3af42f34f199d4d424ca0683519934cf5328a8d41e6ef58b246661c184986652330c665f0d3acf84f52c43425a0c1a8111a3ec232d0974e98156986b06122f10be35118487fc4b2f8ccf26513414ea878276198673b2f88c2303fcc25f038be73c05f6613b3c88c8a6f1528c2a833c84a688e1f98af53ceb1a07cd56490191d02330cc1f57502f95f3287d023323006832f4353387d5d586120d4b3d)))
(br 91
(br 162
(k 6 14 0x3e1b67578aac60d338bc64552d8f86ccc244b6ddd331999a93c1d4cc9232bd0f2f807bba9f84f612f80f5b0dde82f917a480c3b0d864c45427218342f49018bf5e1fb7)
(br 134
(k 7 15 0x118b6693e9d59e8e4f5b863bd01896920ff403dcb54b48e9d899834e6a59d51c3331215b25b3a9184a7c966f1f8cd1d029101b0c252fe79a49e1fdb868279aed8aa27b186cfc475f1987f53115054ea2dd4a234f9dad4ce318bc54b425c091d3e0691f6c6f488bc8e8d0be63f3b7218afd308a8c9c2753f07e63f1b0f)
(k 8 17 0x1fd90d9c2f1151248e912445ac3b112d0c07883ebde121994a6747598ce2a0951ec41fe848799e9f0af4a048d309e49e11f68d7d0f528498d3f08e2f01a7fc09b746a8c6c3aa342f37d2a8fc9e3e2a93c673ca940647079da8cd4094089e638bac4f3155b450d7b47e65470aa456e258c556660300c96bf74c084e3f3287665086763e156fac267608c96c7fa65fcf469664b2386702d262966154098c7e4b331be664bbdc309f30c41fac209094927e5f1aa78599993edc19a5ace057a430f0d)))
(br 101
(br 163
(k 6 8 0x3c7e7908c5e6570f1ed782f925a471514f2091f8ae1e036cd2d1c3f0503d4a62b0c961a166654b0f3d33)
(br 167
(k 6 10 0x4721924241e338a875095b8090dd88fc555d767303cf147e2b9351d6e268a869860570d8c1b0a9d5561e233d1ccaa3f0fc860f3d6d)
(k 8 16 0x559566ed0492c1513937140f907a2a93ebd1a1f313eec9a7e0f134d41e9a8fc14f211a1f363b67ac630ba7c1a092de152c4b31f5917242e090a9340ac23189c0a33ea84e4d450b467b186d9c543c2fec9ff1f4aa3f8d9b4bb43f887ccc27515414d40909afa091356caa4b4508b92b12c45412aef21fcc0a8345f267bb19e4090b95c5a0d4b00a478ab9388d0daba3c1a9a7e8e17e43b1511734308ad1816ac56abc464e4f59846450f0696e16d14cd139359c6b921704e6311f587a38b76705aea8d2d954d45b2287a1424d32d83f21c56ce67d610ed941bcc766367be86a7d5b0f15bd)))
(br 97
(k 7 14 0x268489c4f13284e3d5b869341e13f6c1e2b7a17fcbc2f1e8187c56854c6273cb487a15573a8aa9a0f330245a8563b749e0d93c4b321a685cc67686863018ab242e1a52c9e1a21834ca1738a685e4d6398c3c7e68ea5)
(br 98
(k 7 13 0x134c6c94704718cf8684719cfc788e6f268ce34c363150b8d6692787c7f303c5833e433b3a81b1e0563d8c6b3093ceb1a120486b630d8107fa170135ebd2191c66c67a198b53792e3c2e8e1d84add025a854f4095e93c1f10d0f)
(k 8 18 0x173c9948f2ba34d21f30bcc8f2f0bcd207d998c4e201ae94b19b6cc6c70789b415329e4335d9b534bc2ab73318a048e1f989c093ea3f34793281ee179b5812c15ba3cbf3c1fd995560d04a04668f5d878d6cf0781f6618d3b235d407994ec1a3d3698d1a0fa8bf6bb3aa3d560fc54120d314f2f46203e04408555c09469b5341e3e46824863307db80d456682502150790d1a7a767585c2f32ac66311f176bd6bb703cf5f46d468edb6199a492ab03e040ff3d0fd020fb7a51b07c0f81189e42b9351d6e8118c795746a3cbe3d150b99a359eaed1a218687be9c427c4da57151e83fd1e89d1c3d093c97a3d0f4f19))))))
(br 135
(br 169
(k 8 16 0x3c6d995de09c5238cc2fb9194c356d07876b7ac5b41e0ddf6100f5942944320119dd86a03c1a095916b38b22d28bd8e2cecf4b824a2079add668c2d945b41a028507f8bb0b45c6d9e85288636d5888d120d0119c97288b8046771352140251078c9f5852c2d8799402190b8228b9d4a600b68256ece10954327d6128c321e960550a0ff07dcb20f0cd781467566d83281e78adab10ab8a8c014fdb5b7ce0d198429676c020f8b9d9c0ab12194c2a327d49)
(br 157
(br 123
(k 6 12 0x6f479b48ab50f1949c192d9647d01c94762cd6a45a5590c87a98532d41c32eb03fcb24e23195b44653eb03d51e455a8790d2c054b322b30d01e43075333)
(k 8 16 0x4f07e5464a19529442143592a64f3501ff530f1981a2317fb633648fc2ea616d4c1fd57b68a61e048fcde218fdb41fd5782f303eb12851fa9886664707efb08ccb23f32b248a17531386da98689c2a230559453330fa83cdb03f204d7ef88c660f1f991c068541e196108ca6b33332f583845912bba56a34938cc8e5325c0ffad45e2369146c4e38a987d6836511781b28a3c3eec7e1f50c66ad0b9d67311ab40f53784876530f36b080d49ee1fc9391c1e231fa8eb369cd0c47da2c8d402a60ff1be1ee91388c2e13b68092359a3c3ea11b84b61983ca22887feec169448a1ffa5eb074b))
(br 145
(br 174
(k 6 12 0x9703fc0e0524aac9ea6f27e46a27ec0a691987d4b068154a4a16b081a27a8bc2e45070ff892df0840aa5ab4f0492503ac9447ea512d57ce1141a094b17a3)
(br 118
(k 4 9 0x16a1a47ed32a5ab45c66e7)
(br 167
(k 6 14 0x37cae12c34aedfeb5a89f23f894c0f56bb54349646630959a7db65b3e8543ea4a0383ea4900faad52c622f34ed98c761a3398c620115c436a350fd42464751187ea6713f2c6470a81c7643e7)
(k 8 18 0x5b63518ec36230bfac161b7d5e12b997f6a2a2146359838ec643196a14a24a2f0d0348a2e1785a5103c41fb1d8bf6d06a56481a43170ec92573796a008eeed0c321242b0495ba5a21178ec8a5933d0d4a8316486e9c90bf2b9bd0a1bb5430c8481a2ece9609e0e3b6e8c64925928194b2c97ed8962f27a1836c8c3ff2da290cde5283fa056347c9034460344f903d52cd24d0285f26f47171bc2551a49be49430c848922a6a1250cdb45378869a11b6d2263170d4e6076f914922a0ec8bb6150d65))))
(br 175
(k 8 16 0x3f5103f5ae0f26dd89e6293c31b3bb07dd463f90fa02eb3383b011956a9944ea4d1983c9e3041e4d6ba32505c96a31b2ba3c1e327d179c42f7b09e32233e8bc04572343f2468bc030a0f9928a605e6962e3fa33561234660bb9c1f311e2533143e6b3253569146e70117b6cce590786c60bd805466a0ff04a0685c46c3b60bb9cfce73306c4ab30f03d4a171183f23292c660f3b03cd31e09566310bf52c347e64f5181a06b98cf3e8ec3217db0db081706928643651650c16b0d8be75a27a93d46170f034cfac4b03f40fb89ee331fc83e20642e0f1882e1f152894ffe0fb8be6c24fcd0739cd2170150b934aa6b5aaf2789a0f27a48350fca141ec24a01025db0db091e1e3f0705)
(k 7 18 0x3fa86273489b5a5a92c7e854900233f4e6cadb613488f91138392454a6078cc322c8fc32431983d24c569118de5907fd6a960d278fc8a86af56886630cab4cc1e230703c6d7498c464f078da26df8ca1f562b4d68460f490d4673f15ea1e3332834e60e2b660191fe8fcbfb49351183c5a98bb6c23f0c16d82494f75a013524aac630f1505)))))
(br 123
(br 163
(k 7 15 0x2bca606734281ee93228ec7a1ab7648240d428540d338551594151181bae6506c96150f4964a1f73a3c32c6064850a0d2c60c24cc1d8950a6f47804fa4613d524630040e2549a2b6c55e4190154b1e2de94ca1a029e9b2250399c0ba0c67b2b22c87a1fb5b294ce5a17fd4a2d2d88f9c67068bc04450b6dc07980447ce761ff0f)
(br 145
(k 7 15 0x650c85e7d51a1add64422dd7cfab60fe4654c6d8f67c8a92050bfe0331648de30c88d2d7378bec623af2440c622a05f21fd87ea7a231261a151e9155a650c8186f73117034488142f92f1eaf9843b378641e8b8657ebc62126c9468a7399c5e421be4de7a051640a3b01fa3b1780884c200802b25b1081c0a9e73884a505a35301ab25b0d814de92190f)
(br 157
(k 8 15 0xb8249c460d1e80ffaf8b61f2c93cf4591392f242ca597c4327171645f172300c61acaf994342507a92dd74abb0c8b68bd693698055aad5a8bcdb20d079b2c32b21d9645a0d2d8047c116943b3699c3fe19eb5a8387a985407c81fa978857c13c59c478808f6a3308048a364fbb295aa23278bc0d21ad54c060e9201f21a018ca1a0f9e9183e5964b554cb31476a1faa994a1a52c78f43c533288c06434b33)
(k 7 14 0xda73af188cc3c884bc621b0c8cc0c6f0be47eab539d785e639998c49316986915f3c8c466062a018c466451785c618dfbe03af188cc547c198b55f0bcc54636605d7c17096d818294c05eed5abe0beeca0b82ec6b14b3bc8a5db7878170c83eed7ebc63490bcc7d5d82e4b119f4023e0cc2992b207c326d4b0088ade1e3e85d7d4c5f051a4be03f90fd65c0a01191f333d))))
(br 119
(br 163
(k 7 14 0x6305a57612c9e40bc3fe8a5729b07248cdb328956e1a03fec6b733115b62a1191dbe0d3244a334b1862a6f41bc848b205308025902e782d2b92814b2029440f30ba985e6652292a5d066727a806946dd9a0c674b0d0f)
(br 187
(k 7 16 0xbb154d7789c1f2aa14bf26a7e248e9636dc4aa210d81503d544aa2e2f1b4136ec20085c2a01f6aa2d0097802e2289658a651513ab812766f2721935b64b6d02b66db32a2434a62a9083dc0a8bdcc6231383442db4b912a60ff145464f2982a090fa91c1cd401e8cda5eb71d8753514c1c9e0903fd6447e93dd65b83a896e36be4485115e729adccc1fa9942e312991db6e705)
(k 8 15 0xf1e42a0f13998a60f5b8351c31436dc008cc1f6ea61be24c4172ab3ce229405443e8e03e050d07a98cc63bec22c85f2271a84a1adf368c63318c3d924505cca3307dba984a17738794506b747e6595186fb117cdce170be5bbd67385c151c336f9883886e6dab52b8344217ee299a0d5e07f8095a9cca21a0ffe2998c4dee70781a2f1245051128d566574311424b51286e280ec9e70c2eb670395c4a5317474b)))
(br 157
(k 0 0 0x0)
(br 159
(k 7 17 0x14cf62f11c495e61b2680dce4931cc20311d12757d0579c47173f1f403c50fe7466d134642ebedb5f87d0c920d2888c0fd00f14060d56b55840d3f3cb796a2fd0286cb317017cd99cc1f2791bdc36232480c54a612c340d2993c6451b89f44b63589442a091d6c207c8645e1b8a1fed620d6f7385f9174710c12e701f537ed80d4a150b825840a8a7da32e7338907)
(k 8 14 0xc9f47dc90a85ca23b14c24ab4c24a07008a6f6c6ca10a2b94cf40e2e1523b1a44fc120841a170ff8f4328b43fe191e87a030613e4020f50027a070b8a8796653078f7022aa1584850720caf0677aec32955d8c4e07cd4a73638f5b49a0d10a5e444e6d00d5c9a5e35cae7564b181a014d2189df7141f88d43ea0f8903cea8e4d15a1f98be249a0345fda8526a3b08c6df1380fd93a44736d1ee2b487d891391c1c42ab4c27b1fb1922120694c1ff0f23c0928ea7d17a8cb25dc0a142fa248f9e4087934046d07ad24744849664726a183d024a30a3ca66d071900e46273191c01b7c023d9f00d8c540a80524a507006047a1e6de733)))))))
(br 166
(br 101
(br 167
(br 152
(k 7 13 0x31ac4922703fa6354855a68e5d3b89a511c1c2a44dd816670b856045b168542aea81c7e15df3711488962c87f6b62152a81e245d811a8158c926181fd5eb0c9ea0ff9764405272104e0a615b9247e02c096a22168fcdd5c0fcdc1fd014b1810fec1f4cc603ea16b19313902632489fa737197645b42c8271189b522416492cc92015782cdc0a59473d)
(br 179
(k 7 14 0x44b19624e4323881c35989c452211acc23b513854c3910d30d66271f9db7a810d8456e375713d48607558ff4357306b4c369103e76e81212cc273192c0bb3ad0bdc628dc1e673430dce7221b6d0dc07988d8a17cd6834ab089562f92bda8c657118dd0c37473d)
(br 98
(k 8 17 0x6c4e2e90d2c023a8044e0a07d6f407005cd1a7537588230aac6248e0ac088e579189d1ab1370581605d983ea161fc91d5e0fe8ba0bb33c89c96b137056040faac6277c446109c5e1ab082a0440d88fcdc0fc5ceeb111ad4eb4a22ae1ba047e4b19607d29b8d8ee053516a464b08ac417122ac0a51c537c22c525c4938683f712e156223144fc4331ac624215c52cb51182f1c2301588fcdcb20dd8c972700828853d9a52e0f05ab3d)
(k 7 17 0x1f300b1cee79144510383ea0bdf1142add421bab1aaec07808dea6e6144844b73f289e8055960944aa42088dc7e2f2cab9b262b18e686da2a51c16c70eec6864081d12a5058881e511f90c16bd089096a3b3d90ca23f570fcd200a147e6e18e2444f4398299c22371fa047ac76d71))))
(br 135
(br 174
(k 6 14 0x1e6da170a914aedea919f2bf0b88c452bc8a5834075fabd12051142a6e4e17ab5341fd4da0d578385ae3057702a0a169b82d2459a585a8f02acc9c373796ca22a4947)
(k 8 16 0x146ad2fd91e454395c3bbb11e450faa941edc0383f6c11da94164e218910d24b30ef244e5d24a3886599cc764356938e6074701c164521db85cdc2ed4a574692542730f88aec90fea4405f5a940f5649cc92374fd9a381d42e3c8b5ebb3785d1a23b7610ab5a935bbb4c6609545e65b599341fdad0aa5b009b42a96e3cdb8a85ad374986ead07272949a1b85cb2ae45068c542915666e6109c1c0f5008343fa8e01fb1e67c82c0f8acd74b3c92a4162351db8ea0107cca159ab4da0e4e9710a585991319224d28954e64e05ee9a5743069b4732cad437273688c8696926a15))
(br 123
(k 6 13 0x5ab383e23dc50be50e2f116b4ef107c58e873d17d7a4c2f30b2108442f241a854796e5a6b810dc0a578150e938110e6e6d40815243c1646c5a433d4382b023779)
(br 119
(k 7 18 0x1393aeb8d2205278553e7707f4166f03d479691744bc94500ad2ae3c85eec911068210b023928e6f06a142b8bdc0b0b2055d5bab96afcda0d0f15c421104725acf7c9a5abf5d08aba1507d42ebfc97981)
(br 163
(k 7 12 0x428aa8536b381a67371b984a25d0b0688e1c894708e13c4b574921511c478f2486e1c4709f64716d9b0d0e6e1e1751d142fb058841a2e06eec1f71761c5a008b42d1b371525d64fcc946823475704615471b88a1c428f79001c1910391c5a058dc0e213f05)
(k 8 16 0xb486914381c6d5a90c46af5b8f522ad59a5854274390d1a5706a440ab317fa571503cc1fb3f0871507aabd661698d4a0a1e14acf30387cc0387cc7f6c70091a64e2b548a5b0ed540d071ff81a31a19245dc92b8140fdaac79ab922d2b834922a23c4e0d1507984e2e21e39f92247b250e1fd3b5927a9f07607998ce645c924a153f66038f58ab322a1c9d2c071e9147e038fc2e4e0456c022a0da487952c1428fcaa6a95c0e851f956d403e49d8023b42b04ae2a230a545008557676c11eb9837ef88b14ae0ed0cf4e6232d7947))))))
(br 81
(br 163
(k 8 15 0x1088c5a8906acd1e15cb50610e4c9a1c008b64c870864c5a8f0b8585900a141c5a5fc986b38a517bb245adf47a3cee832e8064512631512c06ad498ef192ec8d88ad590c8b44b0c8ba3c2c178064c32d916a3c34b10682d1e466623ccd7e6b001168bdc6c6d10a3e45675e224193addc886c03dc2f36593d41cc30e0b85406a991835f85ee01478b4146316bb4375a15a87038b88c2a3b5102b42030b8bc165a01930f02a1a8f0621f744a3d9a0842c1c8f2d5d80e2d1b870aebb47ba81c362d053f)
(br 159
(k 7 13 0x108345a16c7a0c9a5b8366f1f448b7118b41e3d064d611b41f3685917b90b8834c505807badd4aa2050d2d5a864190b0a834460e03dd8a5550c804163c6facc14ce1f02e0a21ab259a606bb833323cc2210da06e344aee1c05ed58ec26386c5a060a2ed4a1b35b649e4210b64de6b0d1681a158f073f0aa1905d5a4c5e4b47896378b437576e4d5f)
(br 135
(br 167
(k 7 13 0xd2df1846c3f1e5706c48bd1267610a91e6d0683d9aac423092d567a038bd7621030351e430b51e0db5118842c1f09712ab01868064b71a1d76353d648845c0fc804a2a51e95d5a15ee31b5a9e95c5ee2d4ce0143068541f1ec9b7)
(k 8 13 0x5b827ad693843df0b9e82f0ad19d44f74981c07f87e6057103358f4e2b24f9d51e5aa52a80442019145747938f55a6a118b35d009eb0a5801b88b8d671591559c2a7a0fc828d72cd24d13805d41f02987344781ee3d4b10f6ead108140c259eb08d8b20184e967a0b9443438935d4cf1e5a0fdc1a450ba84e219e3cd61716836dc4e0e7e0b2ba710b8ec7c0a109bc160601c8adf01da8075a4e2b49d346f6d16ad5522dc795cb545ad0688a4b6988c1ab503b7025aaebd7406b7b53d0f))
(br 123
(k 7 18 0x1826d4793a1c42325061f53d21d842d0fa4cc2830302f6b41a3c5a2d1dacc5e3e8922ec83f36169a46bd261e82adc3c2fc8760b22c480e2db750afb2c3246d650a0b592b36e07f28f1964830b041e60fe70c6423b72d20d92b23a808bc7c2107ff19b30371e3e03168380259214f4f62d0533)
(k 8 16 0x353bc9dc655716786c32a11543619df1b5660c8b58ecf734a895c32711681e02430671cc76d17c842b39101f6b3448058e5ec21545c438cb8e0c021b403a6ef71b88b45e06108ea0152c794a1a51428b41c056145a3e38a1d44aa0f703a0cd4420502e2f678f81c42050f015840b02e67168ecd56607f82c9d76be3082f389120f74b351c40c235445a0d61348f8160fb685c1a0e04ee2ae0a1ec0e0a426726b7)))))
(br 91
(br 159
(br 153
(k 6 7 0x5c7746177528d3ca2238666e1b196288e6e77be699741901e2ba8e0d8b48e3c08d75a6064f21)
(k 8 18 0x5d6d1236715988905d7e8923b3542bb9e5fa1b0492428d2388f1e6d7519112321b0edd404891f08f359ba241fa5a4782c8ba3d0c9247db82f9fa623d0d0a078ba873d33ab681a8d5f8b4da475d6700f70c80c3492356fc92da175133c0fd699a64210c17be91109b45ee0d37c55006dc6e5bd30be4c627490dcb702b5a1fd8cc48320082c6eea07e8d8af192107f615b38f016172e83f4b407e8b412e8522c5139680c34491136a89993c0585cb44e05b594402d08a16b0d9bef8488b8dd6ea16b07f49e169255ede0bf53e4e1382869c4376282c3789d243eab30fcc86056d00b1b23815d407e566ba4f1533c782fca1c86164096e36b31652d742e4f213f))
(br 135
(br 162
(k 5 9 0x6c0c1659529f80f30f01a1f52c856dc4b078fc9c371aa844e05a3eccb26605)
(br 134
(k 7 15 0x5d4b03c47e27f47e860d0a8960d0f0755d3f1180b1183f58a751d5752c0798322348ad5743b150f4706402ba80a2a7e2e80667529d81e21eee518eeaa0130d620d4683f45e965b82c1a1e912441a2d5d190aa6ac3236243601b533c1e3b0c68632ce294b6367117acc762197406911900ba88907ecc36ba6319f0c03c5756e1e2a1aa2416012333)
(k 8 14 0x715183fa195bac451acc1fd43ae9d5ae4e35d3e439a9398d523b4b5928eb14b0a8360bdd1eaa3064dd621e2a946078ac4e62da106c5a0faac41e273703edc32663bacc1a96e840f7398960f0096d626ed6138540a93d1df83507d53e770ba5e4a296e0fc1e06612fd91c13eba353e6100b4b58c489c0605976cccc2f00c9c16b323eb82d3e8d289bd2d626a3badd661e009f96966c5138d42a2cdda4f03629f9841e05bf0d)))
(br 163
(br 153
(k 6 9 0x186031988f923164c36e2bf3581ee2219df24d5ec91deba8e8a01e2151192c5c5e192108c1e198f)
(k 8 16 0x166b7508be61b35a3d122121cdf935ff7b14e639e4add260303f1df16ae85c2c2d47a4c3460e4a3d1d9c47f834da8f0bdc92911741a9325b7c6e0ffab444ba0d4992caddfc3a112cdf632ec485e370aadc2e36add22923617986230b08edc2e19285c6ee079aa5beb102e4864460d5d213324c161722b7c32b7059bf35b6adc3fe19b8c8a0c96c556e031798b4a2cb8702ab46d1d82c43264727a86d6683564a24b0c8b6e26b37cb48eba0a85c5a492becc57e9150f861b069b8782896422de0fd15419e3d1b0e2cc5e6235e05c96753705a3b5976649acdc6c4b2a9c42242053f))
(br 119
(k 7 13 0x2d0ba84222139939e4c23d82d3e289687c17bb9ae85a16b7df07f2b705aac5e2cc5dbe0b5baf8680b398babf66da0285eedf08d3b5917955820513e4909984ff8bc8a9f5f078b49ea4e07e98466279d4223687c5ae246954022d2f3509c962f210304b2d39a458a1ce8c9e554885922276fdf178915d01e0313ef945bc4b17450bc5d0a81406be6f0d47)
(br 123
(k 8 14 0x2dd123796e2dc543b386f0d977143f5308186f8dc9d1e7767af0552d818b8425e629b8c50b154b60310978b41135a1cdd241bc0d66c3c5b75f06e3697a496689122766eb30186806b36d109149c0359bbd78920ab70f37c078d98841be3c642e83e3c425e171b80f10979850ec32e8dd144f8ef81bc8363c8be61b370b89c1557e845eb30f95e5a07eaa1b30f93868479a58052f8070e840bcc1a32371b1d41b4385e632a1798f08f35081fad3b30185eeda02f38f488ec642e2f0758f190885c2f7b30ba49488ec64b22fb72133)
(br 167
(br 115
(k 8 15 0x3dd2cc76982d1124f691e490bb252d224f73081b6cd259a2ff63c6434a3c45e5a23cdba64777924960fc5761f83eb46232d87ebbcdc31108f134b0e3c1adf0fed098a2d0f8f1f9aa547660feab407e97ecc26bab4c22bedbed70fe9ae17c5c5a6179d981a47b480c8f5d3a88d2dd72fda585e0f2e82a17bc79b644d48f649a48f6491e84470478f649aadc3e96c23607c3422471b59a1f13d40fd4d48f66871fc86c51ef9b6849c3192d628d1789cb402751d56c18d1a5a012a8a99cea31ac44e4b3bdf79)
(k 7 13 0x17da68436890c85e4905864341918d222fa113b68d2b31780f19528b6247517a946e3c710345c4e2f213243f25107b83428c4834061f52940d59009c71c5a0ea02592ad18b41b6a1694586a1478848c47985f07b8d41ee078b8847c9a1df03f211855547f1e6d2940197af8694a0f10592d6a7152d08bcce5aba0857cd70fdc2a0318c4e4b178becb46310abf24e22e22b7))
(k 7 17 0x5f078271fa8d6be1862aef3189c17521e4baf04e7e2309d7c37b689dae978a03cd44f0e2d8ecc9139ac162d6f8881e910c88c36698f17fa230d07c3c89d0e6925ef9dacc96270b82d5ebe6b648b4445f0d17c1e19259a63c7e6a311ec60d2e8bb224fa586f6492c2fe92da6550c9def915e44f523092c3b16866841f92d92cbb36b03d22de27cd47)))))))
(br 96
(br 71
(br 115
(k 8 15 0x7a82f341a5834461fb6b558cda0d1f8544786662285524f21181eadf470ccc21f10de47f9e46a145a044da85438da0a27179b2ccc8d22b090a1390d0a66088b50a8e237932c5a0b369fba82a0f855a75e02c0f1119b56faa3a9522f71e4b4463e3f0b56e2a661b7542d138a834b3450b4167e920d9824f901f31103f4eacf608bfdba2b5660f10feea4df1e814ea5a0fcc2d1c3c62a583cd55d82d1d7a794d)
(k 7 16 0x1cd1ac28f2649176a1c503e6ea0a4f269462406310191d7d965103fcceb23a89a7567279447c2fa81f52388e4c591189c077a6a0faad26032c944da1e168cf1106af462078da9f8580f3c8f97a33352f030e7998289f7a0781e3317a147c0b56322786707b81fecb1a87a430688d86f41e0bcccc25f27d58be6142af462af93b7))
(br 201
(k 8 18 0x3ff628873588a34fc1b57aa40f5068798a965987e2fd52a14060cb080d9d8f51ac21f98f30e05370ea3f050187c1f9d4460fb659e50ebb0d9b889996e5bb3814078a834dc16921fa86e4e6f6280a06b75f0dcdec543a5847b0d08459a3073d0e0a668f9980f184ccdde6ac4396ab4464898c2a0d11999560a914dc079db82c8f230f05a6e5923c14aa7e7981225024f0f9bc2a87cec9e8d08b89761b13d4da1f03fc9f6f264991eea1eb08a11e8dd84cc0a4f07b1a2d0cec26f8f3fbd)
(br 191
(br 153
(k 4 6 0x4f558bc40b788a0c323d)
(k 8 20 0x508650b02428649b12216f4936e3d2847a6d371b4860656e0fd3690f4c27f90cda8f750c4de8144a6b380519058488a88c1b02476b17ea8447b307f44e6f1e9b89649668454f8aad59c0b562d42cdf261e16d844eab0184441c496cb211388814981eab723d9a241fba60186d5641a3cce6d648583607b99cc2871e9b4dc3db7750f5121850e27378310e3d0a9b82cb51e1e02a850aa26644837263d1984f17c480c8f1ea4c362d05ab5b826d983fa8da1308274f2683cf4d60bf41fd1e83f4dc359baec3622be2480c7a810c37a1140b7807e8441e83b5368583e0fa99cb215b705a2a35aec440f3d36a3446b09ac6c438ced6224285e31a6d75373f))
(br 61
(br 231
(k 6 12 0x3f2f817c9b945270792894983fa28998a2be79409d866756996e355124d029a0feb6849bd559e875bd028f3568126c799a1fb374c6f498150e470bf4628521cf235377511)
(k 8 19 0xdee7903d582911a8631ebd04415768d03f50e923ade8c41fd01fd06e983c0f5139984e310ea07ea1c47b41a8e19836044523bc9b81e5da14cb3c8b4c306815e9d976bd8d0c49e4d07d45b1e18a041fd6d194983138c3c1a17c944cc55c4a485911288352691188dd1c5108d64c23f03326042c198c6cc06249aa1c0f2893db8270543807f50a6a613b4697cef08b25e49a0d472dc4e8744912be79312d4c2871886409d1c161e2b6cf4cdca2b7331bc22b302c08891e879e6ac4f1d4ec07fc7944153f032c2271b99de83301db902de7993df))
(br 211
(k 8 19 0xbf4cc62853781ea07907a83f5424d1533b1d4a853a8885f52849e4fb25984ec1a8e179942273c9886988d08da3b613337558193542a843093c3676cb370d46e0ff55de83682c4e663542ba9449e0f196663f03fa52938f43da642b3cbe27f8c47e9e6e278c828f25f1a8440b262388e035f1f822667907e4c890dd820559a4d7c8f44998fc63a24446a599bcdc1f9324eac1fba6058160a1137aac6f9331c6a8d438a864ce1fecec7e1f374f4168eab5f9b8782f98b4ec7e569e4f41a3c98924c20b57d8b56934f0963599c5a856497c7e790aa39b8b63fbd63a68d643a3d49e2f988fd0aa23f3)
(k 7 14 0x8e035f09d6e663f08de41f22526220fa147eb78f2ac220d9b87c429b9a83e3516adce3260fdd302d6e615a82ab736916b4812382c461ff02db35b999e502b302bbc16c10da045b068e6e1e028d4361a9e4366ebd4d0be1a9147e0d3ca39b924c2ab49a78b7bb1a87d420551))))))
(br 97
(k 7 15 0x1e8852207aa84216147924ea3b1789c0544b2c86c707dcea51086593a8840aba5e7120ce22725b24ea2e22b71d45e05389bc16110b8ec628bc1f07d42c2e2fdbd189a630fb8185f713e406388899c984507c46f9109bd8a963f0a87e663b13c5e3b02b1447a8cc763f0a8fcd243adbb040a3b479241b609d6845b2b9d4bd843f3080a930aa964927814eb423aa4edc2bbe0ffbd)
(br 103
(k 8 14 0xe6289b42c1fe42ac9516e98c5caa2a9781671638927117aca3cc7045c45d2f2d03f2aa2ab7592af489dc0d969543455649085555ae9e89c5c7e21696556092223d6498aac424921e7a85641386d64e6a25ab1cb42c0b39831115901e21f9711c51e17cca10fbac9cc8a212f5f01f928d42360893837e844bee690ddaba81b49a160f71b034cf113107e564368b5c4222ac720d7a8116835225eb189c0d31173f)
(br 118
(k 7 16 0x5a1bb7448c23e249c50e03fc5b92d0e1cd64766ac87caa019246c57a91e3e592dbd062b24b6487e6154287c8e55106c3170a8d90a5b0201eecf0344e1523c180f7c9168b85d278340f72aa168c5e240ff16b7d5e1f31033578d9ac5a47178111)
(br 125
(k 6 11 0x510d90a872c8b4364f932d9461f363b35be66b1dbe66239864c5b12223d0110b10a845eb22d0875e33169e80c6586d64aa2db7ab)
(br 153
(k 6 10 0x6c44668f16d59be621dc9811044b4761b150b51e47021be040fcc8a8f713788a4c5296d0a3823e496a117ab3d)
(k 8 16 0xa54280f752b250aa2571d9ceec2d07f8bc73428b437f8b64d574243aac8e3b284e6ab1ec196ea12d478f893388f444bd4991c622f518c9171a5c476b717dd8033b1fc8ea875e9c4f5640f8f44554e62147ac9528b9c542b74796b390a368856417a4a3c6c613b80cb4608b4eb460fba8586df348f892b26128ba86d222d0f83e62470c6b161c49b4962107c6d0b030e1388c060b628ae2e1f9807b99d64aae214261af118bc34ae5b2623dc5acd13a8464aca3c735bb0d62833a968bc7eac210aec903dd4649478b43eedf89388153a83f2c7710ae0321d198edd832d88e3d0ae48b8425e1bbb1448fcf2ac312d139564b83648b85f55d89dc41b2f1f1133))))))))))
(br 176
(br 101
(br 163
(k 8 16 0x7fce6bb60987645e428501fb2ed25c48dc07eb790a7d28c7976d60f4dcc2974486f258043e21bc51a012683cdd575e53185825e14cc2ca3f00b5c1e0a05b046e5d332d0c29a0703e4921de98044bab00e490f88de0f89b80e079159eaebc1f96f6433b84d6fa0137bb0922d11608dccca52f19661699ed940054a6ff088ed949e30e3629accde1bd840217e566b12283d49a536502f9449176c3737acd12872c81574b353269f827d9ba1d2c895999a3842a883fe6722b2962028a34a5a1e0781e5a213393)
(k 8 16 0x38555791594547a0b5987a8e17f3ea92282d94ee0fbd04ebd299ddb245651194259598b2a61e3dab16a1faafd520b151a9177d946f901c3e4c1947eba15470784e15125941f7a09d2c0a0f934d0dee6d92c8f7a3d1f8dc0fab1715e4b2d83e4566051dd6e0507d5829db83b340ab1258dc9a4324de8ca0f57c9b687aab1b82ca60f0446e054d01c07ab2acdedc4b1baac4b088af93700f1798dc0f6e4b13ac6acb448deb146eabd93683e41125816153703ca92983f7c5eabb736b28028bf4968e01ead136e6d4933))
(br 91
(br 163
(br 119
(k 5 7 0x29540259bf6d80999681f24ba8595448a28b4c96508bcb451650f)
(br 175
(k 6 9 0xffe92455994caf598de3c0aba2322804a953651bca902ae8b2650ab194d667e34c3e2599681e645329662f62c7a58caa925a2449b333)
(k 8 15 0x1847e448786f111acc5e61827e078a145d6746b5a261d8a050dfe5e3106f32bd866963369f82789ec7e61636528b5c07c994a2962f02e6135ddb046e17c8b65e050f1b1125add36924872a88c6f1e452fd1e370df15f87f60fabe90a311bc79159d2c2581ff637d57a8ece60fc8b40af66d01e60cb6c79864b0165a1bcb5122b284bc35b82c6e0ffafa0128b28b100c492c6e5d2d0dab1118046eb6674906446169bc79982d548c64f107885a6104576d697005b23621670c645549bc662a2d9bf0842970d8056e2d593f0a20614477766d17e80307c8b4ca1ff608d9192d8b422a1178762f1b370fd3)))
(br 159
(br 167
(k 6 14 0x488156e0303e5260be3c923605fa60f95c92c844b1f43f530b8c16b500db864c6a617289684667174663c6cf1974c6931227)
(k 8 17 0x2e8a66d3d8895fb155fa65343224bf924aea3c2c05dfa3c0c5d24a3d1c03f589358dd0c2d47819244947ae858936206e3cba494716a960fe88c0f3bf479ac6fda03f58a0fea386992c2cb4698592c2fd28c785f75e02ea25d2d5fb78a29f76896de9216ca219679ac4249ed07f4b723b7a9edb083e036084e1b370b42590a5c36511680f8f4b78866f0d8b8192e37a5f3c2e3e71d082dd36ea9416b3ae93dc217370b0375e17e89ca66f7181f505a1722c5718bf621bb94c4fbe1659c5a920db8cde060d89d1a4f37b7086a91b80b47d9251e07c9dc3e26f6b07f451146a4b23605473f))
(br 162
(k 7 17 0x2d8fd1a3b006775b47d586ad3b900d8b7a0b97cc326698cad3050d71c0af6a53986402591f802a37205c7632012c94221acbdd58661459e33012ce9a96f42fa99bcee3303f95165933051e4310d9a7e6e162d83ea3f4380b651a817ed008bc6ba602d4c652f62c8842bf72430360307c98427536290eac06c9e616e80bacb659d3bd0a26a212c83d5e07e66aa15f93b7)
(br 164
(k 8 16 0x70aac6eb9166c65300c5a866607b6c661984fb60fbd04349818797c436daccceac9122926d33583e21e6284e1e6f0aa9dc8dedc9605bb2554307e24b028cdec4b299dc0ff99be866b9154c64f533f0ef7a0f8b6d7233510b0bf119f6513dc98192c0a064a27d69b8c7ea498140f1930ff9440f3031387b6c97da48859bee44bbd08606150061ea9b50d98c43109f56a96270be3f9508852605b310d8eb56e83fe1667123d8ccd6b91baf45f178be8a0fc0d6ad30b9117c66772317d4c14c1686511f96851931f9acfa3707f436535f4b47)
(br 157
(br 174
(k 6 15 0x5f9488b5b33bde8771b1916b6d861f0dd58dc43b3449981b33278dd240fe49f56a60df8c8a0bd9c2f5932864036a0f84f76a99bcbd7ba7720f88330bee4a2b22193)
(k 8 17 0x6a7e54ad44e0b6512586bd1a9bc8961884cb1f85a989ee4299aa442d28abc16456514372bf261782da648b4c2f94910ef4a94890d1cdc915e85f223c86be655307f6ac5e89d721f6ad5f3e558591446ca62b3d9653138357689c06a60bb93f771b6079b167cb2431083ea516190d5217ec0d737a370be4922100c920de99a68756b35d34d8a5110994922d61acc495a88f3e6559d48b32d10a1c883f54e188566a627d4c6510d756653bd24c4966ab44801516e8bd565a5928556be219333))
(k 7 13 0x5d63a4d6ab114c2596884bf3e7d1f9c259511b85a440fe8d51ce9179940c8e773795267da19de8d41bb155ede770fc0c89471ab18cf3e9447e161ab186f4ffb0ccb8a27c40c8ea617cfb1231818fc2f372715))))))
(br 163
(k 6 13 0x79b299c3ff1fe98eca2178643c4b03fe3318861373fd300b86af4d0144d233285e61f1373eadc3c5fd28a5c6c5332912962331966668e4299d1a02c3fe4528b291a660bcb261b70f93)
(br 159
(k 7 14 0x11ee03289f584bc0f93e80ee42249890f8ce30a845e1f99681f249b706cdc4e172530889c5fe2a49ac4de92739f37d0c7d2185f2162180dbea3122480616c537a387d591696c365150db8d3268aadc16c5375f01f22d1980b62b7f4c115326946244d373146e8e9602a861b1691c2cfa2384d152d0d9b9c233a485a1b37b71ac8e1b593f)
(br 162
(k 7 13 0xf890d7a8f0d8cf141f1289a8334308a3c4363bd9447c433f03f823f0db74dc28dcaf42f9855e2f0b46c98365b371f8a828b28fc1e5fb90d90d56bd006b95f06c062f05abd943e0f93b7)
(k 8 17 0x4b0df24b24abc0f342889147abf3781fe2d418fc3f53590c96491be422a18fcca168e234fb8a0fa82c7e5b219983cdc5fd18ecde8d194660b37152662749bd022166f07c981cd3406532898cb46a02c8aca51c703e26f13cbd87262a0b47e510b3e8dc069133078339f0583c0f2d3188a0f28e39e833328b492c65347b901693332f8663d01b08be3f0673e03058fc8ea691b92481f179693c375615f222a33059b83b2d2c866361994d0ca2144be231d8b45e1f030fcc27ca94b37261930fb7))))))
(br 163
(br 169
(k 6 12 0x926e890f98c23f050886524856ec8f54680423760f9924dc0787ceac37aaac6e4933154fa7b2481eb0e3653)
(br 124
(k 4 8 0x2a7949ba4464988c2a4207fd4c8a6d)
(br 115
(k 7 12 0x11e0b1516a344724abba4470598661158f6508a1603f51d0e96071c38f0b55c5443b3c442c927e0ca3ee4a3a1c4476f21f8b56291194ce8da5055142d8ac787966a1468b43623e436ae663a83692b11d815660d8a92c0b336d)
(k 8 14 0x2499a4ca617238662a2b89ea0549b6724930f0cc9f92986635cdea4fdc90b91f7d221713d44fd22a3ca61e23a5111d8155237d74aeca5b36c57652317ea56522bb80f311998ae45198ca3377298b8112fd977cae23a99143c336d0ff8da47298771525b244fe8af92530ff8a77e3bb682a238f1b7659456ef867a557125151e530f1a75e5323a1425c894c8f0e07c51221053fe305d4987d4321711a58da05749b66d0aab63c2ffbe83fe3eaeb2914152e85a5323888420a7e22a3c8e530f0fc498170f7c0ce19087eda53330b))))
(k 8 20 0x2bcd8a711fabcb20bfa6eb53083ea1b88964577ca6215886522ba57e6e852caad8aab07d71d6a0f890cd6bf1193c8acd152992c927a4983fe23d53e572996cfb1291628146e2ec1637389240e7759b4cf66aef85444ae8f92e304e0a35022663f114146a0f8af42dc6229b8648585432a596c7e4209c227bb50aab99914df123c9941f9b82f89b95e6abb5044053f0b5ecb78e63a19994cf45c61028d48f139b93e661b9f86a371f8a90c23ccb6433307f129814678e1bab3d6d))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x21000500200000000000000000000000000000, 0x58400a80000000000000000000000000000000) :=
  (br 151
sh_0_r
(br 146
sh_0_br
sh_0_bb))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, true), (127, false), (117, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x21000500200000000000000000000000000000, 0x58400a80000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2.result
