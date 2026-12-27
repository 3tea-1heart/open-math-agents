import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3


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
private theorem sh_0_rr : ClosedState 279 (0x40021000500000002000000000000000000000000, 0x2158400a84200000000000000000000000000000) :=
  (br 151
(br 119
(br 99
(k 6 9 0x4337958cc079944b30a121f90e95ca71bba89a37291d828714d31ee9ed4a8d751c46e5259014303edba7b47ba34023729004f6ea3b1d55f5c18c1b0a0b0317)
(br 93
(k 7 16 0xde4e4d2c8843f11fa3b46aa8a3650495c09019485d441750824e4b213c484ac051fb0414de392896442560309f62e09c14425901b8a86e403dcac097110b0859512a85d42710710a3f2aa34042e5737)
(k 8 15 0x11e66f428e5420512e2c4a23544e2075884351850e86f33a834c1512181d62630101603291c848a21c8081f5c1c4fead5b945828290282fb5890c25d2a2144e2523a81f32945a341f602591d80537835b2523b5510caabf70ba58c2f9656058ad6222d06370b5888345588ecac2556acc0f343d52340b1946e3fd58e290c01468747657451d4765785d70ac912b20809aaa2552b89d147e0a0bdc0f3196ad573b09d06d5290900b0f980ac8162e076cc0ff308560aad0044e1f3034d)))
(br 133
(k 8 17 0x929622415e81ea9103f6612592554b2718514dac7e0afa42e5119834de5e2b28a1c92323f5f0ac51668c8fc92fe01c265e17b590818111593ca6510cc0652aa2fa34643a17845fc0422c1603159d8642b29552f40f3228be4079ae95cc25102ca55494158c9440f35f03b11518cbf8ba14a84325603038448415908049e13949f8481ff36d549e3a85c76ae5f13e613c5c52aa65a3d5d0e192f8982e192f822fe0498c2fb47abc28282b695f834de63278d2bd139162225590480a1122c23061594c264f07d58d0e3201fa9ebd34ca62233175b)
(br 121
(k 8 20 0x9124a607a85f545e6032881403e53465289594c066d80d247b178501e651439f83f02a6a6c17865840a560798060549003aa171f80d4dd43095e6801318c81e2393d84a490192cde120d0b98cce321eb5cde4b049bc288415a6c7232211be2872091da2826c1f3090b98cd70a32b645894de172d824fc08a1c5e030f996c72b200a619b1b95e6a1892379254c019a43f3084065ec2050dfe6e9a3d41)
(br 113
(k 8 16 0x16426b1029ac1fa493424077a6304cbc9e0645960a842407a81b08d65e15ac4c6a11282cd89a0fcc0c4b2480c24590cad89e2f56eb803171d828962233894b66e51d52593c76190656c1a357842e3b0c81b5c0798499f04131398c760312815ae0c848fcb2ea8610c645e5f0b86d8c85c56374f5b0ea8d178c8dc222bc432374f0900d0b81fa2736d616cad1bae5335d3255270702e070c8dd6c251f97c379af49e5b0bcc7e6e07090dc15ae0341)
(br 125
(k 8 21 0x4a79bc1c66432f11a0e432b4580e8d2089b074f171852e850099c0116c1203278bebba7101439842fa9c65cbc2e67c101263852140263d533856033792cba262ec3e67143aca18694281863134282ba81fbac4a6ad4d248c26e8e4d30a591bc4cea5e054119075614381d4421cda3d460a45ad85c028ba09f80789c20fda140f3012f439ecce0345cf6670962b288487cd0c03e452ce1ae445c760e508131903cc2e5e1d83a0aa9220701fa01fa293a8081e44bc15ac51a0210754de45148fc240a5b4ca686e8ef040d328fc864d4129dd51a02074f37)
(br 141
(k 3 3 0xf6ea7e2f)
(k 8 19 0x827e570e8ec3a812d28251024765694c67614116c1d5494358ca64159355cc68d25008fc1424ed24d572a839d71d872552784b38359c4933e391f824b78203221151876190bafc9e63064aa3fd3aba40f1178ec149e167829a4f3a8098f54de4b12c9a6f278aa318c93c1e61fd8fc2417b068c12a8cd7821107ccc20212804e75cb6862db5c12330698c2e430d2b6653880d5b6b8253cd63b9113cc2691d8dd5b21844761f1025bcac1da3c3e209599ac5b6fbd02f962f792cde33412754f1c4bc766b91270716c02554c814ae2aa8cae052f0bf746ba80a4e07e85cb77a2d85ccabd3a8153c3149c8602155149e0ef14341fda18fc243f198bc14b6ad4d4137)))))))
(br 155
(br 172
(k 7 17 0x19210f844be2f0b8e65b379594d7a00d4d661faa846ebb0eaf4ef5a175c45ff62809ccba852f0685cdeb3051011305cde1a0191506524e36ce252108684f4217bd0dcba20f1406529a3159562632294cde354422605e21fd22e283e20a04d45ccac011b85cde0098cde567729bfc98020f268a24503c4cac4c8eea20f2790cd80f77f2d8027f37c7)
(br 181
(br 140
(k 7 12 0xaa17428aa7731b54020f2b00ce6d5ad270bf5221c95522425e2fc420f2b017511d8e443ae4e9e1423997e298427c96c0fd079461c7105219b0a40780b651b2209eeb60f2b35cb6054f372640fd7f)
(br 119
(k 8 16 0x1ae774297ec631594a5d758b84c1055f965ec1f89ccee1a05fe7bd71b8a138bd8285d0795bbb740bfd444e0d4fb9948ae565313a4416396505e7f76a8445c7608a566f8d669c476dd732a8d52b2c845dc2b1ec44e63b051d05127c94af611655f965620f07c534f14a8a07d87cc60f18efcac226f07b83a4507964e151045ecde5e39b74f6bf2c845c4111f8e29e0f149b8082882884ee56537f)
(k 7 15 0x28fc3ebe170ac3e6f0bb64e6674bde8bd1677e7327999e6ce14fbd9095c1393c051e6e1781a992e83c1f25e2d99a1cd6421994c9e00f92b1542cbd435abe7f1957e6f316b4dd7a0e3a8ea0f919b141e510181f30514cb300c04f62902e2939ad9541cea5e610a33601055f0525e4f028c513dcbc2f33013791)))
(k 8 18 0xe6870cc5e7335a1c8451145d58eb3056680e294d8ac07cc222b14e442e7e195182af856292c85c28cd8ac852e7303de82fd4471008eeb9b2e63f2a80f8a681ddc0a25c1994de8a8fd379345fdc51ecbc1f10baf63e4b93d220e3f0315febddf29598a1c100e8c0387d82a23f1db2853194e60366056f8ed7c342fc93cba17d8a20be2aa1f38874a259298082917a87ddc7b0e9432e0a0080e015173c52b9331d461221e452b0698c7e02148e414e098c7e02733583a3cdc288c8dcf61701e32992c8dd0f8e00534c60dc04225653937f)))
(br 143
(br 166
(br 121
(k 7 14 0x5e0fd4a2b10a8079a280daa1e63491b8a2436a83cc607ea1e376298d24ba31bba581c494281e8a433187ee36f1451496630193d449289147f0a01c64b273de124deb6207d476d7354ee831931ae8bf4531ac4bad5248a95886318652c0e018543b8da2832c6b11448a86561c864c645007a61507ac4c63601b14c60f598641c0362a1a4892515898a3f433d9b)
(br 115
(k 6 12 0x6c9ebd2350b628663d53743ea766713c4f4107c6c6427c71f8412709cdeb34d5e8a8099a330182ae69d6cc9e05f21f50327070e2469d99c2a0ae38080f35525)
(k 8 21 0x23a2072b269649602f07ce8d0c9e0ad364d3193c5fe39010ac066f9733c28976ae386c1f317ac9364d151907b1b07cc8ab3288881fe8ddf17f42f937d2c5e9a1446c865617838f9a207934042ebd9a47207808d82fb5104e4905688e2871f038009ef450e691b104143e1f51cba88601de89564fc3a01c561b03fbd13741c82c521b4836410fb153cbd4d3b00c319275744821b27c079ae93c563ec5038c9455403a060f415e8d85faad088b3ad03d620b0020f703f78340c9c0597717b347d8a0f88d83dcc2112a8952c178958a5541a58453431805bcee4302e0c966397c963f078574405efdebf0fab84b2431171d0615032b93)))
(br 169
(k 7 12 0x3193c1e360da0874ced717a8721d540ceed71f0b6d7436381e3f2a96c3e0210c320a552498e43568184f35b9b5f03301415680dae11269b89263588ba03318b68b0a03075143249c71f86f31e58a236826b80d0cac33819241e2e96c174507e38c505339dc068736537f)
(br 178
(k 8 18 0x298a63a49a4da2690bf4ba25776ba5af46e03039ae435324868012894f440a6598cea5901f6cb053b94c4f99d22a27ac974272a8381c9875bd658947b18c07440f890c0cfc27c8552e9443ea5927bb80fc23f883f7d71f2b0769f166fcc6ee00f8307f41f1690e90c4b3390cba6531bb8d25152874760a3607854cb3f0394486590101f1933aeb95800c99ad443a393190d4c6efe01d8a06050ea3ab3e4c627035e8447505129f874ee18adf07c50eee36056ee363a08a511b219dcad660afe17ecd6b31f9b)
(k 8 17 0x93014b6561f96d8c69190e801ae875de56fe159a60387b14868f1f81814341b268348d9140cac4a0507c1e63411be03128682f3d83d4c6391b0326a080f02e8974cabdbf0bc4bf45078195c98268dbd9240301029044ab61900c920281789140e072606c0c7c511349e03318db043fe838056c5b192b5f09a4519d3c051b5980d04926e41835aa0e40d04ee631b8635b018c6030ec141d33879bc6c6aad9d2061945e060fd4687544215d207064903ac4996531808ca03229775cac01927447229e5c5f26a6fe004324f248d832174720607a8bfa491b772690a696d814ba0fc7139043f362a55))))
(br 135
(br 169
(k 7 10 0x87248145b732a8aa17fd6daf4200c5ee676b8b8396e809b9ae5b279b955620286cacb60203cc6e12194ac222ea480c2f368627801494d8283f2b829aea3212b16dae07ca8c5c556f09e025b3741)
(br 166
(br 115
(k 6 11 0x6e9ccea3a8ed825fa3cd669551dae6b60e0509aaa5b2509e4d3b374d6611f0fdba9a4664d3b0798aae6152d80876570ce4cc15b29)
(k 8 17 0x126a31a3df7e43029de0b31ac486922fcc8221268510fa4dbcbb5a01c3667769ad04529633344e655218551b59b7a48862e81fd96f21816fc5510814869257420e8d67521ab804b6550563a5d2d81c2af09740fd158a492262a0f96c0a2da49adccb25e01dbc8605562020a8ec74bd0a1f5885486a259933842a7521ab8fcb61d944b282490ce3b58e8a4c86150978a824217c424e2a090ce60ae215ee155134964760515fa3a012d9cc3b0aaa8663e3983a552d8b6e7a2432b37c26148549b8ad52ac98a21ad74a2aa750725))
(br 178
(k 8 17 0x3a8c98fc725526c521d690c6e2a70883b321d309654e75089783aa730845c44b26039a2a70a81d449a53551d4524f370104ba2076693486274db5825d12183a0fc85c009285f449a32a1aa82b9b0a834c6290b9f8dc142fdcac1a11148740099a01756570ba401150b82a650d1943d9786d44c50eb7404a64c25009beb86519c5529934753629d94501c1a01e2d6cd5186c7c1d146564a0193511c46e99338a21fe808995538cd8a65901a0cd61a866373)
(br 172
(br 161
(k 7 13 0xd739b089e32b985c9f91f9aa4fddf4f0d85dda6337b5ce609d941e176903d680a992799c36348a4045b73135cc26290681f2692d8084e0e67c53703733879cd15aec502fbdb2b83ec5aa09daa0a28b983457d76515d8cac154ae2f304c1f20a0099754de2a85ee2889e3a1bdb1f83d6c5b7349)
(k 8 17 0x194ac06b32985c095942e263983ab647d959ad1e29ad0938a6f12494ba1700d4ca2030bc554ae211ec3a015b078fcac10814ae562713e4ad508a980d8c21028440041f667252ba487e061a379cca744293287431594de63b308a2292f13cdc298998c52e2250120db65d1b80262ba42e2f12fe53e262927c341fae0084e6f6c934bc1313d09c470959c4946ee72604c3ee60f0296caa13c52077332815ae0f2f0de4913b98042b056bd080ad717052028f078e4dc6c014ac2e2f1b2689d66219b))
(br 181
(k 8 16 0x10335c061a2a95d241e018294b0280c34552b8a5240300452734971c535d8a0f5f92c0a490732d9545f2660f25924bce2ba2d88303e51e96030d0bce257496f086b16b8a6b45511fe1d2a95c520a2fc8a43589764cafae0e886511f2a815cd942c8ecea57108a52421945ccf6cae165292cc995c42550296c43492fd53440e7569a99585f756994290820d51932beb857a9c5ec52db0881d6c1fe9c45241054d8b95a43298671d29954e2e61ff45e02052d8aa570bf52405d44a6aad71095ceac210ca2e68f2d839281a03f44a5514b98c12192a3453ae1cc1a4347a7844aa255b08332852a96c14124ce17c8ff44a33750346f3529853c525b0137)
(k 6 12 0x39a4c2fce293cde2f078e95b5180c732798065b1d0fcb605012b128bd06497310814ae031f868aec65d))))))
(br 115
(br 167
(k 7 17 0x31c36a32d8ae27411f81f50681e6112d8fc27488ac87ae63878a4040849da42b0184e17b87d4bc27110bcc6308bf44e360e4696caa0e1b0285f7016b95e44292b90c9c56994bc36290a404c6572b0125b2195acc4e222603f7194c9ccaa0d1f9589c3f4c8221b1c9875c1e02630b07e1e630bfe5b7684c36522ba09e805012a8843f049040906b1c824e91692507e0d014d)
(br 179
(k 8 15 0xd3098095c3e6033f8c27f09e39da699347a63011b1484189c8346518872cae5615caa829a13452ce14809d469071a5fc6c0a404ecb62103a7e2a442bdc562a4889935320d9cc42714c82ad60dd19496c3901f66b4f30a871c860ac5426820fd0e42746113a8086b10d322f3428546402110dbf809195281e2553a804058a55a560317e0b599955a0f9910d89803320e5e6380fb17fe4d713086cc70d88827b81f7828514a64c6760781a9a29a3012d9962f0084403ecec5789d4c28f0bd45fba991b2dbf8752090a993a9c49cb6d200954b69a4a0a87)
(br 171
(k 8 15 0x1307ec10f980822192a842278e4c8d8ce5b2566f79cc1a039fcd757bf0081b7f148948dd71f87602ca5686c720e6712804765715410864e83208a5c71f81d9a21cb2680e4d668e6cb292b8dd1e28be2138a65460e514860f064aa12c1070e6c2a52bbf904390e68c2261011cc639041fa020195a0fa8a8526f13075b2f0137e130e4093b608fc63a3308bc2f50118400b0b357c82fe5b3058e7113504b64a0a094140f0bd47e2905e20f5f914c603e0c0f514ba40d8a2a4693c1ea31489808c1468095f5c038948d011da280200858356286e60fecae2922a440f894ae1b2a8c6275a7f6f0d515018321802e613262a96d062f87)
(k 6 9 0x91fa444e2617c89d3d04520f24412294d0109a1502bb46c5e1484c45fc112659a114f07))))
(br 119
(br 187
(br 80
(k 7 14 0x2a2e870255dba0138427c84d772b29808f86ff158fd4e0a049040a87158f627c808c31aa20265cf61371522023995a65078a8e66f131d04f5c74c627985ea7b2100fd0139a1c7c0fe5edbaa54cc281320a8b6d640e5e01fb1382a94855110bd80b2e590de655d8f94e7b2198d0a09b2b741ee610103a7852288298e158a848ec0e5923403ecad620a028511)
(br 87
(k 8 16 0x23e5d052178914de1fd13c6cbf6992f955142f12b315069f5f8e436820d650a43c54139598cba390ac1a631c8a802e11f00332b21603c562a10534c6332589cbe871f0e4ab0a590929c1f1ccca3314a9cb84f2b1b1044f7438aa39568057e44092b4aadb07ca7c058a595149c1583dae1d17149cc2997ec8205d846c430605a44342f8a7d0d2c37f8ad5ad127b7898e1510898d0a55009222724452734f90d2cde2615764ea51155ecb21f507)
(br 164
(k 6 11 0x2125964de262284d04162a8aa2ebd8995ca41b28bf8c203c46c2259468e845ae5313613d9641b134105946228caf6265221045ae0e04c2a112c8dbf80788d844b23a0f7)
(k 8 17 0x25dc263e631b03ea01f61f6dab594a42913319384f223a9cc2a43138a54c28c3f054c99e2ca522184a684da343a34961b154b21b8303659529cd0b46bb07d91a853ab644f7b438f83e1b03ec745f8a9d4b24357108e6291b235440fd832e80fd07d87d0a2103f25d04944dd7310a7836aec20d80490ceeaa9e4187cca771b7b145fcae03c51a3a3f910a090d8060c5104b5c020fb5883aae2228c04572194cbe6f269058e8a075515402a22997ca23f2e3a97ce607289643e2ab78829a214f1544510ab8bec60103f2b13a8841f622009d4baef17c9f63bf842a1f8b22615048bd40fb17cca3e575104c1f2bb29bc86ef04a28bf0a76466a2430498dcc82360f72b))))
(br 167
(k 6 13 0x4a732b9740aad689797cba03e0cbe561b095985c5531975a607c521e5c3980714bcbe566ba980277628d858449111fe432b0025ea70885677208de98981f9583fe9fc54d)
(br 171
(br 181
(br 173
(k 7 14 0x14896a2148962e535f87f2aa298098c5715e1d5a6aafc1f21743afcc6572fd9fd2c292e9957edf2e0a26f3439fc42966f0f9872e90092c32afe5c02de22608cabf6f4f0ba4b3796544c60f83c6577ba294250bab749e29731b)
(k 8 15 0xf9153192c8a1cf4c8a398a863736baeafcc7e90b01f23fb12c054539885961492cbf54a60d81ce29e8d1d874225307c83889c020f9511f807b84404c28a25051a6bec50845e2bf03ea2f65844fe8bae13c368a4c894fe875173651441e2fa1c423b07b89754140131885cc12628a15fd5589775c07f44ebe25ad25a187f1fc5e60f07c90d0e1b2f82f121aff5c5cb15f85212db05563ae2c42f7455f98c86e61c43a515f9babfd7010c24f5173656f))
(br 166
(k 6 11 0xe6751b279445f07b8c24f71128860fcaa456f1ff83c5d830381f32e555fa582888efafe885e115f83fa07d90f8815065f7f0ee9f90590cb11cd0d7e1fd02c7fe63817de434bc5)
(k 8 19 0x7c8d9432eb995c222f828011b35ce69e5309a513a83e4a61368cb12897594ea0f90fda844a28a95c4147110e525917a8ca3eee2297e5fa191594bf2294eb8d9652e8a4450ffc964d439741aa206a1b9e28440a77d8a7e00ac896633b974be1107b8945efe088a25307c87f06a8b98636fa5845dc7f13c5e6112f82e885a1469b28bf066300fa24d06ca20eafc769b8a0f07c82795c279707c87ebf22a68521381f2a2572e8de28fedb00b2c0fb07e8a1cbe0a09d621789150f8a5d2b83f5c1d13514069fcbb7e149ff648a4d517315)))
(k 7 11 0x5854bc4a4304c7527ab4ad150b07c8823f83e44a0a07229483e1a11034556241017ea59782e0b1113d7095142ab10998d5a5e2081d3c9a43730955a07d4bf67f4b07ddba0fe8449ead1377))))
(br 103
(br 171
(br 125
(k 7 12 0xec5e991b07ea49b177974c61204d42921e4c805469b433985e113aa14527f5119410b84452d13f9ec1789a847aea4cb98e484993889ec100bd90c2e10c163d70cd85dd417391d42e227e0cd08a883c4c7b364f06c51178cd36c107b84472437b5b)
(k 8 22 0x255b1d8d207d9442181eea54f14d1a287ea0db8d24a651194bdecc25b1290554711a436bb973350a43a31d849c131874aa4aae519ec22422b53430e3a968c39414384e6c7a0442c7ab16d84c2a00844ae75129840969d1438453d8596c991d994f62a22848f65b3f01107beaa0c5e632b9dc4c6c0095d82512d8fd0a2d9cca2320f907e6d10da4807d8921fa95c3f617a8d802194d22b0817985ea630ed5c6c30a946c029a0f703e6971ca650b0e4f707285cb1780c3b3d8e5d29a1b417f))
(k 5 9 0xc22410bc24898c8067f36530b2685d7d2e9762a15a426208198492098bc2e0b1bd1))
(k 6 11 0xb61669149458e3d26aa9c49b6bb1c4e3f14d98ac242b03d4a6b3138980b0ba6c1ee7abe570273604e6dd41dc64e26950cd81fa0e3d21))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_rb : ClosedState 279 (0x40021000500000000000000000000000000000000, 0x2158400a84200002000000000000000000000000) :=
  (br 87
(br 151
(br 133
(k 8 13 0x2143a0c9293c852c81a2b138444c8a138482802092f4a2d6a704cd6eb03852ce074b2284a649409ca6659614b0864d60aaa59d93882466a33580971519ac1a33550ccd6190543b98159d838c4378aca29e32055f0c4a3189bc2c312b0481daf8193e51378583b3100a14e6252b10a56a3091903b2b5f3090415fc7f288131904d4417112f98894290a40e4308b38ccbe122842617315e845ac0d0e97c83188ca4e094c8cc83139597c659ee63097c1265984227b3597c4d4e070521)
(br 161
(k 8 20 0xb205288242e4aae5b094750a6b2a814f6432da297a26b115a6329ad9acca051716c0feb6c2665030d0643fdb5cae961fd8482bd890c264a67565d85ff0cb8d76335b08a3a5b5deb832126b04d068e93ea3ae1705c4e620ead813492682826f4840993c9a51593a8c204e79ec75076f3749a0d17182691a40546614f25a5c641d83aa83213c4c12179a840ffa703814857c098ea148f269c804ae60a3c1405138cc2783934642e1d5b0696257768762fb4e7c3413270b988358c95d9c2683464e43fb27872195f15ccc24dc17e83fe370212d98a58dc0aab2440c34db194bfaa5b006be6f2c989666501bb645240c964349206e036aa68c46403515f097f)
(br 189
(br 121
(k 7 12 0x3145a3c6b248090c0624848c464cd43a3cdc495b00cb10af3475452c0b479d64542a896f6c3ac289f22c80c8a021d4628b4b016df9589590aeb2ed081eeeb4298705245907c49aef24818c83f321414ce0c4154e5b3580a1cdd7c4d2b9ec1d2895c0f5d5061c128a359a321d7365)
(k 8 17 0x2c9d4524dbf0bac45607e9bc0259942b3159bf3cf69e569624f00d9916ad0bb78387351189ae5c5f980f9a7b059c21f04b74203358099b2e323d93c5116c7267a10e4e267970735aa9b20906fdd537824e6b60123fb2735b4804cb9ac64decf5d0ac4e732e4c22602b2a782b4260e072e6b37a9806092cabd5996571899424899341a6504a785f88ec961933cfaf816093996c0f52788a3983af81f6656f16c0a390085f23984d3c9c3050a27aa7ad92d96991ca1c179b059caa27f55326f18914b6091c8e85bc1016b37))
(br 182
(br 121
(k 6 12 0x3988422450026731492bfd92142464668ca8964cd5b4b1da64c6013385e60c764020959428c96c00a145f54c99db23287375f004a27b65)
(br 115
(k 6 13 0x15e626516c724d6f0554da12484c0e6f5f2872c765b39a1c02ea5560815ac313784c8a60815ac9c269d54a72732d8452707029090a3177924565b1081c190589c4cca054f)
(k 8 15 0x3315837e7a781d2eb2730b8b2508ad3c0a321cdaa652fecb04d50cc7212ba691380ea60684e07592144f5069a4a6320692cde45170cdcd6eac6f03e74ea135a5c264f14c9eab13f040f889e26eb4c839357d54b12c8242e7335472310e544d24d5532de81da8b3ca64f26d39ec9a07f9c9cc4a07e844b64f28dd8512d9eef4be0a35cb74e73358aa7306b5c4e0a02576d7193d9acb62f30ca3b7182a1d4e7352aae87045f0954ea5339ec4c7b51a94ce73a17501c8666c4cbe535b04b5c0a310721)))
(k 8 16 0x7b5b07f4665102af49b2f99ce65e94c96262895d46670c9ce843177c090809393993cb626828b6026e278a10992d672e25278cb292e94dbc04e09ec2e0139e08e50ad90e424640199a2d6f4eac049c8028b56a84530b836cc295694c0d09ab42f42de0f8adaf85b07eb2c5b47a797c5fad370ccbe1985d6c1602eaf5c4b17c3ea1213cbe392ecd94c0c0a3135c62090ca9f5883ff82097303419479c8cd6c0a02e2b5b4f4c8157f4c841c4e7f)))))
(br 163
(br 141
(k 8 16 0x6c8dacc4c66a5058946207d8899c327321ca5146e5762513d434a8a3c1706440f18a279818992798263a0a875116c64ce0296cca6b0588e38d2a1288c239cc99ee0a1151b64723616c64224ca3c1431c069226620e42cd03c26b30df292c50c21102899943199349449a006d212054c99cb61e363bc933221d640f30aabc3c5f81c3292d907f44c73659130419650991b324d014025b1087e3bf826b1078060f71b2bbd8ab32cd241332924cc4b892457f1d0cc1eb65d81f5072119c1233223f8d67343a34840e5754a011300d4a1e335b0b6ba9919c7ab)
(br 121
(br 188
(k 6 15 0xc944192893483269446d2606658644a750fb04650e930e87c4a1e453d944c28f010840b0095c361d0f3d9147551478282b249bca64506c3f1b7e0773326875173)
(br 181
(k 7 17 0x4b188482d62e916263638482dbc1b12f442f903d4a6ab63868709ce4c2236111d8dc2f70da143f265607a94cb6ab8334e443101e43c19beaf1d5e5fc8b580c8deaf1c5f85eea637936895e39945c20f51b3455e63460bf596109895e17ea8c0bdd7ed50483f4d064507a8d86e1096c1f578e2fd74c6459149)
(br 174
(k 8 18 0x154787fe8b0d9145d17bb1cb322a47bc8f0060f92981ea229443ff779762d1f06560baab2ca2a3e0c1e603cc2ab32e92607a8b2166aa454d665defbf1358e2f522a1c4a5110f79142f70ae381c24c76981916b6264aca2250549804038f3588f0bdd8e150991af14c04967bcba6a83cc8a159100c8a57a697f2236056ac3ff6d94d224501f2064d065771d24ed00fae050196c6cc10483fe0c8846e012d81e3a4da2b30d)
(k 8 17 0x2a8a0560836b60ff82d1e00c079e0df8e90302a28e142c986c4f30cb44d60ec8a88b31ec700c9886c03de0557df805bf188045437989a45d58c5a14acc75186a3c3fb32092683a37428444a5b35c4a3691590e804b6cb0cc588b2b86d19aca68f18ee939df98c5d5898cac931642e81b15b78e3769df869151f32034190d98e1a2b2e9370432c2cc6211d7bbf1663c2ffabdd25345674b))))
(br 133
(k 7 10 0x1cc53131880526263747998541e00d4c3601d2c9616372b9744d1e621a088420e1d0ae961331129cc229451e536f0107958566f128bf5d0dc075d0d2bb39b25897417060ae7f74b0d488990e054223a6e014580e012b8764c3c03a59068f913309)
(br 143
(k 6 15 0x31c068ac66e1028dab8c47412632aa14ca010c237e87dc0ff246840e7205a94440e994029a3e15e9a03188e81d234e195345691250623a2ecbb97390743c244a37265b)
(br 119
(k 8 14 0x3995a316d8e4546bb6c7402f6d742894033222804e4ac01398558c450bc5622ec18bfd718804188ad237e17bf49742c4d350aa103fc6e0103cc0b2e89410ecd59598c065d128da444c2a12c2f9228c451e6f7e38c60f3244c62a7212054740aaad237eb31467159e6f782a1582c760c2427981d720603cd66021e048732117b863cb84804c65309c1998dd2ec72852aa94a32e120115f21d04806fc53c1b2d4207c8530bf49a0fbf3da0ecc0939908a707cc8e44a37466f0d0309584d4415bf2fc34c6337307817db74f61f03ece5c0f95834a6de630165)
(k 8 18 0x59e681e6e90a994de6306a8c56450f96c09b5884578e0c2690ae9891130f2441a079b755d324d6b0ac14154698849af15ea3113d71b0c5220ffade5b1f0132231089087573235a41ed71b070311331a9e440e2b0129ce6e10a81f60e894f613ec7cb6536f32e84af378beaeb4c99c6f0e4b6a707c8ef646719a65c4ca2dc7cb81d92424ca0cb99ecb6269921084ae6f14c1e5d2b80c4c0bc4072e1281c84ae6f2b2ccde6b2bb1807215984c7b128ddac92572cc54de1322199bcb62296c1e023996c5f88843c3403d6cab2ea30260e87211b9584211fa16153912cafd503cc8a91131222507c40e421e3309c7ab))))))
(br 181
(br 115
(br 110
(k 7 15 0xd6a70e4320f148cd7a45416b90c2ce441e63303c66cb2930a95d41f309af1c31c9c62bd751d47cabb29e3889c4402008962137a85d4e6be057743207e9d41f85529c892a719a872c1c5e89c0a0f41488cb073081e29e13dc01ee81e2a54f088b8cc3f101c2252d709c56004c29f220f948cf1c74558281fa0717c6175659ac0449877f)
(br 96
(k 8 16 0x73bacb0540f30eccfa79e2fb2cd6934f1fd266bd724ca44149b440633a9527ba6bcc8789c82295e93c7c0fb39a65260ea0fd1f2a93d96931af96551483c0ff499d41f6e20f9bd32a12481f67f872acd106879969ed73aee94ea103ee8c310bfd4f07b5c523ad78253816721f159fce6075bacb6707ec0a73cf09fe6e9c815d41ad0ebd1f674997cc29e1149f227fb04a4578ab1cd53f83cc861e2f5)
(br 121
(k 6 13 0x2f33090c25d66b0ecd617ab5d263a3a839cd0a01f62165e09d42f59149244be56659882a1c074683d26223085ea3a8a5cdae051049205311b)
(br 91
(k 7 15 0xb309f63a8c86f0447eb75262908b2c670fa44eacb192f82ad5392a8481abf056fdaaadaf5284914ca430d8e2a56ee084ebfae19d4a1f885432ab398515413b3a85b2551493d9699428cb743a9d93c6dcc9306476620f8c5424f0fb97d320d97dcdae858d)
(k 8 17 0x1b6283619315e87c0343ff228483ce49ea55ed583265334c827fb5d0a32498887633b58db3ca40a438360305ec9853d83ba936595e22639c822e88e49cde4124b1ccb4f0fb8495e8ab1c522f507fb1db6d3eaf5680e44222fcc6450bc55a07a81f55fea842eb6d81c8847c95c1e07dc89231a294c8d84525accb5e86d8e32cd69957638a7048a17a93cdd659ac2f50f0505ff166db07ea4455d2c70be9a34bf31ac41a2442f1c146cf8120d3a42e36d10b4f13eed5498241aae62158c46626466db6719c1f951b1e346bc102a946c0913e42130b1e34e2c193d71d)))))
(br 133
(br 159
(k 7 15 0xc541accba0685c17069771cfe4113f7e8562974fe41d317cfe3f83dc83c60607c8b39303e4fe2110c82060e0a2065303e42d1a5705e2270cc18162e4fa1acc440b01f103e4aa190ffc0f935b15fc0e195d0b0bf4a6570d419052cbf19a0c0181c027fd3432581fc225de9d3430b2b)
(k 8 17 0x613790d44422bcd0607a9bc2402c513c4143a7c175f078349c7f10c881a414b3781856c51280d009950a91510f874420636506a24f10b9a9861211846cfe0f6511b29b35fc3e0d9cc857c14971387659d95085732290689dcc035a4b0690c410900a887c272c8450a9903930d81407e87607e92c1a110965d418adcd2611d9515501a031590c24ca0e894820aae00dc22b0bd416290902965068e9d4f625208290de8065530b4cae019085cb301f3222b02e564ee30616527b8d832be01a0828128701904bf26666b))
(br 121
(br 119
(k 6 12 0x1ae6c29636014881c42058544b1d1842202730a21143804bf2e91035300c0ecb579bc2a07da883a221bd906d040201af988421b329bcbf607c8940e0bf40e421f29a17641f5f2b)
(k 8 17 0x17e43709ec37b838f621c7309d408b083d06e31b30452912184f91491406cad70320f739994926683e42c83535f0ec02596e9ecdd0087d6c611ad64ca0132e94a661d921dac4ab699108149f0166f32ec9bb326f70bcd4e338e02fb9db981c023e29c24de5701804d60f190fea6b019cd6c07b82a18a6030641f20fd41605879740a5701a482492c2e53192d9bdc42876b01402cb2215d959a3a5981fae36594c3e5783f50380d2cdee05014b23b00b7e922f305fade83562d80432d44ae5d4916e1db2598429253079119a5fa1092115f2b82a8c6c9f3645de90b8583fe113540c108642d2c05a4d9966de864c80d665307c36a50194c0a21074131))
(br 119
(br 91
(k 8 16 0x9f5f8e4517304a141f31008c1a712972bd652f97cca739a7cca0318805bc332583e5127eb89e620a53c66060103ee3112cde06a52f9a08e1528c54c4f72941480d4a5f163a8894b2734f07d829639957ec7d946eb87f5007b2c18d731d18a145e87e2e1218275d0a31392a80407d9974a734c87476a32e15a9c3a550885f25a88443bae09c968262519449e5973a10e45f9ec74033d835c273ae57a7844c75521)
(k 8 15 0x9394384556b939cb9659e0880c6f0be29bdd2c70185ccbb204a36ff5c469654d665708988d9149bc67561982c8a27b90b3b2334f81b98e8330663a57cb9866120fba16ac1b11250e404139bc0c36ad18e16c12cd832e121fa85928818cd040b29cece2e606c2b5f51399483b07dc0f143bd86f145cc2f107b5c12160bd420eb9cced9a17abd911ea1b32904cc01e3abae10849c8e82b6b94d0a0fbec8cc8207f928a7413865c3da14e60f9cb9042fd5f011f))
(br 135
(k 8 16 0x18671f7319c4a65829081f60049406593a93d36d76ae082d66653a8aff1559c66e605dbc0c7c044062b56cb87f5664913828d718e082c09033284f708924060aa721430e8d71d708e430b74227521052c8096696cebb229338f80aaa363344b5aa30d8149e04b5bb2d519ad88d7304a14021ccde0fd0081e2dd50a5d5a3a07efb209eb53ed5cd5089eeb7566a99436128250aa10081545541c18b847218a490a14025501b212aa4849bf0bd5829bc6f01739af56ad8cc25550741)
(br 123
(br 161
(k 7 16 0x3a4f9a95bab6013975b2c675516c06a77e35d5e3a1ece5d6065517198914b1912c2fd3280dbc0fd55adee31bc0d4b71818d54b069ac0d0352c9e85035309ccc7c1da989466490cc5faa10fb8cbe1905)
(br 91
(k 8 14 0x5394d9a1f578cf4c05fa4bc748ab6fc27818045b07e83e49dc600d2c1fd7182f889f7b223f4aa6f307c95a2f7538afc72181757b14560f91987f49ee0bcdc6a7659738c96493d93e849709ee395b04b841fd719f217b81f2494b04fb07c81acd3e1a430f6d903f41f26665244114b619d307c8bf5245e609c9ee6e107caa195ba721037eb056c76eb2acba842f896d8255215f1660f9568029f56818ac25490321f73008e4f6ca5f6f)
(k 8 19 0x712b8e81249254d8044f5f66996dd0bd4aa732c8065d5e7b4cb8a84ca493597c145b6b80c9215d9e0f2527909669f3281a3f50242c2ceb96c9ee6718b6e66f0fecac9b379642e0903085667313998f8aa7b65a6c158cf8c2fd2b915672e1285fab36b1382a18255b1d802254cb2cb649378c85b252790827de09adb2128848ad9d713630b7cb832e32f92c0fd1494dac1757938840c3305848024f108956c1c59cd6a3011d965b25b731f0562a96e5c3fa5c84a2fd6b05c7)))
(k 8 18 0x5b75ad01fa0f721ac6273b90a50ead9940eec834ce9922b7476e7721325bbfb92e524bf598341f2620e48a0c2f30bf4c23a81ee463dca0cc4735f8c58ad52b0ac6c150e425989c366bacd5a5331aeab41653210f89c3201209221ec52b6990c8d89c4c8da840e29036160360bd90958292c9b06c7c008f888b630484ad8e00611511ca6484b73601138294c210c85d04c4109ec1f703c04152e1f02256acd6c3f2e0883ec553990a841ee57c4a57)))))))
(br 166
(br 167
(br 115
(k 7 12 0x2cd7a4110e88438a08814b69348b74b78ab31d0088600e28df60f1387f6834217d1e43270d84e823e03eb308e98087f65d1496e14189cc52a51dd9882060ee89a2361bfe71c882f71d97cce2fd210343fb31a0882d11d9387d468872be14a963ecc2f707d7a5541cd07)
(k 8 17 0x4f50e60798a473369712904858a8b11e6ab3992c8207c41bbd45a6d5603908862fe85f283c63e104e60555c1058c8b23a293983d5884ea315e8138cb14b20f30fece6570146221139cc1cea411f25c971883c9d9916054d873288faf58a57498daac052fa4527660c40a394983886931f21014364348a2d8a934103014820700a2b128fb98a219211cd42914f80c3fb1ec4a055d01ce68502a88a5540fde84a0a855704e56070ad7c4a4193d1))
(br 104
(k 7 12 0xa0f90854ba061b5f2a988038195566bf1657006822b04a0978d2406822b0af1c14079745496c70c85f491581e20a0f5609c0b0762936cc56c7097a70ac1c554a072607e6cd156393418b171c560303c564d498a8089315124062b0ae38e86c49abcc456338ed4b9a490737)
(br 125
(k 8 16 0x4891410c65fc73210f8f659288df190a4f0313842bfab4643e21d100241050420a0d92c7c1f41031240601a1e442bc0c590a86524220a36417f0fea2670c8a2024f2a90744c566493b22974162e83c16b2dd5d836920f00cac2afeb321456055de88c836116881f30182cad663e09c6cb2075b065540b4d8b0ac27038ac520f9809641590745661fc7c272783a140d443f81aec6c23d544524d0daac98078f884aa192e81819031597416ac0223fdea80c2a857f192ab3c60bf80c4eb3052a10795acf443fe864aa61410bd52601aac9a2b1f0103115934540f31490c051a8508ad8b6010737)
(br 174
(k 8 15 0x1aa1547bf8ef25ac507da71d682cbf418040faa01ea05d5910d9055a05e31140c160564496af06d981d24dc37f8ba9f1566914b20f8947f13e684eaf05071460ffbf894190389cdc0a1fc70b201228940efe370286f309a5fc611f0d61fcd009bac40b5e83561b95c374110746f41396c1c1f0306f52d8640e511b1063225d16384b6a9141636070a80d66920652c3e1b68a0bfc584f903b44fe3748803f3b2fe1f12b00e59d913e5620d0393)
(k 7 15 0x15eb27514a164d56730a40c82f1c3a9201a09752607ea1965ebb4c1ff2e80e2dfd7a2b802c739a14525641d116c419c43e6f2b208e84fb52d1a1402af372f456a3d063e5649164c43f8e852aa4449ad5990cde568e21f56683966d531914868220d79b8139bcdcacd617485970db3c48f076a8d55d2b3120e883f38b67)))))
(br 172
(br 174
(k 8 15 0x4126af4362f436562f95afeac424d2c4ca4903d53f7a824894ca41f9b051c66522a2d7a49414894d2766498d51d3380526247541d052d86d25040509cb3910da481ea935e94ae43543e20e07a8040a1b2b16c57ae6e6380f971a44df91ba080a0e93561b4d93428a3c14371bd506d55b194d541d72b0748203f6ce2d26537f22d564d21d2e17bc993e10df924a6fe9117a02a6474ce362fdfc0ed52ec99c67f0146e038e3560d1f22565e8ac271b0037ed54fc9a448a52289fc7fc74797a366a925c723360604a072c97c8f28965fc14026f2b138566f41d1)
(br 125
(k 8 17 0x1ccac0d839056c1b190081b2b2083f52998ae47c14c1c0f548a864c529b1ae050fd5a0d9813dfa3c360e1164c428f2db8d232e270d8851e4f0709c14ac650fe6d703f49f5607d4d72898c7e4d4e31410560a0d8ccd8182b0b692311580c9a829363808725c8ac06b65780d423b5cc7839b88f0fc98cba53638a25b2281a141bcdae51518db1e2c034c656bb4f924063601a094cc40637e4100a8914ca06bb9301d8e93438edb21126a3c066efe034c46ead084fe370846e1905019bce61ba84377f1380958632b0ac0cdeb34104413c1904146e6b29d1)
(br 104
(k 7 19 0x8416d1e0e6b638171d47b8d06ad1615b1c84ae0a29a2d72315e8f86d26174a66b2b800dfb155a0ede87ab109357a0f8d8074106c989a2b37b4c829b2b80e0d07c3f655e399efcc731cacd61b01ea4d2fc9d05368a18a82f73e20a6d451eca16d1f9a994b838a68b568b288850ea70d8c57222ae4452083a9e4c3fa06125b66f03c79140a5b14eb6690137)
(br 188
(k 8 21 0x2fd7f1d2a95c2bd115c1f95c8147c6104237990545b4474a61f5caac4a9b6b136190d97665cdaa21c416b036724c4a0524c4b961f33808aa03956af32a8aad6060507c05ecd10c8d69b3f81d32038c8440c9973d91c671abcc0fdaa8fed6061b8e332e6258dbf0ab0348a081f145b4434619b1560691688076881b3b2dec2a8ed9ce6258d9f24d5a4d298a6fe09a7f7301c3fae051d33932f6129ec0ec53f87c04ac47e8aae60500df89e57134139ba2d56d205428040c04fb03b2ce356c549af7647403ae82398066d147f459ccd10e84566ad935c9ae388b84232c7064bf1d67b9cc87c1f01f0e81844af4585440dc16443e030d807e5960a612bd18f)
(k 8 16 0x2be47c6f2296cdc75c68142b0da2ca6b60b7f18e8d3137e8a3d7247914cead50a9d0e1107b2c81845ae0107304038f5c82d586cb9298421640211bfa70393156e66588402f60762c0a01a0845448a10c7bf831630c6628229d135c0a0db458e23f4d15310437829b3109c25494da2c820b7e688940e7349b140ed15994cc4e6a324814d60388bfa884907c89ca6d11bae4373f964aeb9318fdb99)))))
(br 110
(k 0 0 0x0)
(br 178
(br 121
(k 8 15 0x1ecba13e4ba1ee16d964592285daf298fafa3c0500b82321dab15ea3a4ba0d2298c14962ceb8d8511b35c061f1d2b164071f538b0b37e5d0e60e59088054c10dcd74ae4c066ac3a9fd5599cc8b2208a181d611b4904f92290d24be736c9581e06398059a0e8f371223a7500964324588692289ec1c8b51924d61902b6d644d838ed478b328f0644948abc010c87c684061d844088ad464c32b206cc60ff0c9a4222b1f5f31)
(br 141
(k 6 9 0x401035982b64d900acb39838ed5862112f9ac6c52c703944e60a420ac7367650a21d21139983c611b1f)
(br 156
(k 6 12 0xc0aa56c9ae5f009cc1eacabbd0e63ecb2fc980211993087c0cd9735081e5f05086f4d7a2008141d35cbe73d94509f73e019aa02050f37)
(br 186
(k 6 17 0x69959ee105cca2f72af1d26012c842ea2f90942f8ac67a21f50140ec537e3a986c455d7b3a4b270964ea1b2e85e2066b3288f54512867641912804b21f347546f1e73)
(k 8 19 0xc0a6b1b926910bd5a61e4506d223749b289118e0aaca23259145cc27a2c9d220529e385e93c3249516eb9a3c1d1d994b21b639bdc2f600e08be1b51478641c0c47d5a2cbe590514c5ea8b989793639ac397493d0c366f0324cbee36298a3c7c4b34c7f14897c9e5d31084e60535b154cdfa20ec075f8ea946535a8c9a3301c1479b868aa4f1097d1e1b0c81565c9e1fd13d586c425f0503a184665f45a1a4e5c3fa1bdc1f9818c40a732123c9c629883cca050c9cc6c7c2ca64321d12832e60f1b114e64f00abec5198be4964e17d960aa10c80e627321d112c60a649e42cd17c9d0c7345078078eb81405c1078e9ae028f372b)))))
(k 7 15 0x463321f2f8dc07fa4c025f07f66e009452605298bfa06661b92cde1e0e9dfc20755cbe370508b3c86a217889e6190e989bc0fc98dca62701053654521b99584780a2c0548b290cde033997425a19895bf85f1be46ebd0546b644fa58fecae5345a8c372b80464b2667f1646ebe62198dc0c9657d7a2c9987fc1fda1818ca5f378adcc650f0d0b203358063cf6754f915d27363))))))))
(br 102
(br 119
(br 151
(br 159
(k 6 11 0x20dbdaa1301aeb6c25a1d895a7c4e41a853e6f1bd7c34bf6a85ee431bc96076c8de4b591db57a42c8200a59711f97d46162440d5e01a8c22070b0d17)
(br 177
(k 7 14 0x965c81d3d46219ee140d32ae48220ee4967301847644d2e0e870e884761d9d58243208281ae127cc0eb1032ca14455890d06e732518ad164113d72076aa2c050a098682fb06818d24a218353e127e0a5c40e6512904cc13c1f5d82038180e020939)
(k 8 23 0x1ae0fe1602b14080caa0a6f00ff3f8852c09194360494d739b15be5f07f6b5467f1ca1594910d2042edeb10cf07c42659cb87083cb70eb9081cae174b12e131c20b5f90e0c0f507c72c140f8a0dcfa406589a45184d82ca4558eb81a59851fc0ea37304c682622c140f2ed11283e24597d06de10abe0a251cbf80842a1378940901b54a401709d8cc0517552b2e4060b00c02252a89824975c984069a05d62de029cfa4063784d62458d0486104c720fbc304d62096f011080304b7a84423b552b4f1d46625eb80fb0ac8613cb1982866120300656130484209338d3449e0909814de855511)))
(br 163
(br 167
(k 3 3 0x2525116285d651b)
(br 105
(k 7 12 0x399840f81f6027b6ddd9fc0a4c8261f07caf654657b7c5181ab4ac26916507b8390787306fe1d19af60f4b83a2b03dfe0f643f9ed8b074632c6c9da344f31d731cb2d087629406650295bd8b21a27981664f62cba41a7ba526595fc66a95827e28d97767261010b2a532b08a5d715964620599008ec583aa328d0e1535c027351dd83f3a1cd15e21bcd2cae0ff25)
(k 8 14 0x541a0f129fc0180fb0f01f6c287428fe34072c42a753f094e404379a840a07551bc1f6d1029fc4b3783f43e29727e403ec1c0a87cd084df0796560fc47e9911a388e4f6032e3e5f8ac8532a94e4cb0f024fd324a07d672e25210f63e9928c940afe9a15424133aa3407973feb85797195fc070a077a4065505110fe0b598f92e7f1109fe0e22c35060fb005067b07402e27f8715e058981672db1fa640f2e1bfc22877f6f31)))
(br 181
(br 105
(k 6 11 0x148563bab40dec23d542f61585d8474020c466988583dd4207734eef6010ea5c0c4fa52b2082816170c49107b81ea06830fcc17196844bb2806be0a6681eaee56fe25)
(br 121
(k 6 10 0x7c09fe832b8d60ec97d46a1310e4065c419bcac0f5cb12972055780d7d2e1d519aa0607aa6542622511)
(k 8 16 0x303fc0320b09645942a84a16f8704e6f2b30965421fca789f30ea850a6f110e6852b214440ff19804824a02f8a7b84be11cf07d8bede43862876592cac30af8c431cf07d9be5c6f73290cf6af272aa14d73b8ccca8597097ae6f429557c5c114ba34d503ec23b21395595465fa106f1bdc0c5c668219673d951e6acca639a14bd65439381fe332092838022520d2ea10947e338d0cade391280de88301cb88542332b12c0eb912c8a061080cac12de97c3e64e1bcba2b3088271019dcb83e601039888f5008c7b920938a4c29e3e33caa012b01d00b8c385fa6211138111d0389fe7b00dc82665c9f25221f2c74970700e07f81ef96027b07c85c9ec9c629e1388a857c5f4105)))
(br 166
(k 8 15 0x1892dd65f198734bbac5993af8be4664125818ee410be732b5e8ce3439459165621de8093c019c8fc2b5f2722c56730e83f2f8cc820f7031b2147222c17bebe1ccac0e663f311f086060b1484e04ef63606a1598a482be018acba1e1ec4ee25080d22b35f20998281610959bc820a92c070aa12781485018549ccb6f2b04e3e8550989057c4a12844565d3a88f55e9490cfc2f81c0a0b271749e56410f02c05c181cbe5d2b12904cf442e90cac07d5d42a873103f51bc0c2a624d08a0c0e1bd5e6058195af837a97402561e397f)
(br 172
(k 8 18 0xe8b2094c1d1488fdc120cc99a8b29b08827e1070dae7714ae4e61d03fa7301c1e607509ed7c05809f9844a1aaf0c50461290eef8f8a63117a0e6126844270e806e434bd41b32fc2b996fcbf99904e56410baf8fc1e2909c622fa08fc5f010e83c523e48a34614c97c820f707461208e4051b1631070300c0ec049710e5a644eca00dbc0fb0289d7c4a1bc0e02d93f02ff010f2b03c7ed92640cbe7729162452b018c507442b1ca2c3a0e4aca3418ec72a68bcb5781f1a0309f23912808011c874ac7b00a6407f9c818d8b959abc2c41d10e84fb03317f)
(br 178
(br 121
(k 7 12 0x1b6ba3ba58e4ad468b2980287c58a392b298a66f25dce582fa2c5fa564d5c80fb29594ce40439030394cabddc0c45b64be1fc8bf417a9ccb2975d284e4ac6c12e2d654643a8c2b5cd0a5c0f89bc7c22be0f80737ae6843e2e72043e10d15f4965b2753f31)
(k 8 14 0x664b17008ed627309c96016514c626294f443e13e47ea52c808721d9662d4650af8ccca0e14e2d464a1a004cc278e594964527418db1fc1b3466270cc4e3f8a09d7c66db078fc5f198c44e012fe4e61d1f0624b272a838184f3039dc1facd0880a73836586f366a0e870c3f1999ebe4b6280c9c3b075768302835ec4a43a2560fcc256a15c8535f308fb6407c0a1d0380a84e6210fc1eee560fd8b06a7a2134dec2eb4c86c3e3f0329))
(k 5 9 0x17f2c1f26a808a54319b980cac4a01ae82580c7e82009fd7c0f92b31)))))))
(br 135
(br 120
(k 5 9 0x4a0943e520747c4a0527129da75c28502aa93a1d31d10ac9d0e8a4760a2541)
(br 118
(k 7 12 0x7ec011f01a6b0122dd40ffc02eaca4e805640f98ba181103de2d6603edc21714b585ff0b9d4523e0e0f8d637a1444133a508579e8d629bca40e012e24ff01d102e62090eaad610392403f18f44e560a6f41628293ce6d2ed90f68c3e12415a21f2b10e02104f68c3f420a9842c9d42c0d698a808c20fa82fb152c849062c7501584d61f1c83807131e8542f5171b)
(k 8 18 0x3309c9b6104cccd64a050940b12838832b669a50a292d89402666b1f4c8122b2ea6c4a3a90443689041fe111303f303dd4a0abb0ec2e59430a8279d34976560192ca7441e95a084f94ba8ca5a11b12cc80924ceb14260944c122b41106960902736310482a9c7b594309ff41049e84935828822b049e8946c7b0252c419582cc40ff1ec6c5d95a9cd71a25d16101659598745203d10b882261105cf4ccd1194f6590ecd7a204d8a4aebb23e0074e11135d8542fc8f9c90876211285ce2117096c2b3bdc3a2433841405d2d0a8d1ae67b007db9d09acedc28b4187a2e36113842e072561026013b03a3e01208164a3d733545ccc8513a4a01073955)))
(br 121
(br 99
(k 6 10 0x2bc62a3164320618dd89485012d70e4333625759d3f2f82c036a8b864190ba65d45903dc320e62868d10a099d0283f497790f542c751d958436b1deaafaecae326225d1)
(br 155
(k 5 7 0x81204a66f37c93fa5653189cc1f618ec8e4bf9e191f0a62a0b17)
(br 151
(k 7 16 0xf8872028d2b16ceacd3103562090257c17370e658047e311347eea17cac1ff18e6924146580c96012b19abe3f32959ac6f35182a1e6c4fd8ac029a1bca6173f2db34036682864c4314d9ca182172d065b3d80414ac13ee1cc4dfa241)
(br 143
(br 159
(k 7 11 0x920d0ea361605874410386f6c54860c8fb553e3b00c0ff170b2441fd1504904e437a8df64b886d6410dac88617f82dd4a72bd22d6871510c5cfcd1014753f2c87c2c2480c6ca607f893a21f155f)
(br 141
(k 7 14 0x6a87cb20e43e062a0ff2d51c87f207020b0b8e47e990081ea061d2647e165b07e392b16524241cb4a1c0a66ccc08d83a031dc020307fc2c150e46c0a8182d4a0e0543c0c883f0f8583c2e860bfc0f50f85c3f6281fe1f433d)
(k 8 16 0xbe00c547a81690250ea50b87d2c390117da2410fc6812810ec140101f79a07f85c1f2c45718126f5287f3861e9420aa707a84c82a954e0f50301e5f3280722c34920b49330e3b0e8d2995dbd829dcb6010b2be120a87b15bb439aa1272560fd8a017574b8476170f9643b8ec86c50f83ccb212961c8fc17a9d47543894fc1fec0c2aa51e9c92283328f72da43f4c82c082b0b758243e8d35c165b0a95e121f0b83f4991f8e40d460e3600e032ea3348bfa4b53)))
(k 8 16 0x4695b447b5080c04858f4067207b91a7566a8cfc6d361cd626ba13a827983f6ef3342cde2ba110af99e152c9d4fc153a9c836753d8745c82430bfcea970bad8763e37904645b0c83e6a3cb438af90a85c1fc8ec12750b85684691a52f9a0a834de0632725d8344f300fb19054062e75393d86e64593aa842e7e0e621bc432038666d0a428050e131a40b04d08779a3643807bb48da440fb8f4179a079b5f0eabb1b008379a21209f8ea07f83c4eaa105412ba4501f62607ba3cec0e8515fe075b1a43b03afa3f372ccd03ec57a44265649298692b031ac646b175f05416730b97dde070ae0ff59d0866640b159042e7e6223e4546508d81d608dcc8ea2b3f8105)))))
(br 125
(br 151
(k 7 11 0x22c2e65852c80ff2ca8cfc32688c41268aca9c8584cda1a70de6b2691d431008250cfc0ba1aa831594d908626f3a8d2322119e8c3856b10c8fc4210a8ca7961073cf61fe998a3e432b906898342eb96b158170c8fcf6867a1d8312b02d0c2eea43361ff4ea4101050dfa75a14590cdf36048eaa1c33795896a62999a018cf0cacde2194c5d6c29c5904de175507)
(br 155
(k 4 6 0xfc3e130503419ec03221505c3ea107)
(br 143
(k 7 15 0x315218087caa09c1c02009f9a207e8f800839f80a1b35c1c023e1656192140e4d2c8d650a18198cb83e2c20708acc9a3e0380eb27e02c1c1fb5534464242dacc1441828b20e433a9549e5b0c81cd90a550587c12a71a2093f2da9c3e024399e219f8658e0a1fb1e9c0ff9b3d)
(k 8 17 0x4da1b1c0f889c1c124f68566532689a11659c26790cd9cc2c9b170c882c70dee4eb63b13d47e6166b2c36a10716c75148525928c3f6a1198f8846c0fba90c9e4ef60b8fc6ab3f8cc7488f6594fc8ec0c85421913904450999416190b9ecd8366966b2cea4300e27a9d4e6a169098eccd1b1f012b0518e17551f9d4421f8050a07fe88ac17a8593a84d6c3e4f2b20b1c1305cd81fb01104642e0a2147e15d101c5648744de0fba95b1dec2e31c420a3f9b1131))))
(br 113
(br 141
(k 8 15 0x14200cc44a3ea55d8a40f81febb81c70fc9e6011710909ba82e364107e1f030f7aa170f8a88ff0dafc2a43638494226560b52d1b847f909bbd94c2996d84f1d22508db3e044fd085c1fa3d466d2620b8ec0638d220b01898ff231750a85607f80f1ee41416d9e5623cee414bb609761d03ec0ff19584328a84e671c2528584b637030e13424b60318962b31f84c06310512837bd28158a3f438ca0562a1c3209c1439d)
(k 7 11 0xe9641acb1d4754b1da9cc4cab66b4ba0c06530fc3bcc8cc74c4316589cca07f8ce74530e438196b12aec56272dce976a54b9d4323b13cd2d4b3a0fc43ea57b31110449c1f32a83dc652a5cb3961b2b04c12db2081ee778e9884b83ecac22319d05))
(k 8 16 0xccaa3f3d85cc44a398e201e3422b6790432e6c20f0ac41713f050063337e38fc4472758ac820902cca7104b080441128ac6502a34e141218080117c5c245128a85d9a0e02c0482ea3a8881f50a849f81d1b1284486af160cc334c9ac64020a028d87f31f13a22709654e111dccb34143e4e04c668b35984172c04464048887c5474f66203f63d65c58a40a36ae02a5083b85840241311c21fe44a650d0090412c31613e2233a19a56267794ee28b61050071b0fc58a53a174ac1a8b4e824e60b0533550011a491076b1e8262c09871b03de10a90427098b27928a4099d0dfa0d79e6f593a8267406b58381237b5948521525113fd1))))))
(br 77
(br 115
(br 121
(k 8 18 0x2640e9365a1c2f8ac3a051769904a35728b0702e583e632304d672870ea940aae623586b65d1aed163107015cf214653245e5a7415696b0864fbcf0b81fa6223f6141e6b0a5db3169073902b9e456ea661cc12b8e51a4a4281d4aa712a1d6c43eb8c4125b1d93231411d18e6096c64d20f99474a7215d72d61d15e582d580e40da4ce2beb8816731a5398641cccf03ae294790456468551e63320e42b878e49f61299398c4ce76074c2313b051b)
(br 106
(br 110
(k 5 9 0x104d1638e40f1112698e3fd13dd8a3d27764c2189854a3d02a0898d6410f4f)
(br 62
(k 8 16 0x993086c9e06c348d9368e043d268410f4c8d88a8d0a888829f160c834c65720854524fbb04675ac6ab285ee3541fb33b282269388addf8e2b4f08aac7a1b01bbca40395b0c522a8a336087a33807883cdb62a17af0361558acc4f26260d0fd72ac8d38a741f911045961314a7472576b3086f5d9ad169d03ee6622c10d22a47e865ba6fab0700f3148d95e941ec584d3c248106ac42a09faa7117748262a0dc1072d60c839849ea50931)
(k 8 12 0x1c93b968727831cb07dd32d78d1222bb5b38e40aeb9a54b326ba6635147115eec71d815068bfc8226ce045570e41348af4a3b3331ce4255c9ecb388e4cf2b93c1a6227dd32d23486c9e0a4eb5c316b89862696bcc83fd6bb0c683482d56b6b8e40aa532d9c3c034648ace03cc178aac4aaf151301e20799c54a1e639c84df86935a950e070f01cca4e8c5af2c2788129e8707dc0a076127b84c9d4f43b2d9e19089564f0d85ea150913c4f0a8498b38ae1139dd)))
(br 91
(br 93
(k 6 12 0x7310a093481f6aa078a3542d7110825daf87e4e6149ce34aa2aeb58976be5d878fce6e2c71bacb0bdc4c52c739956956c158990a7334e0a3c14b8ad8248b0f19)
(k 8 17 0x3ecb63c6a1d6cbe6787e26cebb74cf027050a3b6ea95a4e43583f43f76e87d4a8d01fb9615a048213cc12a539102663ed243b2ccea52955116a309d168d208f855671483c768d6b65d5b0dae016669d274090256d20e407dae8cc5627ae7b2dae15882033369311901fa18e89023398dcc69d7256e86227883f2d70c9ccc8264ea4d170a0fb8c4268b68a770d5612ccc24d2d718d9976b607dcde1335c62726c8c819715dad8fc1f68d07e3919adb5e8403f5033a8b5e87262d658a741d8c82a6f391f8487e190350a34695885c1e5ed6b1dac4cbbc661fc3310cc529d5b2711))
(br 101
(k 8 16 0x3442a9303ec3dcb43b664d8e3b0350cb18b38a3c443fcde93cea03eecf229d8295fb3854c2aa10a2255079922d513914262a72529f8488a65a955c5fba2d02b319af4c239553a8af53f0519c27999c2b32026810d825d556cb52ec8130a993946eb89e195b2150ff45ea1ea042b8233182131e82d9c1a6343990c199432a824edcca51777aea29409cc2a2ed3ce6bd5583e4ab4eacd0240e582e290f344cc7ee23aa053aab5e8719d438f0668d078a472ea3d0a8ea17dcc205130ac3ceb4e9f9cd3caaa7415b)
(k 8 18 0x266507b04e63d25aad463305ef193c7ff188a8f426d6609a6260926b98d80ad59d415312690a75bd6b02694e4268d9cce2852a83676751f042959053d56323f529a2c76b888662b1b0cc7e0f479ac5604af567a20d6385614bd6b6b888142687e26602af99d32852f45f6768752d19496c2b9f876872b8629923f43113eac78855f38a04ea271984a35b232034431eaf9562931b544c4e13486ea0d3f4f53a1c66b601fdb582dd4fd32931d95c440ecca1fb6b2b9c95608662d760a14e6094f558c83d278cc651e1fea647e091d88b38559c8fdace65582af4561fa653e2287a39d)))))
(br 121
(br 123
(br 151
(k 5 8 0x349c96c03cce669915196c72570d6a85d0494410ad0272b905)
(br 163
(k 7 13 0x6f02a179e72731cd6c6f7128b63212f463e6b142722551c38a339659ac171c3a0c6848aa5872841cd257929c862321d194d60b220730cec8e6cb5e1f30961c4fea64761934988143b4c8e4f603a31b)
(br 181
(k 7 14 0x1a14e5ad8a1f12d781b1fac6a64d60ff62873190f8383e1b03a30550b9ea1392d8744b0e508042fd03d44a195282b2c2f307cc57595c3a8f12995070e41b2ccb41c7829589902b66fc030cd18af1e6a83fb03cf3cb67328c7c2e0e01406d68f9101672008f814b6730ca181d018b86504c46b064027305b9)
(k 8 14 0x659140e2dae76ce4b965e310456052dae4623a18b980c839c9149f22a3d940c0281ebc2d8140c3ae32b5c87d7a458a5d2198c2281abd2c050fe8a40d92d235e290f00e039143d8a29012e872433da3c15ae561bce57e1939dc8321b7a67b0da2cbace219bc062e03b6c54327262160d8658e29064030d2ba091e1580c4306a0c7ea32578ac838e570a9c806290643a01528a58e560d87c0e1281c3f5e05410f09))))
(br 105
(br 163
(k 8 17 0xcb0ea3404ba609ec2f52e834031eb048a1f9d70bea07fc7207b876a70b1ecf5643bc104ff3f3b8f6c139a50e8c5a4608fe4c617a8768c27b9c23b07e9d41e65184062b61914a57557a0c1f10ac584c5603228781fe25012642a3b20c3e03ae0bb327530d0894cae72607942c21bcd4625459d66457f80fdc118825467205f602a34c824ea7e5b870ea5b52879ec0e9ee2ccac22c9d487a33f05)
(k 8 19 0x173b81ea5d82f50025f0b0fdb0a85da0584ddc2e85804b657d32285eaef61294b396e10ed7087ec8b067e1d4f67e2f99854a098572e3c6080964b67b5f2082958cf74180fcd948a5f078aac4378fd48a7a0f500a2183d4f7b4bf20c888786638f6991d9642c012b8a824348585407858f43227c828be122fd07b595286414ee03cbeb219094cae82a0ab481f3a8598c2a69011a586ee0a964d2a560849c95827f70c1e972c9a404ba22964d2c51fb0ddc031dcde632180d625d2b03d04252e2c17a85cd22b1643f50a818b2391a42c2a998b0ea772d959a61c1cc32172d8540d7cee570531))
(k 8 15 0x1fcc254c82a723fc30f9a20345a941c390f81c6bc591414b72e498be135f8c67e0a03854ce0fd9c874b796025d075762c4ba1e85218241c3eb94e802219d80704c6593a96f2c1f3005172e0a3215f30e7702aed72ae2084f9209a44307e9a4f7d2153a9c8b95f20a3c15390523474b602165a42e670fb04d92051673a2b340a35468bcb22e5c1d3a16cacd6074082ae46445b461c0acb5cab9884381e2d72314e90ce47e0990d0207348a572114acdebb30ae41ae1219bc1382bb0a839c964529861c0a19cc3166fc71d01d6c04162866204c5839d4004ad7c52b905199b)))
(br 119
(br 105
(k 8 14 0x3c762613e4044f33d852be1f98621393f2bb26bb4591d8f81d194a27b97e5c1d154f61d204fff460a55a26be1d8045917dedb21fb364747c6c8f816ecac2bfdec029f80a311d0b031a756814744cbe2e32c05461582b3193fc22022bfe5d461d0516481010e8f8965e808623a40d1d3c58ea0144c056bc0bd8ad158444d1604c67ae0f8128c14768417a8df233088ea3040fd05b2c27847b364775c02652edcc67026925)
(br 109
(k 7 14 0x1c8fc07f85f19ae5c44b02035c8a43a334d09e28b2f9c83f65f2681b443a572e0cc1d270b17cac722569009713f1cafd4627ba2ef40b03ec3a34af8ccc40412cb8743930b48c55c01ee2cf4583984763a5f01c4aa13902413770aa2c0fb03f7043a1e378ad163181aed7d8a81094978b3901ab)
(br 103
(k 8 16 0xb915fa7169078095c1cbd80f7010049d711bdc0f7458c41c4a9e0a57c4b56328cb72c517cac0e0e8ac5c0305ea070ef7a762c4a5f3003967b004fc223d8a41cf3c622b27f80a9c04c4e0656171488aad7d66561e02eb0fe4ca555395c3a3f4089e23160fb0aa26c527fcae61678721d1709fe7e010090b709cb44e61d65a9403461fb2d024a0995c12293aa041d0f2aceb963ad3c0e7e110fc5c42f8a05c2091340ff308095c9e3d9c50a1d1c888c62e5c039dc4e871ec6207b94f308e24f11a1)
(br 106
(k 8 15 0xcb0099e378041f707e88a1c2aeca2c667109ee67eca2ce223dc02170707dd47564d1340f701ee0fd13804e22203dc03c581ee9d2769a700f271d9ec4d03ae1d84d581f9a375da2220fb8661d82456ad9d68b488ff73250cf07d8cc71870fb83bd7349cd0e119d10e0111d11c47205f5c110fb8c127bbada4e7b24581f7ba0f2e2be9d462b0bf943cc824e62775c620701e207eb9d3d587223de9c1f711a1)
(k 8 16 0x2ecac37e8ad46638127809029d03a8444182161a310c4965f198480f89673ccf0d0a8240c1c01197320fb824625180d4ac14f0620fb1da850a22970083898ab08b3c70e783818965c4f3428df6433d8ef5ca717d4e111da18eaf66212a2c04013f18276121fa9c4a5f599d01cbf10a2259d945a8c954ea1813908f704a841f70713271851161201acda50a130083ee0e38d3a054222199d60e004ad668b048cf441988aad2e4d812555)))))
(br 123
(br 151
(k 8 20 0x560512838a79ad1a1107142cf089c82a9d4a6910daa662e27b98030d13948b31385c0b7109e0c4b22719c50c07ddac72a14197d040b8397c733797c1fd4cd08390259daa1707128165cbf10c3412176b0242e052fa0801398241c071117d96d6dd07ee999e0d6c9c8bea07ebace65881fa0b17cc4e4a0e428297cc2a735b486b0533d3e31afc1a6f8f01e64b198483812313581fd8484d62de86ba16c3416090b72e5627291905d5aa10c6cc1f107307da2c33a6176f138c10662f330cba375cd232c64767b2d85cde0e308248bdb27c0e7300b284d3c0b223796c2ed7034e6171ec8a125b2500814651949c1737898253d047413e46229048ea9d0a52a9c14321157)
(br 163
(k 7 14 0x9731d9ec35a5f64b337aecd60534c78c871358c8543abb39ad8deb3198f81d050995a6c33253d9140cc9462451315d087f40931d995e635db78150484cc60f348c955ae4450879adb20981e60f0929ca5d932cded63312ad99c18d99bcd6971ada5542536434228981ea25078cc247f1c054ca69078e858010f29da4ba6319196a52e83f4ac1a68d0e3a5b251b)
(br 181
(br 91
(k 8 16 0x2d0a14e67103ee052537a79ac0a5f19a1c226c97cde2759904d79e0049f821cd28468431a953cd61100b88947135b65cd6c12a6c9f424b0e2655683e40fd22939b217365c4572e0a8ac2e3b32ab5bc3119a08e80f5680b9f2e1be466a307e847998ab496d65e8cc622b62938668213928f86f1394e2747a8cd6070e4129c03f4e3828d2d9ae1ebc0bcc4e6b3965acd4e4105215b6af0e94e9139d9a844e413310c435d3119)
(k 8 18 0x1221ac025714c38128f251904a3222128456c3a365320b15e8ebc192d804d773019985da3315e8d81eb35e8c7679c8bea45659cd7a149ec3a19278041f672e0784f70780ce60f92290c9c57d807362fdf2dac658e804f63606c062e1941104a1008a43641195f05032970b86f2a808fd7040ca857e650fe9acdfc62a97ba6451380b14ba5565034642e16158240c01731ec523981ee1985b143202308cc971c3a3595ce60b1c864198580c56078c80876d91d1b02f5e6f05d666233411f))
(br 187
(k 8 12 0x284f5159741e29398c817149cc320e3a1b22c0e631547b070e8684e5607984a47c190d95c699bd0e0e452f42ede45071057a3e008d8fd4e4692e9ac0a5da1d160ea74daf8c72b56801039cc7c0a820d47b28ba916389d361e2a1397c3c66b117c66b6392b83b071d20e780f8a8e9562ce60ac2958974820e960e63e056c8d8ad074fa0998ba694b87d7c58838a42ac70f1909)
(k 8 13 0x23d504bea32b49ebd8a5b258c65183b1614a863c554898d04be1266142af03f4a597330a84904c403fc826bcb10428c94aceeb91503fa6b0b392854e6b5c8cc42809ac657c412f897039cc644a2a98c2ccc0fbdc8823331b310c1d0d9cc25148acae1d96caee31f8b2c24cc488eaec0d0c8742c1563b8c24e714145c8c434c60d958de521052c0a15af8821e20998481b18d7c1a0087958635f0fd53e62775c8a82b219040ebe1db12bc4eb134c1c4e4185874e612666f5c8c4310a8142e83661760ec739309cc520686cba2b184a42c433081e6736383a0b399998e153909c51f)))))
(br 125
(br 151
(k 6 10 0x2cb64f623ce1d3c9a158569e0a8d4c8e6cecb6780585424ba5b08cc7a2b34c38c2b934828c9825de79ec348af3c4f3309ec140211ea2b4f075b)
(br 155
(k 5 8 0x1542c4789585d4232cfc32730b055dba8af0c9cc2fcc9ee319130591)
(k 8 17 0xa40bef862b2681808f89b3d0ddda9c07ce386279703ed760e4d80d4207f85c5b1f81f6270d85c44cb072680fb0db5c8f7b42b8582d23b214440472070827a13061750a9e90404223a86ff7b0b8d9f93668838d73d11007b8aba452337b0bb846d6c85285ba03ee15820250905960b9ecd996b632560a1e94207d934090a8882803c5ecea0a971b4cb446eb04c30aa746964184561509059b4b8c80088a87440eaa0ef0185fa027a6f268481a386027a153786c441f30022217ecb9581c7e2c0ac752711438f831804a3007863e120fecb9ac457687d14d9041f005e88bf72e330d83e207d89c7d4e22261d56c2720a842b09844c232029b0531)))
(br 141
(k 6 13 0x5a580c9e2b3d00c565b03e50626730b9555a098242a1b034184d0c9c538a27458ae842181b5854e9319e83fd09a0c09bdba42a4f00958d904fce60a25)
(br 133
(k 8 16 0x1e9040927552b9d62da50ebb21d3c692780e00fd990707cf0c3369552bde91669439bc4e2ecce765935a1c0e0f1f83f327f9ad5aa3cf03a5c71693a90a8d34b995406f47c8504c3b3a0744db699310a6f401049423d8b409a50e4b8157b0492e3d59aec062d3a4a5925c8115b660d1eb64eb59f86b0acdf023d04c5a9c0a848b66930928f40301bd15c37895c02262ecc93cd250b0988a554440a914868f03d57a565e8bac35e95a1c4c0940f72b55398a570aa9d59e3b2c9ccb77a0108b08ae208c4260707cc9c20ab974accccb0f05)
(k 8 16 0x94303888820a82a124115808d89a3107e120318a183a364103aa82b1b17e6358e904f4624b570029d14cb9ac3189c1b3a0922c5602860197509c40f76589cd60e04aa9ccae0fc245908ff04d940f33f2c9cc0473094319ed70119c3f103f40269551c838a47c07fa26c5029a413fa0e2b568144d0c9aaa574e928025503dc5609c1e134ed68f4572a83cac150427006521495904f4009069c5626ad4b90e07ec2b35a0ca4047c5b0568b0fc964479590426a1757b052568b010516dccaa251bbd))))))))
(br 82
(br 119
(br 166
(k 7 16 0x4581fb709f886dd19e4e07e9dc664311392b916711b88f52b975420a0dc5fe573aaf4c24f1f12b642298c05565529cfe09cba043f61bc694e4ec4f98158c45fe561153a8cfc14558c406be3e130567e4a0250aab643189a6e2b12808418fc50203371170954e4ae2a1c516099fcc26e2ff0f8ea0798afd433181fbef01854e71c5f04a668b0457c142fa2c44ae253959)
(br 151
(k 7 14 0x253f2b84e1355a9c220a020228a020d390fd92e7f12996992b8280fd87e2577b609c9d956571c897847f0fc1400a19c83fd25750860d553f8ea4f708860d552b8c4140fd844ea573d9c8945c0b84c8a5d4317dec252f9ca35644f73)
(k 8 17 0x1f1c83e3958bd86e1a14a2e7230aac146e825909705378e4b21f589ccaccb1f9943f0fa7a34226e0203fd2b29aac9f6114b82ea5689cc4137159b27b1cd4d5eca4e01f687531b83fc3fd904cc944b8085ca51c8dc4a22fe260722ff2be08253f95d8dba4c8e51a028a2a8260d158dc3e312789fe1fb07e4e215928bfc07c0a4147b89fe1fb2bcde652517d8083712904d12789e6015e97fc5f6c6d93f01f622c7c3f6133f30b2c04ae551c444696384422d14ba9f0681aec3f6a1392c9961150bf845817987e445c27fa2ab257b15004ae18ce562592b8043fe2c806343fb18fe577b1ec05140112e22550fd81fb0fe9a31010dc4454eae13f81)))
(br 133
(br 135
(k 7 15 0x179d1e855160919c999d0494c1ea414b89c56263325009324c8bb841fb05550120515aa8cd5c04e278609349295c0a750ea2913011553266054ea4a11028f56cdc469ecb204837644c5521c247a2180998f8063a812aa3714888050e0060c0e00c5802e26b1f3f)
(br 99
(k 8 19 0x264c2573fa5c8d1f9764a4782496fe0711a020965b7499bb1fc14acdc1551e4a013de193261bb094b6978709456592b9fcde192da9c087793af81ceabb2b8c9847e37090b83f1398e5cc256a11545084a1cea8d1f9b94c320234c0d0490d5cdc0921aec642e7b1fbf98803e4fcc27a81258973f0c95c3f0f9bc4a1f80b6cf4961e9be04ac3f2b87e2a430d0563d19e02450a93caa873d96c9d7c07f44e2a35ba9f84c581224812e20492853292b4586f13068baa82e0d049255c6b7f3a92e0a593651a57048c84e130c613069f8b9c432595b9d)
(k 8 18 0x2a864b2732d99cf63f0140a4ae6e1259332985f191f96cae598b4390e059d0246eaa1919929ccbe5b2c95c33308fa74867b550f9d4fe590c96c195f2b824660a56d20091ecde681555d87e259252b87e2c4799acf67f0f95c150f2e299ec34b89ec050e570ea6e534b9deaa07e55c14b25b00313b2c4c6699074e813dc057d320a326201583af8256c02590cce8ca275a404ce8f4f6b6595f8b4395c2788f85d809c265b74ea0e3d3dadaf95c3e0a0280a4e2d84b765f02958128ab2cb609278b0fc1901a65de0e870282607e8fd1a610131374f)))
(br 140
(br 115
(k 8 16 0x1905675012aa345539ec8a51582659fce62519869d5b2c04d6a503356757f1281a9e2686045fc13070693c330f9aa0fa9149c26630a8357c3a83ebdea534c34c6664697d845fe1c50e4f1f23444eadd670129c226340914873581c15bf8c43f6450bec2f87ec9fa08b3f78fe459fc8a023190eac1383e54e8111d50a9c8495611062269e2b0449e2b250876114a0fd3597e27356757f5b)
(br 121
(k 7 14 0x99e091287ee2550b55ec86cf0c79e690a84d59d40895b3c4a31994a71602729946827ea192c3d60916725f096d83d3294eac4d02b9190a64341c5ae4251300c873d6d83d0512a1c4c690f815960712864d6a539ab5b)
(k 8 16 0xc40d81552c80432067365320934027b16390482a2e835161ff0726101a2dec292084d43b27345468062b319cc0d0189a18720a575de0106a2c3ffae0313b5502771bc4c02294506736ef41862033789a1916c50c71627149984c247cb31485426cc6e9cf2e94ce5bc19cb93c0e560acf40198ccc2a45092593e2c050accc279e8ac9716098151ad681255b00c0337a183fe1258c1ff388046343329ea040ad064124998e7bc27d50981ff5984c96bb0d318a42466ac0cd5607e88a9c520150904f462130c5160447a4d22c59a4247c8d02269388a4c23e4f158521eb7406020a1229815ba2632735f)))
(br 161
(br 135
(k 6 12 0xec23919954020a84c4f27fa9c5c523d2484e567e5755828014c8cce415c1e2754c9ca3452d64f370099d02d59d42e11e20204c9ce4666e29934662b5525)
(br 115
(k 8 16 0x132720546d397c3e5b0090d9d0a87cdb8b07cc0ff0bd4e4b60a80a090a809297c3e4e568b62a332b690ea570ba669cbe184712ba643e6dda73f8c96c7f0504e0e3880954d2572d8f989ac9952804e65b0e4b6732503e332f99c644a3081c3e0299d3099392d8cd840a2d80e432d985333a091e9287da412806bc6605290143eaf5645934d675558041384c7a8609190763f03fc0414755b0fd4a1483407d9fad97c558997c31191f87c02c2996e8389a1f81cea1704ce81fec315815768b254f)
(k 8 14 0x3119cea552b93e2ce6130047e7b10c9d092da6c4f0c83e193d2b0a45c152e0fa74660ebe0193dcb050f9cc0e0ce32a54c83964ae1580c140fd314e80a2d9592535fc00aec6265298f803af93a269eb6992ed3ad70f81ca67201fa026905426331cad93a0519aa801330a9bc723e4a1ae531381fad607390e4a6b1218346609258f8f607c7a722ab71617cca27398f82f30527872452c96d1e0611e76013d96c9e3e9916c945f053d2b0dfe398df61bc0c62d5028ff50db28d04c0a973fb2c0fb2c853130293672d6292fad8aebf50383ea1f018f562574b0060e0181c4e3e052b9989fe3018f40a265f0919ab)))
(br 91
(br 121
(k 7 15 0x14c0fb5d9cc3e6701f6815c9ba4486170dc87161f8026931028525d8a4654a999b1a62a290484c1f9bab088009b824e4e65b0f85c4a191cf19ec123b07fd821faa054a378b07e87c43712d32131901422372d826993299c674c0af541a65134310c5c0c07b8942e00d29cc220ff)
(br 115
(k 8 13 0x3f0997d721a5563e5999516614f2f81b2c09dea040d318a6accc008442e9d310450f56bd2acc22f6cc566f4346a449422b2a2d1e1944d0c7c99008fcc21223104d98982a2b069fa2d6c9d5ea2c953c1fa2653c8703f5164a5f194960d0d20f30c8485c26860981f68d5591607daf9169e1fad2704fe87c40676ab49c522208a74968b01e2c10f8e983f4430481806522746b5eac27bd6b)
(k 8 14 0x1c4d6555282719aa929585cca11128031697358cd5abd13408545267551ad7ae6271f4880483ec8d6b198120fd4092a2d2e433081f6de274b9c2721cb5866e28b5b0e66113198048b129a4e48d67138f8538496c1337a183f40f8483ec5f881f6030f8a49c6333866998b219965c5327412c22bc4128b6db38b672cb46b58cd58298345c573a8b06f5b1d87dd76229900a1c9916f3c1770854ea998b391ac1404c0c1f119aeeacd2173a8444e731f5f)))
(br 84
(k 8 15 0x359f8d6e10b95ce63e252f53a4f0a14b31a349f60993932664a1f0724ff17fc7edd01371762201022025b370faf8322583f273128172f52e747aed195d8e50e1f5ecd8973c252f4f5dece6fb09b15f19bcf42b2593c4daa0339b183e0f9db2c4a11f4e1fb3914e7205ea6e9b2504c7d94b26587dcc0413c4a3b268e4dc2488a2dfc1e6199fcae32128600414ce87398810496e1c4d08735926760c26033fd82895fc012b14f5b1c88f16734ce80a2b5da1dfc4a19c947e0bd41272dd013791)
(br 182
(br 63
(k 8 19 0xb6be2fa2d2ebd39aac04330cc7d7a7355cd84782958b3163996cddfc05439cc3139af86f3988a4b37aecd805ae57ab13c0a49bd38c2bab00c2ed53998bf80a192d9cc1be4f44e7f3783404dc4c192d8fcf60c804150e17414d6276b9a6ac671106a5d8ae1559bce402590bfe6b1939a2cb6fe55de9468b03fd9e871e81fa07d80a875f0040fb4f3996c5b43845fcde74137557cee19c584e4d25a4802844650e550faf9fc6e3fb10f3a12dad0f560c93c4d8a1dabe97268c954140bdcbf568b308faf4010ca2dfc1c809fcdc1e63f09)
(k 7 14 0x95625b0be63fb81e60a1f1b8c49e32188be79cc09a7f7298733a1337d87ec1f3b01f61f07d36ab3907c94e23232d767f0c9287dcc041c954aeca5b708fe2ef61b8957a095cc068b6bce89fa1a1c8268e4143e762512ebe254f0fe370f9d8e52e389293c1e6325709))
(k 7 12 0x4320a870aad81532391d95c32010de49150c84d582670c380c12458285c4a732d82e2d828cbf8b6390c82b458267327048ed3dae1c8ac6fb04d5928e65b01fa32177f0fc3f130a8ac151c8489e73dd0137))))))))
(br 134
(br 115
(k 7 15 0x29c321b138a57a4f274522f4553a13412f5d4224e8269dab5e83b442fc8a46dac6719ce87c2a13195e84433489046b538ca1c1cfe10c4c1e4a04c1f5e4d11a55336e83894fe36038221b0383cc1b608a954ce72123f81caa754c843d1038cc442f848d60e3203c4691cb4c1d3236620886d3208232755e95f3d16a508ce9561b7f27829992505)
(br 121
(k 7 16 0x1341ab0880a615585e6d2e10290ea7028095c1322754c9642a025a4595288a5cea60824042a0e048f5d2378a84d8a2b26a09c82a17ea050714d04f6028d2ba5c224d1f07299875180c65984c67b2b4c828961c83d32060507a03778790c2e81c1e6030a9c848c2394c80c582a2e9bcea5702a1c4cbe99311b)
(br 114
(k 6 11 0x134ea50082919ce80da4035614d0c523e5f0702b03459347d7aa5411945265458883a64bea7308cc3fa2358d20e37424df4aa71284b7a291b)
(k 8 22 0x137828613a6c2a2b41125726134ba861011b054b90eb94bdd8443d31a0e8404de274d8823d6c9281fa2946984d61b4b9aa1b608a69c02a0a04237634aed1ab130a9d2ecb104c25303ea026b709a53a0fd25c36661c8fe6330bcd82b13081f9008bea8d1b538183d58150508e880399889bcd6b900d762fa83207881e609c12c853a2d8a3309148c813158a55b823346a5c040a0e469eca74680a5c01291b0293d13855a6061282806156983c9e1283563e0d8720247c62a503c661305410250c29285ec4a051b5dd59d4198f8c48b1b094174418282bb3a9287fa0a1fbd57))))
(br 86
(br 101
(k 7 15 0x1b6890cea01044021b7f0eb7aab572a902ab068ccd132d26d12e93da59413d5a48077089de8ea590387486933f8e43e1201fb9303aec74ae672187f5f64432c8866f07fc4c7a150f81f3fd5867073a93ef53a12bb2ada21f0100ea726c9884fe1f0541076889c1a27da95a22f12290d943ee1258cc7f2b9e8a507ec8726bd0feb815933f8487f390f8ccaa02058b)
(br 143
(k 7 14 0x26596cb03df5c0e6913ed6582a50fca640275039c8d8112840fd4f40a5cfe721642c2a2c818613480a941463811b93198d71b6799da2114689a4f32af41b0381e3ae0fb9d40a720d8063aa1c0f11155af9fc530bea536790454810fd9c808f86393248d915a2bd99038cc9318532360d83d593c746b87d9466594c82a313908a755c348d844935583b84be2f83ee0707ecca3e0155)
(br 66
(k 6 12 0x13c072ac37e9d4440fd65889d41dfd2e4f5e9c82cc9b06ada24f08af40e3e24e94821504af53203a4c82b2422c81560b08cc7c113957)
(br 59
(k 6 10 0x2857a3d4db444151a4dfc0e3604fb1bab688372635c9a611b07ddfc0e3a6b8044f46b5c02ca411f075267f05)
(k 8 19 0x4ec997da29e4987cce221c87cce368d07c1f558bab841fc820abb9310ea35f1c835023e0210436a57087c022f721b1d5433138356215349bc2b0ac195603bf93cea5721a48722b19a08d27527af8663f94e69570e82f650f269d278d28715d1a361ce090d8f57062b8ea4d2121d3afe922a82f7131ca081f75f0909f603a7456bd20909d4972795c36879313d76755ea1d1a3e0c2eb658db1ead3a93039d5fc03ac93d7f5c330d21540a7e4c0e0ddeb29642cc3af49e92ee036feab1064cbb32bd0f8be9e750501bf4e4154e870fae53afe5501a1)))))
(br 182
(br 114
(k 6 9 0xcc7f60798e4161941a2d749a0b1c864bea2f8054a39518be392fa93e471779c20b6a81317980d3ae63ff3a5aac604a169d730dd9)
(br 62
(k 8 17 0xdc1fb50a9d266a82f3c7fe01b558c0b0d0446e0703c44a17b834baa50340f149a9c9e278f83cc246b0583c828b1269d5d81c160fc908887c254f116fe253587cce0fc8d88b7f12ccac8256b8ffc1a1888b7a110183e5d2ca94cc240d079962c5655707f96901fe8981f63f10cca6e93880c1e23e750cc3712ba9343eead15eb5c41aeac44c06332f93424104563ff0480eac3303fcca6ebd07ed9c5eac4663f73097c3e1a365926c4a0d5d96665cc4e84ec5ae1b9fcbe390dc622608a2c3e370397e41f3f8dc0e1b8995ec40613c6f8ad12f84c3f60f81c4bd61203fa8b7799406e3d56319)
(br 70
(k 8 15 0x286e07672f8fdc6c3e7483c4e24f07e64f378959613d846612ea036eb019bd623ff1fe99e64ab1962c870789f7421355afb14839904c0f268db381cdc098286c0f263a94ce64d00fd15a1d7a263302d959c1e024166e2b02934363376a2c1e6652980c5756075f1f0100607898ca328bc42c5f881e6ef0fd8080f107ee4f639941fb0170b382faaac9faa1ff894a527aac1e6120bcc1f0383cc3532721a7542684d3a6fb04d5f1f03b2cd362658e4061307ea808ab1740f327b089861cf13c4ba8b07f4cdd60fea717ff5aac6e1315ee3ebe07e4374ea1d564d059dc3f62789c80c240f05fe4c83cc1f621a32068ceca0957)
(k 8 18 0xceab299a5fd62d15d9c53a9b00f17f051c4ce0b06ac4942533ac80f15718c0fb0983c3feb383f2b1298083f701e63f809d4af62323fd1c4d621658e54a052eac457d83ccae1fd865d613fc3e693384a5d07c6e07883cce43bcbf20fd81cbf30dce4feeeb192b9bc4eb0dc82c749af44c3c4f884d8e1f1283dd20fda64130163d268f894e38ee9675882bc426c5093a84f9eb3fbba41880dfc83abb101f74e82ceabe650198c1faa32709ac0e27a9a526050e242931104d3d32b2024cd32ae3fdcf))))
(br 218
(br 198
(k 6 12 0x8b19b1c2f70fc4cecb0e78e37886d62be15698ea17b9c9d667dd0e67aa5498e6eac70641d3a158d)
(k 8 20 0x27ac623e4321ab115f21f27a4da27f309d46e1641f251b998555c332f8c80f349b4c2f72b864676af78342a72568b03fd06b139b452627f8057a113bd9cb10e6ce4f115c22590ca5c9ee8b51998268440a931f014b884b26a9d611c70a8caf8ff437108a46f10fc42c98faa1ff81e6492fe47fab10aaf8179667033de75529cee81f0fa8374ed0aec1f300c1c64e62bac8e62967156935e92926221f01c03f21b0fa87e60e9d3755bac640f9282d16b273330a89e7587ca10fe883e3632730bdd7c69a4d4a0d07999c2f70a82ce76433809cc3203d43fa87dba0219ef06434811cccec42b1a1265))
(br 62
(br 174
(br 115
(k 7 14 0x3a0d0363a41354a41abd6b06e05562720a46bc1101b1c17164f5daf4190e8ae1d5e939fc0a8c93eac2ebbc9b5a4592754b10b1b31e349f609c66031eb8eb415b319c07d81dc6671b46aae04161ffd168303cc9a150bdc8249d569116bd0184c9d261f709)
(k 8 17 0x130f859335f01f33c0e386dfcae221d024cea52780c099fd76721d7587c198480c1a320e158343bab80c321f0b0c8a41a2b0380c4f475e02c241a291580ccc6c0b2e9422b390c8a5af8e1e9bc0d19159a506ac6ba9c74ce0ac2c7c0d0305d09019dc7c327a0241b566a85465061f6b874490380c1e8481a06d21e9463bae36fe0caf81aaf160387c42752bde815090bfd05aec9e1203590ee711f019ae362fd5a40f14c83ee3a57264ae112993))
(br 166
(br 125
(k 6 14 0x7c266322a9c9e078ea834ba228bbaa0f3117c6031b8a81f112080fd1b4e93d64ab0993a6e110d81b68cb9046e3e3273)
(br 104
(k 7 15 0x6e1b845564f13c4c66166301c3f103c431e79b87e21f03c4dfa7561b6b9d49fde34c1c2eb3c0f1ab31c453afe1d49484c12c8f8c6046745f70f9398a27260d8264d22977554a6e0f31244e1f2e906ef638cc2cc61dc4fde0b37f43f60d191055c0ee268bd55d0371fa84d745593c7ea8ad517b81e60d15)
(br 167
(k 7 15 0x62115e835a607998c523a1170b1c70838c83641708fd58291b5d83ee00d160d6e8daec221f193706b8e8da35630671089d64c409baf4221b8d8821b708f81f255dac86e32295701b8d83e4e22fda4d065920c7d7469b173)
(k 8 19 0xd228fac43f93197452038feab4987c034d01e7ae0fd8e9cc52360fba8449d124229120a740efe4187eac5ffaed821f039b8c8822ec643e1f5149655c1bc4ef14d58e8bff6a924c6d32288a52ae8d007ca0c6d74cf5736706506ad2482c8aaf02c34063606c883f8e4118c075d19ab6895ec51593c1bec41a3a0b310c43ee2bc1627568546dccdc0fd8aed50fa0cc55a031d35d3789c6d5b5e228bdc440aac52e251b1c5649e1b87c06595718c3671588e9064c0f83cc1ff83ea2b6302ffad0fd885777598dd74490dbd13))))
(k 8 23 0x31c22190d589ae25778aefe9d31c8227c85ee02c3fa24c6dfc9ae6030bd69b995daee1779ac6d3a03e1b27cb283feef413bf1d9c7fe27ec7f5584ddc5ea09960e1320799baf6bc6d8e133fb581fab0e4a5775280c4cc2a738cb855966920dd733264f03f2681248857a5e80c4c6c4e89d02710980eac1d8fae07c0f83fbae07e80cd32756bd2a8d20ed119586186049203d7349346d8ee63a0186b1325bb99ea1d04eef7717fb184f99323a1b6b003ab932f46c030777b1f5cea528ac1)))
(br 78
(br 74
(k 6 10 0x2f81d32e6bb6783c07a64be4f370101e5f4cbf87f938c986c0e410906a6485642fa64dcc7bb19)
(k 8 21 0x13ae6b16a9941f9a2af82acb2e89442190f306654a0126e360f77a2c222502a3e111cf4407cc0f7371b01670ab3483c9a2b7f358d8dce28b14a5c22254e829d1268cd2631c8a07bb3ac4e24a4582699b39ba4c6cff63312824d6714581fa2f9ac4be0fbaec2a098564c33d11f011cd4aaa31eec0fd86d02151f1917f8824932b2cbe1059d2e073297c6c07d81fb0ffa0893d9d827537038d9c401ea1103f40f7376749929724d0062ad50f04f8b038db444504d1f682ce2ac9a6e5301d0e0d2b0262d72be251f010e63d17f8338940e36123f70688b38a3ef1d6493116825e8d8450e931a43e870d838bdc9f088571c4aaa27c44a07dc82611f01a63420eac2cbb1070021e2a324ff))
(br 70
(br 74
(k 8 20 0xe232399c42a0293209d452a73593cfe0e88418d5854672c1502607d82a1d26021ff9ace60bccdc0e3f81fe071b10af8498a808754a725704f039b809c43a57671a40e07f8e42c26bb359047ac703cc0683ccbe7f35a1d8e4f0fee7106b1c5f143b39ba4c04ae291fc1355a04fe020d108c827db49ac1f75088f9010c803964f1c99c743c1fe526369b0c8840a9c526021910af43c014595633960067f370102607d80a6c377f1fc6c657c3bcfee87193a93c3a03cc320fcea81fb0ca6c422aa5390c54381cdcbe02396709)
(br 230
(br 38
(k 7 15 0x1cc723d03c4672f8e53c0f9fd9d965f05596bd1e9c8083f71386e26d5058bf62360985472325720cd62ee0c3e711561b83cb45999de5d0ab38558f8088447b84c3e321cda4d63607faf82ac7059c84a64264dc049b8f57aae210c87c9404d5a1cd7148150e36c749bfa6c9c26a12f8140f3659c42a2b0c8c303cc2633370cc89326b33b2c6c131fc56711f93010f)
(k 7 15 0xce1f0d9fc0e9b148c4be0dcbe6f54e83452320bc4e43fa4e2c392ac7c36be190be6677101126d7cf0dd9c1a9b1497c6d72ad65864529326c547a1319dc4043c37f9d5a2911483ea0b589c4cb03f66707d42b161c87c36675f24dc404150cc2a2918b88e55c248301cba755f3b94c2a0d6aba5b66573))
(k 8 18 0x2e82d74a60d03cd3a17b8f406b19f2bbbc776bac58aca1ff84c1ff02cee3d09a94e2573081fb05ac5de5709178800eada4ef9e0d0db5c0f1588be2752c41b80f1c26ce22c1e6cb15010255c4d13854be4f0d8d2020d190f1cc1938898dc2f90f8021f0daf8370f827aa0315058f54a72571c2d53fb5c2c1f5c95ccad5156717c721bec65560b6a8722f713e5d39079817de1203cc0b3bae95d62ef036e9392f95c326f10ffa64650580d9e2bd8a6d4a29dfce3d609b3813ae4063e025733975362a1e4f9)))
(br 166
(br 46
(k 7 16 0x672f9658c1ab17783c3f73081cea5e81f6a8357cc267012b9649fe052ef04cee2ff17b93fdd61fbaa80f32697d42aaac640e730dcaa2114974b21bb1c038daed64538d80d76c7190f179827d593c1f3370501539752e212a9de9f3553f8e6aa097464733581fea1038d89f30dacaf8152a9cc6c415967dd)
(br 38
(k 8 16 0x7271198930daf8e54a4ff17c2a1f883c7367458e54aeb0645f39864726e58b2cff1607dea3eccba7012b844d2975283c2fa9cbae4c39b383e734b8857c0f3198eb3319d10ce021975a94e61cd9d4aeb27fe3e780fd5eaac92413587787d40ff1b209cc73c70366e735589b38aaa57599ce6c749aaca12959d628b1b3304c0985fe0f39313f1ce4746b06c02550740327064124d7a41d5022aa208448471931b8148c954e65d58c18fc4cc638ca943c7080bad2e213bcba32551cc6d7c4983cd8e0650437aa6a914ba2aa5390221b3767dd)
(k 8 26 0x18e370fdcfe072941f558b4c160d208fa9502914e81d0e7f51a9d266b02b4cd2b273ab24c9359699ac45a27519cea47d8e5466b0aab83bae87fe8fb06873de0b550c874211b80a1b1d25d42a76383e632751ccaa7549a2c82039b8751908a5c7e266208ea07b90484fe4b81c0f727c995517960d94e32732a8dd7c0ecf8bea450ffdde5d18e3baa25cd356110daca94e427eda21b2081ee4255022390d3767dd)))
(k 8 17 0x4f8089526671096436576a9dc0d27d62020681e6b2672b874eed50820fb3a87f2c72ea6c260d3395c0f302c2f92e9d5aa672b9fc59ffba1261645012c855c6675d8f43606dfc0e064bf917993c74ce9b13cd5370e8658e6701dd17f8bcc72674ba9576875e8442ff00432eb01b85760552e3b5526570d8196380a36937f054dec75d9ac15190594a6cd50db1c4feb3a4c0774010e43257150ffecf324f9)))))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_br : ClosedState 279 (0x800021000500000000000000000000000000000000, 0x42158400a84200000000000000000000000000000) :=
  (br 102
(br 119
(br 161
(k 6 13 0x9fb44b5d3ac32242a9d0703e049d862ba1a7c061396434e6650bc0391152682a538a3103c06a1a541e1d152b)
(br 125
(k 7 15 0xd45c8f8584c06d13c80ff168a92b0fcca55d4fbd8061b1587e60d87f7d2e76059661facb8680a2b0ae5cf222124889d8613958274894c911505a84561a2e1a2272f058684b17028ac4424f20e038d5721109dde0d088feea53e0f886c4c1e1586a058308848110683a39482f0d8582986859e5860f03cac53720d82fab3cbc1c3e76024ac8f1a0201c6a56899d)
(br 188
(k 8 14 0x160f0bfd176780d938e8fc2c029f218981da921b3c3a136f80c7f52431507421c5072c51f0fcee730089dc8583da256174575207c8e9a01098e47e0ff85a7c1e1a0ba2b2da94f81f1619a48eb3269a2d7108fd029607fdaa07098fc9c269d8081ff0d0b0263a258590c5e7408975ab52271aa2e5d06b145e29d019be1ff37cac17eaf436df5d62b56a44c8e3f01b6fa3b0c278a1f88e1b02d28bf2bb3e0f29)
(br 197
(k 8 15 0x150d24706c8ae49a07a84c4e5e4090362069cd2c7e1c4258e0d025862acf11ca98e4b54ae4a425ae49c1a9126ceae8131d0041329ac85ea115951181a83a36d14b008224e1f5119cc242ca593437888c9e742c0580f645ac70680b47d99ea18b8c06913f0171281068d406914b3571e5c9119eadb078460d5784c3e21fb01a912cb7c255e96c71d15f22eaa4961f0903c7e8e5205816694b0e2a9068b42d35233a2e11b441edf1cc0f8848f8c1691a444fa2df0903c12db032e7547edb77b7cba0a4b09c361d0ec047c0639e88342c2f2a48c638485fea96dea94c5d05ea73168485898398492bb64691549c40bed42a916919642c2e0d9d2b)
(br 98
(k 7 16 0xaf74ba243625929c424131580c053a2e94856170be20f138fc961729531c45e1c9c4ea9d1594c5c2a3b274a40f0583ee17da3424f62e751d854524a2206a129d171d854317b054260f189482771054aa155c95078ba524e82c2a2f721fa9400928250d82e951aeb17278ac45fabad2a0105c9e2391513e60f29004522b4e8851589db7d6350992975cc4ccb814361f3b0d)
(k 7 18 0x18e2e435897405638d412d2262423504e26af2e058e804243b024150b7b05c74025607854018adc84486532bca952548b952120f2902c533a1e40be4567923aeb141f5df0e95d8e1203dc625d26a74591d8043ea16027c63fe31fc53a8647698483db60fa87f1268594d721d1703ea1238483ca6521481662019586a22473c92a032183d4c2b6c97403299e5872b722a2f7))))))
(br 125
(br 99
(k 7 15 0x2f17d9c5163e3503eea71fa94b41f59a2d4b8e2104c350f99d45aa52ab1c3d22c7a1f3058b2154716b1c25ec13b0cca132b238551fa94721a2e468170b1f65954b60314a0f7179a84856f20e17cd8e353a86a0aa5759952f167d059641fb3a9f8690753b1c62aa1688b0706ac9d4471e8bad88f9219b16c1f3aa9d8ee2a9108fc0f548845cc7055368e322b29)
(br 91
(k 7 12 0x5d158bcec4612171a62b0d0a66c16179d08e1a293c85ee42b3c8a84e1b0ac2f3656153c8a4ea0f11c2a7917b90e639913a904092b26c5e7405cba125307cdc5ad8412f23c6c4b938acf37229c58f8078964ea4114cd94cf223c427695982ef3721b3f)
(k 8 16 0x1cc2a5d9b51848aca359a34aa5b1ea9e74326a019133a4ec589b46a3942972d609056c1723e7512b90aaa85623dc9047c02745124153ce854849b1b2f01fe090d46d7247379a645aa775964ea290d4823d191642e19208ac430c8a50a750793cc432e69f3d6c9a65528fc2e86528ec6c82755c90cd8cd0c96cb9c30a4847b373a11e6c9b1b17ae4ea1786c8226904361bdf454eb9eb27452ea42058ac2b06938272b20b1cbc2b1b1f7b1a475cd16a9c521ea3c5ea70a47a47b91d8fb2c0414508062b09c567961c5cb848a41aaa8c40a219b00a593a8acca293f0125c7a890d52e13058bcc70595aa8064b4fb4484213f9d87)))
(br 113
(br 99
(k 6 13 0x5c4af605cea3c1a26d3a2e23078df6178f2e20b08d24252a3d05e5b3885e4b09328f8d4650fcff2430924f18351f858181e77248fc9702014ac0627360b87f9250980e24523dad75)
(br 155
(k 4 8 0xcaf6160f4f8a52aea15)
(br 151
(k 6 9 0x1344d05134bc25848ca4d17430689a05a68bdc1a8f24a1c48389972c061bcdc4ca5d09e5b08898f049c4ca5e57a241)
(br 135
(k 8 15 0x4fe86a3f09328ac7c2605894264d01c487a1e8bdd766a3d2c9d4caf6049283e651940e6d1e3a964968f1eca8350c1d69c0d420a4ac06272203a074e0169212174181ff120b9e8d8190c47f253bb032628d018bcaad23bc0f5258483fc17dc3a7b0a8482a1f1794b88708a88c960f2905c18161d3e8259544eb348d684c94f6129265d10622769308f42f015253ec48f45ec24483ffb418d8a24ca561341)
(k 8 20 0x1f8874b63689538131d04a574412403135782474032594e8a553662350525600cb6cf2b1305bad0d2e28f7b329582c54311f0463a75c51c56407958f41213299f5da820a85c654338c03cc9c27061f716a8bd4212298590cca106120be31709e69a29753ac0ff2840ff348fc9ee2788092b349840600d76068c4fdc78d826958aa045283361885e05e8c6d1e56410bff178d90456171d8905)))))
(br 133
(k 8 24 0xd8f03524fa2904a0c07049f6f4ca810567d1cde81cfcb6570461207b2e27091581cfcae5b8b0bc1cc7e1257271594d23162915d12970736fac434161d2bb49381a06a055ce65f3a29c2a5d1d88c241786874641045512131d1a9f54abb1cab96ef4f24a06824325b208b4ad6f96ec426753d80d660b0de63f2dae8f4252a214f52a29710a47a011f9694c159482e0ccb7a612cc0ea5c7f7a2b0d8f4242b418b408f94e3b0d8d47a1d0085e539a9a404958c734b64e8161553e5b88621b0554b1ea71eb0aa92e0a412d22f099394c97448dee30aa8124e563e8ed16362bc275262ae9505)
(br 151
(k 0 0 0x0)
(br 135
(br 105
(k 6 14 0x7402073284ab67d01ae13e9cd4a230b45826822b178bdc1623068f40b4920a2c24ca3d8244a07068baa85d0903e12830fa83e03568f4546a8480f71eb0ac9942b290b90e17073f)
(k 8 16 0x4496cbc89270d0086a1aad9de6c7611d13820b1d0126a1d88c0d1720898611d2e85d0a011041c150387f70a85c343a6a8e2085e25543509239299aac5d67d08aec3a2d890126a1d2089a955c130481217089f876650b8fc9baf04a6e8c44262329c58a61711b283d2b5a8f071e95c173a96432534d936534a812714d94d66ae3d17b834230342a350094dcc7e571ec59951e864a8042e290f4621e849361a2900b99692a0789cb60d01cd859ae84a4ee6571f8493604a6d5c0e3f1705c013f2d80ff7329471f))
(k 8 18 0x41168645e639c4ae972d83f1c96c1e177903ecc2349a8c32e0f7233c82e6712d856f62d4b81589e746073da3c6d2e23a3cf45a4161056821b9529cca83208c714d09699e3d238ca4e41713f050a40e3b6382904ba8565a253f11035598f4822a657585c4a1a2e8c5060dacdda6279158abac0c03ecc2079b46844d4070b8359e2570858f4248529a3432959355a03a9a04540946ba8f4040b0f416092332b1c1d1707ed541e81fa075691c6a419b1183e61a978c32095a685d619dc7a2b1184bcb981e8d87a8f36250622a2b4083d043aaf1689)))))))
(br 82
(br 166
(br 119
(k 8 22 0xf24ebd1a9b8975f128b4f2632b012c807987f6be7155056aa5918912a12ccf2271182ab5009f9280b2e5a0b8f2562f3346a0301fa3501375f1101383f46a79370f297679d8bcac05d61bb3ce217d3a355439014ac5e4116d589d4fc8b47192d5626353ca74462725ab5765c2723caac6847971154ea5e010d5026e4e8dc06792b11830153daecf964ab815991a2535c4a022f559682d2c978aa594e8b80407d966350150a74dd7c812cc5e813762a08684b0232ea5d94eaa45c27b9e4ac6e2a81476e23d9680a0d59d62a502a745a6eab4157)
(br 115
(br 120
(k 6 11 0x38e69e45a6aa707d0e5502e89ab2da287248bc4f36704e7935415890e2f2090e2d028469ccb07ef45e11244acd6541ed5a1c2219cacea11359d)
(br 134
(k 6 9 0x6767118ce5e4e3115a9c5e5a870280e1f39ab3a8752d2a96ef414d993aa1a72f89c11a58a44e753511)
(br 169
(k 8 13 0x76a56e8769d1929d8e1f12b4405af6e808be76e3ab4233b50d5a9fc31a80bb44a00a1ac4fc1fe189c8623c32389c949f291f4a84c4408b3dc23588cfba6b8bfd8617e42f368a180832c39513fab5338a446c3118a5ae9f2d3a90c44aa4af211c654a112d904755a8a441af11b74052a5dbd02202cb4e8f2012fc53ee12a96e9c27dc72023e0bdcad09ac486232d249283fb2f801c31f41ab)
(br 176
(k 7 13 0x1f5e894a729ef58f47a78a5381b750756810d39f6ba34b42185445bb8e41c8d0e1886c30945383f444beab5d155562f0bc8a0ecc2d345be0ff5887c46969a3165f41ae8b3b50990d069fc304686c74feb938aa8d13edf69271160e2500926f403a589c44d45555af56691122836e87eac53c892ef74c12c7dbb56bdc341)
(br 197
(k 7 12 0xec33c64052f27158aa5b1c906ac3368cd446743916b2dba25a8c56539dabcc48f66489a9074c9103ec48cfa04f215a715f603409047f0c48d391d1ab1d7012d4228108c274e4891c4bd15d95)
(k 8 17 0x951f3a8e43f16e974d1344ac8e03872024ed222c8247074ab7447bb0c5202f22c54e27008fb745180bade8526ea341c82aa4ff0081ee551d96c96d90263f107dd5e4a03dcaa4ba7248c38b6e8a702e183fa4b2d10f1c9247a12f89647dbb4ad5f2c486920503e49c4b0924e4b76a2c1c07f52c4f8e75350ffa63153a6b5b13a89c0798be1f5d01aa51de44312a466ba19691d628b2487685f4c0be9ac41f2c647258a49205b32f80fa85cb5164913e5a8b03e69c25ef91c0fd5f11d423e4e0a4d2234a9692b0e5b06f1750381f55a85cb4943f8d381a5ae3fd58a3404b4054a5ae5a0bcb48e07badb3d4639338ec1d7de45b0ecb679d314827b9ceb9d4b3139d7352a6a2fb11))))))
(br 123
(br 120
(k 4 6 0x5392e0a3251cb92414f256218b2823d1f)
(br 109
(k 8 14 0xfc49b7910d86af414191e27c321a8f15e19e5078a4797507662e936831662cba2bc312a598f4dbc9361bdd9a07dc5a081807d97c0f72d1c984d25fd32c88c03af9870cb3bd03ec3bec87e239758b09c5916c783502835d284956183e31e134da0c4e5617434f24a1f70f2461862c722d435896243410989ca11780476298f0e4414a8ac4e762d83c105f5d61c58433b38d3e632e90d625a611914f86b113ec9612f0d04943381f18b2dbd3d)
(k 8 15 0x494381d3a029641fb539d41ec7b64f65f40d0ae803a705f74b9ea742a224110f2e30a1d973611078b27405209266c26039a69f2d24a8403f53bda13410d29c634f9683f5490978682b13d2501f66197e74260303e2f25625d424109925021a25c0d4209c8695d507c5433a3cb1c930222196be69c3138940fb0c31148a9e0d829b21cb936820a0fe406a7028926321b35058649030289c269d9b16616cb97e562d30e504cb07d8683858a5cb69cbe2c524824a41a5c820a7a3212819179c87e2491282a7425810964e973c85f9d52868ba6ec58bd4f1e0e16691252fcea95360547a0d04191287fd413d55)))
(br 125
(k 8 17 0xe45223cac7c010380e30cc3df7903f47a358b09d2e671e9645dbe2744a5c3ee710980c6a562f1f0061fb3c8b4072cc543d23e3c580e2e7209f34f20d4ad163d3c8af54766bda5c5a22c0f71787dd6abb1a807b8b43f2520eb622d70ac5e1f03fc8b238564b9ee2cd43f0e30e6c76eb3885b1acd8345f160e1ecd43e0ad6a6a89cd05d367947538f22b27e2413035280ff8a5ae0f7179a4d41c455426c2ecdce979a87a00c9b4335538537689cd09cf2894706707e51a1f701fa29bb012243ebb9703e6bb56bb66cb4cb2489d86311580ccb18abc3f513b0c560397004a4c39bc71106aed508fc45190da63777c5fed203158d2c723888a4053a2f0ac6a299b0519)
(k 8 20 0x6088d861358a9e2db2490d07ec9c0f71581c0f9248a586a73bcd844ea2d4485f60fba9576148ea3a95b1cb51e81c9444610190e01c101f2113d338d50641551783d4ba1c146aae155c45e5906aaa5b2c8b8043341f35a775080e1301c7958642b009c4b44b7a21c4b53d9a0421de41bda17b8178c264705ceac73d1d4d44446a1c0aa7751a8f40443cda0d1e01088320ad2e1f917ae9a8ecce11c44c2413d11aac58f861104345671418f51e293c869bd09623bd24a0435222b1e8a4f24a1743417fc7823891385fe563d05550e23543de905023912e56310557d1)))))
(br 164
(br 182
(k 7 15 0x1b97c2fd448a9585f97180c6a26471a225139b8fd6626031191c13251589e2c098885f22a92f5c8ebe1a5a9a61a6353044f2533d14eaa89096ca59389540511b0cdc447b3a2c8e55c270d4274708cf4263ea54e87a0392e22aa05044657c438d4ea391f579b)
(k 8 19 0x4eaa8a5a25717899c1912a7536298d09d14afaf434f6b62b844b60cf1a267086838233a01cf2971694d12931138929f84e8cafa4d4a0d66c3e12a74dc2fca746eae709c554688d7659c0a27ca1c0f138aa95c4ee18bcf2312b9b8bfc99688529d189b87fdf4bd68834ae2d0964c1ff7b18e3ed14ea941a408351a8b00db340ab4457a4a83370a5369d5f5b2744a53068960b4564a1589c1d066e892246a3753894eb265f110dd5c4c94a26f4fd8c11e62923835bafa6e55609ed2657d7))
(br 156
(br 110
(k 7 16 0x351b56110c9c44e8bedde2749fa1a3f11f8223a8459e046741ffd3419c6ad725f52aaceaa746838947a71375e86f51ccf441d597c251b9e832bd4727e84c39a384d74e23f106f31297c44fd8c0fa8568f128dc8c1a9da9)
(br 118
(k 7 15 0x138f412e1934eac74ee1d089c2b70cbe67a051a889720b58cf4aef20440a2a0d0f904c41e46a6391e8445744b3606a07e9e4449a313715af93a254ae88560eb5383542c6ad111a95cb4c27537bd)
(br 134
(k 6 10 0xac2bab07c4c2151e906acbed11f0bd0ea9138f4835602a5f9a3572d02a6406d380a6a0293a8444dc118bd3b6a910acf23b5099c3e37d11e45e1b8286e6a2388822e29bdb55)
(k 8 15 0x1cc112d4e23f132aa554ae03ed16d9695427f95dec0f3011356881c4a7937d9275a2cac613dc3d119b9ce55f44e92a0c23b20113fce6128dc0e3207e22fb099547d8c5d1b894119da90f406822ab3d4e9b9cc3d034ca6ed155636bbe8e611904e60ec0225c70389fa41ab0d4e6be18e8aa555ec3fe0c80503cb81f6a11e87a8209a84821f4f65a2f2081d9c41951fab11ee558142232be3441422ae0322f26b28021a5a5754807fc04ae1b2a194eac517a9d042f3508825438a8bde4a7438054a250883fc0a8f46a02a5128bd634416880e010c894a31156a749fe350f5562f5c84bae1294e7a79110d40fb9d2d7d379f))))
(br 172
(br 146
(k 6 11 0x1728d208bc5828f2188633562bc4163488bc49a06a19531e6e419051b262a41f99b29af5268d10c9a53013f)
(br 141
(k 7 14 0x9c58ac4ac12d23a341fb0b482259f006c34d23a18089a03ed2e0e3ca3b1c7a204c22b051aa0aa8bc05439f4f62f1a91c2f0ed2e0a591aa0ab8479f6c89a86e63e05f606731cd54ae1040c7a730f45fefa2bd481ccb47d42f2411ecf8831e064f4d230c06a9e3348f80a17e8f57a694109a1d58208f41405320ac4554b22f0bc411e828f23d11195f)
(br 161
(k 8 21 0x1c6c5117a6193107caa9a86064626e7b0fa5d16935ecf9120348acd8608756c518e1b1817cc8b443e0396c5a05669ba4d561fd30be4c455a4cc57b86899f2cc0c4dd2e17caf70c0f91aa267d3419d70d00a7e9305e1c69c768d16b0c3e026e2a8e542059355cfb5e0c97028d526bd0d23e1582d58fa35375701f1b97c8c33567a0f97a0e672683f75587c9abd9f03eab69db8f)
(k 8 17 0x3ff8146abe22936b95c93bd0b9791fab6887318a2ead7a599bb4526892f8d489000c5f7c6be17e8894da2f20c954ba29a258ee437344c63cac1c17c6ec362cfaa486893100723a457d7a45d58c35eb7704fa351e9b92fa213ea08c69b85ea893dc9cf8625e934dcfa7e0ca2cbd0b4dd26894d430d0fc1db2a442fd09b44b109892c309934441a91689fa3433520dd351663329ab8d76491b8b526638c77c26891168912ab68a99161a86560229a258a2c5be2253796886ed145a447d08cb58e47219b85756931129b45e57ac62982d3749a68685d29b35a2f27a1325))))
(br 176
(br 182
(k 8 19 0xb626b4d86351e9b8627e68ab85b15ad427ab68ce8f464b109a6c9a59a2674b344838f57c2e95da6262a6cd34073bad40f35488c94065f00c65a7560ad55be5f43e88147e099b12748b48462258d5b4cde747188c225f0c8deadbe3f3d8b0d12fce8b67a574487c8cce2dacc783dab5e97a931eaafb419ef3a1369866acae3f02862c339934a63f1617cc5378a018c52211e9934e657619b88f32b41)
(br 198
(k 8 19 0x5e81f11f17dcc07dbbd0649191ae02073768a4c2f189a64b8fee051becbe57b55d07c42db98d4ae19029be6e44a35e2c2f962a080f96b888d4ae2f5a96b4c0e5489c5e8391209a6550288f54ba8464b646814ae372d86506ac1daa96c671939af841252f8b54d088fcdce72615c9da7a33a2a4dcb6734d832be93315a6b52089d88d7489cc6503fa46736ba6ae40fb37045660fea0e4c115f4db4407f495377a12413bd4d91b5d051c472ae7415cdc3356bd41689e8194eaf8fcae0bccba579389)
(br 138
(k 4 5 0x36d541fb16d587a4701c8e31db37)
(br 134
(k 6 12 0x5b4cad446651545b1b9943f61546ed107ec8c3f207ab238fcbed11b86eafc20626e18aa87ed59c4159db08cb2d195)
(k 8 18 0x47ce633aa84637dd546e193287ff2988c4f35a995da551fd8327332aec68d1075ea6c9d1b93a4d68b9968b2730cafad95c5707ec2bc69c3a6551fc6d4fc11cdd2e916883eae553b33e781f6070f88eee01308b4113081e2462c31907d6437733448ebd5c8652d638c8bb2654b1c32aa688c48eb13706203d58cb446511aa9ccc3189bbe8bd730964c5d528dea27eaabd87fc5c83eba6c309d4116d591d123768c080f66531660ff91cbe32d111232916887d47d732993f42d2397d66d12983cc4763aead862b14c805c207989fabd3f63143260b43f56558c49a6ed17d24d7a079804fcae4995)))))
(k 5 10 0x27c447a9921a3cdd565306a79371590c7aae15ca73e4393))))))
(br 92
(br 166
(br 115
(br 96
(br 156
(k 5 9 0x1b2485a09fac62ffaf6a81e603cc549353beaf470b49c5623489245f6388b4927a2f)
(br 174
(k 7 13 0x7922c2f31b0798fa385e6b301a058e671c647079b4cc69f150ad860ba983124930d80f0c9603cc0a4e3180de4032495836af0881e7520bdf1028209762414f83cf4c27ee3a4552230d2c4ce2c41ea3e413d)
(k 8 17 0x6b3151bed0227027c96d885ee470185a87be0de28b6707ed021a10c478ab13d10c6330aec7d4e610fbabcc420d7d584a5603ee3fd2a88872111b0238e16dd0c61f94a84f96703c43ce281c2a81c128c367103ed163a49926365f30c6882aa03f437bad233984161168f7c70382c5f603ccc27917f8d50aef8f41a0b4303e82719501d2691ddcfc301f917d5c22f31cb748f71a87f96721cdd1b21cbc6703d58ac0d0585e203cd8b3ed38217d80f74197c220b3840885e60b458daccbe069ab4ee9bc48f313e620c0d5faf059bc4410685fe4f921cbfbb9fa612a9c0b23dc4ff3788bc3569aa447820734207f8beae14587fa362789c46a87dd308c23093fdba0feea63447f88d1ad32d75)))
(br 106
(k 8 14 0x16c9aed1eed0f89c1884e31dd5d81e9c1fb9a3ba4213b0d4e416697a270fbb1c623e3207983ba2900f71eb4d399a208f41ee4a03d0562291fab1825085e7ba0a80c9ea933347ca5669870c1fa1f9eed0ea85e60322d3e2a9309cf23e3d0f07d26526a81c151bfc3f3a10ae983c1631a46041ee2041503cd520dd337888b15408f43d4bba538f20f01835045b26d2257040f108f30fc81e3861bc4b153a2c543c264994828d82a0ae79aa156933879079a442f70999c1fcb7455de23c32b496ed6a83e1509b56a446ef2955)
(br 101
(k 7 14 0x11c4ee621384138d169c258c68b5e40a259253a158934e938ac7fb8a1540b4ab98ecd218b58219d5c7aa107b9823d639c8ae01f643ea9f66a2c5aea0f9d45aa103c6d5827a9d4174649150681f61f899c69573982f375d901bb2cd33c59b31a0920f7399d5a4b46c491d527b249ab84e0fc764276707e4ea07e41f8b387dd4a5a6ab64ce3d2743ef1a22469c42bdd2c16074e88e2c924155)
(br 91
(k 8 20 0x4787d446156381a7945a3d4a361fcc363566a3c447f20fc87e22f17d41e211a81f9bb0fcce2a114e36ab239e4248bccf22963a754e5f8223c420db10ac69a39e320886c11558bc1fa790fc5a64ee78670d8d63ca5540bcd828b1b15b34228f33a959e93044b43966857881f6eaa10aaec1a8b08ec8b59e07e582cf0ff42acd8d1902f30682d168f468d8e42f98c856d3459aaab494a153754a0b1b33856cd10d528f0fc41f62538aa2c6784468b59ed27183fb5389f7c8ef231d8c6207ac49c2d8d1109c56790897806a451f662750906c586a7bd0fb8aa538569207c92c4e7910d0467249e48263210bfe5d58868da1c2f9954426a2d73)
(k 8 19 0x1b0ef0fd9a53e1f028d81f717968fec3c8db3da2a513d383e5f538d41fb528b52d8e03ee3e1105fe8f5529c2f3389241f72d63b38aa2ab74e636314aa5e1b468f83e1b6e9a8b50562044b51a0b57486e62ec6aa717e59a320f8650e391aab99a222d1bb82a7338daac5ebd2d0c94a67179c845a401f223c60c1aba1aa9da46d0ee608162835a775c2c11b05a303eaebd68831a70f81464239e27cc1f3111a32078de83e79398e4bc791a884443ef2a2a88f927178ab0219e9c4356119d)))))
(br 119
(br 161
(k 6 11 0x9f13e7917e805be0f337c27df9e573a81ffb113b7c2a0117d80ff969ec341303aed420852d224884c946c00d890de46ff7886964f8a31)
(br 125
(k 6 10 0x69154361a893c97d5844b273168143e348dae805068b6acb2110d9542c1f2a86c0082b44aa9d1ac186a22792b)
(k 8 18 0x352b059d4ba1f0296405570ae554eae8745700954df09d69e4ac012ae282c5ee2bdc098e4752e7507dc4b806af3c272f089542c1aaee5c52735d1749d2764417bb3d553aa0fb440615718bece6792b102913c9a43ea0fe80c12cbdec529d5d069a11b29c3e528dd58442c39884d5762f34b443e57b21545fe750475673009542cf2149742a23399593c42b07c04ba02ab844b22e99c16aae3062ba5ab53f62c337cae9d270a8816313118131d0ab7c022f7088340d91d123a8d0a51b0981f7cae0d2515dc71462182573aa341a4a030f8146c5eba0bd423a051a95c2202844062f128d9585d0fa83ff8bec8c1a0f0b2d)))
(br 113
(br 161
(k 6 12 0xfcc759d6182f33dab0281c84e04c3349d4f4751fab0bd764944ce8143ea4a87f23a0f891a8f4262543ea0e81062137683d5a74641786c14329dc5)
(br 125
(k 6 13 0x5587c220b0fb84d356053881f310c2c8d2a81e2d371111fd54a72a74e9cc0a5e0e910f46d82d12ac221b19)
(k 8 17 0x3f7aab39a74608ca3494322f079a40613ab09623122c8b3366902d820981d58c74c1c1a4645e0ea7448f57a36094971953d5aed7a35910031506b480d148c83a7503a212aed9e2f029cd56094ea2bab02816595488816aa1906426c504eac408cc4d68392d620f0b62bb406bd224390983a9c6403b043b12c539958ae0a3615a0613408c8ac0b221ccad8a030d47aa74e8c82d0c3a8674cae054ee8a488f102a252ebb489020d44a6c0ab11cd368902ae8bc322b1b2740ba30633cbb19398aa398166c1eb4055ec8869070e954ced32b8b113a35a4c249bd408972b9d02e8857319ae5fb192c9cc73554371)))
(br 120
(k 7 14 0xf5760a14e365525158644f985e6a509a08f4752d250d82841251783617a0818f47eac6a8906c62354e85ff158c4360ba20bee225259a4316dd84495561ed4e712508aa96403ee1f360a9c6a14b88bdcab178138fe4065600cac7a0ffd107c8461ed751c1f58f1fbd)
(br 114
(k 8 19 0xd47a01112087a0b1a99c2f7319c5e3bb986d762c528907c690d87e71617ce904139e4562f8b070020f98a4363e10c65166a1580c0235058388af8321a81e2c8f2b07b54b9a34e20ea710c82493525004476686dcc3a23c0eba6a3d1fbd0e63ea54e80b39a18bf52dd255084c1a17e8ad66273cbd8e63fd1a6340b11854522b05574670134c78380063c64e60e259108cf5060ffe9b1e9283d09c588c7d06ac0271e7306ae8d8d52fa0c264e611880ff158f8f6671282b11b4838dc5891258d3be2e8692838ae81e7be3e3dbd4085e5f30ce88ff29d1)
(br 124
(k 7 19 0x368406b11b168d9690fc4945e2b45b3c01c2a81693d84c95628222c1c4a6784e0f363d01d9a1d2098d860f892c5607c9e44f366cb1d4f062d00d66af0989c8682ea0d00e07ec5a8636ac792f841ab22c560ebd2fe7841218b51b5601f7362f983a1c77bd1aba80883273c97cbc2f1581c020b1697c3a411b1f)
(br 123
(br 109
(k 8 16 0x136c307b3cba758b758b320e7aa45a8d19032f28d209798e0509f6828d168fe4152ea7c1ec38b03e45af227208cfb12e88d42271782a232ea19063c03d6202326745a6c56411789e0f0403e189c5a3d8d81a3060d1e432f8c9640307c44e364fb1ec2707eaac4460d010b11ab29f609d432253d8c30fa99d62250117d864330d9e5f71c58964a4fb149747b3a9045a250505b165dbd3d22c4a2f13e21903c45e82bd00cc38b1b14856c302c3d8a2903f23207568bd9e41011d)
(k 8 16 0x182254da1c2605596d5cf60f0982029d0367f31d7b269168042c709a65c82a153ce8cba7185c2751ca9c022d65cde08393a0fdc1ed50fe53b4600ca743cd039d49b41cf0048201f6362720c7894419bc133c8641319e8292e256c92e5989c2c561902fd37563a72e0d53c5869d95189e2794592838f46e97865d632ca727c87b82d22fb9284a0a5a02a04271362835030617b80b1f4203184d2037589f605e6a160b483c144bf5838c87a2d250d3295883cc60a563741c7b16361e814c3036747a130fa80e34828c806d980c260e1b8b411d))
(k 7 13 0xb1ee78a4cf3d83e6b2038165d712d11136314e8ae1c5e1b3acdd31989124ed2305a46c6eb05a4ac053a9b050f92e2d17a35b2113ba8d07ec053617c65eec1f04c6c8e430aa6cd4238097536cf051119))))))))
(br 174
(br 115
(br 96
(k 8 21 0x6525a08a4c7be5f438bd73aa230364ddf06e0d668b208f9725f4592c820e1792a3631ac4ca5a0749b74b14163bc8290198de40f51b07fab10198d0e56af104b12b45a6ef92a63b0c9343b1cacc69f7918636350f98d060c2938cac9a9f57b0d57722a0d0cf86232e4823e3298dba148db1c8641153d046ef3d54ae4920fec5e230d1e42306aa55e4a916e80eeed181f1a1029840e751b17f6a2e040bf572872b08e544e630b)
(k 8 16 0x2bd2a5d318ac8e0d01aba8f810583c8f8846abd9506c6686c64547a2b2911e795eb187a3510ca81d61bc958341e8bc0eaf1b10821618a8f53ea2b296903208fa291295c2b9a68c0e254701c0d6213f6527a0b4087a7d40a3d7a05d5a6474539482d021d0fb8348c1b13b1c566aac43f1814f8f48e0b1b29cae9a0fb8bd9f2a1534207a82b296eac54e63151e82c305a41f94ce1c08d84ab4a646eac7410542633d1382eac8e4d2505))
(k 8 17 0xa8ca9516458548205448f9165d004410d829a54e5de320c0534a9ca40dae06ae5c6609c9421b0ffc19251e4152a84509287c06038d8281d608c8084a60ab8075fb4074d9220a236baec09361f338045ba6c76b801951b8113acc2c770181b5c828042cf8d720a0319ed31d72168b2e9ed58478a247d4a0d5991c7a07a4726828ca08050fae48e3d195294a6d7c27d925ae892097c15c9225056b8f4544189ed01b810690e6d2aba10c360620c49588155838059b2697c6d2a16420363a0a89a1ff1bd42fd41068a41d02a3912051a834d24d5d2514c3931aa475724d0b00e82974541bc6032b93))
(br 156
(br 134
(k 8 19 0x348ad3a0a9a444642b2e9040c974062b1b07d0454db0188cba7a9dab0153a67036cb4e82a5ccfa2bd105a23eae2097c7a47088d43e1b68aa80fd62af4566507dcba1ab442223dc0a361f1d2441cce036798aed2b41f2c60f8d436e102cf87c470baea5aacf4880c7f618d225d0298af55608f546c9a17ce2672d9fa7151460706c9ad20fb89c8c27052ea392c6199e0f891b480fdd323a360a673d06a0a119d37)
(br 198
(k 8 16 0xc97477189749faa913a6ec554894465dd50a96e8c8fdc2fb019010fc46a6e9b55968a80a99404ae6e2f2eb3a9407dd5c010a86d53260f542756386eac0986b7e4c0538482492538a755f14235497dc360fbb84ebd6a53389fad501fe404360f32d1720f333d482f155af4621b03e45fe2a6e1ae012d6e8be8303e4a6d717f84ad556836a454ca322ecdc3e0fb8ab56aa455ae32bb820f8cf516b5c1f12085dad209e853eb84406053387cb4cf51531e76ac49389048405415236909956110518968ab08968c45fee1377d15f29d68a8c3e472b8052649e286893dc848eba5f7b)
(k 7 14 0x57d99ce2c6c154a9403f6c695248aa74412515994a55d002c60d23a752a0fae8943fef60215d20b6c545e20d07fc953d97754cad13bab41f1133467408504e32a7b05ee5a2a20955a21882f75d6289805374da39573a1ff0c5eb6983f61aa444283298a91c14622ff630d552b1855ba0f42a3a5563b4c5fe275ec3ff5647d77d)))
(br 176
(br 182
(k 8 15 0xbff02ab11380a6a74466ed72b8944e9b82c461786caf83260dc56025d4d9621915688bc6e2709a2404139b31166ba2b05865133a00a241d7c25a38e62a0a9b8375282c6c1b9643226570de189cc47a1cdae1100aa8146e599d8b0155655be9269dc504c2361ab8d4e6d74caf4736b86d863100aac582649101d31509989861b0327402460ab0dccdc68a582a62531347a8bc317f5c6418aefd107f5223fb39d88ab36d560fe87c402b1d30fec5446532b41)
(br 198
(br 86
(k 6 13 0x1cc3a5713abe4112a35165747b83a5493f562572e8822a95e2c7f60b2e89516ab2b87454dea2eb459447a624c6d7a254595c467300e0873350d863a2005cda25f208f8743193c7)
(k 8 17 0x133b41662232b80e9b9888d3a734db5cd1209095f759ea188de45be1f2e94c55a2b1118be370dc3a17c87c54321bb451d638e3d17d89b10ac4be62571ba050d8f6acbfae5586dcc5fe08cdc3e190175cae732d07c42d70ce955198aa44a770f48cd1730940ea345eb8da74b92f90425932497eec5315eb3cca4b4381e6230ed0298acc541786338d905ba2d1a8df62a9d0588d34dc04054147abb1c8b4261f014e81dc302f1a8b4549247014d2ea74dcd72fa6c4a414e909dc644e829dc8bd74a88d5f049d22c5aee4124c276a534dc0427c81c5a461095436e6334411f14f44552a088b552012a8652ab113318d))
(k 7 14 0x1a756212a80f128da24710bb8bf1203fa16772bac50662c6189de5448b1eac2386c9a16aae605ba6c748d591cbfae189ccbf92e81611a0c02b1d31bd427b93f4735d6305ff5d059544b5210ca8c7731bd45a1d415ca448ed12e94c651191d63a639864b58c6391da237d9344063183398b655f45d0c8465ac702d074eae80401371295433531a1ff)))
(br 178
(br 134
(k 6 10 0x119b136742a3201d7c360fe8aaa549725c0acf4c050f9685aea0a8c303098e8d90eac1ab4436b19506c57c87d5b864d1d2acaa119d37)
(br 182
(k 6 10 0x100465a6152b2980ff7b9b4c21159b00c32df17ac404dd120fcda68ee178b5c420c8dd9424ea975638e599d31d363d5594da22195)
(br 198
(k 7 11 0x321b008998842319b268940e1dab339864b269bb4526219d04a1bab4d885a32a135545ff8743756490c53a1f5f6889d492f90a4dec57bbcc4464d0c42f438c87c3a2155cd89402d58dc42d19d7d)
(br 94
(k 8 15 0x225a3b28b6b8135361b5d8e3a4d085a33a712f81f7109c4470db9cd80f10c968beab348dcaac71893a2bef0cee2f988bf123462516315537a869ab05f07110daac8445989b862abaa1086a4d5517c1d4dc09346dcc2fc994367501c36425f23eb8bfc0895675364d24a2c5f6695c8faacaa7334cdb44ca1b88512d12534675aec60bfcca250bdc9a9d688071b4eb1c31d155037362526b458e3ef607e2b94d87fe9d688dda46563e18cb1b63a6836c7d71d17881b1888ce7560db0c463126b3cdc42d195)
(k 7 16 0x39c2018b4480e9d5f27745541883863b96381c7c5fe8e80a1f2e80662375603f67217f4ca12ad24be2c4be9b2f2c9d543a62f1072240a00d24c49a752f8db448473991783eac3018443e1b26ac4e6a517885586e8562112bc265e73178b3e0c620bc0ed12b5383fe9d5f93)))))
(br 214
(k 0 0 0x0)
(br 172
(br 134
(k 6 11 0x6e31988641c6a592ac7c3605410d432570280a3e348c41f13b8dcd8820d5545eec17b08148905a6adba0154e2bab27c5a1b370fe194c9a3a118ac3fb299740de1974a94d3795)
(br 182
(k 8 16 0x2241d528b0c66c26449dc4d9095d5655458df3c266fb0c80359b474ca6d722c739b1b865a2623151662d716606137d3448c37471ea25058c1f2b8620541105278a209255a1325156e31fcb2c46734390fab5e911ab45be13629fc4c763549585f3b814e63f16f608aac7a2f8a64d2b628a64dc11f1be561362c985a0bf34398ab74dc647578671687d0534c7be3d370d54eaa020369a631e8bcdd56532f40a1b2195)
(br 198
(k 8 18 0x2d08ed163c19947a39c13d909cc4fd1a8f4365345b5cf6d1238d72394ce607996916f601548e95d8cbe22c532f86dae93c13d88b1b8bfd527b1d312b9744a26004e657088b47cbe00de40b563d094e17d60865221b219b00137834b97d368b0c8f51a552b86bb1f05ba311d338ce01f66fb28f4dcce934dee8098d1acf51560f4fe602dfd3e9aec68d2b89fd2ba34c6ca5a688025a55836dd1d339aeab02e38b4a758b1be8becbd55a2cae031183b8e93116abd70f8140263657b41)
(k 8 17 0x2aa04c6c7c3ad11be57265712aca4cbe7332aedae010f8b92af5f1552ad0f958e6a131d5ad12b5d618c5498841f5412517ff165763104932a1688f90997c5fe15c65d958ab59ea59865d72f844baad07cac407b2ad1c97cca56c58459ba62317d8ca8903cdae570bf2efb2d13e65d11ab42a93d546135e8bdc721eb295ce6f6129ae05108e8d47a471b86e534491dcc5fec63983a0f48c0a6e51b98849a2f1957d))))
(k 6 13 0x8f5135869d4e84e0d4b1b3e9901426c34eb463c8610c27867a6e0ac7d3a4e8441f0d8f63c866eae0e95c4e2f12b0d5a532083b3a43ab0f44f100515c1f7269be09ed058b3e4321))))))))
(br 87
(br 172
(br 115
(br 96
(k 7 15 0x7d2de98f3ae0f05934188af4c526784e993452488785f657ad9f69c5b1360c7c74860d43e470d43e1f06638b56c867d110b42696a8d7a879f184524d08be8030ea0b745a8730a056c3b43e82355e8455681d36ba8c2434350f33e95319f4a49a2ac5382052f99456af0fb9)
(br 146
(k 7 14 0xaf0bec9add191e5da41579c98e478fc4865ee08bb5ed2110e41b7d4c9f532390bf50e1e1ac787dc1363df50fc243233743b520daac1408eea340a339a55a07aabed446d548ac43c74578c845565acf31d4e721209e61789359efa4373)
(br 156
(k 7 13 0x9078353e7d05ea5a38ad89a07a8ac23028786ff029ce7ccd0840b1e497d2d8b43e2438143a21e3d72aa0fc442d707a1df4b61fb126cd23dc5b28d1d00a354386e3cf2aa5747aacf3820946b64b416a8ecc0b32399579a2d43845aefa1c5c20eb6599e572050fa7)
(br 106
(k 8 17 0x1a06d7a1106a7f743e1f72098cf2070824fb7101e23933b481f908e7d39ba71b109036111685cc446057d0e20390a9eac222d5b2bc2ba92441fd159e42d1b1084904478b4243483cebd6a2b54918362167aac1453d5af48e4116adae43c0f84814bd046059109f6620fa70fa093e091899c6d5c235694f3e4988472bd3883cb6820195aa42d16ea434169a4983f6078245a3618a7c168da4d8c169888c4c1a4da7d719efa5b1e457ae0bc7)
(k 7 13 0xe2192bcf98c4306df5327131154573909078ba35ce65b7d0c8e45b07b3d0582a70bed1aaf1903c4721242159245a6219018241697fb502b7a61886f5c7255094c8e6037d468ac2b5b1f71d7434556799c727d01247196e9aa635aadb3c721e11a32392a84aec781e8fb907)))))
(br 119
(k 8 18 0x5a1d00d661340a26e4424119482ae008b404f1474be2fa0ca402f6169290441418ba5b1b3e23dc01c883e32207aacc1fd3ce28aa595d3443e56014fc18031880474720e69c224700a253f064486c7235118ad5cb41301eb8a31412f9662e96904be810d090948204908121a049ed5c2b310caae21ad0ac4d0c2b1284aca5f2055e172f8a45625ad0065695448ae1225390952aba410f)
(br 123
(k 8 20 0x5c8a4ed63a2c863e04d820105118b6535a96ee4fa7b03c4020a5aa103b1cad0b81a4463ca83604872e1fd09406d8a9c16d88065c5384cfab60b5f1c838530bf41a651c928b13e8e4b51e6597051a6913984a541aaf8112243e309b4e84e334a9cd3568390c7c2db9b338ca7148e8323d8944f88c0f1c863f3617eae5062bd5722fe8911ce98e906b6550fb1e05e405cd20b398fa18d2af0be4565301903ed33c61f35897d4e0617e829a758d98e148d3ac44c0b390707416e30ba129531c88e6048425568e45f3b4565fe305162434faccf265e31f26c425f17cd23e0503014be2611994c6038141)
(br 113
(k 8 16 0x66aa7bd02a0421c1af6250f881a090cd8a9d2a12a9bbd0681b140d1301a5326b8cac4b121f34303a7389016fa26c4958a536f63082712ad1d4a8af2e0aa70143a39016254f0236b901b13019583e2794894e491243412698061b01f213c618d799492319944d72566b96c1e9f29ed486a7120e44c0a2ece44a350ecc86405119b073b536ad0659b030364dc53546f51cf180cad5a0a2bd66838909dea05043643617dd588e8e43e538340643191eca62915b2d3261711d6532e959840f1e6520aa8822557054381d43e783ea9f068392e84cd43ab13481a9ef45381d1)
(br 125
(k 7 20 0xf67d1481a29159129723dc81c0417c4a66b94c07125679071691c9a5983e2522291079071a91ee5160d4acfa2202b6990a7cd638f20e29111e48f72aa0880a2683ca62d1104c5a3523dc8081f1a88a45a205438c4a464d7134d2d77b1762d02a6444a4927323c1c6c8206c4572490194cf2419b)
(k 8 15 0x1e4251362d0e021b1f50eb91a8f620988711ca086c162d5cb655449125381c1f3550743f98e4d4b34ba2eed4eae9b01c1103ae4d5429766886072381ea1159a0e247ca750a243e072196cca049051e2b55078dde81a532e81a418a4ba0d09218c8f623ded4e36012d2291d34bd82f397038e63cbaa727d4c141f06a0c877a8155079620ad049516dd5386c873125c418790caca6209886c4195a9ca71e0a8157d1))))))
(br 182
(br 183
(k 4 10 0x1583d5231638389516ab00cad2a9b0b)
(br 141
(k 7 13 0x30f89d561095c8b398f85f10904150e35c5248cf0c8841dd60c8e4821b1f05e61b3d8b55c1606124fd08153e32ad5e87d5634c2d3e492105d5cca262eb14261701542322d8ba1fd84b98271a8fa1d5d1c0ac64d42709d6eac5d0b9f5320d4f994164d219d)
(br 120
(k 7 15 0x7e61358924ced511207988dae1a8218c8c0a068ba561116814931206d89ae415692562d513252f42d164493956958c4ab258c714595db51646a92d120815825516928b21f7b231a3b205608c80a1eda6e2132c8bdcd15e86cb45c6e120283eb50c965d6121395)
(br 134
(k 7 18 0x3ac17a8fee2b010699daad27503f6d55d19718ba3aa2c951c85ea755d4bb503e022d75918013387ead64249a0286cbac52f8dc2584aa5620595472cc4b2d4ac4e910b7ac24c503b5516eb23268bed1599d274672117556242cac42fb6a89c2462e30c4e317c99e7d2caeda9342c44ce83c466365)
(k 8 18 0x17b9244e0fb3d7dae931b848b62d8d4dd133a19cac892d814e2ad32ce93a2638c06371ccc4ac2e0bb5ccaab9d0b05c05711cd6a39ae93f43988d7694132d524be670b9c8735f129d409b4d3aea92b6275252e08a746a695f1909026036b8c88d045a80e252e190f1041e2395210115d69b5c9a010d83cdc158b9ccb2259329c4a048c8e52637ab344268959957ae03f4425539bd81656375b55a4c6e056089c569107fb1b8b356c7cf1cd542dd7090702c05088dcc4041e4d17421ab158569a899d5f19c9f098ca25ae2474c9ab307b5d13da59b5f14568204ef4064d07c40f884d7c820080ebe1102aa81319ab0910702aaa9c6c4d59974260f1f8b0d)))))
(br 192
(br 166
(br 134
(k 7 13 0x2900a371096dd48e2d9b4a92dba9719d5006be612584ecf0296cdc374ea8cf7578a06dd4755b168ea714b8e40f7028c9541c5eab97cb65502b21073091d7a3312021074aa6c8ea71914b89ec723e038e40725d6ead7a1b2b9ecab1f59)
(br 120
(k 6 15 0x25089086c45269140847111f43926365892bd9543a88c2fb25524c3ef6953925c3eb12ac6eb107c80f757c6b04640a3d8aa7b1b8b9d44e8444bb28d197121d26ab1ba6d7a5a59)
(k 8 16 0x1f1664d2aab1b8beab9d2240a795985b26ab0f8dd3a222752c913cc08b5273cd5836b74e0f96ca508a9d1a911c96d5409c456dae39aa98a329d5f17c64e6810d96b3d4a550be2367839c8beb66e01dc76617ece45a7564ec486f32c894392c894b64c347319ebe6143a8e940a251ccce297106d82972ac224a09727e8fe20d46ec83e41c644b53a740fbda968c9305ee9d5387dd4ce19d901cf6be723a8320e294b9125793f45297711a60fd8b9cc52195f41ad9080e0184c44028881fa795d80c653abd4089d27ab08e322c8d9ec0713d58f9021f4e81c00d7c6a0e810fad80e811a87c0a9d39219b)))
(br 156
(k 7 14 0x1d421f6392d7da2bd27cb68f3749823a6ca6d1637d09b0f9b1d8c5af606d36d30ffd486e937d249ed069b018daac1fd106497d2159cf93ed323ad453631bb1d6c4c028c96673029ba6da25f1360ad7219d)
(br 174
(k 6 9 0x37b9489e4810d239261a7948c082c8e4a2c484161e436be67479b34502d50dc42d1055483f32395)
(br 164
(k 5 12 0x3418daa4da2a6b31b899263756b46040644ceb184b0ff9a6ad23b6daab69da9)
(k 8 17 0x15c26d14ecf9ab1e1368e7318b1ad4319513b1273638c459169cc5516bdd498d9e7b63a4c3ee605548c6543fe2c89a8ec748ad56c1ba6b5c054dad4cf74a89b2d2497d166225130c44b12d10220537688844d6b8ca26767c0c884ab3a3115cb7121f8f0d5881a954e8b507d4cac739399645e29b168421f558145a5f29c3fe5906d8ed116aac0d0e6be2d1b9657b72c7072b17d12d13456a433a19cdc4255b45cc622d24ca95681028363102a7484d21f9b7d0279d4daa41a32a5119265a950340d11aa8b536f668b1cab109a43f36751344e0d41a245a499d7d9f0bea230dd3aabc512a33aa1f27624aa598f0b)))))
(br 202
(br 110
(k 7 14 0x81164591dd313f552118ac8fae1fda243e5909f22ce7b18c4b10ccfe985f66912c362ae7c0acc4087ec1f511c5c2d190946e310da271f5c2504c061f41638ad4c3406abd1e63968e3ed0f88506ac172fb1e25165ca38168ec09b817212b0f)
(br 174
(k 7 16 0x23ce39b068ac52071297c227920a2d368e0d022530d4da2e04164606d670202f227911b48e8ae219b1583e794d9481820c0d597c420b864526e0a01b26c70c86c6e8b812390457ae1062e34a0ae4842fcc3483265f89)
(br 134
(k 7 20 0x219d29b44b20fd4475e86c8c81892a85b56a9815aa7d16d12386d12bd138ada468c086d5c6210464ae2d2faacaa2b45a9868890fda8c6ca4e91964192c9942c9bd48f4c4da554a3921558ddd408a05525f1916aacaaa61601b54212bb54aac52326c1543f69d259b91844bec51546e0a8e3129)
(br 198
(k 7 14 0x15caba69d1398bae57298ca0fd863ba32a51686846193aa945a16169d54a532cc269d0d0b48ca49b31b842d0666cc4ea1ffa744655912476900f33111a245a19d31565f27c88e1b188bec192dd715ead14499446a608e755c3439a386e464d88283134e86826ca53297d15c0fda246213298dcae1a27556214181f20fd8694cca0b714be4631298d)
(k 8 18 0x631685ee471d2ceb8cacf2981e21a26ce6d125b18cad71894c4c730cce94ac40429f50d85d124e53158c435626b8b53a17c41c42bd2766c89188caa67309f2238b75ce63117f86b186e0fb88dc29d2fa6d560fa743ff2faad360d08dc3a6188158e59398bff3cab5e9724e231584f3a9b6902d9b398dc0e17d8dea1ff8bc5d4310fab5562736309b1c659d09e6561ff97c13188ac3447ae39b1c1398da88d4c2c5333ca6370b0de6461fdca86e5715ac6232094c1a0dc0f5298375d944c17b8dc6ad11099421d79d297d)))))
(br 72
(br 178
(k 8 17 0x31c1a175a9ae4d4ea541a1ff0b5164d836d493c706efa75739f156ea10eb8b424371085d361e2ad262106c17db67874d56127d548b526ea4d2987d21015526e9b0fb507fc1f901e3eb5d8d520d268e91636ab38af74c3923eb83cea2d094da745c0789cdc3e5344935269bc727e8ab1d49ae5362d5ed4a420848c2ff5cb1c1f5d31ec9d63a55f45a9339ba87349bdb1c93954ea6d34950843b6ac74d87b5c1084a6d262e2f104d4e9094d560107918344fd8f)
(br 174
(k 7 15 0x35c8f2fead080111949047c8f073708cbec703c58572f81ca5362e2b8b4025b6383a5717022028f2ba8ca7171d33b84ea39638041c3900b1c821b3c8f9ba2c24a30080c1a792359aa4ea63339b8489e474dd26d54d8ba2e04c705a0e1075e0d9351885aa5b1d1708c2bf694ed406c72b89)
(br 164
(k 8 16 0x9db507ec12c529d8d1d5297c3fe0683f61aa2c36477b1b84fd5797c1a2ff5b3387255d53af4c2d1789ee0c1ff122036bb3c745f69b0b42fb3dab8212a85aae9b2705e24703b53444799da967bd32bad522b30d16c5a752d5024093f55c262903cea424fa0a6d716be87fc4e87406bd1b88436268940ad82d688e96c72555a8489d0189c240d59c4a04a64fd05a6baa848af1207fe040ff93b5a262f163)
(br 176
(k 7 16 0x1ff3bf158e670908d373384cfaa41fec249a17f95c1f116848922d2bce8c67d121354da94c526b8c437e819ae1f544ad5520929a049fa1fd53e3118c3fe2267cae53b505e61f508dae120f318eaa048fa04af162b)
(br 166
(k 8 19 0x751b4e93a8925abb5c841f0284c924789221478e814020e2f96b1eaccf16a343e5b009af063380e1f296b8e8bf52da9407290fedae7321384ce4703ec52907d58caa258ea5b2a97e41fb238f2746a148fa055cd70fecae29133703e22741f100b1f143f0613314260615ca417fb9817d81a249fac7ef00f883fa2fb0bf49d0bdc02ef68a560c8c011305a5f4491d7a444fdd50aa4201156370f9485f23a0183e2220be43f3620c7d5d136a2f48c429b3ab5c374ea241fb029c55cea2db500b5c9fa736396d8c573a9cc0f93abe910bde0ca6a4acd500c72a50e83ccc7d32ada4ead78b)
(k 6 17 0x2fdc59f4798a2b8bf8a036888566c60ae013762a0e7c5c95c5b8f372e536932be2b1a394c0e5f2086da2930fb189162dc9b94c8fb13136231b8994c8fba91594a2d1281))))))
(br 62
(br 212
(br 174
(k 7 12 0x5881b022fd7b47f10ba6d03aa254dec51646346bef556112ca4e541a4994a6c0c0cc5883792089eacd140a9485263342f3409d7543e09f341c066e120de075c2f8af404c9b457ad51789)
(k 8 15 0xc51e1a2312a34166068918b5c64466507fc356a018bed149a38c469ad875a2d7188dc371187d44ca4b5091b35689a056c2f11180c31d4c6eb31340a243fe2ec6063d65a5e92c62e2e11c926315917d26bd06a6c392c9c45f19d305a590d10a6c7f6d239b8449d5ac9560fe774e462c99ccbf4b9eeb4490aacb2730851f5e134d9368f108dc8c9307bb05d403f662c986d7a0d9b91b1ce63a095c27242305ba4207ba5cbe33ae00d06a7ab0648526629886a0c83b145a6e2ae0c4a37132909))
(br 222
(br 178
(k 7 14 0x3cca1ba68fa554ea549d4d24c655a8c74ce639a68e8bec1907eace6d7095e86e9a3a1ae124d5e8ebd86f3a136d5aa0ffcac18cab507d47d049cdd440bd995a465d74a839090f06c6e0dcaa7534842c9cd5655638b5ecc73e9641eb52684c74ab1bce81f2b720e63a17ed58c4360e9cc84be1cc62ea65199b)
(br 174
(k 6 13 0x2c48bd10e5da8b49d99161758818cd0737090946536639684ab2121d3291e468b8101d721d32eb96c40c9af4634196c0607175c8b9212b89)
(k 8 21 0x8cb64aa707fc5f1bce9033613a0c5fc501b45660b7de0f8eaaccca2652b103ea4d98a4e81098b8250380ca4643f1a7360b847314b8822351bba893eb39b1dec3d94ab8c7ab2ba4cbeb215dd43a5926c3f8ee139ef127a29d1ba2417d99e61762822735ea2fbc570fa967124e1e41c831f2c8bf6065597c5f3749b515d4a733854a732cb7dcea4997a4962ab8726e1fb04a39573983fe9f50dc57bab83fe2e8b07cae070fa9185a2d58ee27b2c8b41f5d35281284484119b418c8b5d417db1f5c110da4c0f8e8d4dd5ec42434c0fd8d5d52e325927492131babf79a20c7142108ceb44a537090b44c8cc62995)))
(br 174
(k 7 18 0x707c424b6b944f79225315ea841f78487fc2f74a87fe1042401a0f4c5a592f86a547f632632f40f50393641b18374c9bd517224ef3bc1c24ce9b4ae395621126ab0f85eec70923c2cbd49b1e24e40e47cbe2f85eed10d91c0606a9734f20e1252b348eb90e83e2b66f6a1da1ff1b84926090329)
(br 178
(k 7 13 0x842d3a964be62ab4d8a64d1093a0d10c4a6c55109887fc751baccbe4d2c875269095624750355c782ec76aeb95607ef566967389ec17639c86e932d4b4d817a9c8dc5a17b9593663a60c4846e891a81ee10a4ce4372d7506e3ac73a8be3221d709)
(k 8 17 0x589a653599546ed7708568156a745daa4717da29312807ff556c06d19d1894b18f203a6d7b22419aa0fa8bec1ff27458ac37e8dc72c71fc427ce983ea9222c1f5070fa040c03d5248e0dd9b1a0fa8e407d5242ff0b91f4c1c16948e4b3490440e9b47a11ec72734191c7f103d4c75396c72b3271f12626d42d8741f90f883fe37528b4211065627538f8d21685ffa6b30750a26d49d4480c1ff40acc5c0ff83ea112ac0e3519498dc2e52c6168b563b89ec5ba6a50dc8d68838946a429b41a24645a937506e5f1939b1f5c0f87d43a4087d82323757b101ff169ec7f6390dc2e4598a474c698e42e9627d70d09)))))
(br 212
(br 52
(k 8 19 0x9f0a71e252c8c41ff0bed1a0be4aed72cc6436cf034488c631e29ad894470ffb1a4c24d1ca61ff5a8c4d149c48c2273e1a2498d5208e7c2d88d3673028fa858d1c952f96c6e2db1834ca265233c5f17fbe8beb645a74ae1ffd48b97a416884b269503a5bdd60bacc7712c8b61bdaa05bac12ce7e998ad144a044da0513ba5589536930175902e259d3164012d86885363fb69176356e81582321bf57a109c4264ab6011b84b26ea49aac17f8e85f6389d4840152868451a59d70a9c5274d9529f490198c37232cd3e9b128dc4ca42411aa4415f15342579042e3e6e1280cbeb954c9a39262d9b84817ab68a4c17b92af24881504951b3745c09265b890f)
(br 174
(k 7 16 0x1c43e0708aa64c92a304a6c24d04f21f54c0d596c422087452217d04d3ca3ca91ee109068036a7503a05b92b8241a52c7370963a254d8feed52fad4522e4a5368e0f88546372ada2371d0917204061c87c2fd29b441abeab8b)
(k 8 20 0x11e04d073ea929a64b3354dcf2b38f5c95c6fb49a38568bfd66b626c6652944a05628b14c8b0c884625994d6cb111da3025332ace3d8cd7448e462066242653b59f0d03abf94094cd717c6e9d578356cb5178b1b545cd149926be1f4da3d2a0920d373858d3e131918c5c4bc711846315918ee263809673f4c00af4aac72ad7a2f91d0fec39cf96502b30d1663c5f0d87e6c42d20b63e11d5cd8254eb7536324231804471eea27524d118c5d8b0617cabc50b89842924e93cd8926e1a692270fda98e3c465200517e986ad26469b8e8ea8d2127c07d64dcc2e1a23d709)))
(br 178
(k 7 14 0x4f956935e8e92772408942ea50c90843364a80417aa6c3603e50273217b6e82401c13064dd400874bff6a235e86c2e0bdc2e629b7b03a7d62a6c336bbac120c174dbd8421917d83ea13a61097d369d49a55344986d942fae0ea544a9b0f)
(k 8 18 0x3ad595c36930f964261547246b30c8636a8909964ab49a6c025575a2c8d8e5898c64b3a600965363fb6907f62fc5823293008ddd46396433dfae11f255529644a718d07d48fc11cab849945f10b444f88ccab9c51b89456262480cc5234f8f6c6138bfc9f4d95c2ff1b89849487152aa9646e57136fa7112881212a9c4b2f612b1d6d8c550fed16292b8b25763164af6a122e17d2637095496c1d1199516a93185c4a9b4ac09265b890f)))))))))
(br 115
(br 105
(k 7 15 0x2b1c25c28d0caa40a7302d3584057d4c87ea7349e40a0935ce6092d0e65ac25229d1aa53a8b424751c82d4a7d50a2da4292682d4ee6110475d9c07eb845184e9ce40d04c831aa721b0809164303f3090988a3c0483c86962b09af51ec29907)
(br 99
(k 7 16 0x1f5c47213415aefa1fcc9541239a333e685271c7499d4b60a416e2995291aa752e38e446b8a9c723f93375d40455018ed390c8d2295538848434a83ce48c17fceadd65a9453b22741272a514aaa3533ae02675dd091f926cb8d01479964947a84f28b58a744e8b85452e214b7404a145a7c4637fbb4f2cb8d5b07)
(br 135
(k 7 15 0x26150926eaa3d4e7d0184cae268f9ae2a2646442a7528994b538fc9a5a41a32d948aa068a40d152582d63ae04d5c1a462a849ccb64a1681232999516cb1190781f321483e34394cb74ea232ac78383f1cd261f8d116cbc111d3869d4413d01)
(k 8 16 0x5c52070fe40a4a9d402a95081c010f2ddc90c012d90c1e1a2105c524112ac40a0ff33a054aab81c1a0b02c84552b8143f290f884048ff7147e1f10ab82c3189e7320b1c8255494551568442571547d9c4583f467a06c6a9c04b11587f2df048848e0e4ed2004010b2396f144c86ae4428fa10392d8680a3c9f294a8a93a5b2752b1a0a82a1f1f96d54a9194a8c2a353a343e021a33a563c42d29a0de6021bc6542d81d9603848c88c848e04aa4d70b54a55092503e12ce659a5332aae004b67329588b62be45602db2a95c56e45d03d3e012d948432b9545a4a12048520257953d79))))
(br 119
(br 101
(k 6 13 0x791d1686531a7624b20916a652c260ff024269d2b570ac8209550b4b104854aa3f920de809553a8845a0e01)
(k 8 19 0x4c86593a83c36950494c094eaf8b40d2e884018a879ddaeb1152a8fc4287259657a120483402a97b3990c0742c5e20f659cdb643650546727d84c3e59069cd7c018aa34e6d7410aa59b9274445a090e65a3a572083dcac12c2474aa3a9f964f6432743aca0ac253a595f2743a056ae0fdc2a13538e8d81cb4a70883ee7502af83dc5c089caf40d550e474e66b9cc3f90f2960ff309d44207dc89f13ce8a41f7158fd2a0e8288c186b83d3e3a8d1b039697c83423c8fce6673081c07eb812175e8ad5c74970240acbaf5ed5c7c10c560997571f82964c54691a0f0483f227c8e82bb9538fc14860204c560201ee129f364561e3a211171))
(br 135
(br 113
(k 7 14 0x12c06b9194924687eac2264d92a9a092489aca8f38a1932250ce253083e6f61292554951909024466529d10a10914bdf6b4d06db1490c327d50ca80613182e2195084cd8a1090fcd1213257505e627ec49152b42f13ad8c4acc3af68641ff03fc247a13410a4699b11)
(k 8 19 0x3481c2a399b1ea3c1ab92da254610d1e9a290100269cd1a5d40e2226b6412430d3364d29ae53e2903ba81e228ded7202e61482e14854cef61d71022128919044296944beab8049341fe117b0ca1d7207551f11e03c5924241341158750ac7a8cf6ba0f5ecb625b0c580c0d2354f2e2e03fcc2492b093e8568215ca81c0b010242dae81c1a65a13e80456527e0265d44b081cb63214958021d0b3eb98d83788ca654a010e9ecfa5b024092b02c8e8904b49ed0e076851a59ab454a62089b08b66917cd1a0f8a243a0eaa4487f25d041150994a1346872b09e623accd775098c9ae7204aab09620f954245db305a2eb147695725))
(br 133
(k 7 17 0x20ac5168900f299d5a4bf161f1087e6cb025094c9f6253aae5f3996c42d20a4e6100e4a83658843d825541e5f2d884ea109c45531cbab8283255028743ecb8b2b1ec1e754787fd3e9d55d2a0139864be5b12e2e9581c243b163679)
(br 113
(k 8 16 0x4b1385f25b6ba3452573a80d7227ac3817433890572d704a3da19f54b824144aa8713e9350d3a1c454fa820f999712ae50894d2d72e8fa0f1293512aeea0a16d1232550550901ae464b73a0e790b6590685d96577b4ca8407ebea54320b90c1e7d2f89c218499c39a10b864e27d9b0a42e9f3e8b2e2f60ccaba8b6134dacc9b03f215054a56d32e21b2aace5b38a345b9b190711)
(br 125
(k 8 21 0x4b29ab4b60f703fc4c8afb01aa94eb6719b691584c2c2a5b5489c92535680c56710b80b0f0996613973d94e71669ecba1700d132e9603ec3e716380cac2434c581ee7b2685ce2190e28e1301adcd80fae94e75135194c645b529d53253171f8a60f63959488806179aeca65da6c32ea47b91332e05c52aa590042e07fad889d4360569b5b00a94162299715080d84ed20f099b3a87c9b538b070f64b81d54e2153396432121f87208038a554e22d3a9641f980c02325b9b0e4b69b3a269ec1a8b26c9a02290b9740a5d41299009ee6c29a30b8d859a698ca6f67d3a8a42e2211ea701693a8031f9cd936361c54e75dd11190e2220545222737b5b05)
(k 7 17 0xd2973083f67d508bee47883e61b11eb61938888950e9a07e9f4ea0fba1c4a07f81ce25306f32b098f4a675468a60e020121f97b09a2a65013e812ea22038f6071582d740b5326aa803955c20789ee6c3a1253009d407cc0535ce2cae89)))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_bb : ClosedState 279 (0x21000500000000000000000000000000000000, 0x842158400a84200000000000000000000000000000) :=
  (br 172
(br 97
(br 155
(br 135
(k 7 14 0x95136271585cfc329703336ae0a009cc320f88bd2e0e06a7c851c83476550b9940c3a1394c03fd44ce23d50a56514fa78a4cf823b712149a631493cbc05420099a138999402a2e72621)
(br 119
(br 171
(k 8 14 0x3fa79169941aa2305ed5411d52b845748260e87934a352637901fd1381ea522f2685e1787cd46b418f15e45fb138aa3f2f8947a51a3b1303fa0d4737a784547530be1e3f428851da78523b550e83dc7b2fd5010b42e2f113a1543961d8768513aeca39602552b813a8b8a147603e25f72889dec44635095c2789444451276acb8228300fcb88dc768501144aaf61fd269141d809ec6397274f050141a7b4690ae900a3474e29789c1aa15173)
(k 8 17 0xa21f015aa2d37a7844028bf0b379492aa207e8095c0142888bf34aa7b896647628aa27cca20d5980a14ba066f03e1d03d4277e3937a14ba02f8c1fd27fcde1b120048a854fa8a5442e65e1703f3058bd3ca65141aa406022d2e80397a887e244b8b42c6e0a733b94889008a4bc9f37378685c8908a520444ceea21607914a2de178b8e81783e653088e405b6088285a14088e41574de7395270dc5a572a8516f298225e09e267f0f149b808a2e6379744e63229fcaaee177902c5e6f1b89c061c8b30b14c078a4bb78e4050a5d3984eb305315666f169bca81f1089bd6659884bcb3370d0b80223406a20f074a28503f405c42e3911a02d9377f4d))
(br 115
(k 7 12 0x238b4a4178299c3c0216cbf61fa984428707e802008b64fb470bcc2381fa025e054f2b80f98445e112aad9ccac1c470893ce72a07cc5e5b01a7d1c5e1e1cd3e8e520200bf95de417c40e0793ea0fe80c8a73472908a03470280a1e2901270d6732d814b4027f4d)
(br 121
(k 7 14 0x3e6693b80c452b3d829365f10b83e6dd3da6402191c4be560a05c5736114acde8d010fc17532a4acf21f311472687617605691d428e4450e012de38213093e511c56d4c510780476f228cd8c851794d884220f707)
(k 8 19 0x144ae5e111f83f70c802192b089a4e217178385e87c716852170581fe895d84cb62789e0f981f31939809ecb60a9913e9522aeb1416c3e651254e6a92f07e9540a1fb318ec720114a54ce9e452b17428d4b6c52452b2704960aa51f3e51192acd85d1d2e2889b1958814f65e670f93cb42881601555da789d360082a844351e5a804a42ea6b6008fa54390088f71393cd2b61f2b4d9781fb8056ce63f0fc5329b715083af86ab59ccbc1f70fd451870e47d05d4422e23bb58289f1207c49e275082e4393c766b7150864221edccbe6c13cbc1f2319ec17e9781ee3b50f69f5aa687890721)))))
(br 143
(br 165
(k 8 15 0x48880e5840fd093b8d8049b3341f30128888f86f2b4183536cd299945ebd730450023eb31103ff7c242d9cdae0d87eac7013d178530fea3958563d37ecc1e94f7d322b1962cdaf80fd08aec4b8886894820e8fc3e5aa28e47e0d08bd83b08a183c04120ff474010292a39bcae4c2186c8a129908fbe0fd1a12a90d13239c6c18e2434c9941e760d41010735490cfa1a3d012537)
(br 161
(k 8 17 0x815a203056a23e0c22d82496f51a3279004a22b03d5363ee62f00139bcaf77c0a06b1426df070147e0f6b9ae1a07b5e341b0083c0e7628b5c723a56a703a419587f53e2386c72ca1fa84c45069381c995adb4cb8cde1fccde654cb183dbe14436010ed470607fd6876436903dc05320f99140e55ad3c6834c8d8bca2060db2f7c2f1d84c1de40d1d815d2390e914e91e9c4453dba6343aa211eb46f5069bd965e18dbe07ad687b3b39218d95bf81f90d914ce0112bb40101a650bc405b64503a3d3d7a0ff54e450f270373e996d9a60b50ce677d203c04361a404e69f06457937)
(br 164
(k 8 18 0x2f44ee9511c86c0a562c8a2c13916834254f267d0457aa75984cee270682f307263090f8884e630d299c41c3fca35327129bd9f94e5f0852b5f071e9ed6c321384e1a6e1661a1329814ef263d539a4b6370c9280f271dc2f37909c5636531d176df4c8971ba731c740e510301ddc633d00c1b3d064a2391d2b08e43192281d5397a8a9bf8512b1eb144e531dc2fa82ccab321b48c5195d03639039581fea20260d666b098794dfd7a1f9b)
(br 169
(k 6 12 0xc6d27b3080974464501eaad15b7cc2494c8d81e4518da4267b01833b984938e2646c3207fa1bf8864910c3b1b7f168862d2537)
(br 141
(k 7 14 0xd39218045a15925061121a88219581b1492360186347589589c86c506924647b314923619bd11ea0111a0c2ebca7c0c1fd00feae8053e0607abb83c262384cd5512e8bc328ec721cc2970181ea37060da1958c70d87a4bf89430a5d442d1b4190c1a1105623278988ef20d731f)
(k 8 15 0x4541bf88cf6920695a0988814fce65b20c2326098361a110bc411073706c74372547938025115aa24e4911ec62f288344e23248988a09c1dbc921d0fbd03c7b2e9c50a51129f87ce623d403d55ac193399da7e13838d1ba190f9ce0c5f987ea8a76238260202b6671c4652e51df04c322f15f0043884c1fa515f1f08e724b8286e4c512c816ec44df0bc44a4f2a44531aa48e394b80dfc9e1e418987ea3a56288045a231d8027e03fcb2073b87677450ae0c37e9825e1b1d09f76f00f71def8991c3623261934a9c4307197ec6c0fd832185e206b32384c1ffc6c0ff777f20c76a7218ba45027bbf5bf7c441cfe253779))))))
(br 135
(br 161
(br 179
(k 6 15 0x91b5378acb5911db22c59f1f8dcce0d13ed873454f89d94520684f129219bd7e26378dc325b1386c7e9b0f0364f1783cdc3a1995)
(br 171
(k 7 15 0xc513fe230bc4051086c6e5b11f6a29ae6b9464c05370c97e42145573428f690ccfd1bd5ae1a1f45e420d1e875aeb7b6835ab6da6893989c6e498dce62f14511c1f50df344f106b18d5834893512bf43650639b1495c14215b3f09e0a07e87d3b518f40fd370e867d8748e4c17a6a44865437108ae9b231e843ae8925c3a3d5b0f)
(k 8 16 0x266f05cde65df0642ecd0734962291281402173796c457318c4e9f06849668309919b891db598a52a4d3b4134a994df224d1a4421b2380125108fe445204c992a654d17cb0828b5dde7229b26c9cd20e1943b91016d81c32c8b48e6525700b2a6539a68d24e6f8a0081426916083c955cb63b398fc0786b2f2a8fec7f220cb15129a4260a345e9e0b8bd12365f91409d224aaa35512b111c889c876c173444e421e0ccab49224a8488c0a03e6aa9925398528d024ec04b66e2bfc00a648a1717c886c9e2737154a2273f07ad)))
(br 165
(k 8 14 0x7f2832b1b9bc0f5138443d8241f21f14a546e0612852ae1b9ce8c235a448de7107aa4a96b9c79b06652b0881e2b108446eb327844dca60dcdf2432a0902818a6831d99454c780a423f08ca826b50c0d158a91f83cac1229051e932908fe57045692e6c88564f8aeae5545549589c039b650ac6e5b0f048a41100a4f307cc6472250ec1a1101950442e3885c563e07ccdcfd1c0184442088743ee32a37848342ac195c761d07874aa650481b2d8a4241b79585c378358a2b01149b8de329c54e21372593)
(br 164
(k 7 19 0x2fd5d0e0bc57e3922c9b743607d4841a3f0fce2b60516ca609b5cd647298683a9c3d8aa27cd07d4ac0f58911f6b56909c148eae18cfa1f5469094cd60dc856d4e44a8cd6470d250142f71541c719715c421e04e9103efd6b541a26121ac14360911ca6095714c8642119b)
(br 188
(k 0 0 0x0)
(br 169
(k 4 6 0x69f03d403496db98dc6c420d)
(br 156
(k 8 17 0x3f14781f9ad6285fa0efa42fd2b8636dd681eb1ede1f96cde1f9bc0c0f5126c203c52ec1834212bafc2fb2281e6d9d2af7ede1d6d84c760f2bc99cc425b1fc18db6bc186959ac9506e22256b0066edd1fb6e3c369302fb5700a545d62c996c4f83db6fa7f064a92a3f834786a380f4731afc422b98c020f1fe889f07b8c9832732db787e1fa3a4d221aa67693e47079b96d7e3f39a34565143a8e85320321d469946bea9ce667118ec6e362149)
(k 8 15 0x2cd120791446064de2b7c0f006d15f87d6b15bc1a06a3d224301827db4c06c60fa88d229f13d689895370983f9b0d954220ff563c2f75d254b38fc515c951b8444ad64a8945e1f8785f6578f6f23d3617d8df2ed11a184f94781e69f0d472fd36d55191522b50becb57689fa93df238855a17dbb44e03a3488c6891089c214a96c3bdae3520785ee136980cbab51daaf7e6f95d7e0346aa56ae2de566891c06c891c4d662311cb6370d8fc3c710ac234f03f41e6e1d9549)))))))
(br 119
(br 183
(k 7 17 0xa037e39304bf2e819bc0b3788ca88f72e868945ab8d22862a8bc2d8a450158a6503e6fc433f9740cde562fcbfad27a283c7e0e65e71449c60fea1cf68903bf045c25e3b0f8b48c872381814e2890f2fcba479f1fc18119f5f80c7e1a4f93e072577290715383c449e0f909c3a13269fc0c168781cbbae0449ec6d77717)
(br 187
(br 165
(k 8 16 0xba1cf4d38720f1d1d8392f212b92a209fe5c421132a15fc952fa0837da28843ea2fcbb2ac1a92f104420d8bdfc5a57370437e22a08b895028886fd37b29041eae34535c223b27814aa42e92b17881e3f0dc432a01445463b254ce42570eba4ac05d7ec54571b2acd0665062341f756aa4427f2b9b83cba170ae1d2a8ecbfaa572203cfe3709c42cf11fcbfb2a115952a1d7481d2a8e4bc2205212b0b03e712104112789e8a3f839529)
(k 8 13 0x8a6fb78c50febb84c1a4e2e8358a433ba0e442102874512be886cac57d89c8a08c577e1303a561b2d6f3b877bf0d07e4527824ae0ca4ca04d661fa91c44424e2b44c1ea1209dda1e3a6506e36fe024fcae1d074e127887b43c8313114ae1d5f88594ac5c6314e1d2b83452212f18c5c3b068853257149b9384aa640e0d4f14914ae6e6a8bc88430fe8fc3b07f47e1b1b8bec420e90c8b2a03da7d53c420f545418bfac5652b41))
(br 171
(br 166
(br 218
(k 6 12 0x8a1d1b95c760feb78841383fb522321d188ee318a437934d22219507f43f6239fdc65e23476023f2b9bc1886178ac58a2725416fc3b2b96836268a5ae511116a44373b5f)
(k 8 18 0x6313827154dd143a1109b7ea4e30477cae22956fc5ade37b8c5a13433146e00f901169b9477c261ba1c3743bf8beecd2fdc18bf708afc463b2b90c4222bc8845fb07d6a48607a84c4e4d07f68c6b84474a2078df27fdbc8fb219345e2634513484bf57710447317c9c68d17b142f372697f4c76e8dc223f1743f79028bf617dc23423717d18d97e0844c8e3fa31b97554b53791c9c13f4fe020f895cba3f6348c183b830394451572d00f980954367606c4e5107dd2fbe4d1788a5222bf5a2888d9528888ec9528844bf134febf1d08978558d1d9bc180f9438ec6e4d2110c5a8357d5))
(br 164
(k 5 7 0x3422574c9ec4411212b8360fdb1c74142d0e8ca1d51d7)
(br 161
(k 7 13 0x7d5141fd3f8340f3b0e906510eea81d937b41f2d525c74ae21050654d31a35147b3b10c348306a35aa37aa88a23a217303c264e66ef2ed07d41fd6ac181fcfee0f8f6a381ea03d49bc68a460740f93298c3476be4dc53785a053d9b6d5510ea380fd0295f8cfe37a8fee30fd7)
(k 8 16 0xf2295c0f144ecf6c52886e8a02dd710a22256b143e8abe5716d4802571cc2301eb520f8d693cba8a0f2e301a96a87c18e3012a9c63701fb012ac6a288d01111cc845a57bf001515f168dd7e1a3f0721d83077775a2ece306e9054887e4503cec1a6b814e222573703a390da0c1a06885063f765f8b4e27356bb41a2137144aa570dc6c21b89ed0a229705e300da93f5884acc88834ae8600f56a808bcbaed830f00f8b28fcbf5a5d08d5306e948a2a38421d3295d62548bc405eef306b12b467f85ee00daeb96a0f89442f77302b297d147e03fb065f05f607c85e2e906808420a57bfc54d))))
(k 7 15 0x1bc362f2685c711795a9a269fc5d84012a8433f8485e82630b8a441148bdb63f2ac6a2954722d1fa685c8263128a4343f8086101338d84d1480b353cec2912ac55cdc1d138ec291d8745e6f79071bc07e9bc9c3bef90c46297958994149ba6bb4271711))))
(br 115
(br 179
(k 8 15 0x295279b28f4a85e274f856ae4f2d2284e10a3cbd0e0e1103b2b13a3f145e360bec1a9513ee8f0f03e29103d4794a8340d151ca4015fc3c070288404aa131095cfe072f002fe2d1b91088944500e3655439d96cfe3f9095c34e386cae4f1481c44ac0143c7e0217ed66c543838949c2453a646ccf30df1014f05fd83e4068a2167039fc021300c344257910345f032700546564a82978067497f5da5713cae56090de20746a651e5714b6c9f1406fb4273e7f179cc065b4741)
(br 175
(br 164
(k 4 9 0x1a068395e44ae070bd436397496dfc0d25)
(br 156
(k 6 8 0x1cc065b0068a9a2d9141e17f938ac01ba4ec2fb97c44ae0dc7b78362b0096d7c362d96eb80c7e8f0d)
(br 161
(k 7 16 0x2da8c068a278068a6a8943cec1a3899c4a3f57004362f01887be450bec1b99012aba4ecdf01995325574c68121a2659d5c1b2ac793273308050147b492a680f27a28ad62b54de13096d98cfa17c8ca630f3b4795c9c550d8234d3f80e8c0904fad3290c369a6f01a280343e93b00c126b169c47eb15779)
(k 8 16 0x22a0d5238a196c0cb896cbe3b046ca99a34895514be4c9524f30d888e6713b01128b4ad1e07ccbe390368dd7194d75202250d06c027d01b548043f061f1a17d9328d1d93d9a1b4510d5237a868fc4c9d9c4d639668fc44548c86e3e541f80b34aa7f0325b638b47f061f8956343c9340411e2026183168d8beaa17c4f10166a79d8d3349540a03a785a372215291832f809fd3434638ac9f06430687e03f44e508151a4f307ccf2022fbb4f29f138341c37be2227f4221b1f9fc0e5513c783fd07cd5ccb23c1aaac709a760d012509))))
(k 8 16 0x718d83fa32c6ce2022556a68c7830895c42ad090f5c62e069487969148042dd70487a9a23195527d21824ec6081c649e42108124a29208b55d06d2ed6b884256b974f42e0d0b55c5f82402b11b4d02f5452fc34a400c6c9a2769148c6ae83478a208a53227c9c40e1f5fcce5516d163437a8bea3292081f2170d182411909e62939b1c46d77d0320eb66e9c909324c82416069483b1c36220da44aa3916b5d5cbc21036824d14872dd7086c5e1217a96dfc2910cc109268a4ec045a085a5964a2a822994327a372a01094425709132011b1387e257410b4e62120834a45717a30b4aec11546c422f61050a45e092d821291d85c0e32148ec5eaa5787)))
(br 113
(k 7 13 0x4e2f3da8b74723896c44761fab85eaa1460f995e1c2336d10bc3a113da46243968af8b95a2f87cc3b2d8835085e6e64a22fa244f71c96cbcab8e2b95645345341834a40e9789cf6434d8c271138bcf6a23d8fd547203f23948955d29a695741)
(br 125
(k 7 15 0x4885c82fa13d5446ce23d349841e0251144a48217048177d2190ecd05a888691318e5aa13363e9d814a242774a27d11191aa9e4c93c0085ae20f72f88e5340b4a2e12383dc722d41ee1faa47566c2452004724742a65345222173f0a47a490fdc36d16b83cc6175b)
(k 8 16 0x1d086494f412894c520905eae22d588e32e12854c93297415d8ecbf06904a4991d9c4955c091db996c3b4385cae4528b8532d56284ca6e11714934537483ce14c82c1f2299f43f30cb09350f064f7178afd22e3a5e9757d11da1c0b8ea1caf9a3d15d358e3f7111d0e1b064a2714c85f912b1c74ae1b1da6b28c71d84c2fb09298f5b6654906c0bd4043b9924944b67b144fa7b2d978b6513d9f46c723a1786d5d05fc0903dc322f3ea64f6669941653719b))))))))
(br 102
(br 135
(br 146
(k 7 17 0x14e474d138a4a70389d055ab904e9a2956ae47c7d2ca8d0e391101f56691ca44e09568d827e4d2613481fe3e0530e0b8d350c7a11149d22f15a2b5fa9f64d6123d32e884ee338d347a821b5c908bf030994ca3010d91c01ef8848ecd08974e20d09328b38508869599794c4e065989c0587720bee07c5662bb9004744a194bcf64223868f984229a4193)
(br 118
(k 8 14 0x9c8e3580bc239138b994357202b09ac6d2235838448e4d1eae66c0fb95ab54e4905098f40ed149a08a71b0e3162bd120984411846c421f08cd80a5089dacc24d83eebb68f0926b20e124989c8e8d028728309c369c431ac6c0b360ad1d22ad49a68c27a01d4e0a93688f5040366acc4e6f1840a270fcd9142493b90107da251946624941a6c3642a291a1e2e8483c4d14895a3f500d153e0926c4ff13e48a1e13e107d26032380b3e13e52616090129)
(br 104
(k 6 11 0x10aa71062d722f933e8641c8b329ac8501cd34ebb41214aa7d5389c229a4a2b8866c17d50d3e0c423769b5387d721fb7b0071da0ae64c7a5b01)
(br 90
(k 7 18 0x1041f34118a5c2ecf21a6d72d6114754e9750b45850e3b05669a2208e9f4940d0181d136880cc47a0784f51b06949340e9ec14263d68a0ae42242073859ea713495cc588441a471d14c8e526881d042eb91460e471582f9838ad06530d8845c388bfd0652415c8982e4d6506c52410f93)
(br 174
(k 6 13 0x1a475722902756e8a6efc244d0484572421b0388201efc25720382ca6532629ad85fd0144a212f048a415464f108466c3606c752ecd0bc981cb6b961)
(k 8 19 0x1a168345accee5b249c2f60798edb683552d8d93c224d90a4c030694d26192b96c5c7a5fa0927720215d29a9c5fe168f2b96ca458acc2f73bab74c4e23035740bdd7456ad2b49c477e12068920d69ac4cf235991c75360ed5412e8a9c84592781d0b26823d23c7abf04ba241299081ce611c1a111d66aec0f265262a0c7a0b488bae40b0aa365708a4c8e3a25c360a4f088866c5b0124c1c734996c0e8f2905f7e17ba6c110364c740dd11255ae68b0900e93d30921b31bf37a2d04074da0ca629858b8827ab913042935193d5acf669588e3d49a687a2eb96561))))))
(br 119
(br 159
(br 106
(k 6 15 0xbf15ac446b3239053e8b0cd65b64befc5c9df642ca90595906e31d9862c4c2ce39dd6203ec5e710b83459a9bf20cc8b9bf0391c26272b0b88ea5069129a7c1f8b79)
(br 178
(k 7 15 0x578dfa948abc86037b117321f14c1c5e459c4895ca1c3e1b1307ec5304ee57c72f6fe22c2f03e20feb8c0c76be3f7f2845e0edfe2c1c34d24f0d98442975180c140304e85fc06abca6be031f05f323b09839dc4d5ca64c27e520367e5900cc2bec3518681f5f749827276018fe7e39b901)
(k 8 17 0xbe12416d8a47d3200ac81a99208a41c29af826f2fe1c82659428b58207091644f37f01ca4398e6f607092fcee991f9cca44ca8db37e5cafbfd0806d94c8ec5707e5cfe121fd7cc2d93b80d3252e2ba03f9a9112b827724104cf3060d0af2e8bec448123b6e0c82212b9d61ba24183572e617c5aa130bfdad52386c4613436b8250206561f9e4c2110c3a2396904c3e061fa806098e5fc5a1a791d83a040a1f08f18027f6d8034884dfc4e9f30868c2a6115f06f33cbd804fe3620a6c58b9070aeb96a89a0c821ec721aad2b906bd669129f181fad490c47090317)))
(br 155
(k 8 18 0x165c421f273bb14891087ceea66f3c801df859940157d0e3f658593b0cde79012e88e055d80a470f314de261f05d13239381eac561a857c9a1bcee3e4f8450626f23f2912e3ebb1f9bc0b9394c160e09cbd86021d0d1bc06029a49ca60f2d24f428f8af90264ccb83e2161d239382aec22e200fd10a68a47c0ebb01da4c15d81c3a02852f04f0a1749c168654a307c1f00a688e22e214f2c062ea105c02f2fe0caf23e070ffefe3f96f834de32bf81fd1323955d2ed2782c4227a9002fe4f2a89f0cc3418161f11068509bf93d2e0255108329741f1088589bb48e4e0a2b416278aec8a4d068f815420981c0a877f732b)
(br 163
(br 153
(k 6 13 0x1d65418477e172385abf32837060f883c19735145a5306e0c04ac2b875bede54aea470c1ed51798b22bf5197563062309074222129ca8568348846911cbf8bfa6f41)
(br 183
(k 5 13 0x2285c5ac7109750b32011fc0e45169c8ba453f328ba859522401390f)
(br 189
(k 5 7 0x411f8609c9d809040225039c848c3831780c123a10994828595)
(br 165
(k 7 15 0x15885451087e0d86bf2e884c2990d10b96feaf650481947c5a1a110b0571b108fd42255093f9c8254c8681442113f9f8548bfb2e120117f5a011d01706453287202fe1e0d9fc0296994fe1a008e80a2217894ca7b2195)
(k 8 17 0xdb0fc127f4aae83c4aae8060c061bd12e32542c06ba4683d0a031691888116f0e66568875bd424a01b2a396f1f03ac739b460c1d68e69c606ad0441f881c3e0617f78ce61d5687f47e9506a1507c66132811953283fa394c818ca3a736f9702f0d74a28461e951140d040f8a0c8e748bc0d5d42cc906d94ca1c3c113f0041203397f15406049790803069ed2bc21d3287b1fc2c3ae3832647e060a3368c0bad1fce4042eaa6648a09731b2b)))))
(br 161
(k 7 15 0x7e8bc736fa3b458437b8bc4e91618388a4a82b0c1ad74287c8e072306b5d862a81c178cca1d95c42c306e887f30ec030601cc3b6912f994344ee6254460f1f09c8e0a3a564c89d2a329fcbf7e2944a681c8a1d06994523e116fc1c8e4e912f1d20d0ea5506292f09b7812451707e13276faec1b27c8c5874808350c69a644e178b2ba5141d952b03)
(br 156
(k 8 18 0x13914e607348447fa20562b7c4e0089626b411039cdbe3f5d0440a9e0058a2ff1199ea418fe7c1e26770a72a5f1f92e0094c1b2a08878427e5fe31e47e0288abe61b094c9e3f3ce280f513a0cc3be3e139a41d009743ea1bde40a95078fc055fcd1081f73484e0a1d1f8886f5f4a8fc374403b7cbf2fc047e2108ba60c792fd4d68341dafa34f23f39aebf9d2078260c7341b7ea44cac08a7c9a27cdbc1aad2f9a0c253fa54f622ae8353e1fb024ba954fb881e9f129e52a02049f83f9f77470de11228bbbf22ec87834071dc4d761381c3a1f323d83f67100e0de12e9a4bc5327028a60d01951742d11422160f73f03)
(br 165
(k 8 18 0x1d2b8d94dd256af254349514eb5864aa0c3f1fc83fa4f52b834a6e90583e28310b0f14398746d1cac14c0412561fa80b0f008e830b48ac023a0597456c321428b6540c7c2207e12e20d0762c2e718bb7b4a95c3acd018d8072e1578c3e42560a05d1d8620ca6f2108797cca10d95d25f7309f60f2f8581e01748e9595e0ff20c5e9905f5a3a0b1104f3084a61132a14bb2a4a94d7c211da643cbc0a391f932391f8d83a0206fe07206fe0989)
(k 8 18 0x1e4031383896fcac0304cf2397b0dbf80330a0e45861135ceea6db07e39e301958a9031c9bc9c343b938aca604caca77e450ac27a90be60a890f35de4740b506013f83d46c4337975e42f37b44ba17270885f4a85f1f2f0b8740e130682fbe4e27ec0f0997c862e83910309f03d5142fb2188c268308bc8251113f20d030e93c58468786dfc8e6f8fe4b8bed5acd7fcb01efec12f098bc48b3f8846c54a360c0e4501015578c4e459167f831e5528b31e0c26765483c7e429a5522fb0284d0622428155c7f21d1014470f07f4a941ac48357ca847bb6f8783fb5a4189a4474271847f791383fb06457300f938157c7ebb4683a3608876545f655032b09)))))))
(br 143
(br 125
(k 7 15 0x490880e6c2227056896ce61f0c803248061a3b1b298495315e8bf8fe7a070221f0d14cf22b1ebfa6c5c270641b65ef89cec031589d140677cc43419175669f6f8321fb1fcc0c597360cd847fe888848011791cac32348442405238bd8a739b4d)
(br 121
(br 153
(k 7 17 0x4194cad4e916f81f30381fe54a0ca6652b11f7c937600a6c9b6f83843094c8565f17096476128a5741877be360985d062322c89529b470a31ddda295d040c4154a0dcc03176d236132394d2254a48e9360040656df1b3d)
(k 8 17 0xf1e997a21d810e5c61201c373283bf1bd4761d0f009a247390140e473f03a1b9916c021e030f2d804f60d3280ce47e821306c720d0f68ad73d078745c0982fb3b830e849581a098e82c0ea73b8723f3981e37a8e4023f2b810dbbb03d78d02030983c131d39a0c88563d1c9dc054883d8de9a1c021673238f43b029f04c0ddd84c3a1e43099b0060e47078754c208e9cc323b143a20d2083e6070ec6f6c158581ea09034821f0342c2fb67234d32534f88c0c922d82ca623073a6230368838141d344e61c4c1b2083687d111fe0f51ac36ad29a44829f03fa8738814d6add3033f31))
(k 8 19 0xac6285659042f889406a9c6c3935a5c2647128884904fce65b0823d13299940201bb476012b4475d6f3b88c7b11a08c4a63d790ffa9a811059a3460403413d84cf2d60f5b60f09cdb4414ee31570c5c2053791c2606a1082060b1eb08316139158098683c4b66c02958821b4b9894cf2cd073893641159285acd104418150ab43d299e51a032bbb05a622b669e4a6ad070115ea20934ba2b5689aad0f0432b9b66bcdd80f5d1093347a57113f1f)))
(br 155
(br 113
(k 5 7 0xbc621d0625e3e130fe41fe2f0e8112f2281994142b89)
(br 121
(k 7 15 0x2b7694c0617314d9cccb398d206995d8ca732b2983e6310520cfa3baa43f62bc1a1fb2283ee170305cde53158e879035d87cc443c82e6289008ad1d5e0fd27e43e23c8c55f9a5303f39b088c4a9078c53e326f0b8187d79158046299730055e65a5cc4a6188639a871c8ecf601d30b07)
(k 8 16 0x18462e60107a547e3917831029e55d2a358fa0e113f09e64fbcb65cd1c35b99c217b9b0b641e951c4fc738e13814a1389f85cb407dcc4b6158a1691f0b96c145e304017301a547d360af8c067307dcf6138fa24b60a114708e0d2705f12972b00de4136194d3e030f25fa660aa4060d3585d1d55423344e56531ff5b2e6a127974b2011c9785c06b609ca61611df42e067e0ebe87)))
(br 163
(br 133
(k 7 14 0x2845e1f9e5fc191f16a3c953f84279bb0e4aaaf17f5da8937a9912aa0f1f958252a7f57a38d6891061e55084e4ca952b3c9787201849e4833f311101d91428e4bc0d57a24b63f87f1acb0ee1888fe01658bc3af23fa54421c9281c0f7018bc3a36066640239048fcf2630e41)
(k 8 15 0x5e059c59edb0483c2b3e8f4162d3f00c4fb05ca828443b8c4120f6165a645e170e828bb1287c444738e5080f07c6ec16911ec0c3a0a391b00d04859a07f2678a30feb3e6414120f1d3d8e483120d9057e170586c53a31d2e8f43c3a45e032b51a082c2ff8dcc8ee1e8d904072a1e9f8e29517a6c3a6b3981e07f814f7369517925467b0b12b46011d398d87718804750a5d2d8fc728e3d8706d46794d9ad0a1197e1fd3d9c804493f1785989329547829048e3cb98383102ab4f2060f8856793ba6c628e3d117f))
(br 159
(br 91
(k 7 12 0x8a64723f0f2aa394c8fcac1fc9e4139f96c46843965a64bc32209ac4fb0c85d522f9b025962b037b2010b06f4453034394e1b9907fa190894efc190d3d8042c190b91c5313035d9c9be731520619689cefc2de988da2534920bc82bd1209429b35a1c3e2298e4826b033f7f)
(br 99
(k 7 17 0xfd8791f1fe881442bb00caa5710c8ebe796f8b4ac7d4ebb0583640abe57a2395d9e4842ef60fe6a765a15762f9a9d7c0a613b80db2bb1fcbe8a8c8e5205e3c8f90e382c5acd9b1e4264ac3352ae9b1d15e1603119e41ccf8fc12068a412064f824742fbb47084e22f872f23c819da8e5611d7cf2395d8c8714c8ed0e0ff01ee1921aa75566030b1326f32f8850ea72fd17f)
(k 8 16 0x6cda71691cb27d2246429239a40ff159f86c264611b1d14c4a6c842f10b341b008740c5d49d117cf27701fe2b00f70f981aece68614d3e06bb1784ce61d3c9dd1c920be299a11faec3a24bc80c1fa4b35dc6c1f9e47207a2fe3fb445a5b4180b7f68a481605898854e0326a259a33cae3a10a244f4402c220b059e43896893616209380c9a42730821b6882cac266886c77134908c410d91c3fab1037f990840d9a54e3e994786bd10190bd847d11043b1095836925ea36f89f07cecd61a8f5183fc05959cf34109787e6533481bf841030bc1fb508d827b905aa0643360bfc057c5380884219582c109ad7c0e6c11c3e6974d8182c36fe273f05)))
(br 133
(k 7 20 0x76fe27d81ee1f0e80c1acd3081cf67305e1b0bdfc8432be15f7522617cfe5e1b168785f30d8767b06d848654aa010848561278072f1380daa015f0be994565084212b8b4bc021e1d87cca2123876550410a0c02be10878bf2a5709)
(k 8 18 0x1691c7332a3d04265089c242e299ed9e0d328741b21fb424160187d346fa6834c20341210260f1d219ee259a2d86522011f8849b1860d1f1ff19ccb62108ac5ad32a6cf41b1793d22e94781a08031ecd84430806f6362f088f9363d488c87b3d019043e2f489096d345b106422d8df189c17ec5e9127f681936e68909044a623ce6c5d7c1eb88ec6f52e86c162c4747a0bcd2d81c3d29a3c92070589842228f40e82130ba1594820d07dc765e834d804cb1b6681c4d20818b60920a1c52e61ed0e171b0084536533d02252af0b5f0ec421ec3e61b171481d2f3d86d040f324d8840e113f7f))))))))
(br 118
(k 0 0 0x0)
(br 87
(br 155
(br 119
(k 8 16 0x9e00654725f1f12a292f8fdd8531281058e982e54ca0d09808a64d2b8e8ae1d34a5d125a15c9a3a2d27b84098eac956342b93474521127804b218c04aaa127af8b5eefc79019350e3e11108dc9e5d1cca8031b9386e9a1a00845125f2906e070111dccad148901c0210e589813238450652f23c83d917850a27b808f844aabe005ec5a733e13da422811b8a73708e370193cce87c11f2c89e0e81010a655898e884725d890f)
(br 175
(k 7 14 0x71485ff62aec04318ac4413888385602035b39a640684e26af1ccac04578d18c806aa0981e0339914a4479874be5d0d64f1fdc3ca94539ca8b69f4f8096c1fd07c88ae6030f94bc8342dbc8b7aaa92a43ee68f2b00d0e8a44e7d1e626e028fa1d03f04e6111f9b)
(br 140
(k 7 12 0x3840afa35814e4e64227c8a3a5b0263135924753c23121596e0b14e6260540808840f013e81413e6d57672616c802e63f3600f0b42899cc4e3e2d95ab17e602da6630295e050f13014ac0411574a90fab159528d4f95016134f1d37)
(br 98
(k 7 11 0xc1d7602592ec221fc8c8e4e6053d81e7934b669c024f1d22402a3568c8bb0102a056eac13cd61f7952d8c45da54c6d629388b74e3a1e56c4f311e5cc1c2f9af4ca713cc0f1991e44e4d51cf80aa732c3b6bc1254327117a81c3c50afa1cc26b5b0137)
(k 8 17 0x14e62809a52a73358447d123caceec3935b2d8abd0bf44e8f0e4ac16ac6284eb335d5984166c26a74a99df5320f478adb2894ba8c19159cc52390262bc12285fab9965ec03099e456fa023e39aec1315b2d8a0239cbadaf8710064f6e93b581f20551b2c263a733141f155ca8c4566e162bf1333cc2b00c4d6649530e4c4329255ee35318da89f31c9ecd2730443239311c4220b36428f568b60d14ab52a1cd6c3e6093d62990881484ac1f100c158a56d3207d884e76a4e01bc8e736be0be395b213780e90acc0c5f0fd68420f9270e4b69f0e805e45fea844e993c8e51e626ebd07)))))
(br 163
(br 146
(br 119
(k 6 14 0x4107c40c8e0d2b6dacd2224416651b1bce2253ca28bd4f6bf6080a698c395d024561b1c904ba0834e59010886cff06210f1750a7f53)
(k 8 15 0x1b439f4a608822028d81d669120cd908090e8da14b203298364142a3c142bca67d229e474438e47042a7a21b117f1242287d78fa0533bf88f6f349040f004c2af47b7e888211608148473028d95812477480e18f85a46c22cf008d50480e0c8e11c0f53f87fb4bab301a287bc8fa39169ac0f1917f4560760abc8e6f1d1d80a3d9f22004af6b4748ab4fe2102d5f84aa5a47f05358da69b8c531b7994d201249521e01a983ac153828ca078fd58a453794d5f2248a9c020f1060dd3378e8e40a3787dd3489bdac566e5a168ac427b1c8fa3360d521e3f8e0be4cf012fc0c0a09578495783e437450f41ab))
(br 153
(br 141
(k 5 8 0x8213e4b40e7217e8e952024b522ba33564ad282910389262871ac4484190d9563a737f)
(k 8 17 0x4c86da20726a4ca6112ccc47d3d809626516954020aa066fe9bf1b7d2015b4190611927560fd2a8bf934d1fd4cd23480a2b3c084b752654501f3069316d4c461e20d14f63720dff5cac172d99552b11d37115065b67bf9235613d4845897506f6459300807cc18948a2149878fe930791507ae20dfc425b53632acfed13649a116b8becba34436a7373f831b8b785e4c0f555956d613e4ba23bf4500d22019142fb03d4d691a9210ba91932d9a21b2e9b88556a7003261155bfc184841a29b976032480f9b19248adb07c87ea2fe883097489155a65a514b66fa615afd06005142db05b60feb541f3066e1e07c988a6fd741))
(br 174
(br 141
(k 5 8 0x2d03f1a08e8823f561b264ae01238af23e6afc363afe015f41104dde386ce43a4121)
(br 183
(k 4 5 0x2458e47688572663b448e937f)
(br 123
(k 7 14 0x16322c749922e3410b492b1209fd5c02246bc2f903e2562c41f2371978d268203d4374148925fe0c461b75eb12488d05231e0971d225d49906db48a4cac1fd20c3a012dc1895c6491583e40107aa4d0407f47f2da0a4fb40f5af2bc2e5d6345)
(k 8 16 0x1096d175e1b85fed105ea594484817a97d58cfabf2dbf8424a4106caf0ea2cb7521ba0994ba8ad5d15f80c16c70d96e0d1efe479945d830daa48aae00904db31e0c823971a288aae1b9300a5b418d8378e67847448293212b1a4af4490412190296c3a8f7f15e1b158d6823a0128e321b43a3dfcb607679b8191c84836832b15ea8263679087245ab8b64c264745fa03159fc539b82d142d03a9d12b6250b3062516c980c8820d74257e0b15c985fa8f2d814116bd7e931d27e4561b07c4dc498e908252e8864d8e0bf6fc5788bfa168f7f4d))))
(br 188
(k 7 12 0xe6890fabc17f534340db988482a7630ed48df6699758c9a572085a010ecd8bc437b4d52569b0fec0d4daa574a94dbf29810c480cad560aea42f144c89169a357743fb31aad62bf01a9c79cc0a3fb559558e01209bc2f1014e68b17e57260dea512af474d2fc479b5345)
(br 202
(k 7 14 0x374dc36571086fb17886e57169ae63178b08465d0feca77e15eed5d261b6b9ac0a3a7f2ad226302904dc1dd11ae892b48814fa534db0a29261d1181fdb1eac369b2bbe9c841914d9fd5644b44569b1888d7e3fb09f17f16aad4c890288d36373fabc783a5522f3c37615b)
(k 8 16 0x1365d3e806832685e26f11abc58a0cdeba230dd3537537e0355c9b1e4114c9a9106e6c568de45361b5fb5da2820d20c1aad26a4575149326aac44aaebd224795dbc028b2b2ac23570096d7e0fea0857b804b6472b2686887174a60d43abc3fb56570bd42ff9b08cde6f57c9a6c421b768dd345622c880691168dd7441a473d5e33d23569b29c846eba00c2f52ac98dd369a1226f1bae88d5ba645571fa8491e019748a1a23114bb5e167263))))))
(br 159
(br 153
(k 8 18 0x3f8dc02190d33741002b6b54f90c92ff4e04d22030185fa262b03d489f727a6504d7493739a2c018b9475239d688292fe05d5bae13931d1fd32550bf32b2a40c263fa483f4219580c9205c1fa4345a4c4c7d99d72e88824838034f0cbb532826e930869f03d5ae17e974dc4c9321845221911bf9091613cad2326491094e158d11315824bf6bb4ca447419244741d90d769e0299412e9bc187300a643a197f1fd7c2bcc269124839fc866c21006d1437f4884d364953)
(br 125
(k 8 19 0xd5d0063faebb0ae258a8f268930d56b2ce25b32e0cdf2ad2680d76224906da2428f0143e1fd4ab120db5c9e428f2b7b298dc8523819058f95f760537c8420d2da3cac05ad5388e2d49022322137290fa22c10afd3b3ea9c293e90cd622324480d5a2be24acd26b508f83e47930b4a1149d8991d939af04c1a70885ea7d37284bb1b8892e89a75b01023a78c8e5326ead0420a8f2abd839372c9265b3ed387ced4f80612630becf6613b5680a8d2e82002f676295f8af54986c190281a7c7d0283e693439b93e921a6c9f492225b21da2421f444b669499254c5b8f7f16532673d9245213d16534b818923fa681652222b19069268194c14fe87219b)
(br 181
(br 183
(k 4 8 0x126c531df96d3e0e2f927c7d0e9be4b62203)
(br 178
(k 7 12 0x37474fe1721398b526550af169a441f21a9b458b45fe497d0372d51a2c35d2033a42fda924cf842d126c9b1b168aab3628b9d20fa954374ce9399ec9b038e446af212aa7a4efcb301a4d7e1fc6fa81b17a53eb30866caa0dd343)
(k 8 19 0x5e2628ad0cfa34c2f15d091741bc1abc9212632f41b9fc03a7964d822420724b3d4ba41bc180cd301f081ea0ac93a72217882d2b89430c736432a58a2fd10e0eff541f3983f265b248a9219580c92997f8b13617e8b4020fa82a4caf4990c820e1fd5dd29b1488812af54904a9049760c866e05a41d3bf0be48e0fa97526cc373452e214d83f5127f0491686cfe1a21088212fd9ce0cdf207f5664903d47f70bf207a83f40a6e4949c181c077e8b62a6f4c0081dd20fa9ba2c039ba4d17c21574c0a7337cba41f5579b9240722178a25369e01fd718fee3a7f07d55e6e45a4c6fc2178a275ca9169164917ec49914486a0d745fa83ea5a9062f903a9c92035d092e337c9bba49bc5299f)))
(br 104
(k 8 17 0x6c1c1b5732c27bd8381e64793159f4b629c362b49839b803224243a5b073e83a6e05fb0702c4ab4ac84059b014aa01718dd26039267c6b1b88e0e860380e00d7484afa28b2b5220303c9b140fe9743621084360e6e1268a4d16c51b86e076980f22b300a370dab485d2060d9f18a0e039ba18ae8949410422ec54586e4916ab42c8213c84ae1f004dd0cac0298e3e43363f500883446a74fcc96d9edd4fb1eec3f90731c76245347b74c3a24247876af3e856b68f0701da2114c954478f1d372f55d269bdb)
(br 90
(k 8 16 0x2bbfa6c3a416384e03598525d3a42f7b30df2a623631fc0a9b0d80a1b217b0146e214d904e7837e1086d1669b342f1134ba369145ab42daefa06e572b59a0c8437d128c828b2c86c32fe0d9343336862a9a21b5690d4e4d21334562d219043621839bb763c5d069360d2ed49a2a606a6c365d14d361641c13fa6c0e114598421028dc3e60df369d622ff14c530b2bdf8febd1beeb1df42386964320c86c0d459257fb2fe0db5d04192bcdb1d0c149756a0d089095c710e90436fe076224913ed9a417f0d8b42d6e86c1c3a69378fdb)
(k 6 12 0x9307d26d12cb38ff60b16845162ff07eabd12495994efc374588ec706e095f1b3e1686e0f1639656c47449129e5308c78e8ad41846838d9f2a842fa01aaf1d07cd7e0fc89e66f1e529b))))))
(br 165
(br 143
(k 6 20 0x15a11055385887a3b8c2b0e86ce47c14de40fb0dba51cad32cb37acc3f5bb03fd2e1153c99ccb603e568e9b5f)
(br 135
(k 8 14 0xdc34211b8740f92b01fe930ced6cd069b81f2a74107c23366298b2623b167d7e9189109bc6e1d4984a8e5610a4da611398dcc52b0d0866c2b82aec429371a9c6e82ca2386f44c98148e02a4c8e972b1d05752bf10912a9932d9bc6e1204f52b05091054c8e9ba9d040ac143a062108cd87813aca5c6f011c8f91c1a112098400c7c22de0c81526a74100691af1068e91416b370a9c50fd4dcd61ca4d2206052195)
(br 115
(br 171
(k 7 18 0x11e1bde4be2d292d8141e11c1aa12d247840d4209429cc1a3211028e411029086e556207ee794c8e5154654b74410282c3e91c53783e203952872ce20d81ea930296dae423a0ea840bf4ecb60d378457dc601943460ec982c7c04790297c01088751c76034050473930ff2731b7f)
(k 8 13 0x222cc1e3910a0ebc7409d145a5741b297d0459d39849ecd2f844432a0423a1e5f4abf8827f291827611264be7d0d18b5216c7a443d3239af068e8321b1c97ed1e392d815323a074df2c54c80835040ba2a45528f06be8ec2f52da3d26be07c401414986c3c328e845e5fc488e8b44684aa50a014741a8fdd07cc6457e9ac3e2211a64e6ed3583e2051b07c7611068223b06f6b14065427d5d28ac501fd4574a7ebcae0d2947))
(k 8 16 0x4f7991c984e30f8e4c336ad2135c2b8ecb61d476383a5b10a087bf98e17e90473473f8421f035f168fe108a48a7f115dab52a15f760d974c2fe17ad08a397e9f37aa4d9086fc026f0f044765d4290c0257914421e5f7f5789c2f74bb4c86bf4fb297d042e9fd221e5daf8480f7053a70f8e9840442113fca83e520615cf2991b4289527904a625592b81e951d13ce40d0e9bc76023e0b904862bd4025d650043cbe857f2b93))))
(br 156
(br 135
(k 8 19 0xdd418441a734482d522b1d0c9bd7e850dc42117d15cdd53815528a02c42052bbf47cc93e229beb51254afc5fc1aa754370da4c435a560dc3282110198915ab46e05211b490826f599ba380e211b91d6c3c020245fe02e7c411ba3a21cb6cada67a4635691c1f24c2c052b0f0740f050087c8eb62e9048f3f060f86c92219b0c503cc0f5496881c6e419f4c80db21a2601a260e6b249043586c0b1e850143e1353845f5d22384c0607a806a90fda9c74c101069b8322b0884c0642104023a1b9395)
(br 119
(k 7 15 0x907ab44c628e9ccbebb1ae22438e89e020d3703a0f012b8f81f017f01f09830385e2e9132b2fabd06ad3c905141e0f23a360700bf95c6b959e44e8900888f33e6ba253e1a8e084ae1115df9055a4f898a91d0081c8a1e044045b2a061b64fb6cdb2b8303cc3d8a453783474132f9e4ba3e5553)
(br 123
(br 161
(k 7 12 0x1153ee33703d427d81ea957f6b857ca57b44e0a890985f312ad1b85b0cc4ec814552d86419214daf86ec201fd07c88dd24510d9ca84ebc79029d60fb8c1a8a276d814dc379143cc2fe1143e24ac5f8b40e83634f80516806fc00bca2ca8340d1303)
(k 8 17 0x44b8d666116c1e9f5689aeca707a24834f89822553d9ac3e5d79031061e1baf9e42656248dca90287824aa43f7715b03c57c497913fd2531316c04190e83a035989c3c21792984c055f28c76035a0d01a1d6f099364f8244c199504c0aa90f04cfef2920c892f25487814260d03d30704d0a010032acb609e4bf4e09805c60784df4768f06818019531a7ebc6f53a7158e8f25f0088d6ca149e601a703c56cae3ca9eecd607a5cc20104c64ae7b5189237a98ac7624a729d2e29e5878032aaf2f828015397dbc5f2717de4016b372d))
(br 141
(k 0 0 0x0)
(br 115
(br 171
(k 7 16 0x62abc422ba089c365491482060d17c7c368a67e952038f044422d3c95c248f549143c0a10a844e1f5b064fafe1f315c0f9c6543a8a8f00c8a1e5b0f880a452d8494501bc9afb60f064e6039501e790bd4b65f428feea407c407dad72d8687ec3895cc2878d0280d0bec64ae8708cc83611438155421068440a7343be8ae0d39814b4085e41e0eb77e2d824fa54abc761e0213)
(k 7 13 0x1edb39a548a2fbad9a8f070d801917f0981f14f975aae96d8361f30088f2daf9b61e1327af03c8a030985b01a2bca08012553e1307c80e44340841c0a413f802a70585ee1e748988b2b222a56d6a2fb10cfa544f86c1b11e976886fcfa358785b4116cfa0ebf16ea4bf1b03d515e40947914822fd6a678acc0f545790fea450f2749))
(k 6 11 0x3b331ec107514225b16e3ca6fe0d9093c3c68c194c4d2a13d6d0a191d8270c81c0fb113985ea022d5f))))))
(br 161
(br 143
(k 8 16 0xf5e84a32e8a45c60fe95828d72b098fa9c061b23c4775c1d0111b2cb61b06f8c21b296c0cad661140c1f222b898a348d981ea07f858808ea14ac0e1f4ec8de906e0c8a232d81bcbf83e611ae07ab8cae3e1b2b0985fb2958ca4e910981c9827818eb0bf4741a0f1307034266f2bb6c1e5782fa87ef5c13091f40474463cb2dc60309adbf8f21301ea7f2784c560300c46f2de3c8f2af1317e8db37985f217e8caaed7e31fab)
(br 135
(br 115
(k 7 16 0x2151ace1383c743627dc3a17aa1522726ea154e072b8d3a217aa9dba723491e54ae4a87922263a1b234c9da27a9f3c7d4786c9e24acc36910991c561e0d1d05047718e87a140d2b89954241c40f923b8c3c0e27984d761a43f66b391d5b14f9e5b1394e5b4f01)
(k 8 15 0x1d4e0e5323aa74782861d7158d827d8ac1a0fe42b0fdc48eb154e25da2c2329069171879584e1ff43d24260aaebb0b3688293c5089ea0ad35aa71ecca4567acc3d227b890989d8a924a95cb6391f41e393df197648abf6c1e57b2c480f1ce783744ac8468b08ae4c359952a4d8ec46450f1941d9ca643f8c141bcce41e6513edb3918d22ca2db340a070faf03d4078e93cd6053dac5460149890ae24df85c140e0d13ab))
(br 119
(k 7 12 0xf2789cdc2f903d4c659895d97c4a1737b8eac1a26bf2f98c8a9f01fd631b1b9946b8357c425fb284cd7994a939324fe285c8b22063f8340387f4fe460e9545bae2355e852f9541eac50da2b283a2195032b)
(br 123
(br 187
(k 7 17 0x698426e89378ac8a4e2fe81ea1706a6c86890af4cb34f28c42b356a7f5d7c0be6cd5a0ba1b5c8a1fd17e6fe9068986ead22a3c1f3748b402c737029157ead2308a6f222b13ca83f83d57e050bdd150603fabf456a93ab53ee36508c769b2181c3f84c1f207a906592d8de3b9e4c81ea0769d379)
(k 8 15 0xae254d9a5ae03d537b60380536be7f1fe555ee07aab56a6f328042d9ffb56a8a9b0f098010e8be0a7f32f1a240be4df366139104cfef2228340f9273b407c8385f26f03fa6326c1fd0f15e478c71a1a7c17c9858c5f07f48c9f07e0c4207229bc3e2411cc9bc8c0f92fed22e3569bc3d2a617f27d220f131382fc87f0f07f4ae4615c8c020541ea8920f90f885f156994860f130c6ae16c0205ed41879978c084feb52f83e45f2d0f0ae430bec8c0f903c05b62f9b337af0795b0f0375cae0657d360a0753c423c81e3ab667034040087f195c5fe829b820eb78c3cf265075c6af050040a6efe30576d54f07eeae0857c1fdd736c3fa2f6b543c03d5aabf2b98c1f5e6f4883fa0d65892b))
(k 8 16 0x32b483d1e0083d9ebe9b1095e07a81d71879ecca037f16b12bfae4f15eeaa1d8e427cb55c63eb4522e30ebfa6c421eae67b34cd2fd873c28f2f8073201f21e2f81b1524234f826bfb10ced456283ab7a609acc3c24dd85f60f4c8aa4f2d80d149f2da37a51d06f205f25727c3d5ed532f180283d3cae17c9be6cc7932ab5b6d513138099be41ba617c95c0e44472d8745f1d8086c0350c8a95032543fb108283ec13c87f6022aada3da41d808873c1d0841a8307f66542a297d22061d808141d5b0bcd9e1907f59b2a5b6297c06678f4f0b43a215ab35c21b1323a913fb3c420a5b3383a021e3543a0a23572b37)))))
(br 153
(k 8 17 0x443a4f6bb8c1f53782dd70aa391696c1c5b6ba64aa3a6e0dc3ab7565601a4cbe1d245a735c740cd72b7f8b0861922bfa4da2a69b04c0354e285483f474225dd10724211430e476551b1763a5d2d1cc2d2fdc180e2d10c464f81ea07ca0c09c1e78fe0769d30dc0f5229fc3e22838788aba07566b8449e37aa44e07a9af8a5527a28fe423f8455706139303a062b5bc2e5f070303d4863e1b49a0c41d5ab5262621886063b06cb70603d983a26ff161226e931d0884c4a1a6bb3717e86e2d80955228a13cc44bb5213ec2a9ba2cb607aa2a18e17f218444b368e1249)
(br 166
(br 135
(k 7 17 0xbf15f66316fd23aa2fd4d834069f24e2c2f9a484e634f926b4051b8921304d56932b80752d56f354ac09d6b54937e126fe7c54c99242fd8b1d19d1a8b08b642f5044d7816fcd68bd1238e81c6415a8a891d38c99243605591826e1b25c84b2b61e05f75eed03cece2dd42a340d6ac534acc4e71359248e931266b0f76888261a3a0766e0766a4d3d2e270880b3c0d5995)
(br 143
(k 7 18 0x238ad7659d58142b09e0c2522ac5ae031d2db2c32560113fb36d159bf8fe19498e43f561e7302f111029fc0705e2325b275d84f199b07ead7cab00fd2b1fc4f57060306859839ad8e43ab0297c1d7f9b13)
(br 123
(k 8 14 0x141282a485757a448a5d892b166de0535a1c0c6e27d6a9156d7a8c6f4e21359bc4a9b0044a190ebfa48de0878c7d0e37028b2c700bf88a2d892b0f0844562a3c0a11b51b9daad35d5a8f108fd4ad0f034d80e274886f070f4da4847c9b849b7f1827ed031f07dc0a10c495af85dc508a44ad0c884725f17c7c1905538181967a444a0db313b152407dbc42051381959fe5441a4d8e370bddc6916a90ebd5a0dcbf1d31e0d27aa1089c1f1ad2b1073ead0313)
(br 119
(k 7 14 0x59d79bce41e9556a44260d2741aec17ba0cc60041caead12a249f0bed5a37008880c9c0d07f4fe1b37b543f86cde0c0357914705a912b8460c392a908720e2f8ae4bb8a8cbf9a2107f45f7f15c46b413d5a221018465417aafb5cae2fb2b)
(k 8 14 0x9b0b62bc7b55fc57210f0bec70a3c855a49394a8b40fc185a198f0b63f878663c4536211175d7c0e8b654263913d1d2aad379fdaa1e551c84d245983facf105f26ab783fb5e1d8051efe1b1c4be7f0d8384c7f0fec5aae13e421075786c1b7f0995d26440e8784c2fb2f844ae8f007455987a49380de98fd4ba57006b62d13ea50603dd107c603bf588e8836f24a8c040dc6070ef655a2dc7925aafe1e168ec22139142fb0bd4b6d7088080217a96d1efebe47b14225d1142247844ba07a8fd4452ea380f69f69740dbc690880a3f519c220fea0d1d8a3608b3c9e432a244921dd5005ab0657132b37)))))
(br 141
(k 6 15 0xf621710844ebe2d1f46c321d05bf894721f358444e538b04e42a703de8273f97c14de6bab)
(br 121
(k 7 11 0x308368b0181d1d26210ffa453d8fa2221015ae891d1f75d0a1b3ec581512ae45ad958915d6983c6f4483a5b02e681a0545838278e57561fda9d7edd1931c74b64505ea5b2295ce15f05014b66f2671c3b569353)
(k 8 15 0x2a4c5a8b15d1202a4d224253131f41b08c48ab0ad71685f1056503ee68147eac36210fe8b3912f5164e2fa380a01ada980a5dada4c7bd70780f03549643746ad815149322d267237a8512052c86cb6be1a719bd4c1307c40fe80da69109c4832392d9b8720a93212b0701aa730816f40faeef4a616828454eae2e83ed2d7448b4732630ad84e5307864725b2101e07cd4eb62645059aca705ab250849e7fd4c80d7655579141a0784e063888414b6d74c9582cdca6017462c0f04e210f0316a4e21298af5d13260284e2b6994efc5fa2ca60716898e56c83109068b5a8849c0f8afda62b108981c07c89cdea61e0bfe932b45ab1d)))))))))))
(br 166
(br 146
(br 135
(k 6 12 0x432490436324881cd21907834063a91118081fa159740fdd107cc0e410671d08a34020f5158d91a1bcd372c9220ca09acba2b21)
(br 123
(k 7 15 0x13d7a058a48ab472ba398051b038b47442560307e22b3ca7d55e8a4903cc5e22d0b6370c8d16a79b22dd3003821fea3422d916878917305e25a16e9ae9b86b428440a691fb85a1e0146884940fdea427d47ee055d0ee0d41a9d74b48243104bb2083f645ba6322c4e60341c883c4e0dfa60e835dcf)
(k 8 13 0xdaf87fa255d9a403190e88408bf83642018110a224f0dd27ae96b150e1e47ee411681c66345783e6168651c2d07cc9f94d4f1064187f6841bc4be834f6f2b37c8a4341bc89a096840fb35c68880811069af345d51c18143a07c8b4de453b63c1ea0bf6e1384068d1e5d8304414ac3f91f5233e4355a4307a83a254899d839a33827fa68449f506a44060d1c5783d4ed17f49e03f58b06561bd5aa17babc3d220d491b37)))
(br 125
(br 115
(k 8 15 0x9e03ee1f35389caa871094b3a0c239c617ed7ef91461d7a4a2c3128cc55e1fae1d09acdeb310e563148bc86f35e38b40fdab830f2ab04d9f0c2b3cb4e8a45ba0513d5839e33a7862ed0bc40a9a4f85e209815260f35887f6450f2bc340c149349f0a0f05f62686e780a4f7099f74d66189a6935aac0b3e17883cb42387b0c9a1348e6b1683cc2ffdf27c3453824e022ac3eaa3c83e2d27010d68b0f91d264e49bc884441c3126831d1668c9cc310881c4988a1cd607508c7759e29017f)
(k 8 17 0x68884362a486027f4d8c8069e2a86da2248ac863201a2ff21b4809fd3601b092464420a108df1f109fc671b638b4ad76019768f14e886c01dd87dd65a4319113137883050d89b108ce080a4d814640c10f04522d1065d463377566895427a39a2550395d0822972ab65c64c1127aed4e4d0286c070f2b3031667901c1ab2683126ddb4444d11b1f4d936688dbf82fb0690c8e4d1589c0a1b00c92a70286e6d2e0ae5f44d17f198b))
(br 153
(br 143
(k 7 11 0xebb34a2b3c365d0083c7c1b009a4741d0d90c228393094d647278829f1dd262b4f27c047dcc0fb844ba2702fb11818384c0bdcdfbe4513a08934f43aace15589ea367308c188a866e115048683498836e818943a371b7f)
(br 119
(k 7 15 0x59904555586c5fd08b35bc213718caa0155c188a276695dbd8a5d31ac46883d4225a2709d483e215dc45a861bc426712a93c4ed11b9a2c61fcddaa0306561b856021c404eec615ea482070893841370e81d551c1095ea4e6830841b1d089fc0e573720c6e7f5d31)
(k 8 15 0x34455a33460cdf0e411cc119b20c364121045fcc4a916907462bdd844838720c41dde88aff58b64de3616804fe114303a1cac456e804ae17d8b494fe4d0d85f6110dd0f27934077c224e5548b7c2f769a295ea4df09d14ae8222a1a384f0d9860207109fcaf521629e550d8e974ae1124436237180c18428343313700d66832090cee2090c43375086f72bbb0382290cee2f7a3074de772195d3e5a0046c1f110c1e283a03108dc2b8d8b55b06004dd04831fcdc3286623481f2271ed221b8387ab)))
(br 174
(br 115
(k 8 13 0x41608b4746b02a0c9dbacd33b3ce4457a33c8f0bfd523a2d6908d59aa1f90fc7640f123c1f8ecee99c6933b05ba722d1b1c49edd0db06343fa0f5483d3063d3238e8e42701b4c8e494f83842077f07985a494181f3179d48c95e4954a0cfe415709a47db74019393502ab17985ac20f30b45ee58a4456af17f906111387f9d50eb745a4083cc2d610feea407d98c8e1669f55683fa6317ba7d9cc23facc2ff1c99c9fba03cc2f71d4501)
(k 8 13 0x36c70382b64adfc1124ab41b051390484de0c814cea71927c7cde8710e080e41169224fa083f144968cdd8a9193783b35628f5495a7c9f2d1d021179abc2d6c83cc640eac0cc88069f1b669044121238ce54a39055ef407a89d3e8e4d1089ea4fe454180cab38b545a8301b78427f2a42ec18b6b5abc6419c45a3a4195c0cac83260184e021b5e8d54f98c6c5add1d0884e1f106af4f8e9ac4c27599246f1903ab0d3031b02606410ed5836499b7f8b))
(br 181
(br 143
(k 6 15 0x118ac776326d564932c1e60d9f0c8bd4d8445a2f75883fa62a0eac023e11028224f373fa4cc4460195e98fe39806e327a34026223158f8142219d71cc3783a0cdcfe6fa0d2e7f935d)
(k 8 18 0x4241c99fc9254acc069f3090ca931a7da6068190eac61472a53e1f3195c27c501de8c9529f3995611bd2491c9407344c4d1bd3982f727d6677c102f7a173ab23c3206ba00c0ff18d36e221c7906f41cda2c65dbd439fd1c92de01e617881cfe112e98abcde4789d46a920de924832a4523a112e9fc840f303988ba6f476182767bd20d27540603b7522b11481f558b144fbe67984f075a0740e011b27aad7a13caa62708d89c22ab1095d7ace0d8444e5d2b9ccf9b831c1af51e571387f7526798573fa1807f95d9ea44258aa5a292639fcba49e8874013783d510c93ae032b))
(k 8 14 0x561d7f2a88456874acde039309c03354badf31176053f861fc44011b4504e22010d838cf63d7a0d5a4326909b81fc8dda5a232e0d36256f934043201cdd3697028893e2c0509e23590414192ec48321fc8bbaa17f99c1c36c7ab45803d085fedd012e83f4ae6217e627251ac05ba22009aeac4f999cd6c7374046cdc37e89456a70940f541874dc37128290827412e8021d37102824f08975b24a13444d3010453d5717263f5))))))
(br 182
(br 159
(br 96
(k 7 15 0x989e2d08b0c7f59a69b86b61aed4e4d370594c9e721b14c9e3fa68c88b1b1c8638fd4e49e09f6826b5f01ba6c707ef9e4f133723ab55e891593482be3e15b0de4a69b0ce08361f24ce41f0b7b264390b55)
(k 8 15 0xe947964428303d4ae992f8930d9f533a64726bf84f96d84e6c2f9fcbb55e2819cc2f8f93636118b084225515c36997083eaa178e88aae6a92b01f9b15e99342dec32159b77673c5089fc0abedb2b09e111f0dc581f10189a2c5a0e2fbfa0cdc379909fa390bd30c8066887ea831949883413f86cac07374703e390d9585a16838902c6e8b4d0d1ccfad108e935e9c413d113f43e2732f9ab8e5617db6731f0db1e2cd11905a7d0da674c110d865fc0886f4d860ec73763))
(br 165
(k 8 16 0x3d0fa457c4a5763885120dbf833ea9c4067341548061cfb552361bfc06541a7499c0554d183e32a6701ac46cfe06c5acf1fe83e0fa786f040401552b37042054100139e183fb6bc1ab4ad94410833280c463d7480e0b64fa6f2a0fbd265b2cb08a993893f28e6f370180a0954f61769766cc8a6178e083c04650197decaa560b094725f2a86c983c994046fb3706d26732b17e6c370d8b)
(br 178
(k 0 0 0x0)
(br 161
(br 143
(k 6 11 0x3781895963dab27817ea9e5cd719114e29e07808f89e9b09af4141ed59fc0e00346f2650307c329e36731220fd5229cc46030ae06457937)
(k 8 15 0x1327344836fe2107ea0f5705f30b442fb012a81fd1283f9e0d3395405014f2b0ce6300958d802493795c571140daa8ef26e1fcdc3600aae73ed6bf199f124538c1910dd92283051127f07f680f522b28d7e3d5af2b07f20c83d40a92578e32bb5f54af6506de4ac0c448f40e07b5eec275edf5620ebd6607a88c5631c2e181512236b9cc1bb6678363d828aa02d73995b2812e1814461b2780f774809b823cf03d486542626c2f32108cdd3e1f7a0dde41a0358c460fbd5581f73719066e6595744078086dfc35f055655db2f869580bc401d305f28eca566f0393))
(k 6 11 0x18c06450ca543195895c53381ea4509819b8c61598c9e451f0c8de2dfc329561ab5a2591c954424553)))))
(br 134
(br 161
(br 146
(k 6 10 0x9ee192680a3603372ec6b06c9e0a6e669760a326927a648a2705378e8029b8ad8c0eac1a43c5203ab4891c9ac57f)
(k 8 18 0x188ac7f2a85f3370d869568bf2ae4f391497d86890feaf407995637ca2da3663791d7a8901d68991cde4f07e44e23cc8aa2639371320a6fab0f9fc371ea248917c86281c33f8fe2c613c726e550fa24fece067af03ccc4de37959b8262b37abeac19bd3f94ed88e494888e6f5063ab0c86c7ee7b3922c9ebd5588e310183cc4c2fb0dcfe7b4b81c18814dc3356bf3e2646739370f81b6d89a726ebd0faa9fc3714af95d1422b8dda6faf408470d9baad027fd5092d54091cdc3e5f4d9fc2786cdd361f3fc58ac146aa7c5a17b84724b346c74dcde2b67a2c8c81890f))
(br 155
(k 5 9 0x37188757a0e80a028ac3a1f1372b9687cd76550fa243a6907c0e1d7f1fd2a1d3747)
(k 8 16 0x2f805518d84400b5e224e3789c6d1c670784e1ba901959b9dc2b03fd9a030d6970f984dc6770943a053140a06491587c4b402d78acde03359dd0e37560943a361f6443e11239ac7a00c146cdc0500cee8eaf7a0853b88e88759afe68aa9a27f1fc07d9acfe8702e1889b8461d3795c31919dcd60c95d9e0a83298fe6b0fd4a60723570202b1b389a41f441c85a53131d19f65356036aba333948e55c471255ed6cd688b436471311c3732559c8e813af54b341cdd364b99c05238926e550d949ed7c2b8079924ee22cb394be886e0e1d1527702899173214af8dbf9882386d532a0d93c74527f1fcc4dc3f981e07ccdcaa8f7a8b4d)))
(br 174
(br 161
(br 146
(k 6 12 0xfe9a6558a4432079d7b54418d80432652cf54c68e26829b845490ca45052b378847f08adf37378641e665afab16666ea934dc2b21bd)
(k 8 17 0x18cca451095c158e566f15ef46d95c9a7c8d27cca1b268081446578b2ac3645038a4ce8d6395c3293f5a818b1592404dc2287c4cfd538dc465791c239319e464d37116f59fe589169b5eaad9fe69a243d03d59fec65e9483cd8e2ad263767f87ae341b1b2ec8e37f2b97ce393003aa1fd9b84205c71480ea3a04dc52bd4d95d260f3dd22d7a3735c65a61ff516376701fb618667c619b86457069b23456ad07ed149fe3016c8498150619488f7b5ba0f32947d8de2b409163a448c81431ea89f07cb54041e83cc8c23dcfac71b05371c6023d3ea6d7cae1e4ca67319b9bd5637c042f16b88e2d022b932d))
(br 156
(k 8 15 0x1e9140e01c4f92b81eb52fe21168be13ea9538cb741dfc3a21b908a21138151a93229e0ffe492d4381d669f228088cae69477903d03109fd9b76eb3e958460535abc4eb31ac462f894ce1fe80814b43588de44e0e2215c5a7d4911417ba4d783f127ebc928e366e6c80f902d68eb1946ab4dc4a19388095eb9694485f691c405960a5a1380c2ff1e8aca922a7ebc7d69c38d94eac4f8d8f54e5587f5028db347a6e26d1d2e67ea9dbaae1590de8356a4c64f725336c8a0980a1d7f0ffda216a81d49581e616a84fe008e86c22de4480a89af54928f22715ee993395c3aa771036a7508177ca7b92d6c85abebd3793)
(br 165
(k 7 15 0x45aa526215caf41bb3864221f128f48a1b3744a4c0420c5a36013765836019345af474ae566181402a8db26e36014360fd82d4e1f12809b23b26fe0291d9a2d4595d7b360b40cf686bc112914051c0a1be0f5a34895223af0ca5da911a39bc6cdc0511e236febd95)
(br 155
(k 7 18 0x18201602891e8f9643a2bec1401c7ab43843bca39bd5e0b0ca8361e08b40432f20280a5b572a0be053096b1c04ac09d1d3d563a158441cdc3587c0a0146aa4338e4d6a730809f40a6f8e190f253190ffa6e0e1d7f053113c89c3b5a9b2a4568902e39095d7a058dc371d2e80b0e8e586111b83e2022102958720dc3a5618c3e56166f017f93)
(k 8 19 0x1b65695832984195b66ac4207c1d5a8b49b5d0606d32a90b018f5fd9c390f87a6e0dc9a2c22c9a2cd6a7679bc194dbe67b4c2c7afe0202a4d0e051b498e522cf17f6ac8e5300a361159417fc1aa6ac0107c46e1b9324d5642560150e3602c05b326fe8b1d2b5c691238746f501eae317f80402a249406298e804b40b71b347a53650045b060e8aea58c20c05e59a0f8895233b04220b012641f8d1804146c39579741b57a460c1d00a294eac35d586d0e052101c0a470ba7d056c8dbfca9061c8e836009b236163d0e91dfc2ff8b446ae2bd0f56052a40e225721c6c866e057a6f)))))
(br 198
(br 86
(k 7 14 0x194020d95402295f2ba2c8205aac020dc582cba1a0354988fe9a25126f25f019481fb22d564901b445f623aed564961b4406ca5f41d3084b9208f6ac0b0bfaefa391b1045f1f06ae49202268a572af823c81a490e9880d2fd5a081102a4e0c920db9c7)
(br 78
(k 7 17 0x17d85fe0d0aa8e62735c89f326caa213fe2892837185e2235d24c231ac8ece6ebd290b402045560f9b39b866e47a0cc598e82264d0dd5a033f86e7f2a885277265a0b28fe29278714f039ac0556825d088d652572d19586a935b1c9422c4c044a4d2a4a536d102fb014d95c17dd5a08f9c226d3c9a026324ca46c4126c6c22252137425c75579)
(br 70
(br 156
(k 6 12 0x1725a49c188c8202c9f317f81e6250f88cf5a41ab1064c192b93c576737130baa941c9801559adb61b2d5485fe6ef200e5a6ecf15653039e4047ca90bfc64071b5f)
(k 8 27 0x47aaf526249b862a980876acae08e1fd5a647370fa4c36be03af48ed10ced6a15381eedd4383f74ca9c31393cdc3611d7c0f71939b2d262602064344985a0c6e8b0c89956723a0c8b4025f9b311e89427d8c2cb650a9474989cdca6b963af95c4a10af44b369a07f320c47b91ea7809ba4c42ab3e86cba10cd95c4a4d792ac32930db74be17e4491349ebd2384c9fedd396588e1f0386d26ab69af8f404309b8f261ab2fe795c1384e061789b884be2bc9aacab4995cb594093862fa7809b884af10d5e38db03e62c924704f37108644cc4935f0d41))
(k 8 21 0x31caa372b80b561b95ce65abd3745a6908aece6976580d7a2a8aba64957b3d2203ab5e898e474730d8e45b36309554eab0f8dcd2be0e6370e83f46c0e037f311fcc62b9545a1d31dcbc894b93d07a030eaf66cfe794d04a2d0c4644d5719c6cdc0fab872cb1e8146d36978b17c3a033397617c95c9fe07c40637a8078e3d17dabc2f81e205370f864ae5b563186d626735c7aca17ddea08572d08b743624aac36832080542d58dcb44c377929))))
(br 190
(br 156
(k 7 15 0x224ff72531ae0f30bfc2fb5481427c9740b33b64903e217f8d64124a0c42571fbb7447249bee5308b444206536b83cd7217fec8d1d30185fef65d3ebc87fb037a6fa01fb389acdc9e8508c682c3a032a1b8aaf6535f)
(br 155
(k 6 14 0x186533c87453555e8044e0fa3e5910816ac4f0e814026e7bab3ca5d5e63298ad1a1d00bfe384f009b9a4fe8e2a4ab73029585f7b0d93)
(br 165
(k 7 12 0x6f100289458d9061b928047d940b26910057cac8b1169323e989d941fd2f868159b9bc1702053c97c1b9ec028d652fc9bf89e992f84a3e05719583fb261ac0a3a01371cc47163e80a571b85e2cb7a8201b018d3e814dc5480b02a71b7f298fa21bd95)
(br 161
(k 8 17 0x17a9533834c755a2dec2cca8340627459963465551126b1ec3a67078d597aaa18e4d7a8b3d8d91d16054497c429324dec6c5e9ba4c7b069962eacab5e99555a49501d315fec55d81f4a9a4be07add82545ee1d399589c7c01ca83fa256db1d7d58f60a158dcf2699309c0206c1b14c77b866383e6c523a542ecc646c31d372aef516932f4039307f4f20eaac4e858b7b0de011286d9a2f75ea2d8f1a9e264c65fab0a70ae8c77664d7add028075c0940a1b13b283fa1a17888cc67909f0a237b57)
(k 7 15 0x67f0887ea872b319ec77ab6694d162e806f2db29994db418d27ba90f636ab2a804ab49a995d94ac20f0ca65723b5d8e5623af20c688dc429383793bb18549cc6d565500b5cacc36bb183fac70d0e4250fcc257d03b9aa4dc4224994563910c38146c0eb49ac0aa9014d6af158f67754e98d90e3ea35755e2bc720cd72356095a5d27b028740421539581)))))
(br 94
(br 222
(k 8 15 0x17d85eebd638a4be2eddc7a6f03657653b80e0400f64f6e1d3b91e4c51b579480a1b210dac5e45257098e5b66502f732d595c811b58bda086e189044c0bdeac228b0d9cdaef26526d7cb58c4d8f75e17d9885b724da68ad15805ab158bdc4ca58e16028d29116842d307cb4a40534a083f72c707e36ac0fec1f353814c707cd4e0f118da6ad1a6e34b4c34814dcb58e22124a40f520827a828446e6b811b0dfe9a1ac6c669b88505724dbd95)
(k 7 14 0x1fc56ad1e89894de14eac423fb09497cf281328192b8b78c421b0a57219062267932ebac47414af43e2b93d15e8314989b85a470d97dcd8cd3a30daf452af298650a4d6a829a6ee51935ce574c56274d85a62912546e2f988d8af54a85ee5253268645313a442d4d98864364d07ff1694d22265202caea8244d6631b132f98934ca81d70c49a1b730b))
(k 8 16 0x1f009fcaa114995cb91e804521d20902b96f0880c3ca541f54109ae4c5076047ab9652b636097293518c49a0287c0fdbfa5452ba48b452632fa5be116583d40627932ad189a735c81d7cd148a495d482917bb05a6b903b1c7f491244db7da6be62249480f7210a689e84132ad732a6126d724d651fd241ee1614a557a870283e7f03e2105659e576935e84caec6821bfd25524a2bd36624d3c904ae23e47349a09970257638b))))))))))))
(br 177
(br 102
(br 119
(br 164
(br 178
(k 7 14 0x441f2f8d4260a4707c45f278380e7e0fd8981c8e3f07c4d4971a9ec7ee41297e25424ba84f60a351107c84a4b201f1310d9c42f51300f10703fc0a5999194890388c4cef9625cb2266a3a2f814239a41c0a6fdf418e2753520c1e17d8d474052109)
(k 8 17 0x2ccee061d4186b540388cd4d50f1f9490c4a0e906465d01e20707c4722d12b6c3425e08958e53c112a2cdb45869641c029a95844db194653529084ac0c0544a6489166640c3e3b52075120a411287896862600aad25ed8ca830eea9484c4a5d20b5cf607c74110f80c7e56748fdab5e5fa9072129abda1a382bd2964be8e051088e3e37c07d4ac0ffad3bacd5c420d0e2f602cbb5444b26a5488ff21ef8d4310d072a4462f8221f3502cb96416905528b389a815ec18b7cde1a0e06418350e8b3887fea91c4d4f24487daa590f1d09))
(br 161
(k 7 15 0x3e472502437fa2d8a07f8762ce629350d899a43e398a56206c6a12db8b470263a9a8865c951cb4cea5837c8944c1d9cd0a316f11a3a741f991dd29d11c5f3160e12246732c83f1c9a5868b16df09298091fc5994a61a29030d71181c06734567a556243472b)
(br 165
(k 7 11 0xc4b311c5f20f890246a3f668b674a6160a08e0ff0dc488e0895512599d350fa580557d995e8e2e86252af2188e26b44b8f83e32a16b108b5202cd40b2e12c35795f12278141941ee166a2d9d030523f07c447f83e33a160db9)
(br 159
(k 7 15 0x106470990cac47ba7512159c8fc1f1faf93a4729ca86af4844075243130b0475c87c4475c80cfd2a1f2fa2423130b29016222381f2a9059580ce22d054e81fe9704c062d1f03ca887d12381cdef213c50a1f0181c5a7215852591101f24271169f83e8937c56138303dc05e88560a22be120480ed1768be06952f20dbc032b0d07e12b30183403138b)
(br 155
(k 7 18 0x4487c2c1a0ffdd273259748a1cd1427ff7dc21f13c1ce9e92e83e22d1de0953de1f0514bd21ff8080ae61626044ae1ff83fa26733b88328d945a5d0504ca31cb29bebbae27bb404e92ebb85ce8e6116a5ae34b985a38965f2e91d3b620fca9455895d945a1a560f)
(br 166
(br 143
(k 7 15 0x7fa20b4e8d4b20507fe7925f780a25f1cb223352aa5c44762b029ec130149f5e07d83e8813072e81f67b11826053b7313f2d59d09e354b81f60e7b1181a28222b0475a5fb8b4166a7315a5899a401475980b111dceb160c3f2743f5378be45e1d85f2591104ff07c47fa2b30be4839d62a58023f1d8e40c3405898b26a791d)
(br 171
(k 8 17 0x2c42cf22c9a98e29a90189ffaf3ba746a590391d9a0308b3fbc6f952b805e68ec06cf1f3441c6a58ce8bef64119a8b20e112289fa3841c3feef9a403a2174e47e130315e743f4a8743e570539df822114153a355908ef235291db1dc421ea8452a0b778962390d8e012c88cd4239d08ddfa23fd2a4a917d8265d12cbf54a9ad07c93a1f8ef440b2273315e60c178a4446a5721906463b3996869d13c9a203039d8349de89cc068a6f8162603115f)
(k 8 13 0xb56898572338966542c9d41d5a11389a8e27e01c1f22d2fa0c83388ec832314964e6ba13fc5a6fafa0dbc2ea59064673148fc2d1c1282cfc0b391b2a325508840f72bd060b0e96546d296164ea853f214d472220468c8e1d9683ce89e1107d7c6a0e1f759640709ec8391f1a91e8cd159ab57c752d14978591daa52aba0eb79df8a570d4a5c407564767314ef88c2fb0b03)))
(k 7 16 0x13e4628d47e165706819e4a60e88325a29dc073203a85464f089a86a25679dc5a07509f81c3a3f10ceab40103b847fa27304245508fc22a3cb050e287398e8445a6a0d4843a3b1f14a763f08af8584602fd05008fc46ca258465fd1fc47f06110b0f2712fd48f21d688ec011f8f61f1056bb2a0d144c028046a11b5cbb4a110fc0d152a1f84402236b80c2ce68e560f)))))))
(br 135
(br 124
(k 6 14 0x26c8aa1668347d4e1b094e905723d096251583e2503aea84068191d1621958980a128e86eb4921206c2505726a99)
(br 118
(k 7 16 0x372e0103a8e2c4245a35c425720d68ed50d884ae1203a0ae5649a0b0052ea303937160fd9222168b8ba95c257216a68343ea239345a26a2c5a1bd2058432385a6835a21b20b283d086b40e124117)
(k 8 17 0x23cda743ad10758a7d0b8acd4131ad1e6558a3ae4234116ca828e41688b858a41098951d708d4242e4a134d4ca3d0249b8226c5c62094703c73a2b91f195aa07b8ac621704605509a84835175880c05091313a9a4b04c5c92228ae4eb5ca85c6a4909430126a0e8241644171b07fa2b4bc1f303fc4d4e0fd9044d5aa490932e8862092299546394e85c0bab52c4d04840e3845c0910c0e2381e6c4a4886c0e1209a08345cd4760f43d43058b90476b93955)))
(br 143
(k 7 16 0x18f407018f71c167781dce6c24a180e9c363d08ad8ec1b608fc23b9b54760b07550441162924d26a0519090120b07064194705cd8f45c278892518445e120d350041402cd8051d34621cc0a560e86acc038440d1d8c82d7c36384e40750895cc393b5511a367102d43a9444366997388940d07c73f0e8481e3f41d1)
(br 151
(k 6 12 0x10e138e1307e160c896420739906013f2b253d95442491688a1ce40e95398250b4a4ea22073f0901255108fc440a622a824b6254c8fd2a2141d1)
(br 155
(k 7 19 0x2385c064d0fc320a4fcf61f16828c4a627c4bcaa160fad0b8088f8fc325604432732b1896ca5360f03d362e8e1a8f60b220028e1f1f85ac41a0587d465302d527d4717075f43804e6c149b2f53a1c7aeac721)
(k 8 20 0x1aa27b81ee070db28d532733d8b4761f1fa540bc1f28308abd4608a38fa447e5b5f06556a0c4c3fa24205a8313d10f8d1110ff21b178f81b7b210c847191081e6c2f015f0589185eb23e689747632be57950a4fc249b108745c651181faf9485d368e821c9e512638a4d20e8e55c7e221c8fd323616c6e1c0a3c80649399f43312470db442f3d8a402158694d4e10c12a7209241b2ab1448c88e7e5b050bff6780c7233a213a71d82d1911b3c2ea71f528fcb20fe38e9069e45a63848f96dec3f0f9a21613017468e5b2911d4e3781a062910c8e163e3f52ca88af80b02226464d051058e3e1ec723f0904c1a3f2924852821dd12131))))))
(br 92
(br 166
(br 115
(br 151
(k 7 15 0x2bc45a2e8a5aa4527fccdb31eaf494010ea1c5b4e2cc955c112106407ba49c566a1038c85f32090d66aa2aab815a44212c04ce21629149223ab9540f7a17d486c73a90a016cc981a210711154c14680a79a82683cd14324324d741a57084ae756686421c54281f3c5d2b8740b2b975da2f1087f58c21c98bc826b30c3fd075539)
(br 91
(k 8 14 0x1c83c2f95924ce0f1a856e8978f2628727ea4c841a9697cd687244ba47af0325655315591cb1319583e42f9618a50e56be6bef1873e01d881fde821c83d24351c97c9287be1483c016387563de0fec3187d5d4378878a4ba0f3314bd45f792c6fa3d78bfcc31481e60fa905e255434510d62a53391a190e94a73cf17c9262b24a1d1605f2828b548ade472ea27cc607c88ce45a01f6222139afe185aa933b3d4a522fb27c1110af8642607dce46a2f8e496ba2e80c1fd03cc26df0f0d)
(br 106
(k 7 14 0x19e0fb9ae840f116b053d7aab068aa454f95261b1af48a0d4f89b388e4591d26bd0d89882471f05e60799c5143c209228e2b12a1d162d4f2a40654a2b48061e27dc96a95394bc8dd690829327c85f6dd68809bb56c739)
(br 101
(k 8 16 0xbfeaf3591c1aae0b39842496f88d17dd08a7bd529f2e87fa43c50037a4d108447c2963974868a148b44fd7934e2295e80c284fb38884d68a9f3190d522b638a51e1fb1ac2d1155af6144d9c1f1259c1f2d24d5c3c11fe69089bc4ce9f0ce239e10c8e67118503f28521a9cceaa960362cd62b5192493430347a0b099183c04450890c421bc73911c57e8e1d946b050aeb7a20b1d268b05fe43548a704bd49c284c046915924e64355351524371229cc27d14df130fd99c456cb9a94358095d82d9d5470bf2732a86d26d522a9c9622a181e83162179)
(br 96
(k 8 16 0x550fb3d3e4d149161a6f883ea6321954d60fda78711f35e78a44c279ad0fbe0a3fda1c5e6751a9f140331c5a93c36b6e9551a6703f53c522621a4c9ea7451550e11d262d07ea344614936881f68d358e22b498bce79e08a6966523ebe07fbba434282d820449f538ee8d752437082dd446b888ebe01a08340689a362c929e357744617d99c1a588bfc554354846169a31949a83e05f22609c592c57062c4e73e0bffbcc617cef847ef219e8be6b41806824317a2846ef548b4a5e447ba154e6b03f6676e8bf3cdd679ac36c1690168648eeba81a230650c169a7206b1b43a28e43f645bbcc6296707a260b48b7c8b6216aa4928bd50f)
(k 6 11 0x5d01a14932f83ebcc707ecba71ef2487a9d9e71319528f38a9d545a4963b393ec731b541e39478b48682b1))))))
(br 123
(br 151
(k 7 13 0x534e3a2148842825485f6862d6387fe17ff789e256f2e9dc57b8683e21fe51e6b2c81e44191abde234b0ffcc78e0351f6c108e0d1e634306bbcd29e2292814d6210c90cc6827220c165d0290c64732090882071d95)
(br 145
(k 7 11 0x563a6b07464430d87c491d168861b0e8b44d9c5d0ca8c160585e17b5a8c1f2baef27d48a079c1d794aa3639594a1d49392445d05a8d075e490f13e260978f45649169828702a5cba0d195f)
(br 169
(k 5 9 0xf815162497d165780c0a8bad1b1255a5a2f919cc5a568b5eabd0c250c95e3e8bc7)
(br 103
(k 6 11 0x43529de3c9149c1924d6411ac8f24d681d9f2d6791486419576a4c5a0b035eb55de49228785e2090c654a2d5f)
(br 109
(k 7 16 0x15e133baa496b327f150623ad23c5a9b3787c423432085221eb92a231092c66af8b43e28f4190ebc07c9bc4662160d84fb598355f4683478b4823a21a0d8ead03683d9169ae5406eca0cd62618bc905cc6397a8cd624dbcc12f5f1586d1e2d01c8d2d429ac5e17c3f1b10ed685a2fcac71c6422979620d194103)
(k 8 14 0x6290c1ac951e36550ed78c43bf7c86c7af47a6d06160e8c83b1685074720f25832927908d8e63864e62c8b5f41458ad7a178850ee6016086c5a458b46435764c6ad4febb3d52191d1ac3a77efa2d3616260e0bd26c1359c9655e5e57afa1c626b249048431a2c832ea324856423a2d0d9822d319553ea90786379618352a9f07f585a0f35d88e4641b114261b10954bf2695152ef190586c93220050a9519c7a703))))))
(br 143
(k 8 14 0x1c9223d57a110ac4f338880c4c113903f210d0ad24a6ba28704f039a8e7446cf21ecef05888bf44360bf23fd0583af8470097964ad688d53ceba2f2a10707a94b2351104c16039c894f262846079a281c1a673555169060d03844140723b44039c9e46aaa0501c0a353c808e88a0527e43f957b0c4a1f981d2b08802c5209a8560a8e19c2e93c1ee6a05450682c0c6e4c08e8b145e870d8740eeb3c8360d715a41a9341ab1851688a6ca7975f19)
(br 119
(br 171
(k 7 14 0x2c93caa0507cef54e886d5a0d8745d2b9168c9edd23f7aa48ae26a0295e1fb038945ed10445e1b34ec9c88aa90bc44c09aa4d44607d1dbe1d34e8b15e41f2354710fcf14d44f9d02b443e13f6d1d517f2ef1190d8e4b0b3989869d179830e607350e706231306ce611792d09f70886c14712281daa6a114449e039cac43fb398d2070516e88363e035f)
(k 8 14 0x5984c725f022265f0b3796617d680ad2348393c08bd85a4a075d06a225f2841d06416f18e73df1185a2fb0cf10bf75446ef39c185a382171208b43a839a8e2752c8b4020d54b0caf8a16aea5ab44c4101d743c211691c44d37a0883e683439c55442d92c9d4222d4b1dec1d90689627964c6166f62c189e82733a1495427f8154655ef5485f4516af71445068a45a2fccbe2d1484c1b8a5e03dc44f5f1686a07416f02f87c4261bef078a77c46c5169862fb0b03))
(br 151
(k 6 13 0x19e73a2124d4ee20a0c9201c16227257338fdc8f7039243fa929ae8a6d0eaa0380f8e2f028b37a044d462490145e7295d105e6824273)
(k 8 17 0x6c21ac4c6a9012ea6d2a321bc5ccae1d15dae4200c8f0b2a5065603249208381484ae87393490ef3a20f86411ae8048e29248c9c47207ee8a94b200c64de0b0d821b107cd74474d31ca47c44110da9c02cdd6083eed211ef23934052a320d908b4157cc41124715b45a4268735089281e8ac7f68619c1f3a20f238f82bc4950a6a110824306e787ee1788b654c10f0502269d14883e61b2c84bd121965c43fe875ac2c9a8bc7a3107a4845d10983d04840e479044320924e28f6700e326881c94822b24934d554249a8e22d43a7c87351885a263e0573bd))))))
(br 156
(br 174
(k 5 11 0x178eadab238655684c0c4505009b84b0280754dd368ec34124aa42b587aa16ef77)
(k 8 19 0x13931ea6c421f55a54625f0b549042f98821a27a91db569e4ee2ff634a8314d9092ac7ab15ea31370b7d0bed15485bb4822fa3dcba55904ae344f46295779057f2fa104eec6a98d24d563720e087fc02d597c38924026e5fc70af0311814dd1c03d117fbccacd0daa55556d74c849b2837644f954932d775b89740bfd9e61b00afa3dc92004dc364e95ce1d993558147ee05fe6ecd6baac1943f71a02997507fe03548926a1b91d52f220d1f626950dc42a55fc72b10726053a885346b9bc064698e0625919d4026e054724a0a2862339dc7a653186d54be9b0f8de0d93a132b6ab29c468accf58c9a12cac92416a836d5598fdcea8aa93704d3a41ab8f))
(br 174
(k 6 17 0x1ae11c74ae214aaf4bb7208475aa0b0866c2fbcaa681c558dc07058b027e8099cdc0701c064c866303ccae8333994961680814dc071068603265fd51bcbfae8ec341)
(k 8 19 0x1c7442d19d2191c261090c2647311e9341087656ac6e3949b4675126bb6cef9f132540c5f188dc0603e4f603fedb2317f60feb6c0ce6076ac420549eba29d6050c8846e860ae46d745588c67e740195dae8a39a189a08c59d7713e26194be8a5772b30dced4ae39e98e04682a94501fd1c9b95432214363a5675129a1a1ccdfa3932fa258e084145fd71b9a4392f87c4237638bc5f4ef74995528a558de3c7b11c378f4985e2014f90ce4a97791ce643478aa8f07d446d7015f05fea90050c4c11a3a9c8f3153a9147bb90eae54c43de391d2a7a6fa2c1563d1d3232a19f401456281d029648af62d4f80517c8b46e4b43934d98e433a11ae48a9d954d0b))))
(br 155
(br 164
(k 7 15 0x2a432a6893192e5e325511d6c7e0501e5b47029b884f607d5c420705954893f93295e8429ec521fa87e5bb563d48ad0763134491cac03c06553d8991c55088be247b05931d0425f0caae0b3d8744255051303c3e57479b)
(k 8 20 0x1365f0c97e3f20d222ab6c0138c9ce8d2d73996d1c3f0fc4a2958013744864229511cbe8a7a11e6012d9ba258c897708f5bd0e80a429d2ab1c9f5a96a5d450f9647f266fa747e0137004e6052cc9a6c551f01484215f7b1b86e5f0fbe86e8e77952736b92caa0f12a45e217e0c96ba8a0857a370503e2f92c8a429078809f80b1256064142287f5c5a73009b8d312970e8421177874ab7a7a028af1004221483c4ba0a5516c9bb85845d702804d65b4facc9a249940adb9b5e832a2b047e564d2c80e4d121304fd7029ccb601375e884f4344d0855ac71b974f48e070f))
(br 151
(br 156
(k 7 13 0x120a159c4f622098140f36d9a44fb12aa8fc5b8d5181514ae1116caa27c786fd2393d5c550288848ca872484904b482c9e5a473d04565b523a69ba6c0ce3aa4b608c241c9a328aa122f2681426db9b01c56653b847448406a0d543a571f844370e81e202094965d65168fd069a631d42b83388b4242d175942d3f7793)
(br 161
(k 6 10 0x534595c7e12406ae5b458fc14bd2100e9611818164c57452185f2636d9348cce0c954d211aa865a62ca305108aa2f348147eae2a8fc0a234f0937)
(br 202
(k 0 0 0x0)
(br 166
(br 119
(k 6 9 0x14e07ea34b21d19c067207b8765cb2ae028dd3c4a98c8c421edd4e2570e8288845a343f6851750acf6a1ed5c9a4f2355)
(k 8 14 0xb36903aa80f90b5a43f03074ac920a19ce5c2dd3d92417c925c24511a0da49e114143a4b2a8564b23570ad064f5b1d44a713fd112ccf420f9c6af49e248ceaa1927c7875639cb34b64f1115346252493d5ef4322f012d8be3443008be8d1e29d0c9aaa51acd5c9f8a2b804b6554583ce0ddea925da88d1c2d956d446863b43f51788c05165b27e3a28024f3a9f8079aaa2c9e4f8b45e494593c34ea1f9a4717503ee9e0b1107370de61943aa52a591f9ec5b27844ea710c8fcb2862d8644f9b03e41c3f2da6f1c5097b2c0a230c844195d0fc0e1175d121))
(k 6 10 0x1b1c8516014890b365c444328b47e160625932288cba3fb52d8044ffaa446865f90c8a3f9303ea554332ebaa40a3f022a70c9950c045d230b37)))))
(br 135
(br 161
(k 7 11 0x570788c07a4ab43f52581c2f591ad10b481c924bc519c023f0383c962337090050eeaa4dae1e9501d2608c0a0f452b9b837230c83d2c246f3190dcd1cc54594c022b75cea53458381403ba80a1e013713)
(br 165
(k 6 12 0x783f1085d6b499a22032496a4d1e19458dc4a074425988d6873253703c0ea422ef9535a860b4863ff0795446921208864111f04412392c9f95a43210464c4a499506e92930d)
(br 166
(br 174
(k 5 8 0x15cea6ff1296e5c3f168dc143a590c842373d)
(br 138
(k 7 10 0x15a210c8155c593a908043a565500915164acd109b8c50d388ac0788eab41c10d5c7a6e2115c3a8b1e914ac0d0307b570e81f7c475a261286c0e1d002260e914ac6e10cd6250d0eab41d54213d4b)
(br 120
(k 7 15 0x25c3a0a2d27c7c7e550e866b42798fd1c192a85c0da4969327c86690bbb41762a6c26060ff07bd148b0527b207556fc0a02bb5c45a560d6ce0fc964ea5ecd085c42e191107bb2552187a968501654053f4901f28f35925aa053490c1f89699c3e5537)
(k 8 14 0x3d094dc8c8667489ad548ab34f8841716b640e915a90c7fe2c9fa543d53a6d0a118b248ac2e0a4b8f8b1054681d3e59710f5cc3211ea022566a3c852d0c9ba4c190644c6e42ea3d7539a8d9a1b4981d2e119298c2e670d8f4dd265a388ae5c860a219b3d81dd47b10a4cd29b03ac81a21171b9f84203a5c4436b612814963d1917e52cd8f41a21172148c0d0fe22ece27c3536a7730340fab344f760b3a1dba328f555d))))
(k 7 19 0x86428d07fc1a26219e91c0aa71b844d2536d83c5b42bb4461b07c522636d90d12ad238ac1c1606a4cb674886ae0bf40a234290cdd165b0681ca6263d8588f11182d1c942d6a4ca23472b8f41610c4cd6a3219b))))
(br 143
(br 115
(k 6 14 0x8f90484cf2ab6a652480d8a856e86c8e09a3421899e83413110d84ba41286c2534040d8864f0d8681a22120e0049e07c509e994547ba51c0781a02074f1341)
(k 8 22 0xd2052d81cb2ef08c2c729f07ac4063f9b229ec02d507c4e6d2012481fa11339ec5e1302226c5430451c360860fca7cd844160e15b54b25d4ba6c971119077a78041c8736831686c1307e8f54e0389e605115b0f4972d81fa7b1117eaaa01389f8492e4908a1e8248a4969551680911052c8bcb6199b06a682b418744c8e2a8144659154471a0941c34ea835392e6f2a86c97051105e229e5c37ae591d0901e3a0503fc130715a08474b08a6c982b0e9d42287078991c1103e2327329ccb53b04070d39129cc5a8d0ec980f8c780c1a5f21515062281ac1430051f0a9e1cd141a2505a3d7554072948e7b3a888044a553f090076915aa96c1e3f41d1))
(br 115
(br 179
(k 6 12 0x6522acca55adb03e4860fcb43655219051a1b451f9478a02178414b8567314527516884ae4a870538a870709)
(k 8 17 0x14293887d8a2322834422d2b8493e2b84a093403e6858d07ed61f3888d0bbd5243058fe8c551199b461b05b6c8fcfe3be220e2d09a02d9169285a2303e42eae8f090324516b144608b14044a57478489801129e8123f0786402713e88822b6129682e090bec232d57025ef0d849363ca40d9a45e5524ca4db0f01b4d0907d190d142e0247169269280c9e67570c5a3290259c371e828e0bf15188d0e8a6b8650e42216345e0521844710fec19d7a30116894ae121096c4724d0e420e2e15c932105aba17d806462e6f096d8110187fe132fd80f881f6d7eca5b0cf932a3b7a2845136dd49b622d48594906820d2b))
(br 119
(br 171
(k 7 18 0x109aa7377aa40641952831317889fa6f1940bb65d45608be77169f8237e0086caa290110d545e1b019dc0359154471a8a3b8bf7390a555423a8a414e2222d0156a59118460395388a55c419180f95502908473f880c55149645e23a122b884221d15c0e110e8980c25038751c5c09ff5280d8a528a435898d1c42820d)
(k 8 14 0x15a05a684cf2098b839a589934de05410552f2f848029a2f906ba172688f74105a593c230943a1217072a512292f1fa841d5685f6a9598b88616013784852174d114704216051f8b2231685f6c5155525f378b41a5e0887cb21d10b88481f5713e22259108f60befc8eaa02968fca47b0434607f9785e0483de5c07c482444740916b847259388223a211f838b8c50b03cd0a2285a16471f94816129a11a570e8841a912c848a48e5e047ae1263174103))
(k 6 16 0x3a522283e68d061249208345abf3ba0c24c64920ab9ccb69b1ea1c7e2085c171066c1a4908a2464b6be2f8a42e4121)))))))))
(br 123
(k 0 0 0x0)
(br 102
(br 187
(br 119
(br 164
(br 105
(k 7 14 0x3aa64412f00f7e103c5326a098c49a2b4c8fd77121f02cee2b03dcd40a212915a1cddc09d63e1f8283e6a132e5914621bb4391257390123e5920a24d532eb0284fb0282b1f028ff66a8913295d6caf6049ecb2179ecbb991a56440bb4fd76993dd286bf8771300f13fd8bf269268291d12bba51a5658403fdd60788ae048e89224052fc81fe8a0f22566644483c48959351d)
(br 159
(k 8 18 0x1864fbf5785a0c830921837ec48ac0d1181c82436f3351c210aef61d2ca147c0e960852c0fb02c074b11c493c1d0695dbc4d8407d81fea5858462f104fd0d3da19d6db118178cbb0c226f1685817b8595d0c4c9f3201ee8d2e92296db0b09975fc3e4f15df91c0b07d5b68b418b4de1a4109687bf378b4a42087ea6925cb9fc3e7110849f813069ed0c4387c9e1fb178b516161fec2f212b849c809a25737e4714d16053485e992c8586bf8249e9d5f)
(br 114
(k 7 11 0x12207f814be599a82242a78220a137040fb439ace85e354109e22268c826ad9389489e8502b6403eaca0fb439abd85f12e4be227a9ca243903ec226a7b30d297eb90683c41c12d8f2ec20449a0f1351d)
(br 78
(k 7 15 0x230e8347736cbadf388344d0265bf07faec0e4d07dd6647225bd0a44a1d4a6dac83baa85350852b3493c9b3a7e279a40ffa7456693783afd49c2590f93c5d81f844d896109e243b540ea52ced9a8572365225a42b2093c692794834fd0a09a244f0d5f451db12470d56643c49a45a0e13624d23a1e1650a6923b081303cb9f87c3f4390b4a593575856915f09)
(k 8 17 0x4e81f210ecb8265d2290486855307c824495cba45758fc8e52cf0ea1534210d4a4531a83de87fb2f84f128c0f775b4825ae04c2bf88407ecfea6a220448ebb4c834d4423790209a06258e0f88acde1a0e12e562245078981fa812191d76a6913846a4205a25221afe14d0c1adb1655e1fc4c0f544934d37e0d454102b8465d224f35135d8b908cb884111368cf6413a9aaecff1210a2471353f8f8114b9bc834a7527838075dcc93c3fd6521591226246258425dd62fab05fc0e5f963966646ac4b5cd474471aacd9a4081cfe1d10bacbf2203e27f812b0441a21bd092f)))))
(br 143
(k 8 15 0x18472851f02aec0e6f972b002a966472fe1c808695c0f1d1b00f0d0bed061d3ad1d02397f2ec3aebc36fa581ea360471a1b259551409a28365525aefbcba76098e9584b6f8985f6119d4aa6a3fbd0929851abcac747e5330cdedb1de39bf039de07a9811c6bd3789b6c7f4b1c8fc2c353e598bf51fc7e20702ce47e1a07e5c9e690d8147f061d09311149625c8b0c7e1b188eb028d8723f310941)
(br 80
(k 8 14 0x1745a1f0ea54997f07c4761d2b4a97865a30e8ec04aa9a00800cba647f52aecbfa7840175004ec2a9d2572e2f08b2c08ba6fa55721f507e997f4e8572a0136474013be93107e428d088026a9502f9312392c0259ac486079c180f32597d1564115e93c0fa591d853b4a07e87fa590f81402be76629076245c72b8481f9642d129a2bcbc265d174ac23020fe42e97b849e0f34a8042bc7090f3443ebb028ca0520804ac0f315ddc13526ad903e54aa3112d2a03ee450b2b265dc6c9a87c243ea51a646a7b6c856313b994aa41134681f134a208bb2f0293c63321f4f88f2a09eb29)
(br 87
(br 161
(k 6 14 0x2fd66c537c491c5607a84d0c2b4548994139511c265204d7e9659278076f2c988b29a07ee4481c509)
(br 166
(k 7 18 0x25c1f70083a97355988d3ab08842109ca92e013975df87607d71ce6159fc8ab203ccc2953f83e04590f92cfe97eb0562325a282c1485ab60c4c0fb209bab1dd63e293981f65952a148e0fb8731f42964d42e9cc7645588d4529a4718bf81c73068fe16852ed9d180e35429698e59123a24f3b174de2b450ac16595693444189fc2c1e1ab35f)
(k 8 16 0x2ea2810b08d47c0fe4a66a0e7f0b02c00b2a283e073f8794c4c2902cbed1039fcac006268c1f1044f7125903d1cc8e4de3b44288a9bfa557ca5320f8b44be3937a152a2b8301c72952d0d310be1b720fe561e2959896010e8752c97c7e54519a9bdb2521592a3e34b84de3b597f168580ea0c2c4652af1cc4a690e1b108214b8e8b40e0113042566f09d797e65489c23b13cccb32017f005125d3f87800dfd19bcca0ba279a95fc0e2ba30a6e60f65990ac0ea53916868b27f3a4a60f0b2e9950a08884fe59599bc621a2d9581)))
(br 171
(br 66
(k 6 10 0xfea4d0094c1a291cc8e723f2faa83a02044520dbf310b14616230fec9a86004a4be00a687855830ab0616431deb11f988bec1cef9fc02ee1241)
(k 8 18 0x1f07c422eb65259fc723f2ea542cc70f06c47010fc451f8591e8cbf32ae88a1160c2cde7702c8aca26521492c07d7be0c4fd074b18d0d8bec5777090878d0287e61012acb812098e4043a7f1b23446040985a141c83ec59069bc7c3a110995efc0d14c18110b5f3106d023148a5452821fc021d4a8583cde0583c2f15f8843f116343e1a8086d3c2106afca6455d0026a108dd186df49bddeca231bc221e530021b0fb2a2899481f438aa432e6f3f8ba133f8dc085a04f650aa316c68c2075dcea6a3f3f8b46c3b012a97c24a3109bccd1b3f8de3fb44357cc44548a5452820f7))
(k 8 12 0x2b834c57a127732a04820e8a5729a009343c1da690c4d1490c24e62688612aa30d127f4d5e87404af2184c4fc87cb96f07572117f13cd0ed5bf1a49e1188af9887c7e0d10a58de1b00de8440128c3f7f291742d012a97e741128c0655342a9354c2209abc6e0427b8761117d97c3adcd2c9e912a8ec3424210da5c2614c0d3794c5f23f9bf03ec43cb93c0a1b2d1bc261f8fe8767ac86ae4a6be620f70b))))))
(br 135
(br 113
(k 8 14 0x488c4d123f0b85902bd827364a80a691acd892096d8122e6203dcf6a34884cbeb5d47a11e161a491ec496511a69dc3f04c6a3f07988c16120f1e8721f3328fd3259118d4597b06ce8313f60848ba18e2098327a3515a58271a09bb4325ead05f2a17a1c0a2635249547e12392bc130d4f824c7440e8588c2f28c5ea713146bb7d17a2665aa188acfca42f091c87e39171b)
(k 8 16 0x2646a591d1c862e92c9f954b625425360460d952908c52121745a386a39d1062090fa973d2650245c5d3a9f4124a8f5ac229acba75d54705cb4a4fcb65c85c123b550eead095c8f43d9ac7a2d668642443169959a9ab935731f08e2d074d52a52b90b536249a8485c6b310d52f3601168586187d66c238f66caeb212b909f209158f45a52170521706b58d607f9365cc4fce6158656c0ff50a23093e995724d05cfc0eaa0a13dca53f21c8a294f462fa4b958b4e67b0e8bcb6521e8d4d6554583c04c621f507ee6c7a1d716d6b2293f0903e125682c1e8b41a3553d19488d539f5ac9e05073f171b))
(br 143
(br 125
(k 8 18 0x1360ec160cb147e591782cd2135d9b118b29b34a595207dcc1cb64f43ac8e47e8526c641e83dc7601179cf1fbc07d47c964f2a91bb4ac17cd0e07fbfb7c5a215145ac11ebac023e3f10e9c731da9c86230779094881a471fc8e07530141a1f239fcac121595432094f0e48e36234868af21a46cd607fa9cf45c9b06fb436d8011f2a8fc2c353e1f88d0d8fc5f2e013cbac7c973cd38142c8dbf8ff361206cea537f1731)
(br 121
(br 153
(k 7 17 0x1957e2306d14260bd0d529f2c83b0f5f90d142fb4190e7a218b2569f1b12d1c0f556b0c26439b1cc17dcfb0d14470d9ef78bf1b238f55aaf54ae94e130792cba3901ff06219e918482ff8acbd22df03836a70e8c424873d17)
(k 8 15 0x13212e6d0e2b3f1222b1b390d9d47e991c83cc0d814020f3159d8d5d3258f48aca190f14f360ac8a720f1b01c5e6b09e8868528d9c9182b8743e96562386a1d2b0471d5381e64b7225e13e5dc2d5a4306f51ca583fe8eaf12f0c392b2d8f46c5c3d0e94e17a834b62c81cd546ea0b06965c22b439f8ec568b88d4aa71d81ce46c1158a0fe84d74966a0f15a0775219f8077567b84327336120284fd6a83e1a2b48978fc4ca052c0e3f15ab522369f0fc25040d058190b8325e1a120ea36173217fd22b0694c2f10345c2c829f2b4416886849c83fc86a7c12568865320a59c45d09173f31))
(k 7 18 0x12354c83c0900e127e40ab96c6c1bc46e662532093c2e20456de6b29904bc0dacc4b196042682166b03ed4e575486cc47a1a06904cf0eab8b82b0747637a5c1fd20cd8de560f98bd2dcc25840f4ed3b87402564b73090b9a8a6571e8464f9ec17aa51c8336770ba8e4b209ed142fb0e88c7ae612f239354b29b11878e968ab4de1631209e4c70901f5097484fd07173f1f)))
(br 155
(k 7 16 0x58950b069e4c46a4d08e890d022313f2a87d341e070148e35839c4b6191f8159f22479d171eafa1c950a47a310bba84b14a443413f4055d810f18862cf07c48f71c846183c9702792c5361de6c1f3051885c171883d689514858925f0d02ddc8a188b83c7a79477f)
(br 151
(br 125
(k 8 17 0xf65511a385832a92387e4f029364f213fa98ac2d11c5b2abf31d9a2da9ed37843379828e05191f8b4aa161a2ea54730a18735646446451145e5902bad6c3555344847e17838420591974ac24519a98e4216cd43f93f884bc3f0d62d04cd81f64f0c8588c2f210082a680cb0b14de864532a54451088c4548978140e12822365c1143ef2e35215381f5668b4b29e4481a8d192d8a65b7f2785b0489b82867514c9a09c7212f3b44523aa4a92a86a981218a19094e53168853e1c2d93cc45e2105154562f03fa3f0592caa6b530717)
(br 121
(k 8 19 0x299b0421fd26988641f303ed823b2ca390c42cd408af7d12f102173b8ac74427521a161c4295ab42b2c87fa8509056519aceb0a5937978b8b2211d4ba85054d3508e2b0682453362fecd649311f4041710cba562b807fb58adda1a4931873f0ea0c8fd1cc45306c09dc219880b472197a6ca812048acea1724989c82f1724824ee0c472851706824ee1f3254767543862490fea8d6b3f06456728e8102f0b5792447021f8e424159f8e4e2191798e8888a34887b4502ea691329bd8a450d9908e54bc7e3941)
(k 7 19 0x1a84d3e5e0ac621a774f9356346cfc727829a0c346fb3107e2e37d88d34ee860c4353e822a86a0a088146a3f210ae134ba9d8422871f90814353e1f8151cc491774a80e7375a5405889fa4424278a1c1d0ecd61a23049ecca5e1f8723f168bdac325b25c2b83154621623048bc842dcd1148c084283a219535c607c89a258e4271c4d439b)))
(br 163
(br 133
(k 7 12 0xbc355e1d299e55a0cb59251e2d15cfe3c9fd122135978791eb0c9f62f44a98c2a9418bfbc5a491f84a64130fa645e3f1685a24c4444c862793fcd3c9f4ea72fe04ab9ccb61914c1d098254eaf2f0247e9931210162f7f04dec0e011b87)
(k 8 16 0x2a4322d4792426b582f611b598f48203d4622f0985e158bc3c2f09c717fb220760f72b0ff61f8be8bc6c82420a0d20a79188bc2f0f8beec0a27986877bb0f4ce390a9caa0716b344512118ed1a2b1266c2fdf45e2bd31186434a68f16cf23b924394a8581e603ccba1e731188a832e9ac463917910bc0f7d399d47207b8ea075f664f239d3488dc382e7506876360709a4dc885dd41a070fb9a367e03e6d1e311e81e54143f98fd32390bcd207ca24f2118173611989bd0617026168f2f44bad6a1c441b417f))
(br 159
(br 91
(k 7 13 0xd158d61620be8b403ed84645e23d4c8609034826f104ba41a411943ca8821b0894e640d0481a433d8245ce4a704fb07cd9e167d29c5dac82393f09b54a1efc5fb2084b7c2ef2fe23c2cb11fa24191f168bc348279184723f09d1)
(br 103
(k 7 15 0x1a365708e880482db0b9340d8b25e71639cc24160237e564710a5e113486836111704425fc0684c5612304597f1b244648ea71685cd8057c03dd6484e6470c8745a16d114a141bcc86d1168589cc8295741621d8a384c82fe2b01afea7359044763904657c06a9c565d090590ca81bfcba957521ba48e2d0b02c41591686b1c41169481b209aa110da38bf74d7f173f)
(k 8 17 0x363aa34fac48609cc8fc1f859e4213c8485d121b5f15c6988c3fc11322e8616d5210bd1ec1669241d4fce6390937a1f6a7c175315c7ecd42964261d24a3ca6f22d8741734a99e51c8f3c924be36fe25cbe852d8fc32390d3c9d63f4284e88551f85d8e75091185d8ead1691ca6791f5f4495c7510e258e421d00f70b0e45cf2b11247e39389e42447e824f204cf2094b268b87232230723f2c84c25bed544a3ca60485baa18091714872320b932521f84a3dd419359c43e8f0f99e51dfc0b11c391f86bf874991f94a7cf21fcf70a0b0e8a47f0682c4cc709f613970e8a47c43418340f33f09d111)))
(k 7 16 0x52910af51326974763671008133503b34365e3a81e3c821fc02163d08432111e848340dbf8b89e0b9ea45057c5f1e8b4132e9dc5a36013d8bd7fd24f0d9cc5a06c85da074291ce6c20d9ec5a6a014a9488e2f00a0e8882195b65241615531c0f89fc2c7a85023af9c7bc862d41859dc241a419b))))))))
(br 159
(br 178
(br 124
(k 6 13 0x2536196d8093b0c87c8e8975a5b7c0d97a24ac34a62acdaf8fe050fb7dd2259160e1a26146079301464340501c0a1a537b99)
(k 8 16 0x5092691d76590f94c0e0ac8e4d25cd94dfcef26908025ea32581d0e8b4c99b76036540208af8f83b6783844e5fc30af8b44b269dc8e89068894d46518345a71009dc98957f4db04f63b2f9aa13448e2131f07e92a4d53b6c12efd1fc21a5e42008348e38884a6a30a507ebad12051083ec3e1a06a3f08b4fc3fa691c3fc82f55958868cf48212a8992c720fd9d29129891e924c1fb03b349fafe13d44c03a59343edb9b6adf80e1f1f843aa17b84816af83e7299d31f8595f1c8594b0be4237e2fbad7e2fb07fd52df513e67f7528423f14726211fd2864a959e90d17))
(br 164
(k 7 13 0x3e1143bf87ce55caa9351905fc8506f20521c3e08bfa6d7c49a1dfc0e0503d4fc25b61c95c0e6141a6c17696c5ed29bf84bed9b41869aaf68e038340ff81dd20dc10217b4d88a2c0a0706d28987ebd04db6993892d672613754f609b61b33fa5bac41259f84908fe3f10ba526be5320c8e070d9d)
(br 166
(br 124
(k 6 8 0x9b8b038f81f07e0cecfeed458652dbe1a156748f36be3149602d986e6c2fbc18078b0d13)
(k 8 17 0x1c53abd0f84e6c2fc8bc2fb2489fa43a6716f87c9a11499261f38b78aa1f16b4dde7791dabbe0d5d248fe1f5d9562c37e81d761f354de2b62a2c4cbb10bc842a72a89610ec91e940d85f2e01d1628faf8421f4eca8fececef03cc27e484360701e4d161fdf668bc20aff54baef572ec4252c5a7435650637cae913f8843f9fdf043fe0e5feec02a1cb2a75f06af67406bf92e2bc284c3e964ea3e881a59071913a91056884400e88f86d4a4587da207e2c34fc58c181c6895a2c4409c586c996c4b4a84c07dc7c263225e298ad125bbc26892b21c713a224b77a44b268ab8acde475983e07c52e9a24b12d1c9d2b599bd8a1f8318a6f07ffb434793f9640ebb8b23))
(k 8 20 0x13d526e9108db2103a4e7441dfa4da63fb78ac6f4ba0c07aa0c5677210df2108acbdfc0f8a689fc0e7301d078a930b74a5707fc9d0386d644f11db1c4fd39ae88f2f88b78932ca558e7327eb6dd21b2b27422d12b822fe070ffe7f7319470ff66f158b432bf20c834488497db320c93a934b2fd06226ca9442b3dac16bb1c3287225cd3a56be7727d8e9315a765468e38fab27f628b1bc223b2e942e903ccde111fc0ebf192e97e196981e6e73e0ff8668cba44417ea5a3ddc0c9cdb6965283e20e118b130d))))
(br 164
(br 151
(k 8 17 0x82711c48207250680e7e590c83517b34ad0a158492c1a0ea5295835866c5e66a5ad804a24ae1c9e053f16c46a944a144b15a94241aaa12e6c1a5301736a706aa8fc1d7c9f78908a5c723f7597ccb16c23364494eb6963fd1821587edd6a725a6846a944d280f9a68ac9623298893cc5d298ac0a5b13432958447ffaa2694c8cb39e30b2ceb752ca95ec4b2242c115315868bd064b2eb1caf83f7141d69582d6612299129617c81504847b0feb4334d56c7e4d10a581a4b16e6c65212b01fe721784f12152c5eea1a8cadf11c87cc4482fe258242b0d12c57c9344dd532834ac9e420982c476d84c57d2b30ac6aaa61accca1a80f67122aa5c7261694b1193)
(br 135
(k 7 15 0xeb2b0384434050ffc36112252e4c0a192d95435aa6acd8fd1c3d958968207088eb0542cd8344c098264b219b1f858aa0da0a6c227a0581a539095caa260ffc553aa4cae498887ec21593506a0b4b1541c0f53f09)
(br 143
(k 7 13 0x9b088ac7f107b6c7e5f0bbd59b2b8ffc5f07fc7e3fb8be8adb17c8c0dbfb6f5c343fa9d148557088a9e307c1e0fd9aa966c4b48b5c344c02ab8fcb22daf8852b2981a8a470e9454295a9c8dfcf40fcaa1a9b534884c9b051e9342c4b0d97c3e7f02ebf8941f147038d8680a471282c3ebb11538fe7a07fe8e1317eba63fb5d22aa5fcaa1f2b6185f70d82caa250fa581ea419b09)
(k 7 12 0x558921038fc537687e0f09c18bc8a09cb3d811354c9794c459b7107feca417f026870dbfa8c091ecdaf90a456db3caebb13f421a5350847c1acb97c140e1786dfc12898b40a22120d04c7f1056223ff12cfe25038ac34568bf608ab9056696128e3543ff1fa08fe6fd48941ff378fc343517986830d0b5393))))
(br 153
(k 7 19 0x323b1b2d804322581ea2b9b41a3ca617c4f43d07f925fc3d08965067e572ab1cca3f97c7f3d098788b1a822529783e207ab14365641459d8628d52c0f166f2e83cd7e68afc8291234509f12a95aba0c42120f93)
(br 161
(k 8 19 0x6f91411a992c9a8e06d8a8e211e84c0c869f427f87ef8a60f0c838572cba625ae2ab9864462b92a352cc986c352c908fc243081ce24a191f9f51c6f0f4bbd0961e1f19432232d92c74eb88c9ff098fc351c7a11dcd062f118fa9d4a499ab44fe96071f84c262c399553ee90c824cbbe0c5bd213f869348e8b085d326654b0050d551f865260f3a01b4b09a547e127d07dea48191272a0d25805d255229196c19d712d625f2c5d2db11f694dcd1c3f0043ce330dae3f0d12bb60f8885c6012308d14140f1ccaa0a4a90de9e8af118287e078d4a3e91194c7e0a1a73892b)
(br 166
(br 135
(k 7 15 0x36d1628ed4e850896526892b884572d87a572c81c64aa159241fd62ac4acb14d24cd8342b629ea9dcc471588497378452257538852c8cd41a8f4aa3fb26c58cd8954e19611154e6a06cacf4168fee961a497315516bf1577c59064b69b24b9954422a9aa583cc4c192c8f4462c846590ddf87ad63b21008460193951c4425d12d3a013895d64164d3f)
(br 143
(k 8 14 0xc8e62fc4320b5f0f8fe6c3b1b13a35930f96caa190326a0cbf8444a1a84cde3f362bec76c7418da582fb1e92c1fbbe17dc987d76760987a1eb8e6d7c64aa4d8f50687345266f350040f15f258cb09554ec7a0586a3f36bae6089f8012586e4c3b193996f1cac1ce4d4e6a0f9beb24983e7b07c5741adf730023f8e0287c6416be53834e27e9a1581b1a9254e111fe89a3d239241faef62af8e32b0d4ba8eb337b141ff4b23)
(k 8 17 0xd9250efe21518043e2d2b954463988cd416336b61f51b9836830091b1c1a8f50b3632be06416be57951f8e61ea6c4890ac52b24cd92c64039d9cc16aa0371c167ebe4d9d410a56359b2f12c6a223226c44e47efe28cbe834395894320b08f707f68aa94195979543f0a922eae385ee1fd959dc93360c88cc715924bd2c86740092c2f939a6802eec505820c452c7f398946d74166f470ee9f95f92d3a010bec4fe85a1f4b0086d76760d84c8a0125847115f07e706713be3817d8bc436012282fb4b231be760fe9ddcc16552b93)))
(br 151
(k 7 16 0x1c9663d0c9648a4255398b417c8ad7c2b9306f4b74b8e4c33162fba45a453f0d00625d6055f97d2b26bd2a8d47e4182f25e0909fcaacd4587e0ffe242161a5c9f084a8d4be4b1be72c0326bd17ac856a0d1484020057e8b261d66c75014892dd27eca165fc42bd190b)
(k 8 22 0x6442596388ce66aac48a6f9cc32c30b48af8a94739ba5bee13d915220d2480fd4bd06be351f85a15fd1277619266d462f3d894425529b85be1ff4964323a8154ecd61a65cc9b1644619089a8e47e1a0f15e22f03cc465708cee3f47084f656f45d1d8e4eec316f1b5cad0a7539acd8e07988ccabd57832bf9dcec7eeb08b3d3e0f5995c13d4fe56cf12868ba712582e551d13260ae7a5b9b001c722d4b5d32770db0c46e90c95c7e0f154ae3f3d0d09ea12ba4fcb2730059ebf4bc981fe10fd6493730d0b8b))))))))
(br 166
(br 135
(br 118
(k 5 12 0x370182884ac965d38da9652228c7ee571705caec6d30d22e0155)
(br 146
(k 5 9 0x67111ea9c0a323b09e641608082f55ab0446593dab8220d93064765921)
(br 195
(k 7 14 0xb864e617d9643738964422b0c9d8ff476114788c5983e3168f5544aa87ea8f1b85fb47afecc16891323d3a1b76b7936212b5d00822194781fb08914dc42ea0c8731353b1555da2301c4a2b169d432713b2c802372ca293a222090eb8208ca143e3708f68ce5965844ed2e0baa924592357)
(br 181
(k 6 15 0x5f20747a6cbf2a9151f5a0b81924194d96c7a2d90954ae560798423da5c5e2f10dc6c17e9e87c42e0bdf03d58a2b8b5fa9d1eaa37f55660b9b5d1229b4795eb47ad563)
(k 8 18 0x8e8937da88f4710a75ae3d0f5bc1e6170dc940e0f885d1d2e9b314f57e6f10918c51b9eae80b768451dbe0b4118f49d991dda89ad4d02e599d49a6e440b95c42974d86e7a6f234881855064aa63df549d96c010c984b60500d566c051b9555c592d954463b212b01a45089bea21032e737a63786f660322eb8d2009ba4c42575f8bc43b008640a6a914dd263da6c1f91bab8f659212d958730d9ec2e598866cafa624d1d3a2bd708a9b109595c5e2ba4996d368f1095c2b959045e442092485263b0f63b248f43e217d8054ee63d8b476ae02807558c4fd8ac0649319cd6a1d8085cb65705707e4e6ba8e031ccad224124bd8f782aa3ff)))))
(br 143
(br 165
(k 7 12 0x22691e8ac930a5905e2cd05aa8b39b1ead8aa7e037bf2e01178323b33aa8fc4f034bc7ae63e3083fb99c76aa3f450ba2554a593c354e06c5e2d93882cb22326064ce239d2d81d8fb555382a710676a93388ceb0a5b01046730f96daa024a3f37)
(br 141
(k 7 13 0x7b1dec69e6b0880403f43fb470982e565987a1f13db18d2966691aa93a1101b14962b248c8fc3a81f60f4ad2e4bd919008fea231d81e67303f40e2b5d19d42b50fed7ec100a7aa98e7e3e1ecb63a8085ea3b1b398e641958852b7512e0eba4b197f)
(k 8 17 0x92410dd74468a5b2fb44fe83478bcd2611b83f2296dfdbe8e0f8fcea3741249463a9ec4cd21ec8a5b471f924b33a1d526269d34cb88a59a627aa8132080b4cba4503894dc3a85cfc023b128dcb6197f0594b119bd15062d937903f9aebd9e43fb03f5ae85349c4b23f06c970d8047c92cb0fc1f10f914360fd3d05e60f8045a361908cd2aa76002593f2780e015b0caf8df170c88c760b5504607e87fa3b4503b64e25993112b)))
(br 151
(k 8 15 0x2a86fb372d8fd2e491097d5a410aa37830646e592a9d96c4192496aa710eeaa0538c9872fe279b889ae2787e026e892f954c65b3d07e5b11439825b2c8c954be2d81d26372f80d3c84ac370dc444a8a891ca84b2192d841ad45e30a5b059b8fc04088348a673716c322b02afa241944909792e03f476215f54a58a92f28c32673710a247619c2261279b8941689931faaa682f56b832aa3fa4c4d059b9269c561193ccb31a1c0e3211aa964ec5b2a88c338c88c166e3f3fc7c882e13ec16174389f20fdaa9aac515924647e03fa24c29dd8a323f7f128c650a94b63f2a93cac49771147e554d219b)
(br 119
(k 8 17 0x3fa0c0e224180482115ec827f3ba598c6c571db4c5512ae98e169a12ce26f570898de41fa7b5c23269dd54339ec0a2d608d894251fd83f2233da282cc6730103954ec0b92c463b8d8dc0a11aaa283b552c838720b02ca9c44408d2c36052fd55152aae1d4f64b1d9c40a2231a78fc0713dc9a871daa909587702cee36963bd5a0b133bc88423b247445a1b15c425577059582283d40a2f1489dc560b4d03)
(br 115
(k 8 17 0xfc023799041f70581caa47b7c162d418bf67f7095c82208da589413cae5e1b953fb5caa250ec598bdc82ad41844bfda0203ccdfb52ea59aa163f4dd734974e23f3abbcb62d0c93c553892c7eae630aa4a7f3d0bee22f2108761f80864aa570fc0222210043657c5a3154be2d8b4ba630f8fc3f2a8b4365da33d073ed25e998caa76418fcb6550588896632aaba38e2038e4b6a521154b62257169799615eb546613ac28fcaa732d8e65b10928b414572ac39583b1e84a42572b598b50b1095c82b34b0948f2f2bc89aa4296c5a25051c70a6750979aa3fbad51c1b550592c7e9a8749)
(k 6 13 0x230caa9ccb69b07f47e16c7ee2348262257497f4a8854aa6c64e62d18d6d12509c48e637b17d71c2e1fb8b4027ebe1f96d0e731cd4aaa5f21))))))
(br 164
(br 151
(k 8 21 0xbe3f2c96c32378ac0d267f44846034d098ac9e89038640abe3f036f42b25a264c24d3456aa1586864dcff46118dd7a973f9e861553596c0a129b9eda20dd3cb32626bf823029b93cb37b4e135f4e25b00e64208f6f40d2980cb6560fef526412fa681d54037509ab6cb1904d6103de24b63703a790816d30c9d426630962f124d54c6063d8fc26b5a4c0aaa75d5069528843f2753f38966a40ff4c67210be9648c6f80c9a4b03908066f099c4ea63938908b039acf6aba22f259c442375b1101ca92db045b07553a81432519340a67bd033aa7d21cbe0a4f388a64d5b0441f1599ac9a46420c856b6a97f9b)
(br 141
(k 6 13 0xbe0f4feb6222b03a5eaaf8ac4c7a320b08cb6690382d544a2d89e26231e82c7e2cae2115cb514f544b2333934ae8e2992c5a162695c46673dbd)
(br 121
(k 6 15 0xa91127fc461b10afd2cb617898cf2910571306e295ad54743809ab847a4f617dcbcc61b052b01423116bc99ae18cf5e43f064f4ac16538b)
(br 101
(k 7 16 0xbd5c1e5b6b92c3e16d141a0703d6f54e23cd34de93114425b0caae2243fa42a70dfa965b03836f40d8b13010eb9d48a9697bd268583ed1530261186aa864ea2b426655ab2c6ba911de8dd5d1c5b0ab120a474594c32973d)
(k 8 17 0x36d14493d547cb64188d520f984c5aa50d9955c22051947e634c85e21b11b5426050880a2345930130fd9f542ad3089e0980c3e6d1a300d94d12db5cb2e37a110164c84061894d0d819e44b2ba98237b2b93195ecce8506ed4de5607ab141b02a38212d9bcaca6233d12c4ef40507c323f029a51cb63d8b07a066e820b0aca61b82c27160e47e5947934485327aa89e7e590c86c6e79a3072192da98d78b1c4b61b2f9bc7e1f475da24ac44532107)))))
(br 161
(k 8 22 0xae9b26caa423f007a8197894039cd1cac2726ed02a7cae3f509bd1c7a1b108bd2613014b5131eeb815ab81c025b49929cc361096cbe24834883fe7301c5b2a80436452b47599bc7a477a11fa6f74ad4477a0500eb6050caf89e4d211f80ff97bfa4e740e7261f471e9fcad7a9b0df6db4ea99343f80c46df334a75a2963f09c580fdd34264b732ba4403fa568e8b37a74969123019b86e2f03a4cfe1f0573195c987cfa7f09e5e0f9fc0e3d1b009ba38de933fceca80a458362f2786414691d87f68f0117e6c5ea98031e167b436cb25aba6c8cb617d4cb657d7470377a373d2f5164b48896bd49130fa3d588acde5b1fde86c025f0f81c5393890f)
(br 165
(br 151
(k 8 16 0x6f01088edd26e2c908b2fe35a645a6101ee0fca2c44140fd129f8bc2f25825b2c4beaa4448893cfc11592101ee3f12c845b260fc5a0a1f8b6a43f4b11ffae6e52a2c72672f9123f2fc99264fa846ece4b2fda8ec3f2f9aa3b2f90e3aa87f1ba6c222d66ea80cee05190b0fcb22b22c9f59ac50a5b45e38dc5910af40bd2b5a907a0887c48a6e3b0b64cfe21d70ac2213d226e2b5f116548c9b49a2c5aee12c845a93890d)
(br 145
(k 4 8 0x154f642021a0fbd089592c3693)
(br 143
(k 6 12 0x3718273df54a5d7c1e4b1f92637118f494d7399940a5e8223e251faa64c7e4b2f8696c460f4703c7e5b3d2b0f40d5f1aa163283fa0aaa250d8ab5265308588c1e3d03d47c325b9b)
(br 119
(k 7 14 0x112bbb42d0d07954ac4cca9fcdce21bccfee9258ec1a552514c735e894ee2d0d0f964058eb1258ee53029578c388b4ed7a1f11f8e933a5d14e2593b8897a55212b0228ea70fd4e54591c8fe1151af4425695030b)
(k 8 15 0x428060f70834fc1f12da5c4a574db5c2f512a648a160f38839112b894fd0afe55284aa3d210037b210a70187d955453b29f4a9b53f9b07e499b378843c1f0ac8c7a1a40a3d0b21008b5178964fe5403fb1f8310afcac223f0dbd154111d808b4250f00ab55eaccde4604442a75980c7e0a990c8b4cfd202b2ad4223dbd0b1be570f983f66a9cf2c078b040a2d39978548fd18d894c11d84b0a023f479520cba5f97c7e160ac8d521196ce605acd32be1ce0d82d6023f12a382b07f40f3598951c426f4b0d00a161ea556ab3119521a5b1d2a925b5c34eb0a8e0f7f37)))))
(k 4 6 0x9e6e612b137f4a95c420951d167f370f)))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x21000500000000000000000000000000000000, 0x2158400a84200000000000000000000000000000) :=
  (br 162
(br 97
sh_0_rr
sh_0_rb)
(br 167
sh_0_br
sh_0_bb))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, true), (127, false), (117, false), (122, false), (152, false), (157, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x21000500000000000000000000000000000000, 0x2158400a84200000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3.result
