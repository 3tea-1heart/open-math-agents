import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2.R1.H3`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3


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
private theorem sh_0_r : ClosedState 279 (0x2100050c000000000000000000000000000000, 0x58400a80200000000000000000000000000000) :=
  (br 174
(br 145
(br 156
(k 8 16 0x8d3aa3477466119b460b1eb388d1eb3a781cb433e3a341f1179040fb83be8f84f41539761d876ee9e5a338ec1ff930a7d63b6693c1c74339e95c83054130df2070649bd1da27a304d9ace8daf7d0af1bd3b234674f09ea7bd5dbe8ec745738c821d3b93038d8c266a785e0e498d809723586bb520a98f5722615f1a3b668bc1c0f50bd4021ff191f45e20b34360db0808841b1d2bc3f16683ad8717793c4c830a89d4c20a99dcca0f89586c4f4916c5aa74985acd498ec744913ec9e1b15b368c0f96af05)
(br 161
(k 8 14 0x5a8d96c4fa955c763daf14aae3d2b0767d1f2d87a32a6072cdbb1b1687f9179ac9e6a9d8f87abb10a342632a5670365b02a9514321781feb711a4c76a52125c2d1c8ec337607f85b4aa60e31a36ec7a051d81c6c5e0fb87a32a52d8086f71465e710641c760fc9082f4bbe8320e3b1f20c1425c5e65b5b8081c76362980267004b59ea507a814769e2583183d57e19050be5221fac18bfa278140f5e15e6f65452bcd1d)
(k 7 15 0x14a31a94b68adf29946bd168b62d0ca9db88ff108b45c41899941383e4d3654185ee61af01dbea31be06ca6f96958169e610fa9ed49f4e0f88bc96a52d05e26151dc99dee41b169857a5328c1c57d81d9a0dc99244edc7a498ce3b07ee8d220f88460fda8d4a0fc83b528be8d9ebc0d87e4ac2f39811d00fcc98eb1cb6191e8ad221d99c2d3928d9a532b81218365b0c836576e026b)))
(br 163
(br 161
(k 7 13 0x190746e57dd8f46c330717a6c1920f348a228aa0ebca56683d70c2941ea83bbd520c96a62f6b29506070e83b950ea955c630082617129c45ea51d4507d4c6509914e21f3d0503a39008f4541094d0605630d8fa6e97814363a2eb62c54c36029e8dc22ac4bc0e050d8ec74391aa0f33c96d1536530123)
(br 141
(k 6 13 0x5b118043a3b14c66172b8cfb1d03ffc6770725ae576833590c88f4128e87cb40ec5e06cf088fb3402088cc02255bc7)
(k 8 13 0x7192d8a672054995e23588f40e051b24c0a00a28b1af6d1ad4c1b3d2494619e955de5469333c177c49779dd14a63d63255d8b6053b994463b210d8159a0e832dcda0e41798f41fb760701c146c04ac790ec3213c42e199100838af96681f1158e41f600bc80abb3d2d13fa05178ec03263e8193cdd9f40e3b0119b5ed203aecd233578282ab6363a109ac77d902c0503b5894ba02894dc3b1f05e22252bddc871c038c95c721d07486446b2a59a11bb106c3010bfacda93bd78af012b9dccc451d874ae0a360ea940e4c8e54acf050f80db2219395)))
(br 157
(br 110
(k 7 14 0xda4b1d008dd143e56a701ae47d29c041ea1c61f894924de0e3e8e47a1d5d9763eeb0ca08054c0ea78dc456682eda0e25e942f33e9d4a661255cde841531060c7ab93303636838043a19418b)
(k 8 14 0x37476971b1b2490719499483b199516a6653329254a2994a2c190cc0f51f02703d4675407a94d263e5206d2410421f0dc3e29a18a77e4a820e416a60e3b24c1617cd2466030f94e540f94df40e2d2915d2e4f038079f01a959ad23a4610a943e3b08c1f7528e45a3b0733526498bd4763a1687f90cca6cd07191e874930d8b4763e520386c3b07a94c672a0d8642393298ec92268b77041038b53c9593338e99c5a8301c8a5603bb077bb2b931e8cd16362504f9458d92b4e331299cdc45dd8ec261c83a9d72251901))
(br 169
(k 7 14 0x2bc562519808e9e2c66b736118e85b335e8140302f589e324f0896f1c5b0e8d8140511968f88cee030ea99bc0b3bde814bd02bacce5a263785fe2a520b605af1d094ac7702bbcca52098b613294de382686da04c3e0096854a4051db911422d7b2ca68b6b00f58b07d4c1d074543e664608e2d5e2783d4022507d4c0152998656c45578b6236ea94cd7a530541)
(br 181
(br 161
(k 7 12 0xf5456586492830d916579b80af45a839243e07a88aad1c9e5635e0ec5ad95e459bb2c0e466fa0c7622b8c4e07cd785feaa943ff6d22ad524144b8e99c3576d6c0223071472e07a81ee25096f43e6b0553)
(k 8 21 0x3b83a8a13a988c298288e8c7709c96a6672d005a725a9b581b5082884b66f25c195e832bdac46779b0926b578a8b60086e4d5e6b028186b2d77a4c1ea57938935a81924bd1715ab4972b0fd53e0363a854eaf248d9ac4e0b060387e6c3b96bbd8e9336c2a0b169ac1c93169adc60b1f09c154ca407c42018768ebc5cee937900d8c94a946e061d092366b06c1d42a51c8dc04245aa1f8b2c8ab10752b1cbc1b21a96f4a6b60a5aa3b0083e57e4935bb807caf4a3e39750924039d85ea1380a646cd60ada0e926673c9b5225b0c8dc7202772558663a442ea3168a79363a445a99529770e5c2d149752a4e0b728b))
(br 172
(br 187
(k 7 18 0x118f96c6e210d9a6b503d5261befd5d525e81eaedd303cd244eaf2bf8cbd57b7a4f7c0511fa4f1b12e079e988ed526ad8301c13968f8866c56c189d4ca48a38daa5fc914ba912b0011b498dc9f7e520fcdb68de2d014fa3a6b17)
(k 8 16 0x15a16d153621411394c5ea089ca6af4ca6db42e33052a6912082707ca0d2401e5c754ea105abccc03a48cca64181fd45198e23b4cab96d04bf6a96c52da5d0d32b29a843fa0f8926e78c14a90cca64536ae4143a3c8a42b13814a7beb9066535cec8a78c72b61994d66463e2b80a1f10fc55e7635c195c1fb856028b451084a7d028e402b62bc1e6832b91a083feabc0a2f03d52403d77cae56331388ca433158b803e20f301338d349d5412bca4012b6d03ff814059a1f2db937))
(k 7 14 0x40aa5652eac5aac70dc3e212b35a6c17b95e653076a88c0c6d2989c1400b69b8af033a9b59446b577298fa84a4ef2581f2d5042ca56c74d9980a4508a6f0302aa403231d6a81ac1f26f071181a84169ac32eb531f34d5e0a37294d8b80a37b9)))))))
(br 146
(br 156
(k 7 18 0xa606930086c6e036db1dc1a6f5431cbb07aadb07d46eb59f233332819b54f80c9227e58a6f0db286646ee1bf4ac6294ddc0107601339f3e8a60107d4af7e476e06f1050bd4022f10fdc329380d6e9f24afddc32163b80470ab4d62b072086d724dae4a601b8c6e82771f24ab436b92984635f5260de3572037e8515)
(br 172
(k 7 15 0x795c94c4105359dc29874320e906fa3611d30071d2606df427e09c8644788e8131b89634040a820e80442d90cdc98a2b5ca04a76f7e159523f13b924ba05d31b1771d2654a4cef2201a98d24f2040f5599021f507f56b861c8421d49e180f532a781a083e210e8e6e48531566690be48c727729dba28061b9c6dfaf099241f033e9d80736215b8cca61143)
(k 8 16 0xeff54ee914fe81f26f25ab57a057180c6ed329a0802c1ad67c0f9569dca6c34d99a9cd908a570fd8af4a07ea034f61b14851ed0d7ea557d50854cad4e0924aa50081d6a1ca9cf9f452ab94c02866613ec86b50754c66ef6e004230c94edcacd60c8925b8da44324377299881b4180472ea02da88cc7530c90c92660e8fa1985e2457503febf5b915946d26018d5178a58ac0a0fdd771ca619810b)))
(br 156
(br 153
(k 7 15 0x19811904373e92b91596cdc08805065b1055a8363bf1d85dbf568746f51d81fd86d9ea506079cf81a4c5b06d8c17f96c54822b3b83b776fb6c5f26262483ec51b2143e5aef2332842a749335d84cd607aabc19108744a5b10a0f896842360ffb1cb6660c874b6830de285bc74f8ee366baf633d)
(br 167
(br 162
(k 5 8 0x5b2e894273b8d904ca4f9dc3ead56316c76675d007aa07cb28985b31a4c4c4e3d9d)
(br 194
(k 6 10 0x925303ea02cb26370d87fc239f1300ff8d89818011b8150a1ff4fce80d9687f637132488c062a0386c3ff5b)
(br 198
(k 8 14 0x598aff2d45fe41f78982f7028dea01f7904f410a9a0c771df8ddedb3d4e80a4d8183fe213b8f58a17889b283d675d2847ddb6a853258beed58a418dea1b1b8868c82b51683641418b4fe63717b995de2636ccac513030c916cfee1fb17eec90fa87c6c1346a1437468fa080f13e804ea17a9683e874ba7f317bb250adbb53d23002c198ab4ee26531e831abca6b51f568146e5a5b19c07243188cb4c900ae6d43100815ec7b039050ab62fb15)
(k 7 13 0x42190280c5a8043fe32be85feee1885a1b7715fe07d4ee65b52cccb3a6a8460fa9ded5ec062f114d9d1a231d8064c82c7315060fa8d87fc4c4284cca019dd66657d1788771b0940a1b32a087fcf4ed3b8f4540bfc0a71779703b1c3a710da0daa4124898250084d04927a38802820f986c7a03155b))))
(br 110
(k 7 15 0x1271c3a830db19b54e7a2b092535c8a82a6b38926a41ffddc82070ab558ca71b81ce2da1b42a830db58c692716109db5ad0c8b9b5de491e8929d18bb83d20daa98ee53153bc2f70d9049223d563d913)
(br 181
(br 198
(k 7 13 0x1187c4b4491b03e23283d4388e86c936eee41a0982a93595a5383209245420829ecca03a4ccaeeda03d41f1018490b5a9bc0c0f52e8645acaee4117ee188060d8aad0b5dcb9579255a01a9150f6d670bb85ea1d00b6b382500cdc321f2d00cba6b1b08911d4ab4b4d61e80cbb064915638ca3d6d61)
(k 8 14 0x771d4e81ed5aa3b8c42e6b0b1744f5230b68043e85339943a25118b8f5aa01bb86720c745c47521e9dcbada419744e0d81c76411eb1d8c1e85ea3a6b0b075b402f61ff0288941814d601d31dc15d307d43ff328bd43b8e87a36370f80f9249c476776b20c7a173b828c4022f10830fc4ca2e01d30bd43fe2f701a0d6a4e896b56665298144f987c36057700a1f339683fe1b0194cf45abbb14022a1e94c0a4941637d))
(k 8 18 0x5ab1419b73a53616ee1123a3b20df57e16852b00a2f120d8cf4826d16a850cdb9749d29925067a6d9f07732b1b24f4162d5ec5a5480df8033b9e9243d6513e23d3b97f2270191f6bf00d063d651fc42df45a9be068507c4336a0e96a3f9b72e8333acaee00d8c1b168076a0ffa0d94f4c931c0217ab69927a16319f006af13eb34b01b1d8cf4163115edb38542e462537d0b0c8320119512c90188cb43db1e389f46c48056e493789246c9018d9e81966b25d20111846fc0740e2f1008c5ec0ec4924223718a0c02fa16563240216b71eb699e118a7827d9f1561)))))
(br 162
(br 110
(k 7 12 0x29974d229a0c1d53a4a9429e3b0436d60eb880e9f4aa71b8f43a039047aa7966383baa0a63a2ec74529574532e83ae22bb2266e83a63177484a3d7084a0e83984d7822aa53900481c70eb243d1733)
(br 182
(k 7 12 0xa50c898e41fe9eca557348673a1cea8280a6f171999562829b4e8d55887f66f1fe8c8182e6f2fcde8210ce8654ac7310d626329d25ff18997e16569b77016a64f5886c198da640a5317aa94f63901)
(br 190
(k 6 10 0x1d932a50881b1c361f254dbb8ee3a1046e4a1b07b4103b28e87f2429c6808176718c2e061d0954a9935a6c7aee7205)
(br 198
(k 7 12 0x7727674325d31328f4c703bb876a56381c4a6b051306c1d988e8ee2501dac65920d874059c491d12804d6266564a747ac2017051a01324ee0165708366917225134da748382321744f1ccc038e85bc89a406651503c5046b9b39)
(k 8 17 0x18ea67713408f419b1778d647eb2574e913f437a94c8131d4c364fd5650dfe1d14c045412a775532c952ae834b3a6fa54a34e387fec901c49299dda41b0fb594a67cc8e414670d87467a5c96506c569b4e8f58ebae1037254dcc9c471028e83a9b0380a3b814d21d0738437329b3583e41d813915c1bf1c23d02804ee76014ee263d648d31b0b0f5745c5d4de38c91b03b393e20d61f957d517c41fb52b284c8444cc4d26b07ec55c2c70084aa75086c5e0b7e5280abb52bac3e09a755c3f2070c2255da65a40a013b7080a1f170f43f8e2f17b)))))
(br 152
(k 8 16 0xf3815aa24f2ee2358b858c7a58a74ae4ea958c3a224c2795888dd2c61ff1e865278e8f53a0107e40287cad3a1d17894c2dec2a1062a4b6a8a616564e9286c0a3799008463b0200664c415791322ab11b814a6274ea087fd3dbf0f23a2943ac702271e4f56e1ee946e09f7637991b0f42a67318e80442874030227790bee3e0541214221d5ec3d1121008ee3d1d02cea280fac42a63009989c63673ca08433b3e1581f91507a2a014e87fe5d578410d804462a5d6333046c6008ac222a3d795b)
(br 178
(br 141
(k 5 8 0x9223419ac44f502031981c023a6ca04646b1ae053eb91f)
(br 151
(k 7 12 0x47f8170c4604053d4f89dac622185c024530572010bd4e64ca62580a2f509705b2327b062d29f0ec0fd3499e5c1bb48040a3da7066d26f1e928451712a7d4c74d91d98c19ec90cd66110cc4442f516e27d90bd495121d21)
(k 8 17 0x188dbe9ec0a530c8423d299143d430967a2f298048a00814d6a5488ba1552bdb348ac7029f0cca649b7250a64914c0245b91524dbe215d9a4322704f7757ae4a6260115311e87f51b6ca19630c41907e8994e04693b81462530a6051332d8c0e19c6236077d0ff9a66332a28b86238862051b1681d8c01f4c1fab9130aad43101c760fd19c0345b2c92b71b6081da42ab57d01f6699f27cad6309ad402a6663a10a24031d014f4630a9751506010054c3fea4c3e0fcc7236012281c2b7a93198e8647652a4c66423d042a54c866254edc050e86e0219b90d315bf2e8ec2f11748c01750c962a504454327543312b)))
(br 172
(br 190
(k 7 15 0x368b412e84442534dae56e2cd3e8b01a082f92b94d225d815bae49b2bda8ec3a6700a7cb6824c8bae47ea72118ce3383a2cad7219e653e5b4108446a99b17c4b919ce4776c0187c3a391ec1425029ec230a468453202560c34fa81a08f49c419f6518e66929599b36010e86d1607da4aec34122c01819379)
(br 182
(k 7 21 0x2dc71a247c318f84576791b1f56d320516c1937b8c447653071e4a602561e85a65175b8a7c64a33c099e7a58c7fa7d0663ef603fb5e13018bce5963ea6562660ab70c86c3e1dbc86b1b8bce47d1b0ca659c19b5414464a0ec0623588fa65ed5c8b2cc061fd0083f557a7c9203393284c667a3d926bb031f47c32251f56d324282064f4de0cc56df019bc7d04a6179b)
(br 198
(k 8 19 0xe411310dee46679298f4299993db6bf0cee47a49bc9947720d531219919241245ea012d0383f4a6cfd348a4cc4f23d00a3100968a726791083e2cf24dc89891131996b7265af1d05a49b70f58cd6af25092ce8b018468b248c4897183b3149ab74c06e90ed5c7ace261b962011d0767d17d99596420510a2fb0bfc0aae3d33002571eb6d9dc23b2445a8516e1f5d80d3c6701a8576279be81c744fe9d8d685199ee087d1d70ad9c88f5108942f0bf433109ada44e3e1303b030989c7d5de50403419247acd488843281af46519ac44e17eabc7c7a82b99b)
(k 8 16 0x4699c9e691d12a6c4f010024c815c201b91283b6e2607dcd26b7089402f2657b09417fb6cf20fd074029e695b01f3331ca64718384282348e94cc54e3cad576e35ca047aee08504ee535c8f44fd10462810bd4762411298391d1ea0ae4f202008075a17eb544d044fd1e937728100282ca07c42251b83fa231e80f0de4db56842390ac7a8b650f44c068234d94a6038106fc312a2d047a1b2e805e572fa539c6c70280682b91e89aed02089ad4e991286cba3d67805e43d07ec0205657bbf2e40305fa82311e94d7201134083a833da2c02710747a0141330742f2500bc83ab9395b63))))
(br 182
(k 7 10 0x1f895296c0a1694c1c052d8cc4218c8d9e5b3d255b8725f1109596c4507c49626b72984653099ea0842654484adead25c1823d212814b68a262da24f43d339d032ce89b58b646699b)
(br 190
(k 8 19 0x3d04aa51caa532d3136b27536ee6907d1aa58901c4a0a04c9f51fb80f1d346ad9d25d0bed6a44a594cf22996a17b83eab57503f6757a535b0724f53409e40d122d8289859a0a0d6c0a89019e87a41cd81c3d25231129d07c81406eec618e0753a4d3b9600c7a3e894e9f7654a2624c367513019dc253d7929594259902bd89f1224ee691f001be95c49dc4a6b348d87ab94db84d272ce3186eaef353c42098d81cac133c93d6c27b8294cd25ba0c07aabd2605298996ec27934ce48c3919c7ee7b0c69e5b029e46cf4579e47a0605771d)
(br 186
(br 110
(k 7 17 0xf212b35be1281d8ecdb331cea0fab7ddca71b3c98ea626812e62401ba81e2a53ece93c7d2f1881436262066c363d393d9e5ac0e5d58e919d4d875021a474d6391b8317a7a9d5683a3d1089826f22741)
(k 8 16 0xfa9e9c275b54e8154a0fd8ce4f6b348c5129d2b968c7eb225520353da99c36322995c27692789e2f671d07ec4612d287a2307ed4a3104cf2060fc4a74274c5120fd0194ad23344d3cae071d02bd87fc72084724ba5042253bbb6740f8e4d60527a09e4f4061f50827a4fd03eeec501814d36a1ac06264f0fa6cd6bd07887e272050f8d302a54488cbe24680d7ace5a211ac3319f0c0f3108e8d80607f4ae65279e8ad59ab93c4ca6274126cd66913815121d2988c1c3fe3b817a9addcb905130c4d65320c08ee7a06c4c5d35984f44f122ff7d))
(k 6 15 0x16a569d52a6cce370c874a57b5a864ce0f88858eb9418a64b118afa6051d130321d139b0663a059d0ff93a05528940e2788c2d6335b)))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_b : ClosedState 279 (0x21000504000000000000000000000000000000, 0x58400a88200000000000000000000000000000) :=
  (br 135
(br 119
(br 145
(k 7 15 0x288360741c0ff0189db81d8e40e2a3a752b988af5170844a9a134bc021852e4d2f170782c3a070092cba6aa23f0afd5f8a9941e173b8d8bb1d8d94d3e07f89a3f510062e4d4c9a9081d0725290840f198663a3f03a1ec52142833078d81e3362ac484720ff4b03d3e0a804740bf4a61e43188542ea20e4d41)
(br 157
(k 8 12 0x529ece71a0138c69ec0e275c804d407c1804ae6e06a0e07f8dd720ecd55e2d2b0d22a8202722b9dd0a15eb41f30ed3c436d373d86a5281cd31a158d49c5f75114e46b68ccdca2024a188f607a9c3f3830c4ecda524108c166d184ee2627a08521d9aaed925602005926ea750928d84ac91a81e2528e26a3b510cf1a1d9a8ff63901188f6a750866313d8517300cf8ad85160f1b1d)
(br 175
(k 7 14 0x1660718a840737088e4e67108b24a56264a0a54020b8b5926e009c84526978e2a2110083c763a6a7498c5f30a83f64b58852e6a914c220207fc1ba08449a8b9237bb9293e0f0baa5920ad051462079d8319f01914f60f1d3ba2c01111b)
(br 181
(br 115
(k 6 13 0x1d0398914ea17a83ee3b469287472095d42a4f016d08c212710c556612a7a2d041f88cca660b15948c925148b882b31385fa6d0f)
(k 8 19 0x19854160f1186c7421950ec0239b242a30994cc1177078d884a42e27db4a607dd0a224a009cd668239801512b8ec3a2a210232129985447e6d974461451b06c99f1f8a83fe52018541b3658cba23328b4a400a8e4894cc862be43c145cd923b3294a94f63929c3f610da340ff39a88c2eaa5972993c7b3b0108495b46499c5a5225428e45c826a31104da1d844c43b771b4460217acc0241082bf6d5ca2d1a3b0bc064f0fb8b4cd308edcc3b4680cb8dab9088471a0135511dc088ee84a64f3ba892815c909c3551733b8c2620d6354a020f1d07))
(k 8 17 0x1dac164884ac1f13789db40ea9c5e21832e89d342e0bc023a04e72534d1498c432a314a44d0a4843a566a3ac462794c6a0175948672aa2a729c02311c8e83818624db300211399bc5a274d318c4da170fc020f290a4023a6e078a22f1983d0572953252a4136a14723b2bb24291d29884ac0ff074760e39dce29a81f113abcda17254660f1d1086c079489cca08451012edca44233342ca81e37a681e52336485d0a566a18a5522a7199d6311983c33294a85d4433078e4623a0e0618a142273038e66d2551a6d45218cc1e4a03d52c1253681c224f949d81b33a09b462720ce9ac92527862361f9480822713081c76011d3715)))))
(br 113
(br 161
(k 8 16 0xb6634dbb4631596f140d5c75ad21445e1be31a959d36603cbcaee9138fd24620a0d8d41d0527f24660d95c660f23188fcb66e15ac48a0acd463650933e661fa8a862e90d98cb686338c6db0c944b62a231704f4f751b9f4cda914456529acd2403e36ab32983ddbe07fac52ca56196245d5299587c49120a8c645c92d8c403c74a27b2f1a82a48291d9d58a6a1b0e96c0a14b28351729a583fca5678740d93c94451dc901ee278ea64c425052d9b89861be8d6a215faf6a3289a874510b8d56c1fe1913c26054914b12830286cb6561a814b66e7a31851d513e514926e482889b0d246e3f4b828c4b6dadb0053718899345c32959d)
(br 105
(k 8 22 0xfc14198a8b549328ce7b0a984765b2b0dfeef12508bc64819ec92613bd38444c13176eb9f4c81876991467c2a650b819976b467b893b80ff02a0627d81feeba34b9edac22508d6f6b67a3866431098ad4261248bdec147d1788c0abee49ac1eb58157dc93ab38ec0a6e52b115a9f2d93e5b1300c2a5b2b0078b740e242b018296cf40981855dc6652453246e1e985ad42051994476da02b611519c49b23b35a84dc0a623a30877170579267121100abe9989c57923b372502bc26b0dcc48b2a9b)
(k 8 16 0x8904f8a89d62263a95312cc26669b1dc0b722d8946eaf05b3d366b171b4b6eb1f4141751a884904f317059905d44353b33866740540c265b119acd80bf84541f91d99c329a3395264a2230c89a924eb057607a81ee4f7d8911864db464a86111489b508d67e6a371886e2325c8abf369ef24c95b3b8c44cbd767b4a934d60b934566a192d894ee1dcb6522d864d6356d8bda82e1ecceda190bb58f6114a864ce62252d9dd0e7403119dc6601fed6350c81eb76a7a05cd59e5b1d8567b03fc7aa70789f1ebd9a54e6acf0c96ca54a3d9320b8a5ecd4b61967ce877170d534133305c9a33ad134b67b43258975)))
(br 115
(br 105
(k 8 17 0x3b218a9d42e6204d3c6675731b7241e37f9cd521113cd93321e845925a03e69e27d845f43d2788cd676312905c521bc40c620a68cc27d1da7dcc7dc9054628b648e41e8fd11c4f714b58441c494f8d6731d69d1a8a3b0eca46608ad914b9ac44f364cc8e5b4224a418f45220b5844632a050a4c23398d6a4119c5f2a2dd53d60ecce1e95150394b58cc231d823286367c0f13eb64a4c445368cca729c91d0518ce347e6113018adb446c93e8351f8a8af158f4462b6e0598b24098940ec38d218fdb53c2be8cea6b6d1684ff07f406053d238ea2d358888e04ccd8c46bf4a8ad5208a7d5256df8a8136304c55b634257d2901)
(br 101
(k 8 17 0x1056226a1a3407e4cf92a94683cd67302a285f30b59a1e293b0d426a1b99ad928d6d05db2697d1cb3dc203d2a33693b16a948c61274526d690b72c141ca084d0bc6a651c153691eddac22cc8741f9658b7255c3387a75920b83d1a5b451ac1305ac42f121e085ea0f184660f7685d6d1ada3b03cb707cc8eca5d41d8a88d0f8b35040f2351d341d44c2aae2e0b0c68d1307b683a3b4282aaf238acdb1a2be5dba78268eb468502be93d1a8a3b148ccb62d815add9d623526c696c66054105807cdd49ae9278bd4b686da02668720f4aa68c32781f6ad13359343947138b992016d09c5b4288c4c233a859aa07153311)
(br 106
(k 7 13 0xa41592cf33a348d011da0844c9008ecce5a1a4041c292595c7a6d254958d028720f3318a4553a5e0a654720282118825e3933804b431110a4394a808ec1dac0aca96c1e2545426a104d422b471e815956496d04db820980592b11d83cb4a5074f)
(k 8 15 0x1ab689c72eb4c9f4762d08f507b385f71884c3117a641ce43ab68cdd6b682050882d4f1e87e0c59e6915396496d1a2d410148d1da795808ea23e404cb539ac627d072781ebf058f47e26888067342b2462ce358d4e60e02c44359967e3404b4239d596231988b8411015b029481bfc027a3b039687a272393476720e5347a433685c270711196220a08aa592011e802b605351347a670081c853905c9a2205a79d0d65e012643d1d80a0a746631182767d0bc623fcf29c04151a1460b4d4ee68cc0e311195))))
(br 105
(br 157
(br 171
(k 6 12 0x23450fd4ee0b0c4e6da3b878f43fa8a4ea0f3b9129e3293d6a0e5fd13c0ff45893680ff30808c4ee18a8c0107fdde681d9487cd94027b0eaec0e9eb50784eee06115b552431e984eeb6c9)
(k 8 19 0x19f63d6108cee666d08a6d01751078ce9cb64a1b41f3e5b1d8eb080cee1ff465018e83fc519a8da3b25004b63a0e26bb03cda231e87b461e9b46607f34e468fcd5761e86a1ad1a39ac6d1eddb14bef3e3507ec7f3eaf608674e3b1e894da2f30f47601129b7340eb5a8592b6c20591c7a0f02c1ea9df08c66471d83cee2383cb6230ff8ee2fd05cc40f118f68cc903a16efd9134b07f81e09b68ccee1fccf40c0108c1e01809ac746b3b2d81d6b2db6839483d5080f9ad76a2c23079b47b7641914866d0983c1fe9629ca79f07d402e335a28ec018b2d84f0990d5eb66b6d005926b1d0741))
(br 169
(br 161
(k 6 10 0x89a19f0b97603dc2e6d589bc1ffda0f335061a8287f4b6bb44a8c0a07bf684f055188e2cac09994cf74f114331a85e6027301ead65bed0a5862d0549)
(br 164
(k 6 14 0x187b4a312052d83fadb07c42ff893581405650be26519bb8ce11dbec27d088149f061618414eeda2b2d948ee5b9b)
(k 8 17 0x3527828c603fdad421d6644f328b99dc223dadcd80fb338167713158c202c1f121a480c4c569e019244b019dc4c051a95a88082216c4c613550815769e2fe86abb5119cee5b0f1d005466b088141fcc0a560fd52c47118308dbc63259757e922be4ba5abf41b7cb6c21842ab501758886ff6b2d4c247628293c3793dc0783fd3cef0519819d638c5ee264b4a8cd267c07fd6a47831980c4b15924071227b585649018b45d058b5ec02975a82b28656d87e60fee28cd7e6f0ca07cafd8c5b47059bc47834b01ee33028182a3f0540c0b4707c40a5b4917e0a7311a24b6032bed17eba65079d2063d9982daf0673e19b18261e0602c4d2a921f11241695477729)))
(br 145
(k 7 11 0x1524b8155eee15292088229079d82580d5a264724949060c56a7c4cb69f0f0bed2545520f2d80cac03770544601339980a7ca20bd454662b01c960141cd7be1e834104cac2c0607aa0c4e2d944760298506031315004510b0199988e8071306303a32d9584707a5ab58a1943d240f6696c8656822745)
(br 175
(k 8 19 0x18cba2b4e7066f018ad5aabd3e1e92c900e066a234c84c0e03012e96c0ab199d76077304c6f81c3fe032d84c7724cc2d87ba4ac0f0b16c7e33018ca4902cf8672a6485bb9481f309ea3fdb8e6d5a41959c7461180f50a90cb69224d185a265de4d0835ca8e8282600e6c4e110eb583b920e62451073e0ead5142609a59442f901ea6f2d84d0611914e65b510c449039a892269e2a1f9aa231a9cf6c6511b6ce6130399a0ca4ed0ab55620509c968b9228eec9e3b1a84c0e0ff9ac071aad82b038e8287a086b2da282c6b038d42941adcd816ee03094d6220517)
(br 181
(br 103
(k 7 13 0x32c7422006ad833b117b0e96c1e922a038796c0251018e8fcac512da7d245603e907bb94914dd4c89d0656270880cee4327b82b2905ee3fba7977241e14584761a8a2c2a17b185320292da01c1abd81c322226724cada522e05e5fdb683d2506cd41)
(br 97
(k 7 13 0xc306a31da46b42fd628e65b008ed246501b2c512d83c7476565b088e402a761045420703fc5b649d41ec32e4f0a451c901cc2b7821d404ba733b6d0fea07006830888c9ee3f556851c921851c91d87d5a664b6d6c46c26613251c9294d992b62e0bcb60f4901f2330741)
(k 8 16 0x9f4918d52110315e96178e69e610bcd24c9110ba1600874ce9e11036d1189c230f00c6480a5c3ada08f2445dc3690c0dbea11c22f908b7d84ee660a2c3924f01a6cee2e1cd25045481b155a2bc0ddc4a8e9847e5b2b078b630abc961f1569925e378b6c9ad10d5e9e31bb8180632d089ee4eda0189caf1bdb6849b055b53c5087c476437730988368bc3a2f7a332b24464f71fa80fbad308da652bc465d5ae4bb99803e107d42200f84234622e48c6c95b328b807fe483ab631008a2e6334107)))
(k 7 14 0x16d3e630922a6f13b680e4932872b614b35cd042e1240f2b6d074c42e1b4ac0e112e85c622a3684903a7b0d2a823b8c441248a9485f1414660eea21d2e80aca732b3186a338e87e832fc3cc692578636d1966c221d0702bb9487322cae6c46290e9884f53b98c4619330b9865d1c99d94650f2b01ef36a70e96c0a01f54ac3ca4c6c919811330e9b40a62171503))))))
(br 103
(br 161
(k 8 18 0x520f0b9b4311383cde607cabc8b1d1d95cd4f6970da5edf74804940f7254f601cd13817928e933d68e01ee3a7b894ed6b484e9d8b54a453e92b3d9592236da54ca2a078a9592957d1cc7663450546a45511d0a464f61289d6d26979aca21975ad82a7e17826b31d6d8c68adf3694c3c3f0a88c1e4e9221b6cf66530e547e26522d53187804f6951ff188a013d96c5d8a4d44a0f1d257ac7e8e0bc0f31cbb255d4a5b3d8040796ca27b608a8a5923a3f890f60107f89f6265065fdb2c020ff971ec039a004a23a57353d2b1441da9cbc0251358e8d69d17b3465323f07)
(k 8 18 0x35329344e2a055626a56771c8e85f3159dc2e27250044a0f359122f175882c2f2997538332a7b0a4044b6b9a6d15c3b2b87ab3044fc4657950227e2553cea68025758802bf12f09cc76da06b11289f8646aa79d128ba1801159de541d9d1ec0200c1509cf9aa54ee3a52c92241c8e9edac7e6217cc5c6b24a547d3d96ca44e358b804951c3b8ac1e3d2913ac48604d3a2e3b03ca5624a310f6bf4d00f12957088e41794ac4761e3a010532e0f4a48e2b17c44ff015883cfcb407d8a6cd5980ddc44bba383ccd2b178321c9847476624529c5c611c8726112ada64713f35b692e2709d2a614c8fdc42e2db907))
(br 110
(k 7 14 0x1145c2a0f31833bb4e84c6aa50541ea92bd8c9e0e3189aebc90d4617b31b6c562e15458d00e1fc9c88f92709f2d1a631793c1c4c078b804ee29159cedc208980455b427d872a530978e8191793c5c563358804ee0d43c527303d504921a853473181f22e7714cecd8d6649ac1d76970722eb12489cda4d9d11)
(br 106
(k 8 17 0xb702666bf4eac49d4d3b865249dce69a1dca4cc562589edd928f8213ee08d1c1e66526483d342309e21ea5b72d29404ccc64762f27948762354e1e15191c91a9f6e0e1da349ea56d0bf71a971daed4eeb5884c279a88668cad2f1449e4493dda5e920bcc762fd81e63628be256209e6c90fdaed622f1ca38e6c911dba749ed2097923389368a76e5603e24e634a354aa239324bca54f0741)
(k 7 16 0x1c607fa130a9181e6189351869cee31dd9b43695dba742229d356e23a244930d127603b0e6cae8228db84454a96d8cd6e5f8a81519c6b18334b09a140a8cd5e9d8d63054054c398051d3b364e866016da388948896323adc6951208116198c9ad63554a18b82b292089e256e13570382c19c483fa6303fa4ea64d3b89a221e32c9))))))))
(br 115
(br 120
(br 151
(k 5 11 0xae7c7a4d15949748a15958943a8ac146aa45d2a0f415b56231)
(br 146
(k 7 13 0x2943a110334816d43747aaf1b6b4c8159457e99401ae41e71a333b21486795892d1c7a829100f4779488ac5e133308a8e9a1d29e56390ec6edc0f99891842b180a09e31a463a119f1ac7a050f2eb1350cc8ec3c62bf29)
(br 156
(k 7 16 0xbd220518ae4924b7d03fe7a18a38557e1e4cc1f0eb3c2213429e934b92480c934e6b3e894cecfc95f8a8488999934379a388d940d95a26664f2e454853d639f15867249ac079e08cf7e2b526d1521586c141b6b1191c546d4fa9c4c2bb715205eb015f5c270cc8fa764a29c5e0f1015f51a7111aa9155b844e235764f28ed63a0dfed6a9670f)
(k 8 19 0x7206850ecc5322a26499631ebee4b841e4098d6210c5c96235961f6a098f58b7e228f42ac61de7919b463408f49a5b8f42e4d47206edac4ca9c662a1736a049a3d0993d960a07fe674f88e816315afdf45b924a02b8101b3755945b905ad9d6207dc4149814661fb658bc8c11bc8e40a330e4bd04234d5bae67d5204c82b76b0accb4d2093c5eb905118788d0791aa5145427c8813c994d6062086cc62f0500db6461e659e4ca07e634af0ffd480618e941f5231971b528ac1170a7dd3893d4a0ffa036b6731b28cb1ce080a030f2298c542eda2384669d48a9b42f13113c0f13899c1fb9282e308c21fb3296acec6fac1548b42f5c91d))))
(br 105
(br 106
(br 174
(k 8 12 0xdd7587e4ce115940f33adba3fd3b039d66707edba1103fbeb03c44f76e9d81ea40881e2dd0fc81d623b231ba1fb13c452cb29f65162d75c6b743f2238bd16af117aa3f91248ac6cb6719c1fb13dc53a2dd61f91feb74edac37e996d6075193c4a30fdc687a4689f967f23dd07e4130bea0f757a84475b80c7a5b936d42fcabcc6b51e8a8bd44f7d6701e2dd3b011ac5e6a70fca55bab55d852a31d83c42d03c5bbd62d41e2eb17a99add13e22f5f83c576017d05)
(br 190
(k 6 14 0x469f4ce3b13cd504fad971a7d31d52ce3b6b1624d81279255e4701984ce2a26b6c68080f133807246b05)
(k 8 14 0x2313d8c9a358c5525240b6ac43fa80b671fbb2c62050fcbac0f103b6ac446268a90188da4611198807eca8c4f22301268a82632a78d9656926b6c6df8ec131487e2dd03c4023b04d17a87ee5f35fb1dba016707a2e668bca4058f4a41fb5f83c4023487e24f1491c7a0124b38ce76c60047647230ec5655f44d23ad5aa1e9342d62650cc3288de50596495798904663d3c89ad454268580a0f88a948055256eced60765814667498b6986311e90412a7bc9aa07c998663165a687f76aac56b2a28c4c47035b89ad63acc28e17981da4625380454a405524d2279b381d963318b6c68028ed76a7150c4a4026623852c70b07e2ca23404622ace128c6d24d04c2a2f29797d9f)))
(br 96
(br 92
(k 7 14 0xdd2fa83f207885617e98cfe50949a59c670fd82a05a693cd2148acbea411ac8233dd31eaa3a2c664131952524d67284ce494c86b079ee98fc22a0fd878ff52a7514613c4820ff0fdb54d53589f241099aa64c26b451fea045180fd148bcd2a1fb09e223a28ff68458878a4bea17d4da0e2689e4d50952c315a28a8da0a81d433e2b2901f327886d0f89055e8b018f41ee45b591e24d0f678d)
(br 162
(k 8 16 0x2b4bb51e28c49e18e5a2d9c4f30ffac2677781e2e9349345632949f803f5ac0f7671fe97d4c63998c01fa8b3fa36713ce6417d4fee130a81e6b13aee8260634226ea50a793422d9c0f1278ac1fab10c56503cc624f1315ba934fdba408cb0295b2b1c05b55169203408ac543c5ea199fd1619b484798fd246a33138fe568b750c5169e6a81ea992bc4c3c13cf502566b20a2c669a3382a13509368c3789adc2a4d610ac1f66b298d)
(br 78
(k 8 15 0x3d198449a4f8cc621387ff158ce0462413c88da49f208f4628b4f1d257a2d8a7e73a90acafa90ff786271940c468a2d4fa68a9d4159fc264715924549ff5b80c26466701fa844d787020309d7c1881956389c266320875dd07c4474d2320413c7741f1019351cff6238568200e0c8e6311c0d7a295e2088d422d4745882661581ea235692a660381099e8782d358895e50a388e56333d29)
(k 8 13 0x130f618060f9986dce303c0c0fb702a86045089e7327530a682b0184cef8145879023a9589d345d9d4d67e07f89fb0289ee0f9be948bb2b285927f4703cfa660c60f5a319aee05160fd03f6165b3814fb023f03f5922b3c88b151f82d929e258fe26107d4a6ec2bfdf45f57527f9e94645418f49a1368c5a07a82869415b8a64c133a83cfa0a5e4f4cc1344ee9151ea0b2417163f82c260a83c9aa1af0280f53c87f4c67f4580c3c9a7a17d47f0f03e6fa7926a2c0d38a35d87e4d611fe6b0ff4a446816383c447e9ac0fba5089e62faba932757d11))))
(br 121
(k 8 19 0x8a8d1491a467aeb53ac4ea1345634ce17a90d821d58c2566b3b683d05df91ca5cc41b690c8a0a11044c495148bcc21e08e042e411e5a49a669e447985c8fc2b175078792684f85d66783153a83e34325152b0217a7028a475105478a32606bc3aa2a3aed16268283cf4bb254bfebdd12a34ea22317d07f23e859e47d6309afac134a2c622bc5ee6dd18b68622ace0fa16af0aa6adc7ac340902632a0da3dc19f0ff4fa31159496e19cc71aeba911904526d35441953194641179482879d8760aa69d41241fb4e3b3a91815a7368ec22228ec2246d21d85ea7d3139)
(br 146
(k 8 21 0xe94689e6070bec8a156e90d8233307868d4e07881cce292048a07338ce35cca70a40fd03c45f46252699ae11781e20a8bd9c4b021ea3b584427c81e21314a04146229d1a2682daa2685e60fd34d181f84a716f865d08c2aa732a68bf7692dcaf05b34f4a68c268c67a450b6703b989a2359c0f1810469a8e076b00f119a68a4d20a2099d0662117d0c40a7e6090c0fc4524da30a41dba3e90d82d2461149a24a04862a0b3ed181ccee6268fac1811340f02e8c220748c0d7861a33381d1c7d3397b58d507ec3d827d0502c0f10ff4fa1f8a35026741989d9021100f05d1c08444f7c329c660f7041e7d22d18440e463139)
(br 101
(k 8 16 0x33c691562764685ea1fe8b5d2c11d8a4421fed9a4507a342e8aa1078a51ac1990fa1fea2b04e5d227ecef848cda0ff64d66a1b05b22910233239149a1615669a44da77d134436c9e968c66d11854f276e6208a422792688a111eac49a8e01ea2f323aec9b02d60f2560cc2c1340b6ac48e7e2388e828a6399023764d75abc5da9c220a4473e6375269099a048e31a04634726a2be8471983fe1385266cd9f269e98c7d112dc9)
(br 91
(k 7 13 0x753493c3f111862231990beb245ec345219b51631990d2da7207ee452198c54ea762d48c661e20406d2310bfec93f2290c1e4203f41eda119911add0782ec93283c0c8469117d01e690308b04da721b59c466308c3cecac4f98ad5826b2387e312383e6418ebc1125a3456662f02e16626b217d082063eb48c42faa344e116b3b29)
(k 8 18 0x19aa353b1dd247889f32219d8e4811038645108ab486301b0c549ad60ec54c4e603fd15450332134be8b58f241bfc1fcc58c5ac7573649a49ada13fa8bd5268788f90c62b0b9344d1583fa1777988cc5efaa90fc1e178c5ae64848e4fb84d6733d0fdb407bacfad22bdc62d6760d61e9e56f837e472b4162bc8e1679c90cc4e2b238282a3d23b59f9d6ad1e91cd6a10cc064705119b43e64a7055b99cd275358cb17c48e0a6b633f398ea6b60cfaa51a04e7aa70517a34ce690f2d1ac6b0150332b49ad420511e0cf87fa0541446690f3b0146935814ece65d82ae6c915fa466b028bc840b8979273330fd1c22138283e611cfc46150f84c050f2b3d7da329)))))))
(br 93
(br 101
(k 8 17 0x827ab10588a826d1e90c9d2207fac49a8daf01ff7608c523d270ea34af42b2eeedc2603fc1421005b49a19c11179a3427a80e4fb66dd91a1d93ed9a27930f8807d9924f51387c714546ca1476c916c9875776e0059ceacd18cb60107d7a34c766905922dbb3d324022d1db344c4136875325d9d829592a13a08012358a685c850c68ac52303cd6495b029cc82c93d0e97913a0a4427b70591a0f13a68a4ec33985acd2c16696d624d6481c0a3a0b5260f99d4765203fd99271776856954d1147)
(br 106
(k 8 18 0x52171771a010bd5e59c8d9503dc556eb11e8141e3b05cda05f9695dd0fc9726ee2b2c659787e65f90f85e6ce3c9852ab1029de0834cab2f74470c48e265db08532a8b0788cb0fc92b42179d2811fa633f827d509141ece3099e1e779a27c16451315abd2a6e9143d60bc93f2b1a11c2ed65498da626db15778a42e95311eb382617aecd2056d58a54470b3eb759f4a6585eacf07e427a85ebba5b11a2f322b0808460fca55722936ac40a0b3bc70de20bc3d6e2953c682ff9a5b22a6c8585c1ea7670923d5b9848d965f9883c476b101f917a99c3ff81e247e8be2678d01649684134b3e340a4c48e8b134a83cd20f10a80f16ea8482950107)
(br 146
(k 5 10 0xb918b381c2f3c1079143f1469d8f94a7d03888d6609d9823b528ff3c14b90f69c623b01)
(k 8 17 0x5287c45d39688a76649e9b41e2e4b97d539b40f3b1f668272351c567a3104e8531b91d83cb4a424ee4542e11238b6210e28e15113116db42e5f46a6d1f668b7189081f611e34d56d32499bb323f07a3596cd335925b351119a0f14687e8507dc9ccb4ac350f95e850a9591c629916a08381437980e07b95e26da09d862b131adca9cf2149188e23abcad1613209e8231501f95791ca41341119347fab13b0ac26af50936e42b2691cf40e1e548ac05f13b03dc46f2cb30cf8a83fe2dd9d6247eb2c46411e934bb23d081c3e342383c931315dc904c520aec267a7e5a1f84c04cfdc40fb6e93fc520a58ee34e3b0501))))
(br 99
(br 156
(k 8 17 0x8e13ecf462a91adb4bac3098c442666f269b45d0ee14f4cc9a03189ac92af6691c6a2b3e1ac0231168a9d47b7f1a23854569e89c560b81c4e2b031185614d20558c8e2fc9264144fb88ec9f4765b1c5acd3118e07711280be8271e552231523b48f4c70cc2a4717abdc43d5784c5e5aa30267a4a026387a8ed6057321d53c9b34d64916b1c143c5383c446c9b340e6b18cc80e6b028c4b49d0da5f746b58c5d48513fc0fb17d41383c16c94736a4c9493352348d75058b5ac04fc1fe49db5750ad863100f718b88aa741c079ea7f1c188a86a389240a66578cc5462c61702af2270f475b)
(br 146
(k 7 14 0x5dc74c8ee057201694fa3580e3c08cd6a1e02884d2014c63fc70064c67862a43086938524c8e020faa7128ef1c2693010f35bc8163e804660e8bc2501930bd528e6b15014fa335291c0276b54d08e7a199240135a3a684c0e4631)
(br 151
(k 7 15 0x16c1f933189158d52e91f800ba99ae40107e401c7817488e754d1d8c42d1a00a345e6b038013f0cd6d1aea03f68676da2346385a9038f41fa75469a48e4d6b3e8637d17c4b53fc91acfe2f05188428111c860e835b1f4ca8d1d17)
(br 121
(k 8 20 0xbc0598d9446b50a85d323b6d98c55aaa71185c7fb26490a15d8bf754e25010bf2cb07ec2eeb5387fecf1fee39ac6d0b839d41d01c8e4d6b056c61558c282eb53287727646487ec16174c8ec2bd5a45ebb42805d596003021e471a82f0f25b0de475174fe388e078059702b9077d00f5238bd9e3aa4c0e031787c0803a4c0f70f3a80dc81db283d3e1180326279a38a9acea9a04a07d9d64c04d6db1a14e2f152582c768535924ea9a329d4d62e2647fa756d4309b266b27d1c721185c3b7d4331)
(k 8 18 0x138150b9894ad2c9102c7d91f85d6c7642138ff340311b2476ed35658666d21815267900b7503c0902626d6b0f4666a3e8da52a371c1f303879a44751a687eea560216c2ac63d24db2236496f0c8e2a211e84de418f867a5b05b258c8e2e1922666da498cc8e7924cbfc3155882cd6496496c5f63270c4707a924f28a6d0ccf58e0408eb4423d52a145c5f9b25b46f4984f11d9091e0457891d26f21d54a3b2100892f266563b4f51a693c884669a4a05cbcd2251c94a711587c0f14f82507e43c0788b87e31a53be96846c58ac0fc97aec63b2cbcd0c43365804722a3e81e2331896d1a2e0e11fe8d26d3c98127862a27248ad4a476379c71d)))))
(br 159
(k 5 11 0x7dae4768d3c8722ab14a8e82c7e75218e4c299348a82c8633edd58eda3b6b)
(br 153
(k 8 14 0x64a2875720944fdc692514631260c8b4e298b16b2c0f5639fc6605a466607aa2e9c7441a0a2cc6330ffe0f9a9c4a2d24c743c26aa4922b1992c69d80f716dc8a9261788a1d4701a0d16822b5c898931d3aa341f35c81e4d1684c0f700fd45231dd383b2f2689a8ed66492c0819896d43d9222916330cc943f1c35a2c4f3e03f4fc1ff0bee130f159683ffc58ac6686284493f290567e1ec9473d)
(br 87
(k 6 13 0x4e8ccda8114ae43a1314ae58ea316b3e9cd67f1034e2910ceac76d5c8bd43c4ed39acc71d02ae452757d03c416d358cc6a19a755f4eb95b)
(k 8 15 0x11cb60515014928b0f21a083a529d16c7e250fc15b41d8d47e2502ce88c8e660ea341e8e9d45a144f32da08b63f148edd41fa369c471992c98158d1c83c7e5a2d8b6399d07a5415410f4a3475c8ed1a6735b11e90d2a0b169243b39a388a2a81251933a813891c0ab97f0f98671f8d4528d12c99acea2747e520f2dcb4d00bd64d923b9621b48ec678a5939600fb3b0e879f5a4140e2089c4da32055e3fd81592416d16946050b4ea6102a04c7967a03e65d87a35a4ea764a46a8d0a055c8ec46a68a40fd3ae587f51d8fc3b0569352b))))))))
(br 119
(br 105
(br 163
(br 146
(k 5 12 0x7b03c4ca1d05f2a75b87a2a340f11288ce8d0989f2511d01179cc6257)
(br 161
(k 5 13 0x752b8ec03288740a063f4c99c8ebb61e48ec2b9c8aa283a0bfb760203fc143ce6c1)
(k 8 17 0x15fe4683e9d62673988a67008ec01178ec3c62790caa2230a91cae00b38a2664d3c82f5197f5c6676c9e43ebc0ff80aae00ded963b5100876676c9e45e1e263a0bccce790784422d382f500b245b761d089cd8cc90cdd45e110096ee62636a692813ce2cc6750195cbadb128a34698db552026f5229b62fd1cabceec4f72685a36854f2657b1c8fc1e3e5d803269454673614caec04110e87f462d7b052b1626329c02050f8300a1ec9289923f9451dcc6328a8021eda2399649b45f50f814025d4b6185f24d03ddb623a70040a7b11178026302bc20500935ecec2f3d8ec02a2163380476133c87901028bc3c2f02a88e83b70b685c478218ccf321d304ec6701737f)))
(br 99
(k 7 14 0x7b009327e324c685fc750522a130565205a681a343fd5493dcf27700cee528e0999b2516026a0746607402991990c3f239150981a2e9c1a942357f5394e02959916837454a4c61e7607e4742eee9a42392a2a5217d5d60788b9b4354a8a5368c5a8b7b05)
(br 171
(br 157
(k 7 14 0x2641621368b4762500874231882c0446eb3ba28ee316d0b55c767303c0f57058e6010983db435079d97f45e623fcbb0e8096a1d758ce1dd977308c5939a264263f078843f10b3948136d2288d6af60ff7760204c62c277108e8187732a0cc2010fb68c23a17dcec82c97f)
(br 181
(k 7 11 0xf617915e40b4f0189eeee63b2780b68e6f2170742f333e480b51228029e0603c7476577735108450110bac5a00cc852765aa653c19aa2da668bad43f4a884a68dec141483cc63a450020564b08456183e39aeeda3b7f)
(br 175
(k 6 10 0x17a91183f30b11fe174375a886f27da57740ad313ec1d514a8a8761d1f0f03d327e0e8738345a44d4a3458f8f6952bbac3a3f0508ce6034108c3a051745)
(k 8 15 0x860ea34463b218521d198ecea16020e8ec45218ab983aee228743b09a02c96518c3c661d2e8a8195c17c4420caa346336d21e28337beb078f621169f81e2e87f5e301a6a29c27eda211695c7623218b5654ab6d14410e8ec5af61d8095c3aca290fccc1d2298cba170f03104011d109327b3b2bf18a8280f291e46a337b338b4453398c0a733b1ca542d3d8c4763a0663f6d338ec5af6390d4e6311d8ea542c7c5d188e45e1f628623a0fe46f52e8e45e6303c7c1f4d148c4ec1f3d8a4823118d860787e4ba3918b68da41148c4a2763da35b26ca2d935a311d157f))))
(br 187
(br 161
(k 7 14 0x5fd2290cda310a4dae6a374914544e310f982e008cd3231150509829994f95c3a510290831153392caf161883b2b9aa9d6ef653a34043ebb4f0722a7f09932970c404ce1f3109320a0ff0a49602999b47f4593c02893969)
(br 121
(k 7 15 0x1d6ee07c761a8e9edb2ca11df97514453f0b6494e1fd68e5141da2ad50c169f2eb28a8d96100ab4d2050141ff3bab4de3905975143d341c8f8fc9f0befd22e1148aabc630fc55dc771dd2d8691136d06a3a0f3a99c7299538b87e91098d21e173bdb81f85c2c2ada1d31)
(k 8 14 0x23dc964f6d198ce6200a1e2e453687f91353e1789b4ee66db2389c669de2466288b9b43ebc02d22a2da0a9b4cc57173b805171d9b43c4c74008ed06c626b08d4ce990b0b58dec8310a0c4f3614c8d42d442a08cccaf472bc26ee087260d1a013d944ba2607c8acf8ca57805dc46188adf8173bb74098ac1d385d83dd0732052881fe427e5b9dcd50a83e46a4e6f1bf0c265184d2f7c9719a8d5e4fd06696912bda43f9830f9900874c2730ca7e0f050fcd5765fb2506af379847c0e87b14ef6e331bc0ff1bcee9626156d29)))
(br 195
(k 7 14 0x3126a54523e251323b519898506fe13e0f26b156a3a4133892285f926a2d3e793f98c6220ccb3e3f07948318332ca853422f03fd7669893c9d476010b93fd3246c918c8617310edcd16828e20c5cc22b9748617059dc4262a713)
(k 8 15 0x1f8a9dc0a0b58a543b98ce62905ba80a773cbd8ee7939814eca11d815769e8e0c52a0a20c482c31b71924e8e0ed1de4cc2683c7e528303d42eb707e52450a41f951fa68fe2ed21865ab164adcc9631d09a8364a3b0d6e6d294a837f92a0f517c1b7c4ccc5b91c3a525bca9fcc431369362eb45b8162f22790a52a9a0260544cf85e63a05fd2fb8bc4c1eb72385e65213d5352a663985c666f2395d3e150b93fbe2609dbac4de31a38e83a025fca934c44d8b61))))))
(br 102
(br 146
(k 8 20 0x7c2b93a740f2e20cad0990502bb69df8e4862a13dc3d4a5e00fb8aa683cd4a9e13466161f81dbe115d9fc540b47589c33a1087c0f8d2c482156397897074e9381b4807882fb150991cad3e142961313a385504153c826820b330c3cb7495a840727b7017dba4d41f73f8e4221d1552a6919de4d5890408bac0ecf23d4d5da4f5881ee54a5633208caa5118cc9e5d0449e2a9b969d0191c11c472b0b07948cc412326422018ebac0e7b32904549d020a2dc6a072680f1aa60391a6a3a078bb4f151781ee502020cc0fa6a848ed5378975e52e107c1d2b50f485871df82cf2412981fea1198990d6eb33f8221d5290c168e4d2331)
(br 156
(br 174
(k 7 14 0x27328591c060144826475ba24fee38cacde77138ee050880e052b131dcda350e8ec773781f24b13898181ffa983ff019589d436e330c2350102a38032789d50140250a38014f50dba249fa1225e2b2a5223327dbbd57235548cc055e2313c14234701d6a842208952c3b93555206472715)
(br 162
(k 7 14 0x3aca100e640205324ee0102b54d5dc4ee1759d4de03009f84e3ba5934066f650b00c7f5087c6a96e9017d239a59bd7465a5984dec32e9067c1bed8e9f07d9bd944c005953e0f937db86f0d47e064d0fe9aa0799053e262aef)
(br 178
(k 7 15 0xa65c94c1fb1714cacb7770bee5341884e23f9d446222f27ec8a61bc4c548e2b089358408d082a47e8ee260a730037f4b8b49eebb93ac441ceb0b9bd12153bddcc81ff0bb2d320ab89cd1fe1723934560527896ef721c4bc9e420102a7764b88e84726b8889a88fd07ec1a8380f73c213f41fb09f622ea66a5fac027e09a42111791cdfd61372d32760165)
(k 7 14 0x6d91d6e0333269dc2132522411311c9abb08afd8448f6804d2117911c476103873532edc844d4b91093c227e03154e801470988fd6b7650790fa89683d56383f6269d04c676e77006ee133c80c3e0f937958cc964d65398564f9945626461384e08f317f80a644c4656af0ee61135fa64c4718988ccc770315a9))))
(br 151
(k 8 16 0x450887401a1a040bd404050fd8d54358a37a4013b094fee65600cd442a110cca3b050264ae64e648886f589598b68226d1880457f9ec5a39009d83f6c936d06020300c9db56e6f239dc6958bad327b4d1b242db3104c8e394c9df496e1d9ec3fdcb3780c33269bc9c96c91d476710bd43a02ca16c700a77018591c860e9a4da0ea2b3c865606a3a9967e4b6c8667b2cf67746b48c203c72d9a7b1682888d903bd874723f3117)
(br 161
(k 8 14 0x14c6639448da6233649ccdab77488e2ea62982e3da2874768e33271b4c41c1708c2ec9189e51c9113b242e79218c44ce60b8c5b52c74e287c2fabf89c3a3103a4673648c51c350f86a2339a7885936e5600ff1544cbaec1c8cc54e3459bc4c53892f09c198d533c2391d8765c1c22cc85e72d212e0f707d9348ebb379a46d4683a7818f20e8b8ec72730a8140e9180e02050f81)
(br 121
(br 159
(k 6 12 0x5cba4ba110b118862a170a51d0b58ec8460a93cc737b1db3c2f321b7a41fb0a85cfc151d8042e720bc23a900a64542e4379)
(k 8 16 0x78d40239035730b004d22ada231ec5c528ee343a7b008b90139392e80a266f0a9ec6acad9419c5936e3792c730702a0e04710260a7b83b9324d22f961d87c7277079da011c8a8e61ae280c39150ee024b3789b6b24460744c066917972b03a1546b2d921f97294f675250088159902cb96af1f80cf60a0192c4b25d147e560bb9677714c9ec722a47354d0d4ee0ea3596d2131b48103854e23bcb3d8284fb1a9c4eb92222844c1e01648443285b6cc91b44f2c2a892383ccf07ccc080ed94ad1396e14c8d53465648745cbc7695a448e07c0803724b218ee691779))
(br 171
(k 8 15 0xbd6e6903ee3c8e59e5e2d1d8f99f7625cf226155b91d766a1939a8be1088ec726380fbe1387ac5a39398585562468792e2d3f0ee2d11e0844d427e9c97c6fc138d4de2a19a8c6ae6189185a2e4f32dc13ac5d60607eb685d921bc4dcf3c1c03ee9727816c2261789cccf23e0f984f297bb0b4e652a787cc2330723445f09d41fb2302c2eee733502a6a691cc661f6693a043331057b11ea2709c7c0a528279618b1cbc841db08c20e1bfc0fd80d841e0abb970bc53379141f021323bc8f6054145e7964b89ccd4745ca8c1c0abb3c85ab9468478935847eb9055d9e65c4a32635721d0143cb29164d3c89dd22ac7a303f479238bd8e3a8d71351e40fd8101)
(k 8 15 0xdb3126adc8e110ca166d54b24222533097121117fe2e6d40814021e03e040297791cc33409bcf2892f4b93c67d2a5c2a07ec3ee221a815123300c05b9458cc9c1db683c4603ef4aeb17409786f34482e3b2105c2a3b459c4ef2e2581d0396620c20a4b971a88835228b8ece69f2444a2a0f791d0399753178e43ee07f9a9de5cdeda1b4872e66255b8ee6d31c1f7b91d9bd3c22c1c063f1ccb88d518383f6711d8153cc4f2810113)))))))
(br 99
(br 103
(k 8 17 0x2630b198bfd00a9d43323b14332528b168954d6789d5383f235991689c5c18ce84db414b8b3c2e5391c1e20a5c4d2cf0fc9da205c40f167b189ca10fccc88b11dc59a61ad53871156ab3c3f213dd4ecd811322a2980c4e472936a051626021fd2edd138d4fea7206927b8dee710131a85fc61509ab349e760a65c765a1e3fd0c21f93483f6271a59e02850842199668276d0b8053a0a949350a6a95a30bee7f2788407d8a49e1f89a87f0fcbac8fd99710d62c4285e661974c96bd875ee854c2fe3fd093c6a07538290a87e5fc8e0fbb35320788d42a8e356693c56239485fa270fcd189e68b7b4296a855381e2723246a3353a5c1fb42b29468507a64549766b3c997f290110b2eeb2d3f)
(br 113
(k 6 12 0xf60381148cc650bcc76ee2f6cbace2fe179a7466118a42e15388cc760ea13109a3b8ae04942f30d4673a7f26c6d280e3682d634a7f921fa84236d8ed660463f717d4760ea17f0b69)
(k 8 16 0x17e6dd3c8b8ccd20f10fc41f914b3c5a311fca71a8941f95327f3c1a8a92b029a055fc4a07690ee264d0c51cda0d51d3b3e531a1a9fcf20fc42a07098a4ae46255142a7903b48957f1981cc5ec0fc82fa305b1a1f9099185a02ae22d2936a044c1f90662a02ae2a3168991ca5031a0252a840ed21e169a54602cdb4a15c90f6cf16a269d13b18b856149725e950a52d3809f8ec856785c5a13dc650b428cf12d2a14ea2e12e030a2a7e3a827dba83f6161958db44a15428064091817031185532d217dcae758545d92042f231334e3507fc4a02119d476950ec54a147690f39)))
(br 96
(br 106
(k 7 17 0x13f661169589c0ca62b03fc2920a2c4c3f37103fc5f545d68e4c24d0ecb437e8b43f32e5683f2d24b81fa6eb083f2f22ecce6a13d69c0fcc8b0789065c14350ffd5ab753b08b45eaa50f0c2956e8beb2e1bcd9a81339869cf203852dd03f54661112a6271589e22e454ee4b15bc98dc54e6797358d)
(br 104
(k 7 12 0x2fa9d83f6351688d6a09da45a991184e9c3527a5c5a079dc899156793c4f1a81c3c4fa72d45aef03cee47faa30c34e09b684f13d3899128a9d41ff6d12f462d3adc878bd43501c2a0341408c405a6add034e1045663153a9d39e078b680f0ac63462d05b93f)
(k 8 20 0x4b8ab2ba59264948562734a750346294ad6e6927a05b4132689c2ab740d380989c822a1e330265d8a89784fc4491c4e69278a81c2b03a0b3401a781c4b9fb4b683fa8b5332e472785ea00d143d0a894d0e6a5973698a068c3489e2f5528784f713f1fd9a357b0270af2d2b061e279f8cc9fe2909c0bcc3d0acb974485605ea569e07a7534d68c293da14b6e40b51b3c03e63fd7b13fc7e8567a793a09e541e3f036904c4c879165d9a6927153b8cc5f83c5452b14d4e8b6e44f4e83985034e279a41fb02599308cda462350993c7fa1a98466f6760a2f)))
(br 93
(k 8 21 0x31b9219ccb45ee11c22a3bb68c4e65c934622f0b7b1ec119a9e4c2ae0f17fab91899c0e7334a9cb43dbbb846276520ec1f735678fc030a51c3fb72b3481c1e8216bc24d235c862853f07ca8da415aa9c52cf03c4ca1704ecd290fc8d20703f3722bdd6603b9179aed82a13481c62078d18c1e107e69c9757992541e42bdd284e2bdc521ccad726af6760a0fd82da18dc869976584c218187e6310283a08560305646670aa0856471fb2d34f2779bc0b7231953910401934ac82309e55dec7b3b4a8c2072959262a95347e563bdc9a90865aed0a565337db8991d9ecad0a0aa10422607e9056e0dee6f2703f45ea613c45e8e0e2d25)
(br 103
(k 6 12 0x6114a5482035c89d4adc8a51d5c81b058a33294ea55a49c034eac44eb94a91d350207c9c95432283cac1f31)
(k 8 18 0xd22b976783fa95a04945b8bc8e54179d188ad2a7909a040ff11bdb3d4ac91422d5293ab14b019384c0ff26a069cc2149a4b919a9c4a20572cfd939890af24bc770541f70cc2e4526906240a98cce6d450bd7265c27f53b12b102a178958dc81ff9617ec2b98902a8aa1c936ac4bcd4623a17895d9368cc82817b1052a6736ba8bf118546950c312e246b38ee1510625ee5d0a10624da36e492b0a5e4aba83e66a204632344ba82b2990a2a89973503c48942a7c86952f39189d26322ddc1065c0cefc2134a6242b31429d8f8797b0bee815ba7512c92500f890aa6852b94a8acbd920fb8b913793521)))))))
(br 121
(br 143
(br 108
(k 7 13 0x10418a058d6cb7510dfe319f2dc628601c5b5381cd62a131ea08053b9ac7453e981f2063d03c08b5070e9323b1e81c6edc3d3a2480a02959241d3594402cab11780c6d8e753581c3cc7024f9443a28b285d2b59a44910329878c454050781f8e41219e85b028d4ac7a419d6d)
(br 105
(br 159
(k 6 10 0x1fe41d322f1d8e665464c9c93276dbe90b6488c2fbb03d486cd058f2991c9240e6c20944fc92da2a18de502b11d)
(br 153
(k 5 15 0x57f83cc961023ad0bf514c643690e4ad320f6f8a92cea82a9)
(br 161
(k 5 8 0x204a3510ac9eedb5d9c995a4549603a040740ada8c81051180fdd95a9c2f93d0f)
(br 157
(k 6 11 0x1e151e9338616db42a0f610461e770a86d0b219524322a8c54475e0743cee031cda8ee056a7d006cab50f2188ceec5c3692d4c907ad51b863507)
(k 8 15 0x152b0e90331b4b0c48818d41c0a078baee2f01b240a6303c97869228ac4ba2881d869903f60a1f22b288b8e5615e063b6a878a20f144040f0ead8912e9143c0cac1f81b7c92ee2a30c0f0364b0802c90295924f5b40298c991f8e4ac8aca915f8e4c692da264023b029141e6650f18c450f328a88c5080b24ba3db759a339d94431c3f94527b98665497d690ecc20f8a8c6d1d8db32010307145325e184ed322f050b192ca07988f04eb1bccba7b4c8cd055399cb60103f592c27a09f201690ecb6a333b643c3b5187dbac2511d81)))))
(k 7 14 0x5396e6d3519ada475b8ec1c9b53807188aac486da3d5b05f9a1b4765e820d4c22a0bc71d074767b188bc143bdb854269d1e87a1346805b5d61307074143e56385b4765e0e8761e3987454810a81ea2f004721f1796c1c86da3d9b0a6208a9d4fc760a9c874c405e0f9a9eed22691525a082a7af2a22390431428041cf23a9f814ce2f99)))
(br 151
(k 8 14 0x6d1585c85129cd0c6d5b190e4b624b68f4390eb58941d53e48088f51b47a35432d84320e58c40ba18a48e41669f8d52aa21f99b0643248c4416d14b240414148d544c20a5f449208d5447413cc9a310b21904029450cc62e1893eca0fe8ce0135a19046ada321150a6ab6205448b2a5e1f8e41728a893cca425173a9f9dc0a63188042ce5621c8ea39b45e0175588edd219188031880432eada8506fb3d98c0d520bcc62b3487cc14622e868105d65775fb6c7a2b09afa4306a87e5ecfa0a7e3e8e8043216094d6753b9fb643a1917c711)
(br 155
(br 103
(k 7 18 0x2942e07454da290de20f150ca943a4936b1805d2a78e3520d1c459a00945b63a46457aa4ba1e5b228fc55b6517108a3f429ed5e02db045323fc7239460c110abb40e51492b007cba72c44029a125445211256b42e348542ecd4731)
(k 8 17 0x13e0f155bb04da32510b8da0b09adc3dec9254471012b23a8c0f982e6d609c847153696c2e323da557e0791c2f4607a4a88b639019b0161728eb52a4724a89c4420a81f358a39b4645b1c80988ee85009b42b204321f0e93240a6c9a169f1d10a64762a4903159dda4290c8ac930a01c70562a17389028d65a9abc1f85008382ecda7c2d320c9363903d476af691e85c1606638070f07cc64f63f1c8089f31aa45416ee8e0bff76018062b5a07a83a1240c261d15074321617473111))
(br 159
(br 99
(k 8 15 0x9507c4d0f818bc02c90b054922b06ff0f8583fc5e1ca042a9f030541485476062f0b8583e21da56ef4c1c0fd9f53e3a9f89bb213248bcf2991502c069917005d5ec1d4fc75991182af20607454ea1907a8bc9b46519d8173f391b007fca58cf6b11ac8d4b2a06c760115794c816d939007e859489f03288aa942e7e8e0a53be93e8fc2c4d1d5ac5c460d64947099340c16db1543)
(k 8 17 0x1ba373239104408da5c332a391d1f9226b4084c5e07f82682495310299131c8fdb420cc9347e9521011fa42c4615492080c6c321442c8215319f4e415219dc82170a42f018a9042ea2015305c76015287fda33582c863b193b5181f6173d80c85dfac76544a30500a944c513aa348106d02bb65ade8c6664218c9ac47ea8b64c65b2ec554a7228dd51a3046fb21e782d44c93580a640a7eda09f6156b13ef653e7b1da8c92491d8588c52430a818d9c59a055c476a33592433804c616290a818868d95190470aa5d4436ad0307c4b17103e45e3e0b88d6c492188c2e15399b08617148545dccc6b64b695192107))
(br 157
(k 0 0 0x0)
(br 103
(br 171
(br 152
(k 5 10 0x35516ea94c6012086a528d482a2011d1e884078bd8745e13149f46c0e5111)
(br 161
(k 6 10 0x3a1ec12d9b47a1d8fb96690f0ece4747e7b0120c3cca6d1ee58d4023f511b41da643c7e5b609ec3f20ec5e99038787a523fad1b)
(k 8 17 0x3b4ca9582850c1dd9952a5d0a9a529443a2e00a64765d42949823b2d8e41b4b9a734430633454131443c72156d5a81f90094886031ca68d234b1c1f2064438e9a890c2226931a38761d609f52e692885d4d289a5ec6c304ec7e7b289f46c039aca768448e0671ca21a8ec3b991a5ec6c114707c8991d9ec5d451b0894c010051432734761b0c193dc5e1450616850b62f038843ca617d8a8f4c6ca0f4881c7e37c8bd066a974c703914e6ca2a31d88f40fdcf6631b131cb688917c8bd060f1ca6a48026907cc2f51796cf6c11f944112e83a7bc70443e6851f833829a00ba4b6512971)))
(k 7 14 0x630784c5b614c81391318c68e4aa0a9884474d264f6cb3ea449a2f0b209cd827614594260ec2c5e1e3f6d048bee5e68bcc12db09ec03c43e547401eafb9a1db08a2f63da69e8d83f05cda8511bb43b960117e388e01e183861858f60c0381e27e99032641fe2f1b11))
(k 7 14 0xc92685e607da0c9907a8d6852f008942f07cc1fa3a32301a0ebc835369074f63f6b3b8470a01c708d534d8183e22f42a941c308e8f4611ca640d0607e4ea01b4a668c5e3631a54419c8be94361505cee2f11b242f1b03ff8e6b1d03ad60c8088ceec90b47)))))))
(br 96
(k 0 0 0x0)
(br 113
(br 141
(br 151
(k 7 14 0x26b3c520b299dc2e0a4ee170735188c60c7042c2b69b98c4d627076d0b8359cc1c671ae0b685cee4d4306635138a5b617075b19172527b1acbcb6064ea2f6d0b9ed0d76c73ba8892652185c52b685d024085cf60ed663b8c966d0bad80e622257)
(k 8 15 0x260d9256c35d18bc0fb1bed9e3b23419e50617af0fa8da4d65b17e38150b81e46193b96ccc5e6b071f57637021c42c1f5092b8f02130d817984c6d321f02f3d93599c3e4fb0b904219244cd2950b904bc69dfa7fbc8616231483a3b07d0c322a6da49040c031a69108a941f203e5244c82660e6206abb348196ce631c71449e399aba83e62cc2a4927a8290797a84ea0fb89f6261b4bc1f71883a16388aa7a04248b6311989b6831c10b0a8c838af691796c17fc2c26622217b9))
(k 8 21 0x821d4b6434f8d82e9ec219c7619218a9042e262bf41ff0b90ce2410ccc8192da643a5d3a82c2e36662684107958c4663a430fe6f640946695d9582b26b08c2cb3e84f1209d9983fac326a44c2a38101e292b528cac261e3a159481fe188d2660e362508114ccaed4a7d2548ab8281d3da04665e15866620bd5eb72b2bc67979587454ee314f070bdc8432b10405a190544329a10d44ce57209886241079d))
(br 145
(k 0 0 0x0)
(br 143
(br 161
(k 7 13 0x3641cb607a88cf62f02807fbca6c098387e643315109f61cca23f32b03d4263102a7c28e4a2bf228750205359e55c9a206ec0e03e189b1e95efd6a4603a6c7a1d5b01c143c019582a0e1bcc1e5e0518934664b6d)
(br 141
(k 8 16 0x222188cc6110d999bc2b018d60e0ba6606c5578446c8662089ad8a510e88c62734d07a31b29358472019459e113f19c082f6b07dce6158f544224089e2319b08458a9a0d90c9aad01c7551089f8268a88c6d2e666f310b036c725952d6065b0888c07cc2211adb0cf5e4816181f21a8f5021d5b2cd023b234d0f2c4164f1a9bc7a638d454150c87f263708c77606e3569e8d4194d03b584428afdd24f0b03cd8e15310ac511c98e35113d5b6d)
(k 8 16 0x332177ce60566995345e0f4fe042610de47e621446ccc541d8cc6c17e4866633882944449e30c44c42c3b98d94651519b68098fc44de620f22872193a855b416c0c0fd3b9940f2d82cca056d6f8d846056a47070ca7358b19442d8d8b41b0701c362d1106222b703a041fa0eef2571ea058c315895dd8532b91ce6c62b26998a861c3036629e648c49e4b1a81e2223586c8ea24d0b01c2f55b82f8126adc0ed65b0f0ec04f5af26b081dac66311ab24b63613c323163c76d1d)))
(br 155
(k 8 15 0x509e40339da851175883c61198d5cd523151428a82c0abcc0e3801a88a5020b0b83cb78e054d4dea140d8a3852172d864975082e47199e4c4295b1aa15d475204f2272381a146d8ed5ea1418cc54da625bc71116c1f98a14e65b00fd27845666a17a317b83f51bb4662a2ff4f6a303ec5c1f20f606731536984b60a98dfa041c348c46697150fc6a4f0c9842c2e810788ebb0663f150cc2cc40785112d)
(k 8 18 0xb368ad86410aa053e1959a5c47da05522d118ac8e290a9040c0fd0b83601f23f56b768414f15d682a473885c962d02a0b27da35ad843e217fce2a320a5cbc04e8cb636972099817b09e416692331c8ecf11c552a078520ce2b63a87b30a5c0e5a4f3318ec152383e2b51a902790fa857a38b90d6ab10a8a6a403969f48da4320ca7a3089aa4a502b11527e2a13ed522e1e8552ab138a1c283d11a5c061e1310dc506b66600763132390c5d626d01f26606c1f36385cfaf23c8a39f6c8d9984716bd9f90c543890dd4951983e20e470d81f112e66d25a16622257))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x21000504000000000000000000000000000000, 0x58400a80200000000000000000000000000000) :=
  (br 123
sh_0_r
sh_0_b)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, true), (127, false), (117, false), (122, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x21000504000000000000000000000000000000, 0x58400a80200000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3.result
