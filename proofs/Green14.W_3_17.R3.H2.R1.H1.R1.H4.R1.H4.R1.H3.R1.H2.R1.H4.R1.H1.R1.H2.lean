import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R1.H2`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2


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
def choices : Nat := 0x45a2b1388c3e1d0d8642e130781c0554a84e2692c954a24d1c8a4421d088341205007e3b1c8de6b8a44a210682c11ff0085421fafa7cbcdeefb813f1e2f5013bc02ee7c3c1dafe728283a200000c1817020340e14078203e1304bc82006748480ae76e8582a287b38c30eb0d83816271586422f41089434220f3a1c432133b0461c148a9cc336d8b9beea120c45adc7238458de6d0e9ac356c2406036678e068e01e8bcf63b6cb35a88d68b286e41448fdae43698e50ad046118903c22101aac83b9e1a49763248943e3d305227f3822cb09865a798ecc5033884453a324fa523e13d7c8f4311caa4b61134dc994d959429d281e4ea4e5fac892bd61b118a71289754ab62d1a0c8ad5494c98734fae8bc6159a88be6a33300dab9582bcc4b8349b178655d9516eb130164b8a33398caeab2da9158b55a29d5ca6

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
private theorem sh_0_r : ClosedState 279 (0x21400508000000000000000000000000000000, 0x58040a00000000000000000000000000000000) :=
  (br 119
(br 106
(br 174
(k 8 15 0x559481a2b47dd9c2be3b21b1c70835a4866708a2464dd9acb6449990c11cb070ff86c0d0388f110683cc0706c0f026f06b58e46b449980807d9d992333f93a1c2293b644207274388c0fd0fcc2f3337149fe040fc726c88779642456638cc33c92f955dc2fb8dcbe7f15c386b2c1786ddc07ddbdb67127c486199b868c8d61f9826665f0e10386e4c8c2604038e207218693464070cc7269dc777f19b2c365f17)
(br 153
(k 6 10 0x87111c85aac09ad83c661b014d9d9aa0e0bb92789fe3901daa02ab1915613299ccd6029b09)
(k 8 14 0x11ae4163281149badda6d1450688168d288c4419084461a110342216a64f0a47f6910d8382210c888c34620b834220d96c9a1140aca29861722a441aab372450e0d03ae4324f0b5f02c4f11550444e6d07cc810c88c1c071198822231086b3cb314834a54788c4432162d93c461386a299ec50c8690fcd8b02110b8a4ac0ee0426d1078a6442e666e0a1646c9b8c93422a60f01d0231088424d058c6e429aec365227044b3021333050104e02371d2b72c8ac34623709ab61b0680d581107fd649ec30bc4771ac22710b2b41c0754439bc358e1b19217c97d561a11675984c42c32309)))
(br 151
(k 7 16 0x27d4cc8a10a8c0e812cad93c0d22844677529089b81c649e0896cea8a6396c357c020688a5263b54e6ce0a0456c4f561a368c5caa0930c5c917553eed1946ca53a2b4ea3221308ea0d092a9aa0a1140b923706af9eccab6d239)
(br 101
(k 7 18 0x1984ae41a6246e766a8dc24044f84934bea1453d85c010683c6619818d5228dd360307d9781f51744854441cd29c42cea073d9585fe07e8a10b55c48f68f0300676170a88840b48bd1a675926c8b3ea1092244aa0413aa450a83ccbb44856e55a020b9ec26662b4bf2adb3d806175084cbe666e320ff40240867542a09509146e17a4406153fadda6253305)
(k 8 16 0x1eeb472115ec1273a302ad81a030d864195b0b84d3ea15299942a308512a55b328aa9d44999da2ac6e959f5080d46361e1d9cc7302a3484ced5172998e1d8cc2a9e1751978882af24257289029d85c45328480caab902b4836df03e45d12390884cad0895556178487669890eb266f228285c730dc8aa93d1ed53563da27b68c4b0ab613a2227daa426430a9a46cda224ec892f328540a43850bea875370a85c150b87e4590143c4b02133301))))
(br 105
(br 159
(br 121
(k 6 12 0x94b2972288a0fd115aa011d40416362cc6ab5179267964024512b565475128eb925f2187e5c2522b90486c1e9f110f8b4a2b92c92c513987fa2186f547a5f0b89)
(k 8 18 0x45b1ce6852589ea0faa952e4694d2eca255d97d121ac8a760feaa502452691a2f91286d1676c34b8497d3a04c48ed8b29972071b4b9945b16a2878454be9a94ca5f448f88a444498a04590d651139653442b554bd2220a188a29acf890b2cad53b848588f0387efa623d5a590965488682d48858c41a814541034ea116ccec3ab64b44f308b4c9c6103c08820f516a9b27727c1f3288b43ed61fe915aa38839920fc8d20d1da95b21b4102a82250e8787cce6a96f4851971e9151eea168a62d1f339073c24d5354f49d4980ad91c8787c82d52d0ec36416a87c440f518901))
(br 167
(br 181
(k 6 11 0x2042207e8ad9e3fd1383ed606a28d6370fa8cae4d1344687f466021bcf83c0f20a149b162fba507c51971481aae4a0890a29218559e02c7d5)
(br 171
(k 7 12 0x5c1ece0b07dc961fe8c36e0785d440bc6040127308764b0ac4e6136c0e9f681f52053e172694aa2d628cb8a494370dd44128f954ec5f30d8f90d76411448271971bc08ac6707aed8e2e065c8eca217d5)
(br 176
(k 6 12 0x644e7181064a4ea0fa880f0f97ce3027527ec1e170fb984e25f0d0aca4cf0585c3e4d2fa8d282b07dcc271811485c0792c4322db2f8323e17511442e6d309c4340c38c08a42e51d5)
(k 8 18 0x7e772953b9c43f7696a8caccae450c40cacc4f12ba685b3c8a1ace22b1909c560705a3d2eee060595c3415ae5661be42c0e3203f42e214782cae1acfa5027b939c41f52d88463720d6d414093e0f3489c0f9d8ce253ac984a2e45a55261d49d672e1e5a0d2574f9b5bdd436b3d966f9522e8c660f07308c2a501c3dc604065d2065910a080341458b5a4ae1a2d87c750c884620f31d4425718dc83266524985c408eca606361510b54072687eb2a03109c40ba5309dc6d2645205547c209e46c3e33293845a2529a7c611f0f5101))))
(br 163
(br 103
(k 5 12 0x2282e512a6ca889c4569b1b83c25aed041f5206e33b882be85)
(br 95
(k 6 10 0x208a41e0f882090ff185fb8d0cc0c04564b1bbda986e11044ac410322c241e1da91ee24e35f)
(k 8 15 0x911fe4021f6a9aa528a5962b2585ac70f0342aba6c8ad5588dc9f03d3e222687fe1f99b9581e1f0327c254c092b80c1e4b0fc4806370e8ff21f5f7707a91a8b17f68d45bb882890187d3e0f45888748d1980fc8883db207890e8828d0f8946606022143e1d19a98661f0eaf9baa6741ffd66824297cd500d070c408bdee4d60f4f8063e221bc2f703818f2d9038a624044d00b2d8e22b2d623e3d0ea7c245295c9c0ff0a89a20959221d0f83c0d4c2703fc3e121483d3e1d0faf80e1e8440ff03897709f74558a958e1fb8eeae4880c4b1a0ac0213ac40fd0917bace053e23795)))
(br 191
(br 153
(k 6 15 0x1381acc5b429f41e3922c3a1f468cdcc425b49904fa530f83c072a46a1968251686df4ae5b4f83c440e43c2407df64b661572901)
(k 8 16 0x1041f3e83e64105a6d54bea334c1bab9d4577d07945bc6988aa9366b2c8dc7f93e9057c5b908d22752ade3d6e252d8754b3629593a8185620e18751612a30d268122716c04ace9f68856e10c88112d0aa1f3058f99282060e85f5514c328a540f8a43eeae2743ee2b8ddde593483d9f8651531d471210889ca26c87d139683452b26188e481ec35516c5a0f9ab8195a4f999a42774adca32e0b46685339eadc3303c90cd4c151db3c3baa018451febaba4031e867a6cbcf3782f7b7308d903db8dc7a432a1383d2e3303d4d0c242e088348633a301))
(br 171
(k 8 19 0x7d44e414d9da452f8f92c47c964569b1bc09721f44a7cec4d8eedc6eae004cb2583ece61b2fa087c0f11de182bdcaddaa5381059162c9bd04348b450fa534089d3eaa021f0ccbb5b8048a3e7d0307cb66b2bc48a20f1f482be0306ebe19cb8dca6bb2f8f83cb60702454f92a0f8ccb6060f0114625160f39d057013a92914caa505913a951a12a30126c6e6b078681f258922ca8ef01408dc8b4b9e83d423cd6024517cead983a93ec241e0ccf5540f325c8b0d14c05729525274590911fb2a3d0305d94c3403869d40a0b285fb2a92f54139adf4ae0f8951a181e2089f60f54aecb6330dd365b0d07d765b45034287d20869143ebe0784a0f8ba317)
(k 8 15 0xdc020e2024b1b9358e062b590dfe0ea8c4b54dda6855b8047ac307fb01ef5288907d47a12b90130207054451f511e834046f2a0ed8702510a501c08dcc23615184b65496fa2f70ac16be904349a698243e656aa28a2552b88a573584a8c040d9aaa203136608aa65503e06071084a8c6f02b9003c348ae504668b16a8c340f049f5460289430a2029b2695c0e06afae546c717))))))
(br 98
(br 106
(br 174
(k 8 16 0x4eb3b0486214495c811b87d41f52890d265abb65834ae025bad9942f52893e4960d6398e0d40aa7841c5b8706e6719052672d014389f533a9432314040fd6f19c1da6870d11c0e21098ce2137812bc88e4cb4893ace8d15ff8208cda57094a8a8fe674984d968612cda93953b0869d8114cc1e10d2b805970c03ec3b1fa8d85103c47f695790bd42883ec6e7fe15db2c1b81328a265144cada37531f044a2b7149a6b70d17)
(br 93
(k 6 13 0xbf10d18b7434ae93659e59255152297969ad80237530d87c242981360e1a474cda1ab92b)
(br 183
(k 6 18 0x14de2b0ac2c62b91655a1723dc3404859bc392041e13c9e33f96c05219bd4c5a91674985c3463a6048142e53712b816108287c1281b7)
(k 8 13 0x275861dc2c8f900b3a4c5487fca49317458e325bc86cdc5c828c4290b415c661a98080a430d034629e61aa4a69300312a99d218a43ee2becb66d298386c3e6d1b78d0a618254c0456148b431238883e2396188e258448e9e0509158585554ba41f74f37a4db41607e848a914ae444ac2f8a141eadc94e95553c693070dd3ed05615c14560e0290868c59e10e248e170294c52553b859a6c333d4c764f2383e4ce039095c620a17f855154ed4486670b4f2cf2886ca62404cf00ba5052a87fe2b14c179e1f71020bcf713791))))
(br 110
(k 7 13 0xc20c4b60ba20af460f338a6b42d648beacfa20f394a5b4c217d5cae30fd74c34e103b8744848fa442c04c1e290f8a8af31685529250fb8dcb2e0644caa430241405d10120a1f6289c7276170f8e9829168a83d329499d5c2d0f8e78080c879c6da4f90819fe15882f3c521f37)
(br 115
(k 8 16 0x7ca5caa1b51a7cca0310322ed3080c1d1099477ef150c2b70486c06911d32e08063913c765c0405194063c80db412610106864470c8e9b86569acc654f0b0ec64ed052843609530beeab267b03f52449c3261891d03a361334cf3db462a836f217ff95c236e5894a60601b2808061280c760fa328d94441d2053b461d87644ca3694c32066e3e0ca0447d824141c4620a1950994dc051107c97c048687c01a383d3e610140908793281f2a9010684502720c85d723a02c49490e050c93c1b8293c1900817b714be28c041a0c834dce42781c3eea03dc429078481c346248864dd9e011d06e0a4f3d874050121d1)
(br 108
(br 174
(k 7 15 0x6084d026f0d31d94c2e1c4e0ff83c32811f1bd92255dc6d86433d86227db3b14ea0d04e998a295283e6b76f11e3e722a8f6ef860e43e68f82b752b6ba4620f998a1d33894a7a602e3c4e0f987d4b7057a4620f07cdbc273d09ce65c74a4f4ce20a8fb581f5570102643971195d866b4384683ecec52571f11)
(k 8 17 0x1f110461f112bc0807ea5c7ab1530de995853d30fe424535f2447c640f88a780f9f062463e912782839119862a13a3474527bd10bea2911314ae21155ec12c24b63b3d2f88446571d0f886a24970d8220e8ee1cae270c8460a1f10640acf2934cc204918fa442c129cb0c0f6712252951387cceae1c9ad86674b89f1148448e677967a98ae4694ca52b97d4427967f685f5618bec4faa7cf21307c43a936190c94246e9ac3e60acc264310d821503ed2e910f054a74d3ea007cce96486950f88c4ee29cb9ac67c1d32fa87109fb4f46d1481f64a14c8bcc49da2bd48e216d13f2627530829891c4521f5097d437a6768873c0d570501))
(br 90
(k 0 0 0x0)
(br 109
(k 8 16 0x194da610d0c8e14b88c3fe518ba84360c9ba7c2532a25422b027f0bb39947f0b9296d3fa6372e49f6d7985111a665810fd54a23ec1f34fa941b81cae0a4f816707894047f0db3c0607fc3a175092825a1018a807c87fcde67d0875e430abc8850ad86de4326e5250a7c6e0e8044e194381809210a802ae0081ff07f95d9c672fb82b3c7189401bdbf83c34020513aa90e36b3d1e0a611c90e19088e40c1101890f889181128a41e7f0881f3409fcda2514819221c81c484e8d9b6044088a7522fe25a31f)
(k 7 13 0x613693b0c8e810c82c07d1a2404fe224658a570f8832ba81c02612bd1e887f03e402b9c15483d0206edea6098dc0fb2b818c86ebb5083c812b8ae216f53d14494867e891c6e1b81d481b464f17)))))))
(br 182
(br 166
(br 125
(k 6 11 0x6e0f88581c7c5fe8ee14d2bb298ab3b3a8d8341f33b3b44e28123b4dec362059c2ad27087caac93b0c308d58a84d2e1b0f5b)
(br 167
(k 6 12 0x1f09a042a113a834ecd551395a40f9acdb6510f99a4a7a60fa80fcd35bdb4166a8766d1149944d20f2e408d5428aaed16520f881f55712651a907a7dc6156947)
(k 8 19 0x358d672690ae8836154ab0c444ff6a80f9beb15866d6a81d1c3591d02b6205ac9a972396b0daa07854b6855db480887b143e5ad5510da98150a43d6c36a6974983c2a5b0f81f470ffc6cd5a13589e211d1d259930ffd3e865a2843c1f90d84a55328fa881f89bc42365b0f9d88e13898deee43054d29f161656e160f7243e69a122fdcd2a915ea290a52ac907556a61e14f282a9d268c45f90bcc2fbab09a749b2e1d1b1ae84b50abb0279707c4d6570392b8d0a3485aee2c6c91ef564d1f0af167b1d9a457a85b821eb71217)))
(br 159
(k 6 11 0x5a22d9239b2d51c96c5a695f468ed16be536ab4858b68b0d03ce5861dec84845be87c2c5b1205)
(k 8 16 0x224d0483ea2d01b64271c85c3d1c9d74417c8ecbe23723706f2d34ba8691687c516289aa16226f8905076231127cb2ae118284eb481fa8b3794744579a2cbe237210c3eda158f423619f47a573b28888d21309030244600db4b60558cb86d1f2d9eda2512f9a517466b378101ea171d8075db49a6be03075282dd20902844a51ee0307c42285048ddc605519d8519d9474cbe2e9605fb14d581d0a1e0bea1e5762a14d603e8ce3a2f63b0897d6cab699a6de2b7a46bb75490c24460b8961703d4b7a236c3e2375d87d198ad30390c520b1600c8d1609028451e1080b165f044124e8f6f09ca507c4867f2db597c031d392d0d)))
(br 189
(br 106
(br 77
(k 7 14 0x8b1fd169dc922c0f9552faa624028154b24c71f992e1213db81821052faa4cb2593d6f1322058047f4b81b5522897d2e44544807540147a5cfe06a5458892ffc89487d9127a2d446748944e66584f6e1f99440d5a058dd220f5db54b74383c0c0ae327d48b82107e8224d1882c8a560212b0d05e193c3e97090346e024387d2e061765)
(k 8 17 0x7c8e416550486f72045bcb25b75fd56cb4ba7472897087f43ea91b0dee892f80c1f26185a1bab01aab38af15ca2d66370340de9834057209c5d58120fab0d72460688a131b9458e2d06a04142880b2cef1322009640ec325897b6c70966e09810681b4916172fb8d227084c36c771e59161f4b5481ff559300fb3fae4a3ba4b549522e8b2044b2f9e5440322520f2abc909ad8bf76c77187c0945aa50a73e165))
(br 113
(k 7 17 0x1be8b18a240efa27e46d7609b05aa750181b936094404c17d07c4a4ca069fcca30434b30299d2f022780c1356557515fa1a051ee04ca02118141a1f10141afeb6c73240a23068130db04624d4506a0512fa2b6acc95322794c9790427bc91d2453a27891d5604a4c746236025a099ed7219408130103ae4f68b489477401fa0b920c899ee7c056086d2cca52e30f)
(br 110
(k 7 13 0x7c44511038dd0e1344462b90681c1fa0b07d2eca9b0083a1f11461c342d2d88eca1f450ee8a970b1b84509b0c3a1e1f1f4948c245dcbb741f104d6c111c945149687344ce012d8264b48a6d7607c76c461e1a0db561a4b4776d1428350e451b88c210f882c6eb92dd589405cb83e237a501fe2563b984a421e0fa888a520a01e093e8a4065d620b4d80a1d358e43e28789)
(br 100
(k 6 19 0x103928f0bb04a4ce40814a49e272ac7446c161e4a4c261ea12d1ba8d0a709424a0e827a89c74e61940b0c3c0c00875a21f46f61b)
(br 108
(br 166
(k 7 12 0x11cf2054ba4d4219e5d864ba9a8634f21e0925ad3991209970251c090251c623d44d0949ac2903e5c7c0794944019b24f1058243ca32e13fa1fbec89e20b47358d85f7099dc22b553c260d0911e6d4bbb91cd6270681b4474470a4143aad17)
(k 8 20 0x27b44d60f883f0e51148be7f0481e3a1b1487d1e320f4656e7d6093c52b2043cb3e5974a843a3a9391cea593d11a44591d108786f1170283a09139ccd6d54d0d8c453118fa2a2409c25a6553799343e1f43e23094f11f2328902422cf050b03a8c915023e1230c3d6e291c94444d5358a43c8889c125f64a2a25f40c2fa83e21d03e22b4988a533e8442abd8243e31a4991e1fc9e40b824507c5fc234989c423a1e03e2961d2fb1c5cd11f40f90299d6522930b9263a09290d))
(k 7 19 0x688c9f48a4f00822c712d6e520a068040aa300f982c6e8d26253e8dc7c4883d4d1a250185c25050e93e10b542f54502a051c2e17a9fdbe0312a940efa1d06af902054b0743fe0a04221b251b8fa24a5450a0c93d0a21e8c9e3ec71a22fe406325540a58048a01f64b3f85c3281031f297b))))))
(br 91
(br 196
(br 166
(k 8 19 0x74b9a46e03a380f323a4d2e370ac6b6502694ab3d2655d691cf20a99e5cb4151f5300f8a389c6e3a838ea0767a50b415d3164ea3703d2b48071b89f68e420a2ac15250f83ff4993e5c771d5096a1413148456c5b16a0c49941704e77c90e8448e931dc2e1d4999c7a51972d2041a290ef925a130b9ec6eb60fb2d040c027be1fdc59442a3e694294c7a0d1941532b485c1ffa05a2f637e2d1203135ba3)
(br 159
(k 6 9 0x4111029a4242e3b088761134829edd477108ee8f2cd644612089447a4716c480911a0844142c089057c6920a2c2446050d)
(k 8 17 0x425aa3348dc28cb8a58233a087641691088ee4061a2f61d5281422addf1c86eb27b07c43a7601e6517b1501f62e964887572c32f9a2f61708ad80fd025bc0a2105c1f1112b5be460881846d334c0e3cb427608843f97c0d4ab732e184e2308ddee4379100c462117410467f720ac43f30bc53617fe481faa909344236f8882e8c2310828de2c34050519711750b74609c256475146d2464705159b8b27d148148237108684bbe8dc3737b1d1d4a16904441e62105f34bb1cecc334a4c425a03a0918ce2903876513705038109c2098dc84e4707d43e070b89)))
(br 176
(k 0 0 0x0)
(br 210
(br 166
(br 124
(k 5 11 0x11c3fda98132542b8c0f8add4a0f3479d96c3a36120746c5b121f)
(k 8 19 0x14e5c29cb8365547e550968055c9ca07dd25058362d9285089ab4284e2dc22d5b07d0a825c87c36378d21fe9bddd4a09d481aa61f090587a1694426ad0922c8251568382e241d43e6716d28a64f1429d44f4a133bacda534de454482820ec8440e0d0fbb89d1e6f031903447858941f30bfc06d92707c250f94c8b5a27834741fa30925d162fc6846ecb93c1282850bed46626f87c820d42838ffc41619a5b65b02cd2058d9050a168956c07cc1a771c93416272d20a340f246da68441a81679d45b0ab499c141223d26b4a37243f7479cb2ea10e9686c2bf43a5a6514a8a980d30c4e2ca66922d468c1e604e392685b649142a0426650701c35047a25e3))
(br 164
(k 7 13 0xfaf61d48844aafa050743e269519d80328a8ded8607152145d2c14cac3b8e6f80605088bff2417f8fdc0fe8a6df0959846b30bad02e3cb4c92a874852fb49ec061147ad811a8c3216d102d5c584d958880fd070be0e23050452b59814449e162578cbe852daacfe55c58498ec90341)
(br 162
(k 7 18 0x2ad5a37d87eac918893590b8c53ebe07e87fe0b6f80dec2a688240fd6487ea3a1bdcc92b58cfa9993425ae30aa311be65d92530fd46c14356675f4880c0a1d2d5185c763e3243a13a05824f119dda2056901d587c2e7b5b16c5b51858c43e9b02c5891075a4f6b6e315c28b24f1c87c2e8b41)
(k 8 17 0x410f9894c4459c48ac2e410f9163b110f6563b45ac89ad11587d8e0e3215a8e04408a74422236380741689a4c4a61583e69a0a68846b91d96c445f0a87c731cb0c15a688c745f1f2d428529f27d22b9530540e5b40afb485c5ce887c869707c4a2396f537b1dcec643b3d85d3c339683e67189da14b94893da415d4055f4b62d83ee224789304b10e8f40f38f0f4228e23090ab0bc506cc0799388d460f9356e411188b3c3fb8ac0ea32387c42309051c852888e48f120e4469a299447622892b08f5987e944e9a2305190b0dea8f17c969b05a3c0f9db843e215a55c2825101f744b7ec5fd28888ef16a19dc272309191c9f42908246120ac8d2e22058103))))
(br 166
(k 7 14 0x12393eb0c3a04c48ee4089c143ee7d1da044d18d5b7b0c134a30d547607c52ec103c492ec109225729705251a431d14089e9423d9b048414fa1d05a29052c80e4e4f8961c884b969458312079b8c2e7a60a5586ca4287c6ed0b3c3e16530f7567309ad86e8c2fa9bc0e3b81a0ed910a3cde3ff20447214b8822d1d9ca8c810a56cdb2d6905c74fa0f303)
(k 8 14 0x1a5d457a20f888c06097768a6cfa4d8888cb22c88c42de30c44de4dd288c246f053041f108c827202504fb3604839bc0c3410844460fd09aa50b891a4153c090ec522234829ec2b3ca2c0fd2081412210d0440a070204814c127916a31db28768b3d0ed464602c7ce6067b3948801939bc3e277518450228c1e61242304829aa307a03169387c5023288c2405d169344593d2788d22031d45)))))
(br 113
(k 0 0 0x0)
(br 162
(k 0 0 0x0)
(br 84
(br 163
(k 0 0 0x0)
(br 196
(k 8 17 0x2c83b1145a78ac60842bea28503ea764bc588c144b8861763a3ca30f9d83ea30e1da78885208c44522a87c4ec27e0a1d2e2d51053dba8c73b168bf562829ec3988413110294b2e040c00df41f107f54676345eca47d018b9a20261556a33b5b2f85f2ad68b617cb7c0fdc901a3d8e108441e885642f8215292d042e95b9bd1e290913964d302a14fa4651cdc58691244ad8525c8738935c2ab473550ead8420703e21d89508f99406762995544c150b3ce6a6312392e068902948a22a87fd86a1150b68f034b945a23a00a5267c127a043ac328a19682647139dc4233a1442cb05170cf2e11c422a97038ce1f1058b01)
(k 8 16 0x493e4f87ced8e61a7cb4441487c44b30217c40fc3b3c527610a88281c7b4f2042e368d6384cca038f9db54a25322c0ba20b945f6e40702efa0f88c382229628283e7b81030d12902e527f61a445507f5227f853b0ec2ea2962ac55853b68ad85f04b74090885cac176481a3df45b2c8742e1f10a42e1d63e89690a428481557161a01f6b36894b0c038d83ab909cf8ad2913c7572b6018f9d9a214874aa3ea929a881e937255a47a39a23a97291f4e6575087586511503ff0ec783ba55343e61ff89e392d155a5c6cb47b0272e0f8b440a520e91f2ecf1f17276514eb0c54cb1611e20fb0a4a20ac31701)))
(br 110
(k 7 12 0x1686ede0b086fa411487d561454822910594861d0d1881a6e120447d421347d3a3107c5a30e8106d18370383e296153585a0b20cb90a170aa4c1a5150d19da69868a462fe03834529fb905)
(br 108
(k 8 18 0x30c7a510bc3a3c0fd11608bf74f13fc0ba465d928f2893c140f887c4207d3c3e21f1cd98856e1ebb89e1f110916442112b03e2113ec485c4e03ece7313a25da820f8828a42c211485c2b31dd51f4a2c82e221dd308644553c852be7a1a18e3e9701f5618f9442e222110d661c1114828fa298103152339dd3ea65161a183b6b14c1155084f2674981cbab47c1f29b0c55921705f31cb241e7421d01)
(k 8 16 0x5081a10bd9494605278ba24d509f123137a041a372a80df489293b4b03f203f7edd30154a9d55a4455ef80d18130158a1c12114d936247500a040ceca6551f0740d0194af827be58cacb63f187d2e67a6c0ef217179c292c2e433285e7c6558f80c2c5676aa526ab05109869154aac0ca989649dc2dfcbe38ead4a071589abe409fd92063fb15552652f85cab4897c06fe1a0a29e498287c2d368113d86a50acc7d356d586843c30fa3ca26e04c9e95c108884a2816180982258f9020264e1b1ca2065c84fc167655341))))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_b : ClosedState 279 (0x21400500000000000000000000000000000000, 0x58040a08000000000000000000000000000000) :=
  (br 119
(br 117
(br 151
(k 7 16 0xc10c89cea4f35a1c0953dd4f283054d46e215b5d86faa9f6382ad505f93a8dc652a06ac8d4420cc19f8ea61038dc428333075190694a99583583b785c2a423540808ad0e07e81787308c71543add8a6a590d0b6428a348423563b785e0d2461a0cc333a0cfc3c8641b15248141984cc8317a3)
(br 101
(k 6 11 0x66a63f2481c05bcdec56a8dc04622b1be0d0215350833f1987e66e0cc050615e2666e0b530dd06c720cfc5d84cdccc0c690393506338919)
(k 8 19 0x39a281c0610caa233ad180cb2490d37e043256839d59e4347939a16068c32b60d4ea232c80c341381c085653018c95226661e4cc794f8cd4c4332aec5e191a8cc2b121702a6a0fca4a040987ee3732dd4726a1c8849c8a81a30691bbb86606452bc5de3922908dce681a3165020fca480e5bf0432fe1fb84ce7124f5b1d80690a068c815524a249e7e1e2494ca3272a8ea5306e6606a11927b380b1cbb5585c06e0702c30f0266f0f48b14d49e0068fcd966523058043c5e1703c68c9c3708e2425030b8cad8651d96cdc0203147762a6549e1e850d449244fc9244a0c89c9f0afe09d54320d4326e0185813f6390a14c0c8cc33881e271a866042617373383)))
(br 105
(br 121
(k 8 16 0x41511c89f6f752c8b2619b4123700965bc34411f8ab86010a47e399f0bc18b3021570cb2b90ffab71bb6c1b66c6edeb2170d268488bdc9a71590ba28516b228dc2e590109f6011b8fc2f064e095a68a835ba2445449124503964049a531b8d81b8e07f4b205cac6b892cadd03225f114a6432f85f607f80694122c992590d4082402894181a0a8c9292a31713824b28ab72dc379f2cc0946020ddca25067e05436bb0be565122280ae88825254910b42835740e2ab909b72831c8d92a023f106771fc497c1a06a05642e8227c83734fb89f60a82d22b217454f)
(br 101
(br 163
(k 7 16 0x13a6f08841112681f30fccba6e562fca84a0b0383425953889a3712c1808132197d045f5b17dca791b06c9466bb2ec367f720dd4dca3764af8d99c2f52184d3a0d998be9d3f2d80f10d97d12378dd8b673098142fb5d94c664b3e0380c8f2dd343ff0382806569d42b0303a691a1edc8cd5a07015885f95199b81b93402cf34983c44a05836fc3)
(k 8 14 0x4a3f0186e131f86999341504dc85d0bad3220fcb782c13078603c0a2414d1baa253c8d89ff4999912035f2ea8912268042626c8db83f048dc353e8927c75b9011765d00a75222f8b9c1b78371d4049ac91b2086e795f2ea8837b8dc351228808a9a802006cc6a4a8ccbebb1146e059f5ca0c1f7026a8dcba312ec825ca989b590081c6a7103029760674728dca68d005e46c2f93267cda15732985ea7946afa74825d5111))
(br 106
(br 75
(k 7 15 0x68446e830ee1140838dd54161cc44695c9cd6f0207622f21ae98fc341baaa295964da0703f456451b868d24d0986f1c5f71991b4a36794e84c2a03c9a887e07d5762e0da8888223781066a2131faecb607d44503060a0ec046e66b7529ac56e9271a8433b2996e6a22cf04c36a209e38735b888d604811a8460c0cef02215734aa34d4009340636155189)
(k 8 17 0x71c98150b1bc29721708944a6360244586152554502be20472190109e0e1527a05640e1a3793c0462457703f2311c93e0ca907f4010ee34a627814d888531b0a98686409ba0c8d8c49ea23761afd2f6a240b00f025102b0a435d87f404114240fd02a24aab6bb21a7902c7c30444900c0996a37224aec5f542daf924861b40ee91128835065d94cc90d219445f202c719810bb83713aedbce23213acba4bb2b3b46b06090d09caa17bc0e183321f19c63620c661b765f170317d120889c3ffaec5f20238c1fd9541a789de3276ecbe1bb938d2401a549e325b93c732197cb67942a54340bd576e626aa49c302f3e304e5f1b8fd42f31b5d8be850bf2c3bb0d173f))
(br 86
(k 8 18 0x24ea6103fc0a893caec5b4563b546e1b9141e94d761b2b02a8e046a899120475448143676535d8cd3c2a31caae34692655462e0a8dc4a451292aaa4422d61507e426451bad8911888f99556b9892058112b6e19348144f545d89c441f90aa4d8622c88d8ba89248dcfc2e0b8da6e15a302a49790b9767e660201604263503f276a30ed941b8c8081b824358ede63a6e1873329240a224d638b86f0d1886c721102b1c2e894f83)
(k 8 17 0x1b7792a34aa347643249aa26bab94f8393aa7f24178bca446c2e6e947765d128256e9daed86911b3f1ca531c9e41e23f00eea111b2484ccc2561ae4391c4fc010d270353d3e910b814920680f1c23f49e17c97406913b0cc5c174911224b6bb0699607c844275b67aeee4661b02c6e030cc05125b9115406b79a81a4d05939c401805bc0156b8934670c61e78353c9b6d92586090c81b5d955346772019f5383)))))
(br 120
(br 151
(k 7 13 0x23cc058e052289c2e59438057482bb2d8fc86591458e871e8bc88ab1f9fc050e450d441010ca885d012283fe52c7150172890a29640e135740e02ca59017f2d81c7e9b49528034a052c9e4427e26cdcaa0158ae85210af924aa0517671644d90b3956456e134b629455c805944469106771c89c84223f0cae98e110841ee411454f)
(br 101
(k 7 14 0x20c1582deb71663b5b82a8a048451650a22d8f576076f1c8085f9041515d80c182ab6245cb78fc57d85e26a06c4a3fb95da246e0a45151720510576fea2ef028ba0521a501cfc046e0849a028a26cd85d01fb223521099729302309360c9b014856249171104f105dca0cba0ff6c34a87b729a04d88278dcb0dbcb9db1504d0681110726f0380a5537121719)
(br 106
(br 100
(k 6 10 0x1179a1c164501216370383bc55b92406b40913e0d0e72260e44c55099d87e17ca488886c307cc064327114650e261144c44055caec8ab14f81)
(k 8 16 0x10ac344822674285f2912780a26863f0b8152e445fc09e341a480127f7255acb63a0413d7c445ff498175f0aa88fc4f450093d26c3ad27f46f17f10692cf27e3926677965858fec33a18cb4f00ae44c09884e2a23963c9867437924c2637408fcf2012b5021127ddb241c5e60882302b10ca0c130be5221941a24221604e05065f2458e566185818220956884112cb1d5a9a81b910d1215089121508ab42c0417c8659eb498592a43015da7a9844a056524f2bb06f765d658b82fa81456e1844024f5d24dfc4c0141a4b2c08a4a45962e790b05d96bb3c87cc42924f216cbb1e1))
(k 8 15 0x1393c2226655d5d98692186b93b1b3497c552eb2aec47db0d72033f2e422927080ff01814920fa88aa4322e186197f2ad4a7f11099d90c0bcd422fb01822031b6f81cfc2e6d09a225089ae80a1d9c44ad924ce3f1290cca1a47e491a83cc5d248feb40a2609974e4090290c93020a8fdfcb10d96c4da0524aa03a94ad221f8ac329b8907e560a0cada096e864047e0b7f3b15a3f012780205308dc56260993c0302ba220aa26890449e891b22594ec9208ade53109d994e25350938644c2207d88b02ba0dc2d622b3f8385))))
(br 93
(br 101
(k 6 15 0x42a37205d61b03fa2e77d761e9da9448ffa0129a346c1a15034dc8aa20547e02835d12a428d5c8b8884382690241a4d228660d0bdc6a533cc1804835dd1)
(br 151
(k 7 18 0x835b3392433873c9646e270a868923921c9239a92e5e444048468cfe273c925150619ae5062da49080410d158212014f3f2985543adcb2b61524805a40dc353e068049ea666695102f32145c3502124444e39454180437b914d91f80a0c84014d15f65b0bb041e4d0e4d63531655cc66834f5d)
(br 161
(k 7 15 0xfee41a42370b9743caa0303db24788e42e9e06e010f3f0b9a89b1becb0f4289835218163ae8ed3c8c4264f0f4e9f810c886d74aa7606f1c9e2e4e4484f1383ec6c6a819f068a379699384d724f3f0dd6c0603cb6df2793ae8eb3987ebb33a4ca96c39af92473a31b17298881a9b9fc7913f2934f5301998ed561751)
(k 8 17 0xa528839db3a824a5249a472460e49d646a1a2e9259e590fe54561f99a846b029f04c7e5b50a7d14812f8bbdf4fa48860d4393c8a91449d84f0d9d925743f228349e2e0d43a040d375c942b9279d99b7d3e455d84f27ba7d76244aa891cd68274543a268d73be7e28c72b944d58dd6c4d122e6c7591640d871c80f3454f51ae8a910a2a1ca37333ae45d4f170f11124175d8ec1a5500e22927e536484913398442a0d5d0d492110aa84a66628817212c9a93c4e07146260e784a6a2ab09e64f2e8ccfc4f508be089e6cae85cfe51451d8ea35039b8bad21e078ecd2c970934aa530b974450d607793f2e85c443f18ae6ba174f6701))))
(br 102
(br 159
(k 8 19 0x32c3438b68d19a14362a0981f239e186d0ed22344f503c5053e8519b950c4308c8372854a8cc721e06c18ad012340a9980ba8d446138edde3507ddd62206c18133b0a86c86c35db3808670d3a8e422311ae8972234a879568119c372a7102c6a117f06ee5040d830906f3d1011071a86a0a0c1faaa01ceba202f575129fc620bad0fddf43fe86ff0b4113e1b7309894220fc9fe15066886ccd7c1863b17dbf8330d8bed76ce1d87808af3059159e075c8c505060a1be4691a4d67a1b0120a0c9f1e8d49fb92d8211abac331e479e9ac2c0e22419ac6a7207ec4808d686a0c37b837061606826710b0db643fb1c81b0633015d)
(br 153
(k 7 14 0x20c18f4148c9acfa0e7581e342a49131a9e4120d85e609208d44642bcbe99ead048e60c421617f8b20604dbc0f93bc569eb7909640f19c920f6f390584f9e8481f307018c88277038f4726a0c81969518cca1c1039aecc142098ab410f785a7c7a0700ede216b1101)
(br 99
(k 8 15 0x2482c71869747f65b0da845c849752aa11752424f58642f0a22029144e3106c1e5567828641e4550b39a5bc5d4a8d47a4250a442e55111fd724549d130cba214be252ee1916ec85a12b6e4a42c85c444e2e924865f3fa84a1134289434850b9644e13455cbe88a05c094ab39f50b525538c3f5490d0252a3fa488848bfa16a417daf94a088f1e86de455248478d4954335d1568c92250d1d44a555d9241ca324ad82ea8cfa4f103ba8db78092e8d8fa1a0b0380e2e5b1bc6a1703a48882203688b6070502d42332843c0f67a3284940792a48a1128682c36d95d2101)
(br 87
(k 8 18 0x6f1547d3484938e4008dc4e1a81189a8560919a8c20a4b144e07f9a4dc1407fcce550793c1816032e4660203e46f691a8481706321bc386e5b8480fa32e924046e489040c56de45c10e61ca0808c5366a81035b20d9da0ffd146f4669015c88a824e19c7691209a49e0d0e42569bc390d0c8959f452d81603189660286848b61b3722a0807ef63be2b2d9b9361a34c34360550dc80e0c0deb70705d682542370d244a3274501a4e49837d2308b460528ce4eb210bf3ea1036148a7f4937cba1b03276eb4e80e927f85671141995028ccfe524086e0e5b6772745114368cfefa4110a37a1209f60c1892504eb720c40f6e191247ee2e8e40a03450111)
(br 171
(br 69
(k 7 15 0x723510645cc6dc199e745c9fdcca1b76dbe80a2ca5506b9df2ac0342eb03e5da27a909ccb77d4188e44293ae0ceb671c87fc3c05552e40f511a1e9d675196d0c08cdc37459f01ff2dbca541cfe012de3945438c406159bacae40205f2b6829220ce61e0d805f4ce49085460ff926540f0c9761907956dd2a494117)
(k 7 13 0xb883508790ce217a32e8eb2c8ba5f57d2560dbc4aa84a4735d81faba5d81ea432ac3e8c8400c2956730f6884286f255146d62921c8a410ba4974831395465069f3736cb23b8720ae4022a96401eb0297306192f8b78733b03cb2874de88824e091651e0103f5807f815d60f5f248ec5c84a110a733b5d9d61b3987d19640ffa85be9f490c80a5587905d649557967))
(k 7 14 0x2ac5617cf2490d1ca0807d4974b2749392435f437018c40b061247ba3a241349653e2b7588c3b0480c1aeb8307880905c9e61a418ac123d50d5974335ca0c125d730f20c729507306a15f2e938e641429fcead18700602836886a07e8948b6149b852171ee885269835f1d83583688830f1d9a4a57407a04048183a39121))))))
(br 106
(br 174
(k 7 13 0x532d83408944143f96c8a41c0d5d6e9210d22c89121788cc0e11462165b03888e96983fade214786808451981576220cf84421a512f8b88f6da541e6373581c09330cc031ede03ccd68f211586b2c9a23c3)
(br 183
(k 6 11 0x43858dc924502798485d9d2326171abaf1409758d484370397c16097d05d243424c142c7d2486b64338e065d617671a88a097d00a2eb94911)
(br 75
(k 7 15 0x2e94e4c6a7f2f83793c3289dedd0e078ba4b2fa731559dbc074f02e0f93339cd6e35758ac843428adcba0a5201c421a4d05e38fa05d9d1a295d1656ea63794d7c0a552d8882949a22512fa781452161a94582025b89)
(k 8 16 0xe303c994c935f01607052294816b1005c20e1dd1e050b1b9178c443840ece5d3e85e396c5b2989e7d0149222161581c348a1342ca65b0681c058629835ba5b0383cceb23103f40e8924c144e1ff0cdc6cb2996ee4932daf80f9268c53c0b10e1d2f68a65288434be5b1141a3103a78dc068c437eb159dd67d2ddc914530696c0495370fe87588b380f730987f6ed293e8265313404b712550ff95a8707ea37d2b4c671b695a61fd07fc349f8623414aa5f17ab))))
(br 100
(k 6 12 0x21434e6133c832734481ad269210ca4c9e5d17659e43a85c92d2e12e88a37138501124a30f4885cf2221142e1b755f30c240a038856fed0d6917c6e051a435749211d1)
(br 98
(k 6 10 0x122a10950a0239aa4458ed1285421b39888bf7018f4043c549559c365fd103fe6785171cc3537884050f134607fe4c07c84207ca9e8a8837d81e2a10386ae512508c8896f1fc0642a90129)
(k 8 16 0x1a050c837a21b4564286ae49efa1906f445c4a13d56fa13df51a2b0cb446d441b5d9482651508265185cb2c73ac2e890cb39cc921e221e88d0a37964440ffa9aef25762e9348af8a74285128683588824466e8545134b20342c487551639348a14c2c8a8510a5f5de489436b40d954f7d0324f250dac447cb2d4d0a6d9645f508beca14297e444a1a2ee15146f108e6519137d104c1b65a142c4fa8dceaad4280c342986f244d85e1051c9178ab4c20287cd0a028983494040d1ba54530d5a21902e48432a89590be250d0ce18368509a4501837250a4a5301295d)))))))))
(br 127
(br 98
(br 115
(br 101
(k 6 14 0xbe3c8943649808a679a118ade07cdc8257f1f0e8a92412b781ea072fab948f31fde45f101588dc12818fbd8021f65)
(br 106
(k 6 12 0x1f3fb84365500607911b879a568922030127834550e131d00eb90b0dc480caa2d00d4c046ed103f45610874c6530d65)
(br 151
(k 6 15 0x52b78e5222e9948407a974be3eea0f98da6eb903b18f6a550c384f50e9ec0fd32a782456298746e7b1913cf20a995221e950d01f22124addb6a305)
(k 8 15 0xad529dda601d953c2c5319518140fca85227303f2929d1220329e5806490fc8f24f1d7b06b12533781cf312772381f3267b4691293730ff22ea79e474543ce58e6891514e75940ce21fa894c250ae9421b5301ea915502ac639c88d3018581cf253eda318caa298b40c03c480c95ec4f01d6e618903f19103d68c30c48849eba763080fa62e928f23fa87ea079101ca66d129d40c740ec486d04d1c1235cf699e68c4a073845a531281b28f8083508f9e033abd994040a5f06a6f3ae780c23a973c47032fb18a5631ac381f8b2c162a550524c16323e0d37))))
(br 125
(k 6 15 0x2fa9f92c26030d1887c470195cc6598fa140d3f5283f24933b2c3a1e855b29808943f13e66f0a86a243e217d50e0789e4790104d8c0fcab84a7fa21fc2a3e0d2d89496765f)
(br 117
(k 8 16 0x6f00fd158fcd4613ab4c8d5417aaec0c0b4d43cfe1faa980fba80c0e0b5503f50d0590d4c651219dbc162d92c2712534f0fc30b3a14ec1e156d1e90dca670f5e59ecb5301aaa0f9d91a67648784729488341ecb03ed6c2d13dc2d07e43c3f523a98180f07ab2cb20524a535507b2dbc65b7a383f292016253910a4a0b7f3b078432498de45f532ad94c8d2181f92a9846a3e1dc3e49391a9bc3c4a912d1241f12d87596151289c480a1c0793e453cf528ac0c87c426cb17d5c606850f83edd3f370346e430dcac65874046f0d438266f17c40e296349d1)
(k 7 14 0x29449632b8649e14852490793c3e2910b5086184994a4535085fe4f0f886852062740d27b985f7720d4e81ada5767224ba55368e85a522a490341e5523ab43e438b40f0d0d84b2b45042e5c87f55c8487427bb281a0789540f98250f9a154b227f19d129e2a0596a843a1f12e43a170bd40f5293b))))
(br 91
(br 117
(br 159
(k 5 13 0xbf2890a9ea542c6b12150ea146f33ad809f57669016015518a5cfda217)
(br 166
(k 8 17 0xab7f224740e018b8e4355c964ce4ea34ceea390ffeacd21d338e52b5617dbf9a21f9098fe8d4a84ccecb463c867214e91c3a95ab2543f20e894de8f469484c0c7f0a4ff920abcb2d241bc723d27e83f2fe13895b06fd61d69240ffdbd22308e4175b12550186f59971248924aa8a4868d350dae22aa54a24303472d07f60e43f2ea15495cc6889c750a550d075ba65290168e912d3f)
(k 8 19 0xfc92158fca26e02cb2648196aec7e2fcc6f05d6c5a2b1f964d437adc06b62b1d416df01a84fc0b2d230f8827e9976d3a23aba32485f5030da069619eac5f5bb42a84233783ae27e6e124f27f0ead8fc5a2b1a6eb0e59d10d5c89b2c89caa10d2459b99669442399ca387c50e7711855119687c119687dc5f40fdc61d4a055244e1fe85a4311d29a51c6f1590e881617d56c3f2a8f8aca26e8a1fe47ecb89)))
(br 113
(k 7 15 0x1c20d09e08e8c3513560bedfd6c2b0de2268064453df132fae86e96c71480544ef86f3cc491cca3289809740a230799bd0e890bf2079a1d9c264984c0f343b2a780202834269e5903402cb86279141a2ac348afa0993c0a649092427f286d740644b42e1d)
(br 100
(k 0 0 0x0)
(br 115
(k 7 17 0xffa264114922b90182d213791c854a273fa4c520f50d4dee61f8808920f9043a27b74508237210d152a8049689c2a2151808a41f451043594055cc3f127d81f2550be821f65055223a9e2083aad1b66b961868c3a509847d7482651241bd795b641ad2d0189)
(k 8 22 0x2a1b4048a5305a7a1c013993c6f278947773150d0371c9600c48a4871480cd114cad2a17138683f1e91c3eba09189525d1f9a91e474885856db9d4b3923d2693c1691c9026b4ee6101f27154a4c168eba01f28e39490de8eaa0224426674989c09058feb40624062b059165c4de6a1f134d520ba45fcaa13230c2715d119fc7e9e1a0d6443e23d9e751faa4ba090b1d4348e9f0e016932a99e20fca38ac0fd0b87c446278131a5514b8a2bea5cb44889e0f8828ac2c06d138cba4925456ca2d0d41)))))
(br 175
(br 115
(k 7 13 0x51922da0f9a25243a0fd4f6771d41ea2a3c86cf6153b9681c046e650ba8f1b91c04ee004c60d730c60f54d9081f21d151c81aca00cca07010c83a960d7b2902c0e2b188dc520d1689e6f8d41)
(br 106
(k 7 12 0x631ba454c0e0b4904672a94881c740f88160763109493c148b58c3696808e44b124fd961a0e83f29e877d00e48ea8b5241a29c73b83e20bbf84ecc2a048d602032d2dc2a521d15c9e721c49eca190a98cee1718c1f129c70d65a2905c1f94f2b8921a877d8d)
(br 108
(k 7 15 0x24092aa470bfc041af665028842a239ed8ca44f0ded60798646f4701188de2b1092512f601e6938e150f8818855acde4730a3db40c16c61652452273985c150798de156b01f336855bc120b47011589607c426634883d43f8ad544e156f05452b21a0f9fc7e238b80289154f03ef64f877d)
(k 8 15 0x47171eb190d0e1d27804520d124527e15976532aa1434e6290041a4a2a09d8c1287268649e1942a21292847a261fa8fc044f4383d192bacc9e1f1008470cb19944252c717d509a4f28c3e2960121c7d6337c0c9e191f09e05fe2f50d0f88191f3707a16d9039d4495186809f94c191d546490a8860e85c26713d1c9d41a49850104713033782a1a19278ef3d598e624921f15b1543f34a81995aa249f96c042b8dceede0310b181fa2b01e67d1b994f21581e67e5b0d0542b07a062f32c87cdf8a3919297b))))
(br 182
(br 166
(k 8 16 0xad5305bd994a475173e80f98382c920509a0737f0d19d8f85f9053562a92b9465d5510b9d46c1a4287c431491d34e207ab6cdea9108de8f463791d24528f4730b12f6448ec2faab61aa1b6f27b4554259102844994427324f28fa891232a88265c36b78596f0484e0b29c4e9d684e6337b643bc49be95ac07cc62de63472d16c631391db4160d37847289685ac9428a995aba61696c26472447a5b3287cc850b4d5d06cb65105f16f28a44fa2d996ac4311d949e9134d74911be52d22433b789c9e895b7b69)
(k 8 16 0x1207c43e5d1696cd312370a2d534b788c0b00b1f4aaea849cee0f9247c2aba3b8ecfef63680cee5ab934b78f6b907cc0e03477d23d720f98dcfa692d85b34a4a8dec59139681f446f0191d461f16328c6e51c482427d122544d20a69b0cde395c8055758c0fd3dba94c090a91cd2631685be8f627ec2a3b169ec2c3e25b05106da4b66563753d81c0fdd14f09c761728a347f09d74a25b1509c9e3b298a4a237689a408dbc9fa2035b7b124de5d049222a2ea78ca1ca79ec56d3d1344a4423da3cd61f12d0d))
(br 84
(br 196
(k 8 14 0x5c4f11a242e0a631743e7b0d6a28f5182a23ab5bc2ff47a8df41f1632e442631183e24f0b82ba847290b855961697d743e8f7d63288240cb914a84ba65549a295138a1092c88c9e55bfbe9696ca94d93c033aa8c1527ad8b43e214854b207e93c4fa2f62787442a21a0a42a2706ae852154787eead5493c174780d1cb41fe2492132ac28d63e8a42b1e1fb91c492a91eb4b4ad170a4263d56826e5855dd5154470e9fca4170182b123e11c92076f11d6e6f031fc2603895b0cf22651495421b7a396bd83f84f979509563c07a974aa9532e58fb5427a924ca5a075101)
(br 203
(br 121
(k 7 14 0x5a0a87c2d031f91cb47e910a85d240a968483e490aa5e241e968a57405721bd4a0903873957207e84ca69e11952130189da2f6951642b6f1e80c7f232d5da6c37a48ecfc030aae82a535c9fd1e074f0d)
(k 8 15 0x112a2099fc8ea92e83f201c7e5339c49942e497b16712550bb0c925303a2a5d29aa4aa6503a88f808b42fc8ec0150a5cfe1d0fb0c5415b0d1c4207f964bb030383251032aa5b29a84a2de49017b0d5032989e25d0163b29482d39a440707c87554098263a295b1f92c0c6f0a6de1a014905c927f188926f1180c727e072b13e244d0a8c42c869687f1c4b18e3b0f98ac64720707e52522172996cba37924d67a4d0181c0754099dce2b6394492e8c3e21481d72032521d1f9590a37ad8b45292f615d6c0f46c7024452f94a44ba0551d1))
(k 7 15 0xa44f43814320f8804099480406bbaa13c1f14b0087d468700e472ce883a021901ad83a0d0f880c42013d2a87c9ea13f07a65319fd1caa0e4f464a5ed8e32892f63de883d491c8aaf6c70f883d012c8641200684ca313f955ed8e2f89481f92a812fe6f974027f31a393df4b45529a3d461d07fe3e0700c96d53288e7707cd8c1a052951)))
(br 189
(br 70
(k 8 17 0x3a1ac7149548502d2c552963852b9633f81ea912c93c56457d002321f1438bea89d0fe266732948089114994ce022bd102649012787c4d1c70f8473fa3c4e3d7500c12568251c04560fecfe3f148693c5d1f8a43e8afa5a21c323e0c804651f5094823a4808ac1607c050e065a0de2518098d1c4e910c8230f89940e3280b0d550e4f3f7b05d0a1b031ef8986cba85012c83fe175c9ec636529024bab74493c4f228ad1c5280d8cb289278277f358125d27a399c0407fd1c1a2b452d7d6909e892ff8035acb6a80200a980fe84ccafe23ae8f96801068be2ca1fc7d42f6526951)
(k 7 13 0x2c09653b8642d292e4561d069245c914388267650ca4f4107c45c5caa94ea952024b278344c925d0b8a5f54600d2d4a593fa84ca0c93d0e2e1d21c324f37a456c018c954a5ec2789e91654116924527b51))
(k 8 17 0x2aee82871674476c607c4347744b789d640e379c84c0193806dec62e8dec6155254a1f100e1f18905048c6d126c3803f425041f168a7ea8c6018140f12a8f4e6028a97404120da302649890b8a4438701fe590b8053c6e0d7d00c219f5bc37ad954ca07e4b42b1202d10a96f590d0063e6b03f716939d45224512b62d6f0168b18fa1768a7bd86e050382a068e99504029dce607c9e454f6652951)))))))
(br 115
(br 151
(br 117
(k 7 19 0x211514225291f10cb46286454d643330dd061bd626a074186942108785c8631454d95a2c1b9481ca6630faa44a8a353c8f23a433096b1c32a0c1a633743998069b9fc8bdb164b13e64b228ab55240fa2834438dc7d1a2e533c8830f98cdda68733a3)
(br 99
(k 8 17 0xba5f03b198ee9508691c022b1d50e090393c299599434026a1d40ec62d1bc349e01354ba2d0ba1a3700a3d4db45318d222b1d17cfe1b292480263654db0c69b6cf748a6c62b0fea0718ba41414828743e8f6492db46add03b18129eea0e6115d24892c3d23798d4a665010a7ba010d252286403e48407fc8a42a1293b4cb8b0d94da422908e85fb0f9a43a8b48a494a694592402ca1e104a6e607c86e0117ca60f0bb69080f530d9fc122501f008ac0e1bed6fc503e405078041242522798c02ca0f80975038c53c42cf1b86ec6011d33)
(br 93
(k 8 16 0x11e36d5209e536371d61c74521724a2c3e4122c7a46a2ce48b49113a9166e04a2c92530f90a28539b15a7d4a22d72a14904827f92514665623b0908090799ac2621159b8d60c2916a2c2e34cbe0e171ba08f2411b88868d21f45ba4110f1a8de61b5be79038d48b111f2983cd346410106c6641105d2b320c6a1e11550f4cfb906866d975090b8053cb93092d36368949653499e47c588948b16a92f86cf27529a6c1bc39e47e8c524163)
(br 120
(k 6 12 0xd40412374781c450ba942e3783038d5cc172092c86dd2489802d2420129169743517588854a114befa26191106a02375c81d8c2080ae40e354f)
(br 96
(k 8 18 0x2e97c07c8745f2e8753eee622e285d39904145c4fa280a1922c88ea4529a7eac010398494419164c3a42263b5d402330ffd72410ccf28f209843ff5cd48dc12a29e51622be88482379110e94322201ea25552e820e44262e551b4a8873352a57b4f34622a1ce5951aa3cc25f03ae41eaed298d9e5241b86e0f5831b5fd52335c81ca44798048a3705eaea07930b44a1b1146eba07254f3463a0e8cb18413c848be750382475038cc98415d7d4f)
(k 7 11 0x6ae622e285c4707904a6351f4820211495b63d3485c844c79008362606c051692221b42210aaca6c235010d43432084c26d34808322e0575633a6a4a61307905cc09210041b061d514410d0098c741b20be82663694f))))))
(br 121
(br 159
(br 153
(k 6 14 0xf306cd454828b499a4be430fa2c5a69878d51c638a9a45a7b1eb563cd33d9360cd50365d1545e9b08c2716a83cbe3d2f0b1b482d5348947a0e3481eba434587c820701)
(k 8 15 0x6924d2e69752087a8a0d086314340e96008d58a3625151521d0f6a9044b5084c4a2a6284c82e51b2d0bef1652895ca49b954a07a896a47c1e44b923607aa34bc242e03c9a8e090576d26c5468b585060aaa4242c104b7140e1a6317857b9fc4a1d0f86cb41f2181c3a1b128a85c1b2f31baaf81f887dc5a27150da1c44d29300f1735989d8c1ff487aacb28436cb078a8365e1f20809222f418bfa17a0ec4628087cc3ff4500f9150080f128a85c975a430ea0c821a1846baa2d1787d061e9dc4bd50571424c6910b5d))
(br 155
(k 6 11 0x2341e1a83c7c0b915420d25078a88a485c86150fa2d020d22bd81f7680c2a0fb54f66a16258903f36313aa848a0d63)
(br 179
(k 8 14 0xf41805024905ea4862282e8b5181fb060f4f87d164587c940f92d50b2c3d148202e0f31f6a817d20593c19d2169040c9f1284a8c05c44c05a483c0bc19ad2c21a2a9417161f7b152111a8189f662b7822124fb6289c6a17019246209251244e353d87826270090fa8c5ee07ea983fea315a1d28440181fb4a2fd67b45150946a1505f6b3419dc75009ab7826ed3c8568c6d3a9dcc23513b746d29b766c6e1ac181b186a0a8d48372ad354136a89fe1f0b105aa07064389)
(br 171
(br 95
(k 3 4 0x15408348a0f)
(br 99
(k 6 13 0x2fe394d422505d74417f518bc4a0954b584baa2d03f42cb12ae904045d1dd6efe04c6cba9d299782e4a73630171b2f28fad14354e81e20f29)
(k 8 16 0x1a6c7298a67d2e8d5f0a54107dca7c2e9647ae402eb0ab225f019d70263009a92e83026e5125f13124be554b894962e3611404beba418a492810fc407caeb07a25bc020929a05121bc1ae4bc12c18057226363b84c0fde4426368a4e8ab061bfca4fea3790ee13eb5c807c86c4c2f061bdc365e823e2940c026ea0402131b068a90f0fa2d1a1b249161b0f8989f83174512c22a0554363ea50091a2e825a25ae40e41394965f290025c83ec6cbc2e83d5240fd5354a63124969d2f2f8b85c978d97dbea100cbe2e4913d5)))
(k 8 15 0x6c28f599741f737b3cea311b65b87fac50b23e6c0cba6f7713edea303974dc3d309fc46e0717981f337a81fd44a8ecc16b68782f449045e6121525e7b0f83c0c12a3185460f1ec4858de3745a267c042b1b84f9010189c2b07c5a956f07c0dec416aa2c4d2f1b4583e82793d87bb1d50b06d6f209cf541e020483c02071207d856e699859e7b519ac2c6e309b44e9f058080d8e0c4fcc080e015c904010397cbd160a9040e751bb19c4377b0d)))))
(br 106
(br 105
(br 159
(k 7 16 0x41a009a81d54420b1a40fc21f2ab645a1b655280fd3bea81622a5d954b9e03c344e4d52b548a3212630172707c961731268242c0e45013d2530d05e940d39e170621636a8281a058ca0d7c37c9c4426f1a8c40fd0364e154d03866cb008c403fc2c023607e81d9401d589)
(br 167
(k 8 17 0x33c6c52150be5b633062224d03dc89a071897c36451f0621b0102b128d6791a009883ee1f7105e217110b1dc226d2587c1c11038681f945910520f11f653468d92e441b49b2ee42f914c36be0d8f8932f8bec5e942909d9e3708a046dc2e329a94cc2a16879925365b8c6c377594d2c5788d7c21b4b83c885f25f1549670b8c6c5a5f1708144cae386d96154a63f524ea4f281331f030d28f10915dc0e3744a0ca52a42c0e37228f8961b00c07370699806451bc197c5c07b96305c133ce38965255d5)
(br 175
(k 7 13 0xee370d269bc1cd671196798d12830421a891898d063a04a6d220f138cb4d8393412328101c421a2fb1dc881418182419892f8f80d1686d54975f1713a2929bbc1f03c48586b03448c824270f01)
(k 8 15 0x11eb94dacc4e630f81fe01136246b159154a632737a3ddce92680a0c2aa3d962d19bb8f8186a91ecb19c887c0cc65f77033031cacd123fd010706ba507d43ee1313fc728304e6f3587dc4ff41a964407058f98cdc6b1146e1b58934d7da17dae5aa38b55dc6a9c5123ab913091c6834aaa98cbea5548b80707d8362d5529aa4cb9d03c219509c481333148541e1b012f82fc82fb40afca83cca14fb52e5f65898a6cb9db913aaa5f0d9947c3292d52060f86c5aaa5f1711))))
(br 93
(k 8 17 0xfd9912630090206206e43e0311130b80fd086e5161f018042e6a0046c0d07e81fe9e17c841b17448210685c6e038303771148580a04d4972f9061f55004a54a470ba2c44531ac2c0211d31ab641a2aa3c1c24095f11ecf7787602367091c1c0fd894feb4380090848c49a8331856552f9223622871026cae51e390703f4a6a509ee3683094f0bc6887531686c3e1080c0263002621f659e4446d5485f70e811300d023980e73a90da04446e1bfc046b10b75720c5c44c24d42d29a181b0b5c80312048381fa14c24353ccc245160722553c6164f706603fae297cb3c8993d3a5fe1004b42d1f0f)
(br 99
(k 8 15 0x4245b982822c687278c60481c4e9e3a17006fe9d0b625c217da359203c5cd8e7903c6a4bac9064026348c494e4c0b98c651204a78e8a6930e94998be2999812370049e638d1d3509e4aa4c9ee74a210de8b038293c3fa93e4c6a298913cba3a1e649366a1dc446a9303f25d489bd3fb43210d3c4f2184f210fc44c3fe2fbb5564f1f45a45cc14fb51a43190b8a503f572450c8d40e52aa43424ba914f1d06a320393477b584c1e02114f89eb)
(br 120
(k 7 11 0x910029e63448e831a04d42e4e888986a1d2ac88091d1340e3104b68446a9f1a009dc12911902414454da04844c048583a027482caacb450240a47074f05cbe292a888038e90c042313d63cb85de7949a59ccbe1d2102e19931d9020b89dc4c6350c8e8980b5d1692cbe1d4f00c021d8983)
(k 8 18 0x634083463088c64205f22fb31822360389271a87679032a824a6267690c66533cc4aa41f9318d42f90108a0118a1c87238cc0c19819089803078ca1c6b120d4ee8303631d00b2208e36692a816442c9102a28161a13dc02350eb1a785f2aaa4962625888b8318285a6d12030486403c43f570a542f52534484cba663841c360fc878ba0246a19130d62452f6a44c69f0608f36340a1c260607ea367903c4974cc11c0b0193f6c4878e8440390e242e02aac0e8240e73ed4f08e9952952185e946e0d84d088d81c97121702c884223c1e240fac13f4261d0300bda134898d07120d80c66ba763e29)))))
(br 101
(br 167
(k 8 17 0x8141a94011a908641e46c0624c600a24c609a911e6f1126bac3ac842275910c9b81f3549e5140305936247c792746e4ea4c06d2794b2a80645f72a5cb1894ab3e795f06c4a455d0326e0703cd723e0484a02a50054a190ff21b1f4f9b999786f31e2b6c32733c8de117f23dca3cfee420713edb6193c87c755c915cc94108082411733181cc5159b864cc10aa5ccf21e00cc4c22101e1bb90598534529fd34620f19984040ed5891aa5d25a5644125f02ce61904b56e4ed0bccf23e5e259fca67912cbe5e636915)
(br 163
(k 8 18 0x6f00c4912c64d548371dc73dac6568073601891f1dc86044ea0d3b8dc3fa6a1d318cc737686c071fa53c81f60db4b6c3bd60e824d55203ec07a87fb53a662f71505d17c6553a437303e6350217cf233128673e24c3e7907a8d81f717c965507a9e43a048120ff318de540241ff2a6bda2f720c027520e7406350e50627f89b17b9a9bc0825332446c965d8d2f016d50a9e512034d068de2f0ba0c0643370dc2a9ba25067f07a85ccd368b2282a452188a06891f7b)
(br 175
(k 8 16 0xf41f5b94fb085e498f3b92e470e974dc4204ff6ac4974120f311cdade23d882c6f4dd53d9aa974d98cbc26a6c4a363f721bdc9b7b034584ff12444126f319bc18092acc71212a49747c532f078da47984ba16472246f31e42c7ee07151743799bd816330797cb81615048bcba65370210b1bd5011ec3e16222072b0fdc83eea26c3ed511378102501459740e2a17a0cde11370d)
(k 8 16 0x37c1a04023b80c7c0580c920f8bc1879018fb54568a1b80daa02f605e0d021980b28244e9a58a8beb079dc0583c0c3fe84808a926693793421b3890dc2a5f1b669b33bb78ea0689633ad364207f8aaa4aa2283602b92f319241fdc48c683228419c58c6c6e3ca28f801318bdd1a0fb9791a250054cfe472aaa43ecb664481b1f0a8bc2b830fe85e8307885e158d1360f389786f07033a12b6e55198dc83d5911cbaceb07dc552e87e04c65e1b8ba02455c98c55dc9f4083492892283d0c3fe8048a00242b191d51cd521f651711))))
(br 96
(br 176
(k 8 16 0x76112f854a637864420840e0a19088ffe4406446443a024911908f59b4c22a7120c830c9c414055481e443a172f3dd28e21781fe3ba3d4d50e154cc4283076665523a0ecc1409f69e42a0a9e52472364b4e906aaad2f1d89f039dcd4763a87db5286d2ae639598ed3617cd61b052f26cd43aea0f3263b33358cf91830bf2a7976854ea6a254ee3b334dc3e291e0e9a8cb19064724c7963088230e45a30842594138058a090ca6c611887cc6c2f4183bb6c5198c243edb177db40cc3bb6dac5048641f30703)
(br 161
(br 162
(k 6 13 0xba0589c7f11304c84f6679e516c7463d9242626aea2dbd1c2ff1d2270da2e6c8b06cb1a30bfc7ee624d110b10589b885d0b268c4be9e1213fa07f72d1662d92682936cb0c4458a0503)
(br 78
(k 6 11 0x11cee0552934d9112051294ccc13dc365f96d64d014d865331d84484c6a538a047b350c845ac9a088edd2479b03)
(k 8 19 0x11c632245f22166c83e64d03156c29b2696e7104aac1fbb1c926b1c8248f7b1395a6335c8519be4a60e8ecd65fd331fbe78d60d76f3c7f5f1466a3947b956ef728c760ac255994a66b17a68a617af81f3cb9b0b0df20491c729565b8ca666179a847eeb9cf0bc4d3d92ccca3287f1e537b9ac1f36132eac9a1301064223b3281e16984e2921d048ee352f328ec23de131d2cf32e3b2c9b36063603f7cf6caacc20269984e2771098c721627c240fe86cee550b318ee42170e24d0b10825020ad61311216630240da442e775d2a9941216634f37d8a6c893789fe320783b83c4a3bef1b4082864269b0393)))
(br 166
(br 162
(k 6 10 0xbb968b294727945994d90547ef26196c8149317a61e028ca253c8fdc2f156b65c4550b82e11a303e60605eb0d9710ae5b4c6c9df2e555a048cb094f1d2f)
(br 99
(k 8 13 0x26252a3b255cc6a193c85c37e8c78a212dc74118903b6e32519a9984329d281c6d0380c6a0b21628744f89eb03e6a904fd0fd4953a1d29aa72c33792f49a744a5e49294740e9785e49279bc1ebb6109474a2f1683e66a475283d6dc5b939344ff0b6c8fe26a310498e24cb3c83b4f5b8152a7533c513a1e49d08efac4903e4ab0b508bf7844b1523d60f254946c86094ebc2e307e34247e81b03e54cc27527e8da531fa99a2c253a8c4c61a9b437992e7e599624a258c49298cc95b2f23f7)
(k 8 14 0x394919a75263b3b573ca55079e52526eb0ec88761d4f00c4aab31ae5962e4c79e671224954a6a36589e353099b2842350449c9a6f3a9dc613c8bc44883ec1faaa94ccc092253c74a51298c9b725e758ee174894a3305378253c48a78642e55039258c07028641263890249e3b650aa950b999784f0e9a8947661076ca91eb0a6911898c769e654480ccc09e3f941d2a94c7ea5c86f70cc8874035359e5934bc6c351d88f32f039342f1aa542fe50d416531b51c783b96394b53e1fd8e52d6d08e065502a95521fb8594c27e9281ff0733796b)))
(br 171
(br 162
(k 5 8 0xc4491e5940a1e7f345934ba312528dbc8e42551c817ac04858c49a5e03)
(k 8 17 0x6fb4e894bd8d023b1088eb94e8c4ee07f216250bfe3c01fe1da758c0ba6ab0b6101f66321e5894766f70c65e4324a757c758b9545a53ab751851e0e0ca24ca9a2f934ed0b9b23c8e39218724740a242ff6b4d9343206361bfc4a4783935560181cc3121cc06c2273b8e64a33094a61b1697b1812ba94d125e9e09fa5d3f85c7e2773a897ac00e0f54f6ca8be3f12f1d8c8a87f6352824ca9b559342704902e907188e49a770c837c83cd464d219dc72479b0379124a31a946a5330bb298c6507dc35054364a38b198ecb2ab2a4892679aad6219b297c85d4048d43ff8f01e6499b269c4ee049de9435389dc7f14d9c8ee39310387))
(k 7 16 0x3cd1e0fa91c72ad59b144f9ac4b4d4a0df6426f039ac5f02b90c5529dc54f23b29407295acc5528a9dd0f5a79ed0670e558ec9a3672bc81d942d3c0cd3ce22f750356b2f0a9d40e0632054d69e49294c2427909a1ce20a45aac4e05108e48b38bac4a9e28fac4a2a23adc72ca1889406652f45)))))
(br 103
(k 0 0 0x0)
(br 91
(br 176
(k 7 11 0x91228c233013ae85840e45368362c921d1a8528dcf9541585f60c80c887574be5e20d0e0d294640d033337c1a198b17bd82f4b008060180a041a872041a83353320d0e816e9341a458b65)
(br 166
(br 98
(k 6 14 0x13c5d088749e06644379a91c62063d27bdcb89e02b986a7303909264e211a828249ead3084c0f12278e8a86a4e844124f9765)
(br 104
(k 7 16 0x13c269301ea13970f427f297f4160f9a280ff89a3522890ea4c6c37d9061d07cd1684a3534e87e24913d53228b07fc4a1d14c3b2607cd1724890e916843d0973c0645cb1506437b9149c4fa8849293156782a491a86f2c934b9143f103d4d20589fa931b39922ed34b8c2fb1149f959e368344aadcb0fe83483794ee9e351d2f)
(br 110
(k 6 13 0x92a3028f66524cb95326890282c4924264509245e1a1108583a02a25fcb41a070149454015da0d154884c92657f69)
(k 8 16 0x11724b9cb095e43a32a34f689348eedb08477051353c32d2248549e913284e5c07ccc4759f05a28d21d0a922090a875dcab3d81205454b87e54c1d03e61c94d543a8a3b86a3a2a4b9211f60302925fc8d24aa90c3b4985f9133280a922f9748a2455ce9244f32aadfc3fb69e50bc924f2aa95126124512db0e8d74cdee14a62350f9a681298829241f320c243a8a748c47211138d40c4d1374cc217921a93caa89ab1b00901bb83f2d20aa4aa50198934a63d6ca284a360748ed28d06c563c2f0e814090c8df3920ed485e11552342a92054264927d8454e5de45fba444ff925122a154eb5484caa0a3f707cc7a0b048be61d45a12d))))
(k 8 16 0x953cde953d8ca6a19028131ac48849130a781da513c1b268c4f20a49912f0f24222c66db46e9a78d594f6161bc12132d012cb165d1fc169e26a94151422f48646a1a0269a864b4762f9763a6c96f605030e4067506a84422a635168a2e8da24418980c219111fb12553b27d162862cf25546814a68a1b01a489e0fe89e35438148466ad43c39bc0e9e8b3b07f40f9156035c81cde0b463589245cc3fc5975b64549150aa9e2b01a044f147163b24859d50203873c8894f439cd1aa3248a8132780c9255469687f524c5a8d15947292c4a17dae81d8e890d801a3d34a6cb1b229124493add7645720151453268d9da5a4b9f2f11)))
(k 8 15 0x1a846e43a0327a06443f52f80b09b9149f3edd658cb35278e8d89437fa9406b33d93d3e965ea10064f318d48a3a3940fd398993e222742c8a1d03f41a634f394d594013aa971d1789ed216034b00ac68d08a4968be1ab28b40a2fcf06cdac20265eb42c6d3d8bea973c808ac1a67874121ab29ecdc67809ec0ccc5500607ee4b95a526455092463448ad498ca4d5aa146b88998c1d8901088affa50364b10859348a9faa0dcc6611a81607d8d49e44131a914740de781fa0d4f2f5d))))))))
(br 151
(br 125
(br 113
(k 6 9 0x9f08c3c470684c8d4b06068490d23008790d940f6e837e8c21a010966f061eb619e0c65068ca021e578b7b238dd86466300a942e7b3f)
(br 121
(k 5 9 0x48906255b89b74c69b1183e2252289a4c7c3511ae6224b1f068f45c0f15d)
(br 90
(k 0 0 0x0)
(br 117
(k 7 17 0x49352293e10c47b60e938693e0225c18787922a541f107a93a491141e24a07c4cd1a13833750d08cd49a4523c386a2701f9490e9187333874dc043f995b28111ba8928e429ba28023788d2a6f061e5708c81012b88e8a86b621d5c4e5884d8c0f9283d150607e33c324b8a54d4c62352c3b1506272b868b8250f8c51417e4920752827371aa0c8dd21a4d008028a1e578b)
(k 8 16 0xe5674285ea338395087e40d252e898023714bb61a230f887802836181f12481cae222ac3e21a2e09a1c8a2508a974989a1d2229444871301e2aa916ec69ba1bcfb879409869348a472513d6ac6607c492ab25b384e350399caec1c6a1f101128450e0960d3e5b83e2233912445148749914353087c449230d0f650835b0389a349d258672601ea020f88942304845228a8719a4c4d94db229ba9572071a8050e81028c333899567e232e1954a5d1f808148a252588c3e22288d0205930f1f)))))
(br 117
(br 97
(k 8 15 0x526a4a8522d92f5516690fcb781d5b458a6462cb6d316894e2b922cb61f450380e250fa2c66910147023350d2691c8a69872edaa4b198941f10981f12865644c711654028e0b5aa95630dc461a4587348b8533530dca846e4d16ab835309a5bc8e5901438ae0395c6a696f2c869150c1bcd40e3734837038acbea791f918461a83fd6434691a83434898a4de0c952387e2593284207f9643e232b48081fc3ba90c3d1fa5522872187fa8e238dc8c2d458fc52db195b6e2428a1e17d43e914592d8e0d22c1a791f92ca66a0e85c963f50b1c9447164343a1e4515)
(br 188
(k 7 12 0x37408d5060d2b91457164ae790d0ea1e7f21a2968bb0b21a4517aa1483409b879f9a40cf0ee42bba8dcd2324d86b722d83388c83d0e9b11a84da1a1f83d964345171c2663530b54da45151d4ae1288137308343d2daa4521d87a607e9a95cf2768d232577504e1e75118848657452d0343245150cf15293353)
(k 8 21 0x450c8c56d864a4fe87339cc07d9cccf1a1283e23729469fd735612c290a371099de425cb0f5b63832d5bb4f90e7903e287108dcf21b9487a58d50f51d227f0c9482fe91c428a0f5a41f13f808788e965a254b4f2291f0d4b93c91a1c17d9b9995c279159cae06be81b9143d7756576ab48646686315b71a4508d5c86008341e45291dc0d4391496290f2baedaad219034c6193315)))
(br 98
(k 0 0 0x0)
(br 121
(br 99
(k 6 15 0x9e96012b9a6013a93cb40d1597d742a89e957524804b4be9b1258e9b149cd75720735125424f05ac64f1595c570d14aeb546126b58440f1139247e295d0103ae4948a41)
(k 8 16 0xf9050612c7c1a2d631260bd505425d128f8114091c04b5241e4b43f2210441016196b54be0763290632d2bb0b48c64f009246203f407e9bae4020d830348a3700c68c613b0c821a03a9e2771452094a553e7f3387cc2490e8096845209fc7c1a96a4c58012d238012d1f9245706d2262bc40f11b91daa5722a0c25309d58e22a0d0ee603c42f7359870d42be1865a1ab92b91402830faa98c4b2342380d0b0cb40f102775258de5c8a83238f89f91492f5574b9069150608898450f884cce08b1a4685245cd5459a43a84c442e809d43e2035753cd413c1f10ffd747c92c24543))
(k 8 19 0x54156f07d4ca01c36929f25b185c37868144247294ca855d86c0e02592ad8c6307885f951ea130293c1f736984b22109cde4f75014921b2e8088c8b009649e1a175141a070353c2e9f1b90e0d248853e46be426170a1d8e0d7181e21b0fe8565829762c5d170e924a62a2951c1f7108dcb20106a1d943daa3f18c025d148142e17a9bc271f905722d0d6679fb78145a771189d6ec66108e571691b2a944fca7c180111a1d94b2050f034025703b844f37ada2c3612a1fe81c36de792e8dc1402190053c46590f15c3)))))
(br 155
(br 113
(br 91
(k 8 19 0x488981aca1d04e5a0f4629bd347028844b0d80a5a2a9245617519b4f446ea109225f3da6e945684b6c8e2b2e9364feaf9ec8c3f94cb42e912e9e8534f89bb492c708f094e9749c231eb3c933e219251e3fc8e814b45d168a9ef4c2c0e8921d159697c24230b3d85a0297ce28f2375108682e5d0e82429a5b1c560d5f06fd5b5d90d8e497b0309d24ef8543b911084c2c1a8b023e99385834b29eca1f109d0b0bfc1a4e0b8159392437a646168b5b8347f92d03c43e20b8ee177a4fe5f259183e21645150b42a438905d1516859141a9e817d034ea42a2cf203478aa04058f56d16f604f7d168f408359482194828a2951f461d20869640a1b7137)
(k 4 6 0x98f4f80c644e4f3a4ea03068ea031917))
(br 121
(br 175
(k 8 17 0xe6b727d0c2798b85a2083eedb358bd488f37168230f3bb1407cc83c25a3f4289abe2e565d1392c1e731721a3c0d46167505a2e8f0d0f8946091b9ac2d0f8834ae03c5c1704e18752d8f11208a809a1e5a43428fcac2c1a168350257037b14608b4d3ca3d6462030f9689af61e411ed168f07e422861657890896dc689c461e7b208ba7b430e85c3f478b4f61a1344eba7b754f)
(br 91
(br 203
(k 7 12 0x7b4f18e0f1054ec5a220ece6a9248a87ea928c8e24272d42a2c7e5d890ea78461195925ec2c139182c4907dc44115284868ee8139a347e05a047d521d07c41f8c48dec1fa341fd07dc44f6591703)
(k 8 15 0x3e24954b6d027b0f8eed9279ed1e460889e7b449e98e2d47a2cf74a4ffd691d46176d8acf6393b918580f885574f60bee2cdc13dc4a85298a8ec9223c8d4a5a8b1d5ec3406854a61f24a0574230f94d2af603e0f34991a341f9325dc2e5a063da041f1168aa06c7d0a3f588ad747711a7c2e5a222a9ec2ca04fc3f16532e97cc903aea0959d693b161f1896a2a245fa90c76518b83b430ac5d3a225197d529d248245451926b4724715918314a934360dac48e465a158922cba172fa783f4a8b44712170fcac3ef61612c7c7e23cd8eba124468f04889687f028910cee951cbd818492d0ac912d113a8462d2f9d43e2118b8ee1715278720b0b80d164f7b0dd3))
(k 7 15 0x2fc99d12930b188dcea9f1bfaa9f3b0689ef68b0564e27f8914937d3aab4ba847daa220d3d81a9e2e6383e761d1f8b45d13cb413861d2ca549e7b6d1595dd47f52d4b89a1f6d1758cb27b0c55c9e258b49b26c76c36d112b818b8ba868b09c065761844460950846031393c5c3d93d0a8b138ba4c5313c12969b2ea14be2ada1a4a45)))
(br 117
(k 8 16 0xe253248e26a1fb3c06492c8aa5324a1acce6018b84c621d4e63a86d181fa59158eade04c7702ef036d00cc3233b8c5662b00c5554acc345cb2e21bc41d18d19343e49350f34d6639098ac4712a30b1b80c05ad8ac5a058a946210a8e239118e2421a4f07a469f8625a4d678542e243cd4224cc2c1a711346e156387a7111869aa480b3bc2b0586b643e6a42672a83d3510815069a85915249e2e1251455198593c108cc4617127615e6031d8e817d8fc767ad311b1c219696c766b0a85c485cce321f1)
(k 8 18 0x13ca10693c3c3a80c54cd1621aac2e3f0f8466b379b4860f9982864c603b12553cb3c921ff492213f0f8143c2c4901d0f3f0fdba28de7c6fd52b49a213ba682acc2aca9149448843c3e9a9b109dd1e6b354d9aa4552335283fc3489cc3c9a2e57110c6e28103e26a0d47123116298caeca319241fe44c22810f1f03c1135198a9b8941b8782c7a2fec4617114ea051410b29dd360bee6bb6231427e1aa6d9446453702b8a629a87c434152dd8a26b33982e2484cce890f0cc164504786212487e2890f0495c5467042c3130a99c94666d88492670f18c2133a243c172e99858890f2bbbc571703228f8881087f90b0bdc23113180c7db4dceca65fa3))))
(br 159
(br 117
(k 8 19 0x5c7e1f7358de6471dc8e32c51d839628fcd4348a830646a7d0d506c31f4c283ab39bf9e52a25219688e5942aeda40141ae4bc661e348d22f199dc04fa2a1b6323b1cb15d48e351a4ce179cd2a471a9158619cb46607973487b141f039dc54043583556f0583f157788636b151c470aac84ec50ab09ac3e2119943e9a1d9f4d20b44ec21a9c8ca2d971085a65690f0c2ef3b9a5aa973e9e8a9ac040985dc9a65b0e4d5de210c4d3720b8389)
(br 121
(br 103
(k 6 12 0xfe1fc634e386d424e3fb1cea0f109a5c3511b658b061a4821a32dd41a8a0fd044230549d1a25cb9a5d483450bf68d4186f58b4863546b54e21f4185817b83f4168ebab9)
(br 95
(k 7 11 0x8c2c0fd228341f7245069aa125e690167e0deb1aa08941e0a94c4a05566552e5ebe3b4584fd88824eb129b562237504a5e234504e9611489d68e16056b43a3f0d5d14d66db0bd163f112c83c446adb0389c2f0d45f72953fb08230f0bdd64eb470b1a5164137d163d9710516690783ec115d0189)
(br 91
(br 153
(k 6 10 0x131b2f23a2cd23e8d1791cf5669525ae95a832c89a6a5a16c588e46690b12a23d5a5afe1f11765d066901)
(k 8 19 0x9f234b4818b1189a83408e4da616cab6ac81250da1f1759a436b122ba88ab2229e4623526965b2465abb06c4abb1362cbf241b059143e04c4a270f8bac2a790b31ab14509c8db2115071ade5a04c4e06b796aeda54c2fa9020943e2fe06b49e526451068adb5b83e31a5a851f9da5ebe39827110e96454250f8547f2e933488c0e8aa341f13488d02951fa0c342d1389a0f987fe597169a0cd327f40f34aa0c351403e24f1055b5764573069a46d40922d2932d0108e4788d5cdd607dc2a4777ac9a59e271185a2283e2690ad687e73338565d6e0541f11793caa0c1fe910b5d))
(k 7 16 0x110598c3a078a4d42bb0087c0b5d002de132d1d80d3aaeae40e6a13f2225f4a92cbb499cd221a1d0381185bbcea0d39bf8ce3a5a379c212d206ce62206ccee101119d47e1f2d0e6671f8a544e350e86aef59121bfc5a16ba9141aba3b2503d229e5aa250fc28ea25638d8486ff0d98c4abe638941f309daa3d2f858042712094c3179868b58e730da2573975d2f))))
(br 133
(k 7 15 0x967e0242cb5020d0050d3a9bc36530f0b8af70d9e40ebb488a8535490c26125d029680a5d3f010df925d0988c12a9068fe0c3f0d97cb61144c1f90d9862f2f974445496b9174aa169791cbe16ac9dc1f90b03f40b4503ae4962a0865a0a1d2f974962e81412ec96cb0e994bb07aa1f)
(br 145
(k 6 10 0x1aa5d04c325d40979c467aed751602436ba2a36c7b92132d025943c06b280083829bc0fd0497a086d8c4b4dadb0504858121a230f83)
(k 8 17 0x2a0a132390c0511ec80547858041e6073780a228174d848a05418b61b0048b3fa68b0e979125d910460a4703f41c7686c04624541b793878aa07fa2448b99643a2a27a9c40798b4861c4de5fda047b2ea45059391c2f2289878cb14229d4b232276281fa830d50d8fc27220fb30518d745c059141a1ed51150607dc4e569cb1506d56f058c26935b1434879cc321fd0981e2d509550dee0983d4a2d648161b0383f1daa5e67122fe8502407996878fcd6d208b1c47060a6a80d2d0c8410bc70f21915742f098cc11028cd06690f0a82099c784ec2079b150617127635)))))
(br 163
(br 133
(k 7 19 0x33a44a55204e145a2982caa07d8b504b9292f1188a04426ce0224572de2ea687729ae40392852f2ab747e7f55a570d720ff97c3a26522312c5ff709746595a3cee4500964d67f114115091414e92a1329009b9296f122a65fa507978865f0126183cc4c014322ddcd6de379da04a2cf25da5254ee5e6189948bdc0d09918ab49c5061f)
(br 117
(br 161
(k 5 9 0x3417e5346e561f0089a7102d2d36c71ba6ce2e95288c3e21a2d03)
(br 103
(k 6 11 0x2295cd2078cc86350f88bc33372840711a681daa232b1a87c433319baa87c026a9a42a6a854d2262f0f8d4aa7ecb0d45eb64b0d4aa6602dd2ea3e1f131c969a16ccc9adf3703)
(k 8 15 0x15f60f5215161f0e978941ea105ea65501e312148565e0fb0a7922b9d0782f74e866eec5238985b079ac7e1f703e332581954bc6ca5c0cdf8a01ff3d5b298ac8f15859be24d43e2039dcd21a8cd4c2387876663f6a87c0c058d51789e9a9ae2404730987407d816266605f11f9e959a9b88c3545a2406571ad54bd52299986fb359b42854966b4ec48663f1d8187c4350d6243333818087e8b0196c66673704fa87c520614d48ecbc2f0fa04520ffb0c726a12e6a331d80c497fc0f348dcae2906999b540c0429355306b2381809346b52230d40f124f518657553387ca7428671)))
(k 8 19 0x9a2d0298c863744cfb258e1783c4e999fc4a0f9150a2c54499bab40207e80c1b061f01a026f03fa5d910362c143a2f9745c1722898abb446432543a5f1684d164b4e9122586d3e2d532a97cd51697c7e919543095911d4b61b0307dab42fb9acc6aa0184c7e5b0daf8b978060580ceabe3f07803130297b88e22301c1b480117c06cba52a97817e940663414a8f40f1079797452d5173782195426952fa2d34a44e0f1b88c570d1a35)))
(br 117
(k 0 0 0x0)
(br 103
(br 171
(br 125
(k 8 14 0x7185e607f51ae60f1f1e873250bff1ae50951a863984c6cfc708f5ccae155f0be850d8dd8d064307a583427114c63e07881a451524ae8b785468bea4b213e962450424f51741f32a3f220ae0ce6211150621318f8984a45758cc8a9b11ab81f233318f81a134041a1311e180507ca6c8a421e0680f161a84940f52abe8a81285eb0a973f09a369706a5b843f1284ce6b61f9984b9fc2894360f1f2f3b3282358c28052489884850f53e0d252f32a28b62503884bb2f0fe4b12c19145e7303b2cb8da42a283496370c46e01069f892272bb287c426ac5846a45758bc4a1188a07c8148426e12e80ac46e0d4d89447862f0f124ae1f1158b)
(br 133
(k 7 12 0x410843656052685605529b81f53badcd6a503124061240a0f32c9485a5f2aa0a95145e07124526d0feebb410d97542022383cfe35a5c2d425717caa1f4b80f307d43e8e2381a280798d4b45e130d48ba505165503edaa0798d44e5d837d)
(br 121
(br 104
(k 6 18 0xffc16370356b591c29139343f530b7d96416d0595c7c2a2d23808ac9703f2ee28a09454820f8a34341b87ea6f8b545a4703f41f226188a371fa983)
(br 174
(k 7 18 0x2feb69351e591e8b47e272495c2f9a3c0738db9d5add207a384a2ac7f62d55294a58f1be583d249686c16fe47631585e0f887fb72fa08dc341046e565e0fcb91d141dba446371f0c31fe83f6ce1e93552f6e30c7fab723131343e0f530c2b748d44715e1a0d480d1b93657c24d89a0f3354164b26f4aec636e0f2f83)
(k 7 16 0xff682290d2685f06452385ecb4d9ac6e27d511c184a2b9685434411050a562094256299b45550f85e03cd0a0fa8e3866b13a7dc256163717c181c1aa09847a1565b1d421abe013184fc8098d060d2447e31804feb91b1e82f3193ecfe3fd5004c6450f885e8647b32ec564523a0c7f639b034c275119150622a0cac8e630b03e2910d87c2a63a149)))
(k 5 9 0x5e57108ad362b0d9346e0706430fd5a02244267f0798bd16431688c1f655059f))))
(k 8 17 0x83078bc5a8b198fc2d17d954308096e038310cbf541a150bce21496daa07d85ed531d98eedc01c4d7c761e0ba1e1f51520d541f8bc45158981c9663b3185d49da46a2dca41e15c30044b3a978a46706ea100c884cee422317ea87fac17884347083454e6133883f0d2f013180bdcbcc6a9b311c18230d2281e9108a4e5b5f09cfc228789c55a43e2108bcc6151fa301e5e23c7))
(k 8 27 0x1b8ccc263750621fb88c4a611fb88ccfd269bc9c3337f79ae24b707c93ee1fe9b616ddea90ff43f726db89f60386491096e07a83c02132f2e85e6d199843fd27dcce23091107e258fd2a6e01248bc3cba1a352983e20070122848168f308a50b36808df0c4e2e8a50b2d894ee24458a1dc6e631783e2452b83d446c50d8b01c0f128c49b428bc76a8c6254ec121f11162e808692c169fc0406bfb2d4a738b4887c419f6ee3768c2ba956f03808dc12e111e1878910f2b8168780891b904e54a4c7865ec569))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x21400500000000000000000000000000000000, 0x58040a00000000000000000000000000000000) :=
  (br 123
sh_0_r
sh_0_b)

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, true), (138, false), (144, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x21400500000000000000000000000000000000, 0x58040a00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2.result
