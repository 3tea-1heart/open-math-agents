import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R1.H3`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3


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
private theorem sh_0_r : ClosedState 279 (0x20600508000000000000000000000000000000, 0x59040a00000000000000000000000000000000) :=
  (br 112
(br 162
(br 174
(k 6 11 0xd33aa6cac0eaf1b8343d15c5d3672751e95824559eb3ce24fe87e66e16eef8a1fc824ea1b9617dc7a1ff953620fe434be6e9)
(br 192
(k 7 14 0x2c46e111c81cb2570e81b0a4713e32b3688748e120b42fb3ca15ec029f156861d4fc5a981e650b41c3f9f196ce57172d8651fb481caf1614de5960bd59ee72ce91f23c9b8ede81f9ac43a135b1681c7e314fc483a91eadecf2b6e3cb3285e22ad96b6e529b8ec4091b868c47907a3)
(br 93
(k 7 18 0x1d008d8033e20a147622c53a95cb6ad170571c8bec5e2ad012c802531dcf95b8c174fa2ca3275e9cc226e06eadbd51899bcea5f0702e1d31e8827bba8c41721aecfe56070e83aad37bd0df6850e9fd7d0e15c4287170fdc3b46530d1160e9c89964feadaf)
(k 8 14 0x6c28df0f3b85f2828b2182fe90a1b1788ea4704d885f27f0b67cac38d6809b138b8dd4171d9ca7cdcd127c241788ad669f571c8685a854290c76f61b2145d3e5622d05627b4f98804adafd3ab07e2dd0bed5a9b0f61d0098968beb603fd3b0a2ffee87f62d16e0917f85f756716990403c200969896cab17cb55a4109e16c4ac430e8bebb0e90cac052ad7cde7c2f98ac625f17d46e90e809ef2b4db7eb403cef472a92fc28b2821c8ecdc34fc0287546530aba95c722e3b0aa2c8e58d187402620355a2d0a906f4722f9e4d21962904374628c345a0a0e0668d7a93378ec0a530ed461d0fb9b95a392c8625a7faf63))))
(br 174
(br 102
(k 6 12 0x1646e6f3d208c833e12d80814adbeaf07a39cd57928beb11e8ec220881556027f5e8b18f410d)
(k 8 16 0x31c221e1b4998e66078e9ec475791cccb63b0d809fdbe1dbd82f5298e8995c0764cfe2f37094cc71d3f826f62f370822a666df04d6c37c8d905dcaf0b60e213d8cc3a1a460d83cbd1107cc1a570501cfe1d0023a111b3d80949c686c264ebf81ef61d1508d46130325754bdbf8263ab60640a1b045b49fa31abc1b089c51ada57ab0741e236dc7b968f0118c0a1c88e68b8028710e694d8a1d01c351e559e84c232a39022b2728081c24570ba6cb61d65432518a1ac708f7a078a4d8e5b1137ac5048ca86570ffac8c6875793a190d399fc57de8644c870ca250c7409874667f63078655e1babcea165dc478a190d172bc1a197b5f))
(br 180
(br 84
(k 7 13 0x722ce38f4ea8fb517d8f5a73922f34491c760f224865a0cb98432d32d78e5768843f20f169cc349fad309d430b86c9513112f842173c87e40910a25cc17218f2c915a34c6173d0d850cf5259a748712170125a39af6894a6d308ac148e6301)
(k 8 16 0x3180ad4814355e633332431af3a8046cb6638351a730a9a20259390c95d2ac70e42f15d868112380b1c410086abf4fb4011461e131d8d71266bb01a932b87fc3a6f0345f62acb0f4495d7a3b09a4c4e155b3d0262d5b208411b86b3d5e661b8eaec8c1d104675e34a344e0aa3631645682154996c661d518689cd111ab81d0aa74825b4fdeb18e619d1824760219834e75ecaf20688d2d0da7c5e275034e58e014121137015b4827296b1c09b4a7c661b65a4cae172bc131f99cb1c5f6460a814d201ffbd578e9a44c85082af1723864ae69db730f2731d19a34b58ec6234421aaf2380f172b65cc4ec7655f))
(br 192
(k 8 16 0x264990cded9238c98c66cf478d257318cd1a210f14d0c76639f234ae631d04257098754c76f6076f45c351205ea63648e9ec86e50bb36d4692d8d10f2d98c742633d4c57027b51213793199b9412d595d0c2e0223cb207f9bc646207d5b2730c824850744a311321c488525558c73546029b15c46b30050a1134446de39094d98c08884121d07aadb75a01a31d808b4cae866f5182259634dd6de868016798ea59a6e7ecb)
(br 108
(k 8 23 0x2e3f108440fb318080ab1804c6d4091c99ca607da74c204d58843b074d36e09309183b17198623a5900b1d7843893aa3c8e05224c417d8cc2e1d0758c2a11dea75265f0483fd1a07db246f636f8bedf3ca34c507d8bec6da2f51a53e613d85c875611b3e7b0f0950c66150e83ac6a62197d923307efedf0c8ba08420c82ab443198487404344719e691e11874f6171098c021acf6cda94a08c3cee195905c140e8b83d26559d8624e42034742417d91e4e6301afd3084ae3b0b98c571c8640f31581fa3f1d08c24239ad5a8f6dcd6ca24621183a0d0751a272b19908642709afb1)
(k 6 10 0x1c84404fe4499ea210ffebc0aea4057b3ee30cd63389ba6c9b07baa6c9ee75bd2fa6e15c4562cf65d95b7eac6fd197cdc2b410d0ac4a064dc46410dafb1))))))
(br 98
(br 108
(br 160
(k 7 14 0x11ecd0586d30918c2c638842a1ad3f66e782ba10e87ea12e847703e74863a1f432c55910bda98fe179d68fc23e4f63b21318945fd02e6e991e0e9269d2fb85bb1d688d9e8f27d93f45fd698764307926134e90c1e231d12ded422fee6838279d43a558a4359824c71e1298d8a270db084e0fa603e7808aa0f5499c469300964fe4341)
(br 164
(k 8 22 0x2dcb37a23c44eec56888ce47b29884d11d84c387ded468847e3394cfa018b15476f6de610c37ac60fd402433dad16b0985ee435e919c442639f18c74557b17a8551a8b0ed37ab762c932343c873e7698c423a6082232d17b5322c2aa51d554112188582121ca94437a339b6670ff82808c6012aa0e98b67d07b747e76a34be63084fc263a078ec0f57b20d883f91bdc635f3c86704e7cf60ff01ff0ed4be85f9052f9e4c647c8bd4055e4f54a616994a0a0249b842a634107)
(br 172
(k 7 18 0x5fba3c3e113b9c43890d7b3e4b3d1181cc2326d1421fd3118247e0a211cb3c1d11814157d4e846320ab3c899d029dc380d9f81b0937ce98f44ef6af4564385ee6b59a740e7a4302b3c434e814fe7d2e022cc3211119dcc39a8f13a133095c74c13094de8c29723cda755988cee617d0563)
(k 8 18 0xedbac60503917f64c829d109843e17e6849cea0bd6cc1fd53a55273a814ed124304838e263668c63921889d2c544b340a4217d58acd4727dd59e3c87f2cf23dc72d12182564ea215695cc33e0e43f12da3dc12108253e3f91f9e46157250ae6f515ccef31e1557a7633878e3431385ee132e7add0344e44ecf9f4ba85b607d55c3eeb73d309b4ac6786d05238e5421f9e9f68c207d0fbadc1e56f2ad9f2cc4ed12dcb9e9ba9d25c1f28b21a4c364990de494b3630701))))
(br 106
(k 6 14 0x4e92d26c163838055e19d8a022db841c34fe2d94c1b22390fede427999a3b4e83c018098c32262bd71c1c0cc78043bcf0bcc3b030b1f)
(br 110
(k 6 11 0xba60227b87f233c1c025839e1907a99b87f23e7f13e7a4fd69804340a17a8559f03c4dd5e1f3f)
(br 109
(k 8 15 0x670482836c701122524bcd0a4035e31864191799ba698047a25a1489486e02a85839a194b1ed5e630a87f6011b8684a0bc77903f24b6381a3d70b1c74fe6f1fd9e13de26445b7b2443dbf93f53a1f714a4c0f90ea44c66f17a9227b0ee682e0e9ef1d967d0125030ad3e7b13a55028580c36018bcc6e22af02b7a3d85e69f55028689372b8c5d42917f03b2ac10aa44a4fc630c8037a5702821cd5e8071201eace65073133a1f91106e030711cc6338286734078a440f902de8ee01828e624a418db446190311205030b7f1f)
(k 7 15 0x12221887460b44ad9f41751b04fa23808a900a545ebd9a55250b89b2d1a14c884446250643f2c75f2bc195fe307224be0c8ae19a32f8b8f803e54d2b82113f84c4309ad9f4574387a32af3e928af0c8b8eb82435f0162e3e061fc1a0bc121803488dd769f0100d821aaf0c8b832c176954521f0f03c425fd13f)))))
(br 182
(br 174
(k 6 13 0x7c5cc14a8f40a110967a3225a56bf541211fa8911864940b874946cdc7a191881f6890288c7d5e0d3b0ca235f69015822b048641a1c8343ec70f41)
(br 120
(br 106
(k 4 7 0x4de310131b58ac0a7f)
(k 8 17 0x49a751a0c98ce68d11a58e8532503d4be234752d0dca0477a770b12827073fe686ecd128c86e07e83231cdb51581290dca5a8d0dde8622226958083aad0731d5f4686c1672951ca268bc4943f34792aad2198969a617f8577305d2aa432975e10cb49663089fc145c6f9fd2e3d0ec984a2b072226310e6863270c886bcb34a81e2e51ed48145ca4a166abc6e7f4d38dbe01ab4789b4209b8ca100d5f28da44ca698047a004ae190702824da7f05e617caa11f07cab0f9342d5e374b0c556e31e9fc970a02512290282b3136e689ad3478c51c04962241c6331b505aab1b25d79fc94ec2fcc3607d8053183d4b52d220db2aec855d97c96524369))
(br 108
(br 192
(k 7 15 0xb323875654a962c9881c9f0386b352e72a2c121f01ad6a6a10105fe1f07f51bcd1ea61acd13ecd6b56a5c074c128c8ae8b04f136a589462b22bd2da8ded6632bab4624a2b0f87e6334566f1becc6f30492cb80802395281789c98ef4f656805bc561b560c46d0966da8af3c15d1eb304cb9294cd29f4d)
(br 198
(k 6 11 0x1c9d4afd313fc4d4baf688ac570898d5ac457dbab456469f4b87ff15b5e6f7715e2f110a5c8e8d0511f0446d163)
(br 186
(k 7 14 0x574ad33183f50bfc1f3218b374b68ae5c124a02c7a7c5bb15124f9a2334d4a390495c9f0118a0c83d41f5770892e0a07faf58c461613ccd3279874b307a8be45e25295ab41e41084ae3bb183c0a414b118560102817f876554209178928b311895fc021d8faf)
(br 180
(k 7 13 0x3441a01579b5639a970742caed1008655ec66688e5703416940b66abc8c11d78158d1ee1b01f9a1f9a5c5b808ad9aaf255880fc96387ea12b943f546808d9054212f353e3fa62092d2e9f0680a0d5790c36461d017621f9a7c960d4b85ea416302bafcd0bd41a9f255f)
(k 8 15 0x1185844de2147da850d289d1f6a0888c2d8c6319158c6e9208ad1e1a0bec44c99c4fe20f9a7c3ff344c61f1d06c5fe6889c226f029043ee52f98a1336d4023156d296202806ac4405048152d623100d5a7dc427608158cc90291858ac07ccc6439f3d82c631d094be04864ea2b5317f86b1bd54c566f31ec566f4fd6812388754c0a02410d01f9aca3c4ea608cee271d04e6f63178a3f344301034c6771bd43f70089eb4561092c4b068785f20141afd3)))))
(k 8 16 0x964b85ea579b4053e428355e2f9044cb8fc40ac51e80e9c581157e6805423615a7c7ac93d90cc723b247a3591cde0550a3db62d9a1954207369d966cb4629569fd6e098b0d8aebd34ea44837ab69837dac6d73c24ed4034689078b064571086403462e00a7c6e0582202630767877088386d9f12230224b11a2c6e9707053b112165718c0a1919f3a3b0a92c3c1d047cd20f84a1bfd3ebb070f948650f27c3697070a88da407e74a91035941c3e1829d65078d415f))))
(br 189
(br 84
(br 120
(k 6 13 0x6f76f87432521f5937a8f15a9552038d014a43a025081442730c80dc35e386bc223db517)
(br 174
(k 4 7 0x1f8f58e02234398a32af)
(br 108
(k 8 15 0x37b443a3464c1f53ebb9540f905602b15a888af172ac38931d088c82b01438651c2d8b83da2c10a61a59088048efa05ebd123a0ac056201fe272147966bc461109f615d581fe230d27adb83faab4621d478d656cd2b5a647b8380ac44d34cac6209fe42870cd684e191daf0020eab299b46211b5a125c8f265b03ed921b3e9fc54674491ce67d0f2a8025507f61c3a1209d1e171c912b20ea2cfe3231b50525535de8750e569ac7f9a8f0440e564784808558556ca656211f43a12170d3d)
(k 7 15 0xff470afa8caa0e2a8aa0e7aab3694d9aa10f59a3f0b80821a303f59a55b52847f5e2c80407f9dcb64fd14b4d0a1a6d2ca240a47ab6bc6b23834deb7048147a020e28d5e519e86a248e590bd43e05009f86200816bc1f34d8b))))
(br 70
(br 110
(k 6 10 0xf40d2913fc2dd4fd094c3ca1286ac97069e9489fb64abd2cb4190091417d87e21d071f2bc5557814021a1f3f)
(k 8 18 0x2f91522af01805d180c7d3e2b1703a5511f0b7c964e8422e07c858525f259567cfc8f2af0542730c97608b246c521d013f8012b368181f01578142c05af844fe3db5d5068241b035fc393f8398dc107f5429d671fc8ea97d06c12c7730141f2398360f9a5ab112a98d0340fee881f2aa7a344271a1b3f01aaf7d230f055670c9cc3c7e07c87dec3e8987c1e0fce76e57f0a847a1f8d2f8e64b07802457d0f8d8b87702a7f4c03e4fea677f0151d2e448141a19a5153566480ad4320d10a241f93d142015581436567f3f05c33aa525a109ed5627497564e9e8320d230f2ac96361fc4e09508644d7a551fcfabd9d3f428911f80daa0a07a88426c52969))
(br 91
(br 113
(k 6 12 0xfa4890adc5207c83cc168480d128e0d08e1f5138c8993cc420935adc4ff57a9432bdb303eaa30dc1a0c405c24506e9a96ac2906c881a060a0484d427d458320d2d1e826310323)
(br 108
(k 8 18 0x8e7257a241a70b99f64c07991cd65b8283e4120c8b37d3988452890512f043ab51d56e595ae88721a3e8747222270c8745d3a092a8391388864b22100e891d120086d6f0d3592c8f8215816013100517ba009b434474b4b82e988e44824055e190681f212ebc0fd069ac1696ac0f9aecda2550b847ab2caf40ff44a747231452cc3a9d0bb04aa164ac43a2022a8aba21a5299c0ff44a748e327a05c72d14ea5e348e3cb7ca4df498d8e6aa0da841b054e9541f20b8e9f83fdb44aa0fccb272ce19073260f9062165911e21a05326bdf47b1d23)
(k 8 14 0x2f87fd37c0c7d0a398658f6a671c864e6fe850bea390684ba31f1d5b2a8d10c9548ee61d293e8d10cc69463a292a9f80d0181c140d0fe91c018a47e022fa94722367956d48a3f318272273fe8e5deb3688341f20fa847a9cabd66217314a0a2b39b0626dcd103accd1609088a06e88641f216514320d12e44aace3fd3048d518ac0e42a50da3e0d0380caae689094127cb60d3e8722906abc9fed3038720d2a966c10b9f4723106d59e8bd1c9e9640e1d0aa0e0289004640a1ea28f80ff188aa6e3e8896446050c81221098143512af3f8b)))
(br 110
(k 7 12 0x1042e1a9fab5d802870baec0d293d0141275498fd5cc0f9153d9f43a00414ea2f563eb042e7a5a1260ec1588a6e13d17d94ac102864ff560ec88f80500b44ea552d0dc0aa12acf83a9342824aa1a1f3f)
(k 8 16 0x3042ac7346a14f8f8b83fb07346a9170767452553f03fbd5480d921d0100e1c0a65c3ae31b1faec73a1af5aea824509fe4c7287025660a4340255d11122703e454ce7d051f2c9f54a393d97c978203e4f61d9dab285823352f561303ed423e6494c5544a7583569660864a4f429d515f649899423909ee1a01d1065a2872ace9f81943d787e14d0a95260a1f1e8b96807973fb2522488340d5782c327e1f9688a0b168f81c731f58273af4d82cfeb5d517a2113b16dc3f3031712e02df3f85a2e24edd2f2252154b5c65f0f82cb70685d820628c04fe173f1503e7f1360b44fadf0941)))))
(br 196
(br 84
(br 110
(k 7 14 0xd6a35085ea0e3b81711aace68cfe471101d644711d4c726b10844e6088f85ee7a23dda60e59a5c6f511c7ee0bfc3e62fea6de89723a681c3e0a020c75a07ea3c0205073f805a3479fc2f14daf024499bd5a13621880fd35a98a0fd093d0d)
(br 108
(br 164
(k 6 9 0x6b479084412221fe874aa47a9908465446324723a1201d30c9170ede95456b2474de12013d)
(k 8 17 0x14a472cab4368f18ab12fb545f20ec60f1ae245603fe760ead94c2ee50222ff0228ec518b92ea31d30d60f981e6472c8af251e9a1e735d2e55683ca862909d51e3103fecd2da3e9827972a91d1e2b4d1d28e0e4f5084c926c49aa56632981d9b420ab2e0799ac625f307cc1bc4eb37aa16290e1ff85eec508c4d6842073a9af34f404390490c791e80fd317a8388c8e7547b4d2ec737b34f2e53347f2c905e84f51e12e5cf23c97c9facd2383ac83159478722247011543f9c9cca42a0368d27a9c8b81759dea4cee231d63b507711b1a3c1c62b341d64870deb287ad3f9dc4d2b210ac427f0500a2b215a966b23909af))
(k 8 19 0x440d0ed1022725908414d3cd1580c040e81f62fb9f5423650a590ee603af02f90da6d120e2b01bc7890f475638383e2ac63e89d122b1104818239493e5569f07eae5c750956910b8e7255a3d290dee671d509e407c9cc0a67551e72d6ccb47814063e0223a2412230a4aa07c91c1b2585eacd03fcaac62d91cde55668083da81205014a542569fd2c075e62a6cc64b04869d8437d07c892a8720fab441c46d442448ec670b87c0e0ba3d0ecb21b1c0d6c0411a1c22061aaf7b)))
(br 91
(br 174
(k 4 6 0x7d42282c70111824413d8f6be1aaf)
(br 164
(k 6 9 0x569bc8c2227c861295015666b0e908937d1d4f9ac84d23923d307223bd01fa458741e6390902446216f3d2d)
(k 8 15 0x2d9921f9a4546822c80e2a232a90cfa23167b1d85c7c0888c237b348394d7c105665f0767a58472e8f19a4b4b9ecf51e1196e23096681fe0e59c482acf6f5908e0fd59916431fd56b30bb265c5350d89ea3c46225a1045a16d111828df410f68b2990a2512a3133a844ca55508ab8e0e27cab8b5b0b8ecf47c9a1ad341f98891f9a3d2f266b03f318dea840a8f6683cc9572a24891091eae7f4c9f016240f305f66b238ad359e07a52b59a3ab341f356cf8de622ca259b2e7a5a0220810a8c8297be2185c52be0a8d83a2c8f5e8045fbac84fed98258242188840e0a03cc0a0b588848f2b232daf)))
(k 8 19 0x11e4daf018155216d16680456df25496ab3fb8d9611018d90e25a8536cb051f09d65194521379070b8156302a0e162941c047c01053c902aa52d62162b025ff542f58c0a7ddb4384412060d414f80fb0292ad90b875a8045080ad49c21628c43a6714d081f64e87af1581fa110bee6707e44ea949828b81657a587c111c89874defa1420a2b0e8083d730dd101a266f03d0a9361c4e16d5076bc0a0d9308b4424268f564160bb182e15804162a0a18c2f6a054b0243704b410e8a255e2c83422212196854432d47c0691177b04111b51098d8251808140fd69439257bf8123a972d8b)))
(br 176
(k 0 0 0x0)
(br 91
(br 210
(br 160
(k 7 13 0xc2ad2233e82ff3b0b8de890186446673d928967f1584dc20d0da08f2e50fd413df0bd47b2570834fcac02456c81fa6f1880259ec8c1ad2b23c4d959de856de422cc848a8f5e856deb22c8b207158043a4e122681c64649bd348a07134ac14058351e0683cdfc0ba09f4f64d669580d1fbb241f51d232d)
(br 164
(br 174
(k 4 8 0x6f32360844faf63b1f80401d22f31ec741)
(k 8 15 0x442a10af90456adcc40fd19caa29218142e56059ca54218485d82358ad2a0ff9262f7a159ac143a420298acc3a8b3a8bfcb20742456378acd7575a3799048cb40c9a346012abd812049beb474a7c24420c8acf2e959858c6ac0e87ee122105a9821bd2343a9f568495526d10c80969e9164b1581883ffb43a16814620239c292c51ef8ac8d0ff854629141791e48b8511695bd028653a55429ec05464a3ca355a1742922150fec42827d4faf8381237869b31d83ee6f09063660b21bd1c8628b0c5ec7605a6d2a593dd994639428ec5c440c40e1d2d328550a42c58fc8212038a7164139d11a49b8b26c5c91070545))
(br 158
(k 7 13 0x795b4b85c761c89c2707999a53458241fa01faa6278ab46f53aac84675238c80f356a5c6f5012d12eb60f9a2d1446d988da24722d8e2d3347fe45916b651b37a4fa0f3111170a17f87d140df3ba5b2d0f8088e2307d0ae934a2c247b5f074e647a3190716c08ac4028f6788f7409ed1d6f9ec2ea10754326965a4285d260f607b1dd6792cb57c0481c7a5a1745047e874aa5a3b4b1f0b)
(br 166
(k 8 15 0x22d597ae53f2a92e82691b075a2432a9bc8e09028053c87e5c2fb1ff88a690e8d2db4b99c141e65a04d16690dde9542c8e6cc8a6f8905ff0acd9f13e1b0ffd143f498c5b2390319c2a7d4f8ec3a3e4d2ceb40a4d358748e198f09c8e053164826c904a24aacd9f2d0b116a11f3747669792143f53c86c1b13251486d8e7640f9e788ed7da11c3e6ad359293e25cd2d071a41d458ecd37a07cc166953022b207095181110d98f25e8fca672d90f8991685430437a85170b22167a34b50a7b13e8cf8530e954b459bd219bc53d11dc98b247939d41207193d)
(k 8 18 0x2516926238ad426b2d0b15f6c13ea4c0d1612c828f01c224d045125652b589a8f0511968594d0388c239320af811d6968ec820ba8e4cb27e23c965a8d1f8e79a03afa8c0a3e16448cef641348b212068b19688390bfa565a17f85a0e8b012a3270866c72170ad2d750c954fdecd23b2085cac8b1547c0fdc3fb2d97f54d0a7a054763e291683d881f07678fcc0742f56532d2d82d1f42839a26883cc0fd3d9707c03e4a08181745a08862fa3814471c8256e210e83cc7c0f8d81d162ff311be7eb750a2c0e3c8bfc679ac2e555ed68bfa0ec5da2568b2cc2e55689e8c6ac23a84ea315984caa5f2d0b8fc763e4589ff21a442fb0bfc36652b539f45)))))
(br 160
(k 6 13 0x2d27398b44a624d09a737a67874b4d241bd2b0adbc84518ac8414b20d1cc2fa8052e5925306442cde9f44e0902d28382b212c81c1a4633c8c73c103)
(br 164
(k 6 14 0x2536128e6f4de7d0281fe2ba50ea4448b4966fa07f8e48c1c039089b47b9ec4ff3948922d21d450ecd2bd0e4de7d591bc564259919e81ccd84412826903)
(k 8 19 0x1bc4e6512a8c095184a56e34d012a30bd287fe0fb20fa81e6275494caaa3378acf41d9c9a4d605d7aa3312100ffb310b04823137848290ffd943a2d071acf51409084f602c10b818061c89cde7a1bcf4128ab213fc39529ad7a6f1ad46420fecde6909014d9668e5901c487a7504964f7a207ba20903e47607019ece4393790806557d448881680624fa0798de42a33f0440c4a224d29a1d49fe3f108442e8a448440cac5f0d894128dd28d2c70307051180933e94ca0e109e81d449f4420e14a6c0ff5ea24de7ab203fcca7d11a6c5b3a9bda29b3d1126ec43a81fe17fb44f4421145b5))))
(br 117
(k 6 11 0x1f4aed119a669547cf40f6a0ae4e0ed1017a92b2a82e063f94ab04ae60e69bda27a4d1598e0756021f822aa531185cb2211f47f175594c6f35f3153623030d)
(br 110
(k 6 14 0x609dc2e231acfe592d00ff11449641c62a93f8159207f8de64fd69a1431ab298693413e5a60e0d04f760954b66f3d0f85fd4dab0100fd01fa2f564ab4020e7f0040a7f4daf)
(br 108
(k 8 16 0x8c1b119541dd58d0e0915807da4d8a393ea68fa1531d9a3f94a992e53c9f46c1c57c8470ec7b1c0e36ab159892e0b8ea544f948543a970bb36ad1e7a0342532383fe132cd1a131d2aa3cfe17dc13bd2d9543a3f92841fe2591859e69543a6f2dbaa24122703a3f90d808380ba84ff5607f9e81d62636a0fd48f0bc4a6572a51a172bd9ab4472a2b46242052a89a02232b09aeeb32a4bec9598b94c2123098e8178a3cde314d2bbfd7855e9abc57399487b1a2e5501faad072987e5b0ba4d2a0231884261529a4cfa8d1d0d)
(k 8 17 0x7f88c2257158c4fe8755b44358755a9507158f556e328556571101326d4134e51b560ff85ea9515c0fb399489a975e044628d81fe0ec62b1558e6b0e86c0a0d81fe0e24d220a39890ae1c460622556bd4d018638daac0c07a85534ac2fb3185c2b921f0e93413028ac3fb38c747f29504d1150ca874524a8744c4d42e38d8383a306143a5571d58fcf404258442e448f9e86b27378de8e1714b7a17fa6caa7763224de9b111181fe0f6a3f8755a55a25c6a1d51547e7f01a5d780f50ba44554b1f8043aab0d3b)))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_br : ClosedState 279 (0x20600580000000000000000000000000000000, 0x59040a08000000000000000000000000000000) :=
  (br 120
(br 161
(br 101
(k 7 13 0x8e607aa4d5206b50f6ee019ecd55401b37a4ad6d158ddc49a0e73c0cc60200d754ecd2f8f84f3109c5ed1c25826ba109c43f22e318e21f9e7ad55407fb356b8a10db8ac9cbb334cd172788b4f62b638042eadf6c0c04c2c07267b7119)
(br 117
(k 6 14 0x5cb609406b65500c552717130fc92bb29bf8ab12533b8e49216a11badc8e1f8167206961912c925b2d)
(br 97
(k 6 11 0xb5239888c1f01f37a71488162141eae35dad07c3a4a260314d744f5238588e3f1881add6aa14b02c3ea111d8a35158097f1c6105ad4ae8d1a847931358c6a8d012d)
(k 8 16 0x1b1fb14562693c2d6a23318e9cc0f11193c230193c370188c7c1ea2f880f52680c46ce5d19cee231393d54895b3903fca08cabb2df07a80655672bd4e8533f18644c0e624aa63279342c1f3713c0d42054b04701a440ada2b015a84f913389e0a130bc7044aa864056a0b1b284162605ad92c4702a7968c62f8746a16b50846e3b63be2f858ac8d5b1283b664e1adb8980c00c74768d2aa4edc0be21d372b996162f7bd03a672e9093c9ce46ce28840a6d1385dbd0285add4ae38d2f8fc3a672a8e46ea9035aa58ba37528c8ce8d2e9267333aa85d213084a422b26954c3262fd98cb602570aaba672585de84635192d17))))
(br 84
(br 158
(k 6 12 0x290093cb202e92d87512249747f20c955de0ff4888cf4910472d1fc8de521703fc04091907004b21948976bc6b1c81f32b9891c3345e26b4d93c41f3239eac466a143a01248bc4d6470761)
(br 160
(k 7 15 0x13a2aab98c6a612695403562e433287fd0bd5269d299bd0a7d32ae81d0fc44f1a9543ae22fd8ba74269a88c426301ae8986410985942e131a87ea124ce2e1f884d2a19c6d947943bd2544e1f917cf643308c80f713e41321996a554b40849a7113d4276e07b8b22b0ad857635255562e5f1271940f715a54061d3daa92a61158d471018d4263a7b1929)
(br 174
(k 6 9 0x573198cde475d5d9e86a4f3182b5d2d984f44c6f1591c616301ee6107ea611a9e8c94836172d8a43253d48c6353686d1d2c0d8098c9e19488294adb896da0c83fcc676bbc7)
(k 8 18 0xa2931c56b8e991c42e993c41fb85e2091fc9345fd1ec5a3ff3198e290fe07b875c452635bac814d6ad66af5c56e6f319a96e3937a3c522719fab7ad210c66f17c89e2c22944f9051c8bb7a6f4d134635690cc28f2d0156e767b628f6b68eda35a3ce20b97584c70924dc71484d75b4570bad85587fc1fd50a56b42e0bc78d6c25a7a124a41f358148e568aa491fca440a29b70c80ac2761c4e4c295148640a2e05fa91f2555562921986b4b41c1cb789e2071e81b4283a945e85f2ba177131d9ada3f91fc3d3b1c47a470fe40e5af2428de07168a43257a50e24f1474d2b01))))
(br 175
(k 8 18 0x638140c727f1682c2d2486c2e3f1042e2b16ccf7149e8dc4d6d8f02af59a4737b68da56370b41c211e858be43f1ca457aa91eb1c0c16c7e3f12b558612d07dd05cca369e842031e8ac7e2607eb221306c162b65c702c563f0d949523f2390cb574042e8deda376e81c04160507d277181c03b60602acc5d8c6d858c482a73f8e60b03f4b47e01d1a825d169bdf43f7b0043903058ba78be713d81ee17cba2e7b208feb41577ce2ef172e9ec86bd39378411d428380c42391f80f55503cedcf60e4752a2b1093964013d965bca44a93e413e5244f7a1bc5567e432daf224521e556525d96c7e5d149fc27e8ff4463a07ba24f4892d0b2ba072081e2bbc719)
(br 77
(k 8 14 0x96d648af474fe2b18c4c36a12fe3836963d1584d747f0acaaba1f2918c9e053f9ac7a2b173d87d3d92cd67f07e49caa5a14934062e925a237479345a5b3d26a94520b452ba7b6f590a4260602169751e5b154d67303cc2cb21adb60903c4aa96069e12d246e731c84c6283f2527f0b938820fc54e7f1cde81e2776f169558c0ba595526219680f12e954a49e0ada5e825a28905a922905154de094f71)
(br 182
(k 8 16 0x21900432293fa14561fd92c226c4df2033f87f64b1b3b09955223655dda847a1f5697aa902a5816fe2e2fdd624b2d15e016d5883f13680d62162b1942e3d14aa4aa00a396ae95e19244327f016ad4233c2ff310fec06361bab4128e03319cc72161b4b3b2f96a031e8649127f4963d1487a323a33794ae0103f6b405da8051caf09a840256ba27fcbd0f464ce3a31ca8140566b7c7afe0c8f406562e1bcc3da3858ac1314864ce7d01d1c56ad558085dad04c369d14d2d79683d48641)
(k 7 13 0x462ea16f4aa094887e02c2ff048f63cb424aaaf522ba1f8aac061333de81caa2e02154024b498909d8f2d2e92c6e031746e0365a44962e05d54b2520a03ac4169e00d5e2ec7016075780c26679303ecde528919))))))
(br 108
(br 116
(br 161
(k 5 13 0x8902e42571aadd3456cf1993d79d43e0f89d14160d0162b3aa687d6a324f)
(br 98
(k 6 10 0x351a663dd0ff9ec92bd34c7c154e90c15d31944f9e131bba69d1fad797b1a252185526ed4e8fd4ca790d)
(k 8 15 0x2b270620d049d40e1b0fe9812f22b152a4472c9d42387e415cc5ee0e6f09936f4a4170694c9a961fc0f9269bc277a8d491a62484c3f35e36650f49a1e93421070ff889698364c96738b159c68d1711c0a754f1511c2a4f5099492530491721826f4d3155901fa8f1091e1505f6361fbab74c2115a6d782b5e051588c0f3170242ab28f279ed421ada4a02a2412750dfec53a825123239379248e0725249af3ade864e9d58f4922488b10d7834ea0f70c8f4124499ca609239d53c9455c45f8a24ca4f0c92c096f524f6430b9948d3c84c4a2a19af046c51587ee17c9e51f527f05486650b9ef4c344b7508c124f328e43e64735)))
(br 117
(br 179
(k 6 11 0x3d1c5065321a28cc6a01d4a0206ff2992db9c515bc163744ac99d293f8c4868a2681c04da232b)
(k 8 17 0x4f30b8eca6298be53ab2f97ecead1ed1e4fcce230d44f50d794cbe953b4e63d29251cd2437925121fd20da24f8d344a52b3a0d50652224d5da836899d4b1b52058352c12aca3472249a99da20cebc1a14c35de753d23430f3bc0fa91b44924302cae0ee24560b13ebce4299492c760f90a43ea4e1f902c3333a240f91f82d3cee2798a27ba8ac16530d230924b298cedc9a13b0ab84f119cc1843ab1f81f2ed0060c479ea0c9a07158626f15924a61aaf250af776a0c3c87ba1f82d2cd554071586f37c4a5121f259ad84a5712241e615897126a4310caa751f8a64a3b2587ccc0997c968b4d0688cae718319))
(br 122
(br 164
(k 6 13 0x7814379ba41cda118840fd078540fd6d8b2786f3070086d1a87866541e6308098d150c9548b0fed1a32ca89e607c87b580e012b01e4f2a8b60e1ff50804cc4f83)
(k 8 17 0x51d9381cb21e4cd1a2a07d44d051ec491c3d268cc03998a8ec641e01fe1e6318c5417cb28ed3c0c83d123e4d27c18e2ab053468558ce2ba053ab6906713115b6c36670fe46b1fb984946b0dae88e6b8f1ac8e558eadf6e83389891e310b6c8ba24d74946fa52b4d18466d9394ba336c8d9cf30934fe1f985f230989bd51fb60acd466ae07f48fd1849aba1f989f28f73d0ac2b17cb643adb8cc336115ab494620e02688245d59052753d036020eb122d42530a492535915a0e1fb80b6928ae1924862cf1a6c6410c82c5e2fe0ab580b6d138de607009051d842e9d4f5ba2398b2447070c275049e85bb73683b7405620081c624f0b0f1d4ae014482c9e1983b5))
(br 93
(k 0 0 0x0)
(br 121
(br 99
(k 7 13 0x1f2a805fca62b25817dbf974566a277246f109e1ff01f207011b0f4ab177f2295494279ad40f47e29d33d5895fc0fe87d26ba174041f21e174f4012eb18fcce2fb1ec9894cf124764926ba2be54cea550ff85d64954c60253a12245d011f33)
(br 91
(k 8 18 0x184c4667f4f158ba8911cd69acf52b784c0f3138fd5a6b239888f358c5c4094f1c8d69a170b0d69a565691cf22b19838aa0b9282f52331ac662b6c82d74f404791ad5a07338087f51646a0b0288f4c5f073cac77c0513cc17d81c062c560564a3f469a814465917af06a39158deb217d3062758b1bd1e2b07f564553f8b9193c1183cd523fa783fa9d1bd6416159fc5cf400a35a6d695158cc1c34590fe7a074f09e17188585fb0ba2d6e0730ac9d48c0103a3da8de4715ab40d189d43e0b87d42254581cea3127028ea310382c268e2bd345)
(k 6 14 0x1ea02752b8af330fc82f50ff8d4a68b15d7856c9015a98c4c1307e45c8a4e192953517499bc3b24aac2e4d05c265f257f1da923b0feaa80e63154ec261284d1416b547)))
(br 95
(k 6 12 0xbf53087c7e1967675e8e4e6338f40e0218c48c35e5717514211a88dac7e262884611282404ae190f5146a8e1284ae3298689253af33)
(br 99
(k 7 14 0x5325954921f124d43fd9fc4f7284a4a6c9126736ebf9439253672507e2c9548a60f9165520535c48346a256ebf91d52132994b92e66481f27501f20ace11cdefe67490a4b625339ccfc3c53719d4965596c62075081ee4a4505f24533b744504869bab63992bf83bcbf60235893a81ee573398c7e31a0fd1e7add03829bd2a855d3530d33c1e3faf33)
(k 8 16 0x234a6b2050f3381eaa731e87d2609554252a87815fc64814943e2d87cfe0f515d5407c81ee2103d44c2a94d145e9c884040a1e35473140f502fb1fd7ad4054506a843c26e98046a50aa58cb667550cc180e5e94c343faf3301ea00871e51883c9aaf22bf8c79218d263f0d579987e43ff281ea22a39ad066f33a340081f3425b3994cce8d0fa90454707a81e80d087c23530f4683d0106abd55748d069343e96921c9156a8311a4c2301eefea935a0c960a418d4425704c290fc9526739878644f5525af0a939928f4461e630c826aae325ae81e39823578c6421927a9cdfc1f8954c25d09c1c995c3d07953061329bd1bf265d03d5c6a125954ce8d4917))))))))
(br 116
(br 162
(k 8 15 0x92a9176e94c1929458a324ba814018ac92ea0d1fcabc5703dd561d39948a8de2703fcfefe730e87f2af518aa8492176f8a5944fb8a48e55838390789242a47489880c7c292440a29018f8be24103dc92733f8c49eea791c3a6731889f22030d24ca673249473a7a29151c827172485617c87503f407ba1a3116406070c62cf55e1e948a8920914a745f31c81c3931018f92b888e548b8a492139120fe56722599391cc46e3e4183)
(br 96
(k 8 16 0x131a8ec660e9e294dac41d8e99c0ff19418af5038151e650537a05329a835bd0299a248e0cc7712054f2b8c5669e93d120523c0a6a3217e63fd4493e0c2c0a852170a994d465336317e706193732c8f7368546e339e42a655b0e8ec3684c6a078de91c6e5b81eecd1901f61fe854b6c643329485b27864d714da2131a6cf603c4322e2386536525b8338b4ccb13db4cd075d99ba8331a8ec2e1fd56d6e326d06a425b37b18b69e7a27c46e230c41f94f2b8dec6433903)
(br 84
(k 8 15 0x419b4134e95c0a32948e6bc06db89c52470535e3b448c80a571cd3a89b5274c75e8d712badc9273324dd4987e4e6ab1fa9ba2eeac936e1fd2de6c6a1a27ec0f729150a44f0ba741e2490dee64b148a91d941c432481cc18f4e60d2ba46dc4e578c8b83252748c6626d09a564b0d5a61d4f1098dd44e89fa4b19279b442633d01ee52af05ccb14aac120fc87f46674aee6c9e350d150de1a1a9bd8c0aa58cc269e1e93c568e896503)
(k 7 16 0x11fa04c6e0d4e8a994cc1bdccd1a3941b946c82069b4e629718c6af06998418655e0d03330ce328315ea0fe86ad56c190321a23c181ad4a5ec29068162fb5ea8d6a96e37083fe2da14f43a03dcce1d0963d42b88386c680b910c64f05ba4a66d033d14abc3d81e6ca61a662af27f))))
(br 110
(br 102
(k 8 17 0x1760c526ed30ff635a3c1f33d2b43f121318240a1ff83b0beeddfc3a473145418278be706770491cc6c43f9118278a6d79291e4504cdc0ab60a924babd5785b17f98c6a4f012212571b7cb71e47ba6c9fa17aea5d2babe0c4b0a1557a1e83ab0671e1f981fa6e2ec6ee219c591aadc9fb5ad317614024a08c42372cbd89e6f398ab94ce1e1297a29179aecccf40a01221ad710845d5e8e5a2211d518143c6e108e49e3783450d)
(br 96
(k 7 14 0xe15a30551c762901ccd8c3a01ee0e7530a946632149d4db3ab6c182f51287ea2d9b4bea03e6dba6ab1541f061f896f46673f837cb28dcabaa6da8fcf0826223dc940a75148dc1c043f914cb639149fc47cf2837b11885ff5d0f01257390291c01fe1f304ac85318d5a39e83f12385f62d83e8c0a0e4a632c4a314954448be64a37b1318345)
(k 8 18 0xa4737b68ea8f3d150338e9fca4d60788ad792c1d19866475a864aede03c349b4613e643a12a93ebd120deead6470297a05e6a16ed587f46727b83a730f4da143437d191cc22944da87142804341d2a8cca6bc541c0347a130f628668d12579490647492250c06ad9cc2953189fc06d19bd2206bff081bc6068f4239640e7a3986d5abc39c991b425529034a3171dabc530a57a98520103fd64cea30491cea013d578c40a1886b8928070bc5d4fe73146ea6702abc94b123a98bf3074e64a5268924de0503fc421a1e2a6345)))
(br 122
(k 8 18 0x66318d4e21d2a89d4983c05224f0e8183494160753cee932b98c198a83d221d0303c2f10becae1d0d808f85603d3cc616beb513a2a99d3a2a133307956cb369c22a7f2743ac9278682caa6d153f9983de4c217aa0c652a8da351246a0e61012b98c4885b35fc3205974a665330bd42d84f3070d8e405a21e19dcc4689831f413a84737942ad075b2eb941b06e5556e5b730a1404ae3396ed400c1d42da7f42b1896850d047285b40f91f88da14527f15252443a48875e4fea1129985ea833b)
(br 93
(k 0 0 0x0)
(br 109
(k 7 17 0x43069fd0a4a2a8c60ffabc9542793f9990403ba81f66782c07125d1f0552223449743a668f4ba89333f22892030e6aa1d4a9f8de151f0060d3faa87d2c030687db55e018ea5512834927e01a580619248fc196a0d3a9fc4f0c92506031f6112c1a00865124a06ab80506194880f927252d8020de31b819fc0333c061637006aa210d3f02c324f41a247d5e66f629)
(br 106
(k 5 10 0xfe1339955da0203029147e3403330683e2a3f)
(br 104
(k 7 16 0x9e6f36adc2ff0b8166d1f1281ea12b7d7d6a1e632a80741e4a0b1f03a9525059f808a60b3b85d8c38b64a61e8ab53d18dbe03c8e1637028f86c7eb54b17ea4511e6491142ff008789d50998024a85153f0d)
(br 102
(br 98
(k 6 8 0x5d8f4066711b8473149fdba16142493d0157928aa491282a46377482d543e92a49e833b7864046ebb030d)
(k 8 21 0x385be4b27846192593c4e1603472552388f845203fc72311183442013d0463a1748d0872474f00c1a00834563f901e2172a8e4aea307f8550186a248edc9495290e954064adf1b8392a9280aacb60068a8e16d144abc464b08472675195401e9adc6246d10d02d5e0d02d5e0d1d08e5fb554f0f0720193c9296290a4542c1511958960f5b2bcfe23258a4942798bee1c9f492248adc56e293d2ec4a0f6f81869a806374d8aa4f0b12877451093406560d4c5d25b00c3e1609c2cb61739ab114490b2d81f3257f2bc17d9582c92550c4941e5207c291fe9549e390b4b0455527f8076e190d83))
(br 100
(br 162
(k 7 12 0x39009fcb12b378f4ea033443421448e4291d34434494480c262929d59e85256913f806ab298a43496dc1b91c4f0dab13cce2fb899240d379645fb488ac92fe03eca447397107e6b71287f2b0e40d6e8e770564e035bc88069e0d83)
(k 8 20 0x6a56ab1e99cae176692c14eeaa42a2af4c461a3b4af1a07a8a52c4b068f49266314653a130a99d2a0f0da32781d132c88caf9a892441e9209c04ae3d1243c32524a0e3701a293899d2a571cc68721186a24674f0f0e60c1314d2d96953323506431c821d5878642a1a4a83c337507fee29d1305466913390c1e9620c3cee570c949281912cd089249e80c049e2a4495d9a37338c8eacd0fecbab09808789e6d1b8e60c7c5f992a0f27858940de36d43257128cc1c1d13dd40b394a84c6629035f))
(k 8 15 0x9e19066bc5505e7961a4f09e72a671c90d5e4abb728180ebe7f02f30e40c926a0e40d3c2792a284625016ea070601a94ae67418c8f83d198182c2785894fe3d1909e1625835a89213c3c325599caa0f2192819fc352c03fc160e02d7cfe2519068250350c182fb81f207f99d2a07aa995e550c9fdc9eaa61724aece6af4a819284a1941b457cfe664500ede490d4de0b99818628bf61f503ec6a6f218182c640192a55142381e60619831f29))))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_bb : ClosedState 279 (0x20600500000000000000000000000000000000, 0x59040a88000000000000000000000000000000) :=
  (br 139
(br 125
(br 116
(br 96
(k 8 16 0x2b9c92dbe9545824862f0a8e2ea113709227aa844695171785815630c837f8b99c112f0a81f723cd4650e1679688151d4963287139a8754db1b8c3f313b69c4dc129c56e192b8b9e44ec68a90c23236742e5b45924bed4f417ec1535128571a9d7346eb70a97b184b12495b45b0ba74ab752f3891ed4cb459d4224b508c838331b885365b044ee371096e0c718720c645cf2065d24a33151bc320a865d419111c88cbc334303)
(k 7 15 0x1d798d199d5164d85c4d571d5169107c99c1aba94cfe27984c74924a02abcae2e03ec8cb5b705e27107dd6e4d192441b27ab993e1221825434288c36139113abf0d098ebc8385e60b1b129c492e34789c26233a9367310436bbe3170461acf5b98c3257395d474b6065ea1))
(br 113
(k 8 17 0x12c0c83453a84f3ed71afcb61a274286c96258f4025b0d81ab4ea21836ea6500675338286a29785fa97434c21b259d4542cc1ca605c0a8a1911a1e7dd42a412e96c0536b44190701c0d2c75048840a16e84420c81443da59814c22162b7e940935814924612fb566c52488595220e6d04f37096c5c12353781c0c357c0525871012f89d166a058275d924e2659113fc6a8b752588a670d83005760b215761b172d92cbc750f4068f0ea2cf21b7e153f)
(br 172
(k 0 0 0x0)
(br 110
(br 102
(k 6 10 0x7287fe0908a0d6e15e2ab5bb8e7cf49f0093eea088b6267a8a58d78ee1a9e8d42f13d108262a75106ea2145ad0bfc15010d)
(k 8 16 0xabcb189bc5513d462bb39d781e1a468c2b5132395421399548e1e13d55f0aca04fd7509814356a85152a465133f81e729a01a0a6f0f2483707d402222703c244c04a85b2267f034ea07d9cefc5e9350a0d9e275604412266f0f03f4482ca2482605089283a1e0b8680d078b924bc55142f01fe39178544432574185b6347864332ec088785442a609b10221e5520c0a1110a9b6e782f6338ad4320e6e04f3317484f35d1d422a6da096c81fda9996ab5b719e8156d1c83e616f2d76ab6987f61e36aecd4ab078e4bc1c040f15f61524812210f133b814223a8c4ef062f451f))
(k 8 19 0x13a8d1b975ca410d9dcb643454280c1d41b56e31ea288d4e90ead0a4a2e1e4a6250d0244c7422211ac29b55a37b8beaab2dabcae0d1253e9d0ebc86d0d3a8450608811ab07928b818a61701b3f84406b60f17ab2743af212a97218baa43aaf25719e6142986ab48e828aca0ff87537194311bcf86237170d18cae229d4323a864345c4e063147503635a8648a27e4118bcdc2f51d36c17ab0bd40796410d075f04d76ab065760f19f0a14451d254862bf350a2e4a1055a7113abec77cb61e82145ad2080c3a1a1d4ab3d0f42b1e876b434628a859f3f)))))
(br 113
(br 120
(k 8 18 0xbb428598082f1cfe924b0329691170432d34c6cba175d808de0586c1ea009ac367708c1f20fa874865a91af1742e03196108c9adb0f45ab38f1745a4e1f90d0a2e90e845532a1436b66388f2d63e79fd0a92375d8097f249108c566434a96aec49c72580c6e0a2582c5de501fa86375d8c8b35d995247e08e74015501ff1fd94c7123d40b05cf1383d4b5235e6a248cb01ade38dc03d47492965506a0b2480a496780ca968921085874954b17830ffe2183ff90cba651881675ca5a850d808050586d2caa27ab845cc9912f)
(br 102
(k 8 22 0x258961b70ce8360b0292c5c3d0111b343a1b259d73d560d0185febb5881605489d49c7186aae2c011e80c02859d43d01ab096162d3ae780d01bb0a49d162f53501442139a80094c88d42c9603016b1911aba8af31aa6c35160843395b8c16ea0182c321b2217b92c5e0c2a05fb70ac442cf172b2da2dbe02e685206032b25a294585c075e05c1721b1084126f116deb28a0850e0fa9bc6b5a7a030dbf16c4e731d41a0b2d86c1243012597e0d4169b3d2f80c8a1a4b1d017569b08c0a1a0da5a447086eadcc5c298b2f)
(br 108
(br 183
(k 7 12 0x210d028de320b0e8fe0b1bc16079b5abc8f18723b44840faa2c1a67c3828643c192cb8859165243a1acf086bc870527466fc6d938841e4909d6621af3ab7f4121fb97fe8f37884b21d5b6596f81c3e2c34326a03c623506864740a8b2f)
(br 93
(k 7 16 0xff69d579640f92a90c6d27c625f0e905141d03a750e1aafbf10fa2b303e403ef441ff210f03cd627248840f3e156e9751e1b0102cbf27005ac42b3af0de17b9afb492210d352742489d34d621358327566832f)
(br 192
(k 8 20 0x2cc6f59add64b35ba2c9f1191ac320b47388af968adc8e71210f064b20b22b0106f28543206a594d0c0bdc059e192487d5844e4f89c05d98de607d9de22705edbfb3c2496d3e21513b3de4a61e52e0b0f2489f95422843bb6ba05c78080e593080462f6b8cbff2b54e0e01479653e28b248541524948682f7459ac2a326a1085f20f21a7566b24c21ee521cf81cb6270348a431dbf0be20d00807cfa9c3b3ab3218c91601f61e2e8e96c04d435272f)
(br 201
(k 7 14 0x7303e50e7f238ec1ea57f95834a65d578ed14b20a2c88f0e21d10ff2ed1380a0b87309bd06138c4ea29008744f52f9d0a13fa2ca60a07ff443d7e2f0e8a827981f21e4b284543b2a38c1ea03fada33c8b3e0fe83fe1ded2986d161e049ccafcf336aefc1fd8753a532f43)
(br 210
(br 57
(k 8 14 0x591095e0b3a834d643909a8793f87fd1606404a64da1051240f972cf8143c961b19227350ff817b9ad9e6a2f03ec7401093b6191d06ae81fe61c0f903ec3c1ff53a0e86740297a1c3fc8c4ea0d09ea8304834ea0f53504ff9a83917455477134ee836f03e45788f1010cd683fc8382c34ea6a0026a8337d683ce544b2f86cf20e878bc7f01e1af24b2ff89f2fbf92cb6ab33874f32a5a914b2013789f45038054e1a00a7cb2ea128b43)
(k 7 16 0x35b443cab3e8b085125f1d0540416b50283fe02bf93ea6950f22c3ab600f59d108156c1ff0433e050f20af871b541a2d6e979204f50d38804d48a5981ea6b34484450682878350f2d92e0c03d53a07c99c3f9684374043a1e412d40f52fa0e84a14b1b11fa864f93e1acdbf))
(k 5 10 0xb144858cf3e1e550e86c1643455a887450d))))))
(br 90
(k 8 16 0x3d496753f8c4530630964646d89ceeb335870b2b4ea0bb3c07aa59d60da287370d40549c5e27b85d2c4616b170d785b4b148c47112d84eebf11ac8141ffc3c6e352088d6e2f5f9d4640a4a1eda5599241f981f662f2301ea2f654b7086d7f5e033da1f71088c52994930a0d4121f72dc84475b2a118842332dbb1f4c4637509a62f5729a842c20bdf8bdac07d45e27af68849272c88e86838160c46e7102854ca1e4a85c0b0602979480e1a62e7694d5a44cb3eea039d46224db8ab9f0b8de33d6ac9fc3a2cb2df8bc2137c186a280a832d80b2d92506ca96e15f80ebf18ba83283c718e61770488c617096c5c6a6f0dc820e590d03)
(k 8 15 0x6392c4b0f2aefc2546e1a01149243c208dc3a1aafbf21b297e04f3ed71a0a7cb6bf0d1386c27ec7a65915f9492cbc0d0081a010e9aa0c1d4881a83c64307407ab138758eafbfbb0598e364b12c37b92c3a1e3281a1ff0edfbc8a86ed3869bc4e730123a6537a586c8201052b614a9caa4320c88757e1b06d2de4bc0c533441ab65d0d8a4f2e301b565b2e94cf216c2f921b8eacf2fe1b14a2c3b7e10ba31641299756e188567a8514d0a377503a0f17685ee1bcff6642594e8684e7929bf09203c4932b66079c1b297607890c770903a8bbb4282c196ac0a439f1b752447a6521a2c67fbc94816370f286123a824d38b050d2f45)))))
(br 109
(br 120
(br 161
(k 7 19 0xe3339c92c5d2207d8c22b13210c8420a1fec2f70ffda6676d18814846d6c96d344d6102e1b6d6ce7865122b01091171fe8e409b1f3cc23082b182f7029dc7702b1f3d8a1915a6a242ccf00a9b636c8629b6626a5857f8845caa4d628ac4e6f393709c560b64b170f9dc152e16cd110ee720622e4737f4a24322b1103)
(k 8 17 0x628187ee2326b18ad12238e55a438176c032b21e240456934263925908040a03af09e64b1fe42e131360e1b6304864170bdc920fe49a260225b1c26891181bbc4905b70560b7f58b3d56195782607891d9a7f018da4448d2ae84f33fa5a144977814fe1921839af0c61f991d432e0f56027f1b80c6c0b1b91c4d015d17e2054491c12110c9fd2c1ea0424713c4320ed30afbc07051e8092cd307cc324b02d780c95840e9acc216370bc56e03154b33588d6e3a1f6303f1192c4c3f1739cb90c5aed13f52225a44860b5e8907fd7698c32910889813630887c5c0dc29743e41430fc5a2bcc2e430488a4c061f05012f))
(br 122
(k 8 15 0x5f91608c2249b518a1d30d586935120bdcaa020e4a0be2bf0783cc46063304d0c925dc2634e84da4d01c0c149403bf004cc54b50756303e4730616550163606aa83c23df9858ed4168902864410ddf0719819b515839610b0260f0b83068ce84058cc0fd6ac34332a0848c3c0b0c83482263a0e81f207d8753f8ac1b06109acca19251943c672a17b83603b6856b318ab52ac20f6785275268344b062652885063305012d)
(br 166
(k 0 0 0x0)
(br 112
(k 8 18 0x255961f8898e44f33b90c47110cb2403e69cca4909a1465434a993be1d0d07411b287434735e290c6260f034d65e770285452f20d8f23a0883a2604c946e2e6f0790c66ca2186717928445c522a060881f93184614863d1070a0f8b09fa3a790bcc60e83ff2a0962c3a7f4307885216558c5e11218bb282e1be407cbf8de2c5279154508a365b156365b0bd40bd41f2a17b96c264329073f873099281a2b188bee06864f403f2623dab457f1952a453f84c6c862e33b8c0e27e85ea0dca83cf2451d10cccb4032d81206918c619228344c740a0f0a85f719c4c0322b8c746613cd5ee3056ea212d84516145c088421113078540a1aaf8b3f)
(k 8 19 0x991cd617b8acee2324abc861104814648b824342921a2ce607cabc0a4481f2730981e32a091511c2a2fe4462289048840a44818f83a290a43a2605249124903e4542bfed40a891880c7edc1c6d7c60a230fe8b92436488e81f243070862e07c8740c94b60740f921c8bc8430b88adc17634480c01a185d6e231b8c8147c0150c7c1a3384c74b4bc170e889064f42c6302819426e3e1281b421f21854b4cc1d58a6e26d56772f985f616014eeea0988818f80a71a6816e326a859267210bc442902d6a70ba8358ca125132d83)))))
(br 120
(br 166
(k 8 17 0xc9551f9aacc2e558250c733741f1fb9ceacc9d39a180587f4d63a8d2a8aae6431739028e22702956edc643208936e186dd8c121f896e0acf017ba2533c1a743fa094b63f568f4ab564133a745c3381e23f5b7285dc6534e8e8981f92d8867e5d23c430b81e2132b375ace1052e8fc417c8b6aa188ac9b0a1b0ac2f95dc907c2680cac2f30ddd912b65d96c5e5c443945ea2f8b7482e30487f55605ea17cbc894a6865d12756131b38c0cb74af3a9359bc94c5320b3cf2261b1d2d)
(k 8 19 0x309cc9605669bd4a375707e64b086554989814960e331a43428fcaa0b2e9955a032ba24ee6b14cada51f8952ebc65830328227e95c6ebb3996c1625896060b3285fb029956ec629dcebe344165aecb6aa0598c322b82ce419111683931d78dc165bab258d90c5c3085a0c8635448241b29846a531a0cfea0d9f8252cb3118ed27ab1b64b35b8c825062605c3fa16d261fd048586a0704e6968e85d17a8b62345ea859da7174ca2711adcab2eb34481b55d38c8da5d0488c14018b9741bf08aaca5d118322474214742c12070181f2254b1f))
(br 116
(br 108
(k 5 8 0x664906d260b6ef684c1fd9d1d00bed9d0d9247c49398c973718746c161f17)
(br 96
(k 7 14 0xf101e31a4e83e41243190668d9d5b85d660b631adc2231e8dd6e07e5569d0380c6e3211864ae09398ae0babb502e0dd403e5cc462ae34ce2e43449c831428e45d6a890c93d4bfa0caac7fa372189b231bf22e218864fb0b88ed403ab4eb3a170196c649f893d048880606a0f1768c98cf45b1fe89eab729)
(k 8 16 0x121ad7b7f53627d8649a274df36acd4492413148ff40cafc636a2b5785f524f4c6a1bc22ec3a26cd24a7c9b18d4a4d19398bdb8b3633b8d452cd81fa350d15875b34ea4c569f192ba24f421869359a9f090161906a244c862d96a194488c4526399e82faadaec34250d949ba87223b4d60fe88d6e1a1b149ca0b4e898ebc838bb07679c436891397643111484e893d26c2673218a4d6cd2bc9c94890cf181a3901fd2900f36bb5286bc9961cdd8346693251d04f39b5581106a6cac65ca07e5cc13cc3ad921a3fc73c65b1703)))
(br 112
(br 110
(k 6 16 0xad5795d9227d44fd1d03e5c20f1aac1d533a9cc3fb0884c0a9757d58a5061d04426dd0790c0b0a57a992a289ff20c3a1aaf3f)
(k 8 18 0x7e6566d58be227a8fc0fb3992b94c9718e426ab59dd83cbe18d1a1f8994945b0c95d1a0fca6c72b8ce76e4a6303d95142dd5b8cfe145a11a73ab0791acb252da282607aaf8b46c2d2fb8c4a6543214cab31f894465317ea4694c94048541cca635f15c120f4505ea3d3f0d07a6d07ea1a1b29bc84f52dd8c0d035f4180d3aacc24c6834508d3cb8c1e14942506a34fc4c9d1f83c0f1290333a0bccea4507a9b8c9d0543caef25a3a10cb40e5d1f8126b0989b2b90d96790d974443f752b07aab3b8484f1378add4341683abf5a0e148f22f53591a09ab3145034223aaac0d08bca290c630699e0ebe6ecd9f))
(br 108
(k 8 23 0x6707c87f6e36e94cf25b498941f91582f30287ccccaab01f707e507da0fe99d66b73b824ae3a0e9487e28b0b673115061fdc93284a654989ea0fa9d4125709ea0fa95c120ca0ceaa65b35ed2241fd13918460a3c99c3e5345a4aa83a27c516cf35598de8923294460a0144a837929a2cbe921e2f87ea5315894f2e507e4e52faa8a7164e8a65f2de4948670112652c627ed161a0533274ca253748a65531d131cc966b4192439e4b8d06490faad549d7186426931d171240d0c8ac9d1ded14c94136543)
(k 7 27 0x1acf41f303d4e23164ab422092ab74e4526f1a9840f5218641d1e7702a0c46e96cac59e3706802ba8448609252e8558895c12ee7a028384cab0d0647a6332aacdd146603a1eab3d71886e5558f4268a71a6c35ba7e4b))))))))
(br 151
(br 125
(br 162
(k 8 14 0x2291139e9d54231a7171f9541718c5974471f834221727c0a3d8ce26490714c362c823a835a43c6e7d0390713fc6e1ccf96cdc3a9b86894fe2d3a4100e392d8645e9cbe03ab63f06844921e628bbdb885347338042f8c8240eea39068ae491101ea064fc0f53db383ee195d53e5d06b48ca8b1fa480fe7167f27a97594e43a1e07e250d834e4f61d0f0aeea321528d37986c3dd25b11248b8430881f73d83efa443cfa2c4e07090cb0e004ac7a0d1b83c449115b0b87e0481436d211338ca92390f13bf)
(k 8 16 0x49132bdf954068790da41906434225748bd82e04924454a03e43e2c3a491982f4e15ee2e8b3524a542e1e1308bd8698cfa4a05071ec112b86419078b8190b81f99976c321e1a0698d6e277e2596c6e1e1ab5318656ed27d17e1a820e7f5f06a110c95dec03864b62257188338713864dca52bbd8b954318454e6e01126bb012d8ca5b0492d544a191961d01028643c1e2c0ff60e025341095747c3d844aa1b3481e9a5605f2b609cf8c4ba7d2a9a4f438e2c723d3483cf66a318f621b3b8cf463cfbf015c4dc4a2185cd25d0e2ea1f981fa6e01fa6f5607a08c57103fe490e8942e130943d577e7d04c6ad2553d0d3f))
(br 117
(br 97
(k 8 17 0x259f935aa10e7a312d0c445989681eb67e910b66baa261739a154235a18cc3a4701e737f4290c3a622691cd56f10c526d352b25658313d23b55a6158873a4a0e0216c7c432c43cb40043c17078f9e92a4411adc961ffdbc44b20ed5b509123086b257118d46e4b3d3f0ffe2302286575b9bc3fd08e1c1fe7d1aa2cb40b45cdb1592c8c44eec5388f22d45db8461108c3ce2de128a838681582e9d07fb89bc94862b8842217bf084e6690f45)
(br 90
(k 8 16 0x6a934d21d19afc331908e233e88a949eea312b864b522088841dab6a08cad36370e835118785c3a131641a99c3c32460da1e1307b9f4474cb4c5189c4d62fdac444d8b83cd21db710c0f3658cd0abf13eeb3588d64617b8882617b72b1b827d855420f4d96c954a37349b60f236f070d06f309c4407e9081c17fbaa14ac17f988342d0e71a1894b1a5a13d4a43e3f0c8786e7781f6b61f15394527f177102d1f87c1ee1e1703fc0f9035a491570edb826d309fb2d3a84453195981f6e5601d3d0e110d2ad662d3101f9d887ff560737bf45)
(k 8 16 0x9a36d6ed67a1d4461e1a3708e1e4d5b81e1a211ba2b547110864da130de22b33490cb72ddbc1f50df1e33353d0de0f0c9e968f21f52b8d4ea7ec76c8ae433c87ee3f2d4d04457990c66172510c8e1f985cb41c470d30e19173790f5404b30bdcfa218cadcde5f82a17b8883f34dba5bd6ef22541f52c8d43c2e03c2e4a5b3c8cd0c173ec39695621d5601112c83ea353d589f86842072383ea148fc2aa78752b640e2e6f4eb885b07d40ff0f3485edc17a85d0cae11c220dc648e113d435b88e1f5bf450675b4da74210d273db5b0f1577ea11527d0d143cad9f44611c420fa97f4a51287404ab228688c3cae0089446865a0afd508650c075466a656b5)))
(br 121
(br 162
(k 5 8 0x7c82e607a92427171265a4155378aa5f11d74a70515)
(k 8 16 0x7c7e15238cc071bcd4c21359b19c43f1a9d414ae09454690445cde150a13d1896b5482aa5605c2a33599681519accb494218bacc823534b775408959bc6e69219f8280a81c943f34aa34b4826904c1d1987e63098969a51742b3490661d21b99341f219a493aa3f04b0e67388c611a108e1be545aa81d2515198fd665a364553a08e4a2a9ab3c75d01046110fe25491980e5707f4923aaa1e98c051588898222b3a92ca6559ab246f138ae81c3a7f2a92861038de3421d33150aeccb435348544a332342e03a4cc6aa8737accb57c9b0a866250aa497c248aadd7415199d414fc34412e8872ed0b7462b32d0a88d07dd665a375f29c1f3209648faa07b5))
(br 113
(br 120
(k 5 9 0xb3abb4b92f426d0f42fc96b1d6c2bdd0b456ba0209)
(br 102
(k 6 10 0xf43437068bd42a0696c2a8a01029bc9e63a903a854ea184c2e9213cb21a069baf8dd135dbf)
(br 162
(k 7 14 0x1d4090e83fe5b4a0e94c26492e9e8de0906a1d945f1480e016fa84b45f41458378854a1d012f968f4c41aa65b219e4533d459161a0bd41c423100cf8532d2f8143d0d5dd307409873183ee2e8790c0b8248b5302d59e40e8498c9e1a291506237ab05c3a63131c256fe188dc1d0901d3cc61abe439240a5b0c84902ce8845f9f0e87821492f8144cc6152dbf)
(k 8 15 0x961e632181324df86c9625878a8863d6e8c697613d0d8ca19071891d5457e964421b0550ec69200f3e973d5286c6256285ca190f2d90c19ed0076f07d43c361321a1e941427d4f4a6650610f50884f794c61b5d02bd30f3a8d4b25f97f3ea51a88f711ee3279188098eb27a1d4d42e824f2b735539ea793e23789849fd550292407d58aa2d4e0e0de66abf59b186956b20fa9bc3f90bfc7501509e81c2eacb68020c924421d69839659ec2026433d038859e120540eb2133781d212380a4dfda96831a78ac5931e9868479b148d4abf6f0adbc9246a532db874612b42f7e370e8c85bab0e8dd0a2a1a6d02a508b4ea430f093791ed4c60e4d5f))))
(k 6 15 0x234ba2103fc0ab126b3c212ba289c168667f0f0b4fe1d195f1e976fd368b50924450b414724fa7)))))
(br 155
(br 121
(br 91
(br 108
(br 162
(k 5 11 0x37a38c46f310e97ceaad07a88e599544d985f2e8c4ad5e2e930c4561f05)
(br 192
(k 7 15 0x1351a0fea3c8e0f9acac4ef089c2db15a2423660a89e24565d4eac8451e6a1387f18d6934cf125d4f0c496db230acfe1f188b85b9408ce8e43936b653d6e3b4490799bf26b15ab67c3f32ea3cd4469544f9a312e8b80837c858242ff3a80437c91dda230885fe090c5d5b411b7b508c6a1aa48154e9ecd472a511a4cacde090d)
(k 8 16 0x5ad59a2b42c56311d4d48e468937816b518888b2054791c47816bc8e75059f81622029bc2ff57b34ea39046dc753523cf0ad011a988624fe958e4e96d82e053595859d56a470561231498620adb24cba1b1af345d2b19d243109e24e0a1396566a53f86207facd9c111b090b00d598485da83f170e8ccf66baf06fd5a84814de3123ba91823c44d4b293028d959568c4d67b230b0f6468bb557c4e988f15ac4cd15918a1b12705e34a17ad02964561fc7e98ba27c85e2b13fa3db4d6160be207d5b41e61d479ac8e2b0ac0f535010d4118583d52631379ac0205af4d)))
(k 8 20 0x5f2c8c447bfaa4aacd251b81b3c5f3370a7ca507e2a90ff67511aac2c0c7c8a27a544e449987486950f859d4020357806af0dd31535e0d1e80c3e25c49a8060d11876dc927ec701fd095ec0c1b805172388c1f60603f22207e40c0a50a5c48f91401f905238f472cdd3054f611b717da24961d3f3b0fce109fa2501f2b2c8a2288e13c4ac35158e42c6e2238c161face9e862450d0cd9cfc9f159b44a1b9b44a2b1127c357c3f0e86c55cc47982fb1643dd30b4f834fc075be9129bb73c0f50b01ea06b51f4b0b203068cd6a9f5f0aa8e07a80601331fc75d1646d67808dc9a454f834671168cb2052e9251237579fc587fb2e8acc7258740c8a8b69))
(br 162
(k 0 0 0x0)
(br 99
(br 98
(k 8 19 0x9f518ea73fa3cf63b3d0220ac6163d9b80f50deea72e8d53cb29b0020a35139d4b22e53bd824971d05fd39d39cc861f709dbdbaaf4e85e6933b29974124a0582b410ffa9cf61d790ba0b9b008246ab10edd47b03c44e7f478ecf58e371f0307cb22764aed9e0340c56babe02e350481fa9b113a95ac4cd0d406277b2e8590a6eaf0d4ba3b028686cfc0500f99d0298c2c4b12ba80a1aaf2d)
(k 8 21 0x5d00a3ec72e8ad6e09032f81f889273d9259ea740a752d014bb1594c2cba9ac07f87d8e59052f988633b2e93a6c8f104818b47513c55a2b01f753b3d0491e20205a761d751891e2c504868b203af01a3b27825d2272791cb2ea490289c129d4b030ed5e27048db1d420108f3b2581b1c7cbe13b8e06af06ae8470157964112c9245c4e090e80501588de3425ada0f45a7502a74921f723c4e599b014be4f093525))
(br 103
(br 98
(k 6 12 0x16155cc4eaf05e6764a09f9aaf24bd892a31113ef61d4eac93e49673f0e6ba1e93cbaa52cb989db43fb86a4765d1185818ba03371f04ae65d5f)
(k 8 18 0xba174442b0b578dc7baa0ad36223d03069d41f7b1344d0b068acea052ac56225a318145624814054d0b29a560227d41d889889cbe9b5d80887ddcc4e089ec671f3b0ba3e959b2fb681808e9968f43f030d00cb25faf2506e021f8acb22d48d78340a0dea1a1f1896e0d1bd4627a17c345aad66b153c6e0093d6e221f71b52ea33d159357602b11197c8f0088cdc169ecf4340b6651837a9b4d27a4d1b808be7b0d02d08b3cf088146ca3c1f303028f83415abf3c0a0d089f8061f7b0dacf03354920d07aaf8468d0f49a5611e686d62050f96858be1b65d079a3c0c8f37111d4143d0d9b35))
(k 7 16 0xb07754358ac440c9a0d023aa0e8f83575167b0043e9b2c94d165d0697c924a690967358a74366f85e7ca7e9f0113f6597dcc01b98446e9f4b12835754e0601158fd56051897c3f1f04427e97c6e341a4d4108eab4b9d40a893f8b0e55f249fbd9a801250688d1a5903d4ce350027614dda037312ae8f81ff469c6e60d33894497b459f81a7b5f33)))))
(br 109
(br 112
(br 108
(k 7 14 0x2ac6197f0e81f269218cc1c8366222636c826e521b6c2e7a023a8157947b9486173d18da89e150466507f98c2a921702868219e9b5bf9a8918d884e7b4793c035e0b80a67348fc1e31abc2af20213e571210d79d41a3dab45)
(k 8 15 0x1fcba9e3307e211130744a861ffc5c249cc8e6913034220a431998e1b08834218ccf58f126734a78578351e0f733884945c541501e2df64874660f7f04207b8b9cc95150e6211533b969c9207c8741924a19284913797b01a9e5d1d42201abd3c2f7131745c59b7c4ba21431b80f10840f94a9250c2ef60849c971082b147b494491286af154503a0ecad98428913918149e252e96c7a0d15874022ecf80a9e8a668f4ba491b8848b0e9753e494f883d9c634fa2c9e222e8740127a284a068b57c48983383404f6feb1458cc5434885140300cbef5e3d0190331abc0a371083d9c2a11cd173f))
(br 98
(k 7 14 0x5269d05d5e43a71ba8619e9f8cb6085122a4a377b3289e0f19d9aaf172486e0d2781b12aa8bcf9f89d4f02884460d579940d53abc8c4a0d5788432f64f009950cc60071d9a2b579d454b4028082a0873e7a21d31f93b12050b03fe3985c874e06370b41e175d1f)
(br 91
(br 196
(k 7 16 0x892a888852605098542fa609f10feb3c2a169f012382416a10a888121a210b9e94205b48842eca01625b66b1c8de421093919683fa4d2a1de34b1286cba061662347858c4020988c0e246e11a488e08e24ba1702859d46f3e651f)
(k 8 18 0x2f89bd2215269ecd26505a021fb353442b10921d03e4fd2244bd9a4ca8ab53101d2e9f99514344911366ef0b88884f4463f8558e1d3d8fc3e0607f4075e062fe473ab4a849c1a5691c04431d2491c42af43338de21138ad5e46130cbd8862e931745d0b0c886172380894eaa19f2d0ab690ed9892865513fe2e051962c361281614ba4145095621b70874ba062484910ca8648ccd5792d3c2e0ea142704874796703e554855d08caa933e053f03a19cd1192405e69d4933e051fd3))
(k 8 15 0x1ec0c42051ed6646114899ac52e9255e21088240108abc1a63df0966508818247e1f0873407f98d25d40188c1a8f1583dce6954480f12105130242162abc923f909fb0483dd9a2103e492ea22c9a910f83dd129b109240306e3828a81a49336bc01c701a55578850ded3e19c2ef6c5668254eaf4d0f80ff7789c270991d2c150e90c7c07fb3a248e49150449289ef04a740da59387e9cba1bdcf60fabbc138e060b8722b116291c1138c4c866f15a240c67134840203afd56d))))
(br 125
(br 112
(k 7 14 0xbe27c043a7a453f659ecbe0349498ea4e022b63124bd8141743fa460eb8d272a09eece8901a4c4c0a7e0640d6a0503d57c139f86c650189cf61b130ea287a746f8924a0c8dd15ed663f875c69f06894010e8941f90943a2707e5141e2638918e6227e006652b1b9b5d403fd4a06656298c462138868440db35f17)
(br 113
(k 6 12 0x1580f535369d42c32631ef2c6e1d0f729bc04879947b2f9a868654b70974b67a04b940f575030b61b0357cf6650f450a10d2eeac5dd58561e858345ea6a2e153f)
(k 8 15 0x13003125b803121d1b879a924491517ee23190733525879f80fb9a83e4d4891475229393d401eb66e2231080f501ea1f7354aa4a942146ee295004d52432e62e028110d4f67c08b8864c53537578940a85c9eeab314ce491c48dda7a1a7e064f462350513ad58a6349864dc49b68240aada4c627a3f011f2bc028dc220d0a8bb8867094b8320a108b87a2c59053a499348a0d2d81381ad4324a01805496289cd401864f49421331f3284e19450e8b9048b0261f930d442af0692c2205628b84b0932a482f3a4a3d93a3e173315a7)))
(br 113
(br 91
(br 108
(k 8 17 0x90c8983cc0e804249a8b431d4ba9d25828e22126a2cea0d35334479d218846785834ea6a6e92c1a2b05ab00f39f159749d048549eb21592dd4716d89dde19472741fd0e964864b398542703fcfeda1604c9e5d090d10842150b22b9f569751e023136c568f0d3a9a9e816051088f660f50a8ff2732c8842aa171b94a6413f8bec4dda15bb4143fca19da3a1202c1437acce8748638a38cd28b367886bc1f5278248e8ac24340a7509a12b107d41a1e86f75d09c23deb41a7f15cf8f2b23f90c7f91d09d32cd242cb30ac342b0b679d4d404b78c91c8c4e83fa4e11fa1307f49c9ea213b4422094c8b3a8f41a965d2289848b22c8d41b3a154965)
(k 7 15 0x18e4b31c1a1d15224961365208dab15d974360d639078c0bad90c1a132481a02c582c0d24ad974362a45974b6ca8a0240a2f1189d5c2b1d336974561625d7875350c9b91c0b899042a27cc821a5b2e9d47f654501792473a8490b0c99f1c560d035f))
(br 112
(k 7 13 0x150d8197c5a2f8fc5a152d32802e53f0240d4e2692671380a2f88a03029fa7c632d13059b71a8fc54ce27a83c464209f8b43d4f9746457f8746a0353a486a338083fe01abc1aa74f159d07a030f43f0310a2dccd42d1f99c9f4eaf8c85a2153a13398e9fa4a18e115208ab154518cfe1d064370d035f0564da280c9d3d0d70b7c5f5b3f17)
(k 8 16 0x458c9aa5f3d81b0aa72980d244e06cba1b9752c07aa0d22806be00c321a06abc9219b10d9f8b9225bdf2d80c1a4f459f9ec7527af80276aaceee61901f9cf3b83675165a2c4fc49459680f940280cea962d06a2dda9115607b884b516e60f5328854945aac1d3fa2cfc6aa4aac8202dcc9206c793cbe273f458750bccfe31cf13a2cb45ea1be42996b9802032ea7c5a5f4903c516ab07a89831244fe0f50340f31881af84f72be9cbebb0d96c086bcfe03028586caf0280605a9a755a5ea87f07e6a4960c806050b58836ac10b3406050b19f565b248eab3a92b124065f0d17a9f8b8ca01bc67504a5a6c5624ad82ebe5d0300292652d1535)))
(br 181
(k 0 0 0x0)
(br 117
(br 163
(k 8 15 0x57934e2890be21f818b29a7135007126723000c49a9c4ce0e99efc66b63391a0f3391dccb5162619e2c061c6ac9a0311914de670f5505f9e8358e06751b82ddc1e0184b5dafcf624d47e2a2f81f6198f40f70faa846fd4587a340fb07fcb3a62ffc0787d41ee1587f55f88cf4ee2d891bf4b26a0ee6b12451223aed449bc3c3ee865784a060b1b8232b0f9141195afc66be2fc661f1fa94f43f17c9a27752b1b8d61a2303116bc1ee0f4ccafbf6717)
(br 187
(k 8 15 0x33890dc1ee1696c7439670765437d85b239e9b58e06af0fc2d3c4203ec8f14a8064d3883dc26968ef0b189e80c0fd8902c7a2d819c884d400da63f07fb38741a8580e2403a5230351f88bf61080407e9a80c9ea2fd6a2127ac6c48060fa88d9c4c05abcd5016fe335f01abc9ea422f87c4b078dd360fa9c2c0c03af2bd4e5a0f72141618acc94da0b4f83fd5efe210dfe6d6a9c81622cf83fe2616d1a4aa72a96807d9c4665f214b6717)
(br 175
(br 103
(k 7 14 0x538cea496cb128f43e1594f9e25030165f2b6587c4fe989b49aeacf15a9c469b0e42c0c16a9f3ebc1ee7789abe850685fe1b54e430d03034735e1f210944204cac2c02af0fc34b2219543e5a2349)
(k 8 16 0x720617c66063d00896256d7e579684a3f5582c25cf48e314f1b542cf015782e24035787d360b21150fe62bc4012684d1712213a8024d0e9283a210b203127a6d91968034c40356db0e95810968ac739eb36dd795e1d591199e12f3d1e852688c2cab01893f08be507ccf4230b1f1122a4318b7c46c48e4861d5b0943e0d3f72818782b030788425150790caa063f16869341788082d5e3691e2678549a166a8b4075e0fdaa2f12680c487ad52681fab2268455a3d059d41a372349))
(k 8 17 0x1fe489c48e07fa541ea5782c8c11889dd1247130bf590692cfcda44a855e0d2502c1a46d54302b394500b3492ef014d8bf10799dc6275279ac58e79c818da2bd43ca0f19b89b8063750abc8c6685f7f2187a84aace0080ce438cccda1f16b549a25735081fe92221c81ee0f97c153f330b00fd57ac826af8ac455e1bed5eb2d511b382303fadf305b54666fd4688a751b93416e6722bc416af1e8041ee2ee1406a3fc3ee08c940f507f84d5092a1a543d330587fa93662117))))
(k 7 11 0x660f5590974c6b1678ba491198c2c0a2502c428a5a0435e2bc640c94160975e053a969a8ce9c708927347832ea0d25150555e190296cfc1b884355e15832370d3a81ad57c0a8f1098c461917ec4356a3d2dbf)))))))
(br 159
(br 103
(br 113
(k 8 18 0x418bc2a594b5dac54e1b2e9042c6b6bcea592f6286d2ecd03f40abf0646b2c834d48c862da84372205a84b619630702cb62da0d22ea01ea6a073196c340d7c13fc5781c3c368305c8afc06435f0a922055780c7a0d2f4501601b345ea6a2aa441d0778c2c555b0d979ca0b06c18af1902df854fc2bf45e830fc96c0541816b3273f80c5d3d2dc8823c2cb62f535418bc0aaa17996267f1759a613d19d5)
(br 121
(br 171
(k 6 10 0x2cc0fd774883c9703fd0d6e09dbf2ef0e41f71ddb97c0b771dcbe860602c620f0b19a9d765f072f0e60f2f0c4ee3f14787d497038043f73557d0c1416c685ee055d)
(br 99
(k 7 14 0x5a0700d6e2e98d22e6273355e31829d83f1a1251c4b21e1d8bf61fec1b0f58d5e7303251747cbe3f3307e41e22e481f601e6896be7175104020718914e20f0d1e81e262d2f1424e0d07b2af6133514e07892942660f1d)
(k 8 14 0x1aa3f0041a0a1d87576065f014232f87d5df5e598160f103dc76a111a06710eebcba5f4adbc889f511fe1f50d4ea57819c816af5915e3554bd874264645351980d5e6aa948abe54e25d0032e97edcc760f700cbb1a1db70bc54bd9a81f97111f785a45165fd2e07119c45f33050f05a3f0b47ec635cd16e3083c6792760b030bcc2d9168cc1c8de6cb4a9a91406e90f1925f5387e967fad1685d783e0598cb48a0319ae8ce132341f907979662d630527)))
(br 117
(br 160
(k 6 11 0x9c228c5544f8a079289c1c2c9296914a7198340c07864d4fc1ee198668d4b29d1a012d1f89f91f8c43419032c9780631164e20ae29a86a593b97b984527f80e036aba5664e5939)
(k 8 16 0x67914c50d2688c393f05e43d30dfa0d2320c96590a9f85b549f0443286331f88daa1150a4d4f9289ba63d198192c4d435b27e236aaa83f40209f142a8aa320b0787d40f4317c7e1f0fe613468782cd41ee0d07d4d66a156d99c5507e419269a98714ee5908b9aab2426bb2f92c660b1f8663f0d2da9cbc0d2d82c76c5830cf0118879cccf539a8ed8a25c1c7aa72d939c818071667aef30ba8c4442fcb622024d3a94e07f96c0d66722301fab4040672ce4e590ffa27a967142680c46592f628c8061183cd))
(k 8 17 0x95015544e350c86a0d2298d751601c340024a0e1a7f01cb6bc3f11828f40d5b47eea2f9b58a628a868252186c3d8a72065dbf0b41a450cfb07528325a168c4728b5e07a2a324b1c87c0e9c37882d0681ad65e3f318cd060a03c7c26335d0f41c83c4322733b1426831f16e680a868b4260e45198fc1109abce667088abf87486331f818061999c54af3f16844860a0a81f892aad5e5b3f044b734bb7e2be46741888645f8cc543e26e335844660d2f0df2726741874860602c1a2a2d13b221300c348611169784ece08c18280d05e1a430e86c8a390302928b6be9c03ff16e680abd840e07e872060b0039d5b84cbc440b01c1896130460c46db05d53b))))
(br 99
(br 121
(br 105
(k 7 12 0x94911b09436bf8e531cd744503faba6d1686c0507f5227b9507987c31af894012297cba3e2dad17c3a8da14be4b1f209765c5d9e814250faedd44e9dc0c162202d146a030d14c4a414996d39b4ea73058fd4a6cd3c80b1e9741a6683ac58cb46681af99a14c7ea95668197dec01206e9058fd4445d2089d3b8e2d1f33)
(br 98
(k 7 16 0xece10ffa09ed4e5d078748f20a9cb20f110eb1c0c7aaf790341201d5e0ac52255ef60903684ecba4a18c2c2fd9da9ca663ae9d47c57e79fcc7009e826750598e0d056300f779029fc94b4270faf807e8e8242207885a751e809630acd3f)
(k 8 17 0x1aba3b00473098ea5496532d3d81e24e8069608ab43a0d3ad398e0d4eae83f11394c9629d598cea9d2d3d9a83d66bfa14864e88e22d08da4caf06bf94c29b26bc123a5a1f15a0e055883406450880601b148e0fbe938c3a07886c269c4a8eaee3aa3818055e050689fb4a9e69c023f6386c3e0601f60f94a834151201d7db8ea069fcb4361f613b0f4090322abcc70280cee350d5d250367e225fc7c034f5fcaf1b1280f71d1f968be4506c3fa1d016be1b91690441d094bf8e1f9683dc0b1bc6a251f968449cc70682ae85fb7b0f)))
(br 113
(k 8 15 0x3f4dfb65937e9ec16b180cf691733511c4e092580d228b3b2280d638f23f2c8be1ab6130fe6386de40cb60e869fc8e75035f168b6b107e4fe7ee66a0d8b4be3f229bc86274b40107579561ae63206de4e33f9e4b48a3f3bbf1bce26b06964131906f703039d52a592acf60c5acde068b3500c22c4eac065b190948815ccbce13f82c365d259422594d0acd3d16a360bc70cb6b3f8752205030d791420feadb857f56913fe9a94a60fef66a05e38620775030da09099640c0a1abe5f8ba09731d8095b18afdc6ea298986c1a8a048641a02c9c1a192c91c1ff398245f6508c4264b1e43b123ce694c1a5d3d18e9d2bd49f32bfcd4b209652d0f)
(br 117
(k 8 14 0x11d6d5b12550dfa5ea107f5b032a8742523afc22b63103895782c19ca954bdcc1f8a346107c86a3ac7a727b87ea27db343ea592f17d124a8d66adafc35c6a2d76332a97b980f73986b432f2ace83fe3207e2952f0e91c6f13cc1d2f238c916532548f1217d41a733fa255e3a6a1e0cd2d3ad903ec5f4e5b0f818339a01916bc1980abc8a2bddcc227030591e241f07327d90c8e0656d7a24943fc48ceff14ec333790d7e00d5ee605abe243a6a57afc96ab3b07f525c481fe1d0f3f)
(k 8 18 0x13f71d26551921a63529d45a1041e6c8f818d6774e9be24ba55c71353a0d3a80e9c640354a950566a2407069d584940d93a050fd4941c66aad6c9641036683fa0d0bcc943f52a904ce1b2d2f0dfa0197b34ce1e154344e718940c16665782409c50d36d035786c1ee02c499c0503d486b73b8640de68880605089e59a26af06434792d2f034792d33a71f8a77f0251207d783f999ce6fe07cc5e6739abe54364a87fc86064a0667ac7035a80f707fd4e1aaf79334cf3c8da4c672241a7afe06abd0c67332d0732f10d8a470307da947f16806255e8a19dfc667f7e7635))))
(br 91
(br 113
(br 108
(k 8 15 0x6a6d0680fe82c86be8902834238644e0d07c8624704b78de58848641a5e2fba5039846a752c87f44e130c83984b223965bc56a851e026a4389069ace24719368c44e03f4d40fe89c25540d0ea98970109d6a0e4d3a8deb39a2584c670981f3421d29ae9e8afd3d90cd63102c1227c516d67535334de32830096f36b59f426830d01f63157b6c1a09052c919426713a5507e4d4761a9bdac4faa84aa0fc99c9c3fa034ea6a3b2283dc0fb88e123b1365)
(k 8 16 0x208ca962ab34f4411daed7f8e0e8caaa13028680d41299740d5b14cb62e92cb6273d074344b752f12c4186ad81fe277b0322cb6412e83427c3653270480c4cad41b8c36ea1d06978035b21835ecfa8a00e5e41133287fb37c5e0e963256a65075b04e133d9a81822cfd680d0617a81601816dd7e350280c1cdb5623a5ad90cfeea02c1c06531629ab523806b50c9641d6f1c099182432591ac1c8a1a7d5f))
(br 121
(br 105
(k 7 13 0x7781eaa548f688621afabd9af607e49c07c89d8ecb4983c45a268b4161e4b41b9f4888b1645bd83cf24071747e020d89c2c8a0d2c9d596b55f448265a01cb22c83cc16dc5d4290b5a4e1fd15a0bc701b0a7e05b34b5ec44898348a599195059155e365f42b85760302cfc892f92c7c279abc7f1616e7a711c87dc1f4b5d97)
(br 108
(k 8 14 0xda1657d883a1a892280fd014ea01cf5896a1a23a28db0b12ebcc48ead2ca6ac41a23a28bee940e3f82647139642447ba9e430cfa3c040fb9ed65639a02cf28f7f11f66637a3916240fe89d2a07f56e13ca9145f6475d3d004ba4d8b029d4f3920d71cf32a1b00b5e590d8f41afe471348e8a09cb35ecd3a8247494470160d7f1991c3af607d46a4e3a834148c379d43a932243f131012fac41fed626a052cd788e71028cc3a930b0ff21a453f)
(k 7 13 0x2d5e0d034171a0697ccc96068e912863350c5fb5b874664503fa235b84c8e3f8cc8a0a00dfc4743258cc8b123e448ccfcec47d91466e108e13dd4c256e2bc48b1205118f846054481b5e7f162c5c216471281a0feb840d6a4533ccb032fad48a0b03ea8e188288e1b0ee7a442c3d011285f65858c40f1c0e8580d2c7c03069124533a5c0d5780ccd6e1d4a91c0d05733f5d)))
(br 117
(br 109
(k 7 15 0x1c620d0df2024d0b54199c9427fb796a15140d1692cfc164184c1c9a2696bbc04323f238ef47451180fa9388c8e171201c3e85199c91c31139d4aa6711418fc339a1c8cc7e23af10caa677187405bf90c7c0bc75f8fc660d03)
(br 163
(k 7 12 0x15ecd1aced1fd780f3cd1ac4e061f71d07fa5f138f4348a0726b782c07698cc8a3faf04a86069f82c0c1ee230ff6030589c4d0380e3c3e0e331eac41603610dfa7f01918036111935ac35478908d0abb45916bb05a5f0fa83eeaa1543ee1fe9640f31f881f743ad19d5e9d06a0b01b9aa8ce1f8a1b5823359640c59019147f5e2c80d5f9a891d2f)
(k 8 15 0x2fe240f56dadc556494c0f51d338bf5bc493cc1542d7c3a0130a3cd63f418882c3b121fd780faa3f1c7a7557819781f707a8f358c4447e458911a0dbc1e83ee6f578380fbaa888de0713fdd4bf1f96c0ce48e4180e8311b6c342d8665a199f9eb4c9a5dafc3a33698973dd90712c3d26ad8465a12cf45a4d3f0b8901c7a0fd1fc894311c0b35c18750f88c1a0e3a395b00f341ca92c3a27ed54378a19786233069f8191ecf08c4e0ed308d34060049a5a0d3faf35)))
(br 109
(k 8 18 0x3f81a8a09a54660e670c91b2185f7562286a2cf21d2f24c269d3c8cd0d99c6fbab64bf81ff43112f23a332d035563316874fc3102906391eba86443368867ad6610c9e4ca1f1983934ba174bcce890ffe66832d1745a850b4667a7e02048146f0481fa5d64a380ad61bd1cea7a358141d1411cc2832d5d07e2dd911e0e24db0d81c7e4d41828582f45a142d3f552e814367c960340c0193acc1c162447526b4d3e5502b34941c33844940c165e1781f2670991c9a07dc0f705aaa0c184f40446308583574284f4043283cd294460d052dc7)
(k 6 11 0x7e452580a0d2288aaa43459686c03ee14a61b01975161d27cb6fc64af974de6a910d0af52f99d22ba164d0096e6514d6e251f07f4071299c74b20605c7)))))
(br 121
(k 7 16 0x607dcd4b24562895538bc3ee069d634a62e83dc2ca246a097697904fe691f87e4030299a61750680d2f50af8892f3f078b785f2e8e4bc6a5f29979741a39018d4032f9996429f6c1ea2ea9c669d1a9de24b2df11fa8ba5f9f03f1a0d1984a333b7f164db2cae86dc79742cef127e2200974be01c95165f2e9a482c20b1747e5f33174be3366b944a011c80cf6753547)
(br 109
(k 7 17 0x19123945a3a441a448880527c1ee6ff03e516aa5d2cc1f1683423de194f88f31bc466555ac54a5bca8b778758a910c937340aaf03fa07caa80c1a5d256112c1a7301312222ec88745d190bf68520aa9794e168aa2d9f53e7a2ccc190885e0488b148e0fb6680a6688abc325a5dbf)
(k 8 15 0x983a3fbf4fa2d5a33191680ff9b6233aaaafced35b797e8e3547e2d45a44aa6b6f0f4debf03f4067547733503dbf259f87f91a874b5aa76978352d488fdaa0163fb01b5a54b25ee60ff8cb49420e624ea226f2cb140b470b45b1f9a97d52ed6904624970383dcce1dbf05a3fc50ec681f71bf4aa5e4482f83df82c0380efc67a62bd41a8f352387d42f37e83c4af16cd43f335d9a43fe32f693))))))
(br 163
(br 95
(br 109
(k 7 13 0x752f628cd7e613d184129a0301e2bf399a45433370cc9d0286cbc0700abc461481df84142ea82a20ea8247d16c3123553e1b20a2d26a139b08cc8545904665eaa03c5a13659367d16bf5d)
(br 125
(k 8 18 0x1b2fa84b605cbcfc2a0fd2d620d309d43e450882e1282a113c8f8cc2fc9f88cbceeea790384446471144b1269d36285b793a85e7e1f276258a253507d84f45f1620d35079f8c23e45a17b00c3c8741a533d13fc75089040c06ca92824bc46208bcf217929cc89398f9ad39744153914018ba7cba4a29ccb62a289f455d929ebd84a44879fcce4f875cc734499e4c33b989574fc693999a0d9f0e8255dcfaac24ba7b5fbf)
(br 113
(k 8 16 0x8c7a010d9fcb4063a92c1a1309b8f540e6aaf9baec5a8b018033f458b7942a6a4503a824b12f55163f01eeed3b43ee009bf67403c564aa1ecfa2d22e61cc1f6552f8b978cbbb2084480cf413568a0344607ab2082ae65a0e6fe0bce84d0a67a9449f80e2d05d3f2a0e84afdf882104bd140d97bc86eaf1bd220e20a280d7c4d378041a0700d6fab03fc7f9a500ff55299e867db7918d4558b2d0f)
(br 117
(br 82
(k 5 13 0x2e8b0f8fc3ed52d83dc2a1d17c7e856a8561601890b9a83e8b0b8adaac2cd05ccc1f45)
(br 137
(k 7 14 0xef7e8b2d8a45fafa2c13069fc52a6552d87d4b31a88cdfa17efcaaae07c253f2d9a87e5fbf6a8fd5e890f8a4fea232a8dfa5f3a1520fcad6a51a296f987ddda7f53385e6fd13feed3383f21f50f0ccaf4f83cb57657c5866b61ff00c5597c42f707c8c66915f1226a571848c3e455517)
(k 8 18 0x6103357af2c91cb45b3f0f9aa5b356a4796596c1f61f0706e5e47451fc074b032a45a3f0d1563f6a958ea4b2db543e0ff81a0fb54818ea03cd00e5a4b1fb543f03891fe80d538dfa332f6295c30ab99c1e350e81f2074f25a30ea8cd4cac4b1f8a77e2519aa40f0e81f6a907fd8a6a15895840c199ac2a9d2f0bcc24757552fd9756030aa346e07d97a74b201ea1f895a9c2a4b198743ee0ff80f92383ff4a0580c6ecb07df17341a99b7e610faa34ae5d94c3f92287fc0b2280d4a6b2383fe230f05a3f35074bc031fdf83ec33b127a5f)))
(k 6 11 0x1d1288d1a53950197d563f16dfa441d258561d9d16ea8cd16174be5a196ce1d39af8f4bb7e9117)))))
(br 103
(br 125
(br 96
(k 6 14 0x122570257308c686c065ea141962cd55914062772c6607ab855625733b87fb1a39aa9789b3d1b98446118396f66ae1fe60decba41)
(br 90
(k 6 16 0x332f6fb14e68508add423f41934fe058346e06451a66302adc1c07753f80c5083974348ad21cc0c0331838dc1cc8206072b1b889fc1a5dbf)
(k 8 19 0x14e5e01c7a965553bda4cba03474668196b4e8b29c2f50186abc965e09eab55787fab72a8cb2ab7c350a755bab91fe12dcc2a23c526838112b62abc1a2a8cc9657629e9cc0dec946903c5f9630a5545d582a5fb99283f2ea3b8060f38954ac163711209780f7310a5e371103fd25752abda28737f06e96750ab4a2c13dc965e73629a95c344ecd0cd0a0f0a8e2d2165f9b8857b0a89446ea7a429c42a414a81a4137bd884a4695d2a1feadd7e0120d68884a19855ec36060fcc0b7301fe692b9c5d45711452bc6e06df9cc1641933f)))
(br 113
(k 8 17 0xbfcfecd0bd2d4e1b20974149d4750527cac46630b03f46e1bdebc1e6590d8143a07e8ad2e0792a1d2f03ce9403f6b57e1a9c58a1a752327c82a10dc897e2c83fd8c1c0706a07cb2c8681af82d974362a1fdd406be29bf041072c9ac6e7501af8ea2a1e0dee55ab3180c0516cbe06ea019e97a2857ba3c2a160d9b804b27506e0b66d6d88bf338350d552b669e81a0600efc5e8a7e38a0c711c40e2f306ae396593197606ebd2cbecc060bccbaa72c8ba03669a8965e613dd5)
(br 117
(br 146
(k 6 10 0x1b968fd845e16756a91a6eb74d1183fd5b88c3f3030b03cc9a035283cdf1468c2ce8d2aa754e3ebf094fdaa2d2f3d)
(br 160
(k 7 18 0x5ffaa1985fb14856fcbe53999541ee1fe81e9658d0928b455d507035a7255881e1851e6b07ba8494b45f2a8bf547f3f4d17eae2f230ccbe5917f40753a586ea738868183fd17829bf2a97c5a0e4d3582c6e0345)
(k 8 14 0x3a5c4503cd2e83290ce37073301c7a4d22aa8d94506b541f9adc1b0a12a0ca4661285703dcce7ab104514fc3f399984607d8d5062f2d0dc7faaaa2a83f23352866376cafc9aae6a8b41f98333d4958b717dc4f503ee5fb0fa830bf9ea0c7fa1f83cbc4e0aaea3d1fe844615f8cd764d755f87e60d08af81f7550fa94e1f1997c7e158fd36aa4b2f771069b539c434ea11233f0887e6c507e5fd0086b64161f1183f35b8f5cc8d07eaaa3f2583cbc4b03edb24d2a88f12cf5de66b252f8fc3e0f73500f15253546e2f4b5d8cc1ba58ae2f5b88815250d11fa2f339e83ec1b8685e22be0f303)))
(k 8 15 0xbc4a730ea349a3d1a9cad913a344511aa9588aba06829680a178af7068bc940c12aac34c61baac66750d81af87a7e290be0e231e96df83a0340c7a4d250ad1457a2ac4463d07e2e3032f017c83966dcd75e4a4b1aac4463d2d1147e9c418444637069f87f92d0462d07228298c0bc263e7a1b268df340f16915064d5d08f3019291411d78447a1d2d1f8111bb7cfc110296e6976fc4fdb347a030898d221d11446030e8075e1f17faaf16e69783e6605e061111929147acdbf13407074e018440a1fc06c6394b4063d934880a3e9b25b08cd2d2a8dc7a031f84411cb0f92cbc258524b1fd78adb2374d1759a220383d53b))))
(br 113
(k 8 20 0x4ebd815220fca550a550096cbac70d92c4ffaf8b43a8b31c47d8cb030fdd6a29899eb1de414dc3577654bcac4ba5b4513f2132d9f89d7b63af8b4361f86b631fb98ea2c777e0ff81ff38f1c96291acb4750d30d1bbc9d41d1607dc5e03836acb48a0389f207e97ea325974b27f0d3a9140c140b41f22799ec3fa13ce85162631f4c360dfa609ab3580e0a132d244d6be2fd8ef24b2e86cea5f03350f)
(br 125
(k 6 10 0x4b13f6e23a9a8cc5e01e3221d0d08abc3a4a370f9260f51f9122f03c4d40d058b03fe17c971246954bd8a6a08fb2fec9e63fd7703e4aa5ea19d7b)
(br 117
(k 8 15 0x17dc5e1d228a5420fb9222917b99222f3b2a8e61ff0712503cc5ee60ffb1473bf07d8fc3f8fcaf0ff63f07b8059a4a5fbf0784a1f0943e07b90b4f1a2c83e4aa5f3a6c8a4bebf0ea751a0f0740f3079c41f66287a8e11058dc9a0f357955cc1ff03f20f107c80e8cc521f57707e407c8cdccaa42954ed3a0f2f1304c1e5503ec07a9fc1fd078fc3ee158229b03f51e2de9c662db1c3a8e7a07d4ac0cd915a3c0f0fa8587e03af8901f8b9a75dc1e14a3437d8a4b2e64b07db954bc4b0fc5507ca9e74772a8fcdee6038355e032517c7f7e33c535)
(k 8 16 0xa41e29d4ac8874268b1687c02ad9e4962f9d45a85718060fb38c3e8b0509c981f05358743c71c897c076c96c1f32c8fcee3926015892a3a2d07a2efc050192c054480d9a04ca5df9207f80cae0d6682db92996853b92cf201c153b221b459782fb3180ccc1782b343c0d1e8ad2207c84a3345e23e8b09978e31f07edd16674e1b81c052281ee3f3384d121fd15e45199fc162efcece235))))))
(br 103
(br 171
(br 121
(br 162
(k 7 16 0x1461c868c52e28c9c72563d17c920b69b8e8c92392f8da7401cb1223eaa2d0aa56318fc925fd016752a958c74f840fe4eaee390eba674818b4ac2b1db2c2b4d818b42c75371fe82565d180cbb2b25cfc5a7a5e03f4a142e99425d25488ba7a031d44a3d01872562e85cb8561e818144f4e3aba4d631028ac0227a371)
(br 158
(k 5 13 0x10423f43655658bfdb5be610584d420fa30dd22be31ae8f81fa559fcc65a02cc2ba5fd5)
(br 164
(k 7 14 0x1773aa3078012f056f87b26c94cd764b209740cb72dcba06a15f26dd20b07dd25364331a8cf49b030bcc0a59188ecfc179584635178ad245be98bc147e5096e25555f318bfb1c8acbe635d2d)
(k 8 16 0x3330e797c61d51f855488bc7c9a3f0cc5e0a16b7128a78f4db3d9666770b188770ff49eada35a3cd40feae9365f47a8cda57b701e6772c9e8dcc20616e332f2183fca16496aed0a4319929043f8c55754a11a8b5527e561682fe8ac620e2d219283b07d83b1b0f905765e43d50acfc14138bfb1e89c7c66416d1c83f0798e4ac2fd482e95d8cc5e22b0723c3947f4b3c3136b2cac2c0c192e7aacf19b68f4d50b4f8ac1f88e29d3d6a98cb57407db3c7e1501e0b1f268867ee91597a2d425da301))))
(br 125
(br 110
(k 5 7 0x5710ad49a3d13804bcca06aba2857314fc19142a6e15a7b3e02450f50aac02570d3f)
(br 116
(k 6 10 0x6f77489b271ca8734da0e1066a5713cd8184f6a4a4189c4f310906ae13cc2f371c8da2fb506e5b93dc4f9f06050fc8ae63151f16d362daa4541f1d5bf360b5720cb6715fa6c4aa12745)
(k 8 22 0x6a630690c0d6503250821b1ba143ea5732a280e272e9942610cbc261e558d4aee62a59a37ab2e994e6135b2d6cd7c454bb7c859f0c48a9f0d01f525f5b0ad9a0306929f8624fa56cc72553889c2ceaab3f85e64b3f0a1b13f2d8fb2d6e2502c2b059a8ddd2062cdd25b059e81ff9e934622b3f02c5606022fccb18af838aa27ec1cf43d7481868230e45896cbc921f51855cf47c491c8057e27488841ed48d2a8563703fce30603fce242390620d488b70a55219787ab7509c99607f82c02921f519e3e2ddb807981fe7e1f2dc18439bbf57457b)))
(br 117
(br 158
(k 6 11 0xae5ad54da146595eac57256a9aa0fd5f26f4cc2910b1bafcbf277795d079a0841e601114022d6a90a3e1f549)
(br 162
(k 7 13 0x136d302b95bf83ecb7699c8574195c88733f0f9794286be3989fa9b268dc714183ce7c2399285e6bb2f219f8d33907d47e4300a84b43eaa396442a928fc5a5e43490a72f01e6af2ab73883ea390aeb6bf538acf41a3703)
(k 8 19 0x5ee59139d59e3f6aafcb347a84b43ff3d7496c916a89c425b34ce4c2e9188387a210b0b57ecf6a8ae4d389c87203cbcaecb55352b13e6d0fa82c6635838ac6595aecd5243936d9ed307d4921f0382cda6a59030865a332cce69b3f15c56aa10cb22b03cc6a9b3d17fa62b0716b2d240d74cb42108d5c339288c6f36a12c8c41d7cb70953a7197cbce239352c81868079a447267b2d0a33350b04295924d40f31c9f87c49d5375b84681fab1351c81e607f924b4341bab8462db6934622b3083fb0b3523c472e90383)))
(k 8 20 0x9f58303f21b5592cbcc214df8cc1e431f8576aa14bc4e6107afc3313a75071e82c7c5a0c456c22fd50b6fc043303ee5713ca866bf296302e0f342be4538ae55c20f10792863b7131b25845a71fc28cd165e0a89f61846607aca83fdde0f670fd9a6101a845ad536806d54f8599e03119b8ae0c4183cc84860a1920f304d2a2925c88e59b060fc404c6430b67c66bf5d116ad0151506332511826432d06e4d95a28340241829f8cd4db08147e0d8b4bcb51220acd0fa856cd2783d555))))
(br 164
(k 7 14 0x14e5b258cedd4603dc7d1a956dc54150965ea17d14a442b692868d7c05e58ec961a9c4d476ef0110965362a2abbc3b5f81ee2a5d251846a59083367505bbdf4b6529d4b237bf5f0302ad25f9d9f88d2a974d6e22310afc3ba70024145db91eaa750839680e5bbbaccc63702bd303cc2f7b7078dcc453894fa3f0301e5e5d1f9d96e0f559b2dd7eae7145)
(br 108
(k 7 13 0xec5e932f88a4ff0bd1a25130975e8b669186a07ba0cbe25b20c6717ea81ee35459d20987c04ea451188a0b631a91eafaaa2eaa4961daa4975601e603ec1eafa2f115267527f8fa264a099fa0c461e03ee55924a134e91ea3a98dfcaa5d08afe07bdf895251aa34174e8b15)
(br 101
(k 6 11 0x1e204e4542765d2a9ce44aae5019140e00d74961ebe8b5f82f99d740f54ec88b6aa0846e03833bd5)
(br 178
(k 8 14 0x8f90bf156995b8c167e13dcc61f5de06da27c05a6564a5b9543718b4afc6980c46d306be538660121833a721819d8f8bf1da440f503f22a4a1f519a45f9a42ff478ec1f3528be1fcdb7016fa6734a940f727630709e2cf018849a599cd8db2d309c2ad9a7027a3bf1c24e27fb49f41fc536b36c97d3934ac27079f4576e03d6945bd30d2b60663718855dd3b945e25e3e8f97c035297c2a63bf0709ee633745)
(k 7 14 0x1d3e5b5f20cfda54e8b154fe19d545f16946ea856af2dea8fcbe9a51b898c6ad79aa020e0f80f713fcc68d134502c3e616a8ce8d3e85faa01ef5e612b9297d344198a942e81ee4bcf0b6308d017d3392e4b2d97da4ae07b8385b9799cfa8d13452709a63912285efde15e6414a96d1422aad22d27d5f0f88a0b0f8ec96593f0fb3))))))
(br 121
(k 8 16 0xba453c8188dd5a4cb45d3c95ccea3219a4fe7e114030d3ab1cbc6a4996896031a86d397c5ac725d74947e06894f27f34914ea3f9a4ba5a1d9f808be466168066a14e07c65d24cc909c8e0ec65a168ecfcbe6612d1207d91c1c86a71f8a603ec6b2a5a578ce570113ae929143fe01ee1889c865e19a24e34e412e818078c498c3f7698241e1607adc1205998330b18895740599a09ff1c33371b46e0b2ec16372f1d83351824bc6e02ea0ccbac65a0ddd5b2412e8b5147c062029303d4aa5a4bab066590b63017d8cd265a43056114d21b2c3eba024a129f8dc0081cb4be3f0d0220d0f45a1)
(br 125
(k 4 7 0x35248fcc6258b0fda416ea36c1c061a11)
(br 113
(k 7 16 0x3a829917181ac675072483fe6f071397402068b169a8246301a4516764508602019a824920481a75013f31a2efc06a29343518a5d2a025ac73a80e1a5f0241a8ba61143ea8b07f616ead14de4e22c1f2134a22c880d14b1c1c06e3974046f59030f1d5224b2ca2c5d0a58e4b791697d166a092f)
(k 8 18 0x18e0161f032d9340f8e2d25c9914c74d89f655078483e92178614d8cda7426fc99f36ea53091dd2ef2b82496cd4d250af5251983c5e19c36ab308341f5284129318839283c66025a13dc16d90683c62570d8db07d4da6f068c494040e0606a5412092736d1095e445739a262c4487cc7c5b6e2198c564545824250fa2cc6eaaf22c861a13224b4bc078b8c866709525c971c885a6304a6c6e3e8b33a71f8b73987d4c689218297081ee95218344363839281b719e6acdb4492968862d1484514663341fd7f0683fe333f0115e03e74e470725094fc67177e7635))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x20600500000000000000000000000000000000, 0x59040a00000000000000000000000000000000) :=
  (br 123
sh_0_r
(br 127
sh_0_br
sh_0_bb))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, true), (138, false), (144, false), (141, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x20600500000000000000000000000000000000, 0x59040a00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3.result
