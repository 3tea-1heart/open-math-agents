import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R1.H4`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4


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
private theorem sh_0_rr : ClosedState 279 (0x220400501000000000000000000000000000000, 0x59240a00000000000000000000000000000000) :=
  (br 146
(br 158
(k 7 14 0x27a8a443b5d764117e795c9e21bd1e49352bba54a6bb048f9f4e0f988d625880897a790c208b45e1f703c40e98a489cd5440f8a4ec126bb725024625e430044a8f610fd80903ea2f494e8881e224a9cd48551d7094a23558e08384ec5249f4529b0125a110125a761fb3b54e2d5129f0460aed3a8528974041f3d73d)
(br 180
(k 8 22 0x16854fa9ee50767d2d6385a4359aecbd6e126f1c86e8a9047e43309693808a4189d9ac848e5902a5a691f904522f6301225c571a2103f4bcc29b139d8885215f2299b4b9d9f4143f61ac920108eb162874e652650493dc79536138c40a49394921f048ff5366a02f30aa1424e27d4f2480f13527526851d8297a895c3d8c431490483ea2224884d4d6512b486a717d0aa2bb1aa7a6c4601ff4e926dc3fd0a9484fbd3a74bb428fcbe5b50812421f83f4ac2f01a3d8449328bd42d6223d8448d5c0aa8a347e28d382eb8a2538fcfa6a2116c3f13ce5cc369280c1f42a0ab71cd750a14de315101024fa9559126a28d3e8fc14650eaa4053b57c1)
(br 174
(k 8 20 0xdd0562824228721b5d445227608d42f0889c3f31a85fe72438444e352fe8152090e35138546d44ae1a9487cd6202a2903fc6419092c89d36a6317483087e632c54d89d4c62e9b10923bd7348e2a2c1a71f8292197c7e1fb3d8d4a25a7a5b20c3513808a2f65910c29350a55d0647db1ae2714a0c6a2f01390d44ec12885e616b8d4f627192c9e83928808c411e2f61f730ab89c6a22561a84e14b88d44f83208bfae1aa6cbd44009d904bec13d9450643eb8d4138e03614a54945e765f298253a1fb3ea0ca2352d03f65f0481503fd8a1f54f6b8d5829b3d6d)
(k 8 15 0x3d9f58212476a1d707f62ac1349469c7e14c5243508fc3f67b1a944b41387ec5b2097704a212e1fb3b2486f69ae87e68fc12103951b311e821b1287a773e964366f5dc12d9a92ead47b0b695d75261d1383f67d3f9ed82c903f669015abd367a84831ff9e54451c11b394d7412ea840e4ecba1514c29281782985445236da1949257d70f704d2104bdaea34e6223cab5d83fe4a5bd73e861138887ec57c12880443ee776f1c9af5c09139f4721fb1bc09c71ce0871418db5c934151cf33d1e11f2f2cf3faac3fb1f8bc4c21876c1fb06a2f92f1f9a5cf42f4189cda17886d2e3f92b))))
(br 161
(br 143
(k 8 20 0x18251136a2a9a51a8c209088a27d31178a26a3ed718a39516b9f45e3f4f082a2c5608ec0f9b1c221d9f4c11d9f72d8e0685046b43f718a0956a88b75e9ac06e32211079822c23e9b07f20bd360f99747e379e1123c4dd148ec5a4151609f43fa5d0ec363f52d81f3208c322d956cdd88ca3fa8b04849c270748203e7a61f30884065e5d5103fac502954ed3dae160bc76c14d9880f9945e1d1498a6d4582d721318a715988181e61949d6e05a413113fd5a4e5d4da884efac11d8415680cbaa23b5ba7b5c2d14c12885e06d0a608ed88ed42610b2730566a9509bc4f4ad7af)
(br 127
(k 8 18 0x2e416611f0d9d83d8ecc42dbe1b3f03e0307ade93e20843f24e2327817bb997c43220aa9db5c03d41d5d1fae6f48a0ed545f17f493914e629324c764931d6984273de78f63f528f64f39035c8c231b54b02342f5308fc8a083f2920295e42030093cef1c142ce367b16a9e7b2aa852cec552f4c6351080a49680b3949c323e212153c851d021318085de50b22832063e00d3c42df028746c07a864c6032e4152caa762594d2a5d2f9690a1f5c8d5242446fddb1366191b51d4151)
(br 139
(k 7 13 0x3b80d6f1c0580e552cba14e54b41125822030583d45a02192280c3e115ca39b21611309228a6158a6dbc86ce54115892d54727600cc27788806445a452f06b1d34c88c6922e80b3898c224e5edb2e5241ea07c93723102456020f9045e4e6a93510924117685059fd24aa7217924ca4151049329098406da2b05e3808b620984029b210bc7e5b0b194926a11b9d7)
(br 115
(br 159
(k 8 19 0x852f97482208fd8836050bd41ee14e6625e5f05eaba41d336c22a542aac821f27dc0ffb133f54a4e6db58dbd92083e62ee9a9716b442ae8ec82428ec3e41b1610b09c271664e7d5dd907b853e8e23e5e5f2e8b42d413145184d202827852f01f63e5d1685a827d310106b313141f69f103fcfa390307cd61d904ba1f21308d40bd2c7d5dd3009842c7d036d06d03cec5b75a17e992c2f2097c96c205b9)
(k 8 16 0xeae4d2425ca483ef62947db67b2498c53a94c4568a0f505e1f2e86c18a489c1ea164dda888522f398c32a3201007fcd82472c50b01e60c8185e3917f42c9bb57b05d348bf3c2f0f9b41b2920d89625d4d8bc842c9c2154e1be5bcbe20fcc84a596194e70a15a6c6caa492f0630fe894a47cd365a092ee46d1589c320b0840c04d425978ed42496d87f23dc36db2ee78f850989381e6a545196c70b044da91e9528181f912850a55058bc3eba3787662529592808d30b10dc8283fc948bcca9b3552b3c764908816e48a0302191179485e92179241603350bc64826501d7))
(k 6 12 0x5a580c5276014ec9209149cd94927f03fcc703fc4f901189c64b7b279ab78463913d0a967b5503b179550af60fa93c2d6ab91105e292e85aec04b7a94055e0319)))))
(br 166
(br 119
(br 116
(k 7 12 0x213b208d4320c9ecbcd92a56c192f3d0a8821505427988549f23d1fa96d4a221ffc920446c9291036de2127a4542ca7613d0a7a2afe509247950b2a5522244e2531b3280ad91e9c40ff852f0bd523f86c4a5303c61432731520a8966091be222051d96c3b6e86cecb3512482444b3048f4d4b6de10544b65e1fc8250da3ccede2f1929)
(br 101
(k 7 16 0x172950dd48cab41b9d32977ac1fa4d980eaeb901e6495281d44125b07e56dd03824b66a00ea23f2e958283d350ad840f31c824ce07196f1b40e5b2ecef1da1482dd29aedfc7e5b03888148437e9761b2d8adcc250d96c7eae091ec640dfa420789a81432a25e1f95a0f101e20519468b91b5691b0a761fb)
(k 8 15 0x12a915c9427917884feb93b0a8d8179a842dbe5c9fd56367e691bc72c7012df0e050ac5e3f108886574490a80a671ad482b4b1e511aab41667228c5a4ba1ea3cba7e1f925762d87a358382cfcba2269384a627cb74161b054951f8e2e83607128aa8ca9c20ecc46cc71ea3552bb34a48533486d44541582db38e116ead8158aa8aee48651582ceca6bb0a8167eff0a358ac7e2dd5976eb2d8ec43851747e154911006552da48ec2a0fe61556bbc700653490a8bbe12b0849e16fe5141)))
(br 127
(k 8 19 0x5d168bafaa70f41b2d29c3d15ac8145a1fb8be51e0b06c7927968f40cb606dcaa9c73e8b5744e8de4f048a9950433b2a4cb4568fa145aba0fd812fae31a0e8a64985539f4a71e8543a550ffa541221513e8cf0d89e262b90f4adfc1fab639d92215249e41b03f292077d2d0ad74b66781c8f9bd4a0fd9e98f9ea915a3d643b2d974cf101fb13e9c79087ac7032a55a0eda274a60fc9cd4542109e412538a944ca5a3eae96dc4940d81ff2551084ca150d80c8679055f4b44901c063a159b4160702816ff1a82018f465082851f1d4a87b52da7d158b574b615aac0edf2d86c5a7e6a1bf0a0b0d9d96c1f9836fa2b2d209751e2096c0b569ac0e5a5dd361)
(br 123
(br 182
(k 7 14 0x1d217bb693db20509e2ad310444f12b0956c861f72aec5e20bc5a3a2b1f9a5c34944362f12865c828f756838761f9a5cd2313d479caa11caab3b169a46c078505e2547824a50a0b5b02c625b41d3)
(k 8 16 0x2944a43a3f0f926290e82765c064f1b0e87a55d28f9d83b058be41f03416d8d2d83e67f8fb245e671b24f3c207c2d4c552d0ec939764a44d6b91b5d90abb1d31c36b62b01f937ea54860fe81e28d3e8a4192882d48c72882d1ee307f4630a4319c6d76d242926e5218581c2f30ab111ea4614d2b61b0e8a4fcbc8d014a43a4318e43168be576648fd4561d1f4931d5c966a413d4ae279d0293d2a290fe9789e5c8acbc3aa9032070529219425aa2288e45a290c862b9050444e51638b4524f0296c01958f4723103b6d2972210380c623f53b25))
(br 139
(k 8 16 0x21aa43ebb4290a5538a546a4377a09221a9c47c862bfd4e0e994d454430a9686fd415137dd65b6f0f4b6f2088f8e41d0f8f47242a577007108e495b6cc7f1e442006ee1fa8ffe0b1f2e9cf583f8dab40eda2d254305f57f611f9d83b839b4165d0d87c449d2e9694416cba746a07234aa855d97644511f0d8a209ddca20e1381c7222571b4e26b5ca3c2c0b16904d43fa4f903988c29745a1d9d598859d249050cb35127d93a4e8250ea41b10c1b699dc0e230a1799043e1d3f2f2144261055765b1e614d44ea88fd765b2f69)
(br 115
(br 175
(k 7 15 0x820f69c5654839b407a81c9f22f90d82c4387fe6f30a8d855a63d1687fead2085972af0bfc561b0906c65431e678f459d79bc7a0e2b36928690d84f91c6a4d39e16309eabc2f115ae88f0b038b4da2b03)
(br 105
(k 7 16 0x1721d5386d2a6b0482995328541d8c4c207955c8b4ca2b9d11539c45fb5989c1f637982fc98884ec320199e6b3138859840c8ec5e26107064f21b0895836d21d866e41404b59c41284aca1b852094f242529aa69c091d0ba1509694f)
(k 8 15 0x12479290f82a1c3a650483e9e01c7c23f6cc9231db37884378ec7da1312a456213789f60eb90500ecdac9c56e91c8792735a188884159dacc06e9077a6033590828423901a781db407e85660a190487409039f53dc49414888ac168ac0e220fcc0e2d199d0241f3781c650c421adc40f10ec6b5d479385a0d8c7640b6b083a71e1236a7462226c8180fc8a974863b21365520e9e01c16b915948b482058ad7407430b6a417ac0b038acd22e49e26d058ac0e223682cba2d208d20e9e0dfefe2b0561)))
(k 8 18 0x5a13dcaa0f71aa4c120fc45e3f09575f4d2eb29c1c9dc5605eb3b2daa4169abd85ad30e2914e1b5dbc87cba088b4e63f0d97807159bc13d6613b13fa14b08525ef633b48c80f707e2096f0fbb90c83d6a9389ec538f9ecd4d21845ea73b31cba7f2841b853b1f847888bbd04770181cb7ac3fc296d4e3f07d4e6af60fdfc353ac4f3a2f03a5d4e224a894b5f4d29e291840b0ad7441c70fe65a2901c5623d6038b407538ac7eaa92f0f4d42903fec2a514e7a0715928aa4354874525ef669190ba2d149282c1580e3127c89f6225e3500e5ea903d43e210bca40bc9c423f439d889c41ee0a2ae5))))))
(br 171
(br 158
(k 8 15 0x3d86a615286f51a8a91df409ec47a1617d052e7d07eb26c47ac42c7a05cd905849d148e47c2c2a0ecaa169edf1054e5391ca41fac1383ea390b184723093a1fd2727d82453038247ea07ccb3a290dcd9786793ed665991f9efe67cd85816139bc9f61486c922f30cda9c1cd5440485472118e4d42cb30e0480492854a4599fee48e76219689682c2374b6090b621139847d5b360e10eb4d6610126b1cdb9847c2cae058161fdb92f0fd81c8583ee6f2c8720e4f93089e577788c5983f71a17bb3c24f74a03f6b7478bc0f3215762fad070db0fb99e6213083ac85ee7b9bd7)
(br 152
(k 8 16 0x855a398f0ae2327c87ead752d892c8f5b8ac4209cf238cf11ac297c82495e90eb45124af4fa41d302dca5fcf094b7850d847a6cf8f1089c924302a8a657a2b8643f62cd5c4e156bd6b4cb32bc78d472166b8c84b424f90fe85ba08f63205d7a51b46d0593e429208eeb435d313c47ea1043e0b356b87d2487c7f6dfad0325ed7209674cbd6b97f3cfc8e0e0deafabd059ec9251208513e90c92bd2f0bd0a821fd1d86b9d9ed5da66f0ed3e943fba3c7a9720bf812414761)
(br 172
(k 8 17 0x362d35cb63f4287ec3179109ae87288fa779ae99db728d4371fc21a8631e077900a867d23c0ead1a93e4c235a640e8f189f55b3675af4fa7e5e75a1c8e5121910bfea7062b165c2f08a22383fb4ef22107ee844c9d9f492bd14532570c8469b03829791c07ff1e0aa5cf1e80c0e6556a881791ce8af58438dc781c4e99351fc0a4711e65847c350ad4e322143a343fc2892350cd3ebbd83f9b6eb40ff0f5ac0a072dc0c1f1f8faa7188d863b6049b46aeb2894e2d2dd89ac1e3c4eb28311ed6a3c062d153ea388f472ccd68f35d045fa635614f)
(k 8 17 0x1ec863e2d0d6972da6c8e3f62758d40fd024bc8f4e610c2390bd51e52591452e2f32daecbc51eb1aa64c2e91f2380f8d71d1e591789848e824b8140fd7491e9c1c6309fde4311a5c3e76bd759f4990fa1fb2481ee31c7ca60fc4bda6a2d77582cd91e03f5d65535a398424479ad3d6e236bc3932092da6cd5b42ff9045f88e51c9db74129e49024be9c074d8e44a09748f84fbb6ac4730e53c437ba74d97cc3ac14720e593dcb84f6d69b09881f92094e19209b43f3e9054e5e319107e4e7d43af56417d38c4da597b2b))))
(br 121
(br 143
(k 8 17 0xbc4b42905522f6127b4ce2178fc140f8bca2354db687661778bc6aae08d1b52ce90cec823f17a78182760c88a29e2f778242377944e2289044e0936b08fcef289bc46272f590865eae024a4862f1387f826b5e2a43fe8d609031eac59658aeaa536da3f38c685881ea5243af350fd5523d3581d72b1d301a3c566106d561f34d8b1273084e90562319107eedd5c9e231ad6978581f039499c46771882c03cd82cae1fcd36070f8c49b18ab954466f770297a940f145)
(br 127
(k 6 16 0x16a278140e054b1ea6d62610b086052aa586c0c3db53b0760d42d6a030153ce2971a154110c434b5d1fabc8a125645d631f8c224ed818147b0b1ded46f1393cd42a452d)
(br 115
(k 8 18 0x122f713eebc8a12b190ceb08a16cef58036d976bc8a4a2f7186cc2a49003c5147cdaafeb43470aa048f80dbeafeb8700fd6048363fad436628fc5b60fc81c545d2389d8a87d616039ed6413bbc13d6610309ce20d81cf6b2032f4f0dfa4d9851e162b03d0b1f4d8ac0cb7159c51e03ac406175e3102f21a78869e63ed3d8a45e49db4790a0ff58c1c2c2707bb117938c42ceb598382f6c8c6c4e2079bb51582a432e8ba2d0a8ac5e1f72499e07178ac2ebeb401ed47d72a11e82a2f4f01849a812cd92c2e4bc2b9ed307ec9e71c7a940e1607e98429cd9922f4d85b940db48a3105)
(k 8 17 0x172031fc5c99fa5d0b019dc0ab122938f63b12a383d2517ab5d6185fcde0f1036031a914e7d65a05154f02cb3018f5626a53f58948a6d8ac7a1a90436af22836452deb05a06a10291494561c4fc9664f0284b2907cec1eac24100c0a00d2d360565b750c05293891400c0e614b4e86c8a765a3f8d0360f81acc0ab93b1dd66052921928164b07f45a1f81e26d1dacd366d593095c0f14e9cdde444b3682c7c0bb90b2034b16a78060a5e1fb))))
(br 116
(br 196
(br 174
(k 7 22 0x7b21bac439daf42a49d7348b127893b782691785f7a630bc552a5a3b7287c369e052181ea156b98a6a691598a2b38814c63547f84f6d8bdd64e21388ac6bde1aa389e4735c14c74a21895922f6bca89e1513b3ce212a20c90582b5c6bdeb151169482a0fe5444fd9d8a22db18fac44207d44863b2f6b893108aa451ad7144bd3e642f99323560b182c5b973d)
(k 8 14 0x6aa2c607e81495ca691488c8e2387cc4fa6cf348a2b30a83b78f651149a5e40a91ced825134a78a2492f23c0fd23cde6e56d93d4216b97044e6a0fea691ade8545200e864a711793c6aa20492dcaa11d8a75ca9c12108e3551609bc2ac75e18c7a3f907d0a4f91fdae238d8fe23d5087f3cb62783ee55c99e26a2b704f6bd8d07fad2da7eba588550d6d881fd528b31b6da7ab435210f84ec6609b6ad514c93235529a58ec4351ad3d5e05078f0b))
(br 201
(k 7 17 0x916083fe07c8752a731543a657a03b7cb905513d9325213cc312353c0e6f4b03fe095ea35228646bb46f219da0995760ee450ebd0cad896192893c0a2a0191532a92a4160ab529d7172af1503a63158d1ca1dca27ac41de520a88324f5eebb88962ac1e21b1902c0627bd4680f8bde540f9942c0607fa780edf018650d44432908676652da3453afd669)
(br 181
(k 8 15 0xb9578e4563287509255200c32071080193b2a7f581f4f711529303d43e0749c1e29ecf2f2d55e07eae40e03f56a03f53e3566501c1d1087eea1af58a1f3cd5444784a1d0d81e25e03ae43e2bab0e8a436732f2540f51486c94d486a28d152ac5a152585a258a9fc326a0b4556672a8b8e09be7f278924f870bd44248b30a412e46d451a33a59fc54151e80d62522e4f47233ae6b982d75707f150bddae7ab927c456337a378e3d74f17bae2723abd5c863599)
(k 7 14 0xc9cc92c559a1c8e350bc868772a349ef6710ae5f7a054ec53320840a730e9bc54150e9fcd43f916c4b169fc3a2dc68ab8e08af5a8925f12bd6a492f0bc362b0294a1f5852df0a406f6b9059290add83979338950c41490d93d421f30a55ea10c5140ab91fa8f6962c8324f037fd7))))
(br 117
(k 0 0 0x0)
(br 181
(br 101
(k 7 12 0x1caefacd22f43114e20ac1cb25c86f67ea6c1ed4d458aacde154d9a8ca8a96bc0e21388b127188592a061ffc7643450bd5c71190fd8fc36490bdcc28fb90541ffb53f83f619d7144513081964ded754837b965447e1d350ab57a1536764110b081fbd75799)
(br 106
(k 8 19 0x2f007c7298c45a454f0c8a88b7a007b5354d96a162781914af1b820ac9301884722b6daf05ad4e24509f8e2d1c90c565e1fb01da627dd0c074d8e95215a2ae4161aa3c4e3a432a9950a5f2e8594dbf6bd6930e26a07f63a554f2f512b41635118a3be2f18e01bc9bd242a5117ac97625f58ecaa431f8e4fe9e249fc8d29a58ff661917d46e75c33982075e0b5e95dae3599)
(k 7 14 0x7fd0f55c3f68703dc32435e9140c8be2864beb02c7f0580cc2cb369e86c54ec5fc83fb4b6395c39192189639598fc93d607b88b7a5e1a8610b03607157288e4e069e03d5b3c2f71081c5e71308589b11ea2a0e6b6a190952f388585e7107455101f52191c4ec2552e858858dec276552e9c53c7e3599)))
(k 8 17 0x86bd365b318ac996102ad4708a8ab72e32ea4aec861daf19e6a1fcda95c0b82290a621af0289edb158184f0315acc0ac2710fd916344fc95556b62d14abc624b0c6aa39c2856961f3b2e47229218c8aa054e90dc20feab87ec922e44b19152483dc6a07ea0f98febd362d8b55c550fa2de978da310422b1fd7ad564321a9258aaf158148a191c838bf92492c867fb90864b3b0aa7eb80144e4bc758acc720e324f2b81902838c456390304b07678c567ae4fb5eb)))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_rb : ClosedState 279 (0x220400500000000000000000000000000000000, 0x59240a01000000000000000000000000000000) :=
  (br 108
(br 162
(br 161
(br 140
(k 5 11 0x11c460574a3a640a6f11a698c9c1f50ac242b03)
(br 172
(k 8 18 0x1ec1e66524884410da454a65130189fe0c5b2fa03109acf61741e6138249fe13916274a45b153e14f7765945798240d453c2f70a2e22113fc121343e639d29ec4564d0f31904763fdd0fc761f319881ff9343c7e8d3e8ec1fa8fad574ce4e0324e086c8fa885eeb04e3ea33a4e8ca031d8f898275bb4b7706f40f8061e2101eed9d508314f45eeb293a5e0024d1b271098c749234c061ebaa217c92a267c10c60362a89d8a42fc4ba4e2b189347e037d99)
(k 8 15 0x69b11f9753e4726872061c8088cc10908e037d3d8e463135b2d353d997f49a1fbb94e5a10fc9c4ac3f71b24974053e07eec63e2a9a4925d0fc58284a650e694423e8254a39034f51039035598e9c3a950bc76630f8b30f208743e42a503a76dd278de206a20d607e91934de0a037d990043ea50183e490987fa5f90e2062f117d401878243d878fc9202412fe989e032687d427393184f0e4841203528794a3e4151c109c42093583ea07f98c715f81fe0f134e80cee9903ea63c1bd31)))
(br 166
(br 133
(k 6 13 0x3d434381d8ca1d39f40907c0c21818ca8884076c82c359081c1f3049f4c4210489cfa06974f2b8a2019c61ca34e3f0fdc3f6b4b9884ff018fcac520a2193a9503cd5a3e25bd)
(br 112
(k 6 10 0xb27b4fc8f52e10cc87ee250af11597fc4f37e64132e1581eb6ac3dd684cf27e1e17fd5a1fbb959c0da883f6dd568ac320341)
(br 189
(k 8 14 0x429d07aed1085f3aeeb369098ad1f8ac7a1d13006326cab49d8b3a0244e7a35904fd3c2b050fda9c048c4c60b670c524251e98c1207da4c3d0fe54201a44161e2549a70c929cb8ac3c3f610ece0701e4905941665d3a5d058ac3da70424b055a091f88bc265510a7965da4909b0460839647aef04d6814052b0f1fdc6530186c3a2f05f921d4592d383587989640f315ab505446b3b825a72a8af04a201cac060a0281d5a3f4f7d)
(br 105
(k 8 15 0xaf6c85ee0b189928b2784c5904cb8b2ba313d27d7a193d9284e190284e195e9e8aebd1089e640c5fab28fa590985ee6f631dc266302c62952f4ae313d13d2a0574818eec6090fd8031f1496d520db8c3e6479a76c8842f727378e4c6590c84c3112a7cba1f0504a8800d3c9cde1e018c924a2f76e0ea5c971880e543d5780c621b77219b20b0198c059385492b26f1c88664030e40e2fd98c43320909a882577378c5de188f5b26b2700c24926309de843393641c12031925c7d459a4ee973105d3)
(k 8 18 0xaf328874f64914ba57a2687e0ff6472424fc1db5e87cc4e1f9ba40cdea5304ee126207fea5314f93e9a1608227d824726b3283f792358241639030f983f90fcf641c129933e9707ad0e9970705a7c0a049883227032b1741ff83e6d974818b39728ac9bc0e05d69e84bad89e217f4a272e935ab55e28ab67c1c5d09c0d3e166f3640a0910a5d6ed92721994a2a9264a272095e843d93d8e484de1f901fb275e8141221529bcc134af4bb2f269f3113e278938320e47fbbc1f9acc2416313dd30f)))))
(br 121
(k 8 17 0x29c8e122388c1256093996c83f64ee903f51c1c43d68f54e04e08bb322e918588b473107e231118240c0a1dc1c560330424621589a4e0faacc35d2858ee2360848126204818143c01939dc126f278b203058d2841223ec0a095119f6594f25164169103e49e1f2849455c40786e54060f93e0f48a4dc61b957702cae1f01cc854463642c6209ddc0cde234f08b312cb1b64ae236980c14bc3b8287b5a5f5987cb322d8d34565d1e93a388cb222d36bc179da941b0f8143f615570f6771ed587c0c510988c0613ce08c234701c381e5f17a88a20a1302454ae29eb)
(br 116
(br 133
(k 6 12 0x2878f497094f01423938261c416f93d0e0548a19d86218859b209071080c941e9412211783e2f108bde54278589406210f8987f36ca2c4a8627cc560aa248a2c4a5249)
(k 8 18 0x25e34e66503e704543603a487432964921def0981544527b294920581faf617fc62a509ca6af1e9b21fc905dc0c0ad285e091c2313c44e0a13a942707d4eea53b9910e913b459ec64052c82c7a4c8143b4aa20de2a6946e09445212085ec82a1349388d668b1e8c7042729828b28b10cc8af159388c99471bd646f05a509cb247118582b1e9bc629701e084e98782507a0b7f048ac0607013164f4887e34299362c94544105522098d1fc9594d3820ffc7f18d283f1090d80c3a14aca07b9cc3b564919f6364aa2e203fa19049241ee096443a1f1de714f6984a890c197b2f))
(k 8 14 0x3041fb0188c27f89ea2c111b89168d03dd7a4301994465e0bec3fb1899407d62e80c47ce01979bc2f433ca54261fbd1c81b430f4068be73880395219787edd656a2f9c5f7a9f469ec1e9643c2f71790c212ca2c7fce1fb0bc0f721b9c4a0a1ff9ca61082cb2710f17ccbad34a40c4463a592789c3c2441c621f01878318380e443e312f0fd80eb501dfb9c2f07ed622338807eeb7745f83f75b62b5072b4ac01d451a3a23a787cc403964722f9e481849ba1621e0fecbc1c162315b9dd75a314d41)))))
(br 174
(br 143
(br 115
(k 8 14 0x279e423d40a5f11783f61e7d06ada1bef65d24d1f0f22115b6a941f005bc93c8d7be824791e45e9ed315c182e8797fd920d9e4cd1e02d6038611b0ce9cfa9e633bc47a8853c6b076213d2227879da3b49998764919a4cbe9c5904b14668f03dac05ce2a1a93a55418aaca7d49a44471d332442a1c814ec55650f8d4211d0f03eaa1997c3a95c917ea1f0e8046cbd041986c4b2665478d4332590ac49a09008ce4c2bdc3c6692589dd388f194cc6a0209268f984554883d040ce4c054a3b83c1)
(br 121
(k 7 16 0x304760d51c1fb6b239858e77270c2da47f8d4620e1487fa7103ce94ae119104846912b824220f5923c0fd83cc0e31db7054a1fe8d48207ed22c11aab8fa0c07829dc222704922590789c0f35c10cd062b1aa095c040f2445e1103cc19bcc9d884e461185f5e82014f)
(br 123
(k 7 13 0x4b8af27158e58abd1df5e6b2d98c56ee82108e4a501c72ef32762a94ec9ec50798f4162b27318e7bc698780f93bd62b580962ef1c82f3580de8011fa941e66313ce4ec440111e2416c9269f6239ce20f931cf78b7016b090bc0387e4c253a1115ed92933809055c368216d1cb39a62d89522df478e43f261e021995e576741c1)
(k 8 18 0x126490f8211aa4472021f0f3bd62279da4697df0fc983fe0fabc464f3921ac43c2791ac4940a90c3fe9338d1a3e662483cef5893af472112f002ec8e64c5eaf0f830bcfedf573b15e4e091e5522b1092c0a1d996dc94134887c426618c5472e57103e924b3509c6aa524cf2e5397640e271250c595b9c8d40433299e6bc3c130846293198243e930782208cc094903e32a763504544a2bde0c0be4590eb68b2931c99a0a0dce760542282832fc7))))
(br 127
(br 161
(k 6 16 0xaa0feac56353184da41e079242639318d544fa3e95432198647235511f00f4e95546ac0ff469f58e394f079a4aa6a61529ad8a4f03cc3216e6a1e6903e4925527a3d43faa898c72957b)
(br 121
(k 7 13 0x1a93c26150f89e1f43954cc77b18ac6b3089954d2c603cc04565727056027b3089dde6a0d9a41e670fc386ac53081e69fb6091ac561bdcd6711bd46b1e15e38772ab195c2a83dee1c0097f4624b351646a6703b153ccc63613d)
(br 116
(k 8 19 0x1329824ce923d04b1e8aca72663153287c867b3292d62630993824ee2b1eb68e6345888426da3d578ac108a90cca4f592548679559be96659313fa03695b73b0ac263927a580f946a4e498928ca7b0fa54861ffc3bb6adc049e1f3da447f6d306f912efa543667194db6b029dcb22b1ce4825932cf28f26d4113d2c3e4e38775524b27c68010593f24f2932587c543c3d5892e04838e4497b0e53cc465179896ab328547cd4b169a3c7299d3db6495891e07f271778e4c5dd2a091e93dc3e66d84d620c76cdb139121c729e09bd96e070a8e50e3f4a468ce2a29b24e6776eaf4db3c8ac888d09eebd835151f0f33)
(k 8 15 0x6d30884e25b0786621510cf1c1bfd8e718d1a80b07ccf40f9b6836623503862071a9ec7ea6636b68fc47a953b97ccbfec94784f693d90d0e351ccb8921c87ec0e49f1bba357b330e46a561e388ad922bc1e076d1c87f524e4473a6669507c334781db22b71c70059715b250e1e9569670132423f46b2a59064ac6b1581b3b6d3887ee34a2184c46f70fa342a13da472879702c7256950f2542655219241e0ab1d2a3390caa760571dbaca4901144aa1c87fc3b1f093341))))
(br 115
(br 155
(br 121
(k 5 10 0x37d8d40466014cc920f738666a3e0909e9c8edb548781e63312a78334f7b)
(br 106
(k 6 10 0x17d4e1d3290c478e53d959724421bdf3347c561d0f0123e2107dc0d8f8746fd6d578d31b1bf4c4566600824221998abc112bbf)
(k 8 14 0x47198c53cb22b1b659248e9edbe35010d42cadccdd2622549fd3897fc1b8f01fb23d4b2da711e8c4cc24759c5ac260798d407e4f4cc049a3e0d5b4227b194f77e0b10fac17d83ee32924277e2799a9822393587f53c022b19847897c49d3ce259248d4741ca78adec3c17e43dce2f83f27931804f42259199ee54eb079ed3d84cf40a66e71fcd09e961f649be0d84de43c94d3ce605f7ba4b54efe4878759c46ab11f2ff8de21aa7b7c29a7e4f282fda789e795485f2530108f324e490f7c3a4a0d4e218899649e63588e81472b69ca62b11f33a7)))
(br 113
(k 7 14 0x14a828757a35278643269ca69e132ca5402120c80226ef489663cb207158846b15809f4146682403b223864b209074f0ac2b31009a8784b0f178284c9e431ad39840104bef28c25489e130f728d4040909cf45635cd23df8275f8bc4360d7563d47848d44e134f3eb979c4f0e7094f1ad584cfa6383)
(br 197
(k 8 18 0x4e7d0bc44cd0c9f4191100ff191098c627d57ca8bdc1e0e866a7c901c2f35381fa2a3f8be331d4101c1d03f40e5d47a84e73267288fb66a0c74677e0543fae513894bf9198486416a741894740fec987312a4c2506112f09a720b0c8443c071c8451c6c0907a12270ce681fe669b432021ba1e5366979844439835500ffcd188049a837b4f09e191e848334f0cd3924f62097e7b4f5e864040111430021381cc5ced90f03fad97583ea0703f463d23e83e66e51793c710141935d616190c6154975a976c75a3c2c017590d7e2f271b5348e009581fae71105)
(br 204
(k 7 17 0x62a547a7bcd2681c6a0902183cc6a3e1ffc79ec4466938d58a1e878bec54fa4d1313a387a1152b08c43504ec83f1208c4e409213da791ec51a9354a311cb18079bea56bc52889ecac3537442c51c8253d2a7b83)
(k 8 16 0xbdc5f8083c1207e88906bf078ad1c2b1921831b68f8c4d409c7a0c07472c81fe3923c72429e1d6018f6285884b23120c22932b050026a5fb346aa72e88e42274f318922443e1e4a9f51e4abf7f0c402211599974143e9cf2a2f70799a474187db21e2573a0caa7610c9802198fb35065e7d05048fa114182402135b216091f189a807e5e43c553b03caa832f0ff6ca930e90609214f1b0026341cebac1e03d7e4e4d7583ea07e906622115828566d03f55e31351640fa8d5b4178d63c2c42314f41ef)))))
(br 139
(k 8 17 0x9d498cc7c561a8020e6d43a093a151c84ca40a405dc41134188cec131a90c3e490279209c4d224921f5844863907d8642627d8798c17b90c9263331b60c467606d049224a1a4c11130743e1e5f4e1d8450659bf0b29a5786412954104f5e872b90d2a35a710c358841f6430f4a91e214a9ab1c042fc8d60c46d213ea393945e0f1c8084674af009045e335fa182b939addcc2139e80fb358888654c6048396c809365c1e261fb)
(br 123
(br 121
(k 6 15 0x1f2f92dca2513d4662f4683cf73a15c7b8713ecece647058241f2a19a352a17aa4c8d18a4ec46cb6e341fd238561cc2693da78470ccf423622b048996ee7134570e1305)
(br 169
(k 5 11 0x8043ea41006bc56eed9046740fb038524100afd0c15b64049a0b05)
(br 181
(k 7 14 0x110bc0e0798e88407d8f99c1b21cd2087c2f8d47a8e64c1123b64c2390661d2389d1ea11ef6ca5472550a87634430e767789c224788e48e1e9e1ac0e014b8db0e593d02a8d931da3d40f3977064108e53c7a110cb580fe888e6c55e0428f51cc98461d0c07c663908ade340fb8713)
(br 163
(k 7 13 0xbd3d2a61038ac35a7bb984e2c5610989d7e9d4ad8f38c66b03eee75fbb9b2c209b889cf41509c0ff3d2bcd07ac2358acbce29a388d6c505eee2273d4b8e20e1c7bc26139e81cac04611acc27a9723c7a0e039585b178a6c456efe711)
(k 8 14 0x520a68160f30f899ac0a1d3b90c9f9a3b93c05a3d4722b6b4b808723d0e5de67135bbc358887437b80a4c73b5a5d261f50d79aa51884402729e4aadcd60aaf0f16e952a83c44010c65d0e2b050e427d8e61d3c6d1e8e42388ec94b8c5dd04774a8f40fa8e53f3403cd8c4457624e0861c2bdc8ea5111c9ec1e603c3e15f08633d69ca80bb8317752964224739cee4e9fde761bc47a02e683f5b5782c7a0209f269169808e4c64718ec52e053bc5)))))
(br 121
(k 7 15 0x1641f33738ba4a0f83c0faddac04444b044bcd23aec47e23129a44c1b4e88e25c7759a44601271cc1457e86613862223693b103fad2051187a79ec1dc887c4f2ea5496dbeb13ee0509c0a311f159987f32781494110f82408bd87c026a590ee3b91c3ef9267478fcf43fa0bf691648bc6342c8c4cca9957b4f1ec8c3a47cc5ce2b050f87)
(br 117
(k 7 21 0x358bcc22b12687c0f71e839c1db6b713e47207e93a0c0fa8e46a192ccb84e192cb488c3c769e493194e9508924a63514e76bf248988d4f1588c111ca440ffef04f51af6ceee31e9fd2bce6dcd1e472024d4f4887fb0083ea4d25d7e5f77131193924771dc9c7715a3c440e8f8ac04d423190f87)
(k 8 19 0x90e41d191a8257e1e4902f48bc91fe21b11b29e0511b4c5427878cc230ec75f90cec3d278e50e8303a2788c9c0ff03fab7df4a9393c3a269155c395c09c0ff4a89c38640a9124a188f115790c925e29a763836b581d3c4e2b0c8440d4c4c2074f0ca4d0401cd01f65209926822385eee131f488d409a749d20caa34ba49998fa461c0d402139d1f1d8ce04a3c3e010777a0a78a71c57ac871921e59248569c520969))))))))
(br 158
(br 180
(br 127
(k 6 13 0x13e5ac5fe84a917b348d65c3c008843c265f58a3da42a1b63a34d4c2822486a2707ca8c6d6157d23c460fcd1edad312c8f5bb6c3cd4d32cc62b218a3cd44263971ba314b8785fe3f9a7)
(br 115
(k 7 14 0x3185f0d9abe8857ea70265e07b98d7e82250442088a7c443a695e91cc62510cad98c2012081e6bf4317e6120824059a0f836ca7b2381e69f114f6b1a66a1a8df35ad27be8ca2fcd1082f568549fed3318d4de2225b1)
(k 8 13 0x1d971188423350f39b1476f6091262c9848e46010f7d192091187b1d7e0f8a40ea090dad16350f4982f90ab4d269222c09b75687f44e9d7e5e0d504d6024d45f4e3889cc2569a99c05a6f4bf1fc98412dd5f8bc4247411294a1ff94a226303e237a34c0422b720848311e9c4c64708985ddf5ac950bdf4e10b109bd7a5995a1fcb4c9c449f6203c3b6f8e7243c3e41270953c043b9d800878e40f335e993a3c44b25b84a71012c93c82132e1fb)))
(br 192
(br 127
(k 6 16 0x27adc42a131049946d0b29d0e6f3147b64ba1fca5c8b09ee9d71929752fa61e0f60fd974e43d520b33b680892131b4273b88d4eb2048087be98cae279a66b6c9742f90161)
(k 8 16 0x8c763bc01270f5fc39cc92c51495ccfd7fd913c4b21e8d308440207991c2795a470bfcd6460902444ee048087c3be82cc443c8f2e2dcbb357e220b308c46903e5cc202761dc5e2a277785e0ea544e970109d664c4f00844b218cb84c3c24469ac8e1601089650efa0247d7708aa4bd7eae1fb03dc2c805b44b03fc2a090f638970101e697358895c3f614809010f3095da4188598cae0fec3f6692f5fde8fa093084436d993c155937884479853cba0213e1cc21503f44e221e164f69e635ea54225e21c260209c9e2f112cd39280457c5f39ae5bf51))
(br 204
(k 8 18 0x11be8e5421ecbd1a0f30694871a64e0fa8da6a03eada3523295c51e1e18f5a4e232f7d0d30f4fa949cd347a38e41ac3918884303ea7b0f919951e1e2fcd03e6a9d2735b147293388d92738884f69ea2a502627fa949d8a09b88e46b7a104ce2e83f96d53c98bb5a4e39c1830b1283ecd208bd60b182c29356d47b089f909d8446288928d5689f0436ab47ee07ed390411c1a1d5a1523be9a81ff8f74b06163083eeae0c23ff512131)
(k 8 17 0x8fd4b84c3f7359f54a4fa5c449d06289f5c4272db04726ac50491c461f5754a1ff8ad715287fa1fb89d8a6b6d13c44f911c121bd4582873511c781fa3ba951e17f8843ea0f042a6b07ec0586bc779a90d2a83569aca7239ac848f56888762f09de87d0f1845e1535bbc9d7a47ab4443f613e7b48a95161e671110a9cfa0fdc391e8735b140bfe4e7936a3cb2390f62985074b820f2f6bd3583f9c110879c4c22f230b))))
(br 160
(br 204
(br 161
(k 7 16 0x1a6f42cde311581fa04d4516eb213e9dc1228407ea893bacd44d1c49a8b5e85ee16091a8c9ec4602c56363304d5d4eb4a34fa1e0946a554e864c69a0b19c584ff1a82c32237b1ec761b33d2e09828b54835a09b47d1487f35a63a693a2c2cc6a599)
(k 8 16 0x430bdeb566390fd8d5d699328ae0bef4426369129883c5e8d7382447210595c8b430bdc3f605cc9ed341d0bf190eaf46b5a0e3103f45731cd63c9e1a86452b7c1ca64c8e862213ba7d68071a9dcdee71786f4cf31e23091c49905ee99912788cbc8e23c2c7f88ac84461e2783d1a6a310a532de824c6d251e74d411168f0f0660e8b3da884ff4f4c82fe9881c7b2b0963f04460906f90f179381cf7a61ff8d2d613dd1c0f75d28cc46160bd23321543b04693575ab81d8549cf68e570587125294cf046f1351d4a6b51637d))
(br 180
(k 8 15 0x310109e1efa19032353293c3c5f4e5f9983d7e0917bb80f95f8c4de6a03c9fe07b8fd7e334f2b40f71bcc528bc5354e17848c89d098d4028f0f5fdea0a646987f35a791599c0f313fcde2b03f42a6a631a679590598c028f713be8c28f1591e2b0f09f2793341069a3dc835a2b711963c8b478fe69f0456d388efa11ee29527de9cfac66f109324f33c57aa7159e46202d60bc82eb4d18404993db069c6323c0fd25308bc153575beab8ee0d45fe6092436710c8de2f3d81fe191fc81fb4e3ea09ae3c3adb4eefac2bf23)
(br 186
(br 161
(k 7 13 0x9f31a80544fa15a4e013522c2f27bd69275ac27358246aeb128c8023105e4e49318054a316b993d88c0bf27b24858d4122f100209933d92944aa6d0cb4924468d0d4028d1f878ec017d5d17f63d9a98c46a531c1)
(br 166
(k 6 13 0xc6a5359e42b83f7326b6121cca792b1f82fb1793accee4f611a86a2f2b36c7861368d63c941ab689e22b1fae8ae8f27c8d315d3ee99d9479acee6d31)
(br 106
(k 7 14 0x7ec65238d462211f9bc461e3e83ca3ce15a17c8595c8e2f103f607ec3c5e96e70848e623042cde231a8c44c90d8216312b8d634693c94496e30d9793251e78f9106ad2738d4c6a28d1d15b22651f8d8fe52c4f9478fc3c5e2318446dd21239bc233111ac765478fc466ae74f)
(k 8 17 0x6cee9e60939ed16420c9c4d317889f28f118589e03f4f6ca233522d5a2b0c85f7631a9ecae4a0926a0be42f04f6578d084ae108d547ac1198e3c0f3992725567b0962cbc4f438ff25d30939c4566b459ec3c5eeb0ac8c8756a65ce0c61d8e990621f824e34c59828734b1d3c770947e49c14ebd809d930a3c56466a178d5d6ae3da2c162ee09458ec6fa05ed37a7b3e877210585ee02b7704acf9c5f2aae430fd85094c3f6b324a9c6a2f579929))))
(br 166
(k 7 16 0x47da1cad59085743f3358e260908d43504884ca3f5d0fff6447b87fa1fb9dd5a01ff9913adce28727f49f70fe4be610457e9049e2273687edb62fad5910cb72c85eed937e083f642620bdcdba5139828771166ad6f388bc244c85fead6f33d4d63c434c8deb319b7cce336e8782a337d310fcc2f947977046a06cc5042ed68d506d26b61)
(br 161
(k 6 12 0x26432a71197a2515a8827bcfa6b4c8644618876672130e0938e22b37984627708f90b18b6cef829911d281890a942f13182c3382477b)
(k 8 16 0xab4c8d43221cde2317ac884991d09c07ed826f61630497e07e87131158243f62f13ac91e6a2177413d86f8f21de43f913fa62764332c78762533c114837deb043da417b9bd445eb211c4669359bdb4ee09f18f38ac9af058c2509ddd5a092b40f468d5ca2f2188d7a4e0931210e2eba5178154c9e43c668d4b1b45f211e945f1e1602c3ceea503c42353182f05ee9c47118cc5e04c9c8e17b8ccc62f4c88c2c6f071c105d69dc464e873508cba121bc17b91ea1fb1245e0b07ccf781e151a8956e27309741204a94c22b03f4da336fc102f7a5198d61c991587f230b78bc8d6477094761288cc26a30b184617820ff043f6517b7d))))))
(br 166
(br 180
(br 134
(br 133
(k 4 5 0x12643278c8146487a450c6b7a19a7)
(br 117
(k 6 13 0xbf07c9ea1ee681f639094643cae0f9d87ec6a65248331a8f83307e4e425354887e08e360d582fb87a9c9a79199287f5654f)
(k 8 18 0xdaa5078673e3c812ab0f32df984911c6d90fc886d93399298c3392494f2ab6c87dc73e5e61bd0c93c330660a0781e0fb297353a6b275e80fe43f4c7761388c8cedf5727c88053595bbecd33bb8e41105025ac3f4ce93b87e65b61044720535b6f6916330ce6d992ccaed90493855e46dc92d9e8261910807c9cc99cc5b0db259d3acd024323907abd0497dcbcce1d5687a130c8152a1b27b8e4c3c9471064e2ee3b89d841f7075ad8c3f62fec2db7c5b4f0fd878ad4e53a34d34313c12ab0f6701f3251887cc6350cdc71679490188e6943f5330fdaacecd965c1122768574c9e3d244ca936fa0926b61e2bd4b6132f09f3cabf69)))
(k 8 17 0x6abf179e471b74675a1995985042b3c91ee6f9e4ad33698662b6138ee86a7117ce085e5087edbe67135847bbf5ebad5c7e616f324f74c9ab40ab32f56669b75675a2b3af34f27f114ec73eb343e64345ab49f27b1b55a2b06b3f883e6c2ad15be8d307cc4f96b12bbac913e6b436791587a9f0461029e59a45ab49f2ae4a01fb0fcccc3f9c12b89fd1987f2d626704ae3f3587f3b207f64f1f5f84592330559c996dce3826b0895f76b4c466815e49ead7285b0cc5ff0f0eb143f6198668fd0ea8af43349a949cce630fd8440a01f605337d248d3330ea88a332bd7934b581f0fdaf59a67579f))
(br 192
(br 169
(k 6 17 0x15a622b10af41fb4ea7de55a1fc8fc637d1099b644f8c4527d2187ec292d826f4bcbd19497a73ee09a8d926acc3f6350cc15198fe08937ac2bf17ac627f83ea5d672fc8635eb)
(br 134
(k 8 19 0x3589c3e0fb9c56e932481e6a210492609a7024088784e7c5936c3efd6e610f2135b87de9da1c9e19b94468489cb7269d02fcf28f96c4ebcb8cccec7684ef41c965dce2a56d93bbc9e339dc1f77491a625b38848787ec2f19c1257a95f64fc93e657f89c3c2607924426a4f5fb481c9cd161e6a490aa0fd4cced8a1fb0ab0fa9f942fb199aba4429ef63be347b331a994ef1c8597b3bda76c7b489a5dc35048adb3ca1e0d462920f048eccb4e19824d326aac56c2cf820253c52234449e35a7eb)
(br 127
(k 8 15 0xe51f8fb5605b643cc2530f935743f318cde61310be4dea1ecc44ae50be413864df6e7177c7bc84d252e85f207ec9ab7379b45d1d85f22536908fac207894f67d368cc7e6a3137a862250be43503fce29d8f7977072660f048d421d6eb2ab359882cbaa71a97cc26aea9f64a1558392787929342f913575851ee0fc4312a4853a47b09b47f622d8e8f2115a743155837a9fc4d7a6634793456c24a0b67)
(br 113
(k 6 13 0x16c5915ab59a1e1fdf82fc878d63ccd309f43530c78be44593557265923dd5afe35a4c3a59790f2f4d69265148ab49964ce1eb73e358d6ad0f0a6fc5e613109e1e350fea5e135d)
(k 8 16 0x1fb3ac24626326a75dcdb3b9b6641799a8250fb145e8fcc629f4ebb98ace1fb758610f04a88ee9d7d18a090907d4c64d629298a628f0fd8ce18866fc1fd64c90d44db7d153d862213e83fcbace31e333eb67959a07ec9f093d844e24d18bb9d6cef2d619b1c0963a757e058d52618df9e41e2bd69f0c44a4f07d4e49336497cdb28f15ab7948f1a9676d444f2cc56bfe50c89db6770568f0f53924d5ec4d27b6c089dc136623c452a094f15a2b9f058eeda6a1e089b2116d9344eee4f09c921f479a8abe809288a8f69533218da711f0626603cdb45671670ad3b9ac4fb31049987c2afa1fb87)))))
(br 210
(br 172
(k 8 15 0x5e10995322f0f14a1c234e4134b04b25bf781f78735ab76c2f759f58210c3cc287758bc5960edeeb38c26339466610fd8bc77b890d4a39db0544e35359084427aa68dc782205198143aa26707ec79994107e1fb1b332361502f79ec0bdc2b7a07ec15a4270bdc0a4d2ac30d587a3d1a651b036670297cc24854ce3971c947bc8fc7b07e47b3e87fbb61b33814cf041f88674a6326c3988ca0c83ae22fc46a42990883a663f0f668a4ce2b471dba917a65f42c9bd4da07facc83314d5d24c569a84c322d87eda43e99aac2c8e4f6dbb30f1ac38a265999f)
(br 184
(br 127
(k 8 14 0x498a87d91049e524f64332974a75088437c88436a157c83673bafe9f7384ca09972e90e5132d6b882e8d99e84f326108df210bc843561f90f1f89202be994ce3299c492ebecc9c4676d886b47b3799c09151b52486651e46e9c947d4698c48909354a1e1a4841f325d354a631b1f5743da2d2a3f7569fc181f330812260537439b3a9d2b42913db789d3f07cc0fb2a87b48a77743c82670fd86c0f1f80a1ff489ede4670d8ce410d93ec1b3f2133)
(k 8 14 0x633b1789466ee27d9c4266c978aa84710ceee430f418bda421124bc4b3e19dde2a56b49043321a7433411e466710487cb9f43f63bc954e9e506f415115102f7956c91ea430a222bd6c8989c090989cee0fa8f1ad3b8e444e23f90e4b33e88b79b28f3ba68821ddf48266970e87ee1c19bea457e13219a4e20ba1e4353b489aab8706d05441cc9fd51a75f9a4552e2461c5587aa65c3f60a1429317878948632894662a0983cca2fbf0ca1e139f3b0ed3abf0783ea13e53a0f09f237de9f13e0db3b745edf3b4e8674899a4c3e5c7787ee9d1b19a087ec05ee120513ab7bd44337d99))
(k 8 16 0x2fff04a2ef6f3183ea3e92e17ca3cbb822e946f5c417c5bc1fb1780f333ddb3de973b93899182a65d2fecb83e613af50e17bc7a698a77939ac378cc3c3b0ad399417ca5506d25d4fde8b377dea880ad39290438e4a3c3c3f3198d251832ee081fba3d45d66b0504a1e1d4b942790a92a0c678229a75f86ff47a89753f32424b9ecba9f35bbc07edd67b972ea7c9c8f59a6a1c7222478b6696ccbb341083e766a10e469329083e7835a388f28f4d59304335d0fccbf3d975d72e9f6f35)))
(br 188
(k 7 14 0xc22789b422b30d8af1ed9305d62f4695c365b974f89f1798ae871cc9887028463ceeb211fa59c9499845f2a73d925d6c1973063d8e9f1ff9290e1175944f69f348ce1f98a2b708a1e3c594386d8a0f9cbb653e3ff651f44a930fdc8226584f6eb9736cb26f8f3b93295029de7caf4a4f8efb355b9a506eb3f)
(k 8 18 0xfe994f26b318de378443fd35b29dc2f55283ea3f17809c921d4e3f721d4f1e2925b72cc0a4b89cd61fbec8941f55298e0c0af934e1535a0d1e4a79528ffac4b8ffd3e6b13c43f91063ff1fb98dc4591a8c427dd321e2f75e48366706c3f561fccbecb1c07ecf61f0dcb845843ad0543b637a8d4371e9f06221308fdc5fd47a7c947fe1a8d25d468fdcc29f0eb5ea646a1f92c7508a43f247a5c6a8d608544a292e8d85dc734a7d9d942920a3c59a665d1e1f989cd6c20bdcc5d74a00f36399cc107de651e1f3590bce5066b0d46b08a3c3732c2c6da0cec6651f817b585f2659307dc651f1fbae863c90fdcc4799f0bdd6791894c0c58cbc1ea51f89e2eb38ba76c3fa9c5f636358f06c6b5d610b)))))
(br 172
(br 186
(br 161
(k 7 15 0x314d613a2cf76634c0f3273da7d1622294c6363f7270fa7d160fc82817cf86c4e6d69589ecd4b1104d6654583cc1f518a0f3a54f511ac823f0bc921d4fa2c56611624e494fa2f4c1b6531a887e1fe9a66314846c4ee6403cc2f70c9ae4c6a28a746a8b69bd1f42f524d5a1e8d29cecce188a2c6a51f01e6514f124d276878fc694683c7ea50ced99e2c0798d43e637bc1)
(br 133
(k 7 16 0x4f9814a535b1d3c7e8b33475160551148825f14a188b1f3e8a4547e2f90d69e055e8368b639f61c7f1e21ab886051c81e270c95d0e051fc793e44619a3aa27d24a341e5380f30bdd8e8b539f61c15111f54e614f4fb8a74f711488ec4574393c0a0f8562afa07e1c9e05511f90d74539ad5b0e5382a3d163f31)
(br 105
(k 7 18 0xadde6b01d514107cc0f74f8b2fa694f2641fb348296602a641e60faab8732907a4ccd3da2d3e0fab1de6b599a644174c111a8544e2ca795cf4359a414e2ad4ec8964f69f0ea895c5ff89145b6dac153a1d0fd9677a29d8e3e5945accba1d14ccb1805318adf40f70c90cd27b4faf4ae461a5261b51318a57a5765)
(br 91
(k 8 16 0x8f23c1f323d947e59070f40fb8fc7b1e138b2ca2358b09a87e7d3491e207d49c1239195560dc8e083b2e81feb211109ac369e07eefa0fc86c8c036672710c89ef0408d6a3cd639b30a8d649459ed7a47a61edacfe2b478722b47c98565d47ac87db4270fb340f71081fe234f6d8bff03dc1f527ad1c8778bc54f6e6d59158151f8e51627178c783adb7b358730443938ac3fd09d3218d5db9b423c9e326d617fecf4c13c46b072c93c3e2f113e42959a2cfb1e5da5304877d459fa7c17e4dab3d34f8fc566a0c74d3e460a09d422b45e9a7c0e2f516873dc8aaecc864f1e8d47e2319)
(k 7 17 0xdb24a44c6072084149c11fa7c3d209753ecd04a2da4f62927c9e611f89f920f98ad9a76094f89e09711ad624f04b08c43f6571a8d6872bbe8860f715dec5703e2f96e8fe61338c4e21fb41459ec25984ec6a493884df405648ac4f3e99492e2191f4926aada7c18d)))))
(br 182
(k 7 15 0x9e07d44f4f239ed4a3ebd830d472121c88a3dc4f6c8c66960c1824637d20ee8c71f1490d757c0e8f6c13eaf862df720ee93fb575a278bd28c191c9e2f96d08ea20fde6a3c2302a648b479ec44279844c11bccd64e6081695d21b1824ea9418302f7190876217b9388c6a05015260fbc7846b27bcd132471ad884e98d63188c975ad30169457588f620d8ee8821f4b11014af9a8f07)
(br 210
(br 161
(k 7 19 0x1fd46d3569758ed4e1324c3ccea9cda71b305e26a93b11c436974146b225e21044669b6c46d42264e104a1b303cc4db66b36c169411598d4433e084a605698b510fa76956daa7b19314e4e36144424e83327b01b5ea74bad28d1dd8922538d89817c43da4263b21338e5b16d8854e3133c598a2b548425129c5e24e197bc1)
(br 163
(k 5 15 0x3a088c0e8786b27336390c263a0dc79758e6714f5856d22f1a8d2359f118d6237bcd)
(br 167
(k 6 10 0xcd16039c63c2f9a72e85f375b584c0f1e2c81d1e2f7d2eb68c43693a3d16071180e1bec46eb43d3988880f758449cb233edb6a2eb348bdac1c465dcd)
(k 8 22 0x5f7a478a8b239515288299118f66a2201f22214e3cd42e99e088df409998446a23cd06a435111a44131188456ef23cd5edd62998c620461ec1a91fc9935a6d4aa85c67929a3d161e5d14ccc3762073ad089aa3d4a1e1a98f076ca10ffa1e331512a1b33998543f6fa3e82615f695430988dec2a164f646db7d0f0ff20f3388c4923c4ce0f6d88426239f48826237b331a9560db6c2a131d1aa3c22c73ef5e681eeb07ec661d08a08921d329a42a7d16406c4d2296b11888c9cc11a965f42a19545827d11c587862218f3820eb044fb4e56e9be4cc2f90da4e1109d423508a8924fa8beba787))))
(br 180
(k 7 14 0x3e5752848588fe47c62221fc43f90ffc4f96d06c3f9a70a269528ec6aeb052be68822f7582ac107ed1f8e591aa351e331f83f6829e17e2eb571a9d646638cc7e231aa0889622391982c6638bd5dd6fa2092c660cd4362412593e43f947d381fbcdad)
(br 206
(br 204
(k 8 18 0x29c9c728f108247d238711e23d9f40f31ea461cc6295f43a7b2788d82084470e5d13c4723f9b7336c819d9318e4465e0724e079b3427108e4473f0e2f2a5be992eb1a3db43d11a34825715cbc52ab0a4838e1c7be8b478bfba318703f22a41510234a83f21e15872bbef593e2f4cb74a2db758561c444e6913e4111888df54e41148651e63350289f4f6be4e47b882c1ab27f8c4c7759045227a2c3a45deb49ed94471c81e74a5e94422996383)
(k 7 14 0x43b0446fa690eaad4e2903f72fbe956e5a7149be40fc4462269089a98c662f118adf417b8bc19353588f34216cd3a58fa6389f21fc8fc544627b4b057419a7e1fc8bc44267759bd5b71e01fbcd33823a789c6a2f16d99df61c192314852d33e539f47d4f9788d82eb57))
(k 6 10 0x2388905e42f907dc3ff29d9a27c8d59457c8fa5772a2d1c1239a5182a51ad38459ac60647f2350521202f9791f116d9bcdb667598be462eb4f3195e94234e3f6df599c1fb1798ce235cd3d))))))
(k 6 17 0x1d876a22893adc44467d628d44b87c53ce7119894c259b58772e4e1fb088d446c6eb24437b93c5fd368d53ab70e7d35098d45ac46eb2d938288ff57)))))))
(br 102
(br 162
(br 161
(k 7 16 0x692d8af057eeb016027b11ebb9c5e8dafd16473655a4f82475eb5c2cb66b8148e56e7134f80c2f13e8e8b739ae2f098580ef4f61f290178247278a4e42105d0d93be884391353d37ae16e799)
(br 121
(k 8 17 0x366b4c6eb38a5c56a33589a4f358254697018c5d67731c38e21fb1ec2a43758ed1c4f00cc61fb35c14016314f0f8b519a4824302a38986f86c7a710f05f2b77218372a0b54814bc3f6eb6b94916070280c1645964165d01808061b028d6490988c6b6cab49cde570707dc268bc4ce49599056406232bc8bbcac06d340eb22b175acae2301859784713abcee0197b141c561585905c46fd799)
(br 106
(k 6 12 0x469ae5205cc84e151b37ae3951858ac09d6875460ebfdd17882fd47bb5a14895518bc45f30a0ecf1f983911c2cfe0095c28be66203)
(br 166
(k 8 18 0x58799d46d912a0fd90c25b2591582eb45d0ac94620fdc285ebf75b5cffa178af41fb18959d746050d89fad35c0f7609590f46056715a3dd7138141e85e249d70289616549f27cba3d17a1db20bad00badd75f8bcac8702d1878258b758f80c4c064e61e497b3882b8515b56031584c3ce21fb518b6253d8ef05d6079bdd6030385e23141d3e2b0182c0f9b14360b778cbae8c9e1fdeb9c9ae1596c4a1f9c28f63ebf7f3ac571787f0b018c8875c2f1e8ffea10d88f31786c3f2a8b1c4743f65fa54fe8545829488f300c0fe80c3f61e250f40e5b0185fb01ac8b6427782cce723bc1fb392ca443c9fae07ee2c05676496bb15dc1c42038acba1e29bf99)
(k 7 15 0x1790dce0373e03e7179d87ed82eb1ce59a45be991e9fc5f2214f8ac37ce764ba7c0a5e1fb017ce474bb4816470c925ec4cab83dbd2186c5e1e81c92ae0b591c84295b655c163205d77589fbd1c966431e877428aced17ce711787ec1e8e4ac422fd70929)))))
(br 174
(br 143
(k 7 12 0x33178581db2e71f26c3c2b80b9e8c2b9db1412570b5787ed8282354185fb93ccf50fe02279e9287cc418f89ad9478f53cc10d9746602160d49fd4780958663b8ac025e0efa1d9f48233083220fb93444591560e212da7f47a72d357b65be0b35c78d6660283104d6e74fd7)
(br 171
(k 8 16 0xa313a0c9e0105fee951a0cae35cd03f2674bafcf4350f85fe312d84fd0f82cd8246a3c80904d757748bc47b6b88c6a57cd03f42d86b9a519f5047fe2b8646aeb5e8f9663c1c03f486b0106c7ccc0fd93c198f8a506f6d72097cc27358f619139ee6804c39acd74119a6c7fe16c3f63d0784cec92092b866dc6aeb5e8fc7859363520ba59a07ec5e32351499c1fae1c9d90e577d10d462707ecca8f3ea0ba439310108f3574a6c63ae1991137ae15005f44e07baf56418a6d5c3fc9a89c03dd36272919419f5ecac0661f0e2335418a457dab92413fad69e593d80718ab8d4124f0ce6816a577824323902964a75c15964139a2fbfe7)
(br 185
(k 6 14 0x3321d82971983d36579485e4f410fd841bd27a8c410fddf8199dd8a9ee72498f3506297b3303ccee2f1093c0ea33583c2302cd6331583e70f9a27a3cb28219a6ca4bd83d7)
(k 8 17 0x15e778f1a47b609c46a5d6b858944f3106a9e272b98d460e2bcd0357b2e858ae0e1f27be8622b57b9e0c050569b3995c3f60506a195e9f5fc67af6e0d39a83e72381c7e66bae80a0f72939c0587d5c5fb9a43fd6ba5d34a4090ceedd23114637987cd6578f558be6162b8381656fa079f4ba696b84ef6609ece2bb1aafcd2d7192c81c35138c5de1d89cf669e725c1d3c3585b146ac79a5b0a42670a4cfe23b748c57e2ceb9ec1fb3e84e770e6b2bb05d256691de3f913e4d217b5c26ef34876d77f8f0e2d6bd0d6fa1f49af5fc260fd998a42c6b0a7341c675b013d))))
(br 160
(br 180
(k 7 16 0x1ae091af326bbad355c9997032091785214bbcb95c3f623608d43ff8a54ad21a8653bbe4935a58e452571182670d68e4275d7e8227b5c4e570ad6e153193c1627c13588c770ec7fa9702c8c4e4791dacd71aabccbe8561383f620d6a640cc3ccfae413d9c88257820bccce296903f65eccab9aebd22d7f32696b01)
(k 8 15 0x3b8e43f65fcc899e70371e1d0b41090fe6230984a1f30ffc3050e6b5a41049598c2e89f35a16fa039273552958961b0b8305f67f5f97472264d61e3ca0f08ae478848d57e6b991884c1ef04d61e722f41fb04ab94884942fb8a33903f652693ec780fd73eb8cccba360208e527d571c88c42009ec1fb03f7ae3b4994a8c098311887352b88c12fa4a2ea645701304467b43bef081d991c84d04ac8f09404ba1d35d824f078049e2364389a1c0f52b99ebba3905f64f17986c34f086dbe67a8c13595e6436877d14c789f202f3938f04f4114ef8bc2f30bd5075a9670ae859221d45b5cf624a4cbabb50a2da41a93c7221d704c52d28283e74d))
(br 166
(br 180
(k 8 19 0x52051c95a56bf0e81911a30bc6a190bd7e52d23312a6423dc948f9188adb20f9db8c4c60798661fb4e89c10eb83f61d459a4f44592d68d71dab7747bb2129589814518793a1333125c48203cc0f38b15bc320fc9da67ae2b3900f99522f133ee96e770292c580f391a885b3af33829f026eb843270fd9592a0a521f4bdaebf19ccb340fb866a55b8bc4995ecf93e7a22ae0129375afc942f94fa7af404a789dd6bd3902813a917d75b345e6bddd0f8bc47b4581ee3301fb5710df40f775af45e6279afc940fdaf5a6ad45cf8895a333789f0f248ca49b70f8be2c4fd68fabd6fd724c1f7f32696b)
(br 192
(br 124
(k 7 13 0x2acfa310fef5c9e0bcc3e0fdccaf44f5ec98fa15872357b03dc4283f267113b518790ae512b9aad0a1e4907ef5d7a5d42eba2d261d03dc03dc630a760fd87c4e1c520fa5ebf0fda1c1137a1f5d7a3557)
(br 100
(k 6 14 0x3f61e670fcc2fcde256609ad26bf348bc5a627c9ae6b33b04ae8725851262f91466bd71da4c5e6937885e4faa652227e9c5d2564a937902f58b178787c69678f)
(k 8 16 0x5688fb8f5f8bfb1bc5742f90cc3f98be41a83f746db2bc78bf53e8de2bf5de119c07ee1c0ff1c9344e0de63e290a83f6d726ac8bcae2f1164990f3059c5e75ab8a45735b04326f58f0ff3a22c1fb5fab47e30e1bc7bc26bfd5ac523f8a41fe2f067c1314c932124d0ee7f1355fab87cc26eb9b64d14bd8ec3b0fd932db38af526048ed5cbcad43df959280f1ab04523049e2133758a4ece20523fb37a824ff38b1ca179b8452ffae49978fed31e21bea143ecd07edc23bf5d27470e6bb4cc782711edac5e693105e63e8ec5f321323dc52695d0b)))
(br 186
(k 8 22 0x1d0571389fa17988a4d8346690e9fc0fac18d83e69f35807ec5ed7214d26b6b87f6378ee8bc4418fdcb26b314fd18bc76875ebad82350bccfe51a64fec1438e4d7ae9f34c78bec188fdcce1f6fba2c1f337c360e5bea311fb9acd22922c523e0f9ae858519fecc5f66b45ec83e85e2227f37dcc5320bc46b9a45f71e07efa66b3198a2c2c5fd0bfc4a23c722ff5b2ac996b09cf8d21f3b90446f74796472930a41109be9042f03f6521569758bcc1ff9ba2f10fec394c83ff59a647229d738b6e3c3a44472b32496f5c2f3054fa55418a5ed264afe0882c1b0c8447227cdea708d96c83ae1cf59c63c9e22bec832d8bf301fb5ea955cd643498e6145e3bae10fec579fab2b)
(br 172
(k 7 16 0x52148f8fdcd63fec3b052629179acd2416f9feb51618cd6609acd2bd210499cfe2608842135eb852d214bd8bec670bc834633d76c3656718f0ff5a6b1aeeb5eb045f6633597a0fd908f64e718f27c916729ac56229914cf95a3049dae23dc36122b9907c4cd2295d)
(br 188
(k 8 19 0x83499952ae5179543aa11983937a3ea48f19a85e45e8d61d82261997eb8821fb03117f9485f656bfb481fb60bd80a0fda66fc693ea8582ba0994672990ffe0bdc0483ee41d72aa3c45720b6dbc44c135a8ce4c43903f72a4ca4c26717d35c5e1e0e9e5063c4c874761ebbc206626ab149641235b30820fd713813b77d01e62f379d8246a226b9c84f15d4c8d8520142f72e82472132494836c13c8799f5cc1026dd062844ff389ac0a596f07fc27ae5d17be8d63507d47207c3b05ec0f33df9286a27885e6ad1e526bf991c89ff2641fb04ab9484933eb83f626ab9f)
(k 7 20 0xfa27827733bbd26338a9de1e0798752a292cd5c5e6b4c8bb3e93c47221ae433048150e265e9491e87209659a226b9fcd7330e8b7111cd1ae4d26b278988db646b0fdc6b2107d57358bfc24e2390980b2ce66ab56a8f5cf60fd95aa307edf61c05573598cf83e635))))))
(br 152
(br 161
(k 6 9 0x6b858ac7217f83e6564b07cc529f098fa9ea31a45215a095a7c62e12d9bec6911844e341ad0b6966f1d74d)
(br 186
(k 8 17 0xfae294ba2d0a0fd87c8b348697d559ac3141d7b309616071a87e62b4797b1516fa231f58a35419901e62cc5f65f3128c5e4e2222ca307a81c3c2f26f5cd73b45a4c0b0db49482b07cc0ead05eb8162f1c9c41e470fd85ed293411ec7c640c96c6b11cf83e60b33b7dc3559a4db2694c9660fd9ad32970715f677905f5d6028762fef3588f5cd216391ea7c5f61a5d6072da5d05b20f9afa78822c9c42213832ef77029787ec419963)
(k 8 19 0x18eb43e2167cf4821c49e6b0fd8d4098c93cd65bd75f9ae3495c2fceb854d699051ca57358bd5acf0fd92c6ac64f7d0a4fa990f8d25913a64d69e3935c642409683aeae1075c24d7350233f8bbe4c40fd84dc3ae352cedc1f706a0fb83f7ba562713c57e315701fbdd0a91f2315eafe5c6b9f566ae07b89dac411aadc62d723ad06403dcf6327d1a8c57b2e37984e466bd319c473eab88c3f9e220e0295dae6b5b89f5a13ead6083aeae59af5ac6b1e226b85463ad07fb3eab9e436230376ebd4588c7c473c0fb8fa4cabd683e675acce21be55c3f9e39090b)))
(br 172
(br 180
(k 8 15 0x5775b5c462389d1e4cab98eb41949e154b1c80a991c9495afa2fb05239178899591c866b57d169a1b66f30c5066c8b4d1cba4bd00f159ab83c9eeb6b1cd688e33c466bd45b597f40fd8cb9dd6d75e91d323510cd81fb1f6647b24885665bd75e97bd6ae35d5d660f75af49ed71e221fe57a23609af320fb5a27ce3d2d32114f1c848276342b1e23d711c69db148cc2623088281fb63cd)
(br 192
(k 8 18 0x179dbaceb0e42b1926432d775aba69489e192681ff0e9b1185533ae4f9d8bcba3ae1e2c13c5e28b17c87f36b89c768b35c5e7b2b93f84c4ba1d8ae99d79f8513e0aa653b0bae8b5eb39ae8b2e8bd3e521783c324f11a6426bd064a30f0650dec07ee1d7a5d8b758f8891e268fdc591aa741e9319e08bceb2334a3408c28975625a3dc29fad0ba8b0f218f87670ebbad1625ae896a345975a534db0fdc398235179c58cc10aa3408cc9789a2f11ebbad5df42fdd8223d70f7c6d25d05995048cc221fb3ebad821992dec6a39c2f33ea755a67086463c0e5fcec324911855ef5c51a5b49aebb0e438ccba3563cd)
(br 186
(br 96
(k 6 13 0x568aec14da1d74fe13478e4960a4fe70fd89e1e07a3e657ac141bacec3e8bed041fb90ec1cd27bd982298b)
(br 240
(k 6 13 0x1788acf61d04e4f0beccde317885e87dc2f36b3a4ad2c148bc496293f9daf44e3ff03f62907af49fcf1e478ae521311cfd9835a7874565917892c2ffa0c83d79f35c4f3187504fb1f328b)
(br 72
(k 7 14 0x1ae15fa9e8b2bbe8d69e9b3da2f7435ab53d16ba5695d16239f1135cf6358889e2727f0f61ad461e2f7d1a437066fb4b16472ad349fc9682133ae2f0f37c0da78e75cd2a3418f08f33d8bc7b0bc75d2c2483d0e237b41bacba2239cd)
(br 60
(k 6 17 0x99854a83c6a23cc1f42594c93f5c134c93df57a6b83cfa3527bd9a63cd75e93c8220f5cd743904e226bdb304fd13d1a0d7a226b31458d78349b342786c5657997d34ae9b6579f)
(k 8 19 0x2dd0ebd4ca0cdd34974fa2723cc5074215ca4d79917ac809e2178eb9541fb34c3d6a64b20de29325a65063d3c7d11a0e7c1f43f55ec39077dba45ad8ba366f86c310ac282f107cc262b47be832525b23d04df69977375c2fb9a546d73d97a4f4598a7e0ccd0fdd368b07ea418f4f9779c27a0c3fbd720aac76290ea2fac6f8de2e96687ee962fecb3aee70ff5fc3f56e8d43607f70e5735ef89e3c35bda3cb2624f1261fd8bffba4b35c6c0fd9f45f509efcfa2c9ee5e96e1fb1f40fdb4b5e845e35d422f5ed68a42f02ccac837c86d42df3492c7ee174d20fdefa84ff5a03b1b0bc44533aec134c7a787d1fb8bfe6bd6a3e7c5f63ff)))))
(k 8 17 0x4b07ca5560d51dd6b347a7c6b8bea1f07ed2dc30e1fcdd6ae43b1d6824d1a7c46768b75c383f62f38c4e230a84df46329ad04657179aeb46f145d59366b70ab4460dae84c4d88eddd6bd3b39c4f0f21bd85fac3c58f807ec7edc3123a7995044427ebaf41fb1786c278883f61317a64ae1b7d13fe5eb04ecaeeb178f9a46b238ac3e9907ecae1d41148485d4c81f94f23be896078975a57a0d7321308a7eb867fe089c8ef61483eba118b83))))
(k 7 14 0x2af04862323a5c690915fad735358f63b110474bd9bad2c7d271189ff11148d4140cca41788b60959a85ae946ab3cf55955dce8bc2f298f188888c0bae15a916f11eb9226b82ae0ecb64e491788cae3563)))))))
(br 123
(br 162
(br 121
(k 7 11 0x51b5103e5426ee27e51c0a014bdce071b291d80bee0b01cc9df38a2294c978f90ae72143d32f8c27ce86e112e7a6332f9c7c992f8b0622b0a596a99126ce6ef3251048187cc65e4741)
(br 166
(k 8 16 0x15d59c81e671038243207ae1581dc25782dc2365e01b4c360c5be360bab02c2b714ca4dbef21e18c1c164de300a2b0594cf8f44b94c1fb85f0b8d3f16558527327f4dec2b413487a076aca40a992f0e45209268075613356523cc29eebad83d05482f2e10729952b633cf4390318959c33f7e0ecf4039371a7c07883903cc9f3e0b2dd58b6574281e6ad13ec77070df2624f85b18391489d9e36532d82c0cbc0b1484ff458bc12295104d053ee2ed1f)
(k 8 14 0xb1312c94d5a5b0e45abc9480c1c6eacc2f156879c2b22f839588b2d93e566f578c6ace78b4285eb6715db5eacf27a0302cb22b568a471678c457566085f3390981a08e22ae7c165b3b35a2f9ce74fa5ce25b21979e904178a486a2414b818f849160a978b20b0d96cbe0760eee5902872a247630488545f3a5c9f45978c48ed73d2910e165b038ac6203f5a5e1b63414d)))
(br 174
(br 96
(br 106
(k 8 15 0x67c746caa6472a32186cbc51238e53209710131e0f98040104e7ac4cc21889f48e99048e49ec251876a348a890d82389dcc73213638261394676bd04888126310ccb1e340da896d364ee3824965e16424c2c14da643db42f1f412c126c453239333080a3587d472874d9342c2119d88c6612dd0e633088a64514cefb69888e1325d9a8f17984447905e6013306cbd82a265a586647c707)
(br 105
(k 8 16 0x16ca24b14845469918e9e293baf4fa6339c1732191b1c837b9c43ce60202c6c0e3311511dc0a954986c64079542a9551095e90c0d88a64664b04beb5873c72198e513590d1a2202f70da8884258f9a2bedf47d66b185251218cd898e03c486711903583c4e6a20f2d8667622a3051ccd84e0ecb69b9531ccc7d6b772181c0aa31f58f32ae5e936cd1d83d7622391481f325b97)
(br 115
(k 8 16 0x422187436659c4960e1918896c2a32528d32930eb043c10a8c3aef0b015461d9b09cd67102844658bce26c7b23fdacc232593180e0a188e40f98391eb7388580e1e190103dcaa34e88932132a90d2ae511db4c29e194a964861310c26e5874d8e8480e1bec16e5053181602028c416e5008261df4cc0b588c76e910e90e9be711fec13fb080a1e074c20f4f0ca6c24333bc3cc22202c876d0399b641e02764c8cd330529)
(k 8 22 0x191115c32392914a4bc158a5c429b04a1c04c3ac4ee37aa6c02223d02422991c81c3bd6237a888043a936096332da3d1cc78627fcd2501536190f02c12cd01207f83ec4e13b18044f351b68d88e9b2b858ae0e4ed883c4403bb814a40505ac4b10702c07010291d8e6417993d3687609c9995631cca8c1f50fac64f6c81d467a278332e03ab888c163396104f15024b25b8728d5d367a1b15cc6159921d3673ce7671))))
(br 84
(k 7 15 0x1ba3fe0a549e07338ee69d8a4a236bb06c73c3a4d221b21c62110c8ac0f9a0f3b1ecae5e01d5ca52c1d801516b87fc3b91099eca4258a532762193c26f60160825f42581d62013b1eca4721d09e699808bd8784fd0ea445e7b00a5ca56c616594c158a8bcb6430e81c8472dac261e0218819048a8bc86029b1b45f2dfcdbf)
(br 90
(k 7 19 0x32f6df4b81e098eb241ea3e13681f881e22fa98cf526a67f0d92696c76fa887f51441d19048a8dae707a186efc14d3c0a2b5113c64bf3469065ec126ea64f643512915d0e6909b04a90acda530da88bccdf415e97be1ebf179b6774ba6422391b42f1314f158af1ffb84b62b95ac8474a949821317afd44962b0741)
(br 112
(k 6 11 0x13dc2f50d94dbe1c84d26330e9a451088cc261e02c70e43e6aed717984c1d5e6d29ac49edf41)
(br 106
(k 7 13 0x770b7c14efb6857074c8e41d83ccae19388093ce159d70da9e0a56c3fe14422c101d663c6228c1cdab1cd2648f97be19ea66d881f7dc2bb2dc88784309e0f762f33680f15370922b65e3696d8e7f02c262f323e53a07c982c7e10719ec4da00ac54c5498c453a934cac56c3fe11f3c25b9133)
(k 8 20 0x3b148d8f6d74687ad70781cae7609e7b19048ef34fa572f132d7ef02856ae07294b0081b1d026ed03c4fe630ff90c0f530d83f053a434a84cc63b9aa3014a42213c021ff07be807cd008c7258382c026d0ff8e1cd008ea44ec91d71639a976e875225e7295c9e27a81f6078a54476008e41ec714b9f743ea1c32af15804c61d5135ca562c7537b330229b7b339a41fd8ec260990c1e6d7b295b))))))
(br 96
(br 180
(br 165
(k 7 14 0x5e388bca4ae0a62c822f2cd45f427ecaecf615b8bc444c814a532b3b11866c9657359cf3e22c10d64b0560985f42c61238c2468d62756d9cd8887f33e984e2ef6a2b65c995e9334ad635e095c27d91ee3f8b08e22db595e7c990cb04c21f3010c573bb91c0744cf3624b2713a2229529dc261d30cd803c6ce6c14ec711ac5e1d38d980999cd87fa0ac551cd)
(br 192
(k 7 15 0xcd19d4a77049f40411e2fb792f2daf516220244e1783e6ee66d9309d876f630b65c6310fce2c048e59970091c9d96d16d91458405720085e086d308882e6c61088c95a1845f722217b64c2020957)
(k 8 17 0x13e69e0667629cd5ca2c143222d322997011055c3c95df432458eca241308085e2ca8e693fc36a7c1f30a21f33693e43607cde4b5cf0115ee429cd18b2e596095d9e07cd5a30ab9becb428cd4217ccb80ad5361987547669304ab4ecd6c500a5d82bbcd1ff928570c948e6052c92c198091cb205970a493b59b0c22362191bd26aee7304963358864ae09814a644ec23f5720f12cdb04d9309c55a0d824cf336b148086562a22b9840a13e49a3397032237200858020bb58b304264b0c8194b6398e63b0867b6340ca4d44269117fb8e665741a5)))
(br 186
(br 152
(k 7 18 0x39014a58e7b088847a2ad0b8a7f4d8c55a856093c5544b61ff50ab14dab4ec118b25165568b07cc9e0505a6c3c320e41f53b80844c61923ac4630b610541e250e8a542e215ea1b2d8783e60b0158c199b2f)
(k 8 17 0x31c954a4f11164a970fcc3e60af56110a8c224b8783e6766b63821084ec1f3298a4d611255183d4403cc0fab1d9e64a4b9e98cbc63416d1b43f70bc4c6d94596e6d0f9988951e9796c3107cce2d929d58d70a579f0b69b02b343d164592c821fa9795c4fe743984910e4ed167b13c0a1ecd569848727af517cf4a0291e2f94fac41f3309d9059a7145c68c42b86c83662ce55460a992f19a5e17cfa2f9d8c089f49b5b8bdc86b31be3322ca79790eda4d9431e8be73d0b))
(br 204
(k 6 12 0x2dcda611118da8659a090a56f5a8f3ea2ccc1aeb44566cd2f0bc242d54734b68b04b881cc3d6ad5b42cc2577d438e49e210c77222e711c63ad184442c12cdcf)
(br 192
(k 8 18 0x15c311106f5318bc326f513b1c5e238cb8e22f0ca5e3c4b95d1eec218e0fb90d9e12592f304c714aca5edc97610f992817d83c66e515fa2708884c2762f14a5c95b43ca5c945e2ae2c3d6c953896c1481e22c53984c1321049d96e5c1be4ed8a5b0ca34127187066090e97abcf809da2b9848e4a025560f2f389856c1fec96971139424297d6db5738da4b12dce6311e0209088af131be8226da33314a896c238031e91334024fb7330e54ab50791c9b00cfb684fa9f61cae9be73b04412433e8127d079659a431506222d904a7d5c3ccfb1c2a439b2f04e9bad0880412ab8b0b)
(k 7 14 0xbc72275909ee4225cc72723888242f79b1b4ae630992aad32178838d29293c43b17cf94ada4f9c58c04c4c2d91b43191db54a4b95c44c40849e2311b08472da71014583e69bb9738121495e7c094d8c411611e471314fd5d28c14f2ba1ca50ff4626d4fa1c0644056098413ed853e8718a6c443101630b)))))
(br 90
(br 192
(k 7 12 0x6293c9b2bbdafcae874b8885231a584b7ec1cd3eda9343235c1d2f18ca522969b516b99d8e291be4cd313301e93e13341d34b5f8cbc07b4a34ce533e1edae6309a64a582b61615d3e313689ca29711b9)
(k 8 16 0x314156ed70c9849e3186504638caf4445b13c4f0f410a5451a16c3c36e713d42f571a34e35897858e98e4aec2835628b4d62c7258dd4e87b5cae8220adc88b6509ecd257293eb044fda0b18588d17b5c8e3d8752ca4139842c8e632ba0896bc25872f65129334ce576b9996d7e148052909ebafcfa8227c529925a89a41ecccc216775abeafd820a3725ebf6f9f5828235a4c1ff029985496a277348bc839ac615d2e42da888a2facd5f928250cb5f1c96570c1056293d44ccb635ca4499f4325760efa59cc9e51419107))
(br 180
(br 84
(k 8 19 0x6607b5a5cae2dac5a68b0cf366b5f86d164b850bd52f6a288d717a155ca2221b25ebcad4babed4a45e979ed16ad4e9cc0f921bb42a8b514a86cb61e1332612c559b38b6c73985f21b1cc6d39874ed9c099ce2c361f822684d67b597e56ad30b3ab87b2b30ab4a44e864e6498bc2f730987812219794c586d0b2e021d8a1511db0451144149e112855ee41328d79980a112cd5c9abb0bce68d0cc532e02abb040417c84c9e0126946be2c574b7d03a0908804560445f362b00cfa8c2cca4153ab12780582664b3bcd)
(br 165
(k 7 12 0x4ff9978e36579ac3fd2bb052c0204c15820f985abdf429011f6cd2605511485f72587472292fcd33152292f13d56c5125a4d82c70ff8b722660b70a29954e92cae5edf411a79c2b80814b541bf)
(k 8 20 0x14699149da4c69e6805458e661f6d55e191495d2c0f49a656c25ef8ac260ffae47099d265b0ff9981e1325eba0804b5a6476570120df93e41149ec4109d6c189bf26821b4f8d24b49ade9a643c08b3402761a60a09158e58b9a01512b8512a96d8e9e7096c8f76387fd04cc4d9ac44ae0166a675c3fdf381f895db2025bbf10452024a5ce7204e38320114b9d4532bf27ff68bcbb2d896ee259db1cd2d73990d761b1782ad4199385b17345b5d86c41512b808962d9d8377a9300464a257294c83585a595dcefb225c972620b3691f3e4b5d8a41fec5e22608a52e69015b03399854b6d65701bf3d)))
(k 7 16 0x8b6b8eca26d1886c38836328ed712e3222591086d07ce6c14a4a1289c45e2c8462c56157d284ce2b559d95cfa6b4b8be7d92bb2186fd0e6ae0f14bd8aa9f149dad82ff2883e60892f569f4385f65702f3971643e69f2b979e8d6570bed0a6316024b0d7570842f55995e2ca4035ecd))))))
(br 105
(br 162
(br 143
(br 121
(k 7 14 0x1b66b6c8ad964e6f002562ec8e487939e81c3d9b5918a0c0f9640e4a2b0522c270089d06d749c5171d3910f827c89f2ba13ad26ac4624e6b389e8589b2727c5aeae1975a710b18a0c2b05039dcae46137224f1e81c3e27d80e07982c5602712703)
(k 8 14 0x35c1b51b5d169a8213d44b203ab8764e0154722234587c3c5713bbd38910196cba57273784e6f0296c2c9bc260515a75f96472af1eceb8c3a79bf25019943cec658d924a6631b248f83eba0da0afc25166fc825d14c1bb71f0ea443c1082c6c0e1f3194a88437a1fd4762d9b2437a10925475c041e4162b07d43e9c3abd489221f4d93c3e4947891fee715a6c846da09743e490b0158c0527a453606a202c04469bd783))
(br 115
(k 8 17 0x37c87a5d394beca160f818f5ac1f3900c6f1e9369c5f1f07ac84b640fa84e129f13c41653388bc4079b5c9a365f8e2bf378783b58031087ec8081227008c44a037d1b2e7211050a1749c1f221f15acf092689d942c4a1bdc727d03834f13f060303b5c5223cc0e09410fdea5429c162b2e8090452d739319ac6b030fe61b0bf96b8a4e41c061232104a74f4da7c3e62030ff6bf20a140f9b669c3e6b03e6061280c69b587cdb22937838b374974fa593781c94827789c0cac045d01c564a9a0a4e2a726cfa144e076305)
(k 8 19 0x3fb86998ca4be0e577b51bb9ac12231d672133d81ee691ed16524588c0607b84a18af33e829ddcbe0e03058c9c401fe47f96cf41ddc04065f7b75966d927c2c06fa13dc247d831303b39a7cb607e4074e1e837b049ca782a77a795c0b01812570588c074e26a08c84d072e904120b0194eb8d2196b98c0cebbad06520a20c4cd22ba74260b10516830aa5c07bce90c910d83faf2d20198efcbe2e83fa9f4880707ae521fbd)))
(br 174
(br 96
(br 139
(k 6 13 0x16d522305ccbbc2229118d4ef32190481f611148a8e90cdda18e407e65d62190f33236154987486230f1049a9b088241dcc8246a4d8351)
(br 143
(k 7 13 0x883c0fa73b0c46a27d88caeef1d89c2a925e4011a89cc2363cc987be849ce92d521673c709c9e60f198c442a703de427956b1a906418e4e24def1341f73a49dac6c011506acb1b4151)
(br 115
(k 8 15 0x20c1f7113894e03236e74dca888bdc07fa5432634789c0e2c443060f0ba164d010c8d8322a07f506826a2c8666224c1f4e332710a0c8f2441c0f3269dfb63a436164d1103c9c32d6384cd2a1c72c42611b11e0f983c36d60e8205ee1b1993e59aafd2ca3c3fd23c5fe3581e617f89c1c2f7748c44417fc838e9a211b3962126ba40ff07ce0e6c14538cce62239a7597060f0c89d3303c754e2a2459a19078e814aa7d03fa833e83c64ce935a0cb23129c39309360c320f009f764830fd59a195f23c4e07d44e076b051b0fe62f8d96462611c83a0907414f)
(k 7 14 0x23ccf61ee5e9c443a4b1c88c82138779d49824960f70cdec761481ee2338d3a8c7d01e23ba5cd60f7b03ddd622237596cf659138d6740fcbee392d3c24956293083c42f32dc16e91384ed65d010010b3307f71c96fa1f4446a570ca768c145401e9efa25d3c46f60c83dc44523943))))
(br 90
(k 7 14 0x8eba641582a655e095106436530ce6836532ca0895453207bbac139e86683111b3624113a8a65f4694b9f43d3c2c8ad45325b4b829a786545d79a4c94a0c7416c96220793c64739a294181efa03c522a95517b)
(br 84
(k 8 21 0x2423ae07b9459a5e814a225d747ea0ce696c6b95c842acf0995d1e271dcc93e40a90c0f13984ef46bd71d9e83def510eca2975d5580b7e5f9471c3fa021c94532c72596c41a885ea956b93247814b2a34ec76687f53c2484c052b949cc2b05f96b0113a0d47334e5b1cc835393c76f2154a86f5c13c921e8d996b85e63b39813c9c7a350f992bbbc2ad71d9ce9ccd4b7d09ff0129852661baf23fb8cce6196b58d392d44153e80506cdc79102695296384faa6d066a133581e9ea2a331d47323a03e5d3a5b77a0cd64b1c88d8e2b90c46333984c2f325a758e03dca506324e8a75c831992c9a95517b)
(br 72
(br 117
(k 5 9 0x39a79243a1a5534f760b064a66651638fa834b)
(k 8 18 0xbb20b352e04d38d7c7288da6639146652e146652e3699be8a30626114c88c7abb146a47233218669c0723659411e9754576bf2eddebf05a647b4e1e14e4119aac3612a225c0e7a4111be8673404d274e35c1a883da53c10c3d9a690c9e82704944e2390b578a20e6941146368db322ffd387f4d236039b4a77e36ae84c87f43236bf1e9771c3d6682ccc04150988d2e24a090666bb0510711e22932685a0a0e6c96a700111499c49b3541965449e2790d46339a002ba39a0a8aec2651e682bb1ed38790627a0c0219a72ea558e3d5d95da6445d258cd46150262cd5e689c668e57e334f09d38271c965569e1e2ecaa88db8e991d))
(br 117
(k 6 11 0x14e3b2192c667366896fac710c664b29c66432d94b1d06320cd2a832903faa9a7d70537e4b51)
(br 89
(k 6 11 0x39ef4a466cd259a546c704d7a0f669b72c629b31a0cd4b214d2659a701fa8229c96d659108783105b584e0d3d44c799)
(br 159
(k 6 15 0x874e4b19be81eeeb738eb49dd96c967a3906c6683c709c7732bf19a531d91f23633258d9b17d0ccaa82a20824b09512196da42fce9c966b349cd7e06b7e41888f4961fd5103fb32390f)
(k 8 19 0x2f5d6936b95d2e9929264461e9a266bc07f41f4ec7259ebbb9c353b88dae57cd08df403f4d4ee07f416417788329b3685ea0fe707d4444c8f49977a72b98e28b1c6233414b8ae313b8ec334e09814966b28b9d321e2231be803c3ea4b5175a5c14bff1195f341c99588f44125b9d8e9a4cb1ddc4121aed4e332d8a21e221dcae9b991dbe93a0c991c85e61909854b99a41f7a358c87f5993d19e1bf42f909b6abc56391ac1e9c0703c5ebc266a9a0873511c5221e192baeca63b1c8d84cd48e75c261487b3546695b0443980e0a11510fea8d2f7e03ddae3b3bd445b05866a4265385ea290d90ca65bcd330101eef0abe8ccb6bf03dcd20901423ae0672217c92c1401995159))))))))
(br 96
(br 143
(k 8 14 0x5e95c4d3e90422613b00e0a1e5b00f113b02a765b499341f4e23c9b4e41516382be79851e7127f84f9184149e463d7d062611b3384e7127f862611ab298ec620836a918975946b634d830b1b26277638422a10b58e40b0d8840a825731ca2c6ab63b64540da8a8dacfa2986d052e574d0678d1521b8ef5460fa7045c649139acae0b7d28b1cf43b188457a16cf21b178ab596d930b58860f1d83e648894658db8c3dd23b7d970701)
(br 139
(k 6 11 0x7c83cd61546835150d95c773d039ac065c447249854a4254884a760f43a7001351520c020081c1ea6b5c8d904839351)
(br 115
(br 167
(k 6 12 0x834d0083655a6dc8154a92d26d6010715f606d343372e703d720e614d929044da68228f278acc96836d9377236cbf6d6a74d0b3081f313edd2cd0225fb9b0763)
(k 8 15 0x18c4a9d20d6a17bb1a46544a659b5c87fd0fe691954100476612e82903934c2c63b12ca8d873b51520c63950166d3d0389d25b513ae6c62abe7130b955641988128331859de022fdc85f9b31b64020e367786ce69529a74be634135498350e46a71498558c2c2f76c852154ab9526b930804f41c88824020e323bc6d260f03c0f25258530785b3402362c8064c1bdc05047fe13ea5f6c81e6160127f801128a9e40b5c8d97c82cd4d0fa128485422cdb100522d94e9c4bed60e008eb0e8583e63100e781fe193890aa72c81e09cd6e59a012c8bc4b90ea9cb36a08838a80e3e83c57259933d4f))
(k 7 16 0x8fd971192e951d7b3ea2d4e0ec444636410276585b9c360715fe0f7c703c074db35dc0883d5217ddcce88dec2f88d18fa5aad984829d00f59ec331286df59b8ea706b197b1d82435cebbc824beb16e1f72c96a0b039e895f4453c0a4964a0b0a45d0b30b188df4139f4446a574ed1b3414542444a0f7d03dc7622737588c0d8ed3a227304904644f03dc14526543))))
(br 90
(br 192
(k 6 14 0x2f44e9a15a6ac53e326d10964c772995a8670a432583c621627cd3cb231c54518507dca7d2e222792cba23f5320f0a62a334f0b7d2d46a3149b5c3e9441c9a9e08c72f69319cd)
(k 8 15 0x3dca234b8c965911a8c7417c8c44f92e92dae2083d944cbe8748d3c237b0ca23ad0d8aa6506ac64f2a8a5471e7c6512a7c961b5151808ca86c16a7ae34dec180a314b82a934b86c94d7651a426c6992938c6925a99ae365b41b91446918c0a93519f2ce68d208c9ee27c9ae11b4a986c620f70896e410a8a79f45118c4a574b7baf0b6f628a66e56abd1452e9f0f044b12883cd2c7b94b874517b0267ca4b913da404464d656de95eaf5ce10dad41b650d422c6a28225c460f4f4d8a2f69f0158c4afa0232a056993f5cd2a33d98c3aeb0146a6511fa356351cd07))
(br 180
(br 84
(k 8 20 0x283d9b2b884b2121467532a35e8d65728df8152e35d5d2e5209c36994f0c8257a510f1101227976388b9b4b8280ac604abbe86b4f03f423051497e23028c80aaf4e5eb5c121928934ae6b934debd4ca5cb2572908cd65731bed781adea8dae51a71445163ce9477e2cd38a467dc8f49eeb5392cf65951cb88da899279849a431b2d8a326634597ad728ce85175a9d3d337e13af5ae7d7102f95175b5ceb27fb4cb60a03cbee1799cc1222cb49893d33d29eb4729e2909c228b19cc8358743ce60853eb26270490e9ef4b72e06277326f0c40bae7b7593b7aae19010920108c147602abeb96a4f31bd87546ebcd)
(br 146
(k 6 17 0xa711a34f58eb14f2ab6c52633d994d2a308c9e0913c02fa491d80b236d8155f5dd604965b27d589360081fa3d4d98c9fa314e92c5222350d722630551)
(br 166
(k 7 13 0xf4b624c73a665414c8d73965a7d3e9c36d30f4aa89f40a6313e2f35a83c915a9b72cde225f944fa33996b0337d3d9a4729e63148089ad8c0f3da734aaef4078eccb4ebf19cccb97a5f8cc63320557)
(k 8 18 0x164a2a335a6c0ab908c5eae31ea146663208cf0b148e52e0f42cde970c4466b6a32a5c4e990e48cd75e166658c0b4e5ea647a4f118640a4cb1bb8974dda936692881eeb235adc4e2cf5c8c3dbd1c8a42d5e57073729f19092559e209f4ca571453e575ea658c7aa78f1186f41106fcfa291044659a7518d34796446db2f6a2b03f407d89616c75f823518a9953232de93ec4c9a95d7a3e81ee27d8487a230598c66a4a71adec14814774e4b3e9ee44ca1f72224c8e58e639631e16af2f49e112c95d369f650d6af1c92d44ae14cc8d77ac6974d))))
(k 8 17 0x5fb549ac1e0fea7d2e7b5389f28b08f16dae6a0ffc24552621ef2644ebd4fab856155e8590f049ce9c179bda7cb72e7a6b908d4c27b13c42f3558f58e5b151ae7b5ea9c3eed604f11fa8bf34e7b2dcbb681fbf785e63d3596609398ed751e9f55a2c35b783eaae6212d8e632740a5b936b12c2f35d8d42c8169d8e5b0f982902d392cb61e2a0669c9905232a4429e5564f9a72ae7c4fd1b0f69e2900af4b72e0c81436519bb935c1d991c98c323184b4581e21e6a1490824544f45d8922196b1f48c3e9eca496af5ecd))))))
(br 162
(k 8 21 0x37c9ac19b76caec1c169f159e43dae0acae0bd70f40e1327c0b01eb9587ad851072ca1cae490ac2d838ca7c3efc0b4f9940601f2d16b60a944261903a5c947c152484f707dc6f09a861cec7cd25b0842692098a8420b00c161f13c1398643c8627ec92152180e432b80c46320a90c0c9fcb22aee9f7e03d2207d803438be356790781f69150a19d8167307813071180c64aeb65096d768549094072b88cb20b3d15d7a72fc07fc560f05946dd7e3200abc5da841e0792d397c1c1603d729739ba27ef9cbe295dbe87202c3f165f5f8738787e2d7e5f4f15a882309fe3b2792406163e5f2de081629d783)
(br 96
(br 127
(k 8 16 0xf1d8ae63199b4333b0b018269a8cc1f94f0c95c071a8649a16269dc35078ccf472074e510c5b2212b82c6a10872217791e164becdb8275910b68b65b07cddc728fef0f3968fd94b9a956c27a42a9c4f11846a1fca5db5b2459882d3433308d5b21d8c225078ccca261986676732e0e5396c72218ec725506bde1fc9981d440c043f8061905b092e7f333b13c32a215c1d6f34364629a02529342c4fd81d351d9254432230383)
(br 155
(k 8 18 0x35ad3595cf54a631184710e6d1e3517888f3511d181f71a91e2b76da8f3cae2209817d88ccb9e1e35a70430bdd56765fe704d666623cd01ee70ea9c3f2a32b8d5346d0d4ae332192a34323b8785ee53a184ceca65b3d15c6a0bdc13219aad92e2dcc4161f52bbbcec44271a90ce4131a8671caa1de4e393593cb3ce4d93462a3111ca86495bbe8d432a20623ca30a84db27a16970bfccb0a90c26d905117891ee6b4f379ea8cc4725b8e59eee3642a33a7299458e392d8195cb30bdd46772ba68ee00666a3de15098793d00c57649a97350108d3e5b2887a97250020b031230f2890c26973d3b2db695c8b35b5)
(br 115
(k 7 19 0x4216cd74acce6222500a7aacc6830c9f53a4d5a8e707a8e7403949a90c831dda99ab9003291789860d460d5060b2910dacacd802210056aa30c91cd42fcb3432212c80403a7a546a134d8198ccc009b2074f004d4f47f1a84d3607e54c0d4a1e0b20e4351833721ada889f4b71a81c04942fdb35b2c5e715)
(k 8 18 0x14b08a55097c1c06cd53cb9e44732d2e3b0366b6486230583d016682c9f111b0876660380c46130f0942ed36e4174e08c7a43b90c27a230311016a7099ccc2c5219e81c04d4550600c321e20ced8a193e91a2c310d402cd4d7381cd602c51b40f30b10965b2315bd847d009ab9c0e7a0d43233a763b35ce461a8323587d5b2611ab9c0e7a11fbcd6221ae3818b5110eaf8a9543c92dc2bb0f0c807b98b974f))))
(br 174
(br 101
(k 5 9 0x1e1369aae01419a92e575490c1e29d0d75c860f790d5ae4341af8c9f4152697c864b51)
(br 121
(k 6 12 0x2584c948e0b12c3c79333d0d56e04c3c969e223b49e233360a742615719de4b0e2693d0782132a88d2ced8e5f03dce21886be2517c4a9e133351)
(br 116
(k 8 15 0xd6af3495e2a6b8d49a772cc395d06490ffc2b18b0407b053c546a832519633131d9fc191d82fb0999bbc0eae4f6282a33ae139658a4731a5db413f7bd2e6a05ea7f0f3998c73192bdfbc8ae49570a8d44296b139a5d5236898131572924877e4a1292cfe15c32070992a5cecd20ecae2a43bf1b57eb7567a1361d2e2305447de17f2e230f350d4764e06b62ef268aa5c463203ef624d54ab8b25492a488804c9e1c461e354bb143b43418233b469ad8bae19a0c83008d58ab7824939)
(k 8 18 0x10c95c6c11d81c1614d44266621b5c9e734e8cbcaa42633109acb2c11ace56c3f9a944169521d0c92309d88cb121b7c16231901c0aa784d4476664d02a76962503f49a8f0fe4870e4f119848e6b0e42a4e0bf969d15118c9656c440789e43534a84cdd0fecb2530393d7ccdbe0e83c2a2bb04944f0e422b12517c5ce0f333b31c92c16915c3209b4dd7570c83c2627278883227aa4321325c709f82c531924e56c1d272114d88c3c9d8a158c86d5f512bdfe6819638ed2a69d701e1d5b718c47295c1063350e582474f1284ccd7eab5183))))
(br 90
(k 7 16 0xc98caa49439aeaecf218c428d0a070b33515f803f5cd6c7258389d0eb657b51829218d3e1fd84c0e66a24f83eee71c9658249116cb041ff5a91c9e63075b5fe6abc57077308d56ae64357111ae434d668c84ab5078644d1521a894809fb6073314858955eb5517d1820b73ad8a4fa5183)
(br 180
(k 8 23 0x8c76cd62acd5e4d35804308af35995476494ee6ae44446ae5f8cfb32874e6152ca153e4b62a554e7d668ce5c352308dad3c29578861feca50a4b4fabd4e33972d88cae9b1902921466c735dca5444fa01155109297a7198fa0f0ca596ca38229446495bcd0a8a54eb95dafc446a6d3b83c23c96a7118887fa6a69b50a55718888e4040a9a4de3d1186601089a878ed3cb12b8b769a3c9b72222ba5c474e0ce5cb602322ec551a9d7d2ec2525c8539333b29cb266804c625135b348ee3b864c60feaa42a35199a69ccd5a87857319d83df52f042957b34021480432ab58df93496c15179)
(k 7 15 0x55626d18a546a5124982358322df4c1076c14b24877be9d2e35c552e5236cb2c7ef3e9646a6f3bad8434f821a9dc2b0e6b04fd8b4fcb8971918924fa272d948178a9f5c6a97188a55ca20220e2c37c854e613a735cae535ecd))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_br : ClosedState 279 (0x20400508000000000000000000000000000000, 0x259240a00000000000000000000000000000000) :=
  (br 162
(br 140
(br 121
(k 8 15 0x14532a978a42e1ff437d99e2b274227b56051198cbc2e4734af8ad530da146587f602b9a14a2d64680257cb992f00c5c521d0a4990556874ec7c156ace69953022460fc9ccc7762678c11a38249e61d0bd78d4c0aaf430bec0754d433263290b8511e8272d263b0e8fc59921d2fabc3c8f934c6af2bc12c9458ac0e6f9b10b28b4d0382422d30bd405048088f74150e80fcca3b20211038d97c3e060d2d)
(br 166
(k 8 20 0x18cb42ff9e43a3e149fafc36616fc1bcc8a4fc1340e76518517fc1f31f648d91594c2fb0bc281102ba5760915c29f9d205099eca265a30485ff0a2ff8fb245e22f90da2c03b3c125a3c98c08824cfc60f9c58bc774533a49f20a67f15dd580f4585ce37aa329b28f85f98f85fe1ff8456c6713e4eb7e01c7d5ec62bcb2f516051f86dd587c421727fb147f5a5e826ce1f028a41c222d8fc3e149443f7a1604cfc76692899c52532b9f0440e46c5756790887817f8aeac0789d72da634e4ad810874721e29d90e40e1f30e56c56cf2d03e61bd407cd447271d903e582c5211168f82b293f03)
(br 171
(k 8 18 0x4a8c521f1682af62762c56591953ac9173d94406e7efc5a1bf45a517b5185a2e119942e3f048b62c3c8545a347e169447f62885c7f2a5ea7eb532a31f1eca228caa6516525e0189e2e92d65a7d16d75f8062e4e16de85a8b193293e32c587c522d6ba8d0e124f9ec52854e80d7a170f97b381f528c4d835467add13d9e0601e9878290351a889ea632717c560b4d83f46320c9162d1485ee26d709390576222dc2e3219e4361e530fcf834a335d2a471b8acb20dbd12ad76b1483456a3096513e4e1f16a2c594287ef4fc8410d6cca1189d527ef6658345c3d8bc7e2998b12ad721bd8b42e994594832d6c6f559d89e82c069f1f57)
(br 176
(k 8 19 0x608de3927048ec7e568583d2704874b207fb221b76b6caa050d978ee7c3aea08cef3ec108decb21d3950d583f3b0b8cef669130db5b1c8bc7e659f0fc2ac11d0077e91328b9edcc2f0593f018e814ce0ff9d81d433200ccb7e9150a88095b50aeca2656e94228724cb575a10c240aa128b58391e996ac468e2bd42db2ad585c741d579fc5946030581f983ec11e64eaade913966f4727481e8c5b0305a7cec32de8cb469f2a8141913ac40d440ee58162c7c3f5685f237897c3f01958a2950b8e8018fb74b67658a8cc8553287eac5e178b29)
(k 7 15 0x1e45ff32ab5caa142858ba8f55bd21972c72b6278fe2060b4f9d82ff0bec765d88f7b62cb8b1e42f8ea347762032d0ee99572bc846ea7c7b7a5f5927cac2fbb5d0a7f28a2c142d2d87ca61d8b43f56510fc3e05169786c2d1d9f8b5643da10d9443e0e4763e5f9f7f1fc9f6917b74765116958361f1080c132d288e827161252bf)))))
(br 112
(br 151
(br 108
(k 6 15 0xfeb4622f5318142a34ef8394c11038853c2b010392b088840e31008147e1f3e2d8b89f2d5fcf28d18af8210f536fbd85fad298c4021b1d)
(k 8 17 0x3f7855d83aa307498ad3e2148c74253a0af2a7f6517e4c23e614777413089fc642ad190abd21084743cfca61b0fdc2316786c2fb32c36178aeda60fc0fd42aed941e1a0e02f9e35db294e2cbe00f30d072981fe9e0141c0456820e854a9bd86202562553c0f1d2b868410bcc345f513aa641c318e8d8a9be1b4f814a90299649b2c020711d1aa43672952f4843a1e2e32d0a1f9bd8a7164aa8c5d321fb2c7402265e4be051d4c7960e7f132790e82ebe1f99fd57963a8243a992bd89e80e3d85c3a7a27f90a792141356cb0755a7b627f2b0128507e6e3f727d885727c426be7942838270fc1c227f2bbd8e47f428b824694f10a535f1d3d0d5b))
(br 166
(k 8 19 0x51a643a4c874ddb209f2ad6c8ffc04f8849e4bfa7f10fcf2cf406b6e35787e171f8c9bc3fdf2d99436658780f5140a08cacf460fc5e23d658c424cbaf1d4143987bb3967533c47e060e07fe413f2986c3fb1e87214ead328516de59e7b960791c7e620865e555dc095c76691c9942185cce1cadaeeac1d9cbc8781ee9678df6823f032b053030c4c63d2f98adca5ff5687ee5a3caa42e43168392b0ac449e658563d65a2eaca22d5510878650b516430f3d194dd4c0a639f)
(br 106
(k 8 14 0x2c44731108a35e556588eb6d59623578deaf65d6ca97a8e28d183b3c588b41a2e1f88c36cb072b0f207098e41b960608d640d23a2cc55e5d86c238516a2c9511da90a1fef85516bbad0372c1c06034856583ea0e1ff18958480af76791c939666c061a1680981aed3647cb428b95888ce0308dc23f018af3f3180c1f7c2ff092a670197c1c0300c477c1bed97c2ab1b2b5465197c9c621a2e07e0394eb434372a62cc8ad6429d884f30d8b37)
(br 171
(k 8 15 0x47f93e5e731cd687ee475a8698f6aec4361734c86219f8fe7b3e13f563fc85f67a21cb2b116592f1ca8c7217893fad39f5195b7c03ee0f33d1c938f336210d19c7acb2f86c0fdd96569913dc368b17f98846658c43903f4621af6658345cb21d87eaa439f07747161c8d9b86e1b834a6df27e58187e5b2c8531e72d6cf462024ae3b3d188846e1e94dfc13cbc3f7272bcc868238bb74b26e360fc069eadd6c76f61b0bb3f338bcc7ab12f87ab61b172b85)
(k 8 17 0x473b90ca2f6590a947163b0d8549c9d72d2a0d174f829d597f72c3f338bd8742e8b0383a8b0b8686f70c85c873e7a035ec17fda41cb28b4f85c03fc35022b2f0ad3e75069ca643a212303fb0ead859119c814340d07678dd5f108767c119c8740a214cabd03be7e04c2edf57d6826af9501c6256578f53b46388bc596fbd1ba26b31885d1c2b4fb8dbe1357a8c8e4618ccb282f811f85c1a07e6d92f8f41c5606f4e58f206e58fcbe5f303)))))
(br 119
(br 106
(br 159
(k 6 10 0x183e49fc6b6284b441cff021100c2c030c40f3f5580c24271168868392d8bc1a4e006bced021599)
(br 103
(k 6 11 0x1be4060c80935a25631ab135fce40be4b71f8195807622dc0c2c44731082cae392dc443fd100f15f5da14dc061a01b92be06dd96a368529)
(k 8 18 0xbe672aaed5e39376781609d302422461b97a5f57d6a15764a949f80daa4d8060d0fcc840a264d52fc83ee5f5986e559f271210288c3f33716c169a0c57a42b7d19105e6a9093814320687e646390195a2335a8c2710b14061a119cbb80f1f81f61acb01a044a8c4a4855d8a4fc4603df090a429d528cfc5710c8857441584dc75a394d070aec59959ab4118ac063ff0d57832c507058e4119dcde0d01ca8e42dde80d5e0b99159b902393f82c178ecfc3439030913e627c814569a158422f0d0d88ac80ad2a85d51f8382c362f115aa30283b3c7e60887e56a335a64c41581c9fe11cb0e16a958255e070fcf242b03856873b9c8b73211cb0301)))
(br 151
(k 8 15 0x291b34b74e301c423725654ae313fb989b360d8c8b8fec9695f2a9e67d46194dc4f99095c65068ac0a0e750840a0206a7b5409c0f10da84ad7c21bd0284e2bb2d1b545c692041a62a15d40e4f0883f8a6cac8465575f0bee0fa37b5b05f9f0bcca4d2172a8a1292a8fecca1941e2150b7a44914eab81c426fb0df70a751bafaa4695543ca81c93dd412112b8685236fe2c4e4ae0d0574253320c40e1b068b95417a94255005cce40f90fa33f)
(br 101
(k 8 15 0x64a440a012b268dd6a0f4635627e8c9ab328ca5e120f5bf5a9a911baf87f3044277a2104c2417cb6456064f828dd3204a141256df6ce981126e485ea853d2859522034caf8036e809340900c28dc37378ad5e56cbb2f67c760daecbe3fb0e60f1d86dbc0f948aa45f2a1095c5f3203216ab40d08ec36fe7e0be50a7f3bab4028db74bc1ff0851b83cd32ad0715dd8367637c0cbe055b02cb615808dc9aad17d5)
(k 8 16 0x691b4fa642b885ecaa099d89e172f1ec9e1d9ce8c5d765904a643b4f2f064127217a8106e9a647eebb211541e8bc42f507fc9d5cfc0d9d97c5e5b0aea8d2bb0d854862b41c16372b48107559d4363da34c80e47ee3798bcc5e23d56959fb2c13e67a27fbb4d279cb05ad80c2802d5bb5c6761cd0a0126e481e27f027b9e6559643429fc8427cc6522e6ed7b0481b76d59e50a0f6ac04fed2b61ec9e22054c8debd0080d5e370fe6f63b4c90c1ff436d903fc464e812f5022208ab502025084d19085ff2187f63c8e7be398b9ed4346214be1b8187f7bea199393f0f))))
(br 105
(br 176
(br 217
(br 42
(k 6 15 0x3b96990081c3f5188f73e0b518f834be40834ca5f194a5aa7b0ba656c1880e44be068be43e17410630d18a08a43e9f8b)
(k 8 19 0x9c1a1117c7e652087c37660e8040f2982c4e591f08cc801d54587c1fcf51828820f1447c3a2e090017d1fa7d623613ce2cbe22d4c1e5f0d87f682048440d8753217ab1f8792e1d4f94ad8277485e6972d82d3f7a3f1968cb1092f8b653031f01fdd5875a532172a87ad904414f8d8531605cb6361d4bea81d5f3f05b079b2e75662996c1732174b8f9ff52acf9194361954c2ea30280e061e80c3abe3e384c6f6171dad8e61fa875770a03e642e2ef84be1f030422e05634116c3e1b0ea1755165f901f997ded6d1605f2e907532170b14cb87dba5b0fcc1d0d03a7cfc0b888a4fa5781c1532c60ad04175b039c23e061970ab63f0e85c3e0256c2e17aa2f5))
(k 7 14 0x11598141a14a64eb7a0449ea290345299599e87e60527029910b8441e825f3d80b3e3d83c7a03148747d44c603115788d3217b9640e010c402b3068280b513aac47a4efa579662b9d0faaa1b45a141a46578b60e0380cb63f330217aa30bdc1e21771380c1ea2be048c230509))
(br 121
(br 210
(k 8 16 0x7a06a6c8d3e3900662754fa6d7c75c90d6eab1118f436119587d4c2d1594ebc971dc7a4fcb9886b01cd8b4349901a2c2c2f9f94d0ad521504ac449f0d81a750f4ea9e1fcf8b655160d8fc3f8b6b10c5349cf8ec0a3e07d167a050be3e5135614460eaf9706c7e561213c1a234c8593e1f0abaa6c11af90cf416071fcf87d2e08d884812118f422090d67b782a3267c2ebe9b20a149f0bccfdaa5605d7d680f983cf23f3135877139c415b64cd780c1c3145ab4b4169f01)
(br 189
(k 7 18 0x1815664586d620f320a6c249a014898c0900819bc0aafc91dc0fd2a98d5e01409d4de0901816072324d3e0f01844165c6ff859009fb54440306a7c152256918239f092b01b07ea6d66be6f05846bb85d7814062b99)
(k 8 18 0x43092cf6a5d661521e4f0aa9968b1091f1588ff2a65526155f04417aacd3cde550b41602028f8ac2faa27c880217a91a27a442e07378d89ea65f2d014ee1103502a94f04a0a5c07058f819c21b1cc868d0da142e42ceaf82e08834140d02acc629f527e1669a0aaf56b182daf01e4dc95f0b854b4abbb008094d82d66a7168514cd69915ef2e3e7a0514c1711048092780725043e9703056360893d2a0906d2a934283c2e0b520bd50a27a5452991b5f0f9f83ebb428915501aa592360fd52912445c6cac2b53154b7544d95516954286ddc2eb333dd2c92c9dc225306abc158c5e223)))
(br 171
(br 164
(k 6 12 0x3f2b8eca217dc682bb2d8b45c511dac824288ec2462274f177363d08d32b73d4da9863761e290430a29189f8b62c4ff8fd769b2196c538b2f40a431f98cca51299f)
(br 188
(k 7 12 0xa23b16ee9678f4b4092888703aa3f0b7aa209f8be4043572d76825b338a30a2e0e421430f2cca42e23cc52b67081e190b8ee1486293f7b13ea532965af814461721994651b5d82e3b3f9f)
(k 8 18 0x4359af412a34c992a34cb8e2c4f989e3b5502fdd5e58780c52b60ec7c1e5b2983e5b0314a2cb467ba47e3b3896c46752187fe5b5d84934e2b711b58e5541687c59765b29872edc9299f05c3e05dec373e6500f39f20a2c07e7f4c0f32a4ae65436a88dac72129b07c850c7623e174fb589f1fb541e62377bd0178b4ec42f51f0090cf62315f22e45cbd18723d878a4a69b13792821f030b028828b6a94428de8820ff4068ddc126aa5c26c14ca091c80cec1e511f03c82a3548b9329e360083667469547c5241459680faf4fc46639708d760a399f31)))
(br 166
(br 188
(k 7 14 0x2f13893e5b708b20938b28ffce101d040c27eada4528533a64f41513a64721e64a0b3cce069f0482de7c3c521726e48e35a02f50f33bccb9e9682f9409cc3617ac2aecd25b168a65c169496c82065d8e4c7544f949047aad3f)
(br 160
(k 4 6 0x7414585f73103cca2d5a5a3f)
(br 172
(k 6 13 0x5f23b8fc84c61e964721219fe52090c89c6c13f641392a65a0be67a0cecad84f981c1227c941678fc3e060393b29f7886641f5389cc3209a3)
(br 184
(k 7 14 0xbd139ba9d659bd7699b3048731f9e482670f9f097a553492ea2290e8c6573bde83caa3ea999154e432a8aa59e39092668c6cbd02cf97a55014c607cf4ca92af28d8a90f0e9dc525533c631bbd790486fd31825aa3f702504098b2d)
(k 8 16 0x28c792c9dd667127ba96412bdcb0a369ab708e43e293381a656d1616c240f0b9c56e972d8df607feee271495ccee50be481968fc5fcaccaa3b81f4f5987e7a603b56e38b0f8bc417bb88485777bd9f0752b485dc5257084aece63bd05e2753789c70f69c5aa3f770ff27235db848570490c82650799dcc4e0ffc870218cee668cd90bc44583e72ed93885e3a6459f92faa0a5d8cee10bd5aab611f61e292d9687fb03cb617ab844f2e67881f35d9c72c7c178b6596823f0307)))))
(br 181
(k 8 18 0xfc5b0d8c5da07219da5b5d9e9940a3f9f354a2bd1d0fd0a658b0a993288684f0239218b303f41c164d3496acb02f25ac588c40fd0d07d6541fb4c46cb071cb3c16b1ad4f51865078c576850d10e0453168200c76b62f94c065a167b51acb388fe7c3d4f96d763f2bc08f4e2b71f99daa65bd1de8cb25f177962790e5c3f710327ce32d23070fcbd3b8e6c45e8f6ac7243769947f3ed51180c2c3fa8d50b6980ddc4259dea8c46621f9aa2307051f)
(k 8 16 0x15e5500b59a6c5e26318bb817cc987e655c4f987d441c4ac1ea03c65486320ad5cb6b73898ef4c9458b4a65b4f8ac1403d881727b28570a6317c87f61f1187e6310a62c149a7259602c28ec86218ecc6bbbd1d864aea32a9460a632711b929d1da14a643599117c2b86aac17c6d55d86c152d1728c62530585f203658f81602f90b996588ebc62658646206054f0620b0d18da732298b7741))))))
(br 91
(br 203
(br 113
(k 7 12 0x159ec37bac9e82aca18a74162b2c84203b7f2d3aa377414082daf058ad4605a7d7a625351d5a074c5b03b8c9eca209b67b38a04425a063880d66810393c62a33d0109fd30e9080cc16528c56461205a1d7507d48c0a09d1)
(k 8 18 0x3788a04a30902e9f28a2c5202770caa975d10623dd10a5444437b2aa4240ff7446cb49aa77c49d48b87c0902409e16528caa0d3f24c7e2f44021b2aabc06110485929a911a74b416c59263ea224cca0209a6a3422093b27a936609487c0f8fc1671030c4ad169f01144448b008f7441f27215834b10b398621f98ca01ebc0ff02ee8ed3e2b294d4083f307fe5e9698994b6070ec3ff0b02cb60629cf808ca3f5988c8b3983ccd6209580a760289ea81158c68c24b301e66f0940889095ebd0068e595181e60620b2d2daec7e06af458f746723db049e591e8ff4299682c065b03a7c8404609440f35181c847212230ac7e3d1193d7a09d11d))
(br 210
(br 121
(k 8 19 0xdf6494852171b0bd4b50bea123f44798bd7256a6f337c224f550b7d2a2348ee8555211824740bd42422b56fcfa98b23d6f9d5664f8adc61607ff235982c2f59f6f8463a120757d68c41bec3d2f9a84bfe00c72b313eca841f31e9d7243f74fab404b50a4fb7c9d5780c0a970bfc771a1d0d83f701219be499dc29f8a90902a6c0fee7c1f308c1d3d0d6cb74a90b0bec0a9b4ba99230a0c52e0a7f1600c799f0e968542e3f1d82a53051f)
(br 166
(k 7 13 0x483b3c1623988623faf0627103ccb49e5b1f818e81f752e1fb9d59e03ccc40705849dade389659e0672578f59e37d6d42ab5794e5caf0305807cd1cb4c5a4af0fdc05ec8e48e625b03ab484458391c62130888447d8b61f1f9e9160e310922c3ead1f8c442cf6f9f)
(br 171
(k 7 17 0x1962d3e4f0c4ee555982deced0b9ecac1629a7cf436a10f8c4b40d1887e2c310148d2d7186d47567600c34b22b416707f876974f873a31185d3e09018582921994b63f1d86e7c47170bfc82592b02c760915a7c2ff310ec3d6d8ec4716770b93cb27b0d3917a0910af6172095d88a12b23989327729ab456590d0df25b0b90c7e1f4586c76319f21)
(k 8 19 0xbc5464f118e517bae90bfe56118e4359eaf0560a4f03cd32471c9880c47188ad2e9f599ccb4ca511daa4e4a104dda659f0aa1476d22c6b456052117fa8b54a14a651608e8ab1199d2b3e15063da1b2aa34a63a0e4c4329f3b0e4fca31c8aa3a655102ff3129c58f8726903421118380fb27ac8ee1483994424f690ff9363396473ba1cd480d9e31df16c2fb039530b1602cec063e821203a15692307dcb3392780e4ae7dbe0718969450a3f14e2c2b410916c7e851a505161f1468c640d19c3af63911a1d7b1c85dd2072d188b65316c585b8b16b8cfc311f750c456a90b87c0e911f8283aad5a8e4412b05fe070e988573e5321d1))))
(br 113
(k 7 12 0xa60d00a06841abb00b29fcfb161382a26c1408149a3112e313d056366ca9b3dbee503012d2c4060d4093ae605102096093cf4ca027f5b1943d32cf83d2d2f99454a43103594010311a048b2db7c1a1888cb60d6fbb8fe3158835821315849be5b01cb41)
(br 121
(k 7 14 0xb9021c86abc3f3ab27f824de607568c4027a024743605189180937981c6c8d808196aec0db7c3a5a970b8fa14af07c8c5207c250a173d48c58318b0128b4723d49e054cd490256804b5175e1491a5a175f3f)
(br 89
(k 6 10 0x7e1f88c43461f88c2522af2bc21031a21f71081e623092d0cd781fa1f01a8c464f68bd8523d48a8c3e0351)
(k 8 16 0x102050908812060262d827a4ca7812ca27bd8821cd9e65205d7d5e53058085ca2a14587d9e6ca0bacd32c13b93fc0096b2d3a8b3d1dc22462881827fd944f58b01916a223a3304ee4f05632290b99445ece4550d81c551f01934c92d84c366080cca3e2b0ba08ca02a6422c147f89d4b89ea9f135b8b22c8d0b83ecaaa37b1dd8205cdcb21b88918012d459e81100964162b2da085d94c1033948b38568d0d814022fe58033ebd5186e071582c7f1c86e7ca229518344d1581fa124ff28c7fd071582cb60d04a8d05ca0c5c37a0957c58a63e05d7d7a8b9f6513ebe18d788593bd003ba133dd19f80d373646b519d7759602090321))))))
(br 100
(k 0 0 0x0)
(br 70
(k 8 16 0x14c34a985dbe0b18cf94af8af01af45d03aae33c8094cd23607fc4edf0eb76144081ba21d0080a2f0a06be94c0d0f55ea653162f9a23c84a84ab4fa447a7f50d69529f53284a113012905c5fb8c43f14b808d96916d51880234b56b4108084472c14706dfd321d2904d16070ad5e031e80834690e804128b6fabeb5f4fc0a41febe01d5a42c533de8fa29338020e0a4bb2c1f31f818fa650fc5aa51658fc24033d92f163fa30ffa3f1d1f)
(br 106
(k 7 16 0x1580705e4a64dc051586c05464d9aa2b0b9b81c324fd105c52a340a74c1652783ffaadf45b3cfe1f5182d324fc57315526003462b4ce8bbd947f45aa4a49e720aaf5229b03ec6c80f24566b4cb28567f0ac06814c8ff742e523b8268c84df45a44c115133babd05854294ce0a05942b05834522d3faa45d9c40aac85174997f243e3f05cb2092b07fa4f997d)
(k 8 15 0x332e4ea853e2e3e1d2fa17441ff01abcfa290f954fc0d0a80f939aec3b0a0bb3802a60bbe8975305f63d7f428fca4a329874fe51858fc586c2ee5c2f94ebe99c391f3f8759229d50a6010bcc2e1b2907f64afaa4a4aa1d9f0a4a61d3ec5a882e1523a7b0bd5856a7a21ca7cdf6ca680c02812103e64cab00c24f2e61b054e69f038c403420da845ca45f0d95e0901b2474a9537d01cfa6f0e81d3ea04f4252217028af5031f2d)))))))))
(br 174
(br 146
(br 157
(br 180
(br 183
(k 6 13 0x2b6391feed931ceb8da1b0f3e836bb06d7cc7252ec87aa518ccea3e5e7b02471199f74dae753f0da1e1b06daa5e6b9fb485e9506d3c8f359c46612612d)
(k 8 16 0xd90285ee2c8941e66b894e25661a3b74ea7113ecfa39139b41117bb167411fadd4a968781c87dcccc207ddb4ec0fe2a89a45d8483ea0f08f50fb9a5962de93697a781d8bcc3f985fee1e95d9785e7d3304ed9e96d388280f6a97d044133194ff5dac72f48d6751ca94567b01e64f219074ccc15f49781fe9616b84e6f18f8a7d476db10e3ae147ae61e9588f419f4b686f32b272c8bf31b5aed6749b4cc14d70afa44e220f4dacf334737011511d99aec8269178da69179c58a2f703e5f5d978a27d333491ce20a066cfd27478440ac5d79b))
(br 196
(k 8 15 0x5e588e3ae2f0785fe823d1860158a99989f3148edbe011b041c34d83d9c41588cd2e0fdb0bfa361fc8339bc86598d0da0ef85febe05f27b2f438f61ee1c0f54b30c4b673e84c6cec672a80200b38d803fe1c561bc307a6d0c930da8d1e5f7e4a1ad9c17f85ee4f30c9e5e4309476733f948d97f540bdd64f6270481f54f618250f4792c5f61fd7e336f8a7a5be0a2113d47a134e93cecb13588c421e2784886274783d626b119269f86ce4e93a133b20886210f03ca2b7046cf7478dea0f3239ac1f5df274593e9bcd2210f39c888ec50248e0f310a7886529188e9e09c31b09c274335876a53999c14716cadc8c10ec81e6274fdb2d)
(br 176
(k 6 14 0x14af2c343b89857e1107d41e9d07cd8666391f5926b07cd1ee2615f91c6c5f94f5c11a3fc42c3620648e113d87dc270c8475c460bdc1f528af58a0f2384446e9712b)
(br 68
(k 0 0 0x0)
(br 188
(k 8 14 0x17894ce11bea359e108cc2f324cd36e613a537ae4e5f99c5e6939522178866410cc88db2d460f39d0cc6f51dafc6734c38987212df8cd22866a9041e69d7010445e4db540f4f8a18651ddf84f98c978bdcc24d91ac833b1348332d3492a9556711e996fc1e616afdaa71348bdc5e26c364a4101e3f31e969365907d4425e69430445897afccf6903f92767894b74c0fab8918826943864e2d51788f5f0c3b35c53790fec4b2511ba4cc43928cefc230c84387118bccd27e0ec1e670ccb8870e07fe19309c47e6b7232d7b)
(k 6 9 0x6a92d76275f97e0fb59a5aa87531937e6aa1d26695fa9ba6c4871992ee235845aac2e26123adc692de1daaa6239bd469bf1788768710f54d26bdb2d))))))
(br 163
(br 188
(k 8 19 0x5a17288a37e0bfb4bae0f1a48c17b9dc520f13fc465e35dac461371145ec1fc81fe2f05fe13e20f31789cde64d0fe695b21462a2d3be18cc52916f04a2ac513b046ef603ea6f03fd623787dcbdce16dfb645ee2c8de6e9610d5d70bdd821f56cb89e86f2d00f6fd89e54a233dd0bcc7a5bce139acde07d5b2e9a5bf1dcb26fa97b5c2507f27a517b0bfc28e084daee29b7501f217b83ee4f89ce4f883ee2e74ac9ec5927007f83ee772cca9445cf7a607dc3733ba5ecb22703fdbc2d1e85c8246964de0fef3b8ddaa7111e18b2e79b11)
(br 176
(k 6 14 0x5f83d97a5c661f725d842f75f8793334afc8362a6162c3b6115f8d8bf3d0cd561b259e4556217f8f9a58abf5107a5fbf28a6ca31f11e7)
(br 172
(k 8 15 0x2f846473b984b434a1c3e6e94dac5d5ae0bc3c76d7111d2234d97b5cdf739daeea611aeee9b00877a51dc3eedfb11951dce26b03cc0fe6636b4db884e9b15388f84497cf4a3946138b98f89c1fe2c4d6774d99b9f14e76903374a45ac7c9b4a8e8e947b5a6c5c027b2f511ec9b268bc7d8a6fa87fe478bd36c533b5f8413935ad2e225fd06b43bc852fe96e135ce738a4dfcfc11358ecbe1ddad462921a6db25e711f0bd6207dce2d64da3998c664895178b58ccbce2872d3d)
(br 140
(k 8 18 0x5ca23b02ff3887cc862972a6c740ff518bd8aa2671daec7c1dbf1f8be12dd654230a9c4740f11a3a174b03cfd7e36c7e9e750baf87dac0b84c751cb43c9983cd243773088c2631afc9c432388cc21308d7e07993ed8252a5a290aff1383eed6614d8884a5f07f77e1175b103a0a9d8bc7dae691e4b47e0753a2f62a3556a2d7339a54c2f30cc0ec9886d23f88e1e2a275f0fe27956c9f94d569bbf3d)
(k 7 15 0x6f3081fec32c87c665fb597f0ec16aa6c05eed6714d97b5cc2c91e4d69b335fa9ba464df861516ab5d0e695fa9ba6c46b3bddc0ff3780a8e8a487da8d199ec1bd5dc02db0bba5acbc1d618298e83cc9f7238ce1c4747d880f9bb866533fa3c5e2d6074d62743af8fda6fc11e1f71d3796455aac50746f574b4b08a50bddd30e03ff6cbbceb5bbc1f5712d)))))
(br 165
(br 172
(k 7 13 0x168b8bc4273872130798d67b0a9f4829b172704e0f307d42d13ec4e738bc6c27414d8bb0c44529f42239108b45c270e03f27d1bd584dae709cdb7d25ce44211b7093513daddb4d2e74de29c5dc30b9dcc97c51485551259c58e3e173bb5a5cbc098b9c5f42f6905)
(br 190
(k 6 15 0x1ec4abf4762adc0ff07cc722dda6392537efc5e11170c73b2887d57a292f97aec4e693e839beda0a31469b7369f41c6e3977)
(br 145
(k 6 12 0x7ad6c503ccf41f367b69846d01cdab13d770cd62de01e6c76d7492cc7071e939d23d0b27a336d00a38dc77008dc440cc2e5a7b1fa39c4b26b75)
(br 208
(k 6 12 0x235b6173080f12c8e4e2052727d3338938e202309c7141cbf58844dc1b0a42641bf469f46c0ec691d2cdb7903cc5e234f69e0509999680bc9f21fa8d9bc2d6b512381e63dd56d)
(k 8 15 0x27828b5ac5aa4127479c44fc53a838dc5b87d4db13c5efa0b8dc537a1f70dee5503cc3923d5dd7a29378fa0b8a099ec7e71178a421358450e2e1787ce2a297757303eea2fcb4e71fc46f5750449d8a7a03908b5ac5df24e3d17964358e775d4e7c5072fc07c5089b83a0a3703d42ab703c50e666917827ef7a1cd60700b8a594391c5edf3c7066a3cf0c2664fb81e60535a1cb43eb58dc0a5907db3146b34ac50e4b2d7381cf42f88844fb378057d03fc26218714a3d2891cb4f6d6070cc376269756d3b)))))
(br 159
(br 196
(k 8 17 0xfe250799ad0e0480fb84817a42e07479ddb24f8b593b4a09235b80ff348be64e590d607dcef14d903c82eea50a88c438603ddd4a237d1ac1f734939676cb458a99cc82df0241ebeab5f8fa39dcc333b03cf147b3e939650e24dac24b4209f6340f317eaa88537f0952d7ee9192e900b6c1e62cb143ea272d0b7543a412cf30cb96b541cf4bf30c6c0e0858ab13b0788c1219e0b0c0e97252c50e62cb8697d628ec14364261c0ec358c68c5973488decd9212d75)
(br 140
(k 8 16 0x511d97d82931c8516387f7fb639b11a469c3198ec2e28a94a7827a11838768d1999ed90bb15824a9fc2a4b3bc718b86c1039e86662b59dd0ec1390880f3351313bc1e87b261b07e662d6359c90c8e369310d88c7310f94d770e168fd76d228e0e787e310f5addf8a230915eec72885a3f18aec6707e4eedb27dce7646919e5a0fa8845ac1c045bb5b3c3ce39447e3908988f41263ab734a56fcb47933e43f3c7089443f622327)
(br 180
(k 7 17 0x314b07d458e3bb1422097b20b6c720523807046d96812c5511c845acc5189d6c403cfa1b792c42a07f8fa892f4d7623330c13d87844e4bb208e7144b1688df4c169b70229758a3cee1f503fd767d619640a21f73bb2dac5e6315d8168bc472d6d9e93a564248f1f4a32ebb75119782f328ec7e391e92d26d61d83ccb133d71265a4b08c5e6bb638198f8b7a7147f161)
(k 8 15 0xdfe05e28719e7a5c24bf29ba89c04b15937e316fdaa1f0bccd4cc362e90258a27108790125d26179ba965d25e198b212366c5d27f7524f143927bf1f4875891d2e217514f14973493db8eec5612d11f26792a1cecd217209bf7f8e2bf4ee4d35b15447e110726b2f3080a8fa34faa24b118fccd7e295d44661698b275118e846d633250f9b64d52f8dafdbe170f9071c615f90544613d3a8443ca8adcea3f129ac5ff33b131))))
(br 167
(k 7 16 0x11673883fd4a3ae09442cbabe9a418db83f335dbb643f3738cef58a272d4a97ed7078da426917e39f4e96c9b47483c4e8f2d3ecb9a50e0f8fcd382ea17b9c0ec6ca65e4323b9cb429330ec661c43ea5ec51f07afd446a9780b2f529d8a43138a3ef405c6d4a5e292184c1ea2271101)
(br 166
(br 171
(k 7 10 0x3ea735fa897e2ed74683e4ec6b091397e7485b9c0e33cec976a93959c84e6b048096b6aa5ce272ce738d61e0b1ac7d2ee60f05de825198b80b0faa75ddae760d9951a1707a891e6b092f0c4566f388f42d0b4ace70b1ec38072fd5c3)
(br 155
(k 7 14 0x1bd82ea37188faa2c73bc2d338dccc171faec3f0d96f38f70dd20fbadd3a3b28df88633d73901666676cbb80b1f0acb47ebb0395287dcac1637369981d29944f65b7e0bc4c76d25470e4ea4e87dde3f3d3d9947bc107d4a2e207fec7128f73c0ff386c165ad71d47ad77109)
(k 8 15 0x639d47a5b8bc2d05ef9e723d1c47aeb7a388a2b762a3d477dba3d9e72039e87aef6cbabb833d5ac2f71e839c41637271b4eac71a4ea563d1d58e976a867b969d58eda30cb41f33d0da0f9a8afcdc16eda5451751bcf4addc41349c4a2072ee330fb96de8760fb9dc0f3ef4bb54ac7a7118adedb6d03e66d5f9b93ac86b31f646ebfe71a64a796d1e82f70486f61b68666b36addde7aee272d0736e1c8f4daee479385908db5b9dc3c661bd42798fcfa2dd95d8cf9c4a0e45ee7167b0cf6289058f8220cb958336180fab0cdeaab33dc6c9717379692e6b6992b681f51209b28f703ea2253a4b425c76b072660f3e8965d760e38907547105c7ebb55f39b57ed53747)))
(k 7 16 0xd9d23d07e6d441c989d8e7170ac3d9b74df8b1333b6a9070c5a1c70ca2ef750e9bf6ae19041f71d9adae120481212c769d2de90b70d6e1f5865a5f118fdecc1910b8727704847a610826dc7ccc1c84c3af6674d86c2a3e7d3b3c8241ece47c12a204b4f38a55f1d47223c3348227609d70b)))))))
(br 121
(br 102
(k 8 17 0x7b17f805b20be4dc824d244024d4b86e1f9934120b710398f4d008dc3c7b0bd40f91bec570118cf66e6f33126664b1483c365e5f707e6316c902992b14a2f99049ba62b6c858346e0a3d03c229e870b12abc562b838bf1088c4c687028bfc3613d02054b878525f560784d26075ac3ff2ba1e3c174c8c405bd8161cae13330103d1bc4317bb72509e238f4b8143c1b1588cbd34333c92c366e05376794ea4cbc8e8204b4d48e10d874fe2597094fe970745e8d5d9fcf61717f8f66e13335f)
(br 106
(k 8 17 0x26173faa4b4ce548d8f3960242f94b49e481cbe3f8124f0b8fcb8265f658360260d7a5c3e0087d87020081c25c417044722d4f029acd3810681c56c2912790d62078a9aec56017084f2aa34c2932555257912545c6cdd15922c327824ef1a965a2181e2bb29b84bbc93872de406c870263c33253c2ebe2dcc61b1fd80b13aed3cae01991f05c071f5d8ae5cbc8e299b4e14f3f83e619caaa67f03ac4dd1df087fc708359c4d3a8d0fd4025933a4ca67f3053c13810ff94aa9438c63fa4d521a3f30a6c6a911a1d03c20044c5e8709305029f865a1701e28d11a130b7f0fd44ff8d80fbe10671b70a341f655cb5d899094690d8246b040f1304542d6237531f33)
(br 108
(br 98
(k 8 15 0x1825704a1c9e1d4985e61303f5ed0993d1a7f1541e7f33a1c0d438bd5ec60a78ac4687c30494a03e46d9213468e8bfcce37db94be36c1468c64f4684d5e810ff83c874383ff0293068fccc146a78244f0fc301aa912ca81aaf2fe09ac07ca348e552f9461dec1fdc6217984d262f5468eb68c14f0782a07a798c468143e18465714b04c10f7b0bee8d0bcd263aa64999d02078570c3a7b0c65903ecabd2931581e675470ff9bc092a8570c677b07e08f64f54854a29301ea9d1d870752609570106cbe0dceb042fcc6cf60f79276340799cc65707d91a27b047a1f88af9438be341f73a0987e79401f9871507f6a343a7b531f)
(br 182
(k 7 12 0x8e278f45e21f1191d32da4c91d34dea0398c623db587cae3d23e2844ae359882c9e6f517a81117a94c47408f82423d78240a9ab1d3db0bdc7223039ec721e46361501f54d35e6b1ed5c690da4c3e27b982ca67b6303d4a62515468e4965f499a434746d01cb3024d2b)
(br 194
(k 8 15 0x12636919ec3a59af1fcd29e0102878bc0089aa45e2a0de2e12fb964dee72351f22f39c9fa364681eaa3e264a43e150ea986fd07f51a1102a0412012b9ba6d548948d913d8d29e052544a37d808784a2e7386b1581e67107daa5ce930df2db1581e6872bf9cb29337db6807b05b56e8e03ee6f52b1b5ce096b2b808d81f88d87aed7f1495ca63fca049da4a5787a4dce1f00ffc0935ac091cb749a4f529dca61f878d04da429c684cc6571d00fe9ce87499becabca1d6d1b4b)
(br 50
(k 6 9 0xff9ec093743c57bf8df2b244b3495e0b79094bfa1181739587be787ab05cae3fd28f27f0597cc5ea2c8549e3d8784a0f710461a57318149e5ea613d5ecf1739cf0e2b4d)
(br 62
(br 166
(k 7 13 0x52387043a6b0f4395c510489e676d1582f043a6b0f4395c37b595cbc3a8248e710e8e764772389ce21128b6f38d807dcaa44ce4f04836e70ea35ac48b9c6c1a3d05c751b0e075b457aa5725)
(k 8 21 0x1a630288ddea17c895c48d27978163d438d6c1118f50e1a60a04ae872b2bf9cde60682f50f06cbc37af38ea2f905ea2be917f9023c86c223d3b15e21d0b03481069ee1b0412139c456d30bd4e209256c8bcd21d0243d1a3889c120f503f31788acdee1f70c31b0bd4524a8d34874db1e8781ae2b20f70c297b6f08727b97cc2f11fff48530bd44f30ea59e45213154092903474fe4a0df617aa597cf3ce14978be5b463438f4ae17b4ebc8d0bd3c0a873595f6461824d70e0f57f38ae0b2b4d))
(k 7 14 0x46c2ff3f99ca61f0692c130f8741a56771385f61f038752cc114a98f2070087c3a09718d0ac17fe99c437ab69e40e7694c3a3e1bdcf2021e0449e272b98c46771b15ca41a5e558c553024a6fe6ab06648107b590e562983cc66b1d2fe902870e8f8520dad73227fd0eab2b1b0e87c04be65ff))))))
(br 120
(k 8 16 0x48740f101c4a1b0fc098c020446d36c901f64d6497c229b4f988c2257805cd821ee1a6db494479e8e4226089ebcbb0115b882c6d0389c16388448e2705b195c5918d781456c22e158ce1d00abc171c4963e2987dba3a2b00a8928a85fa8584b672a8746c4a8b87407044910245f392556d26a580044532da3d8f1f2501c162b2044a670a8d8361d1f1bb09d87953038ac520104472298553c9527954ee150098f0ccb548ba446c0de045239970236d8129814aa5799058f9520fa3486c3532444f31b0368ff6993c1c6b0b15a59786fb14c77cae169)
(br 96
(br 109
(k 7 15 0x814ca78db6437c8383cdb999842c3f3708dc0b3af382302a6427ce0f499e52e184f2cb0703e43c260fc8bc6ecb1103c5e17888a84a61671b13a7382cae3907cbf804934e87e40df3a1f32383c06649d813303fa1b81c230208a04130e5bb1414051c81c6f562ac5829f1a09a4c332546a44a41f61d)
(k 8 15 0x5ea473d3ae0b1a0417ee392bb9c94170e2325c0e0b4f13d7c5c6b2a80f1331b8740985c0a66160ba752243499ecaa1d1b4dc0414c1ee50bcde4292a8d99c080930b641d0f03607899b64c3622a174f0a61dcb004164be72f837748f607883ee6c2f372886810924c3a55294d6395b97c0f19d0b3304a4707d97c969d1787511541441413960b01119561b2bc092c179a3ec369e011b95c4605295e4175d8f66c29b951af2570dc08a4cc230e68d790dc08360f72cee6e02579901c0907da940243fa0f07da78466f19984e20fb17c6db46f027481e623703c6f020a5731837819b972f))
(br 98
(br 90
(k 7 13 0x155d83d5e4b83c5fc6fd648dc26e5075c10982c2ec60b86a04a44d8e9ec2e12b681ff4683c096547ff7702d3dcaf61b530dd7b5364b843617375105ea13d92a2e57b0b83781c313e732292f)
(k 8 19 0x26c6810080e1fc2ffaf1fe04c6f603d26c903c54d3c021b2a47b53098ea8b0c1d4983bc20b3f9b40101c02b14f148963a367612d3a53813b98c5101ea071ec0a78862798d62a6f65e044ec5e4bc095c07af04807d8b8fe27b81f61fa81e2c93b2bc1a950bb0d265e0909efe9914874c617988b24767f05e61add14bd932292f26d447baf0493f45fe324a2434987fc0a41f6961354bd8c90fd5520fb2890c0e2e608967f3c8752676294b82e5e2f56d0c1098a4ae2ef62b8ae52813da1cec358c48ec5174e8254404770777b0ecd85f6a20933b0c03ec9e237b2f5325))
(k 7 13 0x57c8d2c17381ca48d2f0b8f6c12b8360f3b0ab9c2986caf02630293cbde457b854ae2b94852dae707d9549a1b15ee78f155cf564d37882b21cbe609e91a6da2f973e4847fa4c5ea2b48b09d80f4ea54d6070986c5415175110d1a1b2f25)))))))
(br 106
(br 98
(br 96
(k 7 13 0x109088bd4a178969845fd07cd6201f24fd00f11100e585e6178af500a1c26ce711fa92a3f513f52237c8d82f379469684332e18a221c08a30e6563848cacb13e7054db4950083e6811c90c5e6f2e15da5d960e2985f61fd84cfe17aa8c07880f17f469320101e2220928a9a8c54338898417a83ec1f351804ec2c0bcc1c27c85e63640844ca27c864c2b15337)
(br 103
(k 0 0 0x0)
(br 108
(k 7 12 0xe1021c9709da74b6c167076630ee9404f27f11c98efb425c99fc86132154926435701ee1790fd45949aa54cfe43670ff90e238ac7e61daa45fc2432343bc929b85dc131111c0e1798442f33b85dd3c2f54816770084c5e64684cae0713c47524b930bdbc8711ac84e18c93b338bc86290981361b8724ab1a03c269ddd0a326c121a98b7dd4e8a46cce1d8a4ce4fc90191)
(k 7 13 0x2fb588c4010ff65947c0839dc07473f807a50d01639fc148ed1a0fda2bdc162b5896d4642112650212c1c44feae65afc9626c9eea940a98d34f09bf91a7f03ed97c2ce1ff0bee1fd8866709adafc2f519c86179a554c8d40b5cee29b384c2f5e1155fc04f74fe6732868ca1315427ba7f1798c69933b04fe135b0aa9554b2a992a0f3f84f843ff86182073fad94c9e62f91))))
(br 112
(k 8 16 0x4a85c264749a74bd255babd674e85f24432aca9430a85d9c1b61857ba183c25a526137f05f255a18deec95332c5ea4c8eaa7f156f8fe07fcfe65b24560fc2234cfba9d4aaa4b5dc6e8d54a4c2267519fd97be1e658fe2a531309e6510689ff0def92aa19f32a5917ac39509c72563426caf20db845a2785f20701c565aef703ee271b844193191c565708e188e068c424229e1c82f10c91c446eb21c9bc226d2b8dc1d84cf1b96437589b4de8f90fe4be6be0bee0cb465f721a4c26590d158b42b7f8f3f)
(br 119
(br 90
(k 6 16 0x4839b40b11158da61964242b3985feb11167888137cc9b4fe178ef85c564e40e195e37070889a115bac8c41dd8a211cccc99fc62112c81d3d840b1b812e127a3e4621fc8bfa5f3)
(br 102
(k 6 10 0x47982c0084b88fe2a0bc346e220a4549e2c8897cc0e6f1024461a39a3148aacf3893c2b322b038ac355e0bde64fe1508b79322b598f)
(k 8 16 0x3598725228f07188ac3f505457899c220fb07fc261508aec05225243532a4aa110aaecce13218adc39614852a95b0895487be32c2f518702192b99caa2f34783819c327a982f5298c42d2cc31d865024f7f04d760d002125970b89be2f4a94cdf29670b21e131103cae1fdc1adbc3150230205004ac9e0e6faec0b07e799c2a2c8382925efb863408b3ccf2a678440e9e2df0f69c2113f89c783f88384522039c41c462f2c84976221a570446459873642ff038fe1ebb4f708fe2b8e071814390c22b6da17a8110f3390f7dc396f21b)))
(br 105
(br 96
(k 7 12 0x2ee742a0b84b863e34ab43384b7961b63b872cee553282446431f882d8f3092ca20aea73a4bc70d81b889441f6552594f2e54528ff0c72275d97a5b2b82c7ec616f2c16021b4b66f03320fec16e10096c362ac6c2f57096f2e8c102112f8db68deac37e12d811014d98d0396bb97)
(br 103
(k 5 11 0x17995207e55322114ad492c4eaf3bc69227e366add9c3965f)
(br 75
(k 6 12 0x63a992d767094d8ecb92433872de45b0bcc86293f558b62921b386c64ad8a51a434b8c715804d281dd1341fd3487e4c300d48d81921bb9e4a6814b2d)
(br 145
(k 7 15 0x2d691de3436cb009859e9d0c9353c4f770fc4192332d0dac370dc5f23c1c16b1178888b6ab0786f1c0090c0e32590d9502d110106caa8d2550e0421b2caaee1a5608ddc226596c36da6483cbe2d1f868770b658b61b6d6303ee03ee3f371812b89f92d996f23f0199)
(k 8 13 0x9d052224d3b9586311658365416a357d76cb970ecae81990fd0c03f356a93844f554b3a346c4317c8b6e1298b42d7087f4e10bd63c5b33b742f50bedc396f23290dc214994aa43535dea836276ec52430dc781cfc04591dc9bb22f98e41a2ff43106fa54467935ba0432b7690d8363ff06c5e637ba4c67cbc96b03f50d9d8641e0fc1e76270c88a4c2c878d6323b13868590930adc425b9388e06540f1fa94463b805446d1dc035e392740cc8ce0791a5f7235648d935f204fd76cb974f)))))
(br 91
(br 96
(k 7 14 0x441103896ce156583ec6533aa97d2e1c8b476bb0a8ce15c7165c42acf6d1bb84720f981f2c67169565c0412f7a8d2ab3b0c4249af8ce338246cb746da479858e51ad83aee040d9fc86ce25e1b1c97cb19)
(br 102
(k 6 12 0x5911053560d2a8b5c451e1abc2b21118686f02af1c93cbee10b0d644b938f02d36278484456159b856a32a845020910236292ab89bc4be6205cc724f97)
(br 90
(k 7 13 0x9e1c848382cda11158dc1649e12910b868ac57cb68dd9e2474f15a8c8dc32cb846d30c722d34b077d2c556084d1b3a1514496151c8962928abcdc22591583b085b05b08c45fd0fe4be6205a48d6739812af071c85c03ac8d326394f97)
(br 78
(k 8 20 0x5b42f12d2d89e051381fa9b118385a1f3708da6e0095ca84c0f1709c51a7f1499546153394617d9545514aa5262f53380f12d84dfc3fe1441a9351b0c720e0100e6f93689fa5a111fd9f7c70b880fd2d038de463c04845524e90d52ce15590222d0d0ce1812114f48b3c4048449e6e1234aa693390d260249a787ff164861fd16e185b225f3188da4f14994936e9fd7617d87fc0383ecfe1133ef837e9681d76cf91c707f6df0bec8d0e56e0edf17a8110399d6c2fb2440e17d81e211df6dcb)
(k 8 18 0x3149bb40fe902193b46a752eb233a4d3c5febb51a1940c885426012da130d278670c1161a544f51c8b8ce9709e60f99d39b3c428d4ab748dab07ebc20264956e137c84fdc731d920233b74877c07d5c2950c8049e81dd4eaa644468ad3202192a53f0cc3108b8d891186ada4aa73548fece37b854159309ad95e19278c45f303fe1776b0eaca908a34da4997e22148aa5877c9d01e352255c94b)))))
(br 182
(k 7 13 0x61a9b7db562071584bdf4e8545f890cef861890c22674f1b45621592552e2b0d9b41d7caf04a04320a4ee8137a93cc9c12110249e1659189b40e2f50545217c94f1c812b02484b43b5185c52cc8b5b6111ca5c0e9e1bb04ce21051fc643b811f)
(k 8 14 0x28c9d771b8158b81fb8622934ca042b1b8e532811f98395ea69dd821140db98c5d7a7309a754a8740879159bcc82b05e1a057a22ca708814c9fca42277d51cd7c362d5131582773fa5d4657cc84986432c8864bdf1fd266724ca67f150bb7c3fd48ff2e8627b7d021757aa5563619e3d2cb41799866512d9d4cf22185f7c1bff24f227eb7c86fe6181dbe2bcbd50426352cca8c36088b4e2fe136ce71810381217138dd7a232ec306e2201cce8702130cace15089c4c733961ff54a0f982b0e0459526770ab1a071c7c54ef9460e19d3c3e07975f6d)))))))
(br 101
(br 166
(br 102
(k 6 15 0x17987f63a8445f2a1b026554983cee648ed51e9aa129e994d5990bfc567506a04236e348bc24ca3def0ac7a655703a1a2b1e91cde3c0a9d8722aa44ed5c6ed73d8bcd7bb33)
(br 120
(k 7 13 0x548d87d761fed9e3d408bc41c622d84f50dba6dd765605c6c5e22b10e482a0a847bc3f58f1465db4946e1d85c971b0faee34158649d9ed90a8dc1b2daec4a0fe945dc515b8290cbc810caec0e091e4b6155d8dc1e607f27ac72bd7)
(br 96
(k 6 11 0x31e4d763b02a1d511d85c6c32e66710895457a551d4c91c250e954a67903e6393781d1ccf044cf381c3b5d99ab9ce7103e67b408ec2f50baeccc8e6e0382fe50b94cb65a3b97)
(br 108
(k 8 16 0xf218912f03e51a39108b7df17dc3b2607b9c668d3b0745c6cb60fd4f25307809253982a1e17ce483dc55b824ce2107cc85f98e4121e254711d4a671c8f4ac0f23c7a2b1888e421ff0d99e08aa431c99c1207d92bb421334899c5e1b0ec9819409299cc1335b1d85503ece215489ecbc991d0243a333d9c8784e0f17f51a09c42da19749296c5e5c2ac622b4aee837e94eac0fb971e4543c5b4986cbdced231cf59e8f18abc7b0e8e4ce02a664cbc77028e4f6c13323d321b1eccc3a17e757)
(k 7 19 0xa91d8272435caf25ceae8f4b85eca98da41c81c323d2b371ecee114aab8958209894ce769923a5de4676f87f61fa8742fb54a446f102f9575b5de3b945b5481e39304f42ff0da8b5c761ff41f607a81caa1d3b0899c517b6b8bc1fa8d85d22a94090219328bc17512dcb8f617572533)))))
(br 181
(k 8 17 0x3b886517325da4d9570dc1c968bcd25163d78443703c08a269638686b8c89cca81069dda4a2110ffac8844d80f3b70d0c95ceed70bdd9e1118937bc4d9b2bac81c6e145ccd7210895e644db4964227347df11d32c7108dd2a57c4a66e7510e439ef2d1785f259fd440f5098ec7e31e4c265a1a60a655c1d8d34d86b547b2a2f719ce7198dd470426323a0e83aa22c9dc7e432f238dd2e3b06707d88472761c9c544d921af4be0433178dc76ae0b1f)
(br 171
(k 7 13 0x2883cd73b1448f50fb99b9dae7119144762d0d05c050b8644e76c61db7d6e1f329ec376a91d2eb7328b945cc3b0ece738d28c81433076734db697f47a718132b3821bd87c0b02255edaa1b0f815457a3b8797873173b976373f85c341f53937c078bd8ec2e09c5d8c1be78ad6f029957)
(br 176
(k 7 16 0x3b39ca877327b0ec748e0640adb2b6491d32971dad88d7b2886cc2975f02eaf0688fb810cbd8dd078ac32a6a207a8bc3bba1b07864720e86cedae1303ca2197b7933254df3b3494ca20517d2ebb15c685b065645f20c8e9787ff0297f5f5406a0432f64a8eb75aa2f8d82f50e91cbfbe7e01cee76533297ce22f3d8cff5123876333da5c3947811848e97191f)
(k 7 17 0x4c9dc0ac16398436d33882f5479822723b09c5367b6d1442e7b1cb144207989f74ca5cf6218d0b189a4ae136319907d52ea2bd2b978ee7f0e9843b990b8179c0297b5d8a714b984d90bf55dec12b8a217f9c5d4c25603d40b05cac0bfc7f2b117c78ff5c636cbbd1ee958b091cf46477bbb0427eab8847735dde71d9308c8bd1d37b048f57991b44a6147af)))))
(br 96
(br 176
(k 8 19 0xae22470c43a57871383c3323d2e871f8ccf40408984bc66321f9c46613810043f06c2e576300864b61d25984bf541b06704844f7bf1a6cb0cde47039957ea8d0bcc42a323aae04c6363d2d8750eda33c440e02f76781e0487111b6d3303b56332db082c8260fbcb259bd401db7963f33298c9609438f5b4b64de73b06d151ca0496110c90caa5f0f07472c101e232e581e078bc9846c03c4723f5179922550387403c203e4720f27486ca07bd8754c326617c6d3609cc32a9910c08bd19954a6179b6824043a0e80464bc048ed8a9d32a4c3aa32a90c2e3694ccc36e585ff56024b03aa6324de751)
(br 181
(br 115
(k 7 17 0x3a66112c81b5352b2dca07890ccc5a3a733283f13b4f0b4330aa1c260f60d29cf8ad539c84e2022c54c0fb518ec6401ccc222d07f69c6044d8c9dc15054740fe996aa24d57a432d6d54f2f)
(k 8 19 0x79519e1e151546c46334f05f6932b80858a6c1cc32a33810660fc4e229a359c3e5d8614ccd2a29c68a83619e3a34865e2f9ce738ca1c334f0eea71b2621a34c7299853c321e3a186c14f4084e343a872ba596803d4a71b02570c90f54433f01c2f17b84c4210918305dece650a83cf146b309081fd39c6c81332f11e0e3d60b9cb672474f05fb39a79d4bd8a216b0aa5daa10e091c26020669e134da048422099cc395c7382cb6932bcc8842605eed69b7791d2e23810ce1ce719a304a3339088847a2f3a84c25198be042f19bd3b))
(br 166
(br 120
(k 5 8 0x25cb61d2f28a5c1f60b2987f90594e343bca0b87eb8e3f)
(br 134
(k 7 14 0xbfd072a32b8b8394c5b15474f65546d58781e172da3c0e2f56fb84a617c8e2530c83f942a87864a6665a00f9b6796341f6ab5e87407899408b6b644fd83997944717d807b7089972c07f51a0f23b6996ac6c6983f0810c6b2db4cbbe5b3b)
(br 169
(k 5 9 0xaa23f457e9e98e0e8f2f168073b4794c5a661bfc721d7b074ec6fe3954b47fb211e7)
(br 155
(k 6 9 0x3305a8c8e0ea8d6c7e55054c30a999ec3a5a204cd6ea3029d86099a98c5d2a30b42e3b3951)
(br 127
(k 6 9 0x254b61d2a8a83caf315c33994ccd1ae5673d9681b5303ec3290872551d3316a88fc1f8932671ff381cc552c684a3a10932ce1d333b)
(br 99
(k 7 14 0x7d58c2219749c5b26c8649e4713d291a5299a8d32112385b2d659ec743ee0b9eceaa31da643b511ee2847d91e908f786278443d08934ec992f0ea75460f10b172c1943511680707e2932f0e8858aa211218b4cc03cbc42bb62a4c8e0fb5e8751a55c76b)
(k 8 12 0x5b143aa23f33cb24d40986594e8e49a22764093d8ece4a8959336634ce761fd954672ace9864e8421f7a8d1d2d19c0e1703b8e33729681299f681e2a2199d8fc0ec68221d1d97cce442b6178979c42d3d9c5b42d1ff384271129ec781d511d82f32d3300f139a8a34330c9de5bca642f960b0ef48641637b80b070c87cd441fd07211cb39bf2ab00ecf9113b2690c6708fe507d8cc2fb559d866198bef51a3a5a3f1b6b)))))))
(br 115
(k 6 8 0x3da8c32ca432aa8d7a19730ed4672196531f88d90218f2c4a372a65aa8aa9b3c87a9b81332f)
(k 8 15 0x2642543c9d86594f08d4dce92c2dd2071902837020bfe97270e61f51cb1b0c460cd4607d8bc39376e3177269d4b78711a5d5c4bb690e575b198fc5707810638bc4c2c33d151855c4697197b17b1ab718f3297278436592cb72a97810d8c2325e10c365e7faa1ecfe154b8caf44695468ccbc36670b72e7a1183c08e50e3d98d0e815715c2a2323e182a43a65871a965a25cbd4a611383c6109c0ff09a1db48f0200f026307f9361f71e96e040ff2f2385c46996d1e81c8e09d8d020711b0e1936134393ce49911ab83ec321c8724e573984c03fd86476d1e95e045787184612b858f4668c13c08646b4ca348ff3b9783ee39bd3b)))))
(br 91
(br 176
(br 102
(k 6 16 0x4c8bdcedf11848ed36748ac04b211166040a19266bcbe5d998c75c710e955be3318803cef607eb2a15178331da4e8d3aa917955e5ba5b2faac3a1edcd5647109543a39dfbf)
(k 8 17 0x3623f522113d814bc7623db77c2188d2a6d0283964cf0236a8cb2710d690dac90d07f623810cbd84d32b63299c5e153b4ce55014bc67618aa34ca470132caa13469442f50ff9021164b2ca255468edecab098440701c6ceca3be1d8edf82108604dd13bf288a608e0402195b1d945ec3620432b61b4c94644188e2020d0ca8afc74ccc9009730983df88f3510b25139868c45b30a8c66dd07dd2e478110d1a51198cb05ec05f65e4346844264719c08f66717844868d198ca670c305a532b68d21c887b138e5366d0d18abc962e102c2c14b84d6d3251df5f))
(br 166
(br 102
(k 6 11 0x1560760f961884b556d7178d9ce188e50219d73d8f42b1e969c42b263db0dae3d6f1ec162b1686f9e3c176b8141b0a9ecf25abb409af3266d6198aa7b0a8cdbeab2dc1)
(br 84
(k 7 16 0x991684328876fc5b264a83fa1d038ce560773abf24626f83a3f548e39683b7e4339d1eaf18b1c73abc625ac70fe9323a5e0751e3113d4b4262e366b99c260ff85cf60baf4123a1bdac8e8f2107fb2d09e18a86763b24b4a265c1017f2da0903a4d565e671b1b40e2b0c9c4f63a552d97)
(br 108
(br 134
(k 7 14 0x76aa9bb92130e3cad33383ec2ad221978e95927864e23a279271a433913c0ae5910b854bd1a04864e28d1d13d9c39b95b36ed33893ce46c388e90c6d7746b94ce28e98e54c2ab7de42e135b09e3a6f1b49ece07d8bd1d3933)
(br 127
(k 6 13 0x61a44c32654eac0e2b15794b62dc131ef2056ce4e9946e4986db1c91af6663883fe5b4727b48e51a991999e744c93f0c47db3d4986932991c665b15)
(br 113
(k 7 12 0x188429361bb88e1d431020f323a78cf6e4f38ee8ce819d0a87473e48c4aa73a563d26f20cfce93ab2aa3c6740b742af2b649a9b584c64bcb1c190990c0a95278841f6074f2369530d4c559e6f5)
(k 8 17 0xf919a44712a64ca9912882e4f5483e4742c9dce32207c955ca5e0e664864f3bb38330ec6a070c0ba34746643239092254c6874710ee495454c6954bd1d4ac78f61d3399d59543f533a34f21fd8793b3999d233a738c85d520fc56e8128b88cc3ba7a34e74689c5c746c3301f2670ff8f3be46c888fd4a83fe914cd480cf699f7d2a913b2548e3b338b9da8d639c42e3b26d64685c5ea9099cc5eb58e93a1347e183aa65b0cec3358e91a1d1b09bc83a213793b86133315))))
(k 7 17 0x1511c716b2cc080e710d690d2434ab5bdb0438c0b065c26990347a1f99581dd26d33dc1f36f8340a86c3e61127c9c42b06944229fd074a2153db9cbe63872d1a550bd43adf0dc7b581ff27b5cf6bb469ae3b93dbe1a111c8f6aca21defbf0217b40b5a5c369909b043d94dca0ff8e83615215133))))
(k 8 15 0x1c81cf607c8bcb2c30b87b27048af14c8242e0489fbf0c54332d8bc1539b0dbe9953708fe6c2cd29ec5e392337cb20fe85ca67b09ea1f72683ff85eadfb218b42799d9ec7b861f82d1b21b1c2f5173d978c80faac9856e772683eaa51c9383ee53b12383ba504f1e6123e199c170d94cbc5405c5f76707f80e07981fa65f4a6432b72f19eb7e703ce9427396b19c0bd4b5a65b65978e65d3c0fb8bc7381c1f5274b8c53c143b1edcc27b8c907d536a311b69977cf63b6704edabb3081c2c90c8c9ef65e33d3604b681c2ff2311c7e9e3dc381)))
(br 120
(k 6 10 0x102c73b3490c0de490cf25a1772902569d2f09a543a6504c5eec952aa7582df1684c86c75b)
(br 108
(k 8 18 0x1ac27ab69c46c3a530b86fe39c5db2643245be1d1b31c3aa60db7c3a53251c46d2529cbd58a90fff3a7349a1854aa1b0e8377e5486cb6934c9781ff8d4bbc92e690aa765339a745426df3a82472ef139dc1f535f38444a2b12ae11d8451f62513d67407d807db595dcc270c93cee579dbf1b0be481bd5bedd7692a5d0f940bce7552954996da603a2a8d871b5a78257532fc9d1e95436abf9da7828143a4cec3fb09aa7947b0768d6d38f29a6a72e0aaf4a69707fcf6468eaa526f20e9861d3bcea457e931b33)
(k 8 16 0x378b486d320d8ecf6932185e65ec90e85eae546b5c5e6ab17fd26136b85eac90721973cb07e4bdae131cd5676368d5d8368d2aa8cb6ca4695596930986c54df0995c363b7e00f98687fd027b09876fc5e990b64f1e9ee0436766624c1d10ec10a8fd71cec57b8b999525732caa1d698ccec8603ecabc110d5ded6c6f9b5262fba543a33579d90c6ccb219bcb29d49e49cd1eaf2181d6387f72c540bcf25be1d1b0c412712ca058e63834128121abc634a1fccee721d870d61f3379025b619581dcb310141d5eaf7e9725)))))))))
(br 159
(br 146
(br 180
(br 183
(k 6 13 0x345ec09c71681ff2b5b4b36134a3c8f0274b5e281e23ed98bd5e47a8fa1759b147a4e7489dd4afc7636b8d347b3c241f5079780f6b13985a48f0223fcb4d734ba82d1282e5ed647c705)
(br 134
(k 7 14 0x7d4117824013d028c61f83c66821fb481f894ca1f59108497a589603c4fd66e56c87ef669750ca1cac8744efac60548999a4012f2442f50b18157c32d0a365faa7551084d2270ff62f0147fe4a19eed9792cc1221593d24c790ffb77540f04814d2273f0a23a7b348bd8cb4513a9948dd1145aa122711)
(br 204
(k 7 17 0x18a393b824c53d82e7b1d9672a1f208bcfa2086b7707dc8ff3ee7998f621612d18a20b6c68930dbc87c47cf56998fad123fd845ea203fc4262c78e466ea308bd5f8ec609eed6471897c4fb5b9856ac35686d0476171ac4e77e92fad56eb3d30bee6c725168823b16adc5e7e0fc4312f3091d6faa7511)
(br 127
(k 6 12 0x5c0e4fc04bee6238fd2c391f9b474727d1fa44db054b3b6a8ce7507fc94f276710787f1c02c68cd043f691a41f6a9884887fa624b3320854d2b20551)
(br 197
(k 8 22 0xd23b07725568fc3e76368cc368259a1482d2967b3bb6c766d0f85c821b47e18c28fc503fcc521055a4b41d3905c72c51fc71c1bf2eeb3c511ea7207f9a5445e209aed13f07fa21dd5318d5179aed8a17a14c5966d4f9e8d76a812e6761fc5040f690d927d84a741ee96a97c087bcb1fc462d50ec94d38e1886266a10d8db9f189cf8a3e0bcc755441b15b9e67049b4c27f107e7c4f974968081e270fc02d32f3381fe6300f2f03fc3f698105e8f4fc08485c4e312898f3c6bb48542e0fb89cc7b62ccc6d32fb710829969f07d96761eb56cccb513283fb07df440ff00fd355963d568b7a4be048d288e4698fdaa3d169799c73d227d968f2fb5093542f12711)
(k 8 14 0x41178b425ad0d84e2140814b2618bc46543298c1f556ca87c7276430b929c51c4a968e43e51178e862b0cb50a3b915d854e5631ae2f4b169f9c25fd0bc4da0ff99b248e7491d8a331f32c03ce040b2a169991e442cd2c02cf40b145b2a7e12cccd2c682250bc3607d4611f3e84b935a02885ba31412028f318171c0bdc240ff61b4444c58195095ba628256447aacd8c0be38e484744090c2e4a8faa3fd))))))
(br 160
(k 7 17 0x417f40ac40e22f1593188d5a079c79bad92084a1202104273d8ca051ec4b441095b89c46253991daed35885ff1e5f0bf2b11291cc407cc6cbe2d20a3c1d8541f31b56b8c4a1ff9074d8754966a8e4da230ed0e3121b5db267b6474c10483cc1759825835a08ecc966d39210fac10788dfc11969a5aa0f328828d2321c873d2230954a3919474d)
(br 140
(k 5 13 0xec2e1b19acc22066768e6384f498c0d889f9b4d217fa7905f3d27e63199b5565a25cf)
(br 166
(k 7 17 0xe8fd7e69cf1965e3f38b042a930d8bcd67ec7253490423e9822d33892ea93c47b179ae7c1f30763f05e813f6387d2f4787f3aa97278afc94616a86b1c90a1c8709309d4944f9024eabf30c79260f0bcb96871870eac51730cb804c39990cd2612d5dcf9e9be1d8546c824b91cc227c8278edb152e13e5d4c27a1028e3d1c9d4953f9e8f2d6d)
(k 8 17 0x2c97b5c4269535f82407c591d2a9a4fea6e2615f96ba416acb69e8611f6a98b6452a7cd29a014c1cf253483e6333f186c4460c2660ccbc7ec437887ee074640789343e3f72c821619fb149b0ec12788bf47478ccc3623041f37b972511fe211d3f9b28e0883cc663f9092c54b301fe32465901fe7d62885870e25b4851b30485f10f972d0b73b9991ce2d78708e43ac98c425a61976c8af5699f3d1261f7619a442d127d641da5875ae5f4d05e21b4bb6442c327d2f9e0ec130e2127d8cf45f07fca652b44c31a7b108fac333b12d6d75)))))
(br 160
(br 121
(br 120
(k 7 14 0x30474860788057607436eb8552bb0084b1d2d0b4734b2090d762e1640e96413b1fc685f25aec5c013fe500e96a04ec9636bb0a8b20e96944962e432507104859640e394b03c576011849a46a4c2a765339824970b008d90211a99dc0239432f)
(k 8 14 0x9ee1192c2c360115a330b18a06c4568d99c1e16390488e3c3f31881fa308bead1047f18f0463ac2b2308758d6220ab4c26d43858073cb4ed1f866822515a01252457c823f13cb801369051a910051ee5b821b42ce2095b43f306847f93f5764138d6b181fa40a644ba7620b4638f6d209183823308bcb407fc8e640e0c22f910bed0e5a06e655ac53fa1cfc46165b88d1c2b4c25a078916a24a2f63314e412984b486bb208fc5e99014d))
(k 8 16 0x99264721e2ad5a079d289ff9e632d6982569997052e63071167bc1179fb540591ec4da1b1898423b18cfad0da68241a811189611c78ca12cf03f4388bf1d34024899bc8395201648c29ab1375532206cecaa17630329b8207c9cc1a498c6c6ac0e3499cb2934caa6444d499848c3c4d03a4c2ac894eb40b1c965033263119784663bf33c8e0903e402665a18962230e36621ad076982d0b03e781fcc3463622d046c14b8b6541c2417838095ab16f8c40e2f0d8b534fc5370b2cb20912d9681254264c760a68104a5812cabb8d14d5486cb1947e81b92f154a9408664c77ae47d541))
(br 167
(br 164
(k 5 9 0x1f9a74cbe46126108cee277d2dd6fa63f6b09e7827d3480834fa4244e8f6b1107)
(br 152
(k 6 14 0x2658e74d9b140ed74d40816530b4f944e2b33c905329a26534fcd2d53041df4973586b4b91f4d342897e5c820e0d60e71268c4bc2a3b109fa941f63c2c9a21d511)
(br 166
(k 8 17 0x18a8f11c1e6872d86db4239f50f169f3101f60aa7cc5529dcc815990bb14eea225d0eda9f7563902992fdc3889456655299d503a6239d5024ff27cc16d059d6973c7cd22941e6616cb9c620226b079b68c494e703ff8f4f85f2217391ceb2231132624b9e5a3485a1698b9db269a91327534a68becfcc14ba649735a047c10b4dac3ff1465d8216b4c893207cdb71610a896c5a33cbc42c73a442db07df4dac3e96b1ca3824a0d9991897b59d5826907ccfc1c0b1b40e691022711178ca84240c981c11408315124cb503d25e40b4b5849969458e552992a38a22d97d5)
(k 8 12 0xa8ec5a511ad665ed50679ed5132b308cb42d3fcf08c1daa1233a647f663f25c5d26514c978b7a51f88c07decd8fa6639441c3dae9a820fc46531b0ba5e944730a5db4ef9e2674cefaa169c532d511846da11bb8383f31bf88c2d3fa2c178e4a3c1e603d44eb2e03c40f5d545a3f4c0e0f11cc92f0e9afa1f476471f04b4d238fd58971711f2e1521a1df4767e0fd0e3bcfa50073b2185ca65e23d2e073bc6854c2477dd511))))
(br 181
(br 164
(k 8 20 0x43964151192f44252c4bdf4d20c2390f0a9e7441d7d185050e232b43f73fb04023b33965a21fb874a62a7d498a3821fc97c1e6609c88d0e7a5a4386b08ac74c3fd03cc73a2348bc695f7d34c04d3413f0991fbcb595a698a97e516ba2c7ed616e09da3f6904fee29c44f2647a234b05f403cd5b821bc55ad36287f313fcb54ce9bc8b47ed6021df2582693580ff348678ab52cb28d3748c56ad627230d646be2d0bbed01faaac19503ccbe713f4107)
(br 166
(k 8 15 0x5ee1f34fa1cf423aa9f4c47382d2f169f194661bf4bc2aa27d208ec7c313655a394f87e627f894a79e6c857a855841f76b185a4b5c12fe1c608fb265cf4b4264aa2f3f887e3c2c27fcb43e1ff98e788f169be4720f9b65341917d9d4c10a8b4d20df61e85a9569e9f847311ac0f3238715116b1e3d2e17aa3ab1c37c9b3927208894079ab754113f4c8ff41f03cfa410f97b1412bb9983dd97156cb8679293fc3e2f178ad5d20f9ab52e7a7483e6ad3f15e3aa03ec733387e7cc597d30a2bf7945b549aad1f893434aa65aec30f18e51198bc59697411322d26b3d8ec12567a93544ff27d2e8b20b574c9aadc96b07)
(br 172
(br 96
(k 7 14 0x1e0ff9fdbea22d2d92ae620a84b673178a80e4d3383a5a416a9447e961276316d514b62d525784ce5e1788b4b48295509e466cf07bdad516c782d8d118bc5f22a2682b16d528994824a874bd2d4c30836731d219685e070e92d44230bd2c3682d55f02fb58840f319a892cbd2a198468755309696c7f3e3b)
(k 8 16 0x54979cc8e8b21b0dae3b07fce0ffa5a8b1f91dae2a168d88b2f339865c3cfed930969c5a66576b540e3f164232c446715f0730c0ed9479c4c25a2674d663b3f0f0444b63846be0e01f2526432d2d4ee43d51fa5d165e24d321121ea9327fae334121c333d0276d2f5885e24d56d2d58cc6d19a3db22f3d11984b403c48d163b2083883da0ee34073b88c2a07886c865e69d5096112f169a42a7f0e91c668703c5e1b267648e87a93f7d))
(k 7 13 0xe51c3ff0fb2e2343985aebf591aa872d1f4d61fbb2db42d97110b484f44696a2cd50ca09aa3e6abe954d6762f2f8b43ead32cf42d9720b54449747908394a396a88e827d0f8d730afcf4c1075f31))))
(br 166
(k 0 0 0x0)
(br 90
(br 202
(k 6 12 0x6d595883f74bb550e2247385f4f43d310cd7e2d8ea4bb2838f54ad51117a04fe53976ab756a3141b91f813a1cb27a2d11309040a8ca3f413489f44fa3d070d)
(k 8 18 0x8c469681e23f6bd88c62352e7b542c21059b43456accce2be532b32c9a6a2672f2dc46592145c3e1e19e675c2db29a8121c0f2084bbdb999c3ead503e7a0843eecaa56aa88582fa8387cb72ebf4cbbcce0d3d0bd3461756a938070547c1e416a85e180e3d6a8c8c275811101c6101dd44446348b53e34b050a3f03c43c821b0ce5a3f8d0831a1b4281c59259f80f1230f837325e4c9ba5a7f1f9985a044a09c7259309e8b25a0720a04d21afa032a2676b9a5667abf2087b28accd2da274d0d2da3f88fc4f111ba87513c44e35444bfab13d1a5de3598445b6d5ce044723f5cd88d22303cc72273d0dd1))
(k 6 20 0x1228b5d96c2a2516a643a3f0749d5a17a89fe3d07218bd0e7709c750716b547e1aa3f3965d10b40f868111)))))))
(br 171
(br 120
(br 105
(br 152
(k 7 14 0x106f40b053083f456cf0db0cfa51058822080de81f50581fa27c8287f4b50593a32a1b5c8251bd16ccf07d4527d0707c2c860b4a308ac20a1b5ef42b058103632c2906f4731db0c52e5553f)
(k 8 21 0x19fe8532af45e28f658fc5abb2081e6ad4b9445242b2c5d95ab70c5feb2d623e05f72acb5db5c08c44b8c4ae3e16c0f32b92c3ef8617668c3cf03f4c2ad5ea5e0427ec3ee9b308c9b89906c5b99bd1f61864121621b5c2e2f4a67a6d05b75ac61aa85c3b928aa76208ba041457e84a0731cd9505f219a1b17f8f5e4bb3e8a4fe3c28a15ba66ca87e21fd1e45f217250139ea561836bb3be6882bb059f4527e624d2b0ac2b2759abb0fe99a0bc5b4b22b17c8fa2e4a159377417920b5b462bb05a5b17f9582c04958f40e6d0593abd5b2ec9a861fd00e76bb2d89a123e13f236bb2182cb62f2e0215c814690cf54c37f81c240d8947c039a07e8362517b5))
(br 119
(k 7 13 0x175ae695472574294c428097d720b6fb84649feece60b2588f936aec62373f82d7c5c36ce00a7f5ce8864da5b824fe4b2cc084d040caf84a0a2e520be41fa8082cdab116cca07d809fc13818519d042f7a1082802aa01cfc5204d94942e7fcd3b)
(br 84
(k 7 17 0x635dadc12310ca730c94ca47d2d8ce55398e6facd292890cb40c838c456098ad923607085df34b65711d540705b70a34a210274a771c872ce4a8fde83947556d3b0477d3389c1f633de8622b0e41f561dbe68b808734094b7432b703e08472da0219bd284a2b710829d9c45b04707d90c0efa670561864ae612f8bdc8761717c325b7481f50481ff6e0e74adc2e3bb9b5)
(k 8 14 0x10056a2e3f0a4b4df2d4bf23703f5a64d5c95a6cb558824a216821ad9297015a968b90a42c1586b51706bb302b181fa01506050e2b014338f8ee2ec3870b017976582a06e43107cca430bb245253168ae5c05b634290960567618553a7d1705c8117c0e2a8f25955be52a206237cd3f8a46cb64b1fd9a3e768517acd02b18158be47a2f107d772e0dc7934049d4b836962d811f51e168be4960b0485ed634650de310c73d563617c83dcd0c8f92cec7d02af432158c7345c012de561))))
(br 108
(br 164
(br 180
(k 7 13 0x3e8c56e731f8ec2e527d5fab8fa39232d5e4d10b9f4969d68d298c173f21ab862271cb4419eebe918bd4671390caa3f0bccef20fe55a3f57012b51e6101fa010ccc4d7a63e8bc8c27188cd8c293f41)
(k 8 16 0x11ee7318420fbb47bc043f73443f721e19641783cc5cc62a5f03b296182ba27d6f3081729689f4e4273eb1ab822cbc1e6390f3e918da08def44330a8fc2e5f5abe90e1c2ccee990fb99c096f7387b44c305d8655219aeac3f70ab862923d654c36e49e40b3f0437ab738b0c99092af79a27d21955ac04542cacd4a176722cbcf639689a2310abe918a21700a763f0b855f409010250e1c3b0243fe17c9f4a22f10caa131faf4a6330102ffccacd52d18d2182f0921954ee39ed318ff0c7f3397c5243288ba0e984639c461ed114bd8330f2a96ca23eab88d0f1615ee332a8a95c87863e8a51a2e30c3c5217e5f4fcd1056aad121e18562e3341b1))
(br 158
(br 172
(k 6 11 0xbe108fab6f41f51c4c2b7cdb104b3d0e21a185ee649785cfa2a5f0043e3687d30792a90c54ae874b024032e7a0e4fa1e2186d2e8b2f23)
(br 180
(k 7 14 0x18c4a1787da27d1b1a2120a8bcc37a79a6f2f83601a523c8f792f9e802c67d6b1628f67d2a086107fadc434586c822f92c7d9a5e393e9191c3999ca207dc726b0f10452672fbd5b85f3d6f001435994476d1d35b82f768acd9e3b13d288646122197)
(k 8 14 0x46014b852cb9447c2e7b4585f992c872e8b439f67c0bc72519735856f4074c1364c395c5fd7b2c94c29a121cae290103e2c17ec2e5915076171394ab8b2f22f109c389ec2f0f1a4315c8f169666827cd2b8257f9ed323aa9f452273f81fa7b46afde63c290e4020fe40fe9b68046f50fb87992b6b31d8e31f0084cb9e88e6347a9446459ed3e4747b081e7909e5c32a50dfe2d865ed672e510a864a63e3b6f10c294a8f94d437a07e88f91394c3f9a8b3db1)))
(br 166
(br 134
(k 7 17 0x212b8ae560901c99d1fda1e6119de842470503d3e121c8332f3587acc333b1fe9cc2f2fe946f467056d66e999a2b2bab4b7238c432b3d30dee106f5c6df66d68acf26da5070582f26de96656e68394c16c62b91e0583ee2527d95c7630a3dd46719acde81e38bc96cbd332b10d1e315995ce212325cc670f288667617cd3d)
(br 124
(k 5 9 0x4a8799ccd158fd5467433384ccc3e5b0b90e1c52184a652670f97e861757)
(k 8 19 0x1adcebd17f4474c8bc86950ffc7e56072344730b34512b0484222d9c86631fb585d867d3d145a2433e91c1c546fa858792e7679859a63958ce7d071b067cd2b2d8d6713e9ec398e07ff5ac70d91eec93c9841c291f90c2ebd45984f55cfe20320f34c83f219ed19e998c7d5a4c9047fe3598d350e2f59ba6359f9343ffe72b986571786b7795c364a4115cfa7f9e562c831a086dca6bd3bd15b6825670b9dc61573d8f0a47e1f3383c820f904c2432883c0e8e9900f289045f52661f6a6643b4703cc242f0434a2f2a89f63f027de9a759c5e37de178fd046157bd03c0f315c2acf316eae7e4789e23963af694ac0d85f21e5161e47251f81b079aa4663f411fb81f7d870531)))
(k 8 16 0x1862947b1824a20f0c92c971186447816188402566ce0ff1dc848d1de1c39e81b2f8fec49a0b8ec660fbafd3e1352cbe7f4f8cca68f3d1fc395814478fd9e377b47ecf411e81e8f97b5841079791c0adc0bd5862363ba8e4c21ac720f959b0c464ec60e0387a2307e6af41f76b0ce3c1b20a8417881ea1e57a64fa2ced3347a5435e99584e7b15a2c8cbc52959dd2e4d47b89167b03a3d3e5e8bc563b3d91b085729618736161b0c6d3a554fa5c525e3bacc9f2f11b0ccf34198bca6f4fac6334cd320663e8b4f979f5ac2f19a088d2e0a0918c0a6b529fd1e2b4b82f34f97d167b0293a3b1f19d879a4133870b))))
(br 102
(br 121
(k 7 13 0x27ee42f2b1b9fe4f215258572e9b0688c8207e8dc1c8d0785d0e0114816379cbdc8941a012f02e5e13410a82339379020d009782e1507fd050e562b8ae02810aa1c26a44303fa29218aa350ea14098dca06e04ae07882c121986e0e730d2f1025edf415f)
(br 146
(k 8 20 0x187630e0f88426765961acc130e19118bd2e7a0fe60987179586c4d2cceaa523e05d2270cf0887189075c520fec637fbe5983ee631483c0a2f1386497ce1b37698e2330b86e97568ccec2638a09ae2f4b872413da842f1ceb83fd71b108d5a618a9eb9c6442072211704eb9061c0a160846d7e2f2090e410d8ec12209c8d65e56e91acc30a8a4957e2bf472562f3d0105636cea5e556b0b22b2f6ba09ec1e83f51e6e178dd764702e75ba5c1712e5e751c89c26c33b1b98682c6178acdd6b0107)
(br 106
(k 8 18 0x8ac1f0b05c521a1580b9502a04ca31b96786218e78ac0e022a4aa43c35c8ac2e0bd68c76bd2fc6a14aa29118e4c359886dc1c344d370f03227070bfe6227456050bcc5c3ec30b048170b158622bcf0ac1c045789b9ba2ae185cb6159a7725923c5f24b4d8138607e84e85218b83869788f0767ac439876ae3910a745e17070d02f31703858561fec16dfcf0696e05159542b5735838089fb15ab40b18d8829156b486ae4d0c95a4d310589c1ee75c6f85602b9072dc95c36fae45605e9d0b816a57b2a6189ee46bdd9e68cbe0e7f0dbf)
(br 96
(k 7 18 0x9518dc1e050b7720997439721b11a5d36871424f103cc4b60fd6551b0a07a83c424b3f84c2c028719d18625b1cc19794a8842c037a373b25c1e37e9fc379d07f486057733f92dc82c02e7a37b)
(br 101
(k 6 13 0xab9a54e66e575c85436be0ff92a014097dcc0ffd08e55d377a1b828b773ab8422a051bc58724303e43310d5c57179ce543203e4540f0ccbaf85e43557b0e6aabd3b)
(br 151
(k 7 14 0xb83321e14fe5b5f2741e27aaa8ae871184af5940dc1e227c304af44f515d0e2e1b87d189b1b80ff177303e4ae55768a307ca1fb556852cd341ff1ba1d02ae198ae02873910b2eb80798fe0f4baab28370087d18162c398a92c1e034eb2a8d0ae73b985035fc66be4a84f5d725842abeb88fd06a8494664b172e446010fa37b)
(br 91
(k 7 15 0x30c0ff17afa2c761bdc0f573d184f317de8240b1395228c767a07c301f2e62a548aabd04a2cbc72462aaf456118beb66c0582e3d167a390381fa9b18d180e9b5f370d1cc421b868284319955ed86a14584eb111afd3697df3886c1183dcc080b2641c7aa3850fdd9e67b9d031e330d84c2ac1f2a161d18157a731501)
(k 8 14 0x176176502f3812bd128350e07c8875f519542b88c34eb7aca618bdf9021715c39aac5c04151940d1eba746521b5cc39d4689ddb0ca35cdce975f8945dae190950d03466b90d1a73a91ae977310c4a734ee198702aaf61ff42f346872212beb8624a1519826173876617adf8c39946a74cc1ed5c050207febaa81ba5dce94420a06c47ae1519de9d8b615f7167b7315e78612eaa59991541401618347a7b953b0cd2e8112a64e15c8aff03f42f91bcaa5c16aa04ae173bdaba0586bebd9d254635c8968c730dde9c60a97172f))))))))
(br 96
(br 192
(br 109
(k 7 15 0x84056a77268648e3909bb58d0212da98463360cc2c0e2a3a8755584c1f3e020bdd6f02b1971b8d639568ce66b58706f51e49a37aa1c42da3093c4664a005e47919a848c0bed494633631cb8c233571b838672f078c402e52ba1c014395ccc2c509289f92f5ba325d2a26ccb1fdc682cb61e6d5ca21009288db481108052e6612e35160f6582e4a5b2fbd)
(br 110
(k 6 10 0x2d4165b11b9c3cb607058266cbc24aabd03e8ed4022a5188eb1b540864dc0116ccae758848a273a38700e6358dea6cb68716c1f460997)
(br 115
(k 7 15 0x8f058cb0101fe091940895550ca16d4bcb51cf979a092f108957aa318cacdae4148c884fabd2385ec0e78641d6a17519b86612bd8850b5e8242f31294ce65e7d73a8c5419e6894123982e8caa7d87)
(k 8 17 0x5ad43774a6d6ae76f0dc37d11c82f3432739fc96329cc266743a6c130ada82a1ee7a303d7d6c975ca6c6e2bdaa64b62b8f202b34d8dc6db54ca9a36d46f95c86423e4fb6a9bcb1892a969f2e65d02be0c805863302c02fa1237178c083d6a3100ca864966b19a5c6300e3e6859918dc97020b3195c3215a32f03c198a92d3e0f21e5c2505bb5251b82e541903f0d42571521c032ee7a37b3e9ce0582f9f1289d8c6255928cdd5a6a15a82c970e010c86607309624a05f38a80f03a84046f2ef79a2ebd))))
(br 180
(br 183
(k 7 14 0x2d432413e8267b5d85d16409943c662e0f25aed96e35b994bdcf460760f90f31b59dc6e992f03fc72a12bb9ef4154bec72f3eda8485b3682d9f72815080b2f3b5b9f536090510274e38c5765e9720417982dd297599792e663141cd)
(br 165
(k 7 16 0x6ef66b4b9051a294af6604cec1ff2b9396607f8c883a251a304e12cd8dc722e359cc8ead9b0a84c9786371c9d80ff61b3cbe33412885fc86c82971bd993637128b8754db58dddaa2651673637c32fcd005368d05d32512f73de9f447b46953e7d2a91c61166bd5d97e691e6c5bdccb87fa03ee619b6d81fee73705)
(br 93
(k 7 10 0x68b590576473a8eacfb91b8a24b8491c414ba548f7a20a2c5f460ede43630a08df36d4cb09c76bd04cb95acf2b73499a33093e4ba7ef4178a5dd39aa3d36b010dd7ae74c8254a3b57)
(k 8 17 0x974db4532b10bc825173de8814dad4b65e7b25a848e5119b9e8c8f6792cd16b05236258ada8c40bc5ac052f9a05ba44b6b03d9a47974d8282921a64bc2d92d765e3373b44a34618a5d623709d41618ff49b0da35ac09b15d8dd2e5e23d3fa64b4b8dd76cf6173e6897b91bd191d6ec73d9f5a265a0883176a1f5173612d84dcd6758173831411a3469d66af4132e024c82f46bd048dd5c0973af52e322fba51d4219ec42f21b23da80aad012f572b59712a4751a5ed46209b1146294b978866c30af6e55c4595d3697bd15c8bb5a367d281275178619b23c08c20ac7689ec2a3131c052ebbcd25))))
(br 186
(k 8 20 0x6b1366b46e6af7b4460831ae711bfac46207f55b364caf67c03ef1e4b4f9ddac0a239523c2f114d6a8cbdcf9ac60909f2e711c385838e6b9d2e7d2d92e999f18905160ba34ee1b9b23b188d0e6e2518d168725d3e329448e9fbd21da60a32a5d8746da0be4ca715184a1e4731a7cc427ca7c2c0427c80507aacbeb63ff34c2f1cdea8c37a5c9414465197d1a8f208bd8db41182af4be2fe9897a6513e44616b1b9)
(k 8 16 0x6352814fe2438cc942f14f871095191cfb365888cc6c27519abd08ea38710596631fb8b71531bbc3b871ff8d847028fdd5ada570e2052ac395e7c04c45109fa87157a6a551049f5ad0e8be9014d9879c4dc0a1c571b4c30251c3a7d94611848f62289c45e2bb0cf8bfa588c33e476d630bcb361015b48c8b28f39b8515b8bfa612f8042ff33e46f332c07a863d56023138984be4f11b0c447ef4b99461236d03ea63238c6c6e443d585e8d631a6ed58a3d376a87008e65728b19428765a304f763558dca3874d85e43079567cce50918293e4fdab0c9f1dc395c46b1090ec3ba51199c4e85d32b53b9ba6c2a23049793e4257bd0b))))
(br 180
(br 84
(br 146
(k 6 14 0x211c8bc639f19804ecf6d104e36bb17638c67b21aedae6187f3816885d7631332ef1e6c06676c614dacf8c58f6263b74624697)
(br 166
(k 7 11 0xa17de9548e7d17ba663158d8e61ed6c2b0ad101b0aa1333ebc95a67adcad3d23a16fc2e7d26d49595ab59eb71490cfa12611d59ed763deab8090ca899c04a8864cc0fb83929bd11fa67050c89ab7098b0240ab67b97)
(br 186
(k 3 5 0xc72e1fa91c621b)
(br 158
(k 6 13 0x5d1612ccfaecb21812368b27d165b1193f43c09ad85e392305e51108be48e2a1b1545e733b07f45e7b5b0db7de41b0aafc28479b290f2d145918a45ea1540497a843296a25b97)
(k 8 17 0x5b0b84d1a157b288e71609fa46510a86d2ed30f116e5398ed5c22d6d42171daba5eb436d336814a43ffbe96e3b8109a64f6635b815bf2a064bd8621339f4546993e4ea179b7c6c3d2d8a4fa6318e99bf0aaf91e2f95716e5c3dad86c5b0ddfb7de61405d163b3c948f25f853eab83cdd1e43da246511b46d332f852b72e2f539c33aba941fa6105d16510cebe4b2d878458ed7a4f7574d948befb5a79698d75f8c42f173ab87ea15cd85bc921b9cb304b44fa392314809c90fd4aac33e8ae99a61fa86ff5f8ae6c5f203ce6e726f74bc86330b9f4a22931cb67d148aaf827b978767b5b19b7de614bb06207fa9546637b3e94676c75715c7d5e978243da596cec2e462f50d)))))
(br 90
(br 165
(k 6 13 0x66a753e9707f9beddcd258a5a2197b0164694a14325ea339a8986398e4460ba757a992f26ceaae69e1c2df8b261b682e36ac836625e154358613bf410dc4b2f1191c82a17d)
(br 93
(k 7 16 0x61106fc66d70b617218a45f5ac32bb46fdc2079cd86e71714b7c2b0a510611ffed96446513730d6609188844ebb2742ebb218c4bc0ffaeefc5fe8a74871a821acd09fa288bc2ed7bd33546551ce8843a532c4b4b8a45e1e5107f8420fbb78839a4e5fb5c5e136a27c86520f428335b7b27efc6890ec496825181)
(k 8 15 0x5496a1204ae192901f8e734b9f5323ea352cbc0a654341675668b84f87b34bc0b7d1ca8ce6a25aa6c36172b856fcd75f9c7be9d0beb9f45ebfb107f6bf17ca5c96314103f986cd8559f1496d6a0685cff26e31258cb8514afc7f9259f55c5db1c34ae851882c967d668a4552e7a12a1ed72b92a2e078ab9d9af6428e40f0bbd8170d8bed9c2b7e188096febb3a09f461b3b5d3e3e868e41602a0431410fca640b1886f1c96cd2f23)))
(br 165
(k 6 14 0x5f0aa114954eda25c86e2f4f99b9df4428ed1a39bf738bef4f60cb7e3368832f651852585e3341a330c825100b0d8e851b3288d7a41258a5765ee7cd)
(br 183
(k 7 20 0x19c5fb3daa43951aa4f60b335b82472d7058c4ae973b1b024a5618e4edaea3655d93a2a431867b3b4eaf4cabb2f0c5a66d218e56e856182fb61824962abda7cbc3c1786839b574a6d6e0dcb02586b226c34c5044c81a72c32bdf9ef44b57d014f79ae7)
(br 192
(k 6 18 0x1d9f52fc605ae4da37004333e66292e5ae5965b0c5f0a4b32af542293b6883c3726c6f46f6b6bb26c2a409031ecf3723ed42b1773eb56b01bf)
(br 93
(k 8 17 0x5fe19efc764772a941fad767815d283f5368f0a241336baec9f2fcd34c17f959659f73022b8c46ea558b9c5ba090dae3583ef0a9f1ce88bc09b71ba64b2314fa3dd4ae507e852515e8bc158bc54682379b27c62bf0b2122dcd8c49ddf41d30d0e4d60f2d9d8551a411490ca22fbd0764317b5a5c24d75f8845f46d335f36d41d9c91c662b39ca210b9ef4e7199b68cde19e68adac67a94ad5c5b9701)
(k 8 17 0xfb85e28f36add423117f0a292d92c34160a8bd4235a5c244125b468cfb6a2d5ac6f30695c07dcfa079b584d0a56024f8c734e736ad4ddac62b90591c2f13b89c0b9b00852cd3ba5c62b9cf26ccf4d93e4ae3106ac40b03fcfab9106d4b9cf07fa9701178803325e5086da2104b607c84d02764f97de85e0a2d52c66d1cd1cc272bb3e5a347ae3a59eb9810484e37679f6d5a23580b68da17de6d9e5ca8c8f6a024dad6570980df88f968b359e0104d7b7fce37f35ce3100200869982f9f47b9c6c2f26a590c7b07b4486b6d602ccd7ea12696e6c4dac51e27810cf3677479ac0ff188682c4fa8340406902b27d15864163fdb9410a30480864cc965b97d3ed)))))))
(br 90
(br 192
(br 112
(k 7 15 0x1de207ea6d9f961bf50b3e34cacda9b13dca92f21e18a2f669a6cc62e729567c6d1325f3604918843c2305d5d1ba32a21592519f518a2192baa5ec9f2f32d92b6f22370cae3db0c5e1e2a1a139653eea238b29f871190e0915430b8de62115b3cca270fdc2a874d9b8c734270d17b0bca9e427150d7088507b1c852feca854959a53b5)
(k 8 16 0x96d41a3771a8c0d108dc1f7872a4e62a5497f29b05a856a43574083e547d2b96ae6191502e5ce51f4ce2533259fccdc73941e63277283e7d860ac34c78e07daca86407c9f4e6c3150fe16cb2ca84960f13ad46f2e2e05c4b0a12b5ce66389d37a213b28e7319b8676f7398d5ca426c330c3e54cb4298dce6583f2a90feccde44deb8160fc495af0a4b1cc3c556dec219e52e0b07f38514a056c7d4099955ec27ae18810fecead72aad8c52f72052632ba05ee54fa5ccbcf80dc33345c312b55c537209674620fa89fa630643d9a29048a8530d5aae462f38e5e4381a814fa1c0d4393d48405c5434c6815abe84a293cb9857e99a0b1518e392c2912cf92e2eb92f51))
(k 6 10 0x7b329445e14f394954bcda7d7b13e5ea2c6159280f2f1486d2e028bc4215e3a8dc88fb048c4b111814626195a5e476332dc846d73741))
(k 7 19 0x1ae0513d4caa114ad945629712e321182c59f4178a414321564a8c6c17994cce650cc5cb9adce31638d70e570d81ecbc599d8e57bd02ab61b0b72e6b10b4db5d2e718a1c144f989ad2e4f9e849522f0aef63b14a5d6c57c72b0125856b1cd)))))))
(br 146
(br 120
(br 176
(k 5 12 0x523c2f96d38815ac7e294bc681e628af43223028a52e5e47)
(k 8 19 0x8f611902e4f13893ba41485d42952a968fc266b10984049a136367946aeca426c36398a9b269dd5a76dd03602c526a3cb52e09d661d3b816342925711864ab70bfdb6390b4532eb11182f9149a40a4111cda3c4bbb88f1402c202aec522325d7a025e0e5091e4d2d1f4e62e50864ee4d02a347e65729a482e210af40a230c978a626819291789285e2911cb87e68f20b0d784d16542371ecb208c52530944b32a7d1b5685cd215030caa3d861fa8d85ea4a8d2d08fb59a3b440a52214740f3568a4bc5f428a40f323a08385a04cee612d688762a650426123968b9662768948426b5e8a4bc951e027f6d))
(br 180
(br 105
(k 7 13 0xedb6b723d45a1f971b9ac371e8bd98962d7d19edb6b1b92f0d36076f21f0106cf21f6dadcb21614ad647a97ee6c72a21be4af358f33676370e59f5f16a44eadb59b58dd22551f511485f139544522d2abe828820503cc05b30e8a6f44da570d660d97d667b0b92a96078a6df4cabd23)
(br 106
(k 6 13 0x17272dc4e39b0d1ec3a2388da716b1c68ddc0a25b758a3b00beacda224ec497865a391447c521733)
(br 113
(k 5 8 0x525a02f288d847a7e9f639cd2d268f2d3b44e961b2d7d0844e523be7)
(br 115
(k 7 14 0x21634518fa8e07fb16ccb238adcb207881ea7d1cbb86dcf6992dba9bd126caf95b8a5ba0a66598146b272cb16cc1ff1665fb04dba711d1cbb8e10788ea37dd49e89bae30533126664b1737417688eb1c962abe11dcac21dc8fda59b44742a66051f0d31d9ed2e6b7725ecc933da452fa26e829986297ec02eeb713acc36970285ea398d2d)
(br 108
(k 8 14 0xb731c1bfc5f2da799501f76606db5668f3ab141d148de6cf4a9d7a79c054758e3927688858402a3aed03ec9da32a2959c689f51c83eac5274da0fe7a5416ad7717f766613a99827629542706df655dc36fac346884951e9cc9d2ad08e9ed6fa216a1b10a365474330f85f910a343e36776603fc59be884ec141d1431b267d0a96492a343f53081f32a1f1b176b0791e7440ff93294e9ec1553a6b7702999dcb8337d0db1c6ea544f3a33d5b86dd13f39849523f9e844a3a5082c3a2503fc3e2a04fa23a0fc44c0a95931f4261f0283fe7b1723)
(k 7 14 0x152ab8b9c6606f42e525e894b1c139de6c46c71c84c96259cd8e2a2e258cd3a284f32a851dc1d3bcd9ae7d46284142a663b8152c944b738610125a39843a0ff899e52e9b259ac9c1c8f536c22582f9c66ee25dd44e0a3e28c9c7f13aacdce02a74931cf3b58dd2e333f3b))))))
(br 108
(br 172
(k 7 18 0x4e0fabbaf44fb12e1b1d47b1ec5a60505f2171da21958707fc35b8839b1617734cc2713b8a41634460e5442a171d46954364110add2eee0500b85436910eb5a698464d30510832472a0146df4525e1f83f5a613c8874ad892d3e1789840ba6118ec1317885fad773d33)
(br 160
(k 6 11 0x1dfbd6641471185ff1e77904418f129cc4e236115f22720a3c25611c88f3c1083eeb3ef349662f234d1f4ee555985f9c467b06c82770b88cf71e8e33b1)
(k 8 17 0x2842727d1e426b0ffe9f439ad1db42ff30a5c274a85d862fe4d20fba5c8464cb9a5421747b09e81997e74274789e2e99303f51b3d83fe1f199dafc5f128bd892c2bd4055f599a5866f5178a7c5f247e86c3494c533e17886f3c9f3d98e76b31988c36e961d882f94b47b688e398ed840c832279d079b441d479f407f8be5c6b69b3054d26d17e18bc48d438d287133591a29d134586274ba3c8f6c5f1f9651ebe7b6484c4e234fa3dfd8e1f2580cb596443a20ff89e34522e7aea30d66470ffc2ff30808c28d56a3dd42a874fe292534842233e8a4bc77099a446c2bf3db5)))
(br 102
(k 7 15 0x2c8536217f88e0511a680321717cd98980a53ce4b0e77e7a6e1b8f40437ae8acc1f3bf19b0ce2bb1797eb12314a5dba1b750d3ce7d0fbc6118f8a4bc0a5ee3c5e2be5c4fa330bd7b2e7a0ee737b07dc4525f62410b)
(br 186
(k 7 14 0x1934b9d1a1f4290ea9aed2c298ea5cfa0dca8a67cbc288a216236107b3b85e7c36233725554ddeedc422a717714af40a2332859780a8ba1dec753be71f0ec3da7d2c1f63b7453ce2acbe6d25b1d2ef63b3d7525)
(k 8 16 0x16687029dba81ea3b329ec2ec39f0ffc7f1588bc511dcbd86e210876eac20b83aa3148ccef9cdc6285c337ea1065424761cf98ae74b0dfa4fb9ac2ea39b4bb099bda6c4e1761b8457a8b25ec30be586d534b18e9d72bd87b1968acefc940b8fec4edb34cfba812f0c427d2f14a997e4b6a0a6a229330f65e172a8a4fe960b9a452779f24c29ad970b01ea930b87f9728ee01f6f215198a464bd0e129fc398bc8f3e55ad4024b2a4b066162515177b4b84e257387500ad61d2e309b866f2f639d0eea375a9873c19858a9d80b9dcdc4e752cc2e1615331da07ab967d8405965dd665ea23e7aaf))))))
(br 121
(br 160
(k 8 20 0x27d8762e5701c6e2ddb55601208cd84b25a09ef626134a5c1c6e384945e41d50ae5e131b9f9d97c05a5f2089a3d52a7b6139cddcc6aa681c1b458b4bc2c43ea2707337385bb862b139d624119b68dc3f8cdda4107d82f91b8c49f6db07d5de270798331679cece2737703f2732f8ba39ce4d08eda4d5b83ec4e01cf66f6173839076d01e69a739b9d8d33326b9c2c8c1dea89459458e7470581e6332789682e4b928dc370fdccd44270d050fdaa410cc1fca92b9ca44611c2a5900ab79c410d85402c217e49457309b416272a9b6ef0fdd628e0511826f64ec599968e2e7268c26d771844ade23139c80b8cc83a6390389cb4713f0dc1)
(k 8 20 0x4e9b0fc45e41615988cae7508e52410fc45e6e3856e7173a4e2c361ba8854820e5dc0fb3a88cbd547c1a1382a36b59854f4c3e3d750d95cb27923b3c9a0a24d31369ed9eb7473595c793d012d394ae1856e8e2f2b808df547e26cbcd23f20b944ad5138b4370ae23752c9dcc25a1b95cee7a1abe4b82e850c2361742ca9551645e48eb2e5e67985a61687e944fe797db4cc29099fc768be70a40aaa23b1f1fe792ccdce610aa6d25a887fa6145a5c7e4d753772894310a485198626d07cc2ff25510701c0adba88bd36e4233a84c162584c5c82389a446b24d937d2593a88c6e0e1a0ab5))
(br 151
(br 167
(k 5 12 0x1c544209994b9d7e62a4c84829a075fdc9d45a0386a8c5b169849ad569)
(br 125
(k 7 13 0x2500fb2525838cc128cc1a3a4b3f21c4b068cd5c5c070b66e2dcba1c963f16478f5becf375c804fcf25f65ad85c0fb428641ca77e1ba340f9b8941a668b5fa88a26289c320e26c7d857e33410027e214267e1bbf01eac24169)
(br 139
(k 7 13 0x1483984da1b3c8f44a8b87e4360dd587ca618ab8e87686e5ce4ae525a074365a2cdac1d448d328ff548203a3edd5099866825b05466572dc5b9d7ed5371d4b35f89cf414c58b6150bdf8ae612da4c52820e038ea595988c17ab298e8a482572d0d)
(k 8 18 0x1f292596c363f37bb1c961f5b9c466a2d534905cebf0823f8d026d21b0fa3453ce2b86d1b7e97144ccdc26bd9fd4a3f34afc4aea2d0dc1c88dd4622920984c311d8968c507dc6ec2391896446b31a66cf4346783ea28b349057ec2576a89a970ab0cd63d07cc82690b4d2c218b9c9aaed5134616ab6833308533e5abf34b54f5cea6027393e971993f7e7a23eca28b208f8cfbf4b8cce719aa9fb54dc71138e5721baf82d8cd84ae34cdacd7c4e7a1889c34e192a29b1752095aae5a1ade07))))
(br 166
(br 125
(k 7 16 0x191449f6bd20816e307cc2ff739b44e1305d283e6a1cf02cf4470c89cee130705c2a137b25c2a132da662c57e86d05e7cca08310581f33d333086e07aa541c9aa23e06cf213439d9c4f64c9d499098dc1c7b0a413f)
(br 160
(k 7 13 0x151785e5484cccd25a5f9f85e615c91f541e4978b250729847209a4ec411c9cc5e07bd2655c01d84e28ecf2ccae6f49cc83f533c104382c52b874822e5a23c2ff2095c9a5a2a4cc2f9073043f90d928825e7e0bee79178a5c1c2a4a6109d82570b89ac25abb2a5047e2fd529)
(k 8 18 0x186696a95c8e1308e3d609ef0cb7c53495e54991e8b4a21507ce4e7577717247393495c5e774c94897292b82f6295d869fcf1664a3703e71ecb71a7cf52e3e690f4dbaa3956b822f139dc325761855b24953e527a5aa60ec28a6c586c9427e9c51e2f3f198b63f17ea826972345566c102ff038df9c7a06c1c264a15199db548b0a8131d13d4cd440ac9954ae098e89a17f81cafce5a32b8866b3054ae1b168ae0e8d990b978f872575496c5a8d1f9aa2d1f81cbd040a9d9ffc1e84a69338adc2a912856e15132d0b904309c7056e151bb99da3b1847a3f738cf046e41288662e720a81c6e171d0decfc10b8dc82ae2f29bd)))
(br 106
(br 186
(k 7 14 0x1868c18b68ee29611082862debd16e27ad14b1e394c9bd46da47b08febc9937a1cee1b3540eb110b09bb0cc337a8c531b544144c87dce205189b8b4c30b93219a3294b54aa33badce2292707ecd1617050b2643f0d9840e31b90b4be2e8baf2f)
(k 8 14 0x2ab7c32c5348e42f19b3ebcbb42d1b0c9d033721761978e619099a5877e975f30c84e61717afc8e3c92642392b8bccebcc318b782f334b85c14b4a3a33bd4a2072a871cf8f18ac42cdeb51f30c07d4521961839639e5e01c35be050bfd9eaf51df9f821af378c4af1889c0ac2710bb0c0fee6bc0a5faa0fcd62971cc68cc3621e8d82bda54d9fd48e6788f7a3b88e8c6d67a3cb2af051652e17de97e32230291d7cbd26e348e33028f838b1389781798141efcfc794ca1c03cf3c0eda3b85c0ac26185c525e47d537))
(br 176
(k 8 18 0x14325b238cdce4f89b0726909cc3a2f00f373bb8648ef64b91da57d162a97d524c8640e051ef38bce27e7685c3a0c9bc0a5e47d5234669714b543217a883fc362864ae0d95f546d679c4cb16084773d33268325ea2de3b0262685ffc606236df6d06d3a47e723d873c794388c421315b34d83e62f1c8f48e5707dc1cec1504c6c5c47b0b9c66320c8aff19484f617099c262664d25a8d184f715f9c14e7999d23d03a3c23a686d964b02f9a523e781f9c14e7999d937aa0985c9f138a88a52bcc85c46072f8a4bef439c5fea105e3395149854277cf3b27c6d13c48596710c22f9e4cc52553b92f3cbd44289c52e5faa28a3d2e0e0a3ebf)
(k 8 20 0x179c43aee8f07dcb23b13864da73984be2f16de91c4d94516d58d739a4422cc0f3954cb54bc8e0a250bfcde4cab52a3563c728b6d0e91c4366c145ab41f96d85cf6772ccee2718adcdad30731414073f8c5826d21253495c34eaa2c07459ec4e8f29a847310c6968bd1d9fc322a0760916aed5256115d1e39309ec2e1d458c3323f82f385707f4a2eebd236640a5f5e1aa9f18d989c17fe2828e4f62ca2cb617fa7cf69b6f014177b6ab89a413d53e696f6104e6aaad0a0a99510c97dc82f458b47e69051cab52e471285fe6f75)))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_bb : ClosedState 279 (0x20400500000000000000000000000000000000, 0x259240a08000000000000000000000000000000) :=
  (br 120
(br 159
(br 146
(br 160
(k 8 15 0x2f8b854192f1f9c42f8105c17bb385047e5f1745e61268d56271390b1c9208fc540ed59d929746a411f97c5cb40758c0be8ba0387ff2e852388f4b904bac21f4120e023e8280e5d598d3a756a5cbada0fc5856634070b4ba1f750acc478390d8a124d0c9a86f03f49aad16ac41c8502b091e0939acc1b429dac8b2325ea23d8ba211f8d4135a1904cca1923adcaa4a6117388c2595d208fc6a7227e4073b20ac71c2cc126fd3038ba024d8d0c8d5620551c103fb12838241d826b4d6392105ca21f85da45e3935025023b1f8282f1a89945034e19d7)
(br 180
(br 119
(k 7 13 0x4a429e84a5bc705c1717e490ce42fa74090aa2253c80f3bb2fe38e50251204a2170ad38184e4223cc124168a9d0251046125e6a17944128153829a24288472b76520956760503fb0b8c577d2b72f11)
(k 8 20 0x3d29c5e3b4984cb58e81164226387277349383eaa472c8c2222e3f02386690e8a8225915f21371a14543a432f388112517c0822171f8548669d17b1054e0788950788132503f45a35029ed1c4e2e20a84d23b2389ce6b1430a12517968abe80acb8c47d3b818ad47bbb458c24475dc0ff37accfab205009cdbe5f2a9941282970da142a057108c680623fc06b302876227d27164761f1de35678a01610240ff0b3a20959a15a459daa5df58a6a0132e1fdac422636580c0538ac9636a363c875040da4caa1d31f48e2b23e32cb2b51b7d25e14bd443f0613b2d85c941211a1b7d2f8b9aac40626344948271308fc06092c9c82a251de38143b01ea2a0551c1))
(br 158
(k 6 15 0x288d8e4ad4787e9cd4023dd8964c1046c4020045c762184c2e9d189c42f37b0075c94114e84c625310ebacc3a9d60b0cff76178f944d34e298bab161479e43ea9974bc4a5a7a5b)
(br 202
(k 0 0 0x0)
(br 174
(k 8 15 0xb107c4abb20d2a691b20e39ae410edd259628da89fc2f209065962a8d384e092dd4e27b1110c42f2ea982517a985e6362e9019d74edd87c35c1349469c7e510bba4f28121979fc7e5f3a4fec561012a217352d3d2d8534abd904b209454b2fa931844e27c82f093d984df3591d2476c85eee63d9d8d441c1c50bb82591880f33bdb511448e610d5ae6b9d82f836e3787f21f9ed81fc84b0565d27a11c4e2334be83b61178d5456e139441f7d7816d)
(k 7 13 0x319f45e297611387f22105e6a713d89f21daddd2bb110ad38fc0cb0c4a7d3510ba41247b09682d3d2887228acf4c393ddb5b8761512e4e157b34b5c85d24b994f6432d8541ca06dcee4a388e3d215d34712e3dab56a3d85b45f22f509f43ad75d90cba2eed8e215088d8a21cb6f4c7ada179b45108b5c8693388bcc315022f28269d3a731))))))
(br 160
(br 106
(k 8 20 0xc6a210dda27bb7db54e6083be81ee02c4cb209219cc0f143aa40b074b54edf2a9940fd03a4fb549f5020ea5408ea4ca50b00954cab331425c4019682c127703a05846526a0402b3049aa88ee1fa8e4e60e83a16df3981e2435dbeacc5c0f713fe0bd285ab21cbe82704432e9550a0b52c865d2a855b47e771a13432611503ec86550640bd2806210b86472354d2fb81c03099543f55294a32b3409cddc02054640a593ba0425441142cb23082cb323320ba88545afa008553b0c8a8e41ee5e4a8768fd664978a049081272810025539a88d41cb1c0eee3281164463f40849794ee16f8967e553bd7)
(br 116
(br 99
(k 7 18 0x254a792cb4b82c65a9b5e140c97994760bef971a14cbc1ffd70420fc814ef1a0d83ab25e17eb866140ef14b262dec503c402db3281ea0e53074762f65c79348f170c80c954407b8ec03dcf607883edba5304929a426b74360f5048840f1469ab5c32960fa07b9293a379201a346a694b0e8a71e5a0d81b2f62e981e2bb99)
(k 8 15 0x13f406876d250090703d5452a99eb0dffae03bd6913b815450e109375cf69620532b707267ac21d76500f12383fa4aeb6b9a50c7703a4a54d082eb4951ab33b9f5d63d9db5c32961c5f5aea93901be9ac4e1d23accd20b01ce277a135c65442c82c86bb7d1c8ec33322e3944d52691d654c9a881ee692440ac93b4b0e9ec758ee3422be81ea3b0c8d89d4686495c2df50898051b9312c745c0b92a74d207fd029d05c4299eb1aa343fad2842873484d088d0ea89ed2a07b9a476094b29b281351329ec7669432d0fa86d71a45cd7014b2a59959c890a7610cf276b31a82c1e2091640f10270a168383f2ca13f41222a981e23b1b00d666505a745d44070d4069a09192f))
(br 121
(br 127
(k 4 6 0x2348d1b171f974e40b8ed1a36152d)
(k 8 18 0x1b11c4a3a1664412ba05f90b1323c7108c8a61270b2cc897cc847d82c0fb1d02c8d131b06c16af86c4b262280c020b6291b223aba4280fba42a94b2030b048e6392c81c00dcfa46d599702e646c265ea23ac4a1cb08048aba13122352c88c12de272f12da50c4790ac203fb535f11e77229358a170acb269142c0235049646fac0eb15da1204c741f973250b30a2fc46cbd447e2174d0e1b00fac4a962746c4a9301ea298940f5c91f8e968a87e1bf57d32430da01268d90cba00c0edaad26a58b203164e24fb629edcd77d22701fda680d1e039ec2a2dad4b1772c2cb69346c56db9cce2be162e11a364513234f62e3f218bd22872b47e2d153b))
(k 6 10 0x2570b28628f1b0ec95a58a360903a8b1c5451014ed023504851189283978c55ba6a048aba3f))))
(br 174
(br 116
(br 62
(br 230
(k 7 18 0x62252586cb143b04b47a17f98a058a1902902319bc9c423d6d088e432a4cc4b60b8304f48014d7d27f106c5fb2626fa87e61d27f103fc94b67a089021ea06dced825b74b68098ab10961b2d847a412da39036114ea5904da628f9)
(br 224
(k 7 13 0x730207b9a58200a4c4aa22d1bc5544513b60a4cb209024440246d44830206c4582695b6d1e60c2e6f99aceb13e42eb2c5510763625db164ee091120aecc1049c98817168c826b6973d)
(k 8 18 0x5a4e4d41827a48a13f6159909c1277119bcb4f613ed965b45b49d883f33a54576178792d0bddbc4bd30b98c2a0999294eed3db3105fe5b3dc083f3391dd2e0936cd63904f49e8724b8483876192745e821db74124ea340e1703dd8282536505e4dae0e58219348b81999408e4bc3b2d29a746c46969ecd205b043f207b86526074b03b147201048d50219d74e8961917204bc816291c32f6c134ad8992f348322ec1bb16cc13d81ee358d3041210c99ef5c3d5d88ca9992f15d9)))
(br 76
(k 6 10 0x479940eca5c22df933d8752e690a9d696b637d1a5a5bc123dae35c55ca2f5112dca5a2d8bc2a6323cc9a62216328d22d17fd2c7fd0d6b6c13292cb31e1b53a6915074bccb96e53d)
(br 48
(k 7 14 0x350546a27d8bc32a27296a6447a84ec882e5468b6c49a13b1665b62f726454937292c365a7b08a0c0f7113d80f51b169048d0445a0a96153b07c5e2d0a844242396442a2236de08227b6085cd207aa4c2ab6da023ae3960ad9a41bcb0731e822d72872114b07)
(k 8 16 0x2bcc418f3d7b6758bcf5ae52a3d05ca1feb1ab5c072f26a89d6836bcc8582f0fa8aed2a430db5d323ea5c2f10d8a8481549a59264132854f25a498943ea382759d7321320a056c24cb50cca178d84f328b047c9934dd88e0475d3a132f419a582b6468bdae75b5c1717c1b7544418b84e192f9911d6c6907cb67b6d81375765b0b91c472c1d2451a0460c1e63e0f49576190e8b9a408a046c13250650609bb2f1529d4b8d96f28b67b60994110fca4c0f702e5f303807bb6aec323d8f25349b6810881ee6a207b75c7b08c1a58fe75a4c967f548243ee590a91db409071a844df1e6bbacde35267672c776dac446113784b0abf96cde2055fd62a9048c72cbe6820fb))))
(br 106
(br 180
(k 6 12 0x9f21c8b5b2811788725b5debbac24ee4aa0562238e7d024eec7cb0ee391d35b5e3c77610fa11eb47)
(k 8 15 0xbfc8f10aa74fe22f117984965a207646a5f047a81fa479940ec97c242f6be19af82749cc1283a94991c1f6734301eeabc681091570dde054ea98c930a3fad068d7f1cc2607e8aaa92897f2358f7905d7c17e0e351e95c12d044090899706a216844ee8d419d81eec1186be99d7df05e436b88aa5025f16b056db431139b44609046da3f18bb8230496ccf117cc830b5dc9f3921dee5f337881193e5b6db9613e71f649a63a641235f156eee1322bd6d7db1e4a6555480a793fa4cd617eb1dcbc6a5a328ee091a91c7c463c4ca6851c55291e0c121f4a23b179947c446b04adcc44777610b))
(br 121
(br 180
(k 6 12 0x379ac42d763123cca04150b91ac5823d4b8a22d5f6d0b42a271c848611fe91c3f0a90e5c449701)
(k 8 17 0x745d2ac10a9688a153c895623e09f3321117f534d9010c576350c534611aadd82a60131e17eb1a8bcc25a0dfa5d188f8b404c79354cc3627a6d8152dc54ca048761169e91ca217ec448621a9a65021f7205b6610bc22151b05c2215439bd2640b99689fa447d90e2e91cbe77478888c5c16928bc570c3d0556447fe288d321204c443e022361f130b8be650e23c02c52e984950c6d85e24a2f153b0df61d184f705b4271b28feb234f64d83c50472d0f8c7ac6a52b08131ab148e7b5183db0eec523f592c8f35179e8da8f0372e8323db88e83e9111181f1b65aa90fc6b698a09830be2e5316b08ee232f990b))
(k 8 19 0x9a2692d7545aeb73d8bcd2044096096a8adcf628979a5b44501ea190392c4a13eb0e86c54caa2bb2d8fc2fa81c8a151c9d8150c9640f5512f0721917408fc861fa04bc2e97f5857fa5cbc1ee3d8c38607058e40f70c9d872eb17a8888b61d8d4da1d8bc731fca071e65c2a749767b1283e38fc04094c727ea4fac5e0fc80ff0098c72c523aedec5cc7c10c2091c83e64d6c917a44dc551831f))))
(br 172
(br 167
(br 186
(k 7 13 0x701ef2e5d017517d03ddc47d4c9a54a173b81fa41f59512f07cfa154bc77322e8ecb469c70ba971b0bc3f2173b81d47ac20cc9672e5d611f5826904f51d8d85e1f9529dc2ea3062ea0ca70c4b2a7d33b81d475c1ae36173b8fdfac6d5c9851fd21b50e3087dd06fa07bbace2d7b711)
(k 8 18 0x27970b7640fddc4c4389dd4a5918d39f4131e232f817a82f738c797714d22f012f9b26d52bbc4eb93091df46c9ac4f1175bb8a47ab6dc46907f42ebf062f854e212a204e1271eb1baa92e8bcb2a22743be81eec11dd9817717780f9785cbaa23b830ec242b320c477078e01ee270491c7eeb91acfa3e81eee24c8491e3c473f88f1ec20c3d2b76d81eea7b301ee7d8f3111d304e0f984add7211076d72888824fb1e4bb084f90107))
(br 181
(br 143
(k 5 10 0x410861deb15328fa0c82a20ee2b4e0be5040e11d71042a070f844ec5481d4422477d)
(br 171
(k 5 10 0x416523a89542be5447e5e4308f212af5eb8e676c305430daa191c0e3b7d)
(br 119
(k 6 11 0x8b5ac71fd4a5eb53b934272883916b4b503e3a088b065a81cf4d938d2b94764121a0c36a1510edfc710387f2794ba7)
(br 127
(k 5 9 0x3141ca24123b2854157d3511ea8f23b88767d16905847d83)
(k 8 19 0x1fbb41fd01c75045e01c9a5d65a086cbea1c71e9925a2a0e9525e2293574275681ea450e61deb153286c5465453c9cc0e772a9c4bc7c5a3281ea1b16a770dc68a87c531681e2e50d87cee5f4e0b28f072ef58d51e9338da93ec2a915276a4b268d5fcc27723a950425a9962d326a08d3b53b979760d4447f581c2ef58bdde822d4bd8aeba73085fb830f9d84d3c86c4f703aac62a25b00f5328365e14cbcfe2aa25b1dd3822e993b160da401c7a2d1886fac5527862e91c1d21a4cd20bdf14b20992c258dd28f40ea92f510ee1c1f84d479c44e3607aaa445b53b8ee07ad511155a5a176d40e7bd62a5445a3d2f157d)))))
(k 8 17 0x3f03d8520da9848e26ef06bb26b0f5c4c24751638b4db0d22fd34b6384f322d07f55aa98c60f98f90544389b471275116a3c181886d6a271ef58aa0c7623a88468ff58ec5c44d74c81ee2d09f2ad0fe44f117f4ad070b9d607b915dcd711413484d298b42d6107a86cb32a5fc4c1ff138ab487e2a220cc8b7ac2d8d7d304177b305f4412a87d9685518306f9511f914ad09b1ca23e2d324a217113045a110df2a3066392c835122b042208b282a1121cc81ee822a5456e3f43a54350bf2e9507aa645e8603c50e03c6a45d822a4e2079a8a545a2afa288ed5143beb4ae83fd1ea7)))
(br 152
(br 167
(k 6 12 0xee7d608fab707ea3c4231d1d661103afa65827163acc2f1107cc74d9ec8d9592ab041c247d1dacdaec7c54d)
(k 8 16 0x1110983626296422da0f98396d3443e68f16d38e9cad59be87e42fb2cc6cd5d20f4d51c390c81ee2f2cdf445bc592c5042f23889f41fa34807eeb86d6603fd8aa21047704727d3507fe0f997cda9759108762f11090a62f1d824444704472134e633eda8221fc448e83349dd82419824bacc229a3d6d2cc32c1b1536f0c16ba4c33625b415f0e532110445fe3d1b4b63b208ffc11065045e691d8e5d36212c21b562396283f4de8f0bcbe210eacc76ee0b8bd32d71d8887e3b11e62c0a88b3aec110a09ae22126909af6412880f719088394107e8844089da582b3088e4242fa20a846b20c88423934e7d07))
(br 162
(br 180
(k 7 11 0x1fe025b771c9afa29903f49371219a5ae8dd10feefabea742a05043e7d218649054567ad82415140b146b3907cc0ad49de9c7bae288642103e6a2eec13eb8848416d965449500a5cb41ffd83d2236b8481f39905)
(k 8 15 0x482e71758251dae17a04763d97c2e996580f7689348eba975b1688812022dcee22c11fc446470084a1f5da8582d73b8ecb697658485e9c4188a6417aa42a250504425f411d1166d11120d7cd73f6b9788e0f76285f06690bc7e3b0a895f5820a4f105d514ac182689545f4143e6410be0fc2e2f0aa1c14229a0fc2a0a1d0a8fd83d2a5628f4721f98480be96a26c1813d62f412d0842262b6c2d088d3b627596251bc93b0ecd2d721d085e7d03dc2f6921d985b820905a731))
(br 166
(br 180
(k 7 15 0x184d930b584f912d683e5b9707ca22f103cc62ebd911e6ee39364510a997269c288444e2f118b5835759a4e356d31fd686fb0f96e5c957d0907f234b5d8207c825e47513e8bc44761044a22d9705)
(br 192
(k 6 11 0x975b1689a479a9854cfa699343f917cc1fc934db536d31c0f7609d875b6690ab06156c5a3f5d1820f54b87cc12d05fb0f96c761fc8b6d4eee5a709)
(br 196
(k 7 11 0x8b6d5a76150456e145b1f208612d87e5d4c0badcc4b66130f48bc153b59b05458adb2198884c2972d0942a9d83dc2f7d0bc5e3e7d1720f596cebd7111860414168fdc8f70823f742a5c9f22f9856a8908c474a8a388e273906c27dedba4474c10c2a8efadb20a147f20bf21311168532d17b5c2a3eb5c46dc67b9bc4f9088945bd2c54d5d)
(k 7 17 0x510508f915091f817178fdae0a551105e3b07a854d66892811239bc2ff56e987f237a6aeb4bac5ed723a54863f1d81ea2890c5ed71111cd62a37dc83d32691c3f92505278904eb308bc2f41b24c2098fc5e15308283f1fc934c2bafad12d1c43ff0a872add326844c56ca3cc11dbbc8609e2e28362b6d44479b6c8e8f11d30be63f905a7))))
(k 8 19 0x13f60da21fc98a8e7720aac479ab781fa5910442350f95447a143e5d208e4d45fe12ad209453adb098e4e26a27887f2592398c8f713e5634e1ae095937e885fe4a92e4e03df44fe47048b44404b050e5a3088aa5f44735c17c87c4424434e633d04402ad2d720944d567a2591d8bc07b9a23f54b97c8e22dea735c5a07cbc3a6f59b1544d21d92a82d14b9a54e322354423d776b056435acd8a8f51213e81b2a97d1ea2433e994d6d7110907))))))))
(br 165
(br 105
(br 139
(br 166
(k 7 14 0x528dc0e110be211550223ecf0c82208c2d38198546994ba2d0798672d288ece93a3cee85e247fa742f7089bb9e6127d92eaa41db87f44c08a0c264a1f98365df2d38b63f398e2aace2369c7c1f411705fe07dacc297111b87f18335)
(k 8 17 0x3faf2281c6a2bcc26079acc46a91a9b89d13288d69c0391acca235cd0af34d8c41f513bb44c6b0601418f4a94ae8f03cc88c323537294450dcb9b401e74fc3732511100732730e8e6490bcd328d0ece90a659b80c3aa34e1a8e2571a88d6e3907174361d2899cdf349b138d41383d5321d1aa8c18f86e07089447a5b82a4d1a1d01c2f1669c6ac223603a6207088640c0303d79283a930be56c5b0cddd38fc731691ab63f6725857c96603d4fd3607db340a231a65aa88db3108d8f83a0e92576190899e9dc22d4117))
(br 143
(k 7 12 0x830e8821dc90319d0b888061be4b1c5506b305056bc0585a8265428f70d721703aa83eba0e858540f5038d4e2791b1e4791b054740510dca342f9290fea555c87c6d578e83f52d411941b32dc84682abce23617a8b87e9c0b88474de528f81ea358351)
(br 115
(br 167
(k 7 10 0x2488a61854992c0722926db1f8849a763ac88a152162f922b58162783551f25494aaa94683ed260d8966c4e8f893cb8306e9c2c5c0b8972452691508a692e1487f3c358f0719e17f85ee151097ec5f39bb9)
(k 8 18 0x1b8c2268de9ebc26b24034e4b208dcc2065d1dc6ea72ce68ed0e9adddc42a8e964f6b9291dcda1b1b8da970986c5aaa2a83e4b2cca8f79e6b5b9c5063b538f92ddc260602c3fa3949685950fc5063e0fac84d741280964f61303a4ae45fd9058e1f2a8aa922e2ea140e37cd110e2e659058822f91284b72312c9ec2ee6dd02ed28f0b0f69a6119af09ab21f5d184621f419b40c166bcba8525c1c6e6d7326874061b8ce692e710bfc0e71679ec17c87ddcc3a5c9ecb21613f4f683b325c06bc0580ae80213d45fd418042c0c850cab26d73cd0dc0e593d9ad7232efd0160587f4041b1292c5c850cad5ec088c926e4de29b35))
(k 7 14 0xb4961d03a262bf55e5b9d1183dc760dc04a7032ab355e1d7b17f207881ea553080c4237c307b8d4c3691db1c155a31caab95792c950aa3e16805765ba7035594e2d598fc57071be688bd9049d004aaa7258fc0c09956b9555388836253396a54960afa6517))))
(br 161
(br 139
(br 127
(k 7 14 0x29c178974361f9055b9e36934c3b66b0104c96016664c059146ee907a84c011b8960f51544c8a923e46a08b62fadac49a161b9092c4b66610849c5517b896271b61693c736c1ea0ace2e2d9244b4c8f954259b82c0227308849a2cc7c420ace004dd36454cb140661133b)
(k 8 14 0x11ad16d92cf2991aacc1c51c225f17688d524468b90442ae92c3e411bb942e3a12c3a5f17491303aa631748271f0884c3f1174682e2700a0a159429cdc620b1305ee108af13722984210decd6f2e263a07ccda0fdc6f3c9a28e2a6cdc8a0881472130bdc2c7c08c685ee0509a0a0290b39941f0859c226118e1127aa34ba551559c144c5c0eb081fb9447f21333d6e0a970b1ac970b452702f9858dcdb6617b984d6264703cc2f7019b4d661268b81f170ba8e03174dc7e279e02f71fc885b52e032690a176e0276a9))
(br 143
(k 7 11 0x3727f81ea61c35786ff3ff895ca4b1881e2ce93468b8c4ee4d1184d5d0fa898226503c30ba85556e01e2064530b6ac4b677358365b37556f05ebcec18a946a3e2d15e2e6f0fb446aca0551)
(br 127
(k 8 14 0x1ea010fae4a44b0b4520146a4ea45c76148b496f61f42d423b984d40a235789372628046e760f8fc96f64ff1366e1fc85e22d6d388dcc202452b42fa9b4c46e1683ee1b1f76c46714d30d78e26ddc8b423af0c514c20a3681a38c23b429059613638bfaa111896555a80094b8c0f90daa85c4c46ba2e41ea176288c8a0a4e06d1da216802b55d270184b1f07fd72019db6c1282c05725f49132bce903108ec5af60551)
(br 151
(k 6 14 0x17288295a3d9080ac458a9cb61b6f35e199da42e5103ccf66e104520b8da0f9a89a88ce267145ec057d4db9)
(k 8 17 0xa70982f72e55e6113b156e031303d446fa2133811adc4c140bfe5f148983c40c275d2d46e951686ff338265a92a55241fe058b54e4d8c45a7de95b9340dc2cd7b110daaf4b9c7a4f6b92bc9c311489d361c91fe0fa83eea56db788252af8b4f75e248043e9b5ae6d98da2e43eadecd5780c297b770036683d4427b4f887350d795e06175b7344c5c3d8f68a3b81989b45d176942cb5275c88b1405c2c2ffaf5a807fd883e66d5f08a6837fb75962ff0ff66cc50bb905fe1f98d7660b01188dc06058c56a26a6dba0b2900d5e29468bbd9a85f51bb948a1d9f47c690fe54a5d1f72d2625468b82e5986c2e6946859149c6ea5c769362a699e1611b90551)))))
(br 175
(br 139
(k 5 12 0x11a822d0272a2f8d3854012ca4a743acd329698a47f8a8cadb1388803a2076343e014151)
(br 143
(k 6 14 0xa8381ea155c82c0677c31bc3215c52e55e47572905d4e3720b28840a94955a207897fe17359058a0580cba422bfcba3aa211)
(br 127
(k 8 16 0x1740f313814322ca883fc2a270c91c7b6f02dc88e3f01e39e19af0640c6f0a91c0a51144de3f3d8540f30548f6f028f51ca4dc2d928fc1fa96c5a3f15238770fcc8eda376eb7823ed9659e3f29af02ff4d1e8fc16ba15e8e6f290301002af2c884de03007ba5d13290b547a94923cc26f3b80428bbcb29507f89c2b89d97b65909d785ab136b7d68eed607982edf7f8d4111fe47dc8b56a010367f004b544734681ea5b1533c7ab1474915c92170c854424726d780a87cddc8e062885c2a2105a71741b36cb2522389d78308981ebb606050af1886d4249259697482aade1743f1018a4043780c040a0f5157d)
(br 115
(br 163
(k 5 12 0x26aa6e44536a92683804a45a0f70b8de4e83dc5af629c4b5ecd1d02e521569)
(br 172
(k 6 13 0x108096542b3de71a73c87c7b3c94844593d85ca534d63708af9741fe11f9f4e3703a527d53974f69a13acd781ffe3c234e7d208040c149a5346e34a344cfa1505)
(br 190
(k 6 11 0x849d1ec529cda7b479bad42f9043e61b588b2dab530dc88fcd05fe0a31063b68f0f9040c2f347e69040f71a51e0607f82a0a5fb05714052107)
(br 199
(k 7 12 0x5a9bad4fa9aad0fe6b141c3141d356b725699a3e16b7809b63d1881d64fa111716a143e5d0ff63e8be22e1f20842bae62eee899b6b76d8387a02b92ca48deb903fcba2d2c83dc0b9356e599506c5d0db9973ba52d22e9657200b7be83d410b74aa470e94845941b8040e522d7b)
(k 8 16 0x2261538dd9a07c2b9a0e2d01c043706f4e6d03e7935635e5aabcbff15a58e783e75e3ddac787a2bc924a974db903ff56d78a629d39e8dc040ffa3d6217c73c36d88cad7b658b6cf66bc52683b983a210843a2e2d2e98aa7af0b4a6d109b5e171eb446f1e32c9a2f31f5ec2f92f94b1c2a41af1880c420e06d4e6eaf590de9a3d1fc40e31536bee5cc3ee1943a151093a84f659076c59a521532b1407a81ddbcd26845a21f7335a27f134a84420e028be05164a4829a6147dc822625ddd)))))
(k 7 18 0x261901fe05007aaa84d4e7a4d0109d620e0fecdc63a200b72cf038c403a21d1514e07fb4a8be2151f53a4a34a77f1fa6d6eb11f268c4320622211705c6d16b740411371898a0e27d157bd8ba410022d6f0df344c0a0c2b1032e88abc0a47171559611e496d038094e6e31d1028a875f40f7)))))
(br 182
(br 143
(k 6 9 0xa6f5e86ff0c9fcde4ae503d4b94d25abc0a1babdbca4df0eae504412958a0a3e760843a0e88534a45a2f4742e654151)
(k 8 17 0x1628d01a95364700d1ea12c8f46f9a0df206fa16cc70e894a423111fd722ef669208c87d16a54b60f510b1d1a02df48237108b82801d789d429b7d668bfd012080e0b018975d018eede1fd3692404620305bf877030081fe6f0bde948e1b82e6c03cd89f34458a1b8291d93ed361711008361bac48e0f5cd208c95e314d82c6e0aa21be941f301814b937a3816fe162de31ad14814dc6f02837b88c8f5e2381814166f5138de05169742a8ff7d08fb3d568278dc9acbaad6f1386416071b60e31470100257dc9addd52165359eb16f0181507043f82f564d13614059e031742f7134262e05156e542854ab729fc1ff97132688e7f778453637053b11e682e0541bd))
(br 189
(br 77
(k 7 15 0x4cd1149257217551bb3c06594cbb849009b99c0fa22c938034cf79dda2de05151040145c2a79a700b38921ffbd00c6f0f823444e99295d70adc014d5881cf29217132521113a84bd1724b286e29c2e9207ba69bc5443f68140541cb21763e882d240f7a90ba41011385c4c59c3a9c75446f2885a268b8882f0e5c86b375bae57c0e09c1c6f9a17d17b)
(br 84
(k 8 16 0xeaf06207fa844d032f888b8272f8bc38591191524becd03e883e8503267173287a0315a711c2a0fc864ee3d029480a6fd106400d5ada8e02d15dc121415a7bd0130a8a69cb65dc107b83f96898619641ee3d5096e0974cf36ae40603ae55e4f30f5a2cd0380c5d115b808a84d608140cbab108fb07e4b3835e2e1d7d027053d8e43a62bac90881fe6b0ea3c2ff384ba1d359891e5e889e8081f30de267a3811598f055ad8a1d4c9ddb43e8143e7f13683e64d3b98818060b80a6c9b1ac043a9aad4783ac40a8769c0119462ad0e85534a409f6050b89fa4b28efb5e2fabc0e31b551)
(k 8 16 0x981ba76881f91681eea70c948fe07ee02b12d3f0fe6d13b8a577043a1f82647c10deb12d68aa9743afa5080dbe5f0a753269d139543a53cea6582d1029a23f900bc9fc0d9a5f2e87532051f13247370882ec425c04dc273d98ac51ede522c416927b2586cca5a0d9944d4443d38c4ba51015f5a22bc1d514cb069c6081abc0a1d7d2e4bda161a6433a20e948980e111f9b57207f97416bd57d890ec12390e1960a640c51052f8fecb3381f37a3eae8f8b80b23ac4320dc143285668981ea655105c32c58769)))
(br 113
(k 0 0 0x0)
(br 196
(br 84
(br 146
(k 5 7 0x9e201c38a7284549a2a2d7b072ee882aef21268b839df130d60e5d05bd)
(br 160
(k 7 14 0x474a874473299cde159904d01a383f3821d79598427639884a42e23a140692098ea882109949243a0f709a132499cd6777a1183f2f62b485322b4e03f2290b8fe40e7701807018ee4f93587f54a1354956ad42a3c0656a3c5ab28f820b854158533de8088e59118143a517d)
(k 8 16 0x4d134d622071086b11108745fe13444421d5d04213cf4709cb23badc849a4390e3f7476f1743cb9acd445103d42a552947255088982f7673b02f9c93387da22f7a8f07c9a479ad4efa138ee548b97df61c870503dd8a008861cde9b26d1cd62f726c5c274dbb87910cd8ec158aa221e9c43d39ac3e2a69e3d97b63d63e081d9453621c91e80f760e58be611a7bd11e1f26adcd6c71129a9c10d381e2c7510ecc81837985fe230503fd8e144222ff6391c230562c7b3d5a0889c8e990540f13387d42c1688531162be821638a8454414516f4d0172d8ed34de77111089c394701b9)))
(br 117
(k 5 9 0x14e6e2d26b780c269545c459a28b042f0e668b60eb9268b40231d1)
(br 137
(k 6 10 0x196cab2371881c067f194011501d394e5a5d04c37aa7040a2a2fa4952130e96974a92951)
(k 8 14 0x258c58a6281acc2c9dd6e06de3781572a1551c8821f1696574a73cd787499097660507a9540fb38b80e01a656ea703ef92a0a2609814540101924d60511bd0521637e9bc764cb440543b4717b4ca150589ca40b930985a1b098b801134d964ec842fa98acb4294d7aca03fea1990b8a9e4cb2ea54beb913730b4be293c83703e8af40b52688efde5f08414541765490061be682b0b0e991d5103fd192ba8f0157ac84d365884f4e5e975344d010b0a20ad113af4020e17d62ad070e41f75294e039e87370a2419512c5a516b0a2414d3bcc8ca01258f43d5ba703c1))))
(k 8 15 0x289f4179b5ea64764db152fd25b0b62d59479bc22a2bd099c9d25b030de22035ea9534132101118031768a64a207baf5142f892a207b88c454ecdb5018f934be7d02b1453e69ef443207b811638040c9a49688420aa299015015dd380f50169735a37a0e2f85cb63b1f4220b720742eb332a881ee0a89e94eecf778840a49511665a157783dc1d8187ee4dbda723c9a33c9b4e5dbd3b8092a3924e6827778140f5517daf))))))))
(br 171
(br 105
(br 143
(k 8 16 0x196f47e1f4a8ec970d47fa95328b8ba02934c27786698ad625d2580fa9ac15625d0f9db5c05f63ea717bd0b15dde351f40abb3115c6a3e2d92c7e410f81717b985f70c0ced0f8fd8e0f437864dac8b22e4d05cfcac0be48f5529c96065deb6baf45b0d8fcb22e0d8fcb63e6e6107c1fbd07e52478f9656e6103070364325a9c0c17bd2e8cfb2eadcc23e1633763f29a94421882c7b7a570dc65ae5d007a975770a3dbd9d08216377d082bb0d96c6e3f0326c14bb208f4377a2e0e4c55a371f96cba06c7ed3bd0185a9c7c5d298a67a2b1f82e2e94cae6c278a443e171959450c37a293eb0c7611e0e41bd29934c2326d13407d80e4fb10a767d3f0b05b9)
(br 139
(br 152
(k 7 16 0x46350384a530c28f17cc282e8205886323e05a0d3a27eb94164b2b119ce14038588c7c5b410fe93eccf05984123b8ca3b049043686d7010ca1f0b831c40707a82414460f4040fd19a50ac2bad03f40acf0ad9e0208d6267c90e1443414bb3d8604054d036029d03816012a90c363e39b8d56dd21a746ece92785621b8507c555b413f)
(br 166
(br 134
(k 7 13 0x6d058a5358e74cc24d036760f8b8733a0f85cca555b6d5db942e551f4e97576dd16988865d329550a17b63d1761b2db380e4d56d38773ac3faa53acbb733283cd142f93c8d40e4d852b)
(k 8 16 0xca552189404944caad4511fc2656f1c81c9b0a2d07e4d855d10a0e4505a3c7a479743f5394512ea3e14821fd1045c3984e16940db949e243558f4fc6f19c0d1e0198e6959ba479974132182a252187f614a75a3f116c165308a314133aa86c4fa95a2b312ef743117c9361413f52436132689b0abb921f2ec9d2b358e43e2d87c5c0e26412982c1207a9cdca79026ecb61f8d0829d3982491038cbca182b1ca351fd212872e501a3cf2626485e987612f2e786205071b3a4726d89f6733113ea3104b755a168103864564d85a7))
(k 7 17 0x16fa44a1b5d94cb61965c2e147a8a1fd8a228aa90457658301a9c971e8b125f4b3cdc350286a6ecd3a40e0c030bc506322356c168a3e1e82c6e612088521824e34e1b258fc780ace90cef4e3f2093a3e612143fb3ac373bab69d0a3f0297071761b2582b451b9842d0be102c821f66a89960c1f86caa7137e88a26320717)))
(br 119
(br 152
(k 5 12 0x6a0b49032de38848ec0fc5453a4305a505f27909924d6230767848cf071582c08527e55)
(br 103
(k 6 12 0xbd72cca4306d77934e21a08fcbb259047e92ab2a9764b1286c65aac764abba70396c14572ecb60221aec650605cd)
(br 117
(k 6 15 0x16c8117deec96017361fa8033d5bce8c89516e9c0e054c7e4aad5c60583fcdfe3713e6b11bc085615763f25a48951fc2aa86b538fcb6022321487021f96c67345b5d84c962983)
(k 8 16 0x2db68b74e15a08de040c01974ac6e8a8f174136a5380ba727c9ba850ed740a670a90d774a018c2da6394a6f30fdcb2cf2b00c0a0f020a4861500c13774e3a40d1e560bcc1cbb9a3978452ab0385e65b3f2ec09ca9e4826749174e51adc5da921740652ae1ac1cba3790dba1b2e9582cda6ae62e8393542e4b7462ae81b72ed944e052cce89d3cd381c81c9f20b4902a76142fd93a73850fc5759a41510fe80a0c5d9541f7138382c9d2c821730982d442d89734ba672a9d808822d907242b9ce14ceba55450aa4ebb1886fd29ced76020a2cc526b2c8250d94d9e5661015d0381283ed6ce6415d8188512aec860f9a004ac160432a88ec46b58391))))
(br 103
(k 8 18 0x2ed8e412d807f5f52a36415d96f2425aedf4829506d763e67832181b0bcd765b75e5904255d81fd4a8d96c6f928a63944647e0fec17f63f51b5dbea6d9617aa54514120d2e1b1f2d8fd541bd3904638faec7e41012588d1b6592d766590455338f8b496bb0fea365d1e252087ccb12c1915763f51040bc925b2c6f4a129166c863f7d14ecb2087c6e0725ae41f62092caa2a8f8581fcb129140f36a20a4687c86c703e73251b5d9047b75a597607639048736259fa486e06f53d188ac3243251f96c0437bdaa0c3fa96a191b2747c5aa2bbcd)
(br 95
(k 5 11 0x4b1db347b1f3da449db9532e554765d07b8b90584a740f72eb3414e649)
(br 115
(br 152
(k 6 12 0x924a5c0a0e2b36ac4e30986d54774903f53a0502c9f21fd0160903f54c211589c16940d994fa6a13025bacb533bd253a0581)
(br 117
(k 5 11 0x25058ed966b4187e24902c02532286506aa64b3416530ed261440a99256a962d)
(br 96
(k 7 16 0x48581c0a275cc76094e89ee530799855a16cd094c2ad0706ca60b2c926d4854e896040185a280e0b199501c07f858ba532a8084b03ca8c9142995404960a3f12049d0532ad4328d41c639a850afb03e4ca07ac285ea934e01eaba81248d41fd2a80d9a1d87e220aaa9502270583)
(k 8 15 0x12fa68f4da759a610184a1939514ac6699604320e1beccacb6d188412581974aacd14ecd2492c5a7a668382ed41a818922d4bfb079ce9dcc2b2208779a49075bc08e96689cee971b98492b2b705036ba03329240a214263f503d4ca3286c5aaa4e8a06d54ca195ac1c88526f8b34429db37583ec1f8955cd02429e48207a9953a7609966132a8d5565607190142c098d9953a09248978515394699342e1574049cd74ca7913a493283ec127385056030fde05deb3124ca350939d39287f4399934e52174a62b0a551c253850d495242ace8d5caca2f901))))
(k 7 21 0x42b2c3e595d92d4a5b35adcee05e6c70992c0e740f11d824ba13ec8ab73082cee011a9580d4c125d2a87e252a544c1798f85d1f26d55afac2594a14aaf64e8a7344e808264500a74ba0f53393ab929b2c8a3703ac9c6078974163f10d602375caa88d3600ecf308ac4fb0ad644283d5de95a510e189212294ec9c041eecd05)))))))
(br 117
(br 119
(br 109
(k 6 10 0x6ff2590e9c7e1371b7c4fd84c94b64ba720496b15a90e2b409bfc8f259bc2a483f2192e15547ede131096c5b035ab7d02cf4d80c625661359b8db8107cd)
(k 8 18 0x812040e9cb50de07344da980135838dc9b9ba2122e6215cc0865062608c9a191b84f350c5314d7c4a790984a0381094079a92176de81014d9366e0b1155e2b52cadc8a138105902b7098ca0d7c3397c652a83408186209d396a19268dd06b79a2d53a359520565b65d934fe531cc942f8bcdb84d24a42966a84b2156be855b2588b4217d5674407c8297342ab8c89503e4274e922a5516c16854180c81228040e0b5c87f603b3a0c960302ca5240316c0437019fe04df1941e690a66c1aa9f83101aef7c56a75082c4b50a6c7e0b26c8a0b5f0c40caa03e6a6816294d8fc1fda6cb95b05af8015b4dacd079a421f954165be117))
(br 161
(k 7 12 0xf81f3fc8641907d8ee551b92654a422a9aad6a95669682aa5b2c2c6985da8dc8a258fc5b658957d4e562bdc915084e9c5a0ad421f455a92a55242d1f8e2c31499c8a511325b7db41b83ee9d8e5b0c82ae58ecbe6163e1fccc2230c8dc569a06056621903cd17)
(br 70
(k 7 21 0x37f9021907c420fb1723f3a1a88abe553f92654cd3b16a886ff2581f3c994949619095ba35618644ca7447e0648a26951142933ed80e0b13fe8d5db6d960b1bc398432451f5883ec0303e413288ac943fb5d80ae56a0b50bfb1c05da944a48a3f4aa482290864261f6f9b4a57c17df4ce875c92c4d2ae11faa801c056a191f3097caa4a3fcd17)
(br 77
(k 7 14 0x5ff0ec4c867d17d9a4315ee4b29168ed441eb744e8a90ca2560203f5c536572b0f89c868ab11b9be295c5140eb916ed4dabe13a2a51712195f37443fba6c7e1f09707d8dd2a3e269643e3f0122818840be426031580a6d6a4d04c31158080c9ac23fcd17)
(k 8 19 0x4ca5425b6584b29508fd3a5b658a11f3e8a52a2ebe12c162b3684ca45a3f550162d5aa5a48058f96e1cde190301f3faa85b4d5f190ce573d0c286678a9594409b44e6a115288a451430fe62e9201f652151daec2eaa020e6523b5da1c5a676fa73989fa8531e6cf22d1d90c0eb91a843d133ada48273441d7242bf6a0a217011081fa810ca854a569b0518550a49a228a48ecae556f4b97c152d8ecae170e53442576e15954be4d05c761f0a95d436e628a0965f7305c63d216e183e672b9d96e1c2da199c1f51810f43e434530807b8a944640c2bd542311740805e62dab2d8ad422e0207ea6d6a018ca06dc03284f462b171cd25)))))
(br 119
(br 87
(k 8 19 0x28b28a4769d05b5dc180b4e6e6ddf270b65d2999614be675385465958173684920eca39a4153892520491e254299ceca39a1b09524aacbdf2fa46d4a7208a4640a0e0fc03ef9433a7605ad5ca031e959856a0903b7d2855ccfe051483b14937247e1d8a5fc2920d39c807df174825b409027f2083fcdfe538a6839ebb3ac1f715490920ad2574fea7149053ee152a8ec139bc62bda503e7ac019747e56268581dbe32ce1be3c491f98b340b36ae81c0a420217ce63f4ea0994a219c153a7615274a4511fcdfe1549b9)
(br 99
(k 8 16 0x2f94e5ded731724d24695cc4e5d8044eae52005421757eb001190ff8022952f59dae600574aacd17670296ab907e5987538b28a0701f771128ba85fc7e050395c044fddca683f3980895512b8fe84a12d47ea7f1fdcb791eb55cd8a482ee88ba6a09730a63607e81d6a0483ee52a250882bb1f81c07ac6755a9c5c7780a1c8a03a84b67e9b490b602871b8af34379452452090521)
(br 81
(br 60
(k 6 10 0xcb3982d43da234eae401efa857236762e5fd9a9b419752576729cd3a7f5092556284329d2b58dd8b82ebb41)
(br 78
(k 6 12 0x4ea0d72df508d8a47f49259d90cbe3350a012921aec1ff01ca60b494100ff838bcd0a2641d73be12ef4aabb1b3f)
(k 8 20 0x488640180494018149f26f8d381c5cb90669d622b0581d040ff5242e17293de83124a40afe760bf692ad0289d741fb8de6c2b1b81f3445159b59e29049caccae6b014d81d9a191fc5609050d60f30cc1ae4590494e5904a2841538ec5272570c256d609010ac1c2fb3c1ed457b91654a0a830cb785677308f43581e6a5175cc1972075282ed43287b12f889207f443094da099542508da92cd5d036be0566974927e2c836aed28fc056a835c9079a87029d8e91d92c7e3fd0592422806f50caf7174160f31c8afb219728322804ba0b67b8620103f486d102b697c4d1871721)))
(br 93
(k 8 17 0x1baed24aa24ac57426b98b827df1d9cc5642234e8b9bd224d4182ea1038043ff9a5106fc20b0d962a101ff0150b35065548f78e65ae4a0cfe454cef9d82f925aec29623b11eae48802008bc45f35bc9034184eb2d420e4d41ade6803efc286c289bfc0f91bd0ae49646a856d2426e487f255da84969203807345e9c9d1c9644d011becb734ea64364946d39454c3f09dda512e8537f5ca68bacd211f808dc4e85c0bc9ad0d9e40905d3ae6d45974825be371889c5703fdbc5d21450422f062e4b201792e812016696c015d218129)
(k 7 16 0x12d4e0f91737a74e6378b9051f9759a2eb34566d0bb996e7366c09088ab508a42b140db89c3f3d0057532b9570140ad47ad32cd270062b66a6a942f3398e6422f0652029bc4ab2012187e26b0bb7d420868a018553de936b925828620113e690885218ff356a23214822180aeae55caa2d4963f708b95429b9833b)))))
(br 133
(br 99
(br 158
(k 5 8 0x592483f12d9e87fd37ba5c764fb488581c4b8581c765b17)
(br 162
(k 6 13 0x1549a292396ca62d0985f9268081fa9b9d0ce493e808995c4d234c8822e560249b2ee913e5a60f819242c2d02d1c4e026de025662138ab2e3f238c4920337)
(k 8 18 0x5ba3c8e570915934591bc9a312ca086a571882c7c0c17529643e6f16415b68ff3c9aba03373799ca6ba8d428ec42aeaac7c82018d69a2d9500cfead058ac03c59ce74a2a9f8988f1091f43e573504caa0fa8fd22ef0fea07d87d0aba4a84cb41338a446aef41bd104412e82406071583dcca29bbce2972381c840fa144aba077d51234a15d1f9542480f7b42ab1f07f6d70aaf0cae8228554a15d7d171bc12211a948084d1a8b282232b104460e0c2ce355d2889155019d83e289585e6070d949b8c20387c0d7a2b0b1ac5a6100c2c01b7934ac33f4acc20e350119)))
(br 115
(k 7 12 0x13a34108bde541c0f31b804d45281ce80bdd1ba74960a521060a030cad47c054b3b1681f7d07c4a0383084056a4b171f496a110a367f3b03f10503ec7c40c894c7f1f2f805041ffc0536df2045f204849a03952d417063eba2d4ba974ea1c960f932d429d5aa9496fa5f171329400a08ec4c8700a04d43b9d00f15f1765)
(br 139
(k 7 14 0xbee0983dc720ce0f3952a84e260b01c18058fa945621953784caa8a295ddde0204c050607d4067715b38841410924ae3e529420b33c1c84ae0223cc0b22478b6da6166133cdc6b3ba948e11d34319b370dd141e60313647529b80c3eb061040446722e81)
(br 143
(k 7 15 0x4c19e36a15d03ea17b82899da44fa134154a2699d74ca2e05c4dda651c8d3171d9a6fa0a69934ac2c1b447862674b6b6d36de3505adcee5204c9a679b188e46a2e7d031041f292a9941489904aa18829943e1c818b8571c93a74b2a53b45038b15b8f644254e8987caa082266e0b15adcb2ba090058af0c124d1cae9144c19faef378f59f0c0ea1553b19)
(br 163
(k 0 0 0x0)
(br 103
(k 8 16 0xad2695821cf0c53414328ac8e4d5d0bad3db0ff4bf2ed374b8c3ea12ea6828586e4d3082c62189c8264b3f9dc826711acf6d058fe19763723a44734a06208acb625d38141be376d1fc329d5c6a7d0307f055597c7ca7249752e26170e0705fe24b3a9c820ba1b050193e48e411fa698e468947e67050fd4225492a80b670fd575563e0fb39f556bb1bf6743f87f0c9425a10aceca120b3c56ba27e4fd4a2633ce223924ce1367b681c141609ae90808831320862149348256aa1884799896402a1251b82d243e268847d0fb2d0e11c1e687b307d4213b4d9886703ec76626e0a539040bdd4a56b7208982f11f1b81a285b5d539245b539e89703cc4c2c0107b5)
(k 5 11 0x3d1b9156a0b03f4062b04a9c5f983e8d0322ad456fe568acba973f)))))))
(br 121
(br 99
(k 7 15 0x6e9cd75865504808491f0247a17f8acda020bc7b0e1c169750a02535aa6d848a11e9a516d2b8d54e170f86f12ec3eaa0be41ff3789542617c30c20a293b6e827243e590fc40f5056d924aa5d85124135b46a3f15d2184e8404b70481c2885c146adb2a92404af729b0b2a52b4525)
(br 81
(k 6 11 0x9910edf4d8fac45c2180a6572814d929361307c1f24976341f2558a845dc4aa13558ac9a02b94da64de8161)
(br 87
(k 8 19 0x229cd4253255ab7496830aa967f0f80504710ff4139599625b2c144d2b58859244a07fa0fa82b6c93720d88eb76d0c20f131118dc07e46e4d23e1959c40e0d4a30d42469d8286d1e85e7924a1f70763fd7f3992a94c57625c1f63e41031f8a1254901124479f489c1f9882d3603fc0fd2752b8a29965981fabe491dda8b8028605c2d20aa84a92029b2f9d20537056022752a29ba07b5d10a7251f82d4ae503dc8b4066104e565b871170512cad62160e2166d18e18163e35038309c07989cdee2a54599)
(k 8 21 0x5d1743e522b4503ae4c2b541adc1f010580c81418ff20fe9a8961b2eb846592fb5661b50ad47d5403ed3607ca849446955360fb1aa8506ba9212f24360789ce75447e16aba6a4543438ec249ac4e3f8313cd6aa51744a1fd3bb63f495df09364dae91a7f115063747358fcacb907e84abb0d61d36570ae0cc2069a258daba3f23492b1238dc0b0bde0c8a01039847e063e2e15a847aa511f602c9d756e2c46237309c40c4e2b1f8bc181c86b999))))
(br 115
(br 99
(k 8 14 0xf129388022e8fa141ee651be942e63847710380a489b590481621048089c2ea50984e3101836a10584c850d925427602018061d36da0489c6d058ac0e4d0125c15863400425424887d42760e29b221f2907b81229238089f68722a6d6a7642174be5307b8455f4e94b993aa16546a141426d13283fe5339a8407aa84a6731f490b928525a96a120e21fd27d9fc2d25364384927db2c62169b212343ee1935)
(br 93
(k 7 12 0x487d9a148ec8641012cc4fb873459a3edb03808830e451ac8a376fa50be2e419b04b740e0bb502c1241010b2a54db889d14767215a9c23e890ca482175e8ec845a92d234ecd0974e5f668ba1476921689c2fa89d722613972522d50924d41a8189d7a412f80652cd1783)
(br 87
(k 7 14 0x7f700882ba1043ebae516b9922876f8af52aa754e031b509743f6e4acd06e0a395aae52ec25c9732e2b154160cec2e0963e2b64aeae47607d06cd3b07d777c1542e53015c914946e0bc182942010b8a6852523d0296e25f49)
(k 8 18 0x588c2e627028c40f3529143ee5ffa6c6a810d4640fb9b536357307b8254d094aa3eb96e816375a8ad9a4e0b81ea32018dc0a458139c18dd5ff82eb70fb82c350bb9a0484a402a0c327301f27341ae954943c83dc05210660d2c210297a4a831f3b15ee455cad416531a82e8ed2adab90581c056a17404966a450dd6a3536ae60c9f20032e8aca6da02b52522802b51eb88dc00c7d7217068e1b8145603059146a6d07c770736135747683cd01d7230ac99a833b8149))))
(br 109
(br 161
(k 7 11 0x26ae89a0ace1596c1f2685914679b4dc16b707d41405ee4d11b686d7732ba42c231583ee953798e181898411bfc030283f2d9bb7b38fecb86a1186ce2eaa086944e650664465553682c7caa4b0d80fb65170720bc47c0c8a37059573c4fb0ccb8ac4c5083cc1f552884140c8ac721661b9bd)
(k 7 18 0x12b84c2a121a943e13048848a6f0266125509043e322a65728091321a544fb2a83e47899542045647130a9540442da4b0e1087f50a90c7a218e627b6550b974b60227da6c10a16442673810922105158e4490d8549a4304c1f05779747267db0270a676507c5c053602e7301a76587c0c9409c093415ba4043205cd2591a01c046e23051cc2905848b7a09ada0a4599))
(k 0 0 0x0))))))))
(br 105
(br 139
(k 8 20 0xd7932a8ec17263b2dc2816a67324aec4a571680c0adb0b41213374b6255dc287f709a98e8b625658b81209858dc3f248365b074fc4c1b0941d3b2485f25ca5a09cde5d12ce884260921c0b381205388bf513e46e4d048fd6ca6494e817c9ddb64d0b128ee42759a5265305234dead5485f26529848753aa206d06d9024862710b665c3f3372b80fe9285f2376c87e60f030a0223006b64d026b60195abc623a011dc120e8ac4ca285070b9c65a820de5c05c2e0c3a9d51118123b88cae214d8256e3a9741c08728321f3558d9b96cae0bae28503e63b31568624f06192688c2c7a07991f)
(br 143
(k 8 15 0xab93548d93a3a2ad454d761f07e6169762b031023a7349a99542e1f77410645b1f954363102f58150e8143f51b03a883f3058c42e820396c765d058f9b842ce90c642a652881b028c813bb2d8394a4ed71cc521b2999552a3224984c6ccee30be4188385f24abbc900a1917b84c1f628d48b87e9c3b8aa031d02c7d443788cce715d52aef5c03548bc18a206e4e4d3b9183ee4d9bc4eb305aca0c0b039ac62af579108c07812b89c760b1f05755548d90c26bb177d)
(br 167
(k 7 17 0xb826537181dba14c0524091084884c43fa6901864a602364eaa43291850129a0cfa1261554943e9583e6ba4284d049b01f604c94669c55411729ca70b954c42ae58394c7d4414c2f95109862dd01974af241b12ca84abba72da0c831f29105ba5b218bf320b94b7222a44a037d33864825b172d)
(k 8 18 0x85209743f3a950d9482f3131183f52d0521f2a88e7406cb1b9354c95a904abcabd61f86c5acb690aa2b01b2e7401018bc5a6f63b2ea194e2e40840d38568392408e4260b1dceebc1537964e2128303946e442a25934e94ae9549ce6174ef021580cba0b03f7c9a70111812d381abcaaf632490aa17c5cc06724917d70635e030057506552085c0b1580baf0740c3f4e5d17412d39043e06020941cd61fb82d340ba08a4027b0fa141d0f84d75ae6e0522f704dc4743e1232a27d))))
(br 161
(br 117
(k 7 14 0x9a04162917d024e09c272138804ac16371283e5ca078b2d2a7f0a4139093452721f91b9c51c5b148b5229503c11662d490528109936443496c4d96de56379be885f90c56e270a42e8e56370b49a530b0b437470351)
(br 183
(k 6 11 0x4eb326989688e0f31b8e704d2eb3284e09c4cecca21990aede050ad4e05271c9249317d7)
(br 177
(k 8 16 0x4f753bbd4a39175bc9a1756d4e4e09344d12709664496bb04140ff13af4bd6717052671b1c9d9a2275eb49049e211f60fdc7f82eb2880807ce98beab5412696851053791d32a513d39899ee1b0fdc4f155a95b271130180fb0481fe2733a4705d648eb84fc8b5aea5310181fc9a46e7113d9ab4eed71962e2d09995aea3b29bbd00cba2913fc031cf5b5ca332160281fe27f91cd70b6094e6207e3821ffe64745d6989e20beb4e1fb82ffd3311cb44ef5e8e48ead9b1704817d729b04d20ba88b4a129f64de75b5d0a5d3931272b)
(k 8 18 0x6e690dd1a1313a88284c51c6edd512be8851149b82407ae0ad4e4e0340a6e641702d024e149242e509247d4440b5ef406476911c4e9b058243141f52b558251c932748e08a716a14825d6e82a940640977a5baa54718b0566092b1744e1b370363e818ba56dd55a944e09470b510b48220b29242533acc9285c1bd00a77378e4043105939475c6585d3627528ba0aa2d7691371))))
(br 133
(br 177
(k 7 11 0x1440b0329abcaf0157b2e57a9c7e65d8fd7a5e8f89cc45b03370ac05975e904af2bc5ea3f32fa87c7e851289d7a41314d08156bbf646e4aa14822d6bbd03101d78957a6f51470df6290ec26a20a022cc6e2bbd1187f70509)
(br 183
(k 6 13 0x98bc3b5d32530f886d707e697ad1e80c0e9d90c2b3229924e50202b49b8470f9644e054cd3905340f84ecc7a1bd04b4241b9bc0a26822d99249a50e092383609157d)
(k 8 15 0x4f7a67288a4ae14eba645114b5c29238487237505aea21700a2ed74ca04161967104be0fb5d442e69a5014be490de642e52208b30f82d047aa269248a4249b50a143edd511483f299048282df44dc41286e14030e20b038480d442e3e0a66f433881607136b85d45049d2543a328d2185cae1350d1a6f3885d04b4430e856470574a6f0fa683e850d9b80f3379c424645900c9f5ca437a941b1487d962f79d2185c5487d44079964b4126f872b84df4590f8ecaa05a081f50a14361f9aa4274a0bdc8e6b09e2abc1631379915)))
(br 119
(br 117
(k 7 11 0x1fb9f84caf1f854d25b85134061905f97f398b8cb0326a156c2a870580d5afe00cecb6268149a72f8de00c84264e8100c254d1ba9c6492523f85f1056423d0c8dca4febe15ca5240781d1)
(br 183
(k 5 9 0x272603b7c9ace490b82594a95b2090c211384c322a17028371349a7)
(br 177
(k 8 14 0x2d5e49028ac37cc80c5b1880cac0e0537af059fc061f9b7c0e658295924ad82c0e6e21574fe314d4104a841becc4691f8c4312709c1f71954452394d96c5cac2085d3615c5c94fe22709e20fc6b4d9991c8fcc02927647e620fa209cdeb7b313c406811c85e85ae896b40b6b02dfc044396c5cb2070044e125082456774389ebc7680e62715159828b66709855240b3b89cb281578dc120103a7)
(k 7 11 0x14b6c370582534090ec7e0fc9c809a77f4c9445109ef2252de24d42de5f388a76f2f824e2e63486e09d18549aa40a009bd269c82a237a4c67592bcc9761b8247f01428be402d2aa43fe912ecbe7f42c9948a8af11485d2d976822b3f0d9759c0532a70026f1c8ca449252e22480a5124892054a8a4043fea11513))))
(br 189
(br 70
(k 7 14 0xb351568ba5cf6086641d2ee09480f8750b0ef6212e8ca3d293f9687d0a16aee082dc134de83e15814a4ba2d51011565b66dd298b4ba2b07c5aa152b284d44ce148645c159287ca41c468d108c46ecb7bd10525a1f00f52909a89a4240086c12a1018dc3fd1ea851c4e3117348252d0fb75444c291f87c17510dc63a2f65d7d)
(br 113
(k 0 0 0x0)
(br 84
(br 121
(k 7 18 0x11a1d0d9ccd107a8e03598c40a2704899488ed11887368a6c7a9d47598c40aa1133380a462e5d0b49a510b44da2532489d4582172ea85361f0ee172ace9ea380f5091888c5f885ca12d0515)
(k 8 16 0x7ff24a47a1f48a6455420ca1c87ff247a0255efa45425a68805421f5d1fc52a344cce15328f69c21329487c5f049d2e84eb281ee298e814541bc68409151ea481d7732a945e9ca10c45c2a3d559550a5d29e88622b06ff3f8c534010389c8454810d85d3aca3d2929c0913c4725d07cd6a6207018fa884e775995e323102b290f8c47a9107fccf820f8c4070e05c2a3d2b018c8088c27059871391c5c3a1514e0a04150f8cd382f15085c510a81faa149124a4a2a10b8b4fecb40a384f72111958c5471189f22717cc0ff0f9e82b2131d17b))
(k 7 16 0x689fc0a7704a9c524c9bc07b9489cced11425d2d4c82926491e8742454650ea944e3948a1c1f1713c101eea7248150e9a6f10aa4051e848a816ad44e071d05a0a9c2e2629c242eca42904fe530d9754a08454825d01124aa5d17d12143603816dd91266a44e4248b285ca544bea2276e87542c1049247e9105975de597d244a2a90995442870c416a88fc2e429dd17b))))
(k 8 18 0x2704a2294c94e016295d2a6550825828e37ac8250e052b982291896c12a107b802133995d4276990baf4531fa515001475980c3e0a11d97cc14e6025f04934c544010381fa4d15824ee03c11743e53408b4577a26cc9080acada50ff83f97704e0a0437fcca1e9c8c07d429943b7945944e910be886f5d8c9644e07f88462812b80c378af040319014388c012c87714a494c15e481e08669c02652bb490fa95965b0ba394a4607f83e07c92525bc157d17b)))))))))
(br 139
(k 0 0 0x0)
(br 117
(br 159
(br 146
(br 180
(br 134
(k 8 19 0x3481f70723ea7238b4055e5f0ea131cdb9d5d23ea7168097d5e23b30e41f52717184dad30ef347ba984444a81109b64ea2f3748f8ba9cd208e4a330f0b968098f0c08e024b551c89d66591737e282c806472189d5e665f256f8b8dd033f2598c3a9992ce3a7157d0261ffd2a67334284239338f97c5c03e4deb2272a80cfcd21f8752f0401ffd36308804061fc57cea6d3301ea133709b4542edf004b2c52d51)
(k 8 19 0x3788441cadc9c7109f29f2d329b6e602210887b146508b1744c60620207e81e06113318a067131968225ea25b9d46998984ee27111f71c756384e3ea2af0225e1d28b44422761b58a964138b8eaaf15238da313a81fec513adc369d4621e277d0b8fac31503007e83ea6537c0878c48eb76885cd115592300ed8a9c9c3f2008745aaa3588d621ac9d6e061e12c27a225e1a9c55a42fd86fb0e83f2d73f0e262c53311d6d4e0259479c80b872b61c99954943e025f478983e094cd4e6c80a3dd1eea231f41e5f0e8be8e3f629a4de96b10c4b24711c4e7a02eb72703cc3c62726c965d43a9983a965f1fbe818739840c96663b51c1))
(br 160
(k 5 10 0x408042330805625a15258a26111b0472171947598c4151398246c5214d)
(br 158
(k 6 11 0x31c62b1609296246d33a9c45e179894f47cd25b06d1648de410ba89cfac3870bd7ed27add2d)
(br 166
(k 8 15 0x34c9e2ab4f9ac6b37ab089e5c32712789e4274b982976290996c56787eaeb4e5302130b145d032e199f3d0f28e0ed1c3ffe91283e7ce5b17e3ab1cc49469929ac3ff084673ec39ad2e0ae09ed3877dbb3d8a6287653337540928378928cd034eda0e47f9cd21bd026b6d08ad818af50a9ac5e1ffcd67a0f9a0405d821535e798b64d281e72d9f8b734a540d4255f489415eab77713a3c2e3ea38c528bbba48e2113cb9b6d64389da40db4c206bab4a8943e333c89c3cab13f24a1f17973a43e999b47db728818332f98276ed947ba9c61c0f219e5423f693d2d)
(br 174
(br 140
(k 6 16 0x3d19f7e15619aca217609a42d1f87c7e7b76228b68736e23272c876c128e287e2511872c7c3054d22717628ed825131)
(br 184
(k 6 17 0x234ec7c113f5fd896e612c8e50613b6d9ed6c5186eac7231d50639c125054d2271183e68307d4dec517db9dcb217885e831f75164d6c5348d7827a3bafc5e7211a7)
(k 8 18 0x289aed2c535a1c69c10b10fb8ec9d02c30ffd8a19bf162ee35e1ca6ea39409fc48707d4ee2f9821751a71502a62fdd4d6c50c969bd42f34afc0651ee1f93585cb4cfd20b4658ac208f10fb9bc2ff27076216284382c911c9a8317a5928c52529dfb0c2387f24ae93303d86c16faf8831bc4683256297cd6dd45fbba5b6694b9bd4efa2123bbdd2b14b9a5d58a03ea2e6730e09acc521c95d3867a0ecea03dfd1a431accf0c6489c8e590f7d8703d2387e19640f2f89c5e5cd25a09cb43bbac383fb79178ec2ac15136c7d08c4e470f970461e212d89da47651816d)))
(k 8 17 0x2ca0d353e6911afc27888e17c1d89f9660899b643ee18df4ab6e210fca717c330dc5af0e1906762bf953f91c3a333e86f7198c43e65925096331f5fd38a847308cc4e1f7116c82ec5592d6589a3f7268fe233774791cc262ac98c7c0f5981e5a0f99fcb88707a3d4e30a5a5cb47ed20cc68b154f6e3307ccde4a61596ce09e96c4facb05864bb248368a59829f5f13e236cc2ada687d0e884513e96d8d870e36cf58a8310cb8c687692d6d))))))
(br 160
(br 116
(k 8 16 0x1c908d43207d55a3147086150ccb847170e85516330ce088c4b0a8faee1ac359e021926bca041cd7369a48f11e5962bcb68da25770d0dec518929dc467212e1edad781268181c82c3223716b8b9a516bf072265e033b40702154508e0701268644603a317d67bc8785c8c3789e40d0326c38650f6298da51a4384d25019a43c8d079a59705b435902ca1e6319c5c46877119e3117cc94468a09a4635915de19030f0b9788f235829540f78181c2671332d)
(br 163
(k 0 0 0x0)
(br 121
(k 7 16 0x10a63970e8f20782e5d82389b48c0266c70bc1ac50382d442e3b0af764ac5441ac16d03eec14383404cc531786f10e91d02da960602c0e96c14d0872ec1305362c870692d0227cc81b10541eb40217a69f80cde516da23a6878013ca551a030f1f97c3b33c12882bec0c72351b51c624d11c8cb21e00f5189640c3d444b17872d1644605d1c260b11855c403d345)
(k 7 16 0x7019cc0f125c5c761fccc3a8b084fea94e83f21d3fc10edd30e0718a551e693c819159e1fb88a26b3d1e612513ea952ab2902d235d90681fe07479b457ce7ba40cb40fce382292aec1c07cf8b03fb06b1d02063040cb4ccc1458cd5621c8e1d8b304ccb42a5690c1f507e50e8f7486807027e1e1d26f790fd17826922a5c1c9ac785))))
(br 174
(br 161
(k 8 21 0x342f1ca280896e194e163997348721ce19376d8e6b3081fecf1c8de60d378727f1891cea6d30e19185c3a847db069d49a1327f4d6ac3a8c26a5b9ebb0d45da47505ea2f06786bf756d5d8e65c764514e16531c94e1f368e41a46378341647457d0f13472c50ec0ff230b8ced24508eb83531aa87f507c7e0799a4c403fc8c02212d6291f6c11b140ebeb3cc68e216d00f1b707dc42636298ba8cfd907e0f2ab16dcc4e4616286e0831770c7149a0021e532d0fa2807dcb43d8a03ccc2c5e17970dfa1f109ba2a8f94d8a663bc151)
(br 121
(br 102
(k 4 11 0x5cb8c52a23629145c3a558ab044d5f)
(br 162
(k 3 3 0xec7ddcb2232f)
(br 108
(k 7 15 0x18cab68786a3b99ea764875dc4fb6316d01ea4d189a8de2bedcdb62a4752a0f5b71b6da391a9186f1e8dea470eb68da2331590f094968d17871ca8d0f03e4961f2f98407b681fa6103eca65f33c1)
(br 109
(k 6 17 0x314eec7044c5089ef78040c5641eea1d6191e2ef63ac462ee10cc49a724a3b8e43403edcc6ee170e2041a393f8b149a4619a57047f0f44c6d0d40986250bcccc0a83c264a96d9c9)
(k 8 18 0x25034ee4fd12e1edd043790eedb142c1a255309404cc0b0773091f6d8a1603c1f64a0e9d5b20e2a3e3a834533b92896790f999961d12d76a90e84de41de30771f8b8cb22307daec7c3e9c0c5fc1a1e134690c1560822c51c9de1c1f3238570c1c9dc630ea9731b48eefc1253355aec0711e3361c3b04952d8e0deea746d484a1187957522a03c954e2ddddd259118e58a0fb971343f554e08f866430681d2ae512a5d82be2e05a9c07cd52bb09998ea0da721d888107d385e6dd5d944e62042f55492b7576665f05cb85f7069650239232f)))))
(br 116
(br 171
(k 5 8 0x7978e48e6703dce9390f2721cdfa27d978bfb396d9a87207b9d85e350aa5c8a3281)
(br 191
(k 7 14 0xce078bdae671c82f338796c5c3ea6936afc621e3b2da74c62f349385a199e834658a1796e631c9ac39db21cc6d24e06b2f03ccde7a0d03a5c3eed719076fe691c8cf141f6348219edf8cb0f359784666d74b8cb4cdac553)
(k 8 16 0x3505e3fb21bdb60facbc78ec54860f439bc32676b3d23982974e8bd521a8ec1f50f39234a63b0bca654a343f940f98e45f920790d0e66672d0e41cb15141c670201de45a078d70460bc8b5a427870d06969939d4234b91cd2165b1704c3a15198428e69c10540f700f137887f42fb855fc2db1239d80fabc8959209da4ce07b884b25a23884b27a3783ee1dac91c3eea08cd4760fa8b4de0fb83f94e9bc9cb21a1e1d846272387b5e05b460b686457996437b9663d8a1643c172e7a03dba53c960aec31250f96c96ea394d)))
(br 166
(br 96
(k 8 16 0xc533864733296c321e65aa85e169d866e9168ca88512f108a23a2aa38458610a745cee16311ddb6da1a82ea2c7e71547f10e8387bb2c36b1506ab63f074543517ea5b752389c5a03fce45c1d77a892a175b9442615399dc38678d0b61ec5338e91c8f6cbbc4775950a21307d94c5a678217b9c03db823cf968a0781760d5b95b4660333f85e6e575138d67ada2e4a07f62e2d0883aec335397)
(br 91
(k 8 16 0x25c03d43a7fc901c1acfcb479285f61be52e1d2891cfe3a432d6972f02a4a473b792284b8e0b09d0e0e5b207d4761d3ee1381ce38738de432d612832d68a19f8f048f63a39d28d1a9ac0ff01ff6e75bf749e82ca603ee1f96dba4813276dd23ff6d972d0d6470ec381d82e7102073f8bc48ec1358cb6b03d43fd4091c0e32f217ec3a8d35b04b4810889cea3d455b0fe1ae50a27fbf72b079c2f52987f61a9ad82195b4087329b95e472b7749c87f396673786b9c3d5b85c39cfde3585dde17ae0a5d03c60d60b18e19cc4e6714c761c2710e083a391a9bccf2e5a665583a5b8b6e60fcaaea4630ec116c548a813f)
(k 6 10 0x194861f8b5928a0c8758e2d40b48165b39359bdaf86270aa13393b0ec38a62d2d865df820445c53bf205825abb97)))
(k 8 15 0xda2f27289cc2f6d9aadc3d1923934723a853333fe19dcd66191cfe0f717964541345c6a6f07f8d60f72386db682ddc8ee7068d4638607f2624d239cc3836f0c6a272d658611a91c4e5a66da1911a5a15658cc7e0e16e2f03984bee472d1f85cb8b175138c4724703dd146d1b61e6a1ca884e323b06fb4d0c89dac760f2f03dc8e3f91f0cb22a1341fe390e5b66a4736cbb471a8e42b861a9347247510e4ee1c07f4be6e74505f923a040f71384e47329870db475138394d7619971f)))))
(br 90
(br 161
(k 6 11 0xbf91698aedc10b4d0b5d47e2691b9c1a01e62f0b118aac513868bfb03cc45141367c5ae762a2966c1629445e5bb90d309fe7e5b13ba84514c21a0fd314a2b53e8340f9896e225b456f)
(br 121
(k 7 16 0x2360838c13074eac33259d49a2f0e5e95218cd6e2ac13d1683d0f4beb4594d16918330f2150d82153f0b1281e05b0c0e3f150f61c342d03f3507d4ee873d6e9840e5916869341fa1b43c21978fcfe2a8d43b793e1ba0b1bfa6e61e2f0ac290cfc5a1d45)
(br 151
(k 8 14 0x58944d6793142a51356786b155b84cce22c10a2c2b1188fceeb36302e96b35fb0431334f83f4422cb6a041e11599e81fa350b62ac1118fd34c113c446ea0ff0da5b3d00ff9ab4b043e792d0466b30adafc5a432887a23190883da863690cb243a5146844f20d4545a692c88cf42c88cf5627e628316b1eb49e4428fd5a59691e83f4c523070d0b747598441e6d907d49f3103851629a44e0e110d15a0e7fad389dc7a1a27269ac62230637e1f38a380f7116f1623889c35d4d64d6c88c420ff45)
(k 7 14 0x14407bb0c5401fe0bb73591cb2b53d26c387f2e4091ca29773834620b450f49aa2210c87fd2f03dd8630e14667e5915168164d37c380e19299b4f26567a056a186ca4ff1c49a7a3f0b974089d5a139ca5cd64727c1ee7a0d1c4e72703cc2c4731450f007192f1141ee6798e42297a8a05865c851ed09cf58659150199e935d442350b8717e32e1e85d15020ff1f))))
(br 172
(k 0 0 0x0)
(br 83
(k 8 21 0x72684e3923acc2731738351409d021eb32f33cb8550ec313460839f9ce9745305020716b79368fc4ca8d29cb87b825a955d8cc23f4b5027f8611495927f4a86a4756a7cfc66e603fcd608b4c7e3913bc81b44fdc90bd5ba4a5b2e5e1e5425a06fb03ec5f717ef6c4f307e5025acb429e595a6d21e2ff50ec121dcd8a60e18075de1a865c771511465a05761e63970a978f832e0aed846107a8ac307ad01fe3ae099861076b0c20ec50cb065d9c043580845720d06276ef2388d160cb501d6b2e3f18a1c2041fe07b83472473d18a285586329636a45a68fc26a14c5ce8b060fd)
(k 7 14 0x1a9d4ad4f8fa0f3c691d59d35b417d833616ba5704ea870873ed27a0896c2375044ea0f9e79e46088c8b62994f32eda2c8643e617d3a7d34d3726090c325143964f28f3b84402304d472232c9f422873d0d3454e4a1f9804d29f01ee07f93a4a9f58b16dc3fdd9b643eb17513944025e11f44d6731c84e471100dfb9cf45f8b4b7a2771e845061acf45)))))))
(br 162
(br 151
(br 125
(br 96
(k 6 10 0xbbaa74f40e812882d81dd704a2248bb890c81088dc3212a4822810cb3846950c9e4743c5109ca2793183)
(br 110
(k 6 11 0x4c830d089066e4d50b656e39907c2ea13398781aa2112bb28621120c352407e5c25b0e9340d250f3f)
(br 102
(k 7 12 0x94b615bf8ce735b2157fbf6227c8c4310fec1c46c289ee56a692ba83c87b982e43a52482d8653657aebf571135c47038dd06270748c3e0403d06df5ab10d20e5708876acf2408440f8d119a4861d370d)
(k 8 16 0x1e835581e85364a928690f12a0d7c5cf207fb428dd2ad2110f03c0d7f04632655f15c3a4a13433c86b1e48cca21928443d26fc9b588ad3ea11280f470099ce61b91c4cf411c7b5617cb24954185f607a81e8d2189b849b0b6203efb627713f87afc86d741e581f31580ff3d05fe27b10ad3485134192ba90603ce61d3d47118d2218461f7ea1072bb5cd7378107a5f91938c6078b5c1cd75f9622783752b8681ebb5d41f5732dce2431ed2843099e91d36920d03faae37115b))))
(br 97
(br 119
(k 6 12 0x751b81cae21128348622776284a42072ba0cfc251f93b2a6fa0c230a1fcc0bd41f72a8573035fc1fcc440e371094ad9427f5f8521525a7)
(k 8 16 0xdf299fc562d4394cb576852d87c87328a70487171cc263e84cc61f3d32a8454a22156c3a1f14f0e2923e090e2e51b721928222305f9194848e23252b01fa8b0700ff2b3b82b210ff51cc4110d01f639928f47e912a596851f8761c250a90e1f96513ea46e22ec811fe9a51c2b42ff06ba91c7fa2b23034448703d40fb3488c1ff6e1e1280e21510ce7913288842a0fb10e128fcca1f70c47adb1fea3813069b91c8c4ab2888232d0a9bc2251210f15eea9169e4527f1084a870e898df10844fc4a866304cfe25155bbf00d1b8a5b61f2207c84c211525a29311b80fd0d1952226de170dce2b70bb058c2d158342b375183))
(br 90
(br 96
(k 4 8 0x52430e9685c2a01ee470f0e95cf46e07)
(br 112
(k 7 15 0x108fc41f88859422861319686a91504cfe75329e411ba9c2fe6590d1da475188dcd907210625ab56585e0d0a1e6db143a1a7f158447a429fd94a213430512b0384c435a5b66214ac2b9583ea51113188c4295bab6447288750a0e08944dc646ba14ac8e3707eab42d8ba87e633aad0a1a023cb6954a143e045a256148e261d5b)
(br 108
(k 6 15 0x170e88e7504add1fc8944f17507d6b40fd1bccac1a071887907b8220ff1388c27ab4db878210f6084ca6310344a317f094ea4d6ca7c0e2118c6875c43ce984c3a6f05d444d31056ea310d83)
(k 8 16 0xd2e613043ae433f87a0c320dc0f5a2fa807f9f4ac0e57418dea455934ac0e3731909228d3185cfe10878994873150fcc26294f835d41f50391ce62311cdfd3691b884ce1e03e15022143d6a5242868749440ba8de7917d5226b3708817aa68a45f5489e55c26a14ac6e32cf87e643ae06521269e644de231b84cac138accaea6f1b86c1ad84fd6d5817a8df652433856e8d1483e14ac0dfeae110446e17a8578475038a53553ae0f35c62432a128294092c290cd28e1d1bee10d7f01e52753f834c617833f))))
(br 76
(k 8 14 0x18dc44e04c945a51bf750888e23068e6232bdb8250bc56285751191efcf4428316c3e194c6d22116c8ccf7e0f96e0cdc3a95c4207c92aac42884fae22a430f21e07c822215101f56790e8a95a656e884a20c83c46d32543bf21542216fd362f93040f290e90c861d5687e4521339c299c945588c3d8243399ff2ca943a0c1fd89c4483570d5b13e619329ccb6a12fc4e9d1b64e8e6c9085fd7507d49f010f1a5067f06a37044fc69944a1d5109556bf432d2b)
(k 8 17 0x7d634e63a88c423a07d9cc3c3aef3395d6c1d0452219714a80f9c1074421e52042522305e23a8d0c99c3cfc19fea787714a8521e07c8b9a49d0de239ada9c3c547912a9d0a860aa1d4a850541f20cb3b14d216cd30ec537a048643ae08d8a14a3c6441187b5c6e0d2bb7c190a2312acd0229064b6cb01f929d703c4670f0a95dbc150b83c3ea29c94150899c0fb07f63f0e9fc5a254f99c46320f3d01f61707844472a877e084758a173f90c2d084a42a17bf51)))))
(br 119
(br 116
(br 97
(k 6 11 0x65cb5b069a60d044262ab31bc282369c38aea9408883e8432a84e45e433fbc084d52b33d0a5a656431c9fdcc41a2207889a111184c1a818708c22871525)
(k 8 17 0x7f708d07820441e435b178a40f02c515fa268d3284f53a8789d130883e04e60b6295c32b6398441e850c84d70c2aa486a1ab314ae2141928b8af103257855b2f07f57c103ed0e194a8441092aa45c1e2b460ec52f2204ae3d0c81f6a9ab1b2ab17c8040e3d1062fabbc41139130343dbf921e5945f96b61965f56f0bf25e8332c812f0aafde407c80f90c89e6525b0646f72f05e1109ad94a15088cb0507579211a1c0211a9bb0ec29178544f92003922a17178655376bf250302e2f99dc9aadbb0bc2e1585708862f0a8a4324a1fd41929a1af))
(br 101
(k 8 16 0xc509d360b0c8f40f0b866ac0d0593f4441381c335a9a3715f62c534160b888dc64271b2132b058c84d3798641e0bc26792b810b888dc211944f51109b040f137c1af83d06e48de111c87fa652bc91080a0c6e062187f25b32b8e506c16281e292b6af0221fdc067f12a1464ac078fe3f889beeb47fd01e306855f00f11bb6c9a036f0bc9c335e218e582078a49f803eecc42832b85c7292650180081c0637a91becac644eafbf)
(br 161
(k 7 12 0xfc8b8bc4f34081db79548c06afa8c9c491d88839e15886f552f9243427984492912509c2e140682f04392a804167527194ab021e7e0edbcb30f15d02221089b21171bcec264f7e0981ea1148aa4de3b24839810bb04dc9a460b0df622098461340d18e49c11248e402036f0f5b)
(br 166
(k 7 12 0x1964a1ff443250f0ede412a19242f0a15044191b8453fa3d2ed427f6eabc4b5a0becea251fb8e7018940ede7940881a3019ac843c2b05e2164085e20b0bec43ce0bec6ff0aa48644efe215792c29f8b37304484d25181d241cc1917c8fcc52d5a042273cba30940e920b855b)
(br 171
(k 8 14 0x9521e0546211ca49462e190a90efd420869255b351837d9093872a31912486df0195604fe44de593f90d6ea919605666b0df6197311f67238a6c463791e243b31ca4ad870a3c604e61903c9fa733383d76aaa10bea4bb499502a923b7f0a1270c8b83d0249a303fe0d1fdc4f53982c0f0e5cc17c8baf8ec570a9cc26813f826730a92a4825219c45c3239ab84c9239866068d6c57c9e4265b128421083fd763749066a4aa0dc7b021096d5c1719a3bf85)
(k 7 14 0x15a55ca73176e8672ad5813c0a185c2a0a8c9957cdf8505432f37ea147990c5f142b8576c118bb42a9382c34497510a32554ab981197dc8492730cc09f8e603604d617d41a0b3ab48e40fcc65cd7c40909ce8c190e72c0c9d099ccde6b495b))))))
(br 127
(br 161
(k 8 18 0xfe8c1fd18acd2170f6293e2248fc49170fc446968187e5fa3913182d1323c52207f4c0b394df087e60fcaa84c6aa0fcca3125474e530fdb8dc3f117ce53168faa88f32cdce3906935d46e1e4607e64603cf9ca63713fc2308c7facf2d93fd24be172a928fa7ea5119c8dcac3e03cc390b158dc0cc61faac2e0dc3d3a0baa8172aa147c9a8b17c525d413ed8a3e6929a2c629ba6c162b1280d6c4e8d1c291fc03fec426295b04a312b03fcb427f9caf872aa1f3180b0dc16951f1704a26b60add4167e03d6d16551f86d19382a8968c063e5f15855154ac061e1f2d51)
(br 140
(k 7 13 0xb207e6ee597f158751602cfcb62388d7d6207f87417a37511c3f3118fc9c512ec9c0c163e0e949b852eab3749dc9b56ad0ce17f8527f1019592855569fdbc51a3037abae58a40e063e02dfc05bf8ac3a52ab5180cfc57b643f5a47018acb4cb579262c040f9243ac957c597c529515807fa8e230f55458063e292d7d)
(br 203
(k 8 14 0x24838f4b60fd03fc2fe40f1072db794c160ab3c168d03fcac5313965520c5921483107ca4726940c1e948b5160d53026ad778b8742a65a32eca629074e639439894c1fd5d87fcb229774925016a92b0f84f5349cc17463643e17f9896ca60b084165977490ef792d2d87c0c3e9dca0181d5a6f158378c9956607fb98758b1a1d23d07678c44206748eea531298f5bc0ce4892152a49a534e5b0c4521d3f2b250031f839d463462b348e249872c80ba32980c84a3039c4b23d6f0f01)
(br 189
(k 8 21 0x378db4767885b35e0b0fcac6207fe0759958c4af873188c8e59038645c3a8b14855dc15168a694030f43eea51858c413abcb28e07f80631872b4ea0332acc4e474a33ebcb29b3a82c621f4d0f09d66a503d221d0a81feef1b4ee507e6d92680c776db14c4033d00d6c6f139b23952b151c1c0cbb89cb247598584701a34324a0c949a42a32894fea1189695203659fd6c3999c520f0e9280c627e56022c9bc4e05c063e0d8728887328ca7207d5667ae618994de910197d3a261d566b62d9a594635613fc7e3d01868de0fa9486f24c599544a51c9187803fc2c0e3e0315f29b8155905aaa152318d5e4e0587e6a10dc9a3f11a94e4c68e03c3f30ff4a5bc6f8d7d)
(k 7 14 0xb88c1a391bd640ff09c84ea0a81842751f0a64ad954b742a054de2307ea381542d7b643e8b1cac9d4a30b01d295abc1ab10ff40e036d87211d38465a8745d2847129685c2a8b0b48c260f304f30ea148646131ff8be3e1fd4593aa2c3e13fc2a1345955dd67b61f97d164a92a94472a3438f43f26f01)))))
(br 155
(br 121
(k 6 10 0xad0684447068f4b42a221f7722c923f2fa195e53a56a43e2e17caa52b7f08a79fa90b5e43e460ec7c2f82e23550f0f9243a5a2480fa9b7abc3a49438be7)
(br 116
(k 8 16 0x6e94cb53ea91754a542a2124b7c97243f504d2e0e9a5baede12bc560d2da101ee1d769cc921fa82bc30a138ecd2157922c7c492852ab35289c423b0c81ee2e00c5d762b1394c0fb4b86454590b2923903dc440e939248403a537864211d9a40f354accb203810b2b340a49a442a50074a4e461f6e06ea534c085b52abc3f0231772bd522c845243f661687c2249230f0e746af16aec3e4890a1e9b5095f66518c89c424a2e2a44e07c8b95e324915710923b6fa54df8528e2c4c3b24908920b8572d5fc20a85c15af0becb6328554d475617dc191579bf)
(br 166
(k 8 19 0x124a2aa1d488723207b8ded2154d21d2d01ee753f2d88e3e205c5240b23bfa2cd2018ea844a5a5180d6cdd0ea8c0607b9f806a34b8fbb83d4134df66910ff552921d03dc4f2a1e02c652a3b24844a22a03e0f11583c2b510fa81583fdd45537578e48f020e76cc64e6900656391b82da6320891ce2238dd5ade0d21e1d2d5596cad5f66260fc3adb429a43f207b864169f07f0249018eca22a43c765bce5593e192543cbea13bf0fa18a3549552ae607b9a44b8952aa12d2d8fce14d67125460b5f96e1471027e738e5a5c0c71a31f17)
(k 8 16 0xa146acc472887407ce1902a13db2481fe054fc844323acdbca30aaa3ab249e84281559f8260d4091a7c4135280d560d0e41f3b231081d4aba434af019a52a26752707d44159956d5e551db845f57994fd161f24c0f38393101abd66490210798994a46470eacc9c9f2ca88655b50a2c7e1f5ac0b8878258504cb73b9532a5b8983fc3c863f85fd5b988de6d69526a5d62162d83f45b8e52e3e37031c57e1ed2d1801f388c4a3e925499c972ab2614921fb3108b84f9a4854498b4f89a0b1880cb42e01a8c86b31f510230990c6e920f8dc0c3c1ba487221a4c2886fcec12410b9bbca80c3c3712f161e85338980f95f9940fd2a9240686238111))))
(br 115
(br 163
(k 6 13 0x9a72563b8580cb43c2a2f03a5a15458bc0f7428085c2b1e8feeed218061705e792b11bf1be2ca41f881c3f98440d463eaf08623eca42e85bf37)
(br 171
(k 8 17 0x1ba131ba95da632983416178aa596d885dca4ca1ffc5c861540faa6d66392f0aa3455430f2a467d8c41a4a2a9256af252170860b90d542fa951924943995a98dc432485f9c172199492373186c2df816252b1883416130352ea6399944a0d4904c0c3989eaa19d548ee3441ca83ea490080d18e983ea011cbbaa83107b8a6924d10a18785c09f3738e40fb0f7755098269207c85df4b44e8a90c02811dc5a650990d54068c4fe262d49058cb47160be7cd3e71287ff5894d4a58ab4ee275a8b47256cf81ee7a27ddd6643311c50631376f0584a558941e2a657690c7279a30831790cbe61659168941eb4c2d63ce37031f)
(k 7 14 0x2e01dc462738940448a4c19f403d5555e0b249490e2cf2042ee1323cc9ab32b205bc0b1301c1878550f7d2845c865a098ca631e9f46e9227cdd4c155f21817d8a85e8c41858dc16e160237151de5818f8f209cf48b650187854a7ca5cdc200e42ee24d990c3c39d59680a6c8b2493a521783bf)))
(br 163
(br 95
(k 7 13 0x1eea810df25f57d28b4262910a532b0fc54e221697c3e2e0af255351d38523e2d2f8bf351d3a7d162d018ecf40f71117888c17348bd8a0309accde0fcb61e230a8ec1eea12b16c167a22afd30bfb2b2a8dea3019e8aea51f89fb5a80c01a3699e88abc01cbdbe690e878a4266e29a8d5e23a7bf)
(k 8 17 0x14e955f4e0fccdda65a852851f9582c6ea11102c8e575f93407db985f2bf4695aaf25a72be2d0aa11f87cbe52d913b4cac3e0f818d257a32a8fcbebf03ea47377515d7e2f2a88b2a9783fe5707da8c45dc14abc9401d3df8446e0b01f61e158dc160ee4b4e5b032fabcaa1d2f1300f72b888dc9a46528545e2db7c170a5487e2d8fd421f4603168080612eaa856f80c3efd426737578be6301afd5e37290b2070ab88bc5a08a354a2f12abc5a062bc0f17083e14060a92a868e9c1b97a858a0df2da606971f17))
(br 125
(k 7 16 0x3e522134695463952f01a2b3baffcd307f9954b0627d2fa69b210bce4e25fb9ce225554884c2acb0096c5b850969c3742a6c732f8dd6f2a971f2f07c779ea54bce74a03f2130f4287ce6725387d243ea12906b62139c628d419ce2a971f05e4b4ebf57)
(br 174
(k 6 11 0x5b738ad06659595554684cfe830f149f42f5d80db717f4ca3d2516d38a73103f4dc311e832f3a0f2e542fe8f4e32e371f)
(k 8 19 0x2f0bc7f3611852ae720ae990c4709a7c5abf41995caa11ceae0fa89ca4178fc50cbf6fb9dca39879ce5203e5226317c1cab6c270ac218be7c5a621e732b9062f2185a865c03e407c8bc26b70a2a07a5c2ae71f5f2dc62370688cbd7e4d3880f9b75087d5ce65b18547203e47aa121807f8f49c2a733ee980a9fc28a4867d9b0fa271b82c0b508fcfee9f102c8ce272561b8aee141df8bb5592b0a5e672b9fd067e3934d665a0fd03d2e151cb9c7d54734890d426307d5764a0d1e8de9c163f9f942e52d0158bd22292583a70597c47e96a847e7f72a4029d588a50a2f53ca85e3e128fd4ebf1549)))))))))
(br 151
(br 146
(k 8 16 0x10b9cda612b8692bb2cfa168b8557f62738cc33a75f9a41330a74d25a7a268be26921d962619a6cdea21547b68fdd4118a47a09c4ff9bd31696c032a69108c53aad9c45bad9185cd2263a8528d3b89dc47a47a8445b25b0b9c128b92ccc546ea44ca3a4926ac51e0fcd854962d5107166073681eab621c5ca23e07d440fc4740f1328fa88842f3e1f9b74b64b3304efc0c9d4962ab33f37)
(br 125
(k 6 11 0x2d9e4790d09affd5a794d9bb3cea13b05221928a2c2e0e3056c2e51459d4029a6086e1d04d8225334aa88254eca8b8f84a25834d22e1d3f)
(k 8 17 0x5b30495354e0894496671483944227530add0e05e24a62831f0cc3a293f3498287349683133b5838082607089074e2925944dc094b47e79b11b74c7a1a0fc5761fa8a231ca279251503e6351ad06b74d1c40f9b09e8083d9b371f3482a4b149f851250fccd25a0d04410ac4f4d2c219e4a2a2341adcd29a258524b150fc449f51419b8966941a6c7eea2d0a4d212d8e267a3f0d5f07f851493a82904d47049b1b9d58a19118a982144eaa125738aa48f8346386a11531328982570f24a95496e8096847ea14fa25258aadd0633149f89f3bd44a313d0dac23108a695d623f59852c90fc1fe75f8a84c668326a7ca26e2d0aeb71199c4e7a3f0d5f6f)))
(br 127
(br 161
(k 7 12 0x4d446aa12c2c464e738666e61471ba4b2f8591c0594a44ea0db13f066769d3088c9c1355af03fc210fa891cb408d1c4a51a304ff7727dc0f51185c1fe0a53a71470fc9c30938e54f9e1f91946bd341b7140fe2885dd45d2368516d754703)
(br 116
(k 7 13 0x661a192d1b88ee5015a8340e2923928156f03fcd466923487f50ca1c2a331f15d6a330699c968c19119ac720a88cb2190641a1579071a465199e6444d1a89a1f9470c96d788e190f43f9a51b8341799d41ba6439dcd24711e8e6f2da35d48716e6cd21ada10e5b1f3d1c8345a4d37b8821629e8642507cc9aea0d3503)
(br 121
(k 7 16 0x1964b0fe53a3d32fbd547e2bc388c2a3a446e73d50aa8547c769506896290e549128f43eaa025a149f97dbc79066492c87e44aa485c6625554896a2c2a2c4cc6a23269fd7814ccc8e7ff658fcc4a0b4021302f0eda664d18a664d3584c8fce23b88d447613d0cc7e2d1547d761ca6ba85a3f0d03)
(br 166
(k 8 14 0x4a5b1f8cb27f8662d5134bbb9c7c5a4d4aa5c670e910a91c2bad8dfe57338ce924a1b98a7a4d4ba983f326f387ab63e3987c76672745567348255529490f54cb433f49d55a351e8ddba5b3f6f1ca5b4a8922a058d4f2752d967cf96971f1fd18661985c26aa91cb2525a038e24e81c6e52e1cf2c9fd78b604c7a6d6f109681085c26312572b745a6623ad94851a32a8a4148b84aa23b3a8b4cc35971f0cc3e293f03)
(k 7 15 0x6f2d8644e471f8b5ce0a8642cea3092c8ec90f5b5ce060c835192d39cfebc0702d2cda179835be13458064b1eadb9d3a19885ce7e4388c6125a6d1e972b91d36a66d738ef3ce74d1fb78a21543b9c35474907eaa472d8650e51738cc49108ad18873d01d448e19031f37)))))
(br 115
(br 155
(k 7 13 0xb52c9357c023a82e652a85ad546b317e6298640d460b010b2a30199934dc7c752c99496175a962130b819d406593325aacca172d0589e80c5a557304c74cc7c9b9a210ee310306807d9680c2e1f337d)
(br 108
(k 5 10 0x6696622c50e6a159be8e61d1f3516b9a322a839948ec50e86734632e17)
(br 96
(k 8 13 0x8e0e54632c5774180b5881f2d3ea34e874d42500c5e9f23c184fc9340c16a3598880397a0c473433419340e035193a6f249543aa33520c6a8e6f2a1d839b580706592f1d8259514954ca66a3110bcd637191bebe4ea9864161d0623d03cd81a8cd5e4290c9f40feca6734951864d41a80d7d420ee69bd461aa8d4ccce6351494c1f90caf81ea9d05e70a1d2f01fd110bf29d535a82292a32515)
(k 8 14 0x2c94736192d5e417e3a74552e1dc6a192f3c85ca4443b4dcf2de0b7d3b4193b85cda6e1dc2e29190b5ae68840dee352f0aa8c250a9542f5175f45a686e152682a371bcc15492589346220dc44f20ccbe6f5e12a49486e3509f3059ad7be801336f8a53a3ba942f9b07f6ea375f1c89c6581ea294bf72a292c9997c2e4d47cd458388e830c85c179ba9dd8a193e8842c1a3f9489f90c8049472888758a0cb15dc4200816c57772864d54ccc12ef222010c8dc2e5207cdbe17cdbf08e1915098326e3b4b03))))
(br 155
(k 8 17 0xb75fa35ce7557139f49a19134e7572dcbe4d73be8764e268dc64e2ee1d8648ca7335d81f2df63b2c0591a07ce33998df34738188c6e0b490cc062d25af81f908d1857338dc479a12aa822bea300d26541540ce75f731550aa112a489c0f7007b9292d765f0311a85f4547c66b6b843109ee024a0941637cd0bfc0203e2a255da34d20f33b81f3a6afc492684f82cf49a6d349395f346e422e50a6cb60b46afc661ffd7cd2a52385fb3b818a5168054e1f268973546690e575cd058346e17c52e5533a547d26cc550b9cebfb33b01f707d9544a2150a14be03fece69cd5182e672a88cec9c3a82c0fcddc0c9a7a371913)
(br 163
(k 7 16 0x12e68b402290997c018ff3452a7690f96a01118dd4e0380e07ba5c444b8041c165207f30f84c04b61d3d09f512a367476171a88d38333d309b81875a7008468c37aafc529d1dc46a6298cc96bf0ed38fc1480d84ee5542b58974613538a43a5e164f452e150998fc2c172687a756137cd07e52e1539e58e03af15)
(br 99
(k 7 15 0x269fcb26512a8402a75f84aa75fa4a34332847a2a9786e778d538cc7c3293c4b64a275fe68015724a868c4b129fc9abb0bcc625917d864711f2a5238ccc39b37b827dedcaec31ff8dd347324ac8f8012f39924ae5ba732818fc0ef1c7e01538665f5d8fc4b6e06a17d)
(br 87
(k 0 0 0x0)
(br 71
(k 8 27 0x2ccea3b3681c1a62179b9d96e95bad54259851693e588b4fe3550ad49aae372a8f8054e29488be29b1fce7016382c1aa7148b427c9fc1ab7328dee590bc731f9f1063f960ff4909eabf30a84e65985a95063b07dc4e2f8813c4b6ea3799ce67985ef1ecf13ec462733d849a0e08cc23365d89342d6aae29dd58edf2d81799965e8d328f8c22f250705afc9a839b05726a879d36611f2d8cc7ebf3700e688f32142f419343f2bb2aa851adf1f07cfc1f5294e1f7789c625e17c1834968c751e89f603eb6e07776983ee830eccdcf612389c624d069b5d25917d067f328a576351f85f2f46b7c4a35418fac49b3658ba4b24d3703)
(k 5 14 0x16c1c0f12f2c928fcfa4b508b4521180d5a312cadd34be1f)))))))))))
(br 121
(br 99
(br 133
(k 8 15 0xd8ccfe77914967a1e9841a610fe89c360727e9d6acd90388a264604f240e4a099f848fe4b12c590482c6c267f19d28498e83dcfe3309a74941b02c12fe333f24c666f2291d782525caa4c3e3f126672987f41f771fa4ca90fa3c39a41ee270988dfc2893f41207d877a50ff4096e8bdcce1fd14d2649bb934da298fdd41ee24724c26d0fe40e4e3a8fc4c7407e49e4fe1f4983f907b8fc269d3303037885f2c904a742c022fb5783a9d49818020d4e9282550c986c6f13f5d)
(br 105
(k 6 10 0x1281f2a26cd5692aa71c3e932599a012a52279a705ce6dd95258d93a17c894a6930fae8f20104b0c02ce532747d867305498169d6e9cd86262533)
(br 98
(k 8 16 0x53753b8451e47058c4f21285f75e12b0b34088c66202530c20158b183a475e308d47f23a94c2af17d83f23f8c26d05008c58c2f3c23d9b62c13a87c0ac60eb0d42ad017343e460e07f2a909868040e0096734f5d43f907d5266f1ab0c0fa8d5869337f7986cfd01ea6761c38dac304918ee234999cc23bbbc46da0bcd520f9984c4010940fd07e4868792307050316d3c9659c5320965263a1f10e2303d592db860f730c49ba88f86113c9dc796ece8c43e61b101eab7308d43a462614db4f2c700f99d3c9864a9309d9c07040ca9012710198abc1a3d038080aafcd3f)
(br 84
(k 8 16 0x13004f21ff0499c3f1047032294f25c6cd3241e260f900e0a3503fe0503f4cead04e4b371c5382a44916db68d403920747b1cc20630d2ac904a85b734070080caba700f24c264aae56bc09451b02fb83ca617ce483e400917247ec71f881222d095e0d17c8fe5574649840fd7251e616d1e8fc260677b047e1a3261dde79af23c026164992da3d09e6bf83f926a84023d0391406c31229303e52a07a87b0ca6a1049149c3681835866ee4974e3535083dc27994c0fb03e52a3f17ed4e7f131d)
(br 91
(k 8 18 0x29b752c020f217d87f522010048b4392d21f0ce1fd03fb22a12295e912441fd378163e5922818c2468e38cf2e16e87f43e1701103c93cb35c3234e361d48d1e08d9f5ecd9114cf41a2703dc8e0107c9e4d273498697782b6c937788c9c0f729b68d4263371d840dfca12ac0529d09cc2e4f309f91ed0d485086c8a1f89393cd53232a004ce4507a02451be78ca79203ecb13088c7a16916683491608f4048a93a15d00f537fc9e6712440f53bd28013f9e5564503d724c90d99f343e5d0feedb5333557424e0634a0d03d788e6d30914b206a107b8e8910fc5c20b1b174e66703dd523a953f)
(k 6 10 0x284ba53649452649a84123a012583ea11f8a61f9e44ccda17f02644cf31faa765de75950b5954ed0ae85d03ee84e6911d35))))))
(br 127
(br 75
(k 7 13 0x22af804308687c0271649348aba0b589c552450f31b6dca6dd947834d431c797c1cad208ece26f2281d64592281c1a460fc4da3520bbc354d0681c02c35e0da62670f1d84c1a2983c00ba9047a796d11f20fe8340f335950416ddb1646b0e06a3c069cc2060041a455d0589ff118358a610383)
(br 155
(k 6 16 0x2b40a8fa55987fa3937b6d5a3f54878ec2fd499d1a0489ab27530c3e062fdd1c3c032e91da476da0fc7a5f2ea541ea3b332bc8d0307fadb00db63d04ad6a43cd26a45)
(k 8 16 0xce34a0cba354e8d25fb47a83fa34ca9060a098b89da50b88c17031f8ff22504a545d07b8ff63fc80da44a1bedde8313cc1f2083231285c064f3051f8992033c87e03dd2e87f49305c9e72a0f5003a700f53538c19cedc120fc42338c1828a15a9a8bf66f49cad480f901a5092a75b4e20a09e6794b3f87f552ce1e00c8a3f3f8985c0a1f89e609c9e606093881403028fd9c6181826a43c3f23f80706635087c4a07c8bea1170030fc83fbca1f12c9817a9e4fcdb031ea946d23046622fb9140617498241f2950f0d4160118c0147b95a07ed89348a23af364c206f5753cb6935061f705f261931b49a0f6f2287c0c3fb8e53f0780c7a6d69091347)))
(br 115
(br 155
(k 5 8 0xdb272e878cc2e0bc6c98942e051983c4a3a0f2f814671b521b)
(br 113
(k 7 12 0x75a0542414983f14b11f63a0bd40357824746f13fb8c0f918c061d41a5898162f8bb22abe5758d8ab018fc47f92940dc65f47509c4a5388d43fa6f0028e0799c4597f8191024b53f81f2cd17de4423cf9e92c9d20c3fa0626050f)
(k 8 16 0x1e44a0ff98d6a9d0e8db0f0bacd420b85bae4472c89e40f51797c6602c3fa37ed08660f688758b1a468cc4c8d0b894f2c930a3d0211030d4175eb35aa842fcd9103cbfb31a4ccddd0cd92eb1d12898dd88170fa4ea46f578be938d03ffb74035f1aeb1ffc880902858041b4a549980e9cc4fac0289a4d3a172ca64e71a09998661f2f86cbc0c2f4984f9898dfa591d6341031af04816941c9cc3a62992c8340e4725102127a1be044e8d099042e04c4aa11d5f0f859af038246c0bd60942e796ec683f21f00c0293468943eba01974f2255a8d9782e80a1d6799291cc5b20b17c361d239742f05038345)))
(br 103
(k 8 15 0x7a0d522f2385e63338288e0f70755e473189c72e3ace45d608a451a5f2f0bc4aef0f15f28e0bdc444e1d03006db9aafb10df2eb0e85f10e898260a5a83dc8c023600e365f0f81822912380623835d00ca70f91c461f511c1c1a0a004620b714a80c23ab52a1e5f05f5d7a28e600c224739d48be2366704f1aeb4b2348a072340c7c2f5f0ea085f72f87cba1d318538bee0f90df2da1e3550bae4423c94761d0302cbe238d48b235e5d07b8ba00fac9d9acea92a4591523a065d0d4b2afcd0f8bc42c806bc3f5b1a15206a507c360fdd342d5e0d228bc41146dc61fa9078ec1f67a70587)
(br 87
(br 151
(k 4 9 0xf9a49c881fe335f0d238042245)
(br 91
(k 8 19 0x4fa454e8b508fc4a07a81f2df0cc0f947f806f22bcc7ac1f8cc3ec73c8185f705baebd6acd1b0ce48bf8d45e23f59fe4c6a835ab343e368b0fe8cd527594aad66ee94b26498beead66ad40f5b72b5068e0f93780f912c9391134a6cda14f93cc6a2585f75ac8a7cbc27d91d061b5ad4ca918043f8255e16050695e5b8155e16578681c814723076126f66804f407c81a0105eea7c83cd1dc89b66d419921b4e9cc0f9498bef220474b6e2707e5061fd3381b4916014446911a38d34e2fcc9bdc40248c7e916d80cc4910b831e5424887e3407da443e3669eb45)
(k 7 19 0x2687c0c164b5094c7a0d1f841b794cbe273f818e4c2090c20617a94d1e4c0a0113d43e4b3c814a65f4aa043ad93f91c6103e472476c8ff40cc30dee1647912bcfd04c302e445b818f4620b56a39182fb50806163b11f63b50a2c16224745)))
(br 151
(k 0 0 0x0)
(br 91
(br 105
(k 7 16 0x3fa0682a040e164d66abcee0701a9cb20540ca902f237e856934670112ae8eb119383fa058b3ce4a28bb2655855806659aa77087f43ece7929c02b325a0c0163aeb355322228059a590bee4581251b)
(br 81
(k 8 21 0x2be1c6f01f627dac836220f7118460580c4fb18c389e28f4888bb26f03938620b0681cd2030349a773791828367700846063ceeef679e43661859346207f5926f2f8181db23900844eb18606a104a961d324c834f24612e9cfed2070502cea031fc9ee3fbab4270280c0ed2931a5d6b35a9fc6c3a0f70b26f033aa847207588342201812ac2fb07eb62016687a07f95e0fe837ac72916dab4b30f1ada1bd14d207e49199669bc9c45088e60457dc68d2b33784415c40509c0acd378046cb1931e81ee0749d02056961)
(br 69
(k 7 15 0x9949bac955b80fc8740d5e955a83dc6d5ba55d7029949d88d8063f4887dc16355a95bb63f1004066f08a47ad6e05ad43a9557816911ead4d4a56da383dca501b249a0b0e047ace2991bd665f0681fe0f51dc52a0f72554e990680d4a0a08c0a28127793ec713141a1cde0581f0d02b523)
(br 75
(k 8 18 0x4686c2287e564a86d402612687f3455d0387a110380fd25453756e846c40e1a46a2af82ceb4c914460890e23271cc3f11f91cd21b07ba348a83db0ee3fd1b64787119149c0db6916044525c693cc87228b2450883dc1fd1181f5271160499c3a5031624f352915de71132cf31196e61378043f7a521c466fdb08dc48a4e17dc239a47e1bdb03069648a351a48ae20f711c0e711a8048b023bedcb29922bae36bc30ab4366f23ed88ee2832c4588d9a76c3fd388060447d87e2598dcd)
(k 8 19 0x279b0d0eb31a81c72111fe44a6f11b6ce2038711a64ee832281f2695b8dfa3b0ba7aaf019bc4ff03812832322b7fc3b8595e0203f40cc239229bc234a17c400f2542dd568fc43a3f871bc02611a80da48bb61bd14d2e24e114463f10770fa82506460ba1fd03871a5068a4f31f89a01806dad22330916946f348ccfe23710503e06b11e81d86753981f2010fe463d0080c2799fc123ad24508c083a2bc723f10e839030882c3b4a0740d5fb6b51ac380a590c6bc06356901514e20f7)))))
(k 6 15 0x450460f51d114bc9c960b2f9781ea07128f45f1228fc3622a92380fe9c5860b2cacd3a3647096ba3e3f2f8230185acc0e0100d14b203f44a8e3aa191))))))))
(br 127
(br 161
(k 8 15 0x114964703e69d8e0d5880d2a4aae84b03f4e60d67552f88a0d36914020d058794cc63f5d09f3313084e63458965d18e78589f32ea28288e2730c3cce121046c26352e8ceaa0273c6d98984df304f78624db7068780f31aa38ea1f9748249aaf791d8c0da434c88e44b23828246349aa87cba76017aaf83d49f62fe2a44a5078841403fd8cd67162a45540511424c61a9549a0909a1f2210804c563048981b484b03499159e055a9043e5d3b51)
(br 151
(k 6 14 0x2d554660fc81b862103c981ee048859d8ea70421291652f8b207f4a6557318c0273650df24209510ba97239e8ce07e9644241318397c9acf004070d2f92607fa28780e5918cba025fe769)
(br 116
(br 175
(k 5 10 0x1c1a0306c24840f393789a1183c270d9457b283dc25b280ff81995223d0f69)
(br 98
(k 6 12 0x31008a8585e2498ec0f70728828123945f672a353a7fd4a94c154e9e4a6e507e43f3ebc09188f4043f9439d69447b28ec8472439b41ee23e941a0f6703)
(k 8 19 0x2a650ffa541ee6242b103a3c16231ca341a593a8f425aa53a5349a35945369030e4460fab7b0c13cda51a0a1e5aabc131b07e5521bfd26a96199c5ca25313a9307cb0c050bb394c5426a3ebc17cc853a53009bcce8f0381b28652a516160d09008159332a74ce6905836bc4b67b6c6734c888c4a0d05023ceb499cc96554c385423b499d9e021a47f6530ab3c4e47479081878b333c04a20ab50680e591cd7ac47a00d35e4b959c040f7031642635b4238ca0f701a4ae5211182a47a83f287671c2e508f74fe0fc8343da6bc4381e2ace212884b0f06b4828f4468791a07b388455ca510463d0f690971)))
(br 106
(k 7 10 0x4c3e5f0daa4e235078098d19955940d8ca678d1943ebc35030ed5e05186663533818082615055946a476184e38961308ab6ab3282f8a68040e3612610c9648a075f25f38969570a7403cc1f2279a1d9c2617f20297910f69)
(k 8 20 0x14439a8b0d8e049752eca1709ea769511a1f8807cae88f5e2e5500f9394f2330298552e61f893ecaa9151936d8060bedca5339a84942139d487fb72ae8e62a578244aa92aa8b295edd47058c4c26b1bc0a619104aad2eb5a52a83f228574f20707e4aa7a1d51c27268247a8f970fea933c81e603cbc884c0c032af7453972eb2b4878331298caa2a17068f4048aa536491494730fc47a090f14d925533158b018294abba9d710f694a8ec25069551e328f21a12048c414c94685caa094a8b6175483f255c56780f6b2ab481f380a25d3ade7a059bc0aaf4d616701)))))
(br 115
(br 146
(br 180
(k 8 17 0x11028041a8242f71d1c81fe0b978186ac600802e71a9858a060531b4a340c02110becc6174981fe05235c611078040ff284668d1b49b2a44db18c3ee07f8a9226781805d2329d25f03598043c2f50298da45f328f29103f78c36018f7a401b53197b598a63488079047f70b81f71b52131dd8c079c88e8018d03d41eca2ccd4ca38e444b133287b484b5380282650284806912444cca1e5f2e39c72a16e93fcc236b6c61e91b5d47773e2819c55e0eba23ab323fcd22f63b1)
(br 160
(k 5 8 0x1ab1c7841630281f66ab613b1781ea05048c69162864d48e9ab1)
(br 140
(k 6 11 0x2e8b11b3c8191d03fcb26515011a82506cf5f89da4013c82634938040bb6348bc64b21e0f8d0890c7943a586d7e7f024f6ac131f03)
(br 192
(k 8 19 0x333b82ed6138bf19138d43e591d1511f21798ea4f8c6f336b245ea75581ebf2e3b89c26a703cc0f6d98bb2631385e6a3ad2164bc4ec519ba4776d791a54a0936c2e6a59870cc19725fc23e78d662f330d4c6972e1cd1fe164cd563a2a0c61f71d03fe1c65054ca3a970758a71813189c26a769755090e6925c5ee285a4728f1563a69973ced85e1cb64d6e26d14ac6396177126fe1f508bc5c0459054d71a11054d2c231844b21f2f0655321d7c5f28fbfb5)
(k 7 18 0x4158a1c3f925807faccd306352cc1477c19640a15037565f1bd6973c498e89e66940854df620a9a40a17aacd8d0eea79066ba1ff8083ee3a07f9a41f51a85e607a9bc5e93529dd061566c91cc63a87750fb8de6357312207abbe0c4edb0a8021d8d01ea15331d4bd0e7621c3aea23c08d46b0e93878d64084d1a3587d40fcec8d4745f24db2690987fa6b47abc8328e9a51ea6b870903)))))
(br 151
(k 7 13 0x66c4222106f35b13124c653484a441c0717f2eb2113d032a66531a9ec64c0731b48a62a0bea15318381fe821a4d07f669418c68346cb86c4a3bcf41a9720a98d20ea5c667aba0214c820169108823a024de46b2b9820a941f54707e87a655291c247442e24883ea6f74847095283ff5d318345)
(br 116
(br 167
(k 7 13 0x1f58264c2fba5911b49a7426535493207e43f547c82426661f1ba3f10fd41f90f2f08a014787834c9a52180a84d0edf10b68781801ee8d85f2a92f31b48c91dc687fa337787cd62f26ba42c0c468bc2e1303310bd1acf4987d56174583)
(br 160
(k 8 16 0x8e0719a344e81048b207068ffc357584c8a060ef596db140d9eda45059058bed942ff06b885e944fd50824369303b68d65923835c46b069a84304a283fb1b09f59dc333b21042d687018d48a720f2930dc6b88cc0beb1a83c8f388096d0d92817d63507a69d62504ccc0c0f048ee096b0701cb2090980cf20382db23171451d08a33db46a1d06c880e456533c039e725be530eb68187817d86c3a17c836440643eb31b482613a07c8ae4a3c94f2528bee17da459213330783b9672526e1559e467228d1b2f)
(br 174
(k 8 17 0x130d8e872422cc381de289c04f2870ec3b0ec3f64c642164799749c68a66671b7c7f70f1d01fd2183f2c929bc84e0213c3b7c421d696d0d33a0fc44d26530d2ee4f30763633468e41b19e491b5253790ee0f07d94c741b3b8e42e4213e6254bf4b3c04bc097783c22872683ea0b81f60fa929a4e340d13239dc74de0f8ccee1d4986693132f2445e1d00ff412985f64b54898359643fadb2383fe910fc96908f10f098242e771d90f583e0fb8c45e0d268db67b69343dba1e9342ff1910fb20ccb88466ef0d84844d4468792c66179a44520894a6ca099e43b211b0b8d62546a58cc450dc983)
(k 7 15 0x35a4332f4191a3311f6a5348a906696f8992613079785ff6c8f48a2500875420d05e7b6aca5a807654c82f15ab3d5c2073dc55283e4725581f910eae352633078ca594b84c954a3a55995a4794697d486c2586dca2fb4189f90a8bc946615a590b29a687a1b038c515b2ca094a68146b284a2a2fabc909))))
(br 96
(k 8 17 0x4e9fd526372a0cca552588b3ff28755607116abe5194bdce122c794658b25c1c9855198187f558cc0c2c019983914968206f91d2a8bd060e8eccc0c836322bc83383096ca3b31c39d683452a874632a874668203e43a4b151337c251e6126bbcee179844ec3c99b9d563a0e978c6244cd562fb0500fe8ccf29d03098e815540bc0c757ceb0c63f14c90c0f9e55d1b01f239aa88402a2bf8cc3b328d876f22e9cc363b15a1)
(br 106
(br 165
(k 7 13 0x381984fea5029220eb6999c57e690745f706c3ad230d29ccbddca53b818d282cab32186bcdf5a0e86d5b2e072f4d1a8feb50041ade17d842f9deec27731369d21a0637c364d30b6cda030b0583)
(br 174
(br 161
(k 6 10 0x1e3305cab1a62cc99e991c97db7b2351c908be550794e359431008cc091cf48ef325e628e43681f2e96119e78aa0ff130a56509e287261e90d)
(k 8 17 0x194d2130d83a5ce6a51c82615298e826932cc39e49721bf0ec52b284d520fa8e9e40d214cc6817d83f2e6c54c8ca0d62a647442690981fac4083884e3238d85f643899980f323426531d3c885d64b999797e25999fc5517d9841d64a5c468ed585f62a0843ada09b8ccc338d91097690bbac679e0fa91e61758cc64a5079a55697592f770348e074b80e77189bc2f9a5d1e1ebf0844fb7494cbd9eda09c8e3b1cdbdb41a3103f58e92f98ee1a470bfc0dc9884df1e39679985e6f1c9a808163b049231e47843321e1665cbc47b68c7ac6a058d584729a0e594c2eb0cc337900a5cc2eb2f11))
(k 8 19 0xf28d3991ebd6a7f2997c5f107fd0611009140f6492c2f8e9542e27ac6a4ea422805541e089357c1646a645e5503a1e8d1640e5eee3300807f475321e0a7923a552f07736ef8e81f22f8d03f53fbb89fa663ffaf9102817854662fb09488662f46aa4b20955934c20a0cd629917d91eb118bb98a6285cda420523a64329b5e39c1412af188640929e7808093105a28de452c814369433152b522a9634366919e48e3a925c020b26472c502e0f8c961fd003520f8d04605540b5308355c90236a0b1b408110393ec9aa94087f50f52c6af9ce0f23a64453086c468d8e94d32121fcca60201c3659cf238044f933af65)))
(br 91
(br 161
(k 7 13 0x1b639c3fa5e8d03e42da43699028bcd62fb0ed2876132a932132e97b9c1a2a8e9284506a35740d5f4c82c23cc8b254b809d4c20ffc9a160b22085b410baa7f475c881ea489097f3c2f9903fd7e4cc684503e4ffd6db34898188b46a28d206332842601b48cd1aa61fcd2e9319a357c0d0580c028d5565)
(br 166
(br 105
(k 7 10 0x3ec055ab8dcaf217d87f46fb5504a0ca66453eb5c95d09407ca4dac2501cb806a503e4c2939926407c9289ea9772819349cf24c2bb223603e522a94e94c42690d392530db8d22b5791c206af71a4d5253ab1d)
(k 8 15 0x4c8cbcadb0d80f554a440535a47ac0feb2955cc52aa4d6999313fe01c39152eca725fa347632ad56aca1307c9cc7607152189ea79175263b13d46c1d5a2738825ce0b29a7cba035fa29095a9701a122390812d6530282ff029864431ab4bd28a52984942531aa1cc2ba553d39db63503fe01e7b6350cb3e45ac07cf251c2ff86e3c3bb689c6a0fc81e5c0caf2a9caa6070368595a4b527dd7ea53aa3502212955e53084e64a1384e423519818a932295a6bc273b8846a0722551d))
(k 6 14 0x9b2c686fad02271d8140f921d295472229e4be8701ea766513d486420a80d56791ce1fe8e4628a0307e2a9738c40e97795501406551b2f)))
(k 6 14 0x1a45e276935b14261fb8492d66b500a85ba451e4125d488145d0e995346507f4262f2585ef21784d9ed2062e80d142c19995420fed88de03693c8ca6f450d)))))))
(br 113
(br 137
(k 7 14 0x1a835034323867b29e4ff5e030f2282f43062b723b6c0c3cc6ee1a81a453240fb4b94e4425d7b28f5b49a752992c6db781c9c0d178c8d502061e03291c90986d861e2b4e5d00e6a13d437d8541cfea72e869346545d1)
(br 133
(br 99
(k 6 12 0x1a0c724a67a1277909c51e09309de09309e59c1b4b5e5d3253a3b1bcd6216183fa8f6384c3c0c5d3f)
(k 8 17 0x2ea8446532f92c030e8d504488d8f40601a5a869c5311c2c1a8f25829bc4567836bc8c7a33c1fd0288426e506d78764417db8c03ef7c1ff4887f7924b0e818c21bdcfe614b8294c3a33ebc4e092e83694a128574a6913d156532ffa5c0edb6b1091c6b23c080e4f92cf4789171bf81f1c27b84f2e5d1303012f80209a5c076c9644207fc2607eeda07240c07fd2207cb384c0300eea5c960a17ec8abe820597412049198e6f1beac0c1b061e048155e1b274fd2201c0c9a0d40c7e4e5494dbc0a01956031d872388a0d80c8a0803010e92ea65f0f005417283ed529112e064b905ba17ca980fc9fe6a78c911ba743))
(br 116
(k 5 9 0xe4880e680e0a1e07aac3615350ca4c979a0543)
(br 151
(k 6 10 0x391c621901f7ad3591c1cd4323db507ecd073a91c625d010126f3bba9fc02311fc07d69acd4f46b070d)
(k 8 23 0x102caa533e47a59e0fc81caa7572afccf749941247a87f46fd0d41215678343a26c5238db020604d927a1b062e7c9678185f2ba17baa46d9dd520b6d0ffc62bf068240e0a631f8049dcbf7e2f4302c0a6da0526063f8687b9d040de6a7a63755f827e4d4ea7a1b02808d6096db144ee909d8b7e379a97e774799412912a90c5f749b144e351021307ab15263a05e21e078998a232d8f4e77f2e6b6d031dc1d0f5b6650f6290c2607ce0d42605178a81f713854caa109ab4e2b705ed68109994d46b5087404011b412016b050f07cd03ff529d4c40a4d7388b31f3c142c09174139e023a8680a47098bf63ac40fd77119d41247cf0383)))))
(br 146
(k 0 0 0x0)
(br 133
(br 116
(br 103
(k 7 11 0x1c8f11a0c2c2ff068679288cc41a8a5488fd0bcc4ae3e52081f50790e4525208d7244fa9046a96061ae95de1fa8af107b81f21d2c82c6c060424b921d50a287816352c86a59038710c1b4983dc0a1d47af)
(k 8 25 0x5324ccc3e1b0e824bf26513cc3f10fd5522fa8dfa6702c6c4107c81fe1340e365303e45fb09d79bd3a770483f22bfc0ad957a4c3f507e4827937807ee4b5e0b1391a946c3fac30f87402abcee970bed62cf2572a4c3f161e03c0c0f5354abc48878646c26860452a0f70e80fb17a0d1a3383fe07c9bd3ad919c0f94ec68ca451799c3a0fb0303e1b2f10b6c1b43b386703ec0f7910bec371a0a087278a6ab47950874ce8acf1fd80c651799c3a0fb06e36bc3c0501f207d95e5ec30f02f92f6289cc85ec3433b))
(br 122
(k 8 20 0x230d80406ab40501138243e1c8d339851e593b88426d967862593784c1f61e99030ce1e13398286d055e15e1ebf1b118a65481f031d0d9bc3d04bc069342eb591c055b0e231c6060d0ea0abc5c27b8172f1991c0cde245cc3fd174365e03ed22a91d15e07090627aba365c612f3ba4ded606ce022308d560e83b528d4e85cb6061180c62ba3e32b24fe0f994262ff263447648020ed911cd474108746a73317f034115)
(k 7 23 0xa6fe0ff8a6795881dba660ffe48cc6a5b39a4c7436068d40e61af2aea42f91187ea3f2381fa2a2bd521fdd5815ca37885f21fa8fc6f9238ed0c218184c3a3f03f55eb32396c362e992f80fea04fe3f52a18be21123a1c3faad62e329a3c3c999931a324bf9530fec741355a4dfdb40e9504d1a7f17888187916474fe1330a4c0c621a451517c5d041783)))
(br 143
(k 8 23 0xec30ff58ad905819bcba17aab55e673bab48e094798472af039ac3cc6651e84c05738648e771798cde556281c0767150111867308454a09099940c0297ab4b209308cebc0658a2307998c8e616c81abc1216054cac94d58864b3ce820297447066cb143223238554adf07719468ccf25e0bd59c8e0fa89d8adfc90bcce72c35983cacdcb4ac507c82ace3303cf25f5e078a51187cf21e01a9444bca511e1b148e0a0e5b4240583a702c02119f08304984143a024501cc26362ac6bc466fbf)
(br 151
(k 4 7 0xc70d07e9348a8b1158ebaa7)
(br 116
(k 8 18 0x33b8d52c30c85ea1d09c989eab30db946a814a8790d874cb5e1091502411e4ee1fd0f8740c59050f08c0e17fac44a0d03514ca3d00a65438843c2106607dd0843f24112684c36c56c83ec540c074422f4535a450e650f0bd1a791986c56bcec350bcc5e6746a941349c3c322f1ae482a1d05476930ea3494a100c3d1ab303905b4362f1048a1543b890e6b5e5288ea5250699c0d034061e8d6d1050e0d3199dc4488d84d6672b8cce1e1f2f0517)
(k 7 27 0x42052c88c3caae50d96c66a16f8740b6577894ba913b6191a55239940fd39c74765f2e8ba046ab51c6431786c5cbedd5a94c0f512aa4ca551ddf8f4ea8b4f8348a06c96972e8910b188367c394546a2c3d0e1507fce61150e130aa44161885ebf0aa46c4d66d439140c0d2281c14ba1e1f3b11)))))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x20400500000000000000000000000000000000, 0x59240a00000000000000000000000000000000) :=
  (br 153
(br 120
sh_0_rr
sh_0_rb)
(br 123
sh_0_br
sh_0_bb))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, true), (138, false), (144, false), (141, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x20400500000000000000000000000000000000, 0x59240a00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4.result
