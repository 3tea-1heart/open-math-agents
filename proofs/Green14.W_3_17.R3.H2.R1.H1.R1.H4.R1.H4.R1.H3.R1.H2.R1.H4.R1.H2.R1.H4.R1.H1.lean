import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1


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
theorem closed0 : ClosedState 279 (0x121000500000000000000000000000000000000, 0x58400a84200000000000000000000000000000) :=
  (br 121
(br 123
(br 153
(k 8 17 0x18d06964571b4c1bdaaa4ba1d0b6421d0dd885bad43ad436cd0e8058c59036b28303c4af6a5b15c5d0cad220b6598f4395c3a56172296a1d21c5bb81faf718ec6e821b80d7601088564345808f95c2e872d89734922c804220e2c81c4a8200576592bc58dc4a49158a46c541f0dd0eb6590881e23190e5615248d8229756c361d2b80c8d061504c885b164743637d30fec2f92b825060459164235a0b80f5452ca1c2a81148d80ac3b656c348085c7c4a112c8b6c11b433d)
(br 159
(k 0 0 0x0)
(br 188
(k 7 12 0x7a3e4a870da1421bb88c413a9e9222a76050ea411f4390e63658d815cc7711676bb528450e051b2324ac4ee151da3d020ffc8807fcbcf64a0a9ed9e7605411d08229368f46d0a370da3d40e08748a1147847b9ac7c3b1ace0501)
(k 8 18 0x76695c2218e04160a514f46c2e5918c52730b882071daca94848108a8b02edc52368f48ab5dc37478a4ac9203d4f449411d03f1319d4ae296787fa7631a341b6598b1a8b07f8bdba8559124cd8d07fc16c102caf3d8f1d0821b1521c3a1b3d36ad96e478590acd4331ac4b61d41a44590e90859830eb981cac8a211b89406070b219140f5b7094b2110e8e6579db0c5287448da140e921201c169d219581b0384a4b683a2c874360736844ac16450890b5696476dc5c2bd2424af2315a081b07f80d0e4183f512a482d62034560a158a7a96c205))))
(br 99
(br 119
(k 8 18 0xdd4acf12a14851a93e42fba145eb21f881497bc80cc235348e8611b0524d2f1a9e454ee0b049b4261341e2253c94b74b28a311d18c1f977b3ced0bb2158849a0ce5e4a69148e8050a9f8d10c8e02d3a4f92b0aa14618066f74b12fde4507da242b4700f5314491c258581d0a579687130128e1502a622e054c42c388595af82a1148c2b0276a38a48720e95de56f213e28d03fd0ae26aa2468d40b204364d07f8d694006122e2380ca49a2ba503a350ea28506c048d5382c0fb06d8103ec1ff4a51253f)
(br 151
(k 7 12 0x623d210086a6e053b801129643102ca4b2bb513f0d4dc61338246a311d471d8b23b1a83f242805aaa103e66a813702945d43f1f88e04520921a141a9f9c4fa1d4923a58523f5888c2e6205d1)
(br 159
(k 8 17 0x379dc344bc06fa012d63d3e430b0ec02876e90e6e2042dd2a90b8ea380a1be881c14804ae763610c2e157d2c90c2afa6d4f804dc3e02a762f7d00a340ff1b671ae3b7d0925e748a42a763607f2430abe9648474da8fec80b0b88f4474a221c6e1f02a1a346f158763ca28e2617e6b1619d286df0e9441d3e90ca22e9f1318c2e4911a3e041d7734c0f90eb443b1b1500efa0185e56361d10cdca28ef210c2e6f3685b442a4d00f943a8f7dd2bb099bc3182df4dd1c7b1342a13ecec5efa011b5f00f11b054166d0b965ec470046cb30e6b09a866d21055a207238df629513f)
(br 163
(k 8 14 0x1f147b7c16890280637124170a9d5ec133c984613c8bccec0ffaf0267fb03fc0fd1fc387e0a1342a4915b39e46f05b0814bc6c28818dc1b10894a2cb2f028386e03fc6c3e9867625308046c3a339bd79444b309e46e8505c2a7d2c9f9461c0e884a206d848c12960aa3ca2f25fa220c12775d76be99d4a1723c12ed370122e3a966f0743f54183b1e092b2680e83f44a8f2f791e544078854fc418252ca23f0b47)
(k 7 13 0x1f8d54a034284d7d96e965b083e67e07e41f32cbd944c68e3b1f4bd2edd61428d4a20175024fa3f0e8bb4d3a9a5ec6c513eb2cee3f428386a3c8bf443533b746c00c2cac1b028d41b2b239e8c62523914362e4b1487feb14705e24b435fa7d35f40f986cea07052671a9d5c45e257d01024479f4bd1c363a6e8d)))))
(br 105
(br 115
(k 8 19 0x3cbbc07d50416ad23898546a12bcbbc24cfb29f0f21267c1318368f28ace3503fcc240e083dc26756eab9d8098b99a522304a3ccb4a1e4318a5e4266545d96080a84cac9ac3618f3b1d02ab552849943a81c4f902a8502778211824cac11db5c7404a313dd4e0e88e528b790798b696e9c3462f670ff28b3505456810e80531228f50213dc8e15148ad864098ec8980f50a91cc32b5da2d3e31671ae694627da9d4a11e05179a4a017d)
(br 119
(br 106
(k 7 13 0x16e65804f235099ae4d36ade36fcc3104dad2a51d9de046a6d00eb88e260aa34f25212a6a282e2f459142b40bc8028d609a877354ac8e52261211894813b008175ba0f344aa32c4b78d05a9496830b12ac48e2b3bd913438a51d80604ee4703e078b2c03525618c5bc802593551)
(k 8 19 0xc2ea3c81596bb4b8d40f1516e8fcb109abe2359103520ff91ca317562472f094f84716a200f16140db81fe023387f9458956ea51aac8b7473ba2c46151aa8881b71a80a2c68349d4de21fb9e5cc7345093398dafb2290086333ac8046a375cc02571a419345681049a446a7c25cf0401916459748696b18309016567703fc2a03290f3820301513b05e06254588303c404764d17c0d3835418ee066339959bac11f8025900cfcac011f98cc42c1702e96316181ea063b805a89cc1ee2f07c958944c09ac804ca4d3b8760977fb226a2145640f13f816d))
(br 143
(br 97
(k 6 11 0x7603693d0be23d2cbb91dbe23b081c920ec0faa2874242cbb83e247170c612496d4b015098d6981c0933565b467009f4ec511d2b)
(br 153
(k 6 12 0x318194456076ae1d0303b7cc4294ec3a072b0175aae98c3a064b77090543a8e03d5764574974b2235af7818464765b083fb5496f83e01eaa21fa91c0686db2b3d)
(k 8 15 0x7ff0aad5c649238ac7abb03d815d915c79a0a072dc0e368f456761b51fad74fe69142c9142cb72fd9661a29742e04174711d86922195a5b3824319d81ff228e8043d238771ac121a7c1feaded824b714e4560858ae4702219763a1751d623b450932db46184a48b6575a8745e032b4b6102a12df11c5d22311a4591642cb656456d006461519c3e59c321c2a692b5d9eaff5a353e054881d4ed3518c4ba6d2b82a0aa28866f01974f546d30f69c3d21c3d692b17425b415159b55f3429d4a073693cc122e048a8016959513f)))
(br 159
(k 7 13 0x512d8be3c9f219bc562f74a340a4c64fb0f880cee154790c2c076e2f133a40a87c40656f2760510b19c0fba10f880c2e03ec5b032f131fb682e6d4f83a163185e055e2290081fe1d369d449409b55c4c3e8753ea207981c5a80e568f1ef20a8792b239d9b42ebe00944f67f0e03d4ae1766a8c00f7c0a85c795eda56472685d7c573f05)
(k 8 16 0x598c1d1700763248f5f48aca0bfe8d7d03fc3a5700898da3d1d81dba91c4c041fcab84a57238eb0944171782b0abe85d4606c1528741281ea8a2b3d790041f883fd4657054faa27b3f0afd1fbe85c5e009d41f91f4866307e4ec3e8faa23e96577352ea11066dcd750398c4c7aea292c8ecf665008093696c06523a4d0755d846305824692d854b251059f63c29182e151148584db465578df247016fa5b09944f7063bd0c1ea21819eaf8013de681fe571f40ea27e0e95c3e9d91c5e1d0f63aa25713374f63e9ececae2a3f352b05)))))
(br 120
(k 8 15 0x8ef203fc3e11c7c3a517901343368a544fcc46a54a0492472b437f9f9d4425619d1c094108c847e774d18ce8368c61c1509b5a885e2390de4da17a04c47c0b8acda5e3112d22495691de4762c4784c8b0247afd3e6d21b08246a042492f7d0487d2f07e4d47e5602b6e97b083f2ca3f65925029a164fd9a620a4ee58acc6cd408bb4b45bcb4b34ec950e2f6ea14124bdbafa0bccd46f70bdba0788ec129a0a3121c60be989149a791d37)
(br 102
(br 153
(k 7 14 0x8f723c7ab621004fc2e92b7c1d172445400b2d143f123589755e850bf49706ef6f81c4ea4590a8750a13090962e150909908040e865604b290ffc138a6faea28563a8f269f03a26538068a1d2381c249215ee1f433d8b013239745fe3fa911a7c868f31)
(br 159
(k 7 16 0x5c8ed9148388c3e1d1085ff1480f96471dc988e0a8729ca750908293b0b82d46132f0a9ec826907c49a032104db41405a18a5a215874585f30082cdf8042db64d7c016fc6fb2110dd227985db452473f)
(br 165
(k 7 11 0x565690a1456b101c785cda15a84857c213540902409083d0a904ac8e015f10c019d429a9024774804fc142b1151c2a228548f021c4ea3fd4296403153511c566d5f15a8514f08542e593f93)
(k 8 18 0x239256cb104207ea140e8d352f9a50607260b9b62c4116257983e6a93681ea0fb23a9d0e2615810847eedf1425f2e15931e8921e8545fa3a83e4430e8f51c148d8b1b41cde850747a419d203e5b48e5e458da5e178ec840f9726368f51e4982c021d0edcc7a0fb02d1f122da38289a1c00415059480212b120c99d96c9307e33a0187c2c26da05a750f1e3d00c569d4f61507ce446d41438290af8074687f2133b96db47a051ec931522cf64703fc4c9759208e8590ac99ec0ff179a484d4a905d77c9814a4826cb848243590bb68008d41576a5378950e86413d0946a87029f482427e56a3))))
(br 96
(k 8 17 0x479d0aa04368248f3a32c9a2c26291d0a4143b24cd28f369240ff691a82a5cfc5e3ea3c3b478f57c1b4151a93693f1f08623408d4bc1f17c581d0eb61e89fd3b3704f3339b847b87df4760fa1e3c6eca01f60a37498987d0549904d474ac430b2435f40a9c75615b1d8d6611d0d2e22f08c563a1a92c992432b68bc1f3b5f8741407ea04816d05e0a76a70e9ba684713fc4d40d3976763047a3b47438e9b8fc3e1d86304cc612563a6081fe6e25930b23a10aea871f308dcb607c6e868e1d3d8b7911a8f748e8931d478ec6d47828da3e8e8dd1ece2602db51ebe118463b1d1b96cb27547bc8da1f268a416053f31)
(k 6 14 0x4122a749242208c4627d438a9353a4243c6902da475b21cec31268816d5b5949857899496b12b3c914632d8c48b79269151cda18a74f28226829251ac682d8217931d)))))))
(br 123
(br 166
(br 125
(k 7 16 0x29209a56a0bd1617071ba247a22914e912071b88651e282cbd6e3736b4976931e948fa449e1eca526370506337949a47c96360201f97b0440454008cc1f1270dadc569d1e9494aeb0a8145d6c278225e0e022bbcf27839048452838280ff930f89e011b59)
(br 93
(k 0 0 0x0)
(br 153
(br 169
(k 6 10 0x6e5b128bcd161f1b914ee2b03a7762361fcc031ba7d2cb413c4abc6455780c030d8fecb61743)
(k 8 16 0x11e66e32e92cde0bd6d46608e83a42108da2c450b8adbe8b11ee173791417a3158e954df228d25e421b070337dbe7f7caf359817930887c55a2ba093b8cb5430a4ea5710b0cde149bcea5e112b1866f21975dc2a0e84436432b59c5946c50d8bbc6573300e10e9cdeea00b48a4ba5e2d6f88a5d00ab586433ac5818f8b503802071b033780e8047d0a5503128bac65610a0c151db10b60e2559a2982128e884ae5515cd6831086dbf5a4e22884ae8610762273321a09b86e5d1bc6f54a15be358940e014116a4c36c60d8843b22571506e1f3141d2a85ce75e0fa62d95e87750e95c6c5d3bec50657932b81))
(br 167
(br 169
(k 5 11 0x1ac422b2871d9087c492503f2259742c9203588d8035882c6e965a0dd2d621f41)
(br 161
(k 5 8 0x3f69d03b0d021f18c0610876c43e15139bb552d6a9f42854061fb7)
(br 177
(k 6 12 0x1085c165d2d506572e9541d9310cead4ae7505e2974e607c6742bdeb41f14e83e4142e8ae5dc5ef03e47c10a0d1f6a6e1b)
(br 113
(k 7 11 0x1472eb2c11d8950e03c40fd2fdaa41f156a593e2dd98b38aad17e9661f2cd1eb2e15974a32ed08946f860e5d250b80d5aed158074080d24165db7074dc6c2b0c33b54ac9542c2a095a6973b0ed8c996e5b92b0c560fb8d2750b9622f5d0791)
(k 8 15 0xa894166e5a02d6ab16325a7cba6d07055632613e586933681c7c0fd5e81d26c603248ba759105891d314926ba7533526593aab928baad499b40e3e1b82c811b9750a4a27c2c7f0c1f676893225695a934f85a4493874222d8d8a915aa7d1eb717f40e572a87d7a93634fabc54c5259b5269f1d43e9312aea46c4b525a0cba6d4f8584a4f8a91615630182e2b4c62eb51d2a85e1cb8070b01cb22d0a8ba3f12b8282e3aa9cbb1606250570fa97494062e9d506c30b1065763489745e042040e965d4f85854b50183feef2ec88068103a4db94a40855623a089b494632dc5e661010c676b107371b)))))
(k 8 18 0x17a2f3aa455a250dd6a593ace8da86576f02eb79281f113d55242859d0d836213706e210b01db8362c8740e4285892b2940f54104a07b72bc0ec589490dc4a0ed075e871b2c44a0b1b96a143786ec406827a2c82192a145e87089d8410fa90c1b60da8085c4920a0d02538ef4d3e271e969b8820895c8b0203930eec154a7c867b0dab4bb57149d9d42e20894f63d03a4cd31073d527b4690ced654a4245b7cae495d8ee8a591b20b045b6ed509c424520ce817e95946c3568b49c8a631156e217720822926f892dc518b9cd52162b37904af0201ea36c5169e9aa0f46c834281371d67)))))
(br 151
(br 125
(k 6 12 0x158f4291b49ff44958da290a5ecf53c3d3680ad87a42670f46627c88275ba81cac2dba9b4cc9e3d2083fc840b97a14142b9359)
(br 167
(k 7 15 0x41590b2c5231e9b5623a088ed54114881c3fea31e9055a3a751d62fc4822fd368441cea420eabbd8dc1e95d224a1105ea5a1182c0e0b3e05223072dc7a27a71d00ed32d529543a3b3720846993388f320ac844863c3984a2108a148c0b3e088142322d8b6a91a720873148e9d4944103c4858cb3418845c176d5b)
(br 188
(k 8 17 0x10cc7329f730f4429e88cc60bce063c6713b345e079f2d1d55281168080fd1109c7a24cac4e672088c7a6f5989db4a6df209dc7b837e03fc536ea75883fe73208b47a9e1103bd80e761ef4c02270ae2e011d86e235883fe079938f50407a89da64107fd5b268a246047b1e3a15c5253569ac7a6d8f2290c7502f261143228021d03c7cc9ec1406393433b7303b2313a0a4c74d61121)
(k 8 17 0x17ea3150cb4ae10d2627208f476b2422294c4e6d208f47443114a55480c554322ed8378e9d4b22d49a5858b8ea5737add1e23c74b72e0711ac8748f0788bc7611210862f120bcc8675074445a01d3c3a0e94cb422855b16e276cac2d2b94c3fb0745bb6822bfc128048d620e8ef6d049f05968222d433d61029dc1050e4cf65882c2e5ba08f474178b8746d46875cc933b5520423c50a7a630b905024a6e0e9648435aa96263208c6236694e042e2a9e85e164a0110564398e7828dbf03781233989c37589eb4d145933c78e8865a962b83a05449584fb17228118e9ac0acf41089e823372d154c6312085d9e860bdb99))))
(br 156
(br 178
(k 5 10 0xbc5a671d2a8e8f4ea2d0081595ed3e14db47a050aa287b2283fe3d015f)
(br 145
(k 5 11 0x4ff1691814aa2e13e33eee272fc54b6138f42ebe2b)
(k 8 21 0x6db167ccc4e7703e070d8365a75db8f2b29acc926f13904ee2983eee219f652fcae5b1717c030ed2cbe4ed356a284653579a68a29b7afc1088caa038f0085fe5ab14718dcfe64673036871096cdc0283032cd4c0a17fcf98a0708a9d3e53db14e013734d5a93c5633309f12286cdc3786fbaa71515be0e5fa08b436069312406833315bc83d8f86c220247866b7158390436b6be2a6d2146e6100a8ab63b6d86e29928043b17ea6ca3e42ad83ebe0500a1b8fcf9b4cd040ba2974ca3b0a8a5129746f3edb3343817332f828d82501a348ce26f25825c50dc7c7646c28df643abc231f2b86c0aca2980d5e2b3e172d3d)))
(br 161
(br 157
(k 7 16 0x435684553218dc66a1ab4ac41959149293150b88a24cacaa3d24a19baa733b60f6fc023b429242a06ef52676a5109580c7a16805aaa68615c021f429189d7a151ba287b3eca00e81bf428531d2ba146e5b00a2a7c8c2b9149436592d884a6869607a02212a96d4c6e930d84527158023d53230b8557c03feb61ec020ff8f8dc0ea59f2333)
(br 145
(k 6 14 0x5e2f9945f6f1508cf42647514be03fa5f01b18a8f45c922d9d403532b97e0103a98bc0acd1f03f4b64b17ab22f2a96c844b57432b)
(k 8 18 0x1bc2e31198015f3c85aca9f198186c0baf97ee3279582f790ed7d1e9f030ff65f4f988cc7c0b8868f22f186c2f1da3cd61b03992f96c660a768bc0faacc92af379145e1629e2f34c790c8b33b6108748aca0e914ae25790840abe084b73e01333712c069f248214b2fdd80f5194acb14b4fd788f4c83fcbe1945c762545429540300d94be3ea6298370d959240653992f8281f9f0a8da6e667a0ce756bb3f6c3b1d0095c8c2a85004dcde490ffd145891986754294d9fb6c7321594d0a6f248dc2b8048c9267378551594b62bd4210471e5b07fd0ba6c324a4c6ec65724cae2b9180f549457915c6e653381)))
(br 171
(br 110
(k 6 16 0x1e8a6464b4790cbb6e0344ac41b0e9d4f76c66a345c1bb758836016d9eafa0423d061d00b1c08f5e41094c228d47806c62a666d)
(br 134
(k 7 17 0x2f02833998e9b44a75371641bd41fa2cae804a6663e2f81fd76d5386632b9989454551a6ca53250089e67070f86d945a3f8974a60b59cbb6a75004531d1093ceab21601f29ecf24b8ca657218adb9e4428bcd4a03c4c31b1d2a84f0d94cea054fa8fe25f679542c016d38cdecf2a89e55529d4c2990103c50cf41d164ce010f8f2370f96e983a219181)
(k 8 18 0x5a85c2ab11aead1893c74590d87d1281210b4f42c278fa247981630f5b415189d42ec994d2229b1c0b5c32b8c55236e0db68f427ed9e3d5511b9cc9bcca9e535884f92794c03c5062f67990b369e4754a753355c4c8588cda7901c10023e0516ed30fc9cdc2672c838f457750da73408c474b25f00816443c8eb840a012c8dbddf8ae5910984a61736ac4571095476853d0dec2e31f10a2f9966828ae6d0885d629617607fac90a14aa2d0b4aa232f8f815ec590294c732105c456232b68381f2adb94c553d2583fd1ea454ae96d088086ee306c6291abc9402553d7943)))
(br 157
(k 0 0 0x0)
(br 125
(k 0 0 0x0)
(br 106
(br 186
(k 7 14 0xcb30814de96210bf40e1b33248c4da53059070285f2030d94cce3c4b4514c8f1b85e64177932842029626e01c5ff8ab6930d8c55683e4ee17c8bca71e0333151320113cc6ecf8f6f3992d7e590885decb6618844f91895e440085bd32bd99992c2de98c65cde1285c6ef25a1284af66f22a6462373c96c6c2b91854a63ca2c9c082fdc37462d07fe04c25b89)
(k 7 22 0x6ba28b52e049e530b0facc06271fc4921828148a34aeca36b31fc5b51e15188da054a62eb108c2a1b1bc09b6fc1702fb66c986cde378113a2a3e6431610830b0b9bcaeb14b08a8f992717ee5a7a036b51e8589417b8c4da9154ad43fef6db1b83e0ece216371796806051eac46d231e5b3302e4523249bc7acf79))
(k 6 11 0x39b685c373c96db65887c0a931b86ccdc62a058594d4a7342b29c62285ac446534b055e46e0fc4cc37398da66535b81)))))))))
(br 115
(br 106
(br 110
(k 7 12 0x3582e2d0b41e20752aef5c03c75d9e1f88a42f12a9c0e6d3307cd15381f60f112bc8882b368f41e2cd1781c5a0c734dac61714914126d5383c407ed979a07a5130db0fc58c1245078ac5e53c1681c09228f503962633114462d318c60cd043f6229497bc9b43ff01)
(br 134
(k 8 21 0x2ff91c3e070d77a29179a4a7cb26aa89eab15b82c7a09609d89e62382c7a2b5f8c60b23f446960fd83c5baa52685ea2584fd854c6767d03e18122589d4ec652b15aa949a662fdc524d608b10a98dba76cb1f885eaca18b442f75a87e2114c60f13588a0913ea994a44c6c528aca41b52999944415ac58276b5148f42ae688a0b6798c1e233caac276a55a899341d958549a26d298d953c8723f5d6b5115c423847ced91c8a2a47ea941e24f114e2a14b292d622691c569d58d49a247669c45f545344eb1b63409dcc807f94e5e822d01e20fc40f14096a9c03c41ee1fbe686229d111334dd18cb4ac8a1bf48a2f69a08f49a094f67)
(br 166
(br 153
(k 7 16 0x1268b138138bd1dbc2737fd3c22c32a804558a4b0381da84c8b01c0c5503938aa079a38295513a904e2900f684c2f71ea28024b03f61b278fc4078aab1ac422a040ed207898c1481d3ea178b0562cf31809a22920895769e553b)
(k 8 18 0x1143600954ed021146c5ced0b8bee11d0641ed24d08ec632385d1421c5306059c0e0960f52fec0621d1bd498c60b6a8db344e54958d56322a394802354a46c41238b552634f2a9d82b2ad481ea45318b803cd8d8752bf15130a93bbd0ed2c1d8db3c42172b368b55683e024ebd01e2ad111e8846089f202a76a9b447319540eb71e80d2c6ca43d56bb440d281c6c253081c52aa0105236553b002c56315c321d8a3d018da261f07c5d022f69d0e2b155733))
(br 190
(br 54
(k 7 12 0x948c65717118cb4f007c8585736bd9d96363bcda61af2099ad14994978936719cbc05943e88faec3008bc6c470d85ee9e0a5b44b7a261ac4f34383f1439785727c93f359c1b2793c66449006824d47098c61312c0a2c2e3d79)
(k 8 16 0x2951d16f24f3087ec5e8d8693c8bcc3e82ce10437d6990af56b0fc4c287672f0381167279a427987fa233493e644ff30e69ae07439c4c6cd1483c413eecea71b3881e276dd1c4691ac2269cd1fbb743f1052266705f7616694936942a17cdf40e360f1022e27d338fa6134e68f27d3083c55c07ee23133c94994cd3082ff0a9e47eece0fd8cfb099e4be2308fc4bc6d1393431b0994f2130547a6d29195346cec36de83fab381d967d52b282e9d239044c3184d6a8e8b0bbca78e2eb04bb5699bee2690496460db2c54668d92cdf507dc5c1e24f10da2726de82f14f5855624d00fda36b1b3b99d9))
(k 8 17 0x1fd409de5aaad6d99454ac749884adf718b92d02269d19a579900a048d620314f6783c4e24f10547a9d40b38314f170b13c7106d9ccf0fd88f701656d13f66515a7496b11183603c43f6674edf84b098bfacbfa5155c5be274b4420f11b2a561349623c8cd4e82470d979de576ce59044c573330e68d9cd7103c43f6098cd022d066276a49044cd15e207887ec3e20133c2f70ddf8a9ae2d4e93c5d9c9d2743fe12c02078b7d1c2e9d188bfc27f8553a310545e2032d296303647d706c4f8aae18629e610f502084634b1b23a75ba2e0f8057f6a1516b38578144cca3653a7984aa5399e64022f290b05236016522b0a994f2b11b0a42aaac64d3b7d)))))
(br 96
(br 92
(k 8 16 0x31b390a0fd93f4050c6e25a3186c27325f678a82c652fb3c0bbee915119b47a0f4da5f4f6788f7751319cbe079d02ff153782c466d290bc4962d2b23adc820ffb4c37d83fe674d03e0721cfe36227ef48f2650f5d2cf2b0c44c543f991a1e09328a37cc7fac16e8b59c2f10b5822ff0c7a666cf5884cd33fb84a05198674f3504de42f6e85f627f87d0425b39e46661d1038d24d279b47a17f81f919cf27f7dd308d87919cfb4cb43ea753bcd31bc6c42a9f548fecc1548b4a96fe89fa0b0fec54ef8a8fee452909)
(br 162
(k 7 16 0x1f30db44fc6587ef042f50fb740bd67482136e9a81107ecfc8a0ac261fb436e88158c989fed1278c29029d22844bcc61177e9d4093a853f22b298c410998c159e84fa50d9cb60904c0a028443e0ff1aa140584d4a05ff626752b767d7e81c12284595d4098928a1a859f9a2931a86c240bc1194c645bf0828a635b29)
(br 99
(k 7 15 0xa99c3e6e83c4670aa9c3e6a37542cf0a2501fb1533914cf1497833098bfc523d6e8b47116895bacf6785054d49f214a6427fb383f62fa88627fa9cd79e0dfe29d10386d2619c248623fc2c4f85ba4a4b41e204c564f34733b44944f9c384a52070ac43671496c28d4fc1784c8a2a230bcd607f8fd1c25538fcb5a26ea841cdd3517c0ff755b1d40f9b440e7533b889436dd7d)
(br 169
(k 8 17 0x4d11cf85b2940b0d3a414515838a6487e1b5132e1b561f499dde569d2093a4686036d24d3f6785fe4f62a49bc2ff3ca7c061316fbc8abf290b59c241186c2ad24f0a426234c92cac2c13ce904a30f9594e0315a8c3626099157e962180f911886131611425628e10e3e1b4303e443588495bc9421154203dd0c945a0fd0b69e641f14f82993e8d80f504bc99826335b07f80bed94a44eb11188e8a19426236197e750c4b23ac4eadd19cea5a43092085a0945a2fb7489fe86570a2288a0b0916ce24d184ac121327a18332392b75d43ca18a69c821b35)
(k 8 17 0x6d7a5206ca5a6c34eaf5049f5e86cbe793a848994701ff3a11e2293ac284a68131b52815ae4d42c08bc62a6adc16811f43f3325a04c65b218988d5ebd3289c1fd154e84c790ffc264b32add0c336287c0a136340a08364e9e482034f1e70da615e551533904fcf29a4b092f44c8fcb65f274104cbebd2586c24f20496c7e0da49e5343f993605142d6187f6292d81b2920b0da6930c6b667218fcc51621de8a84311ce9e4929a2d8fc9b03d34e2b)))))
(br 101
(br 97
(k 8 19 0x304478c783f2cb109b4589d4135382dcc0a8a2b2c4ec412109afb1e3336ccde8fc229389bb4f2471e934bf2b048fcc1f93398c4e97dc26a38ea56331f982f3709ad8e640fb19d43d0b59b6a248cc4682432cd1c9c3323a582d3e9380f9be8243e2124b1ba4ac4779691428e33096669d36982137a1c674d6473a99c47153690c129a19bce5ab96c6d5387a632b9b66421f09043487ed824d14a655df51e024522b26b4a644f53b55)
(br 92
(k 8 18 0x481f1811e8eada2224c45543aabb3caaa54f2f4c609d7a2f313c422b77550a946c03fd37de798d0c52208a5273e13e43fd31a05144f0da1caa055c40ea5398f48a8e0d846051612f20d847b98c2a75570630aec8f4b4443fd87fb2d1b06d5241550907fe17e422b1109c236756306c2df4cc15938430abc8fdc1bc55c63048ccda3f71133d3c133182a868b198241540e08d2d97d08663099e467b24f82f041ecf9348a437d1fb816154085ac62b45825523f11b67026a3adc260b732b8ffc7fa230ab3caa6358a18a42f426a7248a974da65290fea6309ea3f77593d9c1f55884f9f1e3399)
(br 82
(k 8 17 0x4db42c463a77d4536a3c67337a3f07509d903f7678f10d1daa2b40b19b47a40a847b9625b6c4765d096adf27408f4da6602a6643630b82d58ba87e217091153e8729795b23e95320b8860a90e659c4e32c5ad367b3da817670904e5a0709f44a4fcd70ffa29eb4c82717268ad0216bc90da2659eb393e4305c9a292707ee81218ad62c6eafa2223c4524111e223abc3f223e587e61db6a37da1824ac820fd05a52670de2cf1493bb41f8b49c2444055e93ab10fc87e626f48219e90674564e098f3446894f489c3fd218d139a2e659c12da04932dac69e5e881cf13cd6a29048880923b6735d61cc9e60943209e8824304ad63c7310d8c52096d55)
(br 77
(br 114
(k 6 8 0x45a78ca568b4fcb01ccc07539f8478a90c3f2e139cc84310cac82293d18c4304d8c3f629577d)
(br 110
(k 5 8 0x98cd96da6d898f51e56bd23a7a9cbd01f2c7d11cf4da663f11)
(br 118
(k 7 11 0x6d21e5a9c6609025a4561319d4e66815384fb21b6a3e94a719db51f3201ea059587cd02334fbea2c6c3695c82091693a086dd65de081237a1904f4a904ab962096d029581f30fcd0eeb2a412ae8e9e27c86ce21e789f6cb03fc0f76783eece03fd4e0fb99d621f999049d28f747aec09cb03b39a4aeeb2d11)
(k 8 15 0x1127b39c38203fc2f30a83e661708cf2c26de9a562b33687ff3d53b05cc13a9cde135d63c677a0acc29969268435e939372d5c4715acc0fe9387e6cb057967a0ff463cb0fce3d3c2662d3a2b238b83e9a8108f96694ca04f41e92c576a66222b92d5c16111ea3af54e1ff48e4d81458cc4f8f1b7d08a52631163623a7a3df4134a0dbebcb0fcc4740a2c6c9d239a58b32093d00aea09ea4d9d5d81609bd4f07547614c8da063ccb09f2170ff415198ad8face218f2c12a130baa655c3d65852fa0fca6426b3c783d6709112d))))
(k 8 16 0x359a54ebb39825ae34a9d7673c111ec2695d9cc12c14f0881f347b382b6909cce9e2698c4d0bcccc56471b19f6a7117d1f42d691aed17d1167b88afd1481fa2f8a7f5a20f987eeb513ecd79e33b2dd6293896b5cfa5f99c6d1fb94f82238ac5ea18c12eb0fc99c525a733eb5c6c11e236d103f382473f4fa511ee2c11a4199b42a7e8f1109f8247968cc3393cb0526b3e889b46d9c5b924e27a63088224d38c7827db393d4261539c4fc3f2538fc293398d5f8441609b46d538cc6dce642d1f4456c37e845266923c8627989a3d53f09ce64eb518454e1b7d55)))))
(br 151
(br 110
(k 6 13 0x155f4be368f43d6126824f452a73698c12be474f0be1c66238cd02eb111f86b22884ea14b6a3d3cd650908b7644c66089f97c2b052710fc8885e428f3507)
(br 98
(k 7 15 0x1aa66f44d04a041708d34566aae3f1e8a1d94f8fc122211f0a0485c7a09c5a8502d67d76888d417048a46a85b5219953e4d07d63d4e3b024d709939ea788f088f49a8623c7a174f3f9967021a799502330b92c1fa7e7d1d840b5888ac414f8f07)
(k 8 17 0x459342b369350c8513a08ed26478383a8ff42f37d1f81c841fee3ccf3b33c76368ac9a818f12607352784aa857c8f59d322be5c41f702f0a3fab3e68ec86750bccd41e9350c854e0579a754f108ec1d02fa03c42b350134b218c44e4d17de9484a16799dac2b278cc426b070dace172187ee0fce686f143be9f8882a9aa04bed22aa6926cd3a8883126a05f43d5515caaa734b35848f21cc81121330497c99088859a573fcf05)))
(br 91
(br 166
(k 7 13 0x1707e44427ab746a4f0b8db34ea8f539e442474f258663533d620f740da8559a3f7170d4b107b87e502e2dd0670aea22875b08e2f308d406331b4398d9e762945227f9f82f70d87d9e76c10d5860ade8ad0e1d8d93e3c059c50aef290bf203f2369f778ff4edb55419e9d961fb9ac319380c660f10fd3f9a258ccec35a58ae3c5e224f2d)
(k 8 16 0x16c7e13a4c3f472daa57e8f1f57e5b1f9881f7d2daa6f4543f036fa5b3ca28845c6886d32217d08e4b1152adb05520d6f436d32392e3c7e660983e3b9319af4335b6d1f45bb5d025eb6870851755589d54a2106643675d8a4bc845add66be881cd148624f2d0be0f1213f07f2335a9d502295b1110d62084443e1b3f3a833ad408a56db4b10845ac60366b3c112ab3d6286765096d022bfc843b1b8f2b1de26273c8fcc456b722af48e9e3c82f213391d1e9e75351f43e90954da8f2291d3c7c4306642faa5114867e55155b44f40978d41499dbab17d479d8d88f4f2d41))
(br 110
(k 0 0 0x0)
(br 156
(br 66
(k 5 11 0xaad24d3a81fe3ea8c120fe9476eb0ab5d19f51c3ea38c7443f930bd46a77511)
(br 71
(br 118
(k 7 10 0x36a7c9979658128e1f1983f25a02c9db7a21bc403994f8b64c442951c4526493e9e482aa7599c0acb3369c3ca3b586a309e8851e2fc542e3d451983327c8d51edb32013cd359ea9c4216457d1b)
(k 8 20 0x35826151b62ec84fdb8d817040b8ad7e220560cc8131e91d82631b735284fd0222a3d25c787cba0326978f413fd346c0f56181fa91c6d2c4e0fd3a287a2f46c567c688bb14f209b144e62a0a398a27156306ab7238b8f44e1607d9496d718a2f17fabc2cac4d06c82577efa3195c6502399658d8d43e6a7258a715a904d8ac64d8f04c11152593423c41f31b0bd4f4173e134ce0789d42a1f1d582b58f1b179e453b15aa85b50362f499f09d8d5c9f3d364a11e5ad2c3e0f988849688f1d9a8560a076a50905a3a4c4469ec8138f991b02ac6248bc2d7e417d55))
(k 8 19 0x2a650ae9935159a27987eec547ad53e152f3c89c1f9348c436cbc10c43f78543afc2f506fd689b44583327305682873444d3c8c456aed70ad1e3d188853c87751f03f9210dfa3d75b64ba0b22e68ec3b43a387ba222198c45e229cdc22b0ccf7349f108f5ac0ab182c3f72287ea2b3b1b7d03f3871987ff198253f9a21499b42bd41e21fb8db8227f35f5a629f3526e1108bff3236278c4363e7e1d94e5382a13d9112780da4cf9e8493e4d0173e87111e93df5320161337b367dd2223d0fdd327e29d3d3e26b287ee0de2a491127b18f475098f2d)))
(k 7 19 0xd5c662f995289afa3698a4dc2336689e3b27575b756abf0bd41fe90c66653187a17ab050332e6098c612d17355c09c4d32bb4f61934846a0a9d8f5f43d2185c07f9b664c2090f4ca6d0bd29f8da14138acf2315715fa333187e23631a7c62618cc6236177d06c2e7e3e01243329d84c7e3604da6091ac7a780a8ff51ea70ba1a047f323d2d))))))))
(br 119
(br 106
(br 166
(br 181
(k 7 15 0x8f520c761fdb54ad7a2f01d4811d50b368f20b03cc2ec63ca29485f32a8ec021fd5babf39967bcf205d162ff159cd8d639e398af0bdd86b20fc43fb3b14f79e407985c3ff3892cee6d1cc2f7e01450deebf08d8854b10034b0fecece2011ff81fd9d854223f152d4a89aaa92285a2e63114c6ce2a6bd64bf1557)
(br 153
(k 5 7 0x1664eb10884f1658c088a6309cc6558b470047cad8108d891c55632b)
(k 8 16 0x5da88059e5f70fc40b6fa7522b303b151c9a66a056a912380cac82a728402bb2b984822b9341f51b1088927344aecb4715978296195c563611658e62b97cd0811f88d804ed9c05d162207018ec9c474e89f32245ac44a9a0a49da691319340602ea4c50331a442a3143e1569d48b3624d31d687f4acd533ac4d54481e5caa1487e2d52a9d9652cd4b10a8069100ea75292c9ea41a8d89c5ec6151703fe11ca586352cc04ad5728ac49f142c8ece668b7d452c0d946248e35688b9656a736f8be49c289545d7a735ae185adc0849ea119d06c52733182adc5548ac44e630852c235a032b33)))
(br 190
(br 181
(k 7 16 0xfdc29c08af2440e8279272fbf2749e6a61f53be6b55e1ff8af270bf5942f705e27332c0942eeb50b238bd2b94c8c0f51489edd160072e0553205e429807aa9b0d84c303d91111aae3601d2ca11a9644438a64b2966d2f00e9607a87de4813b9b4f2e91b5117)
(br 203
(k 6 12 0x8e77018540f55e94c44b29e4ee4b4d368065f95cee0b813683fac60182d42110d8a62e4d3694adc779d)
(k 8 17 0x3692c6d3bde88e411dd2c9c2218444ee2382fa1538da5c08774b08a2d029a11e05e405fd69677349de98af47c88c5ffb55289e7326715e415ba74ecd7a51fb8810b4593b6e1722de41e212c1ee234b8a43f709e63397a952e011a93e429dd8d0414b34cc8bcda1059e9d2edd03c53a26808bd4791e51cda204542e7336a084f3a0b82c2a52a2df302f47299e45c32abc9c36776d5b801c945f8a050d85d1d6e9d4113a229a194411b4b4880fe97f65e37ca9934f2b78117e8d70b5a8828e4d5881492a389c290b6705c9a2680d056e1ff9a96e2bd2cee0b118b81b00a580c0e051388d0502ca31b0da60440e4aa945a389ceef21ff)))
(br 102
(br 162
(k 6 16 0x5f8c081b138bfd7e011a80fab142e2ff5f83e44c294a47681399652f6427b8df4b0989f235d504c3eaca1fd74c5feef5791f603c49d0287c6a2eef15ee1357acdf858699d9645fe47d8bfeafb1)
(br 178
(k 8 16 0x6fa1e04629627f42e311fc48f320362fd6f9889c0bdc3fe688bf506df18a594ccc0ab28830183e2ca15812c4ee07f36e2fd2580ccc772a406664b312b2cc8cc5aac50ffc4e911958a5648abe04814b35457f80cac1740c882a172705d2f7c009589c970606ab3173989c2b7e4b531308e4b9d964ac22618b8231d91d2c275b8998ce88e8968906032988ce201004a5610ffea44c71350566413a0c5fe0323ed5217885f6016529)
(k 7 19 0x2ffac462269124b4eb881c0f12fcb551a179e407d604ff61139e40607897e45f1a513f41357aca645c378a640bec565359934f21f540a94ecb21f8919cc290bfce22b099e96f89996fc3a44d162ff019955e022a1a9346541a743f98bfc1ff3b11a2ff4cac84abf73b1a9)))
(k 8 17 0x2d48b17d8b481388a46a1388f146217cc653bc0865296b88c5a265701e25703f46b3a2e1391d62738b632686213e20f8bf5bec32c95c4c5c31b103f6295a8c56217d91d48476e6d026231739ac4db099946a89118a962154d0cd2798d454bf915c6a010bdc466509ab94c22cf528b93c430c553e21a4445d9c136d8ac130bdc540ffac4bf96d918d564e6c60b52b278918c4770440e354c8bc4c5c07c6a262e4d67d71cccada0ca792b25a048cdb3284d5e2a2a95c6a2e9904c65098aa74a6ce7305f72314da62a81328a63534a64362e16186569906c4c9a814eb2ba4e6db837e3b))))
(br 151
(br 113
(k 8 16 0x1323b056553b3981faa51f9282bcb350387e62158c5641581cd44a9e2c9540ea31a93c07dc5f719ac894abb21d81f72641cc235558d0290b219dc4e4da52349a6a1ff4564d0789f888333bd29d4b20ce94b2354b0deebb7593c476a50490c940b5888dc6432c4273c07ca1c9635110234271a86941350b8c143301ddcb958c207ccd576230534a09018ec2b07cd842b11cf05603055dcb90207f8446a4a9a11932431da8c4a22508060a3f97015349c2caecac9a3513a782e3f50a1c2925e94b2964d3151)
(br 114
(k 7 12 0x7f984d41726a0d0231a700ffc69440246128e2a246944d4a41c426140f11fa15b32e0712a884da335171118c5fa884e96ef269481663219345db425288469f12a156e6a99570dd4298c866a07096ca3430894be3107513b)
(br 103
(k 7 19 0xec04ae615f8736d2085d0c01450885635368ed02b14d0982c0e111be5be1a959072c589146ada774491c9a15999049c718997cc45f228ec82891a80a892203318ac112887f451038d4572b1740e2b0b8899856be122084e289653c4113fc05b46213c45a0fd9120259113f)
(k 8 16 0x2b27807cf4683ee13cc84edf3b84cb43340934562707ee159a2352e0ff4283ee2b01110d5162083fc06168388525528664b508380da45f2cba427a92c1ddb860f889db50605c8bcb6d119a885368265cb2ae5603fc3f81158568acef2e57710044f1615929aa6877ad0271a060d6b406254d1941358963dada231d95cac368247e560701d2e6a4d274f2841f701f7cb40806c32e12e893ddc162b01856474b138241333070ee164d158268a4572e4fa5173f02789dc245c4e758504e8dcf048ccc2b21c50a991725d1a71293a964d444d7004ec5895a7c2797efc0216276d0b39e3b17c47e1191ca444ae62a2a7))))
(br 156
(br 118
(k 8 15 0x345124692b7444dd53817a859b56e6a87552248d53b359c4add1b06a22210422e155b9344d0293ca635254504c06db320382dd203a2a7d322fc81601a28aa5c0f744a7cbb4b9086aa1110b748bb0b26b684e13a989e114686d1d169423b456e6084456b725a52244acf874cf581103a654aeb60858badaef2283c54434db48e13fc448a16058cc8e2b01fe224a06d141fa72a896dc040b8ac4a22350a25d158053e16a6e92d)
(br 102
(br 96
(k 5 9 0x1fdc166523856ddc2711282d142fc915d2ef32b6a34255482c8a033b)
(br 101
(k 6 9 0x13531985d451682d1cd2173baa54c9e3309e26da0e054d49e3282c1257b71cc160f883eda26472b34476751980fb15b451247a511)
(br 91
(k 6 10 0xd59a0580d325a2f3a912471182c1603df17ba52c790f975dcec05854f37e44a591ceea600c9cf20489efc298b91c530b4b451dc030f806352f0b2f45d450ba8a65d9136d)
(k 8 17 0xac06c5299cea53e05f561018f8092293a241542294225ea1229a87cc05914e200cba732b1054c3fa6a2720a9a848a89048457c9f0593594f37e47011710d9aa644779770732f66a644f15281e2235974a17ab85c4d435bb4b1141f0b08bb227f89b689fb019141bcc226a310286a3e162a41245a501f7574691ae2158ce84a107b83bb8eca34ea226a334ac063e15984220a262a53e0b2287cc299a84406bb02df9be0b5dbb8a8260b3b89677090a97e265c4f66814da3cdd804d28144c098997cf))))
(k 8 15 0x2954f6e368440fd1dadc94972b2fc762fc0c4a07fd39b4bd019a455524722826dc56258d1f679ba538ec8f820a07edcd554958959e05088220599570da50895146c0ae60a8636ea102b6e4d1b028bc4a4b14cee1ffaf42c2215d125e9a97dce6693cd199c0225088d86a0a125a0ec6ac6a936adc29512717585a995cda0d4556e6d8dbf08e0353afc1c0225036660a0aadc4aa537404d447790955)))
(br 161
(br 171
(k 6 11 0x3387c423b008ce0ffcf2021f8054c353386d5d1c351787c854a8567b38212f9838fc036e8627cca62100d031ac66d)
(br 157
(k 6 9 0x120d98467be52a1a7d4c662f108384613d1d3e3353114aed52991c9c21994046c0c5381)
(k 8 16 0x108a6c201c05761f2c812b14c8451532a44ea6d279a8818a6895d8aa12651198d2c009185604449d544511f0cccadf052a86d1f30b4efa9c652194c0c9655010ae3e996711ca64b2aaf41c0fbcc08c24703824ec6f52b91447e93280e2aa2671084e073c8f82a9129c097e28b1530d8a68e9103f9f6d9998d120903ea2729898b54311424c614cae8663ed474b2c4260faaf4589390d4c9e0fdc7e0527a3838ae450cc6cbb02694c667679786f3198fd4e04940392cc625945be5731114c62d53194465312c0f54531818980348a19144e63151443f25914a2a6832ba388e12318cb22145148c63018a91c63538117)))
(br 166
(br 96
(k 7 16 0x1e502132b4fb159e4707ed6e1fe4aa5109b3c17986cd2f2350fa8f227098d454c61392c36b7003d4545aa21f8b144ad9eb78d167a69f1540fd8da242b27184d41b790fa9dc184b26a3a0426d106c6a07e958ea1613e42a133a8ec945e22204c64b0063b42a8b754e5f8a110d8a21331af4d2352393c944313dba28a5274086c5e3514582451447c5e76098ccbf6eac98c1e6436d)
(br 91
(k 7 15 0x37f8be45cb826f27925a0564ea3b2f8bc59a4ecb2151aef8897a2380c9c5e178c37a4721891a51a9e45c06968a23f43aac90ce64e07d8350189b2c034284ccc132b4097b6a898c4505e8a452730b685d454e632783f23f168f8369147e4ea24f318288d5927b045e42759c43ff895ba35539d8f22f308d476426d55)
(br 101
(k 7 14 0xa2552dc6ccc7e458bb229d9b442a23449cc647571445b7a1daaa593c0fadd44c61b1a9540a1556e5935515ba5ce61b178987c0a421447c8e0fbc93c2fb898155c288f8150a4f0d9547eda56528f213591f94a5a1b426362b0a9340fa291c2af2851fa882e17899dc561531ab87679429b556040ee9544ae5506fb6789e24d42d2b34aa513f11)
(k 8 16 0x18cac7c3603e630b179a46dcd9e761ccd2890d3424d458be0c22571b2142273052d0d576a5428ac161aaed4a5d698112b59a2c06867706a2216019dd145c4fb86d8a344ba1fd90f646f5a505e6776761dd1602cbe96042f1387e6753082b2f5f3c8faec0a46a2cea6ae6158444e3541959dd228108b45e4115f2a50601e1a7d22891327ccc5544268d59a3685278b400d14222ea26d3f214570450e852bc0a9c9e52a9c9e610515cd45c179b8c6a2a6d2954e611222fa81fa890587d4d42a513b55))))
(br 171
(k 8 15 0xe636a643b35609cc5a590847fa861fccb21f8d022150450cda0b551687cfc55468cf1766a045a223b0aa07ca4594964309d860f92590c4d8a3287c42f2a9a87c2ccd1d87c1f18158b6a880fc68444d6281369cd6e0b11ccf1555d4a5286c841f53b70e64f0da3a69b422863682c269a844da368442ce6384d696fc153503a143ffa90884cc0df859cc07da04bab10bb693cc14c237e1617219e73d44815b90c160862aa24259338459a05b69f9297e272c88dae6302c866318e354c1f3caec2738c06b14d1882d0cc68d3b04a1b1a9f8897e430d34328b2b84b23f0b0b27e63816d01)
(k 8 17 0x152638b0d82c22433b91c0473ea6431523914076e0ca110b970446cf3021f8179442caac59f589da34c6113301f53be2984221b408cc0d8458a6348b285b68db150582c43ff121529c6999b48e15c5a558d8115f21b466a765efde8fcbd4f3c8533f0ea8d0744a1544299f95c0b513304e37c82d4c66436d112bca63f0b48e511a94c6a27368b552a6892386c1fe0deaa259168fc420e2d4167e2d3a95ca2222e960383ee1cd147e512b8d9a23f1b4eaa2330bc3fd105a58882890accbc66b723a9837bba4ae0ffd48ba1bec5cae47453458ce6f302264a4d)))))))
(br 135
(br 113
(br 161
(k 8 17 0x989c689398d2c2f919d0628a943a6707f9a44e4f074ea6a13817e80f9136d5a89c2a920e8eaa2654b2685f25f8a05f7098ab089d656d84d24c54b7d054cc04cbcb20f8a849c2ca594cd10999b0815c5319320fc8121532978daa23b37a8aa2f6186cd1eda30145fa4f122b357588a4364f0d7144d240ff89c3ff04932664f6925144970503f4ce4f06c0a672f2c87b2da29942aa237e449e6a2603e218e754e134b4568918453189a9b089c14c6a9626090a89c1fe04b48b8631aa8ccfc63318c2696d0ed58a298cccb63126d2b)
(br 105
(k 7 13 0x1d8bc0a0144cc32e6718461975185466831781fe511304ddc3b898a8cdf4335b2902457e8c6da0907ba844ca5df61858ec130ab6c8a3119be8e852aedec28998af95d9780d7e3a07fc48b6091326d01948e9ec14ac14a485d12df1994e2f6108aec6f87f312565925)
(br 133
(k 7 15 0x18492260bd8ccc2a170922a0bc1626da2998cb6663a2fc220308628d0ae86a4a922c85b68cb632eb0d1a31133b94df4b659179d05680c4ca6fa2e0960ff7d128ec3a51770a89f1568549666520e854520f61f531b3ced6a051846aa25b5d0c296110a92924161dd5d4a671709)
(br 84
(k 8 16 0x1a8b8cc288ccda260b0655488c5c666d1300c2decac09a64b2672b10696166511e792cce3501d689b4c23018a25b432b01e256b4d2d4cee2e1ed449e35339642896c2253171d9950db41dcc88c17f50c4eb569b2a6ce817f89fe265300a16890f80d7e569f04d32ee4d19932131a8cd22a211a2e6d158987c66b6d3290bc592b4899c4b8fa244a91330288f92c8ecd49e2b46a67171d8a40f31309)
(k 7 14 0x1984b1727ac4955a056a416561bfcae4f1d9a40505d660b1327928743b2ba942ece120b76a0326c480613188a82cb15dacc3fb2c83fe854ac5c9a11253a4ce3299db4461a94c5318be8a6355b2c9d65951173b83f267118ecaa59139a84eca9a119d035131380c5c4f590d4064d3b3385422128629)))))
(br 120
(br 109
(k 7 19 0x4762adc2a87351890e26868f5498cee33368b50ba1b442a2e83e28e7782e869f0542fa23ba3898b251438448e6612db1b409f64a66d07c40a2621e85da69299a8ccada20dba2b513268cc44943518c62fa050d46625d10c6ca3d894d4668e52048adb60fd81382368c46933d11d)
(k 8 16 0x33308bd32099859a11a70ffa87668510991c129da33d8bcace10bcc2ab36089e60fcb35a40fc9ecfac26a1b413092788dbc628b3e8556165aed0e69234fba22d2a44d6127a9d245682591493c25b68b22a397e6d37866093684d2f4436e8aec445a5e14914126d51251d3a81726b0a645609016b1955f4a22e4d0a62e6d269dc56524307d47b0d68ad0403f25a153a9a84cb82922cc8cb2d0aa64fa368242a2e89b6d247d2b1d4fae1612a9a82ea72a9d4b23b0a583325e33cfae12ab0b2f349414b75f414d4a89b4318a40611228983fa122d1d05))
(br 114
(br 109
(k 7 12 0x17368436d41b5c633b3e94cac4711cc4da3a128e8acee5329db32e3b939b41c510ece66d0914e771f885e63a36010d2c6132ea0c024d47330023b2b0acba53330945c0d89b688e9a01ced8203c4023b268e82a4d8f04ae6c16d0935)
(br 105
(k 7 13 0x3195ea307ee0e9f091293e820381fe2084f503fc3b071f899a941753adc0ff5281e64b703a2c4ac3869729c061fe81ce6973b5a85c2427992ae8afd1d8da3b7b1842e4a0a8ecda3a0a91c3a8203a76c2350a85c2544830ecb7151aafc741d25d7)
(k 8 18 0x3346b905c32ea724898494e85c122b41038239748e69341d04a3b090aa735cc89a36848fa822b00474d44c93acc2a77249342b01ea31c681407a7172d402861ab1c2944269f411121fd24a69224133530482a0aa08249a358f1cc122f0bc34d18bd0466234d40f7090f9b3402bb226820919833d9469a839d80e8b02a64c238a88d45b8246a0e763a048cc561943fb07fc2ed500898e61609436d05c1f916a6632b68380947cd1125)))
(k 8 17 0x630d407bb443517838d819b089c3f9513898c9e1b0717898146a4a05e4a27fb0ceb6835304f66d252f026308bd8c2f453683c5d6363a199842f070be5c134fb6ede346309e76851694cea07cc3bab516121518838ad6d419594f644c1d14ac49a04e341691cac4e4d1d09026125314894128386cea56da0d9ec3a07129d9a836288a407095477c742b14c18162531935b4a6663e99))))
(br 125
(br 151
(br 114
(k 7 12 0x16c12cf3e8b86100a8b3c2c5a88cac1609e2a2991a8b8f41a8b9cc03828623c963b1ec3826c79793c766a8e02e09512113c4d0184de1612f3516e2f3569410daa2e90b9f46a0deda17513e8d44256b5149cc436d3e98cac489a944fa71172091d4c0a4ac910923ad804212843f201354f07)
(k 8 16 0x593e8c40e83278d406a9039a4ac6641268c4046b146b29e00b34048ba1817a23328d1c7b0e65804620a14f2cfa6b075108f2f0504656474f8ea4719a3c825e0e4f988758d368f54e2d5348e091e986691e95e78479a9ccd1593a9f5865c0bfa06af133794c35448a4ac1247074f1820fc978fa563e88e06691a586569e0a256478f29962532290dd2daa707015b1d82b03fc3f35b0acd42bedf5d63b2f01e236b0cac1d0e01f72e2f056c51e84d942f89d54a2e1e9354a7643b3d64128633c5c7a095b9ec45268cc127b2f03e60a82d15121))
(br 143
(k 8 17 0x30c2fd48999849e3098855028890cf49623836e3018a643568982c8e3e1446c14308a226471102d4cfc3a86c8e22b638c7db41386c3ff1f87c731daa8a2690a9e4aa5b01e25f5388881436511f014306a513f17ea145ec6c7c2c71a185ee2c83ea02da0451a46bd8f81fe4f39b3b6cf4ac8a09b9a0736a9c040abd8b215011b41c6c09d148d6d0700b447aa22c8360e010052e1aaec1c071b09f4444019392e9c730b9e806dab63b00eb6731d9641b4bcad86d11147095b68f46d442d4470c0a95b0d4404288a27a4703cc6c0d91c458a029a3e09a790fb99e83676110465c021e45c793b0701c1f56d5509)
(br 159
(k 7 10 0x3682caa02c44a23e5b036013c8f88441a384c16239b4476685bd888da1b06ca27e5b14436420a56084acdb198545626159447cde221382b342c3f2da3823138db448e6fb7291c6df150184c8e06c84da561741)
(br 157
(k 0 0 0x0)
(br 103
(k 8 14 0x14436172706c47b8894904113b4523ecb012685f528884e2730f9d54a3b06d425e508da89f582089d544bc1f909afa36c1213993c224f50c660843622731e8498c296d5b00ff2f89f4ed23b3445c21d6426d0789659a367ef60365ea271334220b03c5f42f0d944136d298456ccb47844a67e0064ea51171a443682dd45b29348d9083828a1854167aa936a3cd20548f907df340e691106dcd6080fb5103a85a41da881c6c411384d06a12f19a7a1b111f012b)
(k 7 14 0x61fccb50b0b838547a130f20e8e0f84d863d1b04c1f0b8fd1c2a520d82404557d224211aa5eb42fd132582554fa592896c4312d33c88511ad4fb861303070fa3e032884fdda8fe66d5b7500c3c8184d063e26bb49617ea0c5f7351b2b))))))
(br 133
(br 113
(k 8 15 0x1282413904bd440e16c5cfa0b1b00ff31a8d6e2f528746581e2155b2b9444b3f091b29942610d8bef0e07ea8d2e262f19c2e15091120c082e135b84b3ba04930ea204c96050b5b8cc6d8fc2d6e2a172920988ee3b905442fb8fa04a88ccbc0a4e493080a1052c293f51310384e43989140709a844a2d9649c2c8146aa2631785b68afd25895062f0b23b4b1894c2f230b810fc245b11eed31183fc5e3517119d)
(br 118
(k 7 18 0x2991c9622910d9449481008d62c6607fb5d489b49702114929725276992c4425b846ad3b50a85c6c3e5136c58493c1131025854ba470187ca651110b4285cc4a482002d24e0709d0e07a91d3cc2810da2e9f05212e92984e496d4085c940f11dc8e7d1dc2c6221aa48a615951119d)
(k 8 19 0x3088b1b3ccf18c9633965ec677d3694444741f12c442604bf4ca39dd021b088e944dab72e90cc437e88a1de048ec633259b4762c6a410660909a04bcc24f0ca4b09925b6da47026c61aa9ba45c6d310488ce8da5d094242e6125c1f59a4a176917938ba17531746ccc1d3084437165f88e631d209b4771b44db73a4331050c54271278d44a8b3cb98621aa783a31028d46cf2b601)))
(br 143
(k 8 19 0xccb2b10a99d022991d027e51018d50d021a85aa4c66d1985f70c431df179dd0cc66d19ab8b43b1eb982d339b4451a23fc6cfc1982c8e815500f13394444fcda0e1e80e6a3311cce351ea34a64d15fa0b6d289f80959022f007ddaabd4f9a073aa045a47111be266f8514339959e8cde41ccaa867a2a9cce3a947409b5349422898ac66631e45615b1adc6c6315a383601663bf3083c4e2512691c5c2894c2cc676aa2393447515893dccb62d968e85e4d1dc1f30f5e49a074f05613239985e4f289a8c6132390de43b1cde534daaa00437860aa882d6738954a2ba22836ce06c02222a9a6d3f09)
(k 8 21 0x9a7d427d07c436db14a3b4c9d45e3651251f401be96cacc32c9d4b6120e06d3422070d417aa9d41783fb0f9a1889765128664d228b08fc6dec2f05e86aa4a1792265318bc6c823a074bc7607f80f161072b051761d8bc94319ecac130e051b29a44634392c74178ac44120e298ad06049e9ecb6d81eebb0591ea27aa8d3287538154a1bdd964f593996c1bfd34ce630d53eb40914451e9318223b119cd54e332824bcac9608954eaa60bc5c4617a78963080c3e622554d43086170d56cb2671d9f4455a0e1469a8bcac5c129e0e09e86094d419d)))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, true), (127, false), (117, false), (122, false), (152, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x121000500000000000000000000000000000000, 0x58400a84200000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1.result
