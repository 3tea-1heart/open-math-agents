import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H2.R1.H1`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1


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
private theorem sh_0_r : ClosedState 279 (0x21100580000000000000000000000000000000, 0x58400a00000000000000000000000000000000) :=
  (br 117
(br 118
(br 115
(k 6 12 0xa43157885c66cd9d5883c0eea154a81e13dc31dd3581ee5f878480e5a83f1271e82c24630d188162f3a0445412e91e8c654b402614166b11388d4359491a66b1a525)
(br 101
(k 7 14 0x3d94a75361694424471eca40f984b7c8d0bc6dc2d3326b080f3b89c8e2eb10b4d61216a6a14a25d468b8cc122d3d9949ac29632c1f902d1812e20256e47cf46b58b49e0e46854ce02d3a2958d29ecbad61f890a4a81d9d4a512d11)
(br 103
(k 6 12 0x3d5885486950781263219722e83dc86157b16934b21601e59d58c16bf28ae4a6312e935c46332e5c1e17fa7b752f944a49738a141c3bb18a52253079343f37f17)
(br 113
(k 6 10 0x5b8c43109259341fe0583525733a0c425b60d0711a31b7955901fea115a3d3b8bae67409079486b3adb8d562039551)
(k 8 17 0x1236a27c8f406124d2e8c432c55229db9268242f3c03fc624f9732c62530fdccecf06888f49a97258359e335d0c42f12798c8a873a13db39e8d070de6b32984522350fdca3088d52e07bae72c0efe2e2e89503dc54bb1a14c4e2e61dce584f094aae4c5c407f8baee5309ca603fc4ebaa5294c5ac09068c53c3391f2c627f52a341edc05424a631716dcd82a7521ac41e18ae49ade870976b1693c0e0fa8316ba508f923b5ac8682f981c5a5d19ca8a92c3b8344ed6872785a7a1509b71775245258b4333b8eed62d9d07801cb8440e2d75092e42f113ba4ba3129170531732ce8b9198aba6548e9b7151)))))
(br 102
(br 146
(k 7 13 0x6a8702d8a147a1200c9dc576350183fe1212c49a138849e8762c8ec0c6b1697c9342713129b7803273d815969d5d02d4b439bce212153294c945204e1fb07d4023b87d647a1a8d2589609fbaa923d3b89c071687cd21a710900e7f7549ddaa460bfb760716ae43e2715b7)
(br 151
(k 6 13 0x223d25ab562430f4862590a1cee4d19118484f3439dc0eb91700894d46213cd6b74f88c24754d03f31a9140c9e2e075f14a1a4307d4438cadc4a110b84e86230933)
(br 141
(k 7 14 0x961acf088a4cf0f171984a0f0c8611a929bc320780a063eda034de1789dd14664317169e837a4b694c0659988aac4031ea5c08a380c1fd710b96562113489c7a974b3521c111eb78623b25964643d175f1a6ec6a874f83ea59038b4642217129982e67a38cc92030f09)
(k 8 19 0xb72dc3207bac42a3f30968e1524ac72c470aac46627310da31a11d8075f19aec3f6e0200b2c3d4b250b485308443e2733022b24f5f03d417350288fd0785cde8503508cd6e4e6106ad26f03fc1f614b65896632e08e922d190064e4b118badcd516ac42e971981ee620e0150abebb04691b701998d41e0217696c23500f72d2199928487a41a491cee0151c11d12a63303a0fb42f1ad0f6e42203b0c7a93962387abe330787c03848f52e25351b23bb65c4d40c9c428ccca470fdb8946ab90780c0404af9ddb2333129))))
(br 108
(br 174
(k 7 12 0x1648d17c1e627eca68d59e1f169d80f36d971d65a0d1d9b41c24ab3668c659aee8becb318bfb416a9a33b03804a42f0091a070285ea3d00b087a6f04ac4ba4d3b7f2c412472191aca2d25)
(br 166
(k 8 13 0xf421808860e874921c021fbf07c6e072d01cbf77b4cde064741a6d248eb127c2f12713e7f492394806494d0dc9ed50be5a6c63193582863ff32d3e6d0fa5c611bba8e23d1d65da6d21098492774d4b350b2079ad50c1648b4c4f629f25d2d2206a470d3e0fd01da485188ddd4b5de1a90f56068b5a46f06014b2258dcd775b20683862863a96a49988e311830e2f2c8c49e1a53f3e745a35dd65a350e056686ddd468b5848746b34c22d1783dcb20223e45a3543814b22f9b19e0631885a59661975f)
(k 7 13 0x33c2c0f32eb5434ec1fb1481bb6bf0b32cf8ca14835fc4a4f388041b7e163d6d42e084db53aafc331a82735bf418b20527af8b86a6c82e6cc64f6d1d8012cafafc4a070d4305d3eb18d)))
(br 98
(br 174
(k 7 18 0x8ea01a15a8584937abd422a5682cf4dc0a599517b6c8e1a815671da799d466128dac04bf1db341cea6e9702964239b814bcee2cbad82675f9d49401f66c552490c6054b87c1e25912da8584815070454b363387ee378a94941a2e0bc16472484974ca174d)
(k 8 18 0x2f111adc965300a6c4a973313a890d312684e050cc046a2526a6c567c591353ab70788b7954d8a83d31869c49b0af61fb82f0fbd87efb205f99b894f6dd954d844550a4d07fe340a8ba1527b1bdb6c5c02b883d110bd4c21f3711207d88a5c94353782d6e2544f9010441cce6e03aad64151a9296e439acc231b381cdcb200fb11489982c970c1fa2f0f53a61096e28d0397c5c9506a0f11f2c858ce3d1386b2707239b8bc5982c76774b11dbb486f71b894078a15b2009b99807bcb9ec6e25350b285b10288e54ceea4b88d09f74040e6e113d86b19cd72207f4c47a6e17ac82e541f3512a7837faf9dc4b46924d4ce254d09))
(br 100
(br 174
(k 7 17 0x1dcda01849340916afebb039376496535781f2dadb0bdc02950aad49a5dcf0b0b50b6691c25724d2f016569980f76c8341c24a6358ee5a824ce2f23835af64cbdd7f00a8e7729ab41b362e5f934176b25)
(br 146
(k 7 17 0x7b154889e53488bc48c690c550a0db710ccc19b4a0cbe4937894b3578343fbe2f6908ab46608af9bc378be5869205b0c0c9c0bc47fa219ddaa3fb698e22f91245a6928302c86b30d4b09091b7248074324b781fb0d0931)
(k 8 16 0x1144507fc8e3d1720c1fc9251a8347dafc255b85ce2b524a18487a5d06ae5b4134d24f095c9b5c497039c536368fc4d91fb8bbd9c53a6d5ca146d5d349349e5e4e85e97092e454db1a25356d807172dc1101039143422a15241ff1ea342748b4ca6151718cd8021100c160682c0b434b10d8c127bdaa16036d18a444b00cc523a79e0342ce20548adf0c0708a453c00a8d2e030b4d095f02c1a010a9b59e24a1a344e8d5a40e20d624e4b0685856b192c1a83356445f248aac960d41e98b84891096dae6dcdb2533)))
(k 8 18 0x75dd439ac254a439ac3c03fce27509368c634308d5b49a9500f71ba550b1a0fc93c442a24cc8e03f51236c6a159c331b854532acb1a9348d1ab0d186e1127aacc28d1a9d5c43387a9427849b42a47c102a12a536c686af6d64a5b8bc24dacd5c9356f9e7119a716d07fc86ca0559e436b5182a6e1acdd9acf26b387976cd4b9980f4303cc762590ecd17a5cd6710900b3787835aa2b722918e0ca9140903471090ff59e140fbaec7f32182c76278abd82692ceae26b4de0942713a845ecd47c4299466951d9b4a4614d2193cea3a8ec92070a624fe35077ba7b3ad085295048cceae216a517d2a23ae41e61352f254c2ab2505))))))
(br 123
(br 113
(k 8 18 0x77294087781118a65462fa6d07dcd20903c8640eaa9c2e5d21bba2462977d36a1c2198b042e6d0706ea72c43cc2769d0919528d33a9a4dc750ff40fb190b8bc865087d5cb59dc5c3185d42d6da05cfad7023082e0e8111e6430ab584bf8531888cc6771713876071793cee133a03c8ad6af3b83bcf078dc2783c5ea072f3b848c5732a720b81e125dcf47105ea0d0b81218811e82c1f52281b54eea9170651adafe21813258f50d52631746ce84b8983f3c0a8992c1e2e078c84ac8434af08553e1b4ba4ff0bfc2a95548520d00f52906beb28fae243770ce72123b25)
(br 115
(br 101
(k 7 14 0x7acc26af1e878088d0a0fc436049e01ad635afc8cf55252168e4e22e0e4d64f13da7aa0d011eb699a6b07a1fb6081cce8521ba982271e82f993827863ff8754683f45f3279ec5a55226f096869540b8439c11847a6f8d6b0104c76754281e60b07e61e8bcc5f33ff8672a072d09)
(k 8 16 0x11aced6179808d604b394606ac6345e1e0bc3c257204989a5ac675c9a4629f2a03ff87b59a42495139a4c407d99838d29113b0cea079d41ab9348c40d0ec259c0f0aae4c63106cab585e60780e4eb90342a623d4f012d19e0f13a9a4751d90c8a1db040f116849f404ba17604c1488f45c4e02cec2f76988c7a133a0bd42a1742306ef0f02a3b21bbf3c5a85348498c0fb90866f0188c2f534aec24c654e47d32c1d020489e74a1011901e27d178317d548259c1f7116078779e14be82a8a6531b58125a7167086d669dda14662f2282d22b58cc4ce405b2278010b2e85fdb481f6115d8bc3e04c607a7ee4113e83e2133301db589ee6f01094098ce26229951f))
(br 108
(br 166
(k 8 16 0x22c5e3d489228716a480b6080e5c1fab34b3b29130cb55885e6d92707cf62d4209c7b0e1f6cc181db065c023e254381cb46189e9d24cc4fafc4e6d21e095a3313819ba309d9068616139b4c67a03a250e5a0bd9a3e3ab041f644c8705ff079834de4a0bccde0fb062c0b01a9f75fd244a07549845a7613e21f319db345a224d3d647ead4b20fb20104e6f48927bc1ad96d0f01f603815034203c48633b5fad4d9428888507c9d40fb3483bf9460083cec5e3e1e89d4691218bc0fb379283e9f2d39)
(k 7 13 0x5c7aa929368520118808a4c2e118b68316d8dbf588348903a6c17051dca402fa0a4021a7f039308589f05a60d6d9f174d2d306a7506a90145c62862d44c76264763900c0984390290c5c6100965b5fc6106a344e2d00416dab1198386082804ca2d8134c02da4a11dd308041ff3e8ed8643894767a1d9244f12419244c0983a847a11d9290f))
(br 78
(k 0 0 0x0)
(br 109
(br 166
(k 7 12 0x15ee2fa83d8b1299914851bf0c5f117d45e45670cf6b13c5bc7507858950b2a1887c502d64f47c81e27527886b5cf0b01ed64f171ac0f13aa8407ca78ce2c85519acde752500f1b507dd765e72409763d1d82e8b6730a588b3d05a9c4c6d1d80d3d40876ffb21e3107b16255399ac8960f18800879d62c1e603ef0d2a0a81e675252d)
(br 156
(k 5 8 0xf1dc2e0f22df9ad7267114b814d21e7a1d8ea11953081e216fa0face7a0b01)
(k 8 16 0x1bfc7d1383d521dc2c5e13068b57b631bc3c040134bf8a87f7713afcf43e915749534804ee330cd06a953072f6cf22aa5742cbf11574a6a90d0fe010b06aa48c1d9fceeea7708b0764bad32a045dd9df43b0289552b23e84aea2f3912ec17d3bb34220d2d0e3c3598f4fe45151d8087c090c7d678218599c7a26ea11178de7222a0403cdf4c63923388720aa99b018433e83c0cee23128455205014467d3080a233bb48067711ba9cbf8b87b19866e206053b8947b3b81542af30942d203c149f36253910c8a0d0cf47e8bea8503c5ec4fc1219c8c51306998ee0d228780b9db49531)))
(k 8 19 0x19ad51eb5abc6377008582f543a95825785a14873d8b0050a3d2502a8421abf556a0fa807a470576152cb58c6d5076f0dee69026770bd5bb8259428561c0a899242f93483c580e4b489ad3a69a10280aa12287a0b750892849f40788ec2a772e82a1e0927422c392cd5230485d08054273dadbc956699532010b0a88c2f569249bc359948a17ab482f59911c3a1437f83c2a0afa1d5966f342807f83edad464b020fdc454888d127704b4982ea2981f6614385ff2990c7a156d88da40790cbea2f891542cb756b024ee53119d45369070631187edd59653489ac146b252ec89d9258f675118150ed6222e3b8047a614f98c015f574543299ed20109be87a770b37879b40517b9))))))
(br 141
(br 118
(br 102
(k 8 19 0x4f00c2f89435243311e915022537df8255d70a465407f52e0fa9651c06e16f2eaa546c516988f4471e8d45a9a454089a9f1dcd7c24f2e928681acf278b472771292e7d132d697250985a0fb82c0878964918a8d4ebb6793c0ff06935d1a5c2723838ea0f7358521aa40ff03dcd6a703ec5a972c8897e8316828729b160fb83942a9d762d1112e5de7a9c1e2594f709c522de35962e239088b494242e88ad6fad53287f73283ead5189779d8a4e9154e5d1bcc9a4a0929)
(k 8 18 0x10b020777016158121b5811552d32ec58b4c61a29850783f7149bc2a096b1101c0b0680e439d094f01d96078bacb50586a6b53878d6cb23a16049b16290b68447196ba0ffa153452fa3118716cb389f58a2501a14154187934f71603cc94fa7142c098c0b2918cc8220712a78292430a9c6a050fccd21201a153a5d85486851ac7a47a10140f269a89c9d6b09d6a7b161204c090a4a311139))
(br 125
(k 8 21 0x5d87a2e2205e22e6d568f426a451c249702aecc4219b4045930a841f31e89ca4c5418e53566513567b0c17dc1a274185f39e9e508f61c240fd98a48008b109dd289f4ea6ac2314b1b407f42d1ca3496a21201016b31eb087f2334d350169a33299f4159e310303f33d4b80603eeec830690db229279aa9ca200c8e3961a6876522d0e5443ee25f7c1a27a5eec8e6199952530a1233c2985538b42486027d1628553849d4fa4f28828c444640ff)
(br 121
(k 8 15 0x2e9b49a0f738e2d942be9946d268526d673d80848a45e17339bcfacf12cc29a0ffbce156086509c6b05b4760a91646a2ce226c24d0bd166a12021d854461ae2c5e6f09b3db49a29991d03a8d82833aa9cf6851a4460f0a848ee493781db62ca64d3e830aec249d23d0b78ee2304aec5c440544617ac587844f66501517c85ea638b6d5a9353b32722a43ecfbbb6c7a520040500be85a151b023903905009dd0b8269a18031ada01f24d1c9b4c60ad93b8b80e182960bec834b4753948968575364860d259dd34d420ca4ea6a5900696634f9b41c7a2382899aa430982f54b1240ea7019842f5634892203a498cee470bd67c434d390919)
(k 8 15 0xa5621189b1a51011d83f2170d4c2512cc61a166a383f217119ab48da2928b3dac2798da27c8545b1a0fc8092a6d19988885ea04c113d418c4a48a009a462da308b82d6518a6a786d0b984ced635199291b847a711d85f2c3268a41331368332d5484e9711aa46ad216c29b415199888826ad40aec8107d481a9690f454879b60452176b0da156119a54c5447d320581d32b15a8039a9ba222d0fb8942f540bb87f50118a14312889c16431719))))
(br 99
(br 121
(br 165
(k 7 14 0x962f85091dcde974b0584ec8d28500be85f0936c68af12503fe17829dd12011b31296250f1ec13262172c2e0fc9d4097b0f495b27e0f6027d5f01f35f4ba84c2966c878f86a054c8db1a7d6c81a4b0a8488d3db285cce278b08e82a0107ccbe4b748da3bae85486010b0da090a91c9ee17c5d26907db66846153a14ea322584f7cb171ec3a852539)
(br 201
(k 7 17 0x720f5301e7f725a483ae70c99c4a7a2679c4a5d468aa140c80a7e8d0e93c4f611a4a973f0e815acfa7b1d0683c76931f81d5085a9ce4fa1942ec86b00b3c2d1aa942865c60435804db390c85cea245683a83358fd2c19028183a927a0ccea24a4509c87ce25f07c3a10ce43b9e21b88583f329d0a4b2b4f52ebe77364ea8525984be3d391907496712509)
(k 8 16 0x4a232e80cd63f07c320f770de3a3f2841672cb07cc86694bafa8421a4b09dc24b191d0672320e9c494247103c230ea14a55e0d04aa51c1c8fc4a1d093d03a17bb59c5dc5c0f93dce20090e3a36684e47e1969064122385142093283c4699394b8f68d6783475ae04329e9742e03069bc8657bb81c851eb6d25b4252e88c160287c320f771785e0583404ef068187d0bd554a140f469acca0d2324c090c391f4860a12d06710c8743ff63031c5dc392354863055488cee1e2e25c151a0f6c90c0ca141c4345031242a0d776d53)))
(br 115
(br 159
(k 6 10 0xfa1a270b8a566df619d40fda0e8653d1c86830bdc4649b3090049e5f1529c3f25bb4242f3a08e12bb9503dd3a2381)
(br 177
(k 7 18 0x10a6aa750b3cd6b339234d6b354969c4322f9c4329e1d8ce853a969c494240bf2e2872873ca1dd129ac5381cd6a96919c0f10f3a9686a9303fc4b1a12027d0242e7d1993c7428425968532a3405ce129f874857d290fc6a0520207d93cd4251a9f8746b67894e4241fd8a4bac3339d)
(k 8 15 0x1bc0133c3f04c2d0902de4a492f82d2e9297c067a2cc240908e7604526d0240925019eb5819ce8f404249bc246f1736839a8afd0683c630092d96a75981f72fa9c5f53ef87ea03286cccc169c494324381fe8d3588ffa1598087267278e9e89e5f25a9dbc247d0465a71091287e6712d6594e72a5429f6544ab587cfa3a10f426b6e848d71a53be80c08234aa049ea7090041f73e81f6673a0ec24fa8717ec005f6cc06491f40fb01d69e87ea56966121faa745fb3329c3)))
(br 118
(k 8 15 0x1fbb2c2e3101761b1824627d7b291f5023104ca8093107012d622a15ac5a5943a4c34170917cd6870494cb9743552d50a8248e048a48ed68716ca8e7078ac41e0b82e8e150c425ac1d44ce189355e26a042c668382aef28a147b9e0de2767da855ec355391d760f16259441e2e33c8675070b09284632a720724f18942aa42a814b87a271863d0d8502af6ce3d23ad4813953c283d1a1fb944262c6704a24a27583f30a5a1e8163d531391c390912a9f51294c89d04a5a354ead816b25)
(br 119
(k 7 13 0x214855385e8b07224040707dcd54207dc94248110c8a2e09e2c2e25099d174f625950a4a5950a50a1503cb8521ca5674da090aa789504c2a241f72507189026152af69707dcd544309893586db05824ccde4081a6229951944f761009b6ce8b970974d28c48041f7352242719c66db897145928e88bc31c874a50250a29513da2e5c0483cba390b17c5e241d288ed0b423505)
(k 8 18 0xa1462a708f55fc694416430b8c67485251ac460112829974aa044a35ad0645a011a8949f22344a29009989a05009a8461500ca87e4614aa782e15199b4c474059483c5a82ca4632a251f4c87a47228e205bd90a45bdac9e82c1f313dd660f569a4279e7814042f1a8f544241e802162f028c426540ba894814d9abc16510190aa7c329c3e433890a07e8182c6a4e17a349e274d13c27b8a49f0a1f53aecc42461538346229448ec2fdd1685de783f20d09328a614851dc69f40464d6075f)))))
(br 93
(br 115
(br 159
(k 7 19 0x294e8156775b670446dd52b6cdb7d27cec748604874da326c82476074e969263b1180898b52321ac4de176763a0789c45a91c26dec32483fa5a430905a1243108915d96b2d9e0121a967cc61b2a37a742e470981f6008b533a37742f10911aec2a172d10a9562be0380383c67c342e153f)
(k 8 15 0x470999e5407a88ed61301129688421808c8b349109bcaf62afc4c7424af6181d1fce83faaf10864248f6e10a5a7d250460957898e8846a19175c88701001490fc58acd579144db63a256d04684968390e0fcb8485dd3e86b13078d47c0ed9c162140e8ddd53af88c256e5a020462b6e118b95e23078b47e126d25004863f00426742d0a53ad6a91191acb1b5b20a9eb6c76d6578b4760223131d27))
(br 155
(k 7 16 0x771d0e52b2617e2ec31d4a9dc847e9d58851293e99c556217369dc5a3a850a4ee3d098f8e21485352c36b03a758d8d95626b2ce7492711483ddc7a42148da1aa88e4050a774ec98305dd7ea9578f654541e17149f9384f10b8e40102994723f0b0a8f41e9a108642ff8642e393e80ee2454dab17789f38e8040d238fc9a529531)
(br 179
(k 7 14 0x991c62353181377058f4a46f098146a616d02d7e9a3a10c25663d1850a43079ba3d31985b4fa4d015f03c26af338616b18ddc2689027221201b127713310c53474098f4345f138490c173a36824d903c4526321826128d31072113a0723a898cf6050d311e8c62bcde719d1ead49c62120f0123d0530a1d6ecf03c12a543a899ca4094d3f)
(br 91
(k 7 12 0x10d5681921499499e93108fc54be0f00a7e1d0c81f72117004053b8be4c3a216d01e3b2cb4ad282e8b3b9a83501390a212293f0b4743236d4e7d03e4ca5faf210e4973f0e866749c890e4c2bb4aef9bc54129509a9cde0d210e8bcfae70cb341f3b20983a8e07ca268c19710fa7eeb2d31)
(br 203
(k 7 14 0x2674235b87d526308c262e18f0db54c448fc461f0e8b424a6152ccde8e6260877b7004f41947290775323dbcaa2c4987c421d27090fc3a996d87e5f2902654c4770c43d513f1a8643b3ad20badc0b3d17319f45e134ea244a420598cfc2f1f1b40407f4c629170484a3ad7908743e01459380923854fc3e620ff)
(k 8 17 0x931fb0c7a11875169317368240c87c3a129a0fc249513484123a013100416b585e27b448b8a4128770c2f16d11c24069083bd242c692e1d1c80a685a1c81a152173c485f909a4d7c090a8043a1f73a691cc495059b4e9b72f8be190f90c241f010b52a243a4e0089d3436edca900859489a6d0b8e873805dede554c953180a353f49a38470487ca4020ee1a29b723ca82904db85d62e71d3109c430ba34139ea307dc07d89e4c0214c5c0b4d32804e453190eceb481c989f87c420100f26849c8152e1f0087442d20ffdf))))))
(br 108
(br 159
(k 7 15 0x10d3a0877e76db5990cda07490bdd2c5cd3ad42f1d07564fa034dbb20e26219b6640939211682d6134a9cb2bb008a4bb5a826b227dda1aad04926745242055f066cb074083b3ea445e810b9a5859639210f97c0faec4769090681a52130137)
(br 165
(k 8 15 0x2f46b0a0cd2cb204d2420510a0906aa4ee97353e814a42d1d8bb61248e50a0d16b48ec7c6117b2c1424854694b9d02020b82d62036244e3d059b4df1ab0c252e423a0bcc28d0905d1a0621f38be17a344e12650e86f7893b90ce86a299d92441acee42487c08846a89cb10fa47d1f476c297012d27d24b2c1e6a1f4b076354b87a14079d9dc493553849b63438a65a43eb4b0a5c21b8584767141924da6aa70ec7c0444b8804368ba16be36b2809378ed5e0f73087818af215180609449c50a01614b02cda4302c3d4685004965f2d43d0a1292009f4010f3882604bdfc02a2412c24683c71094bc08b44e8b25)
(k 8 18 0x4c6853d2915bc20f80a140ada9d01ed934a140d9625028ba04095ba07041e4737a74d21d94a48069f1300692130f3484adc3a81424b242814ca26695bb680f09817f1b41304c845a123a37085293484a04fa04878088d0491a098103dc0f97f2888494e73651a7100c1e2e01a151adafeb72a5bc8101da44a492144a9979dccb06ff9d149a871352f0e83b2958a74263de74380e1d3ac991d038e5a4840be8c76523905ad2023e0d50ed24703cfa0ee9c5e8d1c41a6a89439f5a4057c0090d52173542932cb2102925a2cd442873eb48144d4420f775a14211d8f849f51206bf2e2527)))
(br 102
(br 159
(k 8 19 0x5c9a7b97024fc4b1faec09aa6fc17f965852c0f941924ee26a9c9207c83e20fec08687e39099d04e535d834924d01d49763f54849dca417368e212150b924e5b09732e1272c1440e581ee275c978e2fa26149b4fb323a12c0f95c9a56e1a2ec080fd0688c4e02874bc2654844b9f8245e0e6f27409294a8342906a54ba6904cb82609d7226ad5095a8509408262b2e1c41a3a39212f07412268342e09972f8282fbf1d83c982fb8661f704c6606bb096d871615d8cc023a3888153979c40d765b96fda81169dcba1a0240c3ae323950344e035844e264f8191c0309291f)
(br 165
(k 7 14 0x1cb9a4032f09024a4b94083ecb1a8e83a1d1f25cd52d8aaf2f0281a0424092901f68b9d11c12078247302352593538233d11c49dcca979d0a83c4b978489d0489d71bf2f0edf42e3a0be5021ab899494846d40855629d2183f9c0502409659ace8a44fe8721229253f)
(br 87
(k 7 18 0x814e8a42e17d4a01ea9955a8b135c9a56e250754aa14484c5f03ac6b41d1941d2c1d10f2f0ac507d41c72120e8b8a51206b7224b197b93493a042160452175dcb81ade6944a9c98126b1b42e091d04b135d949c2bb09970722ea744ce895460e83a12250e6749c841d1483f106fad768485f9171a4a40c396d8056e6d0ea142e29b9271f)
(k 8 14 0x54660683d12298707a0f6b169c42a4a053f73aed022517d6e1f70a9181d174181fed60501a96b107b9c2ad2420142521171984b021534a264c1e94a1562430747e6151f05f17a80c1f793448f56e2d0fa7404589f44f50f85295084253a0f70313a1d250f8f45f03ec854e0ff07cd600c2ed6437214add3a07dac47d50add630e05c7716a132c98745a0e0f4248773948af099d01f107dcf46d03738f87473875423e874ec987a17cca4294ab542429048342e3a42d24927))))
(br 115
(k 7 16 0x796a369cfa3d0e81a1d1c9f53ad6291a9c26b17c1e350f98d7423e04d3a693eb58fa6ab7148751684855c20f148711d8f8b43e62d35b2c8a070f5c994da6914d09f49cbc3ab0cb59e01a26276d0a81a15139690c1d84982866d0bd4fa72d634a9cd67d1a4ea5abe29027090ad0976a1348eecc0d119f42b023e6225)
(k 8 14 0x1f726b0cfa311e8140c14dc4fa4e2f02a8401859f534030283ee62d2178d44a37f9c45e1c7065c85129a93cb97b48d4ee1253035c8e3029a3e8d0c12f46a2c9b2e53268a8ecda3313dc7c45b2d345e6a3a2244a9a0a17881b71f46a941f1d0298c98da3b054be0f3e8f81c0a304fa3a36a047cbc7234876710b128711daf83c7c923083fe3b1d1720a4937996815c924c2857d67894e535fc4091c8f90bd466294d1885e05e3ba2798585ea409345462230da9a318d0bd14744a2de7)))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_br : ClosedState 279 (0x21000580800000000000000000000000000000, 0x58500a00000000000000000000000000000000) :=
  (br 117
(br 146
(br 100
(k 7 11 0x118595ede25273c85e790de2df722746a2585b883f22533298210b3c9bd0a624e81e33658bda4622306242274397cde0e1bc3c668562a76e6dc088b45e3107dabd0e0a8340fb18b7906427981)
(k 8 17 0x1bd5eb361806123119adc0b0a83e040918a050a0a114e8bb42b8a8c9e35250419384a043889426c43ea2ea0c2c4a12537083d6e332320c7b6cc090c4e07118d7a4005d216114283605aa433c88d94332900f6e5b80edec5b92982466812e502330d0d44421b881d1a07989c0c554481338d53a078eb08a06846a01750a8580b319ec6781488cc8609157107bc105804463f6e01ccc150782e046a4a1a97968518b5d4870fd83f206b38494dd2655c9736e2883f7022957))
(br 151
(k 8 16 0xcb0945a1a8d0ba12db5c9384eb70964e08bb85c0d815109d72074184512024085d6e0710b3b28a24086959259542cce175bc3a1a959a2d039956a75508a250c1b24ca2d5d00c9a651445a8d04d98b88807592102f30b59d5e0fba14d928d09dc442d0710a5d024a663a8eabb17a8b2c62d03ec22ef3a90d8a4b272b8426610ab4224f0904372114d01c22eee21b2a2662d3bd080f7088450185dca8c0f512d1a9a56bb8b8659991e27707253502cb21703d586174a312a12e4a10735439981f94d03fd6e315f)
(br 156
(k 8 19 0x14abe33309e5ec7f33691cee330b982176707e54aa17b1d9a81219855ec156e0a8ed6e0f02b6422ae7509c8e77328355c844062a4f84a948e7732b888e01954ee122e0786d07c43e5d27b909c0cc22ffcda0f5302735b96180d3413bb5ece28e11c75653561abd9e0f770b08e33070fdb827d1a5d7c66073b87cc5441a8a99c3e033280735474480f3a8624d8907dd2e0aa55d8c60330844a6bf6488e1131b89a87c2c790e13de09a89f2aa5e0fdb808010f0881c663525)
(br 166
(br 101
(k 6 9 0x2c83fd6607088b5420892c2896a3add021e0380e9725804b410c081c2392662345a510735)
(br 96
(k 7 13 0x1a954b22d00cc2071680e6101cd4039a81b8e285e612787e60708bc80e1f99ab8d99540e97278d58242a8aed7c5ade5d87c6a269ba22072781fe81590d5d46eacda83c2f3d89f2bf408b48c2c5fb7)
(k 8 17 0x2c3cd78b86b7f7776f2672b976a21f99540b11608620fc83ee0a4f1ab885dacbc8966a055bd18ee790598c791ab05c41abab64cec1a117adcb407b815761c4450ebb1a80f987dc96af2f5bacaf96a710185e6a050b705e489ccc9607f3121393d40a4f5f02e31b53b92c07bddbc8ea1103dc8d2f355901f7710681eeb7034bc0a5a2fc79172789ec2abb0310fa85adc0f73780cf2bb3b03ee313caed646a7551070e21657278ea03dc7ccb0fbb041fb5d9c5444d212a84fdb24ae2d330510e33268bc0a060aa66c296073597)))
(k 7 15 0x1159216088a8b9b48e11ccc2f32285a1e6f810c42e0b83cb56e196be2d7b07ac86d2f99b46a0b0a9645d7ce12caf9dc6a613d8bdf8daca258ecb462a2af379029a913194cc2310dabe8119e78583c4f6783d020716978c2155d89e07591687d036e0207982bf0393c46727adc0e51178d4b44ba3250d)))))
(br 99
(br 166
(br 153
(k 7 17 0x851fd64ce17568cc522188c0f36485452330b9de010781c661703f69e7f39b525c0267389d486271fe93f22aefb7934570bcd42c938a58518b388a5928e333502a67551182a69008620fd973fb343ba5948cc742303fa8eb14184718a1c3eede4d2589c2d1dd982f0103ec3a81fa07dc592c6671074a9a807e954ea0e291d9353d021d37)
(br 159
(k 7 15 0x255440aa11984287ecc2e20101fa610b6845f17008bce42397c5dde0105b51fd2e0bf7fde292f12c265f170475f41f781fade0605e0db22d38ce86d28873b37e25466a255711440fd7b179849e01591d8a42ebe18c962e0311804765a1637834161485c02670acb9b46f30e5fc5a3a2752a0fb81c1fa07da845f72553cbe1d37)
(br 165
(k 7 13 0x1f74e97cb235010e83a9d4092ceb2e7f074a7028d405970ec58af40acd4e7f07e9786a6e2f10bc4e0be502030ec1f14b0fa89697b52a89d83619748c2c0192c02162f0e8dca4510b4a2eb059f90a8b3925cfe0f98752ce24a388ba712fd92c27707cd2c272eb24aa8e0589)
(br 177
(k 8 14 0x3b029a82b2a03039bcd2ef231d89f2eafd92849e9d004e2aa1c95aa1d9232850e710e8cf2e01af1c5120b7e008026e7b3a946141e01250a30a9e3b0e8a1515a99c151d9728414b45f8ab427ce855a9647278bf15a91ebcb39d004de0c0303f4032f06a3d8bc02b21f55a92e462591ca42c4f6f0e40a2e0b4760e07e81f301375f09d6798dc1e1a80ac47fa1d0746a9719e74354707e8e23b2c89f3a0508cb23b010e2aa0ffcb9443bde4e9ec351c86a76590fa92e9fb530cba463d8e45c2c71288042a0a84d1a463b4b81f61d258b)
(k 8 15 0x3b84c392888c5b425ab6455a138a24bede0fea390eb1ad4aa408b52abf23148582fb9984d021d009b81d578a466c91fad6340e82e056a8919cea3b2d38b258c7101250161d0765c4cd2778b22caf77198aede97119c9c44bd3aa9447738838ec8c763fa3b0cee6f40d0986b2163fafd420b6188d6238942cd8308efd16de61b2506673a204ce6128cb9fc0c16833b3378b804ce295acb8230b0b9ecd277469bc4afe75b24da51a11d25cfe7b3a83a514e9dc8f160381f32272c4cbc074bd09c4d432cde5541b0e14d342132f80275388ec5f735374b)))))
(br 156
(k 8 17 0x4541a136a4da0adf86d717b228ce7eba0ec5ecf61a5c9e7130bd9ba1fea64f6d90a9f858713c9b5ec5c3f8d2794ecb8d99707c49dc714f3ad28e73b0711c663098a26847b1c543126aa207f30d5ed2ecf517108e6d3babdc4c23a8e26a971dbd8fe369dd9251cf3f20e84270f0b375323b2886a9727b3dc4eb38a5ded93ce0d4c24f03a8b347e07a9ec5c1477078a207ec026a0f57a381e2a3fce807c6d4e352af36c6944fe269d2389a533c835148913878b82a6d0bd0e14d849b2e951aa886a1a87edec078878ee62c900858e802ddd864dd90a91a5153b8c48162291c174a1d3a8ef24af13fd2e024a09e840fb9a823470b84c3abf7937)
(br 146
(k 6 12 0x129c4ce591ace814a173825973c9640459856cc097c9fe5d2f94c5a435aba46e3f8ccde9d5f9199c592f8146e0b0d31)
(br 151
(k 8 17 0xa27b0d0de623115dc6221c48a201cf1b8952e51757494e4f07dc6201591c4b22d1a8dc02761aaa8ee653080d3e461616a7e71019650c3a8d11e4a6828b283ee4a373b80c51008f637129c52e51751ececb20b5446e46161fe49984605a62830fbb243b2c808581628afd2c7b310d81324021c874020d0fc90a0112b25d435648054eb2da2cc8c166f3b80c449c80c66715546886098cdaa46b51440c555380fd53b345a2297decc23d544ca3916a9d840d0591686243f2680613319d4b287921b9663733694b03faa8b080b972ce244cfe770dcfc28a0c87b22d393117)
(br 121
(k 8 16 0x2bc8e178f385ff00a14bc1a0691ca62e8a929bc0690c2a5d533bb0c062d41a725d4b0b0943a51468a3060179c1aa127b9ec37fa35c5b28508a151d1d9d40b930254b2c8a3fd0504c1eee3fb88c5fa98c061625178033938aa4cf511ecbe714b98428899dcca3b125481a8e3891c16ee976964a580651079a52e611ca9e252c4b1780ed4253d86abd346964bc8b82f98d4a605b4bb85e0213428c3509bcc141717af80b92da144d2a103c5ba15539ca341703ddba0a9b4f6720a9ec8ea23a83ee284ce7fb39431dec846ac9d42a3b511c94e75175f05c1fb3d8177b1d0ec79178a8f2a11723a15451ae2c931)
(k 8 15 0x3378d46e2f4280537a989d122e668a27b178dcb4c447c8974d07a044f162f09c6add079b8752cb3db49731409e44c05b212ea2396da598c1b122bd7241f7170079c94596478625d421b0a4b80b26044b80b25b407f22d85b34b81f62744a6929860d079341989b78cc4e4d1881a5a7b232040d2898934542fa9b4c226c68f207dd12791306a882611bc9bc068945015121e2e46b646233449341a1f90cc1acf2e0771381ee260d8901e4ecd05648b896c96d269a887a102d4b130693624a5268a64d8dc9251d))))))
(br 93
(br 155
(k 8 18 0xfcc2d825bb9cbe6371d2160f2cb9c2f15354b9bcee0aa6ecd738bcb22af232adcde5b93a146e2f30c6e1785c16972d239bcc4296dc6e4e138dc1e473b9a8c4de054b808685d178dc9c339f83c0c3f770557735108ee1dd08d414a2210f8df7c212887c0c9c271b8063e214d0eca2210f9885873809741bcdbe1f3052710b0c3766bc9ceee1087cee6226189e51ca417b9d9a692e81c5447203820f8865cbedb508b54c9ecc7ce65d087f2350527154280b378685e2835f98ca8de37a44b2bf27000a8b88dc42160d4d0bfa1f8593562c3318a426ee179d)
(br 115
(k 8 16 0x2e8d09c242647e620f0d649e423b4c1a138c41a2a58a748c3f242b259c241c4703f57c7e1213ceb249db717cc42611867c119c1f53b039d446bb09790106fd21c556a67093c98c069199c16632a183c26110ac9308bc2774da026683aa8859e03c09c1fa8511cec0f2322848a5e44d35016c8afb951f11cdfb30a4db42c34584c4218c1299368ee1411e5abc049c04abc433a8b2383ee9ac925)
(br 187
(k 8 15 0xd4c2870152f070d05969279d3784e139140f9698a80e3577239485e451088c8e3091ca53a6f170d4421cb4b0c0a971c40f0bec3f51b42d662f923c4851c954426f2f0a4460597c5a1f4ab885f883e4462e1e5142b048e2103ec4f50f978a761af92e670f8b69270901a31f788c2cb30beeaf32f97b9c2e13a381ce78bc242e0d2381a71076f3102c1e770fc0b014b83d8432b09481fc8e54ed2559d4d)
(br 91
(k 8 19 0x45acd3a293b8da09149c45a1dd1d3a8b2564d084c0964a74e26a054b865391489484026b3c101f2161237dbd7837c583fa12b747091168042ca2d20542807041f6a1488b48f1389a8495eda295b9deb45f3780b1a9bc24ca1752add1f7c4a8d426749c9d0983c2aad148267710c8b7f0c01026022a1084d5aee856481a80898ee1ada0844c2d13884de1a2e1b402470b9dc5ea235108e24a52a611d222d008bc5f2ecd2778b23a886aaa210911ca5e44ea545b5adf2ccee7957984c535999e17b8ce39efdf0bcb5934e026530685c1f6c953e7b9ce20dfeb2c9388bdce4210cb83e42308cba1709648a4267906a38ee397381a9d0b9450ae72d2a8de6716f31)
(k 8 16 0x8b392a91ca2351546b2e28964169739ce26a02210260b25c346f471098ca8b7010c65561b784c0ba3adc432212678045a5f7391cc40036ea61087cc4a56220cc654f209c876a635883ee2849c17b30b12243273cd784812c50b47e7422f9804cab7270a412f21706a3803e4e4b22d328049c2e0b68452ef3ad3be03f972cb7abc8e350906f471098ca86a520722d6f3110ce823314b847ef33a2dc2f6014bdaa45461f169647e4e910ba5c2d76121e52ea12fd28257628c9d2e0a2133948ef3ad35a25)))))
(br 114
(br 153
(k 6 13 0x451705c01631519934330ac091c746e5f0074d4389c0f22df198ecb90e3b0381ee4208e138b17b081c4f907ecd411854de17af8084d1a712b874dc247706a2e12ed0a8266e4729)
(br 159
(k 7 12 0x5f460e334bc0e61016c851d0884a369a70081e74e406949859216130241a132f0b909326cb242cde17971b8e8a3349ec12151db083e60e9781d44293891c068a8265223007242c539f9c285391705)
(br 165
(k 7 11 0x57ea048e3711c5e23408dc1b8a91d02021a0be028b390e9440a23f44b2f6591630978ecdcd42430cbcc8fc66672153866cb052f803e26165035c979a84e6e526e97de8cce0fb9b9a9c4c25f06107b89d166b2e699d)
(br 87
(k 7 14 0x2b452068472fb80c260d291443b6e4e08ec935291c806a913b2474862e42835513480b25b427cd44210d789accde01cd4068e1a8854e15d0e6a5f1c9a40c830e9b9384806891b899a4de01ce43a371a9384b24095681d0b00c249c8e0d769481b720684caec904975b52c04cba154e0123c082370b250a43170540d21bbc0d92da8153)
(k 7 15 0x2db41a6f0ffe1ffc6a671d069bc8685171bc02852ec0a2c5b85cce330483a8ceb5f06e12a5148069c33368a59f3a17dc47ea1068153f3397c6a1221f781ee4325a84121604a15bd16da038143a671440e43259a8b82e05f788c072247402354b3313eef18c5466cf0b0d2130199ca50a2ec34e834df732e4ecd)))))
(br 120
(br 101
(k 5 9 0x89534e8bc53d0a2d92960ff325d21a0bdebcc9094d324bd43023501396af37)
(k 8 18 0x134eec125aec26333ca254e71438b4259c4bcf23b659a80f11aadc62179d85e388769397972f3466ab7510c414a4872841f7098de62c92f132b712d3462712f3bab6245186d5351935842ffa5ae4bdbe1c5423f35cbc9a8e806a04c45e72050b28702848cc0a4bd459aa72dd640a6265165e47c6b2a0813b9883773a2cdad24e72cfa70dc370f99aa1e74134d6243889d426b3a814a807b9a8485a8b853487150b082f72408257200c5c350ab76e4131229e49780958a75bec20340ae61cd23aa70330935539d4429e4c62709329d94c3ac934a2c7c2bfcd21f993934438e8b50a1a63409752a430cd02128b0597))
(br 102
(br 159
(br 91
(k 6 12 0x1485c2ac3049b4ee32d723f93794207b9bc1f6865d298242a01f74272131718207bec979e6fc6d0482e2a0d3b81ee2f3783e4179e40613d4ea07bb09422f3481ee4f7bf1985e7904a752a992d97)
(br 151
(k 4 7 0x7b813893b529652c430688d35844e77)
(br 103
(k 7 14 0x1e7153693412775094b6c7eb1219b47b0a42c24e914cab88122e0d0be6993087412a13d8043e95bf182e2a504d2a4740f38b22f061ff5ce07b85c765a14a548e2244ed291146d207f80ff3b3ae587e6610b11e842e135f)
(k 8 17 0x792244c1a3a509489607b8a41aa1952642e03dc9a07c92c17b934d2b04695cd0cb87939ce2762d608041fe03256045f1f984bbd8045a0d9512ae20d5b85d42be2dc2ef6013905de5a41dcb964751689e20f99c4b2c1951647452c23e2dcdebe0f898e4f23c8066f5f0f26f5f0110a5c2532258711725c54213b4c9644c590d1d09cdeb906942678a44961f984cdebe3a90a5e542f9804132857c1341ab65e94271f290bfb0bb7b2d460245201470bb4d28fe6756589ae27b6c94d5aa33ca849502c248e0d694b17c2f91c1b2ad206238166f6cac4da269905d07d91c2e541a4d817f2f))))
(br 153
(k 8 13 0xbc8c8a0f2921a544d4891c474894cba7381ddca400999be545417b0c0f728b04507dca43a462e0387ddc4c054666f1d008b48d0a958103b00c09ddfdbe1517c2a01458fe5e0e08c525e951699677070082e5d81149790f9633238043ee1ff0cd0e4d2c4466f3081d2c0b4bd0f2e0151c0dd88725afd622fc50d25e613d8b9bc278b038e88e0bd1d0e330709b2e074b3509)
(br 165
(k 8 18 0x154083ee1f2385e8b3787c6a2f87c0a27449726a021a07c02770b238d45f03dc3f51f814720042cba17cbda40b7e02e1818ee05008021ac342dc8d92f32c1a0a1f1cc0bf81daf0591c2feb0d84d2055f0540f30f428fc7277036583a7f0280472711fc08c16125c1e62f87cee25c7c3a0f33b0fcbeb2354b090cc8ea30c2210f85824ee30a38126a9612296470aabd84970990b6507b9a8fc6606198fc01097cb6509d7c7e0a65bb85dc9480ec1ab16104a5ae44607be589c23973282f91aa2d024ea8997614b658061fa8841f73bdc9a9a67401f12907c9161a169d58a141247168af4ba748c3f1c80a1403ece47e13023525)
(br 177
(k 8 17 0x2143a012140237ba841eb48507424a129839b52c18237baf838ec243fa8745d12295788e6f1f1081912010fa850a21b900a12890a8023f224142c01624a41a4558a5694051d4e8e71793dc0a8b16a848b9d072950aa1215420e9d07b8128b17a1c762d0bfe8577874df48914baeb1148c85751d84835090e8b8a41ee060fa55660701c06350556b7cba0329598541a33588b624c301c5a5f0f8d454293337834050a429b4433b732e10a5c1fcc491c03f646175f1087f2e4712e0a071787c8e522c41f52c84842672a160463b972c884245d1cb0c2f2c884265405109c45e1f290306652b101abd2ea110a548f4a6c9332e008f947963a9d69)
(k 8 16 0xf73481eb4ba25228a92c3081fe378f8081c0a856d168460306603e1428144c2a2e05447d2034692cde2525614250f80c08be7f4488421af5981cd5127f5989442ad4b458290e84c5c0b019bcba12b1475b8268504c426f50b6add2b720beeb39712a154bb3dc060fbb65fc090e8e68409218113fa1fc8ce32e590a8e43e7f0142c084fd84ff0d0e918d97f068e5a50a2e098b21a054340db4213f8cad27083fa6523548717f1a8094801afdb245291521ac49712a65e9d)))))
(br 153
(k 8 14 0x5604278240bd91451b3f04740fce34d24d304d25ecf19a5da49a355c9725e3f8a09ae2535c83c3bcf1f2fb787b1ab2c5a5f03979fce47e0d4351d2c84715e9a960ff1f0929c581337b88ecee3907cc0fd3adc81ee6a693d8ff9c0fd59a34620f9a8c5e4d308471987dd665a122909607a8cc3107dc66276911e1c67883ee6f2f090c502439c59e672a23949026797898f8ea8d429346611ee37a684a546665393537)
(br 159
(k 7 13 0xc1bf1393dc5a518ed065f31a74ff4e6681cbc60979dc74199c52a161bd7c0b951c9ecbc692f8cedc7cc948b4b2c3f35f1d4f67e0ff4e5320f9382a4316c48131514cb8f62901652a50e84e5d9a95e7050670aacd02990583f45ede1313d396874691f37)
(br 165
(k 8 18 0xc151a653e7104b2c2f31687f17ab0ae51a330ef722f45984d41da755e2d51d386b165f678be352f390be294c85e63366a5da46283eefea70b4120d9761658970b00327a9147216857f068b6e40491c1ac9cb4babd4f024bc58288e17b48d4352f814a6330bda40c71378bee516078e6047c388b41aaf239dd1609429f8e43888e0dcb17bf87e6702c253b2f024a13807e9387ccbe1f98bd96348cc7c5203576a5b30961f270f9abc942308c120d03dc943f313dc520340d21ac446c948929be742a035c87cc5e6a1d37)
(k 8 19 0xf9a74669db313dcee834586e9db7368cc5fb939a7438a401fb2f981c2e9d1647052c8742328c0f1168134e750b0e8be6719b88dc7c09149a4e2e737a2c6d0bd46ab90d299b93282f56d21852662de704612358b050a4695cb89bc7cad2503f1297c54a4866f4590e71324146f1f12b68716492856054e5cc1114e20930bfae42930cb8c26a5bae50207390d4dc4a0786703f47cb21d1a81d2e1229c13150387dc8be3504c1a590f4bb68a44a4e1840e7787c72070364b690c3fd6a9d6607b72ccfe150347cf63981532f))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_bb : ClosedState 279 (0x21000580000000000000000000000000000000, 0x58500a00800000000000000000000000000000) :=
  (br 98
(br 106
(br 120
(k 8 17 0x2fcb21117962db5b8bfd558adc6fb0fcad45bae53d0e354b85eab27d2256e321e05e7b21fb81e27d3d8681a97c5f4b1a90691dba0dd62914d0be2f2495bcf8624d5bdf87d17965ad120554802d59e6e49b7e2febc9f531866c56e1e2a07ef7e331d65f15280f18d388bea33635b8ee89098547935a5c6a2629a3846a9815297c481590a83cc27e9b22a5f50efb20d1bec4fd0adb878b82e0cda80fad898d6e950bdc5b83ea63eb1c82fc83ea5eb731aca5c8d6a2f10681f523ec0a3534d7e4701aa41fc93f51ab73898c5c2fcda83c40511abc1311a922fe89c9ab70f02e716281bcdf98c6604556f2131c9256eee0bebd63746924e3622a1202eb2b77b17e497278265e695b9e463170a84b6cfaddc9)
(br 123
(br 93
(k 7 18 0x928f152244e230f1220115078ec3409bb8de932a079e95a919d01e63235a89fa670722789199c1e2459164913589df0c26913489c4a774bade54c6006fc2f50f151a7826313e4c269449d848e7b52c863011509f27a73bb92b2372037644f91db6c891504c4e6ee73e988726707e431a341e20fcdf83183ccee263b8a848ee233787fd3eade257233f38543c5c65c9)
(k 8 16 0x964adc061518863866705c12611db484b39ddc5d86b95b878330c83ecde179f4e21933c38440b36079a41f8984b3ba4a8c6ec317d09eac20fd0fc4d29507e2cedd07e26729e483e1c8907dc0dee1f73100a2592a6cd05402190b8241f70fc87ee193880592389f59f4c1fa119ce02890f110fa17334a82cb8dc37b08ec231e6c65c194b3e97607f92f4607d964bb0f88338083ee17acb9f74c1fa0f260cb8a99a76027d0f004626164a99920785adc311eadc0d81184f6137e73adc7b0940a59861393eca4b671ca54f2408c44e3d3cbebb838cb999e5869530d892e711c80b48f85e7b4bb04eea5294c22f0fb8ec8d1d8bca7920525))
(br 100
(k 0 0 0x0)
(br 115
(k 8 18 0x9f7188c97d115e8ec1f911a222fd5a57ac91d8c4045fb82ac90ce3930b484a341e9a5e45eb90f010b867008782464b388d4b1e8d116b16e471709fe614a9e5a4271e53e07e8aee87e413ee8c91ace63589ba769d0905c01fe27b25cca9b295797387e4150b8245fea76359c4e849e4edac150b9ac090a85c4e6cb581215069848c6b3b1318c07090b91de40691ba56a679531134c103bc8772a0ef044f973b398405e69503a84d62ae72788be31a0203ec123d05ea03929e0af707eb59c45eb5a742f98b9344f984b3476c94f25)
(k 7 13 0x9e20f12dc62b90b87e42f8bb9ad6e1ec90bb38ed629e4b0a52948c3c3f2079f56a71156491a205dd2e1bf54ad66902878b8e4c22205ea09afcc3833e062694ecfe08589a2e4682e4d3ba056ed225c949f121e320331a3b1c99d4a1ec901)))))
(br 115
(br 146
(br 172
(k 8 18 0x2198da44fa878c68147abd8c2f507e9f43f70fc48131825a41e6e87e22bd846a7d1a41c4b5a5bc8c684679468c26b038780f283b0f990630fb8040f72091ac01588498e4448a34ba12d301cd601b923bca7807dca04f3ca991e427e878ec04bc038048e662f3784a010d6013f178ecfba6478103d1a01178068109bc8268e12220920fb30d5ec52eb784a04c6b94883e01cfa8d5a8445fda724404cce548c084c17f2a9ee5e42ebcabcb306ac4760f4934811069f74e04d3b96bab)
(k 8 19 0x8ba19b4c8762123e8687faa50f502990080fbc09bc75f2a96dc021e27ccba430ff4241e60b0f4b105804241a1f509233349e48e4300888bd1a01348029e57004ef5427876025f90fa93ebf0becae0bed7eb39169d8848e54b08f5af2492c1f51d8491c676e4780269974afaa3b588482c662976c3fb0bec127d0d3109e4a1daf49e69013d2308fa4005ca1f6e518256b7287834028581652dc5f98b0c66048cc1d320f078a944a3db5004b7618863b00ba67cc4ca3d07e63134a6402478116a0d219aedd02010f0926f18dfa140f46ae9c48610d75aa760fa8041f90967))
(br 151
(br 164
(k 7 13 0x9ab4681372ad6981c67ca1304c1b7ac61e82639ab72824be33230ce0d6f098f434a345ed7562f5ad0e3581fe71469286f07e83888d30b118121a43e54b0460d2058cba8de52b8e504b1a780734b5d58fa5f227293c5f18dac0fb048359cc405a593c628d4d)
(k 8 18 0x48f233381a932cf6a0fc994469a861f4cd7a312790d8cbd179350219086669140a643d1388c449e4d5e9296a3e8c838c42710cf5220c8ed3462811180858464b3182bc898c86d3e50760fa8f574c6576991804cc2f9197b529a7280604914085f008fe7d020b6f13c5e694082dac4e621a8d142855394e662bece413de9aba86a128040f30690d2c21938f46a6600af9182710d34d4c2391a433a772838049e2693d7c64039a4d448d5998bc9e5f089d827e868cd866fb53aaa42f75692476c99f0c435358690f4c279d4275d69da83ea3b630764e498d6709))
(br 101
(k 8 15 0x3f108d7ac9429ac55a7af46627aed7a021b6e5588d03fc456e03fc1a631fa7af5ac0f05416bd63e518e15922e1ac1e671235926b428ea03861821f16b42b2403569119a851103f2575083c8f07ba8051ac7cb020769627e51181e9e354c899c1124fc460f014d1c402a12682fb87fb421f55ba8bac3138041f927dd51ace5e9d457c97aea3aa7b07641f8ab49e8d009d59c4c8d234ed6a01e762630b87faea1da481c2ebd1107e49e756701e6021e5d80fc99d2d62a70794f1a57112845dde83ee7124d897aa1a733ba875ab0fcd762ed9d4e2233de8099803e60ebb1fb83f2ce07e53c07b9c404ae7e01f333f2a9c3f314f0a67bd753509)
(br 96
(br 181
(k 7 14 0xaf6760a341fa51ba9020948adc620259f4cce3b0584ae467815b87ac462b907fa8cce8d5bba85f92f6b102f204b383f4ea8d0bcd6ed63ac381e3b3a888c47c03c1fa223a988f57d7a17c46c907e83b612345e61f85e60ff6b032120f02a9109079d88c0ef2324120b21e19c492bd3d4f)
(br 166
(k 8 16 0x3cc2a60a343c8f6148632598a82ed43103e40722608fee1fba348c6087ebf2f88a83eab088c88ccfa60359c4693ac41a325e8d679913b1e407fa347f6c3152191c1f03d4724617d83421db59846b3fd369044c22bd84272f5f08c4b434891de42fa8454e150bd45e613929ca7153f4d0466707885f124adc3c83fa271274d5a5f11855b1b7e6323582322a2448d5f30ea83fd548d24f9151183427bd882cce761e374548e4311c86763d0388c853381e28d03e6b310de47b7603f42f56b0388d7c6734cbe2a924b0d677e630cadc540f996e2f33c984ce76070f00ff35b3a141f93f4f07f0a0f058ed926775)
(k 6 11 0x23b4816154d3193c35988bc3318b49d8548e231eb95343581d7d3d03820c60f12f884d151e89f6e81673f30d72218eccb6e810f)))
(k 8 17 0x3f98cc8e853586343608fc1e2eb104e330bf28bc1e6b4cdc89e2dd32131f85c469ede6909eb862711f261889a5acc46335b34c4961707cc1fadd0fc403dc9cc61e13e4e6301b344f76b690e26707e9a41ec31380fb13eed26725b357c0f07ee6707e8a92718b4b58e205c462fae987e69c440f03f20f983f46b69338d6a73388c685f908b340fb5d805fe67d3078ac51a0fd1d8678d0f0c5a5ac12c1fa0f11bfcd273562fa84228f1a8e5765e1a80f46f283ee3107b90a35392344576322ac2f898c5c1e28d0793164aac7e28d670d2ce7142ac51a07a37751e1f92344f5336ed8235230d4f2c1194f09)))))
(br 118
(br 102
(k 7 16 0x2dc2471951283d21c0fdbb13b882c5f501012955dab41e2278149533fc6f30589d5ad6bb12936fc9f5c1017381224a066c624add8944ee25f109b360100a358b5881ee5d3882fcb65d6169d5d8d43ea12066099b39c041e6b95b878c5d41f98861e8fcc7538bacc6750a15e2719713c44a070902f50c44a4f1a5176a32792a47ac2a390d17)
(br 101
(k 7 16 0x49341fe379347b0207e5844a87e4b271573352e0707b252a8511fa4d0bce149a496c90c241f907b259c975d94a73b245f10fc83cc470482c0fc87839345c269eaecaec925c3f22a224d81c0a9713624d6c95bcc8670bb0592b72697dc8503f59a6103f9a245c1e4d61eb13415094a8881e0e1f902e4d0fc8fcc6b9b4f03d2a7102592ce3d99d76476093c9a711501)
(k 8 19 0x5f1024c131953341c0d0f4241f6e038b80f133be8d233be9866c338af3a78d27d26d2a9e8745ab83a99c241a150585d13427b0d6751ac1c243a83f21285409ae6d3b16e71110ece75428238aa7486754f18af6dc0256e4d1567429d62c15e70125cf6a507833cb9886f12487e41ee0713d9a07529bdc7b33a540e0f7d3882f53a9c41f99be54c81124a547a2a1477a439b31a9ed42462497532b253214e0f761808e41f904826da995033651cb805d4b2160861336135c806d5d6eab1254ae99008aa1592597107a0f44f369a496484c0e091a8a82fa9248501091aba936b3163aa8c8115f2ea51accd81d92fa25c0e47078c4249a2ee705)))
(br 117
(br 151
(k 8 20 0x21ca85ea5f1982985ca88617354381d1a0f707ee07ee6a5f17a809479bac3f764a5635c40901d726a01c6b914b82c25732a4d40978c963139340381fe490d268f57c17992dd6672341ccc058fc51b2afa268862e335d49a97092cdd6231ed5a0542111799242f883ec4e248462400a3445340e665681c7717a4e43490901623ab248440e6625d5c9e533d02606549735250ab0f894c9e7a19bb8966301a1c7a4d4309e0e17a9240719f067c77189347a861a3e8867d35007bbeb065d7c02164384b17a1da43f3039a80e8701d0f126603dcd2be12320441c170441d8207d8fc40235a94f6075f0950a2f89c654012324e0f726d1a25753551)
(br 146
(br 157
(k 7 14 0x761a1511876d90fc10ca15ad18ad41e2307c40f3a88c042c2316a162307a59e84f178048d6a7500fb8bcc051a4b3ab385f13aa35f4750b0bc6f307251a51a9707fc50b4a5d1a7603de8c4f540a5cece269759ec7c3d853aa891a0790c6631b51f41e165c8160f4b3d59)
(k 8 18 0xd5f402662a6f178332eb548d6a592181e88b049e615eb780bb51d99d2c5d3ac7c35750aa8816846983ea913b33ad485590270324845bc55c42701f1598fd415b50890c7a0b4907f2c307f401b3088f4cc3385eb823a99d7e7a0b01d652c94350282f9a5abd6407d816b5250350a8d59493c97848b228c1e4ec3008d37ec171059f56a3ee983c023e3e83d640b69a88a83e231857d6ad49c96632c8595e4b31ad4b215716183f37d3d48dc96a1fd4bc59710ffeb50289eb25328859885d07c4342f756a457e4b879c425094341fc61780a669647f2fa0633801e9df97f28f488a82a12175222788a99c3f0437e9e8316f1e83e2911d41eb2530b81))
(br 141
(br 163
(k 6 12 0x1f2c9bb436617ea1c1f703ed2e3d611a40fb046167a47330472517d42e1e0184b38510f048190308944548ea579)
(br 159
(k 6 8 0xc85cb5671457c2fdb7de46612089240c91c5ef2b3031507ca2a2a503f52c2a288157cee330b)
(br 166
(k 8 14 0xbe1f358bcb2f20b6f5e83c46061a91598144a75288379a8af8de3d1aa0c061e770bac50cef88c5ef28e489dc06860f6f98c225f7906b0c1e060780d061601d31e8c5790b8944fd6b14f5228302e224e8e0f4945d0b0080d064666138a2be2309c46250894416663782dba1e7749079751ab040fd34d0876a259018614b8d582671f2cb35c438a5c9f46eebacae7561668ce1f28c38a20e323058461072c89f3d4b90d82ce35254b)
(k 7 16 0x23cdc4fadd008a232662a4b378bc1101e6bf579dc3e211a180e0789c4272981e2f61994c0f10f1ecc2d319834a6a212ded7eb506a1858d325b6c46c267699bc94be2599a18434b5a94c46169101459a502c44a21e8e0f6ac22471517))))
(br 166
(br 97
(k 7 14 0x1847cb2511c5d4289c4be8750b49bc518d23f582670fcdc41f36e84d1f3a99c65845e0bc2f6f69934ce060f79719d462f028516b1981f94683e667756102a923f305e752c99d0a920f72525c46078889191781e25107b8b2d6dd07)
(br 153
(k 5 11 0xe2172c9445e05e60f3593cea231f288bc0459a387dc0d83d60c5bc660f7192cb74d61107)
(br 125
(k 5 12 0x288851928844d602428be66707b741f35b8cc1ee4f5928cb942173749e6b590540b175107)
(k 8 16 0xb85fe196e804067b1d98207f8d9c1a13d9ac7c4fba5d6add071ec8d97186ba41b1a7c1a7a25c64e23b030ef059c59225660fb8b8226771186dc05a11bab2c13398458a84e37a38823c133acd859a963e183a6e2ab05970620fc7040788580fadba07b84407b832971f8985441c1ed586389304a20b0bcd2e4e3091ca27aab0f988e3d772ac112493a447b6230d2e512b9e851070b60a592912c30581c438462517982a14ceea51013315f6751d85f117d432dd3aac8147519aea9720556498d5908944940b1785c2ab53354647d928a342bd69713d465ba374d63bd9590701e287278640b5b8145e60223c476590a80c0d2e8046981b045464970a9740f117670f))))
(k 8 12 0xde207ce24a6572d454024f0be607e4ea7164858ee2a07c419a19ed1a35713d1702c2a4905c2ace331e817ab8c8ed30799243e0447489444e138a81fb81e2fa0c85544510f1703c7d1383c5e3251b70a2a103f4d6c219e84a62886624cc4e6219aac05a1a59d6a20f17e7827d35078cc49475ac48f4430b4b4d124ab6109c2f491e878cedc970c8a64b26b38cca20bca21f10f81250078b3cf8665f058663c5ea683f6e4f433d8a503c5bb6e810f2154aa2021a79)))))
(br 120
(br 108
(k 7 17 0x3dcc28d3540aac28c2a9cc271114389ac31353d5631069353084cba66744911a710ab0aec3f903dc7659a34b89a610fb849a8bc75a8c241add6683ee978740aaca107dcc66c112741a4f17a8a25d83f207ba36f4248cd3a3d06b081ee819b1393d561991c6a1f74b8480906b09342a4f1789d2e135252e0f705f7622b78925)
(k 8 14 0x1f983ee5e6a112885f305e1f02850485da19887a9a28a84c2129e2490bce144249a5e7d3509e2593a85e130f3615f2870883f52897adc26741140a1c3da781e28555db8597b2f28ca80f142b046a05e2a062361138c20d470aaac7a2e1ca8466624b899a14b8792ea3020185e078a5ceac21aa5ccc0fd684062f39099b0b2fa4b8d53661751ce3b81991843509409d4bc948125cbc7a331d6124a719505))
(br 109
(br 122
(k 7 12 0xc9428889d6e512689fb18c5d0208c2c711c8a99c218a92de4d416a70a99c462e118475a4733c0b483b55c08630fa83c5dac4b888cc9a5f90c8e2a05d7e1526b08cc2cc43917d4f667859b)
(br 125
(k 7 18 0xb28adcb20c5848521b481e4c3621f75396669bb1909a1f733a9e2c16711110a07b89669ad698c81e21511837e83e61f7539da8cb8470a888c406b95b8c18521935a60f468c82ca2235bb485156a140d6e0f719d1a07e476670ac5976e20b110911eec118add7226022deb41f15a91cf201846a2b5313e80ab8848c41f71195)
(br 146
(k 6 13 0x8d27d1d82ddc0a0115b9016fa623ec096a122d42c1f74092815338ec0f07fc04d3827506843693a8ec153a88c042cdb4b8550275bbb7)
(br 141
(k 7 15 0x1f432851e92cde01f7135e8f416d60342c2ad271028b80b13348cc7a0a80c3c57c84c6607d8f4bb308f4643d1ffcde4a69c3009e4b2176f03ec4e330f42e96a7348941e600c3c250b99de84807d8880cd27d02dc4d60d81)
(k 8 16 0x10c5e6666b04e6fb735ae4547a794088ff5b80d021e3d8ec1e1a3394e6bc30ed6e0b0f19cf26b692dd3cea34983a617a9763d07dc3c693a85ea9f4693c3aec8ecba1e0f30667ff1e81f6185a45f33381f6a719c301e4b3a8bde85dc34f858541a3d119989c152e8ec3c33857044ede5c0ba593c2616a595db781f63dc30cc9f9703ec7b6f165b83ddec2406b58141e809850b6ec901e333d07ff333099c1f71ee181e132cc7a676e21476013a9983cd60fc59ef424b303efb2678125)))))
(br 125
(k 8 14 0xdee6925a34a20f2746aecc234a6944d4620c77576514f11a672d4ef103f69c3ee0b10e27b87dd6689539a6ec44298d29a335bcbb0c378a78d2c32b65cc6742f5022bb171849230a690a974692d440ae0bad420fb99d2f0e4f04d249841f3bb42a9ca21f711092ed2e2f2881526a34a249090991c162217a98cd936495b84d4e670315c9a706ec43670ce130a9e8d03b66a34241b76670716909851101)
(k 8 15 0x26c4add02779d27a6c624c8098c408c66c0bd50c04a269151a4974d88e4a86511704b03d48f125340adc9a4a690f1a512d929e1415188ec42f58469c890792d1a2259c27bc2a9c440b13d58218dd9841e5c2462ab42406b9188a319c246376c142cb81a04a1b9d0a3b34d380804b382cfaa746aee5cc30cc1217a70cc132e0f3a3041f7008034e973a85ea1200779138487dc5c7b366091aa7090f43ee9714c090ab9d9d8202070279d24b0d820fb83f40fb1e9987a2612658525ab))))))))
(br 175
(br 91
(br 121
(k 8 20 0xe7609c402620f13f612b90b869a5ac417294a4121531052153100c266dad0ea204929e40b81e2b1ed77b24a95cac81263149280425510b0a412288b99a6b7103146cd4698c956271a509704fc0a80c5e013784a94a5288fd0e2eb95b8785c8fe56eb2ce42a9476015cb09e4515c9af28120300a64098342e090aa8816b77385404c48b79089cf288584c2a0d5083f918a6c6aaf170de6514d92c4a131a849e444e4288ba2cf209188090f99dc3ea59e4ee7283c1f34601012961c808546a77491e62cbf20c3caa93b8b9e40b0b9a6e4609df96dc91729e49613a605d94090aa49de24150b896131d5ca693509710546a0fb119)
(br 117
(br 166
(k 7 18 0x2e80dd34693cdc16171786b38a3592024f669ad9a8d3721476de2f0585cf64f02c9ee2eb551109c218585406023f0519c940b1ac6a2e248d42a4aa23740fd35e6814771f8589207e9ac0c05279e43ee03eee22506b74a26ab200834624b3b90c079974ce15244ba0f0a9bd0e0503668d21b1e2719)
(k 8 19 0x27a829c49ac1f1b725acc25b585e4b21aa4a30b0d54d7c5cdd088fcee6f248590f8b581f2621a27079e41b8fcc1fd018bc058be4a627759e47d478c47ecd371109f6635139ac378a244e6b7d1792ae4eb0958253198546a490f99b27e53679dfb72c3580c9e07883cf62e15199388aaa058087ff315100f28b29249fe0943e68518b34efb2711dc02318f191ec770b14a1e4501938ca0f0cc482948060f1f432199e5bb3e328583c8a526f10cee156e8ca0fd045bc2fd01f424e1443cce08af985ac66179c4326a2e0a5240f9185acde79319b))
(br 115
(k 8 17 0x43068d202bd2f4d2138caf2cb5c808e9d4790fcba8d349d45262549bc4e8b155e41488de55ead4589c4c2443048fc718d459d45c442484b3c8889ccca4191fcde522bd0ce98045e2738811179397cc24479dc8320c954248b0d173500fcfe24e6b25aa426cd093a83f79058d41557939485c457c334c44e0911308056e2e56e290bb083f2cd138eb84315e802e2cd194f1c53209096260d1483e6717687e12c911025929eb125)
(br 108
(k 6 13 0xa519c5b3421892db3125303b30a1e3c9212b93c94c010482ca4d407e90cf22910c24e2d94f096269b2784536270f992c5105bb804a572b710d1a628be7)
(br 122
(k 6 11 0x9b0fcc02995c9a93c2ea2c905cd60a08928625c8c4540f1986b1130f58d43e88b883fd358cc6a02521a9d803c472221ca78c764c235171d)
(br 106
(k 6 13 0x51161212a96e88c5c492918d080531892987dcb3c812316da94e4c23b6b0222e0bc58bcd56e0a824de011ca951617364f61f94f)
(br 114
(k 8 16 0x23121a792cd6bd0d198f336892242cf4c4f367905af8c44589e2ba434f0984807f4345e0b31648235a87dc03f4d6de2303058480f945846339b4b07dc16271180c2612533eaa45c0184a3c7e7d0b87e5f2282402167929110e47914b5a240542452796b110a4167d01f6a1609780b090b8ce6c29795f005d69ea219a7ea56582e2f52a2ca6729e61198170a8122905c1216ddb3a152cd8a5cb1f812b9396b0506ce99445e6c04574d24f1394424513d822120d170d29e2700a3ca684f219c7651092980f994c16239b138bc5ae407e846289a4245ca5292f35)
(k 7 14 0x5a87342612a50b8c4440b3e94d6e31010166217078170b1a84c240b1a80a782eb95b97c297927a6c4f311a4590b0184a89c42fca6ce2013aa45821450a0fb608dee714f66812290bb24a21985d1fab12f53627459c593834202c12590ba2d44750fe444e2d60a04992094f1ad92091125))))))))
(br 84
(br 115
(k 7 14 0x4f17d1f9a87191f9adce1f338b351a85439f54ae74c9ac7f46338cc9fedd64a143ecb10ce41bc4d41676610d53c30a183c161323090f2d627fa1ce27d0ce6b1883e47d96913094808231700b2466811f4e29a33098221e0b6080b251e5201f7660b07ccdf03ca3d1393c86c6428e26a6113d9243670895c7212b125)
(br 118
(k 8 27 0x5b373cfa715bbf87d119b1a93c4d9eb8c860f269fc623749aaf3484b041f6ad55890e7b07be83daf55e4f5d0090ed41fc93d65d6e228c663124da8127bad0be5be17d8cc9a311347a3307af526d562812cbbd52655d20453b62689d329f32a18042c00a6a450316044e5317f0fe6f62e0ae70d59b4d40ae4266f5b84d00b3572b77f0b2bc26870236a35479be841ecdabc81018b0876a16121739134e7058c66c26379643f31bcf40654aeb541612950313b8bfd3e010b228241e51f39490e0452c62fe8d1751)
(br 117
(k 8 16 0x5ccb0bde4ce3540ac8ec0a028e26aa23082d8aa34080864fa1e79258ba4bc902d342c85c081e012cdb89a8118c3c64625a88a432a6d4bc4bcb07e4622e5100a3b30864d4510c8043c8f794084bf8270f12462128f0852f319ddfc62fa3f8c5447d03eea3053387d6e11012907b717d2050ea3010ad7d518ba0462090507ee24575021717924de0b090bc331a8b9f43d646f629ec13f574de0b329d6524358b887b110d5fd4a2e00bea88198f4f21251a854562c281199b18a6f0914a6c290085e604a586b36b19b5b8bc9a090c9831a4da891e332492db6b13fcae816b152804a205a307e46b4f61294ce339fe43b0fc93c6c999ae14448f59a14126f8125)
(br 108
(k 7 18 0x1fb51824cb0f9020a7151dab850a29152134b42b745c5d51a1516130956adcc629c0978610f8bd421281790160f293745d0225848881ca19442c511704c24c5fc176d40aa30f4285d6e078984be73b89c0a5263408ba389a8f4117f4584a3c94a90ee0343288598c52dd01f237a48f502184926a45bc82296137f099b)
(k 8 16 0x57a642e4085e6d6eb93c812050b988590b3389a0907d08124a797385c440b4d0ba0462717f0cd032a2e8957d07f397ca44a17848791e66dfc2619adc632a08a1fb236a8ba7f22a140c0b311a84f377292845e8b12a04254445bc8d6cd67098e49ab94087d4588af81fe0218862179b0c4a39f078eca53c7d7a2c93c6a2dc96812344878062326c3c9b11a29ec5c1076a815da1045024a031780308f6abc463d3b8b8496e13cd2a4b12adc26634087862a93d9dc5c31bfe487603fc9e11a11ecee3517389825e2540848fa9404c239b4317588548ba047b36630f0bc92634089c953e04c1ea917388bc4a12408945e71950557)))))
(br 63
(br 121
(br 155
(k 5 13 0x79acce350d5840b9bc26d67e7b1c9a5447d1903f5ca6279)
(br 163
(k 7 12 0x394d6b20102b9c79514c8f6857099c050128a64e40f0484464d506425b6670cfde650f4ae08ba13f6a48a4d2583c46728444a2f1738b2694289bd43265119ca1f179c4321ca8a576c53769748a654a88edc02c90b)
(br 99
(k 7 15 0x52172c80fca682495ba0a46ad67d38ad40f52692f24a26fb59c564170f534124a07e587944c83f2a56b34804fa00f10b0b9f945ec094a97dc46be7050b21fb1e804163882c8509beb08020fc928f8ce0b8f44d0961129448d00984a2a14284dc4642f9952d3650b9c32218b9884b652fa3d34170ca844a127939)
(k 7 20 0xcb943ba54dee0feb7cf6e51c532a19b28535220a012ae999b0d4a3cad609f639058f39a9560be86f372b58f9320097b3479728bcd47e611ea0209f6d606ad3f03f49a0f0997c6a7b51659e45e3ca6cd63e4db2c625f1907b8947109b120901979a46a4c9f9ac4d3d804fa1342e3d58b29c41233ca791a4f217a8522ea1795f5ce5b84fb7d191281e23e06425be0ca6a64f2b73961))))
(br 141
(br 163
(k 5 7 0xa5164fe94b261e50b0b9f402aa0f955e49219)
(br 179
(k 6 12 0x64aa3f05cfa2c2411ab82dce17d818442464aa4505948860b2e80c469adb3d188e39f05816123d6f)
(br 187
(k 6 14 0x793083dac5e112c8c41e4d7d0cd2a3f7132ae8096b1385835570cc9a3d138447f9c13d4127a27190c5bc13d54b2122f8b)
(br 195
(k 6 12 0x951f738e4392a8445c12ae113483c772fd8a48b0bf6be122fa6ac4d45fa85507f82cbe7109269e811557297d16388c9380945844023ee579)
(k 8 17 0x590e4b20fb8047c1fe50284584b94d465792681f63304a125f72a95bd8418828e41ee699c5dce0482caa71328042e3e8b02f3d52010bb58fa0c5ad5c7e0a1f92a2c4cb59c555ce01f7058485c62d6251f07f8171f1883dc3332b6d32a91954a0f392ab9405894fad671329642e3e5f610f466b459351ea144a050584994523108d5207a9a9be4e711e9bc6f0b0907ed669313c8715d36c2cfa7929551dc07a9eb7c1727189e43fe83cca07cb7dbf95ce2146709058a4627605b8804b2251f07a07da34e2a1093e8c4643f4d11)))))
(br 146
(k 7 16 0x2f3528c6a4a03dc620a6918bc8d45f71387e62f046629e251f444cd02b52eb146a3d2c862deb712ab86203dc2235515f06a22023e024026d8aa7826223c824b2048553c39115109ef6712c9ac1f9d184d9a0a138122235253f015048f4457a4f3482a3b011f1c812bd5c9aa44112537)
(br 101
(k 8 16 0x37886773799c34c60d4bc24221347a9281050c6096483fc922e854150d144249e0513a6a0426944928f8940802816b02c266f76e488d00dabac165109113f092518916a3d49388487a0a81088c81a516d81f200b88bc3f6b291ac26b40498d3f120698c5207c934f4c96f49eb3e95a7a4f378beea33ac1fa18cf412d63e8041f9356104e5117804a400b259c24444b2958c1229a44122feb793607946f07ac2814d1bc457a3e0bfe1913844111f29e709c4fe10152303e4e2526f5ba04041f476013d0a89ca4274d3785d1a81e500125a282ca4c792098d41fb89849e02390937)
(br 156
(br 71
(k 7 12 0x3d1703d5daa1629392cf2048d2611e5553c9a1e5ac7944b08d795cea23c9b804deb949a6a1ab949e7a310d49e7d271906f73c99a0f705818e7353c9b9accd1a9ada431554ba517901f66b13ff942631611ac6b018c584269e3e07ec17f6e4359fb94e206456287c264e7287c665f4d05)
(k 8 17 0x928f0482609024e2ba8f034caa103dc9250b8b347a6e22e713c035249a6a2a8c53c22c20244c7a4d72e6b9ce2320ba7619669a8faf23d1393c0fbb881fce3e01476710f8583f6e609c4c265377380a110d4220b018f465ce3f034e26e1a8f4163e3f366835610f83e190b5b8f23538984ddce1f707e1fc51b9156e6b13011143b92e244527718f5740fb859e422be85c776592c8a0d24859aadc2789cfdca712f8cc7381ee2f65490881e26a993884e665f1f983ee11554be260a0d532168537c2a8a9f0990aaee7517b))
(br 96
(k 8 16 0x7d4f198146afa6f5ba043ea8b096e7acd0d5acb7a3e50c4d681164ca810b0f6dd166f3f12cd27d4796e86325ba049e031c8f88b07f5462fd8f5da0b4d5b8c5026e1c444051783528bc9a407f93c58e2812477dbc431185aa861712c8350183f7d02de1648c2f944f07b3407a4a2c5f610c44502690fb8c24f13da503463228a2cde0b3f0d261793789c4d5f2481ea913b09a5e6903d4e45f64b08d21948b887dc0f1789ea4f1a8fcc07a9e8cf2f33d84d3466e125c862de338fcb3163340adc3308a047c179ae5c613c24666a81190dfe4f658dd4f64ae4d5026e26e7)
(k 7 15 0x2e3b60b2c5e0fcad4ce28cbcd635590bd1627099c59cd60fc85c2a2309889441608c5c16728bd7aba309253c4fb92544d435244cc260aaa1ac0f73c9ab3c671128965ca715701f90a9abac17359c9c44889c5c14b2133f)))))))
(br 70
(br 118
(k 8 21 0x6d94854deb90b9325ab841480e6cff3295324042c4a8ab88478cd89e2dce170500216e70041a8d07985943fe89e5d3285ee1ff89c9683956b43a642ceb3293f9c1e52148072a0d5bd6e022a5283c0526bf8ba88dcce5b89e8767004a2a5e1124064337a0427cf80a3c43951526c3c950b0b9c8ce4285db27728868a401e61537c09356a1a0fc8f60085a3c1e528de51384d2a2581fe1515aeed33d893ca0500a641e52819b0a536268a592c2079342a923272cd6d9374f25)
(br 96
(br 115
(k 8 17 0x205ac9ec90436742da83c0cde4948abc8633151962f4d07b3c798721c769e691915ed67233b849e392507472850cc9686461211add72811bcc4729297c5e9a1a8953c34795e8195c90d4a6511bcb257a312f8d53ca313924464b4889572435ba95021e265c8cd023917f543c86a53883fe9f779946523792589423bd0ecce632a1e454af0f3bc24cac90ec2c6a3c8bc62159529)
(k 8 19 0x1880f090321c4d18a483dc31659e6e4189341612531e6e4963e1933cfa3c0527a183fe035ca04a20640db79f0c4260d37a1a0455923341a311eadd5e8607888d9216279a4722791ed2320fc99d02204d2326b378a944258cc27161505918484b07dc4d2193582cce850906944a5544a4390e921bccf23113462218c4520f338ca483dc269945216188cb2516b7690161229a6c3d927933a960407e9e6e5fc3d11e520f1d9fca24335338a505cb0a4293f859f40d6f28818965b9343cce7907f80b28a3ca4488c67ca2a90db90ce124d8785607947995))
(br 173
(k 8 17 0x64a2c170309925723a278d536251ca95440b4d8c90c8d991d62346ca9f45a8030ff945942a521306ae67c248a83426c94305c0507b9a44a494084a9612ae871e57a13189e51e6f0bdc54378a81e6ef288488c2ec9058e8667909a1c9632a4a066c790992c92511442ca554358e4de4335528141bcc16090bcd9341f79510472a0b4790e6403dcd28d5c9a87c644afe2a4aa8d0d252159b21b2819671a4d52c9b40894cc550a544b91979e5)
(br 74
(k 8 16 0x13216136d52a1ba5572e52aa6ce52a988697231199e4a9069266c54e709631a3096694d18bf8c24b01b5462ce321953c0d25ab831197f438e94cf85c0ba2d6e4d9e49afe1717a866c290b83f2fe69278cc522a3a950526d2a7f259cab8d402f12811a82e0a17a979e5fc640bd963d5eb58e8d4dc9be50f00a1d3d94a54ff1e01ee07c93c871d93d03361aa1d02ce4283d0269098c269351e426353b7f191b831269e47a2764a78661319c5496c9550f2353b7f1d17c61438dcce3203cc76954f3909)
(br 195
(br 117
(k 6 12 0x7d409c44a7918be8d421868c945fd96493c8d44a5f190f2fe5f5133848cf1d92adcfaf6551fcb511849947d768656702799b)
(br 114
(k 6 11 0xcb35679a472439e84c120d33b5a245186424266a3a430f2a21901d096b0c8f4f30e08c5c9223ed66d27b171186424f26b3628a3c510929)
(k 8 17 0x871a93427ce1c4a128d4e217e536a36b188ea8bf85ca60d4f93462c90497812314f9c87d17738d2cb3c9c9a81fe5baf45eb089e2413199ec1f93389c24a9c917ac207f99ce4955cbe3e81e2430614a9d8d4e3c22198a14bc3387546b76b17a14f621beb4803c41fed60312b027950978d465458dee12abd2a5e796112a2904835acfe4a9cb4a8af47c07a810f648255c741e4ecfaae3e5f1aa1cc94c934464a6e23c1231a339c6e3a0fa3b310a7d64d5ac4a1481146d2893b429443f65e549abf812425523f3389ab2e6ca90be251e4a8719)))
(br 217
(br 52
(k 8 15 0x91269e46b31098d23e397f2781d3502894170590c929fce11de80d1e65412460e41a865d548b8170f04949ceceae17c45e8c5ace23b648ea1c6a3904e8f2364929b91a27188533613c424ce32b25ef94e70160d1f984c12311d218e4e5007cbda07993424169f2e90d525e21aa53e62fe8702c8b0921aa44e4a1958552819b191c40b82ebc263a06223ad408bcd8135d288a25d0b2955)
(br 41
(k 8 17 0x4f0b0b88c171c89ee4a91b54620d64824923a9e04826a5ad48a066c5c524af3a2c14c9048e207fa2eb49226c089c955c0b815d29f5705c122928a666c571ca685c8285cd2e1511c989e5fcbe0def3607e80f10c4a206b72f5e8953881e2290c406b7e7614f5c8f91e9503dbd45a041ad6791ad9a2498b253c754a351c84f2725370dfa139f46a8d254d8249b1897c9e7951e522ce249051d5268b812ce3a22ce22ed697c5cca2e91835033628a3cf22e81e651092955)
(k 8 18 0x459249f4784611aa8ec25ce2dc27b93b9d3c0907de9e6bc0907af4170cb3898e81d0b07a7dce51290dc0d04a788f079493c260913dea0404f689f94940a4a21705e5864d29ae500aa2197298bf82e0f04b9417e4276c32872f9fc5d3f84f7c5c6679078a43cd48f5cacac2230a91714b580f56501eabe0d452aae70f83dcad239dcaca83189e4be8b07fd68667907994e729030661219729e47d7287b9e066c3c8c412ae32cc4fe7943a881627e83c7a790497cca674f95)))
(k 8 18 0x2ff4a44a9b4a8a8159f236485c3b1c936a21612a1816be0f048039b3c82e62fe06646270acfb242e11b648fb00e543c6b1d82e721789d024a124d892034d04cc44e79435715e7d9507918b25ac9aae18b253c750e351c894dc274d84e9b3c8190c3532d343779438e44abd4da7c4e12129fd1f124786e12433c988c89b0d118c413948df361e23c64d6510909c62f7ca4d85e5f0c8f66a1cbb502133cc394424ef03cc32150bfccb3e10e6b1897dcf336374355)))))))
(br 77
(br 121
(k 8 15 0xc2050270203049c404174082464116af0ee71d408d23ea2d5dce3e5490c4b308480fc9d9f47c642903dc008490cfa325ef2658bd0e3532d843b8b87a12ae358fb0333c2673ea85ce6f1ea58d4f66b50aba0532723f116d207ab2c8f1178dd309dd535a2e5282c0f58105014c24b408ccd8d2009c8d2815092a9947a84f23a5e10c64ae694a9ec14051e4320102b48f988293b184968d17a0462fa0123c0115c0396ca090bea4dbe804fc7d00878c4141715a2e1e790d66c87859be0462670021e7918dcac91a7d6c82427d89e24332b658464656481702a325e5)
(br 141
(br 163
(k 4 6 0x954ad6795500b4a6be51f87ee70b)
(br 117
(k 5 10 0x5da5ac1f70f27a22b31782e0b07dcde795505d7cfa715180cf4620a32d84644f881f2a325)
(br 118
(k 6 10 0x5949e4121502416291138942e71a53cd619889c822b20f40cb21c402b2123e94822d60a01f622055181fe7125)
(k 8 16 0x6cea14f15f66150994d46106269308beb40626c5a7a1c744a1c4faa3458bc626bad22c0c143c82409691880c2a45b08e9c4378a8242e1bc47a7d009e4a416220a4246b115d27a8d8b422582c05ec844a5f4f2258961a1bfc46b533849e62c4335aa4fa08c24867d6903dd2203dc9e7d61173517c3fc8f4021ab081fe960490c167d118705ea26a44071648bea8c03710e5ac15545f0c57a3d3eb645f221402ad148523f35e9a9bcc22f02818c2254b034793318cfa9f291f42c4a223208301984a49a314f07b0fc81e2013e862e25259a0c7adb0b111d1284b4319e7))))
(br 101
(k 7 15 0xe717a3d4207dc4fb3e88ff769fb9ce222810343f093702402774086464acc9a1da1324f4450b1e9f874e219891117a59bc17d9a840b2203f2cb290494296388524d7d01fe14be9f89a29011101e2e03c24294d0ac79bc7d52a859792c212df4768d049b8a507b1824096f81e50379c4a34dec947b08440fb0f899573eb2c726f7a35)
(br 181
(k 7 13 0x5ba7ae44f308d41f73745a0404a5495816b05c6e6a0e8062522966f599acde1747dc8771d1138d2c07e8fa044ad9a04dcc44f98c043a5d07f9c328f2abb9147e524a988c219c2a9f4888c746aaa3f0907e05e4350f8deb71787eb49637bd)
(br 191
(k 8 16 0x13522bd5b81612cf2aa221c45fcab21bcce49a9102d22bd50a789e1135af45e0a2f464de91259161f701e633268181e4b3d01f6a230b01091b807f81fd4d5e92cdc4b7b00b9cf2374387e62fb3de84c277598baf2e71f44807c80c24088059c3c165b80416a37d05fe6e322a9c45e6b2f81ee110abb4fc320f199c4be0fb80a8c14a4834082dda0fe8cc3e17cd12091dd3e44198f81522894d0079b6e7c8a0f049b6325291314cde4741e90209198fde4de224f0de457a0595)
(k 7 13 0x34adce5408ae5f515dc57a5e9029a690780848dc4d3cadc740fe97a2f358c40ce5b90886a6e79291ca5d7972af40c0ff0906ae46e2baf6550222dce6ae55ba1d2a268c5ca0a465cef2060f9ad123f6c94f283c6a39ca41eb179b9394dd025fda3))))))
(br 101
(br 115
(k 6 10 0x3fa82442b9ca4721cab86b37e4ccde801091f44e8d170b38805428f04949430203ef429a22089c39e2fd59f4a8d0488a4304aa50a8d01e5)
(br 117
(k 7 15 0x34b3b5378ee7a4d1780a19178fe4190a944016b0b73f28d28372c8500a35c21533be8193d5285593d6c2124a44b1726824b7049343c7b6705e65e0ff068a536a931d282f1a0bc291a9b1398c52fa0907dc07dded5c429fc1f7068b8a412a20794c9a2901111ec17119449a0fa50bc05b33783efc60981)
(k 8 16 0x52f4284402c901486a9388a51a091383c0bd502d640bb8660f09264166c04adc741fb0289cd66587dc0cb09ab8ef46487ec0fdb39bc345d6ecf6b2696f12c91c42ac9091d0711f1cb081eecb350297807b6d9d9e35985c474611f3e8fa7167d088ab90230a5817289ec3f6b12980f049447432968500a9401ad2f0a40b2ea04010f4c8e534851ac5c9257a68a47a0919f252c45fc6482552eb6107e20ff0285502270140ff0a80f7359ecce7703e4a4152b944250336324268d4290a42a6b243f6ca1134aba1f6842ca46b0494cf6851aca64d8d0249c5c068b8a41214827259c285923f9b515113f)))
(br 121
(br 108
(k 7 13 0x395100858a6229973946242f053c86aa9e51c805a6ae4523d5bb958472021e0160605d4b941a774d0badc99314300a248d20f30585ebac3ba430469aa877455d64371152c2710590c04a23909)
(br 117
(k 6 9 0x5e3d07ed42fa012866c628750be95c32e2808021e0a14824020b96e3d690d27ecb1ad1b580af62e4d41f7409e452018751)
(br 104
(k 7 15 0x3499dac6a7d9b268d2627b2950a22c1994125f4b4d8c45c0498b791e5d21858466142f388822313e99431850629b11a53da882226ae4f28f329f56ec228bda14048b738d6fab799)
(k 8 17 0xd62f70a2d0e0f0865e317d22cfb322066d4269439ec50be936f62226d16c267b8a1c041f542db4c8abac2ee2059a4348141e52819b6b02c2e2287513f33936e702dceb703d56e0351ae49a5bb8a8b25943f64884612535bae40f08a653454008449a2a0b11b9c3f20456e2ac973b389b5488c3c127b0ff2cf1ad0e1ea93d8244491136a88dda7bcb1a81e2a107a1d46a22e192d6e7231e51e09153385cc4742f0e9342f7d028a41fe9927718a85f407a3d1ad20909b24623a22016292f7105e69151a7842ef634b5a88223483eef20f011f))))
(br 141
(br 122
(k 6 11 0x18a34e27d178fc52194281e0b11a6439151192d3266f21714802326a389f42f57031b1151e8a516a2191f)
(br 118
(k 6 12 0x16290165279049a9c4296284930a64d62a3e949a827c9f41e5222a25a89b167d1acca429acd2a58b37889c89cbac515328f4065a848ba7d29188710b4c84516d68105)
(br 117
(k 7 12 0x4336c140445d4742033537829116b30886e2331f1c41502497d01e4319be8155c43249bccac50107a488cc0b4a3512c4e3d11170180d351bc0c5408924068a0f295101fb0a77562c2cb0cec30e010f4528d7d1f4865e8119)
(br 125
(k 6 9 0x48e54a529907dc01cb03ec230b3e8886709288a4fa1f585ba2e6a00a34e2dd35096d8c43d4c89ce2dd0519)
(k 8 19 0x348ef42dd05c12331d0c85e0ead44e3d5680d328b6b050c2d67b2b4bd0e2543f60f8105c660f01b484f70187ac238b4a58f8c28d1784b4d17925744dc5014ee99388c85cd4095483ee0111b6cd93ea94a2c2529c8093d378e4f28187024f22901d17df4ca9446290588b58631399b6c7b391baca7d1521f16e8240f161024e532d60a1e80c165138b081fe7b03ec440a38bea8c288e82dac1ea5a04d70e0587ec023e4c82c25ad4ca8a5ab5446862e630068a6c85b6c32dd293c9461348ccf165114821a5c587213ef8a4445cb511858436119093555)))))
(br 117
(k 7 14 0x1ac5c92231143bac35178f8758b9f828850fda883ecf2694d6e54a8d448f1909a2a2302ae28d178c83ca212021b81f1b9ac04ae19b514432a35d2140f31f95c022d5dc1bbe6a8bebd3eabd2481e6fa3e8cb1832be8f82a5f05518e2a3054387f146e115b808ba150f68c027d51450cb03c4a65f37d6e8650e3f064a21fa3db11e02110f29)
(br 125
(k 7 15 0x196323f18814351f0282c8ce21907e1f4d1507944309badc1e0b6e864a40540f94d14add725e359888f078888681211189bc4c043582e0911550c4659c05994a5624301b724d2584404727d10a70b26d424870625138ae889e4a5543e82b2cfdec3c84544312584404113f4c815048898522353795)
(br 109
(k 8 17 0x716717c40a138c45c7223288541f8813116101fb517b1c8e27b1782e1cfa08c663d04bcaf49b920defa396304834c4671a45eae1c8d59e0fbd0120d3088d5d45ac75928adb7386416090790e7d358352d7a3102ddc0a15df4711907b9d9c7d088bc961851554a2b77382deca43d9c4ca2902ab9f4b73784611bc8c44f1e7511cef68f19c12b10ab8a1c465423d73c6a1c83f70a38be90a3557c682928a15e4293d8650a6aaa0f01)
(br 97
(k 8 14 0x9aaae73881663374241a77190bf20a1bc16121c898a4b50484c7d29550461213149b88655078c83729219179c0423c12d6aae76700111050ba3407e4ce0d1ff8be21f980c5ca21204572d9cb23d14f25129550492f0938abb9dec09288469a0d338259dc462e1909055b6533186877c53785c4d5c3d0b9379c7411bcaf4a60b338bc2f3899452ae5e9e4227e5e81229113795)
(k 7 15 0x6780c7a0d0485c740f17468c412231d111c532bd04a54f60a2905a9402264bcf2290460e425522e671d02ece0b679e4a44f880888611ca647452a305550ca1700554a22215e55460a7e0bc0fc888557a99393e8621511a8c2e8d09d22313cb482b9e4885c2a09571d044234c82c1f9709e51b9e1ffd46a5468c5a4043d0b85ea094687ff014a82cfaa32937)))))))))))))
(br 182
(br 91
(br 166
(br 102
(k 7 19 0x199741fd2fea9d8d4ea590a80c162f9845c054b39e356f1acbe61018545de40324adc4a3505abce5160dfe615bac89416258b8622a7e2f1d68b3c80c2a760b0baa8f24915e720529d2516597f19)
(br 108
(k 8 15 0xbd3041f13f80de4272e9a8ccb503ccd22e81e637de78bac69619f3c67c88420f7d91a5ff4c613393d542eb0b2c4bd91c83909b78ea694b2e8bc41fd84daada04d5e79d90ba7f7c10b8574c0a33bac6d7155bf02659796f3baf70c3cb3dbd62595d1d6596f0f2df6ac6911985dcf18c7fa9106867cf1fdac52c1fdc1ee0d488ce659640fb558dc77b2551fde98563c550ff46e154ccee2f1e74c356f5d29c9e5563156667f5b9bdb48721c6ac36f1293c587f50fd4261fe44c7a64b49)
(k 8 21 0x5ff03f1cf54896ac6a07b92a79338710fec2f95f0fc4ce9500de47fa0cc95462f0f22f378c4d64fcfcd0ce793127b8ec8d40b17c0b1fc8bc2e0c41eef39e178815d3619758c336d1abdf28d29735a8ccbcd0293c239eb212b382759711ba15c21ad467154f281617051a8dd16029ec1f90b87e622ea7e042b72ece9e406bb1af282ced825b82c5e05828e26e020fc46348ba803cf03f1252481416318b9f8ea6e222f1239e679b9fc37b7058bc041de44db9e0d14f6a188aa442e7e9e721acf6429c87f67117274c1019c8d45f925ecd6a91398c6ac1108e6d59dd61c8de06b51b8d454c1429edd646018dccf339c8846a0b3b55)))
(br 162
(br 186
(k 4 6 0x32acdc6d564bb92c9e3b87fdaa2603)
(k 8 15 0x2161abc489defcba188b9ca390baad941717b54ca01588c8586bab138d4de17a5af40c814c43b8c466adfc27a9ce40a593556227191794404515513014aa171780631259bd623217994aa3292c025d588c832e7170b9b13c7fa593f72884aa1097417de1f4862e5018c88a4c9b864a62172afd94d558974211b864abd206404f6bf650b0fec8b154432e3701fd17cac58a49ef1c52c626f27064650cf28971a89f54ce0210964aa19033307e39536687e62030fdbc4d80dacd337988ab92262580ccc5e7410b9402d30b58a2dd6085560fb0bfc4a8b008bd641304fa59ce9099c6e507db82d6285458c9a604f4efd0a6f09e06be8b170d))
(br 164
(k 8 16 0x17a4b13a244c02875bf5a98da4e45e0151231119c9c44411a98d4313cac81794033784d0a05188c867d84d9e723f0c81ee23313cdfabc5ea2fe5514c4e1300c4b1b974d262892fd8d3312989c4523bf04d6e271184312be2988c4f161a5e9bc6f5219728cd926f4480e443f108e432e501b18ab33379183910d58452e00766ad3299f28d2111caa806321ca84335188eccc2ad32a8a58715573885562ff2864062fc5526f0d118e4caa6728e22eb78c88c2230a8912211d422516b39319d09c2a5aa749e62a93f8644a188cc4e5f050de5318858579439239b)
(br 159
(k 8 18 0x1081409b78fcbad34a92c2c0f31188fd119e4ce89319982f958b6d6a0999c9f91783f0b098be5bc05ac564cfa61fc42ed17c8bd2cc61de756e464880c161305eb20bd31fcc69610c483193ec0fb01b3cc5907bb78379d238f1d80f7728846e55008530107e4d2112ca2442ce2331b5868260d0198a2f88299c73362f5bb9d56e50010b5d9e4e5b6e57f02606db63108161dc7ea018998efc340fc9be98fe461915)
(k 7 18 0x1e371397c050a6b2a5566b11854eaa22f10976a935acf2b9d9a3f13c026f2a254be3f531c88d461315601e508ce4b22f108641ca9866d4261e1187fa27e7940f7777f1ca28b947e1954879122171854aa3f77531161377c51b98661a9d780ff69a2cbe23449986816ad618423b967165f7289d121a65619a60685f2a94b0b3317ce8ab77008dcab9222c3336f205)))))
(br 77
(br 115
(k 7 15 0x89c848160911988d40f59cd2957d1d9ca7293d0f42044c412de37a8cf46434c881109c3198f49a720893cd6744f76956236f17368241fa07d89f42e500f25846cd32a117b813166632e743f094d32433e53b534f44cdea2c7a6a4a55)
(br 123
(br 151
(k 5 11 0xd1d5bcee3b928ba396f1984812ee69618c4649ee5)
(k 8 17 0x12c1902bf8944c72954761903cd1296428bc04d2572e85c7d0e9112e7621f0cd2024288b64643fc89cbc9122f49683191d93cae15c11222a050320c2e1626120554b2795daa1fd995dc65078322e0609136d0ea4f1302a2446e53c897790338203058984b6c056fc46fa3b64807f81f36d85dbc033bb49cb5b940bf40fb52a24d6720afe02c24472a622542c4653b0c0b2588e3c618c9863f16122f54b2e26e301f8b0952bc998093b9b5fc5e895e8c466214d20d17be85e7217b240ae7a5c2f31fda4330fc1011d866093685c2a161fc040fb17dd8f80780a15b6260d0023b4b1c8cc247d311915ee4f71a941f755b7))
(br 99
(br 151
(k 6 10 0x32c0f31985d2a4a89efa010fdcfc5e314a8cd6794eede4b0599465251bc5db6720589517ce19)
(br 146
(k 5 8 0x9a5826ba0b09199cade5d1c849f416e731)
(br 101
(k 6 14 0x2a6509b6d5a1eb24275e170240b26aed422eb14b02e0909c5b64ccfce264934e24b36ccae32699f28124b118f86417e7)
(k 8 18 0x1c8fd7a55165c5bc635e8d426896592c6233170580a591c95c9a5e02c2eab16448cccf22c2e790fb82c6a1781f73338a3c1635195f2d40cb38143f63ddf9b4960b10a1f9339aaa99633aa9fcb802d78e4f4164b449ca626d0c46379339847aaa351f8e5bc6608d6a67558b058671bc57d06711a601eef2631eb785462bf9e32123c86233059b554b20507ee794b8f8da31191a84b1f750789b9c043dba8050a7d15f7685508cce532328eb7b008bc43e88c1fd579e9342a03331f66403188f4da090b85aa90bce096664d05af40f52e35335f419349f225e1417b2121ffd0a015ebeb9c6485338060abbe59b))))
(br 195
(k 7 14 0x2bcd84d6e21cc6b73c80936fe3f9126a2557179c8a1090e283093e84cc49a250d2f25f0780af47c9d2685e79691dcc2db198ec949501602123fca0ed0e3505849dcda4e82c5c1e19612f20fa683c660112b650acb093ff29cb7ab718b08870085ead9091ca120d3b83dfc879d1ab48c9a6134483480a1c7c69351c8482ba8402236123c596693538b940ff9b55)
(br 187
(k 8 17 0x9e4d09b36955712a09339acde894f034da6f04a1c160223dc62334a8350e6d0485d5c6f0343f3317f390bcfa172685e2f9e41e89199353a0f7590fcf9448b3c2f6d318482d86635e849953ee90583c9b048bdb74c2e02e094f3fa9cc46a4dbcaf41ede4ef18915f4babc161acea6d3464090b9f45e318bc1791914dee30179256f401325bc0fb2faf473bbdb7868317acda4c26215de4169a3e0ccda4f132683206404f66235319b522170e586461c8fc6a9a0b09122230908cc41613d15b4de4d9b55)
(k 8 14 0x378956faf1955e07aa0ef4f522418f41edea44c9790fd7898651acd806473867b3612a4426bd7a0b4d09b86c557a542666b720c9e33598ea599739404e59525c720572ace6cc4229eadd1204ab864aa0f7389b96f47f118f6749b4ea3c0a1f3307212950f8cd3ac9312f4f2e51f82e163d1a862b71eb96542955c3262e57f0d47ae519ce97a05cf57a313b82a7409399b690023e7f1b4c69de51dc0b9ea0c2677059b05fa1ca75bc66620ffad))))))
(br 84
(br 146
(k 7 17 0x27e43e25ad42c1cdab8c0213f56a0172a58cfe5490f124f40040dcea12338bc809642fd1eb7c398f2488cf29d0982d62713302854daa75dc0a03059887f71678457e25258cf1e884bf617ba3cec3f00c7a8f0885ef9e315be622723d2d6227e916fc515892d741e6092110280f3d6401aac843f65d230fe6c1044de178ac80fe928bd6e115f85d6f9a14239e72379faa6d4390b09)
(br 166
(br 180
(k 6 14 0x12a6d3a72351992431259e406177f094dce43e21288fcc0304ab2b515655ce8c5fcab211b80d6a3f53915cbab531a583d45580c5e1f109c8063508a3ccd160a1caf2a257eb)
(br 196
(k 8 18 0x3f198af03ce3d2c4d050644945a689a7218bc8cc57124646e38808e52c3707fe7279198721945a5ae8574d2e9bc1fa87fe5d390ba9af2330ae110c8fec3fd4d897b4927fb17fc011ce084b2e979edf3174590092e6a960ff64dd92eb047b0095efe3f5156314de0abd2ce43792c5d1637389f88f0040342cb95cbf6af4b0c40bde662f1548de330cc724e2bdbc8af21c8cd74fe20deb433d53b84f8bed315daab24c48f2e51f95dbc07fa031b8e4d6252fde1974ae7703d462494b63)
(br 164
(k 7 14 0x394195e66909e2c941d693a33113faac3928aec169d1a816b2674889fa2f71c998df4c3fb093ad6370fd563717b86e1fcec1b25bc510fee2c3f3c8dc72af45018a21785f25769ac8dcce28cf6113f1b90a7b01fea23feb0fd9c9fa459cabf1b8be4590bef4c1e603cd5eed5d06a13fc8536a22508aacae459ac2603eb338dd923fb4b)
(br 212
(k 8 19 0x429e41799e46abf591d8bf71248964aa25f924f20d5c4590ef059ec225094444b18a4bf8031e999bcf26116766ac644b1e8510098d0e4d27bc84c0c66009a8f97e492c944fe25819345fa9c9a322c8f42f755afd1efef23f9a90822350d5966101372fc264b2eabd8a0bd47fad35398cf2b77f16efe5592814841900a8d4e79370fd85d3798dfc013767aaf542559390d64f02abc3f6b125a9cde3488407da8815c4920924e11518b0bea3942a9edc29ce49e0271373f)
(k 8 15 0x793f8a444f9e08a2d443345b68fe8b349242253907235617bce98794ed5b7872794d0168b1ffb4c261bec85215061391d304516a21bec2ff58a2db7bc855d4b21c2235279b8961a8f5e4663b30833308452f45818d5647c0a0457eb71df283f6a21e4263501ac908378ab9b89613018dcce478262f136a58d46613d304ab28b710953a8b4f01ee4d34a2c23621a4d7546fb23ac22e28b510de1464179a2ccf1893c02e27e3fb)))))
(br 141
(k 7 16 0xca0608ccca6af01bc9e80227994e41c5627ad53f05438bc3e2504a6f3d018bf94033093c6238898f56232da1ac45564b189cb3a1345e26f36c8cf45c4d3b8322897413d53b80c9e71050bc4fc3798f865b4194d65011279fb9c3e254db506217e54aa3ca14c7f1b519170b)
(br 151
(br 152
(k 6 13 0x3189e021aac80f718c94622598c46b7249dc7aab591d908114d5bb0c923d18995359e0b099b4c6ab08b0d6e310137)
(k 8 16 0x174c4ee2594c6283178226f94cbf66fd48647744cc8bebf45a5a6da80bfd868345a5a69120172aaccc5d3d650e43f31aff54422c5aa9262289745fca09cdcfe85268025bb9ce57e37c301806425ff2b28252e8445fca1890a2d6417f280c623fb05fca378df6628500ccace6a99406c632da1e8cc9a133599c4a5d44908de32e51b97862b8fac0f517897a1109b950a066d9ed6b1217fcf6d333d4a59ce3700ce433562ac8413278c8dc5f359c832611c889b6d53da898922ad096625f44ab44c7a654580ca6c62e1ed64229b6423dbf511ecca7f3911f26e6323))
(k 8 15 0x118b83d127ad56483ebd5580a891712ddc718dc5c92663d096ee0542b684b171d9dc7b925a82c6a3d1a93c7a9f370293e77288f92217898c4eca596d3cb24044c9a2af544be512d5b865589225d68e54ed427564b5380c72a6b557db98c031ad9222448de061902d5898450357aada6f22e0950e07bd5bbac40512da61607988c3fead4699beac960313118b988ee310b831bf1fdd625d04472ca010b03296af00d92019100cc44cc6da2480d9217188cb3952c7f712d96fc02df548924b53aa5321103ded42d3402eb50a3c9a56e7213011c610e4bc81426118bd582e23633d7f)))))
(br 63
(br 146
(k 8 15 0x17909fd854c4f49558dc3e5488c2b41ffca9953816a752d5925dd2c5f3bc0de40a2ac9c463d35922279d0dc3723489dc16065f04cf2775fbb4ed1aca25d3b07982c03d5646e39b50ba377903d55a46960dc8c4e4b49090eb185bc2d6eb502d6e72b7c78421f028457c6e1a4908523ca1f10bb5646e051c2a237adcd2b20f31640b6a0b248496e108df6eee0302842051bc0c3e2cda8420fe9b8491989da04a7426a5ab6f89de72bb940c960b1226315710fa96230a82e3ce31a8f44e4b4933)
(br 141
(br 179
(k 6 13 0x9e092983c2a5701f622e512b688cb5118483c2a25989370c07a86b7a257195ca62ba6b6cf44b2694cba0f27)
(br 108
(k 6 10 0x1894c1a3325cfe354d1e848c57a3d37b8c6119a68186a3f8d5843f94b3640fb278023561364ec7f09f7b2e27d128889fd04a2f8b090a95c6f17ab)
(k 8 16 0xfa8b6102c0c0be99b52c7d45a84236f5f848541617cf2b4167d0a8c43117690cef63b0cef6e27d5d0120b06c58546f5682c46153102c0d3c444c83f21722d18da653f87bc614f8c4e45177114c62d63b2697c15ce03ca61dabb38cd86b13b83c2afbca4f4c9344d04814fdce4a1fcc6a0512c62331af0c4d455e894279b88e2cefa0d4961192c6aae120b1bd7a1f9844c40905a69d8626d32b04fe3494c164f7114c1e4f3b12934047c07a98a09032582738c475a779d5e854a61e81e6d6f719f48fb0305d2dac6f268f53aab568b550a9dbc5e250936853d3719345c977e1e854262f08d3a2e4ca145e9a4b6515e22f5f39)))
(br 121
(br 123
(k 7 13 0x1e5647afa71358444a35808fa6465b093a7112db8de2e09190ee4c818f53ab2251a412324205c16e30308c2e792dc261296064241eb76d8547a176f39028d60cd3800b59cb95bc0a8931)
(br 99
(k 7 14 0x1dc16b53c82e2adb37c817236142a254c67265c432015c432e735c2879339ec04d6090b98ce40c393b88db67905cbe23094b0f6b41e592191704a58f44c5f224de4d25a65c45d93dd1e1503216993385426be720a846030a9c814e2e56b31)
(k 8 13 0x3b8ee9ae507a1531a98020f885869a26f2ef84d842655202770ba98bc26790ee156b2f879090548dde190f9dda4c6b42f72b8cde891443d92713c8250a052f1ecc20218404ae17394d0be272c49cade728e45e9a7931031dc3e131c8844d13dc1f72b58d642971357cdf2095dcbedb4c83c275a8b146321f72804794c9ca2c0c29ab54611bb988d4354ba6802f20ef5a6d38b5f2a2da457488e4428c9a439014d3c8baa32dc643e79e5614b)))
(br 151
(br 115
(k 7 12 0xc31084ae3aa02a90b06884469a569bedc1100b2446588443b00b4c2c349262008e4422ab9d8639108c59c271e8d442e5196d0844f2533c5e25089c82225108e4ec2455a491fa9c92c4246120353d16a30be621729aa947ee71c8444f2517)
(br 113
(k 7 13 0x4c77098ceb46d6182404b252c469a3d19b087a0f70a61ae311846e31705ad45ee3b4b9944b8ed92c2969a093b8cc0c61b149f0ce989b0cce5958a593fc6456d1864bcf090fea770319a484b71be82403dd972e6135aed64271e84c943389d779ec339ab)
(k 8 16 0x12e1ed68bd96c218a4a7803d424e2993b929a6ac06dec3049dc923d138175f89558cc009ed85423903ec2f1eb2c126d0bb582e091ea253c07b9842e662207f6065d6489e2593924a21225c9ec207b844d22e77032db530689cf4249397cccd554774285ce231e7024662726817048f4614d139c9c413e43f351b2c5d44611854564095ba4a78556b27b6cce222689c0f72488954b6d4c664b0989c4494fc0f5acfc07b9357c2f351980b3b553280ff11f207d81fcac88d42be650bb58d466a202e6623248c4964f7b12c62766b328881784835c676321382446db0b8f4ee4d01692663525e5)))
(br 166
(br 101
(k 6 14 0xb53b95c171c6b65c0f34d3885d23da3b0888d2c7a1c82a7e11ad52c151349091558e73ced114933135564f8b0d4131a92c7623010a749113937)
(br 81
(k 7 17 0x3592c1738a1476df6b64b2c9a5f1d92c6a3359e502f6135550260f7349ac07baf8d40ff4be0b512cb08f8b26903dc6603459343fd8ce5965805852c644f2454e27119143b38a59347a08c5c760b035101ee2580f7035127ac8764f268c9086ff3598596e528c66aec102d5485608c8f6035600cfc9a3505)
(k 8 17 0x60a782f790881ef9e09feaa79690bee556739544b5348bcddca05224449e695f17d960b1334cd26600f74d279a47cb2f203dc06690ffd44053f710458bd5bc6a323f2ca241df282d4584151182c11c30457661cf28c462f98d5a6d21da92a3371fa683b31aa8fc3e9e0fa89c85a9a84d542a595585fca39384fc16d600d3d56116780d395581f91d9ab4e2fb392416222484c07b8cc5c0fc9742c76a1350d57a0aaa07e207b888d65ebb1a8920b03f26aaa428d4c2a23047a0b5f0ecd4179405ac8d4ce4f5083f2155b8e10899ce2aa39028b9f8ba6911934be2f284d4760a85c962f269c803259e48c2a71058064b175132d6465b0d643fbab210230b9a47a22ab558b7b)))
(k 8 15 0xfe19dd2ca61544b9422ab1b8fc3e161fc49883c8b330df27a395855637b707cd65f1b8191f8e7a42db41549f3728f481ec32789c649155b144ecada0e6acbe37b701422275592c5f1f3b8646e627909d123533131161544814469aab36916ab1bdb8f423331bcd6895e89eeeab008fc9e92273252c6eda378a84237558e43205171e97a114489ccc4c09a2c6ec9299127a231725c96273793c03dd2fc66f3d6d6325))))))
(br 166
(br 180
(k 7 12 0x199e496032489e548b333c9d696a27b07e485551a4961b87ccc51791560325f28dc1fb950109ee5555924ab371565507995d7e2a1745e2bf5b8fe2558059fa1fada8aaab1c31e492885d7ecffd539)
(br 172
(k 5 10 0x13ec0c0d511d81a02391be9864c407f4c5030698aefa66f910d4f20e46e9179034d)
(br 164
(k 6 14 0x349aa1c0a1ba78cb48cce2cb17c40647989fe6767835ec25b8954f6ae3d9b23269d58f6ae4f390948b06e989cad06b79fdd602539389095caa1fb367ad2c0ffc4fd4b0351)
(br 196
(k 6 10 0x25c429a977119db29e05c31fc49acf2792a1c64f60fd52c7f1558c49a321e41fd0687ed56034f02f51967e9c84e0bc4396fc35ea2403ff0c0f54b15f6178894d213d9fa727b4d01)
(br 120
(k 0 0 0x0)
(br 212
(k 7 14 0x35405d61fdbcba2524a2d443fae894a2559e5bd7a36aac93a63c97c4a7724a692f4c9e87008d54e6993c5f4d2f25c1f6772fc17880a5cde8f790fd8965992c1ff01b7d44ff89679b32480f4c02e98ffc61bf895be4d3f8aa49fa1d84bb21ff9a64d0bee2543a59fdfac1bc7143724a686edea9d519)
(k 8 17 0xc239511fcc34903dc6eab3481ea776d3b89d585f2af19af4934ead03fa0f704c66496f82d0723a61789a66d5e944928b125dc3f5059fc49a4ba1ce26f0cda656b79e5167f26b092c0951e1fb3b1cafeac6e22e1c9e39129c59d744b8957a39cf69b0c7f12493ca27f268390fd99d747fe2cc5f2c3418167f10bc43ff2e90649459e74d7a308e57a516f084350e44bbec21081ea6e53a455e92794dd5)))))))
(br 146
(k 7 14 0x394025488d2c5af28e5241c95ead5a138fd24574b2ac7ddc13d69246e1f3d1447e37108e43e2a06e4606af7900a7417562bf29440b4b5ea6ce500c79c492660509d279c804a20505869aa9d59ad406052331)
(br 151
(k 8 17 0xef7b4c93c023919602766a8ca69df6e3de91989691004390c819326e9aca25974a63107221188cc9e193715432969b6a2a6d43223028a5d2d8485ca1c9b9893ed33788edc230c998f4ee0cad41633030d05553559eb0d224b0329b9fc045e4a5511a68c72401aa2251c8042daa137541acfd203f63380afdce4ac313d320339005459457b9dfe036a839d54c9c41fb010b71fc404626101eab383465b426d2e4fa54280f765bdaa85e4a0d4509a9eda59e67c3aa83f96c8d41fb0188d3ce4db04cbcaa9b3573c3fd354e11cb2c846d7f1fba5b6355b67e23ebbf0627e38c0c8516550d511c642873793d560a296424f558dcc44ad31917)
(br 141
(k 8 19 0x960f86437a405b5003258c87c4a189ff489649b5166c30324b2a685803650681bc64b3781789edde17baa8aa1f0fc896134c825008c47fec525b4cfcbf2693d161bc21949671bf1fc4ba0d190b6d3c83cad062570ff8374dc64b2ff549a3138834f6ab258f752aa7f12b9c32162e2304d01b295655aeba4ca32da7921c9a6f1291b6c1a36d5ab323378645cf41a9c9ac76e5438a6310c40a251aa6b947a7937b088c03ef2b3d3311e865c66f0fce705b28cd340c1c999bc2f564915)
(br 121
(k 8 15 0x22d85ca32495f994390cb96d4b5069187832e5029a64b02c0c465b8c869882792328655e0d0ee0d4b985863265130181330a6472068cf48baca16da7900cde1180d4c72098136b04db6d511dfa899c32621ca1ca2f202c4a3e05438b769379c8622519ab1705dca97189a476051c884a2728180c8097639308643f7e0de90e442a3308924b3b804e207b8cda84aa912c1aa22e018fa07fd2c2fd24a66fd6aca169a36b94921cab48549099e405b614dca1349cb05c16395b4f2c93785c463fd1dc460f705d93b7560d3d)
(k 7 13 0x156891392c5c4b7709ccc7a2f414bd7737b0c96276d0bc3e3dc912c12deb2cab97c30541f0298e99e46d489e53c153c92c76a296972f8147ea53c8f55e0336878091623359ca1f9135df9636978cc134b12d6e17368ccdc71db906163b44807b864de2302988f40c5a8584c46961d8549ff1e88c33b73680c6b3137010d))))))))))
(br 91
(br 210
(br 166
(br 118
(k 7 17 0xfe97358c6bac907b8342c06ce9fedce3ca8b59428442cb242c5f502bcae28b42828359ba859e0575143ba7b67814541a0680fd05a2cf39eb2358dd42ce3a99c18b782f3d3ce4590280f347e780b0a020047b0fc8a802521c9ec42b738b3a2d5471428dc7b42a787222e12512ad90fa8313c92f642f8e7ac81b62f84bb36012a8c56e2a2551)
(br 102
(k 7 13 0x5bac8fd2c854c21f52e89fb6e5d3b1bcbab2188aea8078b7bc8cc3cba0d119bc2a311702a179b119e55e02e84c402722f0853905cd9e46110baa0349e5190e80304fb3c8bd17d61d7b3b55)
(br 114
(k 7 13 0x174ec0f32fabad1623e43b67850dc1ab3b580c55deeb05add7cef03cc520b4945ee83a6700df9d61d1c801290c854279b3d483ab53880423cc5ce47167dd11e08c92dc163529358e814be35151c97c50a3ac2b9e8b5b9c43f23c8e43a871aa9cec0897bac76a138add9dec391750a35293aced6a063ebcf1c8d4ec6413ced476078b056e19678f)
(br 108
(k 8 16 0x7217d8ec0259338f2671cc28023a0ec7f03e5c59607d40d1503cc9e928b42d48028fdd74672e80fb0798341f56d04cf22b7f82084ccf24b3f96607d82b12694b96e5ba585406fe4f0762f03dcd5566e4b3f83406af17a5c5913ab279083e41fd8342443de40cda151b42a277e2d6ac150bc0fbab31bf93c76bf99d5e37278880c07d5b476630deda637f01856441bc3c67ca9b0883dcc312c1fda1a923c8330983e4920dab278de2f64559bc1a0683eace396d2e806371c9d807b9cbaa2f5381f6670683eada1b8e46a0fc9de08d24f55884635a84fd0fa80e443bf2af42679458441ee1bd5e030f12dc24f771fd844f684d9c0f32c86ec8b2011d8f)
(br 106
(k 7 15 0x305ba022503c4f200a78bc291da849223fd6e151db2624b26e8a4b20fc804c9458bc02cb3b971848b1764a5446cf0b9a5ba729703eccb0f4a87e4b29e2c8ec96ac2f885c1a590ffe0a89592493b0b99eb3567121)
(k 8 18 0x254c4339e73c4b5607b82e19b3d2a37afbd87ee17c763123ecdb9e19e68d4b77f0bc0f6403c5d2a67cfdd06a034a99cf2bb028f2034baed8c3f2314cc227707b7c9279cb2546fd93c978f2620f713c1fb87e24a7117adc7f619f642e152e99e2f0bbd86bed058d7743794493c9b4762faa155aaf0dee25bb0982c063514e156303fab34b1434e62458c4664b793701a161f881a2e07c80c4a09979825d83fe0b6783105bada9657406c5819b403157f05daa48ecbab86d48fd3380f3cf1d8cfbf198aa14da03c42fba3385dba850d37ab06f734a9cbc2e254f39374257050a5f6e8d4dc9e2f3902c720a5901))))))
(br 164
(br 102
(k 6 13 0x1f9a6d737eaf07e6cf2fce9847b07d5ee8f2c3f7590aa14c21a3102c2a720683cde79329ca393cbf8cb9c0788e89f355)
(br 174
(k 6 11 0x1e24f5181f92ca2eac5788ae4f2fe36c6b7dab02909aa6e73ae5cebfd932854671205192dcb703c40a318a97c1a377d0db0b5b837642a33caa9)
(k 8 18 0x1a1f95a9c416b70a912233908c1adb3c8e5640ab24c2e71b83c4e2591d044a743f2e11b47e2a935679e794652ec35e781e235117f4288c66720f23311028e51fa850459d540a87e4c2a164964c955108eb9dec3204f6d119c82a0ffea464d5b68aa1acf1d02d52337ee707fdb78206b6cbf230dc32050eafc4c108744c1b123943376370ea9c5401e20d458bfc42665f1cb845503c4d95a884cc5e219452b9e518865292c8e7545fe0ffb8764d51485e25970ee88f6d7e10b9522384b2267f2f4e4666201f25f72dfa98a8d61d109ff9c2c0b36cb76dac8140f13cf2b9c897293c846b349b93a0b02aa872711d457d)))
(br 162
(br 76
(k 7 16 0x7386403c5ec037e06704f6129bc027e1a128666c1900914a41a9088f147b2c028519064023137130961e710af284c650a7b1f9ac02312cdbb24008721947818ba7b38afcb2e50c88b3d24e527c048f190d9d)
(br 87
(k 6 13 0x1f8f08dc29c972a14624f338b84fee50c9d50a012fe089d35738a4ca2c8e8e5ec4c814650a7b1c9663c5f51)
(br 65
(k 6 14 0xea229b60e7995420d12817561294dc21ff8517f315e8f642929c4b33623f84ca1a293f0de7b0781583563a0e4c452384ee030d608a6ac0a421d44462ab370221a29099b3368519)
(k 8 16 0xdc7472e53a87702899fc77975ed2e1fba3ca20f0b595b8178f2a146421558dd6e194eb9592525c8a631130dea1a9b148a89265078e42a1304d5e8512b94bec96f324622c85794753702875ac3f3d8649ff1982a6218e4d09c225648b229ab3a815ca192126c66211bc8fab358fc089c864d2fe5f1a4840d6e084d6750fcd6e7edd044159b515583f76eaac1e16e10ae78640f759e5084feab74e480f9014a2390b164343a3701fd0d568a8ccc47f22f9072217b4b8741e0105f60e442f60dd1f202caea1fd86fbe10b7e555884a2f6010e83c8ab20bed1ed91917e211428956e011ec748f19291ec05ee2635770797c5fe17d87e7b6515d5))))
(br 167
(br 153
(k 4 7 0xe95433361e3f6ea7d925f291f41d7195)
(br 145
(k 5 9 0x1456e250d0943200a8cef28269d33aa88f193e95485ce0c20117c99cc7cae731)
(br 113
(k 7 13 0x4ac783c2a9f1ca441d1cb9c8c2cceb756239e10770d05dbac472d23183fe8f4fe4d58b738894fc8f1913a95ab21cbe5938b181e2fa0ef6e1a9d55e51f49f3e8e8e4eac14a84d4e5a8a4ceaae531)
(k 8 14 0x5a74cba708d9605250943b928b0e9c4be6564b19441606e5f634f8588e741a32552f8fca2230e8c6dc1165aac6e0294832051f944941309432132945cda74be0fbc3057d88814a52a0b064725148ce80ac91f9297c651922a5f63479441e033097c02c68f0794c6217ca1db3324c90545b644da7795cea245a7402479f5160a5133aa8d97d0a53b1ee72883c64dd9503ecc6017d1181a2302ac63c1e11ac764a20c804463be70a724765c07cd433a512f83c07eb2caa4b76dea44190042c462a864a66c5912864a2230943259288a83f6306a3c1e17ca5335))))
(br 159
(k 8 16 0x634db9c2ff5aa5452ba1d051135692cd67f00b94593f0bb70142c8042cff24ce7907ebf1b9c8043a54ac83a599f008443a555fbe8fe5e00874dc4c0c6fa9e4b2172c493e3fb10490be3d6453b67b19a2f72ac8a57402249d8585f93d8fc76e500876db2cad476dc3f2aa8868bf1d33956720107267359e554b20c61a72593c909fdcee57b03a373f9ac4d5a0e9ace400efefd4e1f8cf8ed6277136aa4893b6044aaeee51b965e5f42c8e6fdce37011df8344d923a593f81a72db0bd9064bd9ac2cfae7388281f967b24e2d90358d52b23eb9c6ee13902239bf0149e9717d79cc1a9013f00413e10e167b58e434027e2f305543ae55115)
(br 157
(k 8 19 0x6da547e7f358ed0d064b2ffca0740226456d88d2b5606de8fe3f8b5c8be3f068c30b6a88c4c3f0ecaa985325ecaa5ce8f191288f1126adce3b12371fca6463f8dcbe02511f9ac6b11de8650aa88bc42591b87e516e965fc3f0081e2bd6eb0c1fd291da92bd2986f2878aa2a54c92108744c1fd03ae7532487a56ac7e29892ca23004b32a0feae46581e6a61fca0cb56326b2ab947e03ec3ef45e84d6a1ec92a8511fc8581f91d4b77)
(k 8 18 0xe8658c1ee112ae1050c9bc6a51e5144517f0e955e40eaa4faf20c8d4548cbcaf427723db74fe212ab642f136426c30bdcc34ddfaa43c1d952f86700f281f69b1f5ce01113f490213f5f87f42ff00d941ac5118c9991aa7c65248292c4abac92a804fcbf0f0b12abadf0640b36018852c9f54e1af44c4e84cc96707d58df6507c88a9738cdec4821956187f10af45e2263548a7cc33595442253f151758a2e865922af2ee5253)))))))
(br 196
(br 166
(br 108
(k 7 15 0x31bb83c6217dabd2e2107cabd1603dd2472893313ee77579bd1649b70de672b88e4424e09e5b97a5c3c621fbb38743417898c8b0f2492e315b9bc92af07c84e794b9bd123107b8341e7b21a924e23312e2144998d410999255ebf0f07c9bcf22a0355e052adf835712cc78cdaf2a82a3137c7c6ae84e9f02fbcd1c83e43b89c9631d9710142f6081eeaf03ef649e92139c493525d85)
(br 106
(k 6 13 0x2dd2a27fa78140f72a91f601078998dcf689108d4aa1a80855bf009c86ae22a3c8446e308d5c40b558dc6a025209e371a8be427290783c4e22e6481f8a5f3cf6ddab6681ee7159)
(br 114
(k 7 9 0x45c298d1a5e05008d4ba5f9c8a8078a145f1393d93c5cdd5b89fe17c162205712915f2211ab34e26e6e9c9123ba79a4d56f0a9d85509c42ffa15ba724f3049cee69850fdd1a6aba1c44442391567)
(k 8 16 0xa9018cc3f310a5dc2708e28b0b8c5d50a0a709281bc639a2497d7e1f55b80f07b8621a8d079ec95e495f81fd19c48494f03ddbc62231509fe2fbdb74d651df835740ff97cde3b924ea967903dc2f8585cdec625914deba2fa7e4f28ef01e7cac9cf113cbba7f3daac5ee10507fd1fb8079d4c6834622a4c44a9e234957607e79e6ac85641a86adebf7117edc1e0b1790a2f0511ae22337011d407dacf3c0f3a8b8d47533d08941add7647533ee86b7585679ba24a12482c4aaf7f0895da10badc4a2f2452cf28b7724a1485230683c0f157f1d4078e0b3d0add37ab33dba7519c0b0a2f0100f1b70a85c9125018f60fa978316f19e846f138b8ce4a013f4f39))))
(br 164
(br 174
(k 7 13 0x5b84572fe2f709c84a0e516adc642129b9ce07888414b3b2078a947e7f1fc541ab701f284fb71fc65b7e554a3426051fc9606151900c0f91396e7701b48420a6b1d0be8de573b047255a5c9ee507cc278e7651b7e468e594641cb2eac226b1d89)
(br 190
(k 6 14 0x1add4c3900cfcaa9b02ae9e5224b319e4dd36394b8420a27814746303cc0f122c0a535d55131543aa9739dc7294ceec79216579921d2aa9972034495574544b0d)
(k 8 15 0x6f2834aa193ca79d4ee2919432a77ee70de5372c68353a1ff01a9e753c94cfc109e565ce2146f51913cd2531d075caf61ff04a5f3f9acb2390c8ee2107c414c9358e89916775380c3a53157d0a6a94880c6665770a4857b1281405e754899524f5e95454fd8c628df25f5ca2dbf229b26c9c1c97d16fa3f63155ce4b2a81e21dc91c80a622704cd69d198844e2f17d12dd21513df86f4b318fe6f649889cfc5f2032e11310972c2277d155ec191d2f922272ab24fca42ff2b9c3a390c95470b24aa2a333a89dce7ea908fb13f45fd74b8c54df15487f1c9bf530b)))
(br 159
(br 176
(k 7 14 0x1bd6e04664aa1937a996edb9514c538f3d8fea43301153bf749c31fb60788fcf6074fe892a93eaa67748b0d722a13c432ba16154541f12876c555d42b38f65e233904b1344b388c440585fe2f1511828741a5f59ece27887e2e10977f8285199f)
(k 8 14 0x991ac56e074325572ec829bf27318b21d00e48053f08d327d392a93232ba1606e1f562b2446271336421952cf942113c46eba9b138593613139e6c51266244465239249cafe004fe2f05108fe37479ece4bf478e47414c4efc610e80c5e398f199f0013f77248014fa4afca617c8980271728bc421929bf8cd36161380b07c88d121d3311e7e13199c6baee079b1811133f80c1f603358457e2111874b27f8f155ec7f3fa915))
(br 167
(k 8 20 0x4e4a8aa7295442652ff281f6e7008bfdf47b005165f4d9545fe959f12cfc89708063e757216671ca77094021db7098156210c488e7c2e88af532534d89e54264647e9b5d6194c0a010b02c33521a00b952aa911ae4229b1502cc1fd34b1becef2804263e804dcaa2c8e8ff24215981083e46ab963776d89c21139184b8144219e76281d972f8dc7e2107c84eb310842ee1f54fae58c372a8844e462627c1307de193f661f6ad22e51b90aa4c917a2ff0dc5f6ed9f4aaa78c8f232f6e45407f864026588c023b6e520040ff0ed597d220ede80e9648ead2e012fdbae4008a51a4b4a8dc4b6fca2758a24229b0f254a665325525345918ca5fb979)
(br 184
(k 0 0 0x0)
(br 157
(k 8 17 0x2e82d9227d7aca5223073aa674b72811b9ce43b56e5952acc93b8bf40f9748bc427bf619571e5eaac2fd5c88e7c4c03e67c7f8f5c956374f9fd87926b11ed84e1961a451f5245728922a53dcad56193872010cb554d94e55f074b26b72ca8a8271f4492344aa5cf56420135af44f009b9ce0a6ae24ee37118b25e01358e84e12cca27d906f5ab2e93c4e928f8901d06ecaa6ac9e2773bb892b9738351e023219c5eb20789725354a34963201e50f)
(k 8 16 0x670c1e5d349ac009f9746e24974e2326b2719ccb4a8345eb2010c8df94190781e3b7a085ca9f094fccac6231e57a17b814aa0f3648e71901e6aaba2363548985d095ed8ccebf0667e244b4aaa4ca6312d7a0155e48af25af4fcaa195d0b1ca791adca4ab930415f47d3386bc264cc9f8609faa4140418d7cf222616088ace233055202aa1b8794a8d5ce9f771b915bae24c89e2023a26e65129f27c4c13d7ed9e4645413a1c65462bc064b11f389b946525aac22af0b0c1057d3740429df9562708a49721302c7b64640d52404d68f1d150f29)))))))
(br 189
(br 166
(br 108
(k 8 17 0xee2a47d8591890b0c2fbb109ea44909fc261a9bf79de1a1702a85a91e4ee293682cc6150becb89da1c93c41a07d40d9e1c8061e1338b69441bd78d53a58819e4797128aedf80f70bec16cf0681e0d0c7bd626f6d03c6e353782d627615e267707a34dfaa2f58964f2ba3185f63bd48d4060d158f05f6bf0fd43ff078df6bf28f785ff0b31e7aa45e07d50a510bfe130ffefc2fb9f01e136d7f0770fa85f6bfef07819520fa869520f1549)
(br 115
(k 6 10 0x8d3c426a2532db22166894dd36a7562014f1d0d2d6256e8a85d7e230eaa8bc6367b742e237511ee2331afc3a2f0139)
(br 106
(k 6 11 0x666f795e9acd21f88e61c2f3506b9a690b8e4c29e23fcc9249d89203648ccf22a1865d64648545f2cb2783c5c7b2cb2c764b5607e2522f1a9a472128bcf217ab0bc2e254f21)
(k 8 15 0x1b44fd0185cb215128d40bd5490f03cecda152eb24b35b9980601a4a7466be234945e69374ba6971279aac85d5b854bf2895f93c5d18a542a33096160ffa74676faa609246a8719928be61188cc5d47940f058deefcf13a0b170558dc435a1e742b6e13d4b767ea9e4e13a8b93d44cf284be9e013907f317058284b0283e651e527929f8ce05adc2e5d188163524adc4a9e1bf56e25ab596084ab73c9d8bc118580c2e2519f61712a781f50553c2e052f39210a25f9759e4e219952ef199e4baa221290beba335b80c050085918512fc91fac9388b837ae98d0a3b249cb38515d06a7d5218d3ec50983e586792288c0c5437a245c76139e49e15248ce84292f3555))))
(br 164
(br 174
(k 7 13 0xdb28b66fef43a0fcb5994be526d85e2c67f09fe539b042513f918420a5f0e479516b1301a28876a5a47f6b1ff96dc3906d5af40a51729caff7e5eb58febeaf1759624530fe0f96da257a5f130fd8ce59b15)
(br 186
(k 6 15 0xf3548df2ad1307f5b609e4847165f069e4891f83a2f164b9c2abd7d03ffdb1bec2b5a65598034f452f4fc4c13b88643a666f17c8213f92c0afae70ee6a253e99cfc3a1929)
(br 190
(k 7 15 0x890faaa359b88455291169ec91d3f9c9ed0a293f8fcb2e70ea8898966d4480c5500db44c36dfbf83f512a9c4be52c90bc5361632406e70eaae75364b3cbb9bc8b0eaa4541f5742a4f550544b2f9a243a4f510d)
(k 8 15 0x2a83a1bf40a27a99d54337e394fed6330fe267737a742aca8b11e6bea213c4a77378cc4e0d0aa8954fc0f10e9c472aa750c8aa2ab097c72657d0be6f6151929e529c554ea1fb9fb9c3fdf94ae5739fdac7f3910fca7f0ab283b1672af896551c97e622767894594f3f5103fdfa2f6cf61513a6d4465288bc72554d826274ddf8be45e216154a417bbd85f30d17fa3a2ddca31065ca1d510b2e577b45fd188260f92eadd3a655300ae12fb9536310b2702ff1bed66265f2583ea1a77bf04c4e6f3b86f50ea527bd514a52cae90b0a9160af482c34fc0fc9dc2a2f16d))))
(br 167
(k 8 17 0x16627dd525d273ba54b3729dcab035486b24618dd16396347aa48c9b5e9f97c3555108df2256306f907c97ce71bb2986315d12b6a54bdc906f52314fa2c3456b1918983718b6b24464a88c6e1d9d31d88ee521d8f008fdce2fa8a2dc4321d1b97c4224884c592af9f118d205f237c94abd368be311eda5425329761d1aac41f261a2c8d8c549b31874025f0f1241b8843a252909a54549f12516252f98744917c8688c2594b0c1a1d0fb7064c92933c52a6379)
(br 162
(br 172
(k 7 17 0x7ea035985eaf0f07f4be5209face0b17c6ec5189785f21d018685f4962b0c6336009d2c30b084758aad1b8c4062627c3536c53509f6f945865f0b04c0c6a6f558bf80677618c426c63f83d9d5a37179440442578fd369fd51d20798bc1a7f6da4a6f94012cba4ba396a85f38617882fb068181fd17f61349569898f8c5114d8aade526f0c2f13b98dbc0331b0ca62945)
(br 157
(k 6 12 0xcd4ba1cd67f66b75c29e873587efe37d50110e1653124a4de7f078b217c8dc00944deaca0f0de51bdd22987259670be4348b6a85e21d0be45fd0fc3034264b31)
(br 151
(k 7 15 0xe4b3e56480cd58617795adc231193b6de145c20f901914e5cac90193f2b32cd36d6c3490326528f29aee4a6313a56251708bca6de162aaac2c9f9448a49012fc9265e53b40fe92fbc92066f124c49c8b1b944590c9457e53e50277e8f2497cd63f45819bc0fe8fc9663310d)
(k 8 18 0x2bccac552b9ce26acf6480d8621029fcd6ab1880364a2aea48be37589acba0fe9f0be6fc6f907997524a6af0f07f108fcbe0a3533804d63707c8079cf92cc4061a5c936ba0d0bdd7e719fdca7761b2b24531392d36520c6fcbe970bf21093d259255559944ce5559758653af0bac34932cd8276594c96a2144be2aa1b808a2011d0c2a255008c94ea84db0d244e0feabf54ba6f06800a666c9e921306b280322887e322afce3ca92af2589ca45f2299442ca4ba4bac9328984a5f1b974fe2137b96bc6f9b0f6b2650d03a372a9c4bf822abd944a4bc010fd1ec93dac88a7be904f753f0eb2826322a874320129630b))))
(br 159
(k 7 12 0xbfdaac901572235d0b1d59219b12599c59144ec96d90139f25a498a0b03dcb31e5e2cb1426036702d8c35b67926cffaac3493b83467124e4273e1451e9913569dc51109855a373fa9046a9290992537b6478e437629f84db6c67915)
(k 8 17 0xfd455033f86b5d64f4aa496c5578e884324f2a818cabac924ea8ca95078fd8c2c599a994253f9d3c88f4f83c0cbe27cbd7b5e6b27c74a3d833f5e2f869b6230f22a980faf273c80feb1aa53e7977004324a9da370f11ea84a350ff945f22884ca94f9143c37952f49152903fa07f43437e884732a7f04d2adb254ffaa0e4fdba19558fe40d3fb7451014ab94bd16162ff52a01bb04ae56183f4d6213714d8ac311b7c2fdd1aca2023a18466c4804e5fc4a6b02f0d14c48ca497192c8cd6420029ead532254a449742dc692b92252f9410948e4260d3f334722510802d66e6597e8f068a624129791804d63a1f6eb1))))))
(br 166
(br 59
(k 8 15 0x1198dc2e893794407accfe2331a2524662f93b807af9bd64a201b04ce1791252513502aa864051d0e2dee2ce23016c888643a25370dc849c0f3046aaa7f0c8841984c443221377900b293899cfc1199c2ea1111a815546f191bc766c1f9e4466b07d83caca3f94ce550c875bc5887f7cacd07fc3b126209cba138644a51333580635acb051e370c8143f945135aa835aca87940a373fbd)
(br 215
(k 8 16 0x3da35964a974488b5e99c4c15458bce497330b0b232799c5215304bd6e715f0ce4e2f355500c289542f9274da7cc1485c2c9b2edac5197032f6773c357104494fc0d49e038f45a140fbcd1d9c41d4ce852507d9a403ecd39b2e89ab1900c0345cd8bd6e33c1ec34f98cb26903ec2a0339ab03fe15388bcc5fc1f88af412898fd2a014f2f83f6688b2c4a392a93cd4019560fb6592d9a22bd34b59b80fb8cadc4a8586933b0c1f63211fe72953384cdc1946929aead2e08c6e067500c6f569e15496290b3886925a5d3e6625b38c988bf50992c627f2f21)
(br 72
(k 8 16 0x374e2230127b340b051085c005bc622ab705815ab08b3dfc0585eac1e422f0d61f9659d45446630985c17d43ea136b65b36ac5e013739758a103ed9acb349b8e2171781a24230b0062a230b9c84ff1ba727166b4808460b05066ef1da2c464e6f3b9242679355519e9f31d5854460e4d22f91765936491394889133481f6954f078f26e35016521704e6e2f0ba79c4aa423a4492cbe3ac9e22a9db84eade1d1fc7e7581f79e160660f22949d794727f2a8543b6e3584ffe53f8745c0baa8fc3a4f8b51)
(br 228
(k 7 16 0xdeafe5109551271128bc1ff5bac8d6335103c66320c9081e7f760fe4a2fe52fcfe32210be2692893d54d455114dabf46884aae205458d95919c6aaa212f1445c3be3c2fb6f0b8c81877e537954323f9d0ec4f31184fe9c446aa19dace2c901111080f09df8df1e32253715ea4b1a9a476009edba3b459b59356178c40fb155a49e89210bc2f3b0cb2c024f371d)
(br 267
(k 8 23 0xbd19bbd92aa2525b941e8b2f8fc777f03d1242128cc2e012fa2cb246455898c3311adeec692fac4b27f1084c9e27b886c93c4223b0ac78c97a4a589a62cd42916724e217ba2d620feb2776289fab35d6486fd291fd9289b11fc99e1914b188cc9170b0c4de630b912bd22a55dc6fb111ce82f122954160f1185c479746a1945b24e2f2648b9fdbcc6085c516be289546a1922de8182e02d3e1f55faa42e4e0f22817cb24cea90b87d44c03098cc54012337)
(k 7 20 0x271b80c7f7ef1182cc6bf0baa48ab13bc451187d4c606353884c728b1f8840219028ed643b2af58bf478c8147f620f33380fa8a48a030598fbc3ff03cc0b17002eb624fd2c53e630798663450dcaa462a5b81f617ba85162514814ab211b96e8b550bfe079ac42a0f4fafc65b42c9aa756e1958aec061562c32f211a2c8a551751))))))
(br 172
(br 121
(k 7 13 0x108a372c9064a22e11076c6234f988b92fbc94c234f988fe4e50cb552e1fc800d5a481ea65200d4cee2eb901f2c31187f660329924c42c772f806ad867707db8a62ec9192525f791e4c5620c832626f57dcdd832510844a237297ca562b935)
(br 146
(k 6 12 0x795170929e4fd5633f384911579b802e71b8e83a991d97c84a4de1086f28f28846e390ebc801ac94795ce211c474724e147943b7b720ba0fb9388943a4e375583aa6cdb7)
(br 156
(k 7 17 0x114a2371392eb9139a8a6b904724a2a6bd991a8ddda288d49f6c1b80d7221c323caaa62893899245edc85fa61a9acd6e7685fa5322a49520ddaee49c3c992a807f87819288fdc6f3e3fb0d4251acfbb806356303ca202664b8649adec2cfae70539cd4e12500fbe112a880a05ea98cce027e0a6aa0f110283f050103ee55008bd457c3fd85ea2210dc742889db746711979)
(k 7 15 0x15320f5e85d4c3577448cc461785edb6ab69aac3b96487d3907b25522e330cc6d03e4ca33c323c8a9f00a98191c972797736994022f74f0422e8f0f631d05f2bd32d7aa6008d51e299b87eb86cd0183e5c6386f556dedac909e212b3624420f3597c6e6fb713e632fa9998d60d5ce07fa78bca26b0119e020fbdb9071179ac06e556f22313))))
(br 174
(k 7 12 0x3fc8dbd52292497aaa500b280f717b94b688c23549cf724b2709c1fd5329459ce776300dfc1994f95167f9b172f40f30b5f99cb25c92c6e326db7ac5b4f28b1dcbd2589d37467f2ac141d1b88437ab6b458b8980fb4b8be026b394a27285e9ee3190084e77bb9ac023a5212964425f1b842591bf2ca849e50b3ca0ff7fb7)
(br 164
(br 178
(k 8 16 0xaf2374a2c4e1b8847ebd3b85eec91309e6c691c82739738bc4e135a6e8d928b32b9c426667b089e72fa12f7a7f25a6c4cd21c938c6fc6f450269605318c44e7e2f90451d1bb840a7f5e86442262f4144f678e8658419739a8aa11028fa4ac93f291ab6e03028cd5204efcde07ca2db407c88433ce074aa6a3313c0f93f37e4a984ae53fa5c0fdc4a7e1d2a896ff7e1392c6234f29cf364dbfd193a770187fe6f5794c4e2989a6c3ad612e6f273692e94721975b28fe9b8b51)
(k 7 14 0x15663548ee6f230a246666d5e93b24f2e32f4aae9231452dbe03e49637c9fd4c4d94945ce0be46e07ca6d7a460776ceec94b0aae71bec1e637ca9a28bd2729b8cde0852d15b45e828dd9255a6c0a33138be40ea943fe45029ec7e748bdca44525a9b18984f13a4a2753f885be267709c27259fc4226c604ead7ae54589152eedb14c4c1d3689fa5d27b7))
(br 162
(k 8 18 0x1ed323f0e9140f1008013f2787eea1fb280131afc7fa2f5955b9c3a552fcca01318ccdabca67387e0a11128747509f943a5517a893e61258c87e0222804e225094fc4219e12903ea4537802511ca78e40a67e7629bce2253f02c5eaaab38d1e5325aad723225aacdcab211955e329aee49f62b6cc7624b2713099af265244e77290be37013b884d62631b70265364badaa27c742f511297c4a472011884a397508473c2188031e9f288c86f09a2ca68f18b24fc72ab0e99e07c8940f7210cac9b61c87432e7129be6c032f01f52135988dc1156402190c5443eaeb61f2a484a19432510b3b6c79413ab339d)
(k 8 19 0xd501fd7b9d1c5cad511ba655361fa558d759216670493881f61d10ca936c305feaf272f4d6495d649f8553f8847f2195986a19634fa5858248df3cea5632f4069b0b548994914084ba291289cfc176ac1f6016aca8641081f255d50ca589626176e7900ad59507e40253e5108dc050094474bd0892bcaab1087402b21266c4b9d008c8d2e54d8429b3123174469b0be5944daeb6c020063c640f17388f17ca2d86465cb294d8c2cce14c0f36358adc210fa3f590099c6fca659d0dc7e2113c9006464908d72211be427c501f6274d87d44cb36184d9b6e527933)))))))))
(br 189
(br 84
(br 115
(k 7 12 0x1893ccba12132fa1465ce3f3590a091c90acd268242e099ad564d0baf4e59d533a078bf517428a4666d268c1468ee7429318664e6f1abef28660f1b285ab3936849286b09368130f058660f09b689fd13fd5285092501)
(br 113
(br 146
(k 5 11 0x2cf284aeeb1189e4667280c590b18c08bd42255133aac9e05ea2250fa9cad4b2125f)
(br 121
(k 7 12 0x169a0fb9e5026d1242697093b9b2770bd24c46295e7296368240612b136898d36e3e8f797025e970e21213790f679177782407c89ac4ee049ec0fd0bd45e9262a26c8ec43aca845e3b0c8e604620c8e45c6c9d8ee5d285ac4a72c90e403189af640187ed7592b28709ab)
(k 8 14 0x1ff4508bce37635512ad964d2af3d644f6c934e23b0189e24d53b3c3f66d5db25643f268260665d3a8582364640f750dda881f8b83d42a20b2e287946a4f0bc4e316abac4382b2c4d444c9af39f56e03d6e132edb2696f9746212323f6702ee507be8621705e9431a1389f576a2062a21613051f54eb74f07e65ca409369356e17fd6e198c626390926a4812b76498dca131352ee5614b07213561c83f202898bac907f4245d4d8125)))
(br 108
(br 166
(k 7 15 0x9b09a4d9810bfd27ec82605bf54a491e12c664f25439c524338111e493fc8c49ec269e521c47c38ed0ad9974e85933c792fb2b125ab094c200c4dc4b738a14a3061b4765e9b5580d849ea4d9c81eea7428c40313497f)
(k 8 16 0xc49a77668d50e853eafc513ea14019398c264b6d299ce624d19ade5c2685c9ea5d1893f94ef7e13db4173e43a88671eab9d2ac9e350ce359d2058c9fca052ac4d0a4a092fa512e862254d3badc2c5f8b2a2e70b318b8ee31098271ae104c627746ac67c2f516d1b4ba4d0949a5d77a9e044d890964a97b7134e440829e44c3dfc5ab885d3bb6ad452790b8c47382b11fc2edfb68e4ee85189e46117198770b0284c068529510c22eb11dc0a5f0b7d9b))
(br 104
(k 8 15 0x1eedc77174f28ce83c01090b212079ca815361a8249dd9a12e76767ce8141e5d9022ecf0d62e6f1780c9212319b172614f53a1c6a2f95076cf3684adc096100a87095bb8c675626a2cd66502c092ab80101cc964073a136d5a88c40ab8b82e123497d34f2b70d2176b5d9885d0b0780c2c8596a5d25348934203094583b2ea14243349ea3b0f87b73c80a6b6c8b8d662bbab7f)
(br 118
(k 8 17 0xe26907f2275b403090b83c1ee4db4b5902b91b427093faec39f49e199b41fb17a92613484a04062c26913f29ac9e132e05216da0799f50a028b02e85c0942cb49e501ee850ba684c00b880d625f35a5cc5fc7d188cc04d6206617105a14251629c8a16e3819b05012173505cda0a1fe4ee533789eb360bfcc52e175e9e41eeb90da095b85dfd2e01166eeb1316926c15ac5ecd80433049342e6a1c66c8d9500f2b08da388496e5207b8791342a2c043c80a342e1f9bf852b7958751)
(br 122
(k 0 0 0x0)
(br 117
(k 8 16 0x134de2f3fc099d56a5274d47b46b093c09148d5630a21d257a4b3b9c438d59845c24ce99ac49a0cd1ea636489ea4d42c0be89533c76126d19935243364b08ca334a83d4b02ae269dc4e976d9b6269dc92856d83dc716905ee4d424a04956e7d3300b693ba049e67c284ca89e4aa6e1cd94ab59763515681ad27eca5cd64a1e12466061f5121633b94aa6d7d641703c5b6c9308bac49a18572da4d55808c42cb926d9452bf879ee0427878c50a570b849643484998b2be0a11f27109fbcb26d426a5f52b4b59965f055d8338d1489c1f74d804becb871960f71a9030eb1389284935804e2121aca80d4a07de6c278a346b1a83ee6f50cdae81295316151)
(k 5 7 0x6d408993481268c46afe3ede984cae3408bcd84a5909))))))))
(br 70
(br 166
(br 108
(br 134
(k 6 13 0x9239188ded41a49189dc07de12fbc3ea248af0f669dfbca5b55212aac6e035d25c974f128e764250d3de2f69aa43ea3b9e4a4ba765aa041aa915)
(br 62
(k 6 13 0x8509a42a483dd2e9a790e9c45e976125da46e6a25c841f7129842f6584cd4d2a2349c82a616681f7276ed9c61971c90a4a9e0c5fc1f507dc846a372785e852792f782c2a0d3b)
(br 206
(k 7 12 0x83cbd249dd3e312bda87fe018dd3a38884d42f388293c213912ae8ed12d250234bb87fd598dd021fde1309abe2693acc024d4b2692c9f61788bc3c2693aa09ae835b40b9a4d44f2e8342e3109b08c2877921c9e611aaf90e5f3951)
(k 8 18 0x1865c6a4f348dd1a393fae9ba07d6a4ed0a21d2c4e0fda9d445d872ba9d0b56611a86a6ecb3493c37b70ec6a39213ad449ee5dbac675aee985065102bba67a9445c163bd6a1bad457745fe14974ceb502f3013b98456a5c4212cdaa67131fcde1e1b80ccf5258b82c4b884fe89ed0d04e18858541ad20d49e7109a0c150fcc27ba02cf2e884dc368583d0a156117f94420d2d5ead7f338dc69bb41f5378aa1406a57c04cdeab39f5a87fe769ddaa1301ad41f503527b39fc5e0f6d13c6a391bc4ed0bbbde512344a1d4d806520fa8264f09ea3a314d9fcbea2672044f983c1f501379dc556a85a949))))
(br 102
(k 8 14 0x37d834f2779751f62ea9cbe71951fdca5f2bd48eed53c85e2270bee1defd91741ff003a6032e82e54ad15c9e2e1409e5c2ae0106a04060b39bf04a1fb178ea9d2e26929e48472e5d92a918e22e83ea550e9e4af520ae3ff1183cd4965f3cdf8e2252687764a41e46ad687084aac2253897c2fc93c4a737e0e2811ff8e83a252100c3f113c41aaa3c8c5fcbf52095fc73b22e154ee5f00d4906b31a84e432ad915)
(br 104
(k 7 12 0xcf0bbfc38846e1bb3c2e05dfcce6d1bb4b589434abd5607dc691d376b0dcd417051ac6a27255733c5b8dd9fe368eb589237351a42e1570a9e1d548734984230ad58aa1f997dc3437e6d4aa74f65f2ae780c55db884065f1710f562126984953c05ea1fb0bfc5e28502c1a1b919d9b45a834dd3e251501)
(br 96
(k 7 13 0x6e0fd2693cd2cd02b0e710da1e711a9e5fc34c38760fdb253eac2fc4d4217878d5408aa7e54de3b0787dc524b5f84de5acdc74130797d563305204ce29278ce27b59b81437881467567f25)
(k 8 16 0x4b1a8e2d9279b9d8661a92b14142e07dcc91184c76dd0a90992153b82c03171d9b41f7671d985de2ec1e2ddbf36a74dd3c1712cba6cfe1b42f10a88d2ad607881425309e52e693502a07c4eeced6351965e174eb08952a9e2fcfe92694088c2e617b57046caa783c8c2ec927c7977098a9b4153ba7c9e0f27c2b9e77563a0a8840ae9b0cc2690fc4613c87e252378719cdabf0dde446694f10e5e69509bc1d214bd84cb1083dc1184cbd4215491b9a86ab3c3a2e57949241715131a6c91761a3ce249330555)))))
(br 172
(br 146
(k 6 10 0x40b59c5b65f0cc47ab6f943aa20e944025ff07f4a22137b7794be1e0eb94eea98f1976e794080cf63702c0b0bfc9404db393f)
(br 141
(k 6 14 0x7ccf85fe3bd4b6c1e3bd7d58d5860d30956013bb9472cf944352406da00e7c1edb333c8a20f17189b6331c9ca1e1adc64a691c944fcf22381)
(k 8 13 0x27c332b9353e0fdd5481e510127ddcab39268be7ca26137b6c1eda0ddac66236493ef21707eeaac49185ac06316d6488d523a1b6dc1f549550785fe249b4623335d58fcd66d4f55af462331a9b9e4044c27cca1717c05a77c89728c39f47945b46180988cd246d5784c62876189e7c7e0213ece33010b929b80c3418af953b60f3c867197394455478e9ec8913c4be0b5a2f4fc62336798fe7d1e2f8fc3cdaa9612a409d4b267c7e8f0fc3c0c2b84cbf3e0942cfd1e0bf94ae3f0e8789d24a9188267d012a85f136a3c747e728fc7101253729)))
(br 163
(br 146
(k 5 9 0xe5b7d52eb4ddebf03a51b72eb28d5516a9ed1e372ef49d83c51728fc0277650b)
(k 8 17 0xdb08c2acdbbfcb6519446a59908c2f50c804a272fe5590e72008958687192a84a6e28f2ce83abf67b54ca4b1d53b85542332a8862321db24a202262ffa4ca28b8d745d239b0e4022ea0c3f63df09f8599c190069d0e8988cde770fc44fd51094fc550c8fe21511b832a73d9444a72129f858b826df8c93630dcb7e61c78fca25749268511d37bbb2b84011f8e4ba0e804728f1f87e472dff08d50fe5951e5d190b6d1dd52171189a4b36401dfc58c916bf5797e1ff0592d9477016af5295c2f52f4b172dd1600b941fb6980efd5e46fe1b8fc3255864ce3a792ac0a670c9e5fc11ea9e54a671f80898960b2eafc570eaa48c51179b0f))
(br 145
(k 8 15 0x492d7b42f3392d073e1ca212f035b8593a96c303e4925aae93a5494818584b0b62b7cba176d46f95983cc3592234d0f649292580c420d3f83f4f02dcaadddb6093565711834742b802924b1d084647e3972945fc275e92ca47f770010325bfabd343c1553cae264d3b88c1a3a19bf09fa0d3ba88fc019a97d540ae71fcb8e4f62109e7b6e899955e28abc4fd5aaab9c723a21c0aa2fe57a759e4ea7d58580a25abc261790aacca3a374640a517f0f17)
(br 157
(k 8 16 0x32291b8344e3f07472514b8fc427f6b156390cbf8d62f371f9440425146540c81a764a517f0044ec329e500439099fd06968b0fe21d56da4918ae6141bb47f1084d24009c864426e62c9144d29e279b8947e973f93b56064725328b28397f0fd51941e2f101034f68d2983cdc1fd2594d56025703cc27f1907f6b0cb4ae4c2a221e522ca657805ca530b0bfa1f86288744f868c81e662da0554f29df8e85355391f8fe3f989ce46b9510c87f14a88078a78c2a23a19a90e4feb90510cce9fc2c1a62da3f87f5155af6a4210e9fc520d230c878b8ab251881a2324f28dc0f4a895cac92133)
(br 151
(br 164
(k 7 15 0x3cc4cee0d1d738fc738fc626f3f8943ea0e9fcdfaaa2739443a0ed497e46370c8dc3ad33faadacfa1913c6e625f9448f6cee1b2aa7f1c90e4f3f51738f62f1032ac4ae71fe4858a2373f894be39bf738aa7e190ffe03e40d442c9a288c592035d19837310d6d)
(k 8 15 0x27cd2b965094fc061fb94ce1907f46f2d7b552192d67cee0bfc064b378586988b3548680cdf1b8fe370dcfe530172c19aa7e8fa91ca0ceec3031285b24469adb09cee03fe24a0f967d1e45976a4ee030d64aac458dea4727d4a9199807d4f73e5147afc8fdb052532880b24511476f94deca9207fbbfb34fb6cde4e4d0fc0139729440bfee44a03e5922761d789f17ba48016da8b284ac9bf2917faa12f48e78431379940232163381ff03ff660b03fe2883fe166f5e50c23919310fcae7f2cd241951030d6d))
(br 178
(br 165
(k 7 15 0xe5c2190b8375a80c18c4ba0a21929b6809440aaae7298c65d862fdd24289fb0c0c0fca58ca25f38e8dc4b2e92948e5072da027749394616d5aa585e694785fe622581ca88b8a4477ec3037f)
(br 164
(k 7 14 0x1b6545541ee7184fcf6373243953551baacab01e2396490a7df8a46d84d53561ee70d6425538a88e805210c9dc523f068dc9471189dc0d65e06262581f2ad31379dc72a216adb02b49c894a719ab7f0d5ce7f0caaca60f9b)
(k 8 17 0x9232e51b9551e5e9f5a85fe23c647217f8dc7eba16abb2a0d4d92cad38975927f12924b34b34c273fa6d7baa4b0329776d85f203c263a00bfb0dca618fcba0f9b2fc34c9145925d133b9fd86e51de6c011c8687ec7f4db948f013b81c8089a88e54ed93494e62777f10ea337aa008d25fd25d00434648f069c417b83455bfe964f08a232b279c5f4db0c02033b8c89e7104ac338df85fe02a5094e261513df285fb9ec5fda4b0ce37eaa0bfdce4c984024b13929541979dacc2875c80544fc250eb9cd26e52da83)))
(k 7 22 0xb96f924973e008923701a2c342718a2c8d92ab3326c294da49723701f37185e25561a6efc7e2928eab58fe290513f22f4d9fd5602925c8a49d8ac96525862530186b681b8847f5988525a7aa0d2e8c8a43cf22b85c83eaeb573ac0f14f698e866fc0eb083f1035ca884a615caf4aa7e71ae592032ac6e178b25941ada7d06e213fa6d56d65eb8d720a1b8e4a91d230f17))))))))
(br 115
(k 7 13 0xfbd5af4da9d3485dacbe5501204868e46613c259c273a3250d9b3c52b1369a41e43abd72a11880d5cbd3a0982662654586218a7dd1657cabc1704ceb59a53c7426acd423be14289e120fdcfa3be5250ca269d4a894d66935)
(br 114
(k 7 18 0x2149a54a348131233308e9728119bca241f9e5802078a34fac299348e8fd0b2e04615793e9a4d66f1d5097472859b8703b00b083f2694c8e5963a00d848935d5ae4eece3f1d6cb1da542a853c7d2166d0fca2e4e47e2049b9600a943fd3d8f6fac2409fcb81d17b09dc663f27d08627726c4828b925cb832948b8549e33135ea842b818ca33699b35)
(br 117
(k 8 20 0x19d0a6d4683c04fe711fd768f3b4e89b3f9a5f4e2012f2253a4dbeaecef0e2165d3a9e0dad6d26f1bdc63383ee018707e40fe42d0b2a4b1188a950b5da95ad86b32cc1f100abd2dc61f02312697c9e23cd3a89b919ac8abc359a24060e212a55899ae50231974d83283d4ad200aae1e0462fe0a0249577279beac33610970f4b0bc0261429752ebb8707e16a55db78969d4d8125)
(br 118
(k 6 11 0x26c9a1a934044adc802d2614f712b9359606573585ef49e22404af72810546a641ffd36c28125)
(br 108
(k 8 18 0x18adc7f1aa6c54652904c0983cc5c312f80d862a815eb1831d92e57c6a4f2685be86a1889ac45680c633e2b1a05ea9e35099166d40828264b816ac04b73c84ca40506a2db24a2b5026d0180c58a5b26f4497814f2357f1e49abe1e0898753a76ac285130f56853f8d49e4f1830c26a4fd906afee23090e352783c06f7a3537864d030d25e34c3a5af848348e99cfa3197508bb3a790b967349f5429e2e8029e6a055f8f)
(br 106
(k 8 16 0x6207eb09dc0a67b4b2c17269dee53c6a4b4ea6c4a8105ea27b2f241f71789f1217828c4972dd3c04cda5c1f735188620ad2198d4de2518adc1ee03c4c9a333b8ef3ab7b95700fcb58e4fb0229098c4de3087d739c41302d20291e8b613897812f21c814f2620212cf26d188bd6ed21300a5ecb34b0abbf9b62dda41e1337c0824da458b8ce179b2cee3687fccf928b3ada4e2010db6e7904bf93d40936823813b9b42e27dc25fce47145994fa260ca1e2eb704c4c38124c8123357c92518897133b902315c9c806b944abc3c0945e72e660a36532d2870945e6050770bceae4db0b9893d5bc3143ae40b4201fb5b9ec5c12079dc13b37e3b0559409c9894fab)
(k 8 16 0x1bcf209058c44ab70fe42e0ecc5f4f20fba1412d2b73085e63eb750a0f0b7cf7d13cd0a09691a4061cb5508d6fa310b82805cf0fc4ba176c92d593acb4182a5280cfb5702409b5136e313ccc8bd558d44c664d1882572368245eb74e8d43595279ecd2130e13c4156efe2f0266c9e189de547704928da093b84d0b3a33ab19c3326c589ee8918a544f119ebf27b80c4a12c2b93957)))))))))
(br 84
(br 196
(br 166
(br 152
(k 6 13 0x258d4f24d2789f16325998bcde25934d49e378bde79425558bc7c0a198d44f25089521127984dc4f053f837378bde46a3e02278667917ac8a177538bc7c0a3757)
(br 96
(k 6 11 0xffe7b3046a0f33c8c10799c84e4f637b5fa343913cd7ecf0799f84a03dc2f117d9824f27faa4dcce1fb06a4a7f0284e35608f824c58956efe1fe942dd373910e0a373f85)
(br 118
(k 7 13 0x32c96311383c5c07b8c49a4f7105c1e47c83cc7123e416ba1fbe99149aa70c55e490b01a8e6d962b9893c079a4b8a144f5e84406450781f22e309ec93160a124d21fba34078b99ef5644b2489cf30e35092b29e420798d4e05ea9eaf5384eafcf6f2bc22d9348584e11078b8d9678f66cf716721241e5081f6268c4dea9248cd9acf3a223537)
(br 104
(k 8 20 0xf407dc2928150e694498235aec9e6917ec8660f10945f0a3e0944ff23cd740f1027018445f2a17f91e6635d24e7887088d40b2a27f8be14111781f6a302f3558c934462f9b5b99a4d07f4cd0bc54e224acfd90d4c26909fb26125678bded5ca124adc4a01e259cf4581eacd429ac4f717dcb21fb7081e2bb668f24557c2c38b2691f0c4468524828496b6eade84508143f6e11bd5ee1d9124c70a3d25ab184926f1255e3d26a9c946232066144a174784af607980f55389416af03c76445fc03248946b508491e89c1f64a6917d58f24d188bd4e6919029081e88eadac4d352145f703f3199a7b382cf11f2d319ae8970b564d2537)
(br 108
(k 8 17 0x258f0fea31b87884661ff97fc189993c7f27878df7418bfa1d468f12c699a28da6636712556110f11746664a370446e1bfc92110f8dc3d3c078859ace973f894d40f24adc3c8b3313d4de27250892e9e0193cd233351b8bc7659e478c2a1028dc6a7f1fcf744dc38d44b1a13d46370f3787fe3feee080f7f1da8b2c6b43c2fcb343f333250881f0f08a789227019bc9e11349a8df641e6042199e45ee20f937c6e07c9bda7061b87faf17f8162f74259e822254ba0c3cd305bf0e5331e8580c4ebf3b8961e35129be3d74670bcd961b9a93c0aa302724abc7a5dab3307f4fe352585)
(k 8 19 0x4f2e8cce2388945e3e10efe1fe8924a972dc7b13fd760b2f12ca9adba6938a5d075a4f3506fd175b894cc5592a5c7ee12cf2d683096319519a4c291a71248d41ab8adcd6a32783325abd25564f66a54976407b8f28fb418cc2f724c283cc03fc2f77112c1ed633dfa0d7794c214e5e711291671178954e0f3d905ea27f87eeba07f2d63545aacba25851f014124957e71d93d87d41e41a69fc4b030b91a30867564a1383edc2e0f312c832700c3c1609febd468bfd7f62ba42b237))))))
(br 164
(br 141
(k 6 15 0x1607c0a2ff0bec568c7942df5ce3900aee53e53793c721f73994f552028982d141394f95ce2acba5f05130f)
(br 151
(k 6 13 0x2ac0b3b80666b218e34660b679ec3194f94ee0318beb9c846798c5305f2acb6c227e4d25e534be9ad828d6aaa47e31370c4a6136240626bba2862c6725f82fb9845fec6e719)
(k 8 16 0x2b94cc9e5312c29be917940a7aa91384f121ac446488a58e7211e9bcba6b0f4d60b56649b89838b842231648f894315593c150a3180c626e2782884623307a15b2b79707b56852e934c62725e57d03701a79124a114387814fa5d428c8316d8ba4565b6d3d7a85051b844fca43926b94aee72158a2f9945e2214180a850c45e2e713394624d2985beaa413c4a64d0b2edf8b77d1e5645326992e17d1925dab268bded0a3e26aacbe0a2110e254481543564d089c8851fe74500a2603382d9ab72846245335b96dc3c3132c0a31e512c6222213f7f)))
(br 174
(br 165
(k 5 8 0x2bb288cba0b248f865ce2112817faec4800a4a6c430616fe37)
(k 8 19 0x9e873fa555ce700e6d2a011f023164f739fb94422eb940632373d07c051082ce51973bfaf403c40afa392bb9e547285a3ccc5f7225094fea307e1fe74d8040a26bf09fae73552d12161dcd21119794650541be93d7e03448455ebd1292c5e21a84512251b99f640344b0c0bb620e25c2a3e7190dcfc1bf51e1fb73b7404f4e7004dc4a665235a24920e6acab17ab821772797cab392caa47c9227ecb2a903c53fcb2a09227e57d178e525278dcd27d738c809bb8bd2ca6e52797cd63e520bff34d9a5303dc950eee549187313566b096faa3548a64ac39ad643e2e8cf2bf8c109e65f198f99c72370fd86937e701b7))
(br 165
(k 7 12 0x1b814f21fb19f228a6449197e5d4188c72be97efa0a7e119b894f5128a19549484bbf2f994a3108bc4143e1908c182fe51b86e62010879c333a278643f365c92422fe2e60c6622a7d243f9b5d0b)
(br 167
(k 8 18 0x1c95dce129240b3e8f0620aab088e4188e4b2871a8443f7178a7c7dce0dc441aac8479674092faa3e50caa6740a4a1f8f7ce5318a3c041fce87e6c2c4fa24a6850dd7a5313250b2a9e510cea3f24108efca05fec68f3706542d5af44e3e138c4dc0a9b13086756efa04c5e2db4d89daa856ab4db6658f33d4bf90bfc2fb4fa144ae763548c85ffbdb75cea94780805ea4918845f415ce21633f29)
(br 159
(k 6 11 0x210f816548c3f9c8644edfa3c9c65cbca197f14828bfce5327d950faea6c021607993279c9)
(br 157
(k 6 9 0x843e190b3ca478c8e41f418085932229c97c49952303f5649648049c32e52587c4b0fb25cafe010b3943e192977)
(k 8 19 0x9958c4610a9f1911b9d8d529b008983525897923293a6df532190085a2418c4e0132afc2c060a7e3b8af38afc9fca4a8334837e5739470ae128c8c7c55af5c2ee13c9794841758d367be508a649eab057d0e13daf536a327be82845ce373f0bf7d0f85f61f87cc26e251187ecdd85738083ba74971ee763448db65429767d7ee119295887e2eb6f94ee20dcabae77f4a804c36c8dc4a652497795ce772588df47f09c22bd4d828dcfc3bdf85f63241809485846f29286f1110947d320555879ab7287d642c8d7940a1182c7c049d1bb9d3edb57c93d))))))))
(br 166
(br 115
(k 6 13 0x111fb25460e4d6743e3f6b3889fe670d4ce3ecb01f76b39278e2526111808c1bf0f49fea913e1446078d492ae2bd50a0108f709fe7635ec85eb82673840fb85ab3925)
(br 118
(k 8 16 0x4577b5427b891f2b707981fc8c416d64f08ae87ee058bf6496d13e273184eb15d1893dc44db6862495784cfebf1387d407d5b57e9b019744e31290b09c226b8b0de6bd188b8286217aa24030aa10b83e601924c55e285d6168a2950ac4f438ac81f297a0a796b25c0a4926c1ee6abb06a17278b09428b115113c7a0b007f88f6f0283cc7fa1fb33d0835015d8f62217999cb316b70c49e2e7211a610325d1b9e7f5903f703dcfeb27b051fcd47201feb2354f21)
(br 113
(k 8 15 0x4a970583fa96891a80cd20985c1307b80c97cf12d58ee175788c0b9e950b4e93a95031a4d6f4954ea246a9e9d40926340fea7d2c06259240635129384a4b4e82f1b7a2592ee2f21a925769d12a8cbc4b0bda5fc791989c9262a2249c44a6b3f9e4ec5f88c2dd6799e5c5e2481ee131386fd03eead024a4e99e3483e764bb1289dc492763ca7807b929a4fe6a32064c44e053396407ca253c4a12cd36e230ba84320f41f64b561bdcd2052f39)
(br 117
(k 8 16 0x713599c0f358d4ec17889ac6a675e9a47117b256e763e12447828564828290b02c6b7a891ab76974b6119a5417ca98e146a67253c946c93599c6a3e021e87a448284492b712999462f33db26754b5aec3d250f09281253d82ce32a2edc4835d42b24d6f20088907bbda5c6907dd2e4f71129aac96e028f63511710143e975b9da8c890f81137b9c40fbbb0140d82356116e2946ec9850a7b4e8e2a14e9a94601796b13e928101fd3561214449544759fc06c2811392ed21c52cf24fbf1769d81019bc62271ec187a890beecde349a93c067913d9e3c7f339129d029993e1fa99c061e1aa747a96814919)
(br 120
(k 7 14 0x670bab73db24ec1125279e8bc36e79c46d2f031c44a6a33cf41e1bc4917cfb3fbc519380c5ebabf0fa8de2c87f23530a0576112513bb25e4618c8a2f113f4ba2e7257fb555e3f8fee92830798f64259b524c6af17d85cba4f976fc03ee773b0be0a16a4643122524667736a5c95199840c0793fd7e953d0d3826ac905)
(k 8 17 0x28d7a76855fb24ce6b0ba078858466f0992c1e7a03391923d8d65ec9030fb89603ec94d2c93d5dac807b8728907d9250a226925c14b29d0af97658cd422485e08ef3a259e81f64a32308c203348beac3c83d77466b12a8806af58a5c7a6f0f4287a0313ab1a8114b9b0bea0d52c4cee3888bc8c464021a46a96078a14c6128089d7765976920792cf4c319b061637f9147a2603ec1f51185c0eaca230b341fc8d506630f8162d42028445c01b18cb866c11008deef201816032316ed6054931397f))))))
(br 156
(br 115
(k 6 10 0x39d8c4e33e501f70afa2725b69f44c1e71259e81e66024a3f002261f494f4441ace84d0a1119)
(br 118
(k 7 15 0xf73f8624e13224f4ee1e878c40618a345c18bff3b59b27d4cdd83d4185dad129735394e59b18b08621ea242e316b115101fb125744e0bfc2fb2989db407ba6c452eb2c4eb95f87ecf46b3141858cda34784e114d9e8cc1efa5197b96311705)
(br 108
(k 7 12 0x3b92c62db1dc4d6e891f57e2e0186776a0c973e178afd942e7a195b42ea9258c4ee9b258bc5c2138d45c056d1897eeea2368bcc6319f194d91703faeefa163192cee1719ea5492c2db6dfd1dcfee028fa3500c7fe16b30eefe4f3e89edf543d670f)
(k 8 20 0x19e1fb479b75669765b69dc1eeb52b6c2d1231199742e07994661a984669b079ea25f433079146a1fc984227b03ed12db6c92a77138d46637b81f6198f52422610ccc237b8440fb7144a3df49407f8ef728934844063683c7b1a858444ab7449392a77078955207c44e770b2a46a7719896766c0ef044ff07b9856e07f86fd713ca24043331510fe55957c29709d6eab30f28e3124a3101f7a7b518bc15f4693c877198f4d3ca4b0ee96f2b309a272c06099e56f1a07c44a351f46a07b894f566028944d6e03270fe7b1736894bc9d0b924be33315121))))
(br 146
(k 8 19 0x1ce6f1285ff97794725710b9e0407bb9c928f2fe4cc492c84c1300b0c3e8b6e12c1ea217883f0440a0fdc7cc46aba032c4023e25028d4220f90bdc02aea6c06116dc1b64354901422358f332c410c1bbc2f71f91492bb0236d2dce1789dcf43ea528632ef2b9c7e0190c0807c92d86252773845b69b3d650b1ca114c93c029f2b8e4e119bbc7f700f39e8728f9d02825ac41f14d99afcbe162f3123)
(br 141
(br 164
(k 7 15 0x129e8bc45e357b67afc0ff42cce1e01f327aa14940b717d3283505a28333c8d43f6f6cf079842c05452eb6c1e2542be9b47c050c20a35131ecf53aaee70453d408cb7b17c4fea51a8583f95cea20f5026f3ba29b5820f28844e436df9f4c66719)
(k 8 18 0x1f99e289f91432f28e5613eb64023e194b31833e573a648e04a6249dc0f89997cc44e1631666beb9cf40094a03397f0067d1f38c154a23571f47d59029449703ec9451028949ebca3e8e5ce7f021e60a14f6139dc660f0533c4a81198161eb2046846b7081e607da85c4de30844954471116263501915620fd8fe48bd531bd8161fa87f62fb0536544fc1a62dc20f6db3cf5021339384ce995882c1f528f3818bda886a6730f28f80305995c263bf196d))
(br 151
(k 8 20 0xf734e587fecf5f88c6b67afc7f020320446027704666c60bfd0c92804ccee6bab1793d7a7281fd772f9894c7f02329f29dd12857d73928fc62198d49e311dc4633e500f3bd0f4536785f29fac8449dc06e7ab1eef43dabb853d15823f1fcd66272042fae763190640b2980f957a0c97839bf3151171d64f31b5857bd03128046606f55f8580f377a48cd62b2370d4bfa50cd64943d198f64a0204a6a4f2cdf8c8174b2e63427f80a8f2807d53edb0c909dfcabab107eb2e7288e4021662da02e35bd558cd022f8cf94aeb237c9)
(br 121
(k 8 14 0x217d0cb9c162f82f5194584c02e7790163e0510e495fa013d01a3c3f5046c6010b648d66942b252c021928964513f118599c01f24a8f3d3191e065f98c02161fca348045e8f08725e6040947a9677e5298a6db14f541602f94a60798f437da2e184c3d936e2294c065d118f20b298781fc5a6462f4508ab33bb252ca61614edc96570fbf07a4288b252c0607bc8b74b55a9898d60b23f813b85a279413ab2ade402859754d8c5c00cba723f325dcbe1653448d31fb242cf2231731)
(k 7 15 0x145ceda815b9e4790799d0a25c457d023e0580fa88a8d96bd27985b552b7408ccdc47f80f139bdb66d73864a6450b1701623c34b8a56581eaca673b8cc2152b0c3f96041b82c321e3332896536b028f6ac0f707c44233e9ba14a22eb10023565af4dd0a193b8840ada1ad0b862f2fed2f02264a31))))))))
(br 165
(br 155
(k 5 12 0xfcde3d5897c7e2a47d83e2160f012e86b9ca907fe3f2585994eeaf293946ea99d)
(k 8 17 0x8c03cecc54f24a99748a536bd3daf61852619e4522a0bc9452138a325075ec3891982c5f6498817888e6c4a41b25427205a14f15588127907a6cf6bc5289058379f9c865cb3a0a82cccba2f98889da17d9121541e67695574244584b0d128a1a171480ca246ac9552bd5c19e509770ae0d09b105d0d8939432010e848781a1c8643a557287ccc2d2c890fc3ff25b0c8a1732aa4a5620f00a352e9dc779f0caa4662a0f58cd8b2bd1640a3501ee7e1d7109e05552b92c725e4bb0cba29190908e740c0b05217058ca942f338cc62cf399d078d2cb188223e3a0255c04c2a841f746889969ee52537))
(br 159
(br 115
(k 5 9 0x290663a5f15c327efc1fd4f8d62e6c868cc752a26064342ea59d)
(k 8 15 0x324c9135b85f92aa3c0a1126c9e555d64b942d6652592fa849b4a8588d62e53ca24cc77166037188cccbe522a84fb5faa40403045324f5bd58e95c4c1c80b56570c89a65ca2f2a40dfc2a506aa39116293e06193fcd8a8de54bba24010a8fee52a8063c1fb92efc2c35d58444a876adca5f30ae5bc957717dca89331a52e7c3403af65f13d303d41a9d1561983cc9f5b31c496ee0356a253a17d97d8c259c86457d88fb19cda74fe297d1fdca337b0b1707f0f954bcb3b717891f611eb2deba558195f1c87cfeab0e6543ade2f92c3a959f0d13cb247d9742c2a2dc460b0130897148c816235520eacae2208f29125f053309))
(br 157
(k 7 19 0x12a1ffab42a12170962312e246e1e174ea144c0f8787f0f0493caac5329be2c2cba2374accde85048e9c111bb4e20201f2fe4a08c651199cba85397f875395512969d7707c06472a7252a87f0c1f60942f7c3b309bb40110ac94b250963a7d42c3cb99d589d008255eed1e8ca5cd60047356b91f094126e55bd)
(br 167
(br 153
(k 7 16 0x3946a3f08b1ab55e0f2e9488d920e8ba541f87ccf9618e52cba579872cd81abddc13e5b239190b9743c2789184817d83e4220b87b0c56e18d4390ee9b1994ba649543aa9235cb8c390eca8a9920448797008d4647e1d09b1)
(br 141
(k 7 12 0x9d7289425849953a5fa1c333804b20f1c807daf8c8023a224581f24a09ea0f930a1c14f403044c2054ff90e0311aa9641f7578890e0a7a5e8997e5c04c169517cb195a031eae825570f118c2691c4a43a0f0e2d261574b35)
(br 123
(k 7 13 0x11a540a0d2f52a16b14e92cb903e5c695068f6649287cba4b6283e24742120b4ee184cc50352a16b1018a9118be406264b4e8ba9506896bd0905866e57a0d1187c4a8b0589a770e5c0583c1f205f1bbd720fdc169d0184c1ab9c3324128465d2a121b85ee399d4bb3)
(k 8 20 0x14582c7e67c8a47237017928544864024a38b2423349b8fc033a4bd7a54251f8e4320f06a54851ca9c644aa16485512c64483d4b64b1a5574162b919dead1181848be234fad941b180d4265078c894a53a074123f2ae483ee1fe614d2954e9be18cb050c9970e2c8488f70fcc16610116654899d1291a55008250b9ea2615422202c1109014ea54c938a544f55192a58148651a6956ce99271257d509554a6fca026523e951c8fc19d4222010c8d4255443805863e61e506a526e088dc720125bd))))
(br 166
(br 173
(k 7 14 0xe59d3c8f29559d7822394a83c6a37bcd68aeef6988aaa07eb1611044641f360bf29bc2907dea540c07ab2d86bd448321f539ec9b45b2d86221cb5bc8172b5607f9ac9f547a2d8d5e1faa558a09546aec115ce432ab0e43e35554aae8afab1c40f1e52148ac32e8a5541e603cc1ed91aa547272ee936b25f888184a7f55823cabdc94b)
(k 8 26 0x709060789ed0ac503c44fd4d83cc9ec9428fcaec507c83ae53da158abf00a29752ac338954830bec8b5fa2b4d3ec32e8a9ca0ce1abd3edeb107d5de3bc2fb0e6548a5e0d5562cae5d23032589e25a5495ab5eaea7c161b91ce81ac90a4325d648192b3a0a40c6e4eaf83d2bca06404873d95d6646b4ac83f02cba29078052e19af61896b40798077e0b2c725865fb31acb1c9ed114b01ea08ceb1429044d2c31483c1e60b0e4320b5d4b17eed4fa598c1e29039b114ba187de5d03044ba67cb0d3e96c65792ec446f20dcfc969502296614a8dfb41e0bbd3d))
(br 164
(br 174
(k 6 10 0x4d9fcaba9128657a2fdd7a0a04a22af4b5ec48114b56af408a5c482dddca0fef226e5449ca96bd03)
(k 8 20 0x259fd8c351958e74f2648f217ea6c0332ab5927907a9489d035caed6b251617b97cfee73b992e703d4aaae2f9557477d34b0dcfe3f7380c4b3f8331203ab096b92927b4de4be0512c0ac50be66c030fc6e390f956b4c93bae596f58c4c0980d74526504a9b03fcbaee9607a84b12cc3da79e502f3438dc96527f5e81832572e8e537c976751612ca5167f0377448f2cac67a00a19ab728fc3a255eb198b36af151fd124dce8555d74b244c2a29bf1dc770193ea5555aea2434034e8f26556b240a8b738bdc91301be87917fb9cfc3f15db1a6b9131f81d03cd3a3f132b5dd8c4e9dc0f3748994836a428c7ab9bd13a37129e81e3ca9b3bb1abc2a874b2d3c94b0b))
(br 156
(br 173
(k 7 19 0x7e17e9fc4a11079abc7ec94b5cb8e7d8612ebc4d8457a0f925818783277818444a17e52d8c4b5d1195400a0f911f3a3c4b5d64b19955207dad468f0f1312a3f175ce3f5e89dc844aabf0c6a909e981f2bd031288c07cd78a8ca2583eac1292cbaaf191fdec487e55d78321db92a87c6a6501e2190ff252c1e16017f89bb46a6547b182c647e239d)
(k 8 16 0x7ebd1aacc3a08f9d3e318c9547ea70f975e46e1f8c502af46e07a83e5a69f037b0f8d5665f47a7cd637065e47ebdb92e80587a7ead7b5e26195ce5d0281801b18c8444aaf05dc9840f501806af191287c22021940d579411173ce111d728fcaa5d0061e63578cbc83a1932abcba2cfbcca0b2eabc452c2283eac52e82ebc96258181e4736309741e3d994fcae4fa3d7e0f03c2c640cababc023e088d446a537bd3d))
(k 8 21 0x694caa512570c8fc9e352c8043a23d3e5d136d97c372cb9e548a3f631fc3c950d018d61c97c049e5715cfc0f2f8cbc82f65a25640a19008346fca234fc6ae72ba643201bd07f96307a352e1f3f8dc0b068010fcdf432370f23d3abbca02cba05ac81633cab31aa58741bf66c26956d98cba27f29543217cc040fb4f35b8c0fd088879b4a8455cbe73bf8e70127844fce1008f975ca3fabdc2e5190f03f672c1954ee464b7901d2b8899d2c1d79c93d))))))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x21000580000000000000000000000000000000, 0x58400a00000000000000000000000000000000) :=
  (br 140
sh_0_r
(br 119
sh_0_br
sh_0_bb))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, true), (127, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x21000580000000000000000000000000000000, 0x58400a00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1.result
