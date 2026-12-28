import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17) kernel-checked branching certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1`.
Lane-parallel unit propagation checker on 279 cells with 7 automatic split rounds.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1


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
private theorem sh_0_r : ClosedState 279 (0x20440500800000000000000000000000000000, 0x58000a00000000000000000000000000000000) :=
  (br 116
(br 105
(br 92
(k 8 16 0x22446195599c8a1f4dc4a450582ad40e024502f14798c88c329395c5319ed064163ff994fae236f793cce72b90ab0c71118649e2693e5de574db4c9b7203228bfc16138649e45b10135604a6da772598c804da0e0a86fe50fc964e6ab42b753e1fa803ec9ce2562327a292ba9267303d5860900b03ec1ea37f9664cf229beb0c9c2282ac512370480406253c8c819325522b0727b94cce158041712253cde994a409c846a6c9ae264c6e292b81ea0e6e8a82c04e29b1c2650b8d4ae06086f4ca49139b82e0c5983eedea5124544e8ab92253c712282c9e031999)
(br 86
(br 69
(k 6 14 0x22533ba655e97a9310ddb844a9d728cc99448e4e67d01544ce11a6576315a91454bbbd490a62ae502b0d767d26524ce9d5ec68de151caf4cbda7b)
(k 8 19 0x20e2270d17cc26370141828165702a0e243fba0dda792181ef457f8952a3d0567931195c2ec34c86455767302e9edb0559c4289398ee3427aa24e6f655f690c048ec2a1f95e9cc954985412b55105a487f3648157a3d35473bd7096493511882c8a927928d124915219aa790bcd57760e6026731369e486832527c8fd4ed6489e07228943243328090ca2d5ba81b8380a248a59224549e19991d46a07a9ec86b5234640abd73054ca5315fa535e8ee3402a27548a154994c0f5495111f6bd249cd3a264fb09e07ab9462a2b33982e2117c417c4349ad92354725da2bf44ce643053d8cfb289ccf64309a9a8c090667407ac99cc26edbda5))
(br 106
(k 7 13 0x4c834157a52468aaa64dba0ece69170e483fa26338a42686f2172484946c985f2956e90c26a649a44267349a44260e6722a25864f546831295982601269c80c11d4a94261a120b8640ac34fbb)
(br 98
(k 8 17 0x126c302cb2030095c2a4e08c3326dd0aaa4dfa19c9fb19322406ae235d90877049ac54035711828e6a31ff4c39f675d8947948d48863cd48a8681b8293d2b26a249aeca41e227944320a42953648e69428bbd060b3e07d89ee1ffea64c862893d97b4bb1d825194ab98a5ec2553e1f90d39945245d9b847ba0caf40924aec0a46b1278967d12260641653b91c80c6e2b36ab409922ca19375d825720b839b)
(br 88
(k 8 20 0x14a24cf332d50980c5f329e584a7956aa4a6524d2f46a152287f3018dfa5584ce312a3194d9258619c520fb079291a9d41e21765a4c93131961a7ecf45f11485ea0fc81f2cb17a526b17c4ef925e89839729b09e797ace1d41a06dd51aa5ec0ce4815528a49016249ea83468bf509a24726f1483c94c1e2712965807a87e4b31a1327399aa575a8dc477a068e223791c8f445449c4046402e483dcb0788af312834620206bc8a8482e9324a95940e40a75097d112090788c85c99c34f)
(k 7 14 0xdfa3fb93d124aee996029bfd22e676a9a881a1fa9cd32099cd3396ab29c9a4426c33da7d4c8b2207d83f29509bb43326192b914539533e49ec273a2981f60af69edcca4068cb0ce62e2fcc26e502a45514ca263427fc35150980a6c0fc664267333a29b57283cb490ae0d3528ca64e4f651126754a7af4922943))))))
(br 99
(br 159
(k 8 16 0x8965f4ca0cb1532655a8442703c4d632879b232596704e130d11404ea1119d6436fa1ac35b23580b39d6644e2303d436b5c30900fb010750bd2c983e436770443f304e1e770b97e53218cd2832173ae29659c6a069d47a07d9e422017d0300d3af791446090d8ee091883d4422750df785bea35b6188120b7521d224311671d70c1410c6a26057d01f9028580c8a0103c412b5329ad44111989)
(br 87
(k 8 14 0x214662954a240a03fa334487e2990967769c67f3c96e22014484424b59b3cdd80fe82c3512b5531e4b55f883507c9fe24ed3fb87be808d483fefa07c80b128d5fa88ce6299c1407ac39461d59d6e1a055a82c8d326f9314485128410d7f1450a4137e84807881f2a933e59050a1e06ac40e079fdaa31850b4910df49a8924a35b6a21b225320b3e814244ae3559e492755104a352a227b066f69b55b541ba9219ab990e1140bec0c2f3935ad283e4ee730880a532188c22ce7b03ce63521a1c0a518919)
(br 186
(k 7 13 0xe0537851c947dcab46e2ecfe821b037f81e3928fb9254291a114287ee8f3f8f5e4646c9b4323d03871d40ca64113c5761be4da4a6a844c36e824948262189ee49dc354d657113a432a23d3a8bc5b30a13c4223f701)
(br 78
(k 7 16 0x7b0ce66501feab0fe4c3670f191a94d52e664aa5868f7fbf1982d0a233d064164874a32ce353780a0b6d94d5c8d3db983c350c964ab07c30d03c6a2ec0c0e0b19688048a61afd5c572303e266402e9424a3191a92203c4a4ca07db98371582c14a6b57d0d40380828656b12a2024055189032f605731399cae2a4ceb70fe43fa54b444e510513f4e6db7d11)
(br 69
(k 8 15 0xd4a568c381f9d2a241407d46a7b24b14350ec35a8148c49215456e24b2888f452353daec366504b988721c024fd091ec410bedfca20fb2ec362f8b98a21e926283d01188151e6a2c8a4228f098904489ed03c40f2306d0a0f5d82be932028341c4786de3a80c1a00c1a71099968805c2a89d4120a4c92a0924869188571a88dd5111ad43ea15e882d3618a6d1e478184888fe41186a769ec8f743423b568b2c0dc382dde9945b1)
(k 7 15 0x21d8671058160d35224649923029576883c42cc4815cc1e11e1882bb2981ebb1eb9be89fb428d10f6295d36c37f21544e692018ca1883e6e6b92991a078924952243cfa0ff1186ff1f8e48e6c33ed59281e2ab13b0ca4737d5190ed107f44eca0501f3cb01e2fe1faa4dd807869c60617dbf857a814a41ea3bb410a6c951816ecca65b74ca29b9b8c3cccbea936f))))))
(br 117
(br 103
(k 7 13 0x78cc3f835862321399344fcaace61912aa5140d22a961542a55da45de22571d41a430e115fc210d13fce62ccae9b21529cc46568c331cd379205a0c8b520797c4221917619c9059cc5ff47a6819a238d5ce5956a9aaa919a543f2548a46a7f7111954285085ccfebb21542b14d8749)
(k 8 15 0xead86fe250983c3568a0c4e689cc3c861361998d111328ca66c303c65bb4e895cc57986f14541bf8db1aa0f2dcac513492180422b72cb5744374dae4160d09a980c596a8942183eb52250988a485a80c16079b9ab8e41f1201e20f39bc84d620346f7633078940c365760f0705a2844ae4d891929428222548b2ccb129983c254309a344883c5750c3b15947333890e5e370c281ea37c020f110681eb42250020d871c9dd0600e1c1a1f5628dfe269276a3))
(br 120
(k 8 14 0x9913842179a86245733818dc653397a269b77a850fda091121c0fb9d618d8254684342918901a18211e9461d3627fc444605a6c2fb0089a49263b1181f6890893c09f2ce6f11136fe077189a4aed32823f8257f0bcd32e165b39455241876730446d768f0316a7f13e5722292ca1d8640ac34f1700628828ee44924186c864126c5f102484f253671100aa2492086d765c82c8a33121d87622260a609c925026ed12136529)
(br 93
(br 101
(k 6 11 0xab9441e18a2b7c0fb0f07fca2139201f1af2488da540f07ffb4275268a44a21307a98ae511ca0c26c589)
(k 8 15 0x92ed1649c6a17ec441a81cdc2202d15ca249e06a06223b44ec510b8966224f0d12413a301874d90e9354a5436db5899e033b61d120723cc36577922774ce53010c4cedd4f5c99aac53225524fab43bf0220fed07f428b7a1d3204e9536b5068880f670da7822576f27a0c426645034a20ff9284c87088d81e48de37cc81c36111642221872655e241d5c6de217328834391313f0a9d13bc247c81f2dfa1129da95131104412952bcc8213a8461d323692760d484364188a1c83142a5271a86a1e74c3908e6574388d18451b82c1abb21418874d114781805834623d452b9340295018889a5708c3a48a987288e40fb4f17))
(br 101
(k 6 10 0x248ec1e0b31374d91666743fd02a6c8b6eb3274f21b1d83d40b284dc399b228c888869110ad40f90f05814327f411ea8413f607883c1c1632094589)
(k 8 17 0x1cd122346bd16e8ab50ca0cd95f91402875a9085ff079cd2b92bd55b9486eabf4e8880211438e53c5789bc32bd21a1c231236764180de393339fc7fbb00ce609448149d3b1fd7a37880d1ece275c2bf03478164c6c2f92246f3fa9aa50d0471cf83e60f67a64728941a6ce3a100d060d10c013b9881c1a8a99251fd523fba1dda9533877ca93bf0e10fe31da930fea754c7fd03416fe8292014060d1393e1c0e9b1b8653a3b53b529b3b53a17db39772602c8f9e31ff5250420cdd737a0127c5f673256a4b941a2576e372a489326ddbf33)))))))
(br 106
(br 164
(br 105
(br 76
(k 7 15 0x905fa8f6990986090c925c48f4f34c860b4a9186f1478640c6d11e576f02e1864460b0193e4c22191abe46b39c42a0c824b2b73e8bf48d70a542fd648fd42f88511551af53bdab24f1385fa933395c431a0bf4460f10ac0f151af50c9ef4a0bfc49712195cc9230fd4b21c4cd2a5f0fd7844191a126d7127b8043e614bb4bb42a8d7b1a931cd26a4431457a132baf99c4317ea4c297169)
(k 8 21 0x264c9f46e548a90cab0a3ca74a22fc833bb825062897e614ab92549cc6e7d3f2f41626078af8c942838be4f75e92abd2f9f8e6956941a5826bd330c9135483fa47c8c725da7317e552dd0987eb2a01f3614a8fd45f90bf2e71a4295626bd695f08d5f5485eb0a7e5ea48bea1259d0add0999f087e130670fd526fd5284d2657192755259dd3e8c954818170c07db25ce34a933e11f4be5503ec39736180c77109a88c9ea0c8d4550141a786118e4a0c668508a710f9a963473118981fb47914e2c3098a506734288cfcaa13766d))
(br 123
(br 181
(k 8 17 0x3e62364d474a3f098ec190a4ec1501ce3268701966944ece1c6fe07528fe07ea94c2062793338a41e66f119b406d30ff43c13ccce1e85099cc52763f212a94a43915fc09b3b8ccc566b01e8c03198a4ec7e72498c4aa3f067263b14b7822728730ab82a8d549541fe9543c6b0bdc4e032c81c3fe0cd2b26378780eaaa9b138caaee3f59853b13fa1c3f70ff47e555489e19c61313aac1301fc613ad35b781e1301e18fc3f8769)
(k 8 17 0x7fd460c85c263bc567065cc3b1382cda426f0526610d19c8b103378ec6138b4cda6f1c4668cab8637b0da41d90ab8052a89cbd57073680fb713954dae217e93c7115866dadf0381808df4b428ccda61298daeebd0380c2fd214395c62d182c14462727a88a2bab41cce0aa4c8d6f9cc3c8b46a905ea6d30af954a61497caa2fd0d62fd03a1c46072a7117d0a531c6070bf43c078dd84ca65f24e145ea30cce690f2997d42b839c40a3483c763fd1cb0837cd485fa03299c4cf84dc0648d3b1383e4b243439be941feaf44b1f8a426764273064e4054f5b829957082c76b75711))
(br 99
(k 8 18 0x164ee19c3289dce66d2cb8b4c270722946ae1103c8c49079cd8611574061a88846457d0fcea76c024fe57291ab983c17e81c29469b84e13861dc021f7ed5d9a80ee3052c95c460907e24e078be8bf1429542a8496586957f152120789cd4c1e5d496f0463f89dce33f8fea6555f38c160afa064159c1e3f8e6a692044641e527186e331585e26d17e81c17862608d4c0ebb079076f1f48c7e601f709769dcfa2771012fa736f1f4de0b23dd01646ae45b1087030644ec5092c84eb93b90d8a0a55671a80a17e80c46b98cf320fdd52aab51384e18b22303c4160989c242713cd8a06010dfc673057d4f)
(br 87
(k 8 18 0x58647d288653ee0e70a433fbeadc7f2991f292550caf824be8ec871cb386786745bbe8289d219fc64490f1d948923b289a408a7dcee3383c1617aa4d7c010481f0c111b824147e208a0c02390ccdf0c72b7088040e0919d7c9c163517e87293078d40f43e18eeac2be586a617983c664983fdc3e31483933af54c6762da421d8fe20b124a6314981ece3914cc2162bc526d3058caf8160921e3b2fa8e526498c94a17c2339d1a6120b0c82918115d2a816193f89dc03c32213e8ff4728713f181e192ab38a6108cdb4162fdc301e091186526c20b03ca2733384f346aad4db409315f03c2f14992617e954cc31b9054f)
(k 8 13 0x3c76589185fa290790e8d3a2939814aab70868d6e090f012b273490b90cab522241845860b10d4637cbffb6237937ec4a30796246078bf492df21670c412830c554969e499a45231298fc160385fa3f290b9cf0ca3b305bb86b062b9cca60b9468cfa39b6c2e830c906210cd19f40b049cca69352223688c19058476c2484974bb299264ec427184dc27114181e2496fa985a631348485f90b14c53932c8c5b4859c089a864120880fd5a99c2473596d324b10bfc6b6d61031640a16049bea730245fe55314f5f)))))
(br 172
(br 159
(k 7 12 0x2707e5220ffcb2ee832e4050bd296a05018cdbe0223c6606617700dbe9a056e4fe33229ac25442ac999cd6773e91e6b3080209be99f649a065903726670fcecb27d28848fa17a8c4cc912090181276b507ec261217029dcc2031798478986241207980cc5aa4511)
(br 115
(k 7 9 0xa92949b84991ca28888526be33e30bcd0a3eed88ab50d625e430bfb746d0bf526a69ab1150a6021b624236a450ca4c4c8970859530103ac5dc9a891b8c912010cdaad51227baf89f229066142f1452f)
(br 181
(k 6 9 0x230bdc4ff2c91413179649c450287ec0985624460fd9c6640e4e3526a654aa9449c81fb80c04071c83f6ae355a8728a6d11)
(k 8 17 0x29aa44c32008656a1fb066240a0d8cc0a0fb83c0787edaa7615a3c325323c0c4c44210646acf0d68c56491348c1909c4d980c1360c921317b81e5761924842a35678d6212bc488c3332548aa574193552568902e57210aaa68c6a4d8eca3018d45e6e918915bee232a07884575c92d6a1fb09a1389109a8146b7080d3232152fe8568922877358c95c8bb607ec6a21084e2eeb124415623b27c4331227f83f6214d119b6cc351195d6aa32586512722b86664b90cad49a00b542a0fd856260517987d0b9341fb5288404ae353101fe395486406b54511b7))))
(br 180
(br 162
(k 6 12 0x14614bcb55be1307a88e4420194456026ee88256392254a3b2091b8ae1404a88dc72a314da9621f99a3565894a442f0a805444613ad)
(br 158
(k 7 15 0xbd0248c42188275a03c9226157702f718a3fc4217d984b44d414afba57ad104a8c64678fe2d2a513c5d23fb6f9b43696b130885366e518ed1a850783fddf09827108d49f279368241e96e10c23fd0bdc619b10c788842276e87f6a30883c363701)
(k 8 19 0x1237af412493ea24a43103f6158f1bcc563303f4c223724d1b9660ae6cd64b4788ddc07edd8ac3f6d52f85496515be88247d164560fd1889c12224d2144987ecccc2e9370440c14722fca496b326b44130bf4242f44acc9aa2119344e61478883511844ce6109c270487dcc32b5a050a2aa11330ad0fd855b62f4b288468cdc17a25448f30ba4440c64195586ff2b9842f895e546605158dca41fa16b40a2b1980f854981466ab5df08051a8bf46c03cc5fa6ed5131461fb2684c0bdc31771fe95cd75a6115889c21fd9a5bea22b8cd9eab0301)))
(br 188
(br 162
(k 7 14 0x4984dfd7e032eaacc937462031fbf82f5018c57cc95d02f35d3f89e262ad13c40a17e9f40f0b83f6491f8895a39092ce982fd189fc5eb0bc2178802621a91797cdc24917e82fdb12e97fc04a6c2f9e981fa2fd2b975620300e49c217997c4f1851b)
(k 8 14 0x112cc1411ab944b21161188a207ed226711144511d8d44407dc92a5115787588112686c4cbe0989ea4ce1b0b85e61ff934445fa38a949a217481fb6205ee5f088859ea4d04f552e0cdc398449aae6d1c84dab8d4461c314ae35379c4bf926295d86640fb9bd8a720bcc460c0c28b9b0c7f09ee86c1fc9640f3b31dba41e396f01fb1fdb7472e20fec3f74d1f981fb1dc4c992f184222fccfbaab1fc8d57f0fdf3f84c41a54c6e93130dae8260fd9bc9ae905e6226a9c8df6330301))
(br 196
(k 8 17 0xfd10844e22f4dc1867448985507ec5e899947a797d0e0ff63587308881ae4370892ed40cd9d9ea938819260355b3c4c5e022fc4048c277c308a7867308ce6423060604e2639c32352af4e21388db673529095223060fd9b8ba375892ed41a8260fdb9d9a4c4cae89a067114e180a98c44f0440c67a80c04510247907ec46b211b510a0c9e419858629035f0865d018093d7299d5df)
(k 8 15 0x648d0e05130084613e464028703259b803f63f572927dc9141e9151c1ad4ae5f8643f6233723c0c375117a2f84ce2993508d6aaf720925ebf01246a55e8844e0c772687246326e0353b174844048e7646a1103e7364d478833971a44225f2981ac42f0be0d1e33998668dc617e8be7371c18ccba08c323504c1a1c4ce40642fd2f8319948c51a8124226139783f2ffa14062f452b9ba021999147c69605fa018ffd9c9b0c90d0e35131464f167af8fc44dc15c8446712cb09349e112585fa05b91b))))))
(br 121
(br 102
(br 153
(k 6 10 0x4f1089e41c2aae832789e591b0447a0453d065717c289f188fdd0a8f4d0b1588a55b2ad0bcc4462ad38b5964088d4ac62049eab87a2935b48080b992b816520545)
(k 8 18 0x91a9d51e2b4292434161bcc14753704e6e0d4d9d40b064d132306e26290b873851cc96b941879720d43172f20d671d4230d0fee094526add7201130bd18127313cc0a0fc97204a28056e263f86d6e01114240a520046c5ea400bc8994d899bd14ae9201c340d1e8fee6e27c4c8570a6f747f7452b93a36be2203f7b911828bb17986c4a8a0de227980f90788144e4fd17c078816a61427248150ae303c4266e1a023521a4d058ea36509284a92022a0688c0524aa4123b01a230bfeea0a0f16f0460f116e0bb8b6c3f223a30a57c9c2901a4673a32cc89783986ae4362a3844c0f94687a6472110348a0a4348823e53f0a3d751bcc161b5f4f))
(br 98
(k 8 14 0x11a89c35121280b79e455621ba6d6226db02c138d4eec52c8680517d9dd621636808aa7800cdc1532352b8a5b313249553ea90900c2c8c342f887e609919520689832644f733a24e73e0d4c8e41b06c14ce277109c0cdc250d8a8528901bb55c041646a2a230d1267f55484c0c090a88c2c36014f2f0236dac6a42f7138a8ae831197805008aae436394f173b512a503c4e64f3b)
(k 8 16 0x894c93ceca6911a801228e49e2627a0ce22355935d42f8949786186e451313f556293983c43a9ba07da2d582c0973550e15907f60a8a298693d44bc06815765e02a78baf89e6b1ba14279a15a5c61a892b86c81ee40637054d5a82537c89e60304f30b0680c0ad2018ba789e0513d444af22a3b08c25719e46e00c0a2b531b9721a1b69150bd40ffb6a3381ea690d1d444aa46373b1300606ae5bc9e890fc9064f5aa25bb22a50a61bb50264f3254e74a350d06c165313dcf29e2a05d32350d3ca256a4f512f4b)))
(br 151
(br 159
(k 6 11 0x72595f9bcb13d3086d065f8cc2e3fb91a47e0247ed372ea198d27e83022693ab9945740404845b2623d45)
(br 117
(k 8 18 0xbf105c5215348087333a6cd2c5039fa2ae41734c1b54750158bcf9b5be1511870c81c150b8424a79708c5be0bfc65066db90567f110c8b8fc533edf3ab64149d57e564a1505652755f83a285f934afdc285b55f0337e4d0379081ee21929833701f3368f6e5629b0bf5d4113f8f4ea0a58643bf6a9a49a560f980a98a6094fdd403ae4fc0fbf2988a0c268841f30bf5aab922f0b7c2a535dbf8bf2985f574183c5bcb2418781f203e48617112904b6a834b49)
(br 123
(k 7 13 0x7f0480e0f5281d9cae6f113fa65862a2fc442e4840eae07a84ea8a0d81fe32be35404feb92281f714ab9d4977a03fc5b9989542527525828b84ffa585fa06daa8a75028057252d2078567f2937c52d21b0642932a6466be55029b8943914894d21caa80f3149a6f40f05010a40a19b93f)
(br 99
(k 7 14 0x514db905368c4c2574383205015a875090289d140fee4ba322b0dd149a0df29a020526eb9db05710ba3d4c9450e02290251450894ba521281d441b03ba8286109eea9c503c4a47103e18c824ca9fafd265d024f2932929abb78a93c92ca429a340b52016fc5295509cde417eea5da25a503b38f2ae07e4b4d3c928f24b1b2a4f24b534911)
(br 171
(k 8 17 0x25aea542e790da36ed2b9e4a41fd81e67bf25a488fd192bd2919a1c0957024372287a4df9348739a6c36a11702fd2ba1c1e020cf3a8524afc1e563d4fa287b6abaca09c122fd21709e4366ea84ca179b8614ac623d0ca5722866f256086e6e10785cac6c042286c024d2b1eba8313905cca0fbc38640a49370493705328178ab80838673cab86ee4fc9b329244d064dc8ab55d5d836cd909369a1917d5)
(br 163
(k 0 0 0x0)
(br 93
(k 8 17 0x5cacaacc2372589a292e8dc0412558dc028a248ac3f24d244eea61048ba730615a4d742e3f13922524b159b8d43f751c82fd038291c944ac0f0a09c72319914824a26e0a6fd9285ab4521d5c4f9b8f41b09b52c80d95d74a2331fde8e4048414838c46e391ba8707df8291b69214920f3f1c4ae0f5d0107e2352bda8290792d563f052395d1faadc438aeb8d34dc2e8fc849a35015c852010fcc2f112abc18fe496aa7c3feafd761b3c948e61b126153e5e9e4a41e7e4ca14520f5d456f)
(k 7 16 0x6a94496799321acc03ee14861b3c92c47c93e8ab961964372982ad4ae795f29174cc0bf4ef456195c025903c14a42ebd3f1324b5d348a437f82f883cdae64b5d199242bcd815862e295f056bd0bf4920f5095d686d149a1ca1cae59029b81c7ab9244ba27013f67))))))))
(br 101
(br 171
(br 120
(k 7 13 0x144362e5109d99127636848645f0b5d8726d4ca0c360d8fd4512e506990d87f5e4051d94c3f6248993e46700a27511db785c430fd87651212ec4e94015c82432428042c26530bcdbe0bcc6d76fe0368a3730958f4b5070c42c176d9b)
(br 99
(k 5 10 0x1120f2fac692c167b73190f25d731360a6d8926a88a24e67284090c81f65d7357)
(br 162
(k 7 14 0xbcc263100e48a93fbc292ae84b7e56043924abebf2e9592a2b311fd7e7ab5285565f0c9bcf9be07ec9d0bf4ac62373f018379395c1217e958f406375d0d00fd80a14ac019bc9c3239249ba6c6c06ef47649048dca90c9ca6cfca2030b)
(k 8 14 0x16a2142fd0105ae4fc09652f9240b02fd0b8302ab42fca82c376a319b0687917f87fe211c80fb908e49c163285fa3b6d85e0cdb39853a526a6c86ce3907627067b1905c1a510526c9b2f924f6133cc1da9b827ab9924912e8dcfc1980a344f34abb5949d13d40fb0c84f54ebd924765f10162b129f87e369a8f0d05a249a011b843b3058244e0e6f124ed36422cdcc9b1594c7f4b428cdec76189061607e87fb0c82c3572373f2fbc8f207d4729b0bde80c0ff848eca61fb57))))
(br 161
(k 7 16 0x6f01ae48a751082d8a7144824890f04271498795e64f602d725e753d85d4e894ca5e054503c2ee21fe4671b49b3604c1e2250907dc090b5083e4c4899d7c5c173b212709a17bb79d415d35bc9c2501f675710691406b9299e41a0788fd52d2250905994bc260e40d722593472b10b89bd0124d3a80c0d7105978e2033a82dec0b8919)
(br 186
(k 7 14 0x30ac53617e8197a16991fab4995e81cf66e3221364c21fb8a9a4ae9f0af3256ba7907ee5d1c81b852b1e9f80b3681c920f302dfc57aa020382cc37205a7c1fb03f6a93c4ea025601c07db59a58fceb723705)
(br 176
(k 7 15 0xd031f97447c976f4925f0048a070bca632495ed68063880c2ff04a854c9c355248de8795f2997e7b0986c0d7a3249330ba421501c0c2e8181c7137b0c24ae49174ab5f2484cbb2f07ec7e421a0384e24b780c84168a01e940d962a613a52f19991c41202fd509747e5f35697fc3f70fe14728a5f925423f2eaba3cac5082fb535f8accdb29b05)
(br 166
(k 8 16 0x1783f6210580a2fd0f671a91904984e2933a89dbcbb26456955d0d9787e1fb07f6190acda0b710bf47ee2a0704a5617e82cfe210e37a311382472490295a251c959f84e0510df827048365e392b4f885751413bf86c116ac57927f32cf842131f816fc38965be212702aeb488909d95bc3d0cd2a99070194c6f5982624bcf607e663b568394c061fb00a623d2b41c3642ae2982b090593aa403f613b36182c0656215d8280e0b19d5)
(k 8 14 0x4e21308e25d99aac491f975a45d09c7ee217e81c542737a3c272124ab8685e2137c4805c49945e3f89836bf2bbd07f655868e57e593f86c6a87ec5e5155b54775a42bf2b0593a2829b486966ae03afc261093dcdaa29cc36573381e227099bc3d07a39078b788b5a0199ae4bc17e866d53b1f914fe1fb19c4e6f07ec2fd17b8858a6c1ca7729f0d91473123201c9b45679581b6a979c56621b905))))))
(br 161
(br 76
(k 8 16 0xfe550da4ccabd0781a17e89e0913dd46c4a059949e032b8641326495eaecae1a1224f32c9f688489276f4aa9332661300399048d81492250266f77aa11f613090de124f73025253a024dc1a4fc313fe320c85a597844652583ce31310984220792c72750895864d5224d2d50989cac0401b504436db1a95e64215488934ea71a5b281b24cc8927126ad43639b0d2219d54b2f00f513a4ce30f0bc648c0521385aa191113370270284526190d83c0fd1337008bf4bd24aec96690966e13b48444c676d8d4676908b282f7088055c357417ae19908b8cdc06ca7b5c822954cb0c25653d8d27912899fd26921080c9e0171aa5920459cee6d5a86c4a26baabbf)
(br 91
(br 102
(k 7 11 0x9cdc22895893c9a0d8d41f511389b834bee230960bfc121a6eb926805bc04eea1a465fb7824e2b1108685fe2203fc842fd3392e7c2bd5433e0fa959b8e2035a0293c4611a249e0b130dc1622138684e03e59c76499945)
(k 8 17 0x6cdd72030fe014cb284c4a1b490236739a8435120dd42ce8901cc86e960ff97e245231fdc45730ae24dd00514da708db38450d12a480527b987ff069182fb0483eabd990cc9898ed4993dd44512a4c124f993249e11138d434451b8cd0a2604cdd2d9574160d87f525a246fa5925943609c6ac96d0248ae3498d8ac4d42f08ce0fa8689aeaada44c99a842508a586ebf7087f49201ad4024537d968532b84dc67088221adf12a252c618d896fc4cec6913e4c732e9277e4b50b281e21b170955f9f0253f9ab0efd0a92191d8030687e46a7f099993444bc85cd2ed4b7b))
(br 81
(br 171
(k 6 10 0xe65fab83256af4fc3f0cdf899ec7790ae4d69a4f3f6a9ec1fa8164e869f92daa26760ecf346a91c95c1356b543ea9203fd03cc9242a99517d77aa4f17)
(br 163
(k 6 12 0x5fa068189c3a81b8542f65d258fc6c092ecf85cd313c4666158dc85fa0300c5ea33c8e5a61a460041649b5814bcf6175fb883b0b0488c06ad89)
(br 139
(k 7 16 0x9c26ea0b2e4eadb05a689606091343fd009f97576bf751b8763f5f8986600ae86e5f05aecbc123f99258da01308689673035741fd4eee6333b1fafc495da4d7e3f1739210ac934b0bc1366c566eba091fb16640b92c619b2107d492ea0dc161fe97afc7e72e21a40403455aae44d9f8bc9a690b89)
(k 7 17 0x15d869b3f91994c31da7a240fa9660fa9d87523389ef0c71024aec3230292c71119d40aed4fef5504fd03ecbc1ff34afc2509b842f59313f4139d5d97a857c7e1fd1814170bc76172b9d46d0d23268262f34afc393b0b9080d6183eaba174f13d660a7b5183c49305e2150cc89a964f5d3f97c0b220364d2f5f83ea2f70dcae17698141a460082c8a05348462e9e715527))))
(br 102
(k 7 13 0x1664ec50498a09098846b270d1c404ad760486492bd108462127dd89cd2109c42256ea4d5883576dd0c8ea229f3740a1ff8ad346ecf85e61b67c9ff411108efad1c81fa1a1ffac4012b331ba76a12285cbe2b05e7c5ea6e07f4692b91eeea3880b640917a44ca6e4d0b)
(k 8 17 0x25922e61ff5c292a9650994f488664d7c4a9d186a1493292c32262249e24a267c910fea9594658d92422911142f88ac4508804ea21371fa83574894b133b12dec4489a444b50a740f101a753b39a744d12ba09a49eda4092a986360548aa526495d837d952199906c9a757612955529236436751faa749269135d17a3dd4869b49d0b1284ccc5e9a4927b0d27ad49a8905a452cbc0b27914921cc764201268d95d2b3e7f2593d42ca25bd86434a585fa452f17)))))
(br 166
(br 91
(br 102
(k 7 20 0x152ee1994ce210cc6527c447a3daec361c36568ac32158852a4f07edd47a8a07ec421b37094362ae613c2695a361c2a1b03888dc2693c1feea0d0dc843f2128ac6a7527b767c1a44b3854322726894370e07108ee138bc512a31e93f5a32a241fb2b0ca280a6724a1c32350a9b89825151386cb2211b8420fd8f49e0b4599)
(k 8 20 0xa34c8985cfe4904a537f0ce7f79651fcbb1bc4fe99cb130d8566d579a4c1fb2799d86733da64677f4a928fe4f4a80e49114c8d8a84cbcb2932131b3b06cfe992a8b90efc1a439ca1a9ba1cfea203df8a913c38ddec3b4dced76534c87ec13df8341e524db7e17d9b8986c195454dba1b1533324708361c8a377311664b52507e2114491456331ba991be58ce7c110d0ac1a191399c2b453090a6fc222a24944c693380ce648b754207d8d8672683ee276d159ba349261467335d8686c9ee2884ce69525155d))
(br 81
(br 102
(k 8 20 0x663d569fd42491241f30385fa1b251a50e9f3c9a49bbe2fc82c4f10685e141fb83f28556a4854663d01efcfe0e4667f3105434942c89e6769d19894fe362fb05f2111b8ea134c8467c1d8495c0abd0892434757f0fe6cf1b9e4667f1b1287a9a2ff0e26e4d1e89e1113c2f50be5427a1a178842fd22935324a1b5d0dee0e615110399bc82215131744a1b2f036256e9fe153449125e5221727c369a2f712b)
(br 104
(k 7 17 0x13af4d242398442e8d2aa79321101e212273b8640f33a80c3422359ddb3321b4f127329a2a24c54925734810a295cd37a1501465cc3b0da353a2aa488664bc0c845cf5405e69f3d87108dc8adf24d861b80c35be5fa4c32360bc0f96ea4c3396339f17d88a2fd0ad0a05084dd0e19e99878415690842219d513)
(k 8 17 0x159ad4a2111098d8362502979a4fe1712a0bdc439212892492746134e22127925d4265e15612ea8932b49fe7c0157a1a1fb0aa64570a814794982f79d2baf4921a49af53a49990d978f665c4a8c4e939f52a84215e8ad124f6169f087357254393e27b8d9d84cfe6624dd4224f9be4a07f6110fd8849e891b3b2ec5c86055e44a214913c4221c373e24a76a444cc0abc93c42fe3f86c223b728fe92431250e7f3313bf)))
(br 120
(k 6 15 0x25c9512b8e1510983f2553b04c2fd0d4bca607aa884c942292ab5d956691b0950c17ed4422bb0d8a8132504c112b0ac95ddc217d994aeb50453b1317fc6d740b12aedc2df7f)
(br 104
(k 7 13 0x1b8570a989285f2531e8a24d1bc3d2f28b88bd223d99289a62409095444ec3150542e491106c92c32842a1cd289f613b483cc6637132b04c1b9e8ac1527ba981117f84c8f31b21c2a4ada094e6e21324c769e111a422ee6521cd2611bda86915158b81511570d09e76a902242a9279a4360c55c9e711bf0b283637139f)
(k 8 15 0x9244a8c2676690a69f09b28544a0bf44a3d9cc1225a90a26ff12a7552ed3dd284cbc250a9fc9e2e5ea24f6125ed3a4f07ec51259f3b330f46e4d2b9a42a1b07254dcfe0b27f641bcfb64f407253f882f10bf4d2370a9b21e9b859253a17e16e80f7a150285f90bccf2fe1a3f85456988243532056b41c9a4a128d8bec24aa4aa1a4d1e6646ea9398245ea1d90f742f3099267c6f2ba248a991142a0e4d250dc6c5fe2bf44fe89e2661f98ffc2ff229d4c4492a90e150b8881c342a9da742e491ecf85e208aaa871df5b1276028b8267f39a485494251b2b3f)))))
(br 105
(k 0 0 0x0)
(br 171
(br 91
(br 97
(k 7 13 0xc416212c9b86837bf2e82ed4469f9fc535d81835084ad94466e1eda976371186c381a255f27b9fcac1a3dad012993f3f94614260bf973e1bd3e07e95a8d32626e1ff42d142516a4a4501f207d86ae8fc162a1b)
(k 8 19 0x2644d520fd851455a855720fd93d0eca1913cec54a94a2331307ed22198661501b9424a217166372e85514b3870385c1feca1a8a632f6e603e47f150cd0c270d1586c0a450c898369e435d3d8d69b06533b64f0586c6e7e28de49e1b22964ec2e0268d32ae8fd56130e5f9742e0a9742e3f2c8c934170502f96ad2ca78c4279f89eba172b74c768a28ced6a35814261c1fece03afc1fb0fc57ab921c0ee51b9f89e87175a8ea45096d42eba09cfc455d0ba1d9c5108a4ebd288d50e4f5394a2ab5b83f69909a30da1a4529a1dec2dc4c12ba03e4ceefa31368a435cde9d908af91881c0a2b03517cd1f0eda1aaf4ac0e064f974376a02944233b0b89))
(br 102
(k 8 15 0x2e0fdb8784420fdab81fb0918958f5761904c2fd508269d3c85fafedb490ba743255bb06a464510cc867c83ee76bb0b82107ecceae2335d69382fca48a8688fd1ea64ef0841fb1eaa41249452b750be493cabaa4261c9248c42750da241c9a0681a464f374362a6b0ef52b598f47231450b056573a8d67dbe1b03f62f3469bd5207ad197c2fd2e83ee32295bc724e9241fa210d1c56617aa54de8a0537)
(k 7 16 0x10e6aa24922b76453983fe4d27aa422814be75bd1305fa321522442270ca8a74453aad4890dc4c9b3e92ba7b0432a0527c0fd86ad4eb0e708d8545d438c5349e0aa28b8255ab746d2243309d41a03f92286cea4f94489a45742e5aa251a23ec26a344a5a74893296a373aa544d742e4303f6667ba5195122502616b51b92546361b934ea3385f28927ad436e3135d9f3b)))
(br 158
(k 6 11 0x42ca195d17efc2a10a26735d5587f70b9e42a9651951be174f94d2c4523368985c32730d5942abb461b)
(k 8 17 0x288f566ad01fb3782964760de735d0b8a83f63bc32b5623d0585c266b86597b02e2a3b07ecf6ce055c5240535964f6048578ae85cf326312c9ecdf4a462e807e9f85ca25f298656f03f57407e8bbd2064e09d747e3b07ec461209e2df50ffcc451049b57a16420a87ff50ae846171081fb10b59ee55a4340fd88cf617138840fb85f8707ec2a2309026be152e93d68e6216b27d7e5d0d884ac3a8f4163393bbcfc508f4ea651339a15742a248dd18266505a885fb64a24e0b210ff41fb1d88c0e15994502e1fb0564c760467e750a85d27865d28d181f899cccd46ce05d7ca603046173ca75578746f69919)))))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_br : ClosedState 279 (0x20440508000000000000000000000000000000, 0x58000a00800000000000000000000000000000) :=
  (br 112
(br 141
(br 80
(k 5 11 0x3d1f96c82e12b188f462e96c90514c2193191ee06b5)
(br 171
(k 7 12 0x1567325438b8fce48207ea3c036d1952a730edacdcae6709816a53e3b07958ae152c8151c6c458b062b507d4077a084ac03015a8dd5c573d8ca180504cf864762b89c320f1d9b8022b3691c0a0f0333)
(k 8 19 0x47eaec766549827ba987eae372a7d0c2e009f8049b8ca3d53450dc64470495c4202630564301298dc14da2286cc259b19c6c47a0518894b66d6b004c6192b8151c45ad00c8637588f4aeac1e81c06d926cac365323a29a2210111861571911c143f2ea2191ca61d8257ae60a602092b914c2471b1e9ed1643a1d59c8cc118470711de97ca60337208122b1e8c41090cadbe31ab00fb2b43ef7a0daf9b836820df2cb1ba7c8656e327cf54c2985ea43cb27f4b6410345129b43482e15bd37019044a536316c360da08daa625b513e2553219b4c623864864119818086e1ba38942e2b0ce431095a2c8eea330513)))
(br 106
(k 7 14 0x308881a3c8e991b0a9660da298423018c95ec41096422c2056e83e7722898b8c13cc6711035cad419818840462da1991e30818cd4c3618a3c1122818bec19a3cc20645e10212397fd5a8a3301d8958e5e5265f205a5768b6480c660cc7fba19bcaed920acccc2062f32189d07bc8fc86bb01ef85ef0955945e5f3385e478cf84865fdd1b07)
(br 151
(k 8 18 0x9576c9d4113d8e43a17d8542e0f5d443629f0fc5e2568b0e42e8d0aafaed3e3f6fd685e2d90d838c4630c95c19b115817893c4566d75126675715c2a0a028c86cda63071b4c6e467f86586632b844daa6073751e328880b323631154f89f1454d8c0e09144645605079983107af8157a2e4e85c1e3907e4fcdc0954a6f2b88944544217a972076c83d110fcc3adab65e8bda8d20f46aaca23904239439d5b41f36e8dd4c29bc8941f30d2751c9ef2c2f9128756dca01f3e317088872372b87e60e66088b84f30781e6711c9f95851212a95cb32aa059c3f690501)
(br 165
(k 0 0 0x0)
(br 91
(k 8 15 0xbf24d82b4565549543643731e42a3f8ac62063f8f6d42b45671148411c093f0c1137acc660895875321f895c619b3979ec2267398943af21284fcb21b38db5812128881c9e19c1c3f70530d56511984c0c622a5d9e502514c8f2079acd32511d33885140140e21516e8767c76df11c26150e8d847cb0eadb480ac445a8a641dcf87e0e036f86c24b106d62d91fa649eeea238743f4f95b7d16621b46dbe531e810bb85cf532548141e7c138293e4213137c0c048d0c307334594dbe1b133a88d33110bd443a3217d4263d71ab4be31b537)
(k 7 12 0x32cf9e811569c67c3f33b8389427d9a4e2a903ccc43bb88aa43198873e31110e6a42e561b84552772a8363ab681c22d6267721b944a1754959ca3a111c93d523627b293c7aea1154a4c542e1dc909e4381098dccc0c0c825d44327c085c661105))))))
(br 105
(br 121
(br 167
(k 8 15 0x1d29b379d42711a6cc67507a52695cd52095c35b881ea5715c0c2a752b144332085505267307a8b598429d51855c1c042929b245f2880da6752b07e65140f9da2a3f7374b3c933ea8ac4283e02a2d69b119d42300a6e64ae160a9d466270588cae1dc2c0f0593accaf4a27d446753583fd3452b8ae450fe145549aecbe820e61090e266bb2a855660380cb28257010d01f20a8b75320d450198c9a6a80c964d4d99e034d999ac56997103c46361371360e0780ea20d3cbb80754cc8ad34ea57b9)
(br 159
(k 7 15 0x99270b2c86ccf92c2aea0fd07e22507872811b658ea458b12e343d5988a01810bde543f5d905668a230a89c34035a0770788a88c4e1a1b00998498c1e9d44b0de483cc3e3b88c4e3900cc80fac08f4810d318e4026606b9)
(br 143
(k 6 12 0x73b48c56d31d93a6c1613b4c8d14aeb915cbe412b069bc0e1f0df6410fb642447e62feb38d81db40c752b87d16049a2b8ac7e0b01)
(k 8 20 0x250db75863b26c3f722ad40eb15c95c7f024b0ae0b268dd54be091f84a0e6d358dc6d0a4100416664b268aec63f95b303cbe2e6049601332d4031a0fea2c572aca366ab3a01fa6e07255161f0d9bd1433015cad401a7e545f1f87c791f86c3f6a86f4e55141f0cc360f951f808e36a1205817b94b741a394504984064d5726cae0102c1adb1c86c0d66c6ee0682ce6455a852813592d563339af84db6b75d302064d0084f540a34e6aa861ff45c0fb5488674b54824b1d83db43e0909c3b749b41656409a766e91db781e0b0307e33459574c2ae9aec1ce2121a0fe6ad092ada8aa1b0f83f2f954374d142f86915869b6323))))
(br 166
(br 117
(k 5 7 0x7f505caf461d51bb85c0d52064a54637c099946a93f)
(br 102
(k 5 19 0x1320fc8bc4120e0bc42c6e3d18855411d86c293376e50d8bb0d4c932761e331487d3e25)
(br 120
(k 6 15 0x21456048ca17c9158ce3a716486c7b7a2b0493eace40a13c0a9d852084b76430fc085e8e996142e1f510c4c61284a7739e483cd52ad0b64a561d29)
(k 8 17 0x32c17ebb61432c4f73b8d8959ccd3e0f09e36252d82c99bd196365ba31f0249e2b03286772d8249f563356a742e049ce8eec2a5482e0a09a5549bd3b7a2b85054a627af42f524a85e94cc1e2f4120aab2783d54bb05faa6861a00ce146839867417e8240f5d8cd9e0fc83828c3530da18da9f0206b84666d234662baf45486a600c34c64d6c916ec3e5b19e061f13dc6e640d80c5654af50231330505654862dcc94a0952548a81dca2054c4b0a13aa9c985558b539a564cee8532a9a0b2c0efdaa6e533078f23301aa97a3acb12a147d44278a4ce0fc9dc86a62040abd06c29948106878a43a054c6f21de56ad961d078adb9413eac86ea291b69))))
(br 176
(br 196
(k 6 11 0x2c462328fcc8e2ee071488cf6c617e8935e90d3217ea7486b38b2f85fa990f01e2ad4685fa82a61a2b)
(br 182
(k 6 10 0x3a7c3a03513288c578a3c5f0dcf83606091914452314fda85fa2ec3c12131a02c2aac54c69a57f8463118854d04514a994038ef8504cc29878ec2f99f0d)
(k 8 23 0x2cd5a272104e0f511849647701feb22308c243428c25149a0a9b0129b4114a7c178d1ac6cf76a0f6521d0fa888d8ca518d6619a304814330e85fa8d530167c7e264ec66534f8d97d1e17f8cc2fd5880c0e1959868e53622cc8ac59028acaa994d80a19951fe89c2f47642591c8684505cc85c0ec6b565164620b0f862175997d62ad03f40e1ab54d82a07632143ead2f8ca883a41caa1fb829dc3456ad0d8e42504f607e55762a864745614d2c2e25c59e482bbc90b31602d3e32210b89d6a965115a55ec4fb992cfcb50c8d836530ed861a9b990f0a20a0be5dcc6650be961531caab46303a4d76bd0d999aa1b1f95874271458c1b32521f7)))
(br 181
(br 101
(k 6 11 0xe1ab54d914ae01935366119114af661cd3ea207d4514ae9f1296caf5a1bb51840788bdce232eea95e82da147e252b0d15ccc164d05)
(k 8 19 0xf54cbe031c86ceaad0a2390b4dda95c17e8c53e51452353e2f8bf4363233c7a5f5d85fa710359ad47159a2c08ea81050078fc4f519bb87ef2a056a91f9a3c1d52678503c4668b2a94f4cda71230d00f0fdd521b2aa234c358603d523f308687c8b2a1bb32a4aa67ad41a0769914032287ee4e1930caa36047201f71ab51f9dcd2058d83b155b434064501f92a8686c2f24648fc5f0bf634d2272a868670d67915b3032a17e21a1b02fd0d38c09dccd3c01fa0de7c217e83c2a59d3139582c620c56e273899c1fa428cd17a65d9cd260f428a2ab1e0e610d0541))
(k 8 19 0x1a6f4a200d457ac61d415621d0740d7a3257158b24c828c41910a550787d442e07a5464ae0a161c42c2fd18818ac038841ea237ab80e273884225d19642c7130db40e0fa95c620605631447082a8c2c4b03190334a9842c140fd56e272c8c54a33991c81a797a053580d462880c5fa9905e2032b16285991494566cf15a2c2c0bc614be290faecc51430e340f11496c36be14aaaf6d4320b2b8a37a716485fa9605c280f15f2a8f2662b9cd8619bb215762919aad6cbd34a2c619ce36ec0cb241f7a3b8519f093a8d2a9b486274a861572c42c4e43a5162ad192b9b4c30b598fd4853397c86d2a61aee8281)))))
(br 98
(br 117
(k 8 17 0x71270b8ec06612105cce323791868ac0ca882aa31719ced0202c43c33385cdc2a230060b0ae18ca043c440bab84c2a05f6a2130c83c2e2b372938ca65535b0cb3059b8887fab11bc72c50194c8c6f570d1872a392bacc0fb1184c03ec5c0d8c1181c0be8ae3b61b741e2a4ae81292183d86a6086ae1311438540f3382fb9f12855baaa0e58622a6563752ab72dbb90c2e13d55d02134381902510543ccf460208a8c066f1d81185816ae2e0f1d86a6c4305e8c43119640f34d84c0cde3b190ec430e1f10a6630e95e1c1e070c8622bf42ebb288557c2553b915d8601f2291107b750207a88de26150a4a2c3532b01d1)
(br 109
(br 139
(k 7 15 0x634a47468fc443933819bc42221f12535b742a208de3903d6978d1a0788ce213787822153f0d4d93223044392703c40f54683e40f88a4740d21630723f308887527723798d360b008dc06321bdc22b981)
(br 125
(k 7 12 0x40a1c27b96c5b0b80c28940bfc2e84dd8e64ce1943837c80dca161b1113a3702251f02332498de2a9d11868363206c0878ce0f00c09629c646570d0543ec681994881a3717fca33a2141)
(k 8 18 0x11d6ac4736e0e3d4f99c9f1bc4a9fad6d09422e33b854e10f4f81eba607c482570ab081be94f80fbb581ea0f895c1c564f9e8086101ddc3532234391c326e0d82fd6983e6b7013081cae169b09447d8f416152b816471c8881625011b8f9ba17aa080d0103c42bcc93c4702474d80f1637d0fa1f0b99f844b0b8d87803e45e617a928dca403e27d0d27ba6c2f301ef2933290e0167309046c088783e27d33f08de634d95d020bd4a4290f88a2024b9206b904a52032881cb388c12919f07b8c0f07c4467e1ab90293f23b7b18a24b8718e3457987491be8681b41488180f504b66996f1580c06040e444461a0b0198c021d4f55)))
(br 110
(br 172
(k 6 11 0xd32b82ec61949a087c33d4b7505f4ae930f9361ffb3cdc142907c46f47d24d9dca30bb872e5395844646311e8a5cba6931f87f21a0709)
(k 8 14 0x104141c621f3694c132ae05098494a1c1721812dd3083c1707826b49fa0788c3a4362a99b4261f10746702954272604c243e2577d013c60f1dc127ddd2d85f56e9978448ee8dee133757bc25305fe551554f8e3c6493dcca9d7f5283e281054261221e3012652dd494f858409c24aa81e30796db4dd4898a0868c2193195c19308bcc5253438c407d1af422e3411fa74bb0f045f45210a983f4211e81cde298f1864e0903e26f04d6b8817ef091f227ba74150ea999414d043a0f8d4a978d84344b078f4122449ee07c78c3462076d37))
(br 102
(k 0 0 0x0)
(br 106
(br 99
(k 8 16 0x4f00b6b7562b93f98a4c6e0f89dc3e27b8042917e95c17d8f23eb10bf4020600c040f12bd18062559cee9e57090b1922881c3985724d85804ac17992c263452d3a32a883c013ca35720b13dd5d8a41c46a74aa79152bd3bc6aecfa4f707ee8148bf4beac90dfa0521cc66f4e945271a30c1207db798fb49eea60ce5f5498bf4624798ce1dc5fa2331f693ddfc11af50cfa05b0cae2c849f49ee55032c5073893c460b047da6f0995426a4617f3b46f10fe30d)
(br 64
(k 7 17 0x1525507c43ca24089d27b82627b9545fa71719bec1bdebb4aa1f9024226b1863711628688ec92aac604420b3183952214080d3210fb499810fbab86d941fcc5490242a52fbf18c43c084ae1a0318ccaa50eca71a1d187f79589c228839bc0fb050188c0337b1ac50270869ffc0d3193cc648682f8c4c4f7017c613437d)
(k 8 18 0xa648a8adc2e3384cf2522ab295c3383c14079b9442f33f8c7440db29f4ce9e230525191172ec79ed4303917e844cfc20dee67e1bb1c222670bec0b04b445fafe3242fd33f0c28986d17e8266eb90bccfe3398686550b812550f0d0127f2a87dcb217985f1d483101004ae6e195c834392b813290ba5486cf52204092ad488c1e1bc77a0383e8667079945b07884f70385f7923f8da3417e83217078682cffc67185ea273a0fec2fb48a548f30951919c2ca58607d84858ad224f703c42fd4ab446eca435309aec0e098dd2a360bea17a87f607f6120f6d1b41e07e9b8682e360243ee6d328a5a304c25020bd43c341c190b3a60f051641a7d2b8e40e13090be34b)))
(br 155
(k 4 7 0x14332aa30c8141202164a6da060d)
(br 176
(k 8 15 0x3a4c84599841c7703b8c2ee2fa01f140636cef3ee30a41e6cc2b126d4262b33bac51e1d5303a8cfa036d0be3e11028c2fa16c61c40e3d1c9664e313681d07599b4e2120b7d027ba7d5239328482d4ca40bd406077d01fa6d01984843a1e1a109420e631882cc5749f431a3056f40e0315b683e27c1fa2270ea740af20f82c622ae20200d2a1f2f8e946720b08872116119)
(k 8 15 0x3ad12544307fc4f70eb8c041d71858dec6fa01c2fd128083209d117cc6fb2632b440e518520713c06070f016883e41ea90954f681e213718687705778ac121611fec66b09818e30d01a84f20b3683825054e9b406a9017d018ad7a02635c8343228d4cb2311587817bad13441c745418acd420b388fb741c81ae4c62b5684e0788dfa0711fa4a0482c54261a817db10c407042da07810c818cfb0b9b))))))))
(br 91
(br 113
(br 100
(k 7 17 0x102d101068a49d56b522801dd65c8845688ff32a57db29843a3c92cda61558759c3083414462a0a4aa4b689e45fa1cde4ea29259941c7525a7c026d30a759c8a1d114022bda711e468d5b84aaea1be53cb6e809fd72d181258a46c158088c524b5a83586b940973a2f65f)
(k 8 15 0x1fcca20d309642fb1fd22e50fe5369a29841ae503af9486e76a9ca9fc547f2f9c4f652c321b441c54cfe1b151490da36a6f9a25302014620d0d8ab44869e96e11c6078bb4c2fe29052f27f2fb8c0956a0462d11ba5ef9ba0ecc29d2ad19fd73c62299c6127b83c4343b1317a1aab2799d025697aa30d5ab449e819d02956715ab446fbbc209e27880824db0249a05a296291b411da7b22bfb94d3769c46e7b0986954da0c2fe710d6482ccb453453f7c4f4e9043bc22bdc2622835724f1514a4486e1538b))
(br 106
(br 145
(k 7 12 0x6e22ad2640405422216d6eaa496069e059b6d417e84327889fc1203ee92c0d6b023b93cc26d02b1a673f90d7c9d309b486063b1b4844e61774e8e2326f1766f7399fcde23463893c126f2cd49260881c967fdf550d)
(br 177
(k 7 13 0xd93d7a05019b456810173f90d0a732fcf18c407028257aed01ef869320f89dc2641f71a1b2bcdc6ce4c8120a17ad18563171903720b0092c8119c24be1ba6115c8040e4b5aacd03464593d96df74c23b88c770046c977a228191b4607c826ce03cc06b94f3b)
(k 8 14 0x27c617e97cfe16ca43651718e3050888e322313a90a4191386b447f5b154e9269d0bf40619279d832816893c262187e2a309d48522a049c55237dd4e8034f54a8cdeca08834b61fcf744ab464d2d3a431021908a193da35240b7481a94ed1d2b980b6fb85fcaa9d2d9322b046046c0d40a8dbf1a2d9fd160ee115ac47f0bdd1892c768482c562a7842ff3898a04374c0381ab566719fc81070d6106e035c8d96dbe3116c35b409c696cfe018ed7a5f05fd3dd7f07c92c3b0fc44f525c98010dcc815529da30977a71d48649e5f43a567)))
(br 115
(k 6 13 0x450fe25718693c5502fa1d4b0081f203f17d22a8d626d008745486551f01465c94684ca30e90ab335874861a050c9b82573344756a2a10d4dc21f458b)
(br 109
(k 7 20 0x5788c546371e8964c4f310a3452670e80c29bd30d5546370d0557d1091a4527020a84406554f074640749956474980914324f4c8ce99559f7085ea5a8ccfbee11561a08856f423555192c5916ed118521b6fa451a3a06914310680d193c0f8aa8dcfa7e30809b68085fa371b22808cc84c057208cce7911008f60432088dd168c81204840db6b38963b7a9f1f)
(br 92
(k 0 0 0x0)
(br 110
(k 8 14 0xc30de1a4d05beb440bf47c0527ad4aafa0cad49e17e957464c39889a209191d53c14dc812160a00acec3379cc44345401d9cfa6f111fd64423102223bd388de0aa33684671752ab3a342610ad9947e150e8494a70a981c0f3378c8687c40d18814f622d103d68340e7b2d83fa69d675b83fc0b87c5a23a0340fba038e82c3e53210bf22fa8df29d0f94d920b8fc3105717d450456607048295303a288d090b8681a0a28d3a1510874340ac20880910845661d530d6d37)
(k 7 15 0x32c109490d15ba790cb0c2187c42a2b0940d0c87c45dba960140a7d14da6b01f6024b00c560d0f888c9ad1204327f0ab9843110c93402d130b385fb13e603861d5b2042e4303443810cb0c6ebe075cc4e4b5ba068c1d553f)))))))
(br 84
(br 110
(k 7 14 0xc62c845b44d88e22192c8843e2d1148381514cc2ae4d318649e05d100eb7151082f557113edc871089349e15b7309b5d4298149ee0deae1252a31c4ce29170299c526527e8c356d30120a55851854c6f3b884b2113888c650a9c425b4861f10261f14990c3a3f0b8a4c91f8142e43577d0d)
(br 115
(k 6 11 0x1ccfa17e724a419066e56a32e5189cc3a520a9dc2a7c1a14acc12dd5086476960e8856202b7a876d2a808a308a041110c7985b40ca302dc8a6a32a8645fa711f)
(k 8 17 0x1fccaa15590d0a2b864a52cc30c95cc22908562844ae1a4d018b8643e2148746d3096e4d38958754c0602548be521d3fe8ad852074521abe4312d55467e014a4fa1f09edab11c8ac0c558d84311098c43e47bd10c2b189484c146d0f8c40c0431b5d5048b51b588341183ad4473e83e2296ab69352c00a3db4df3951e092b864a52cc2310529965b685e631308f96c0c7e23ec0f53393c04c6035c8d8a41a07c426b612302477d07f42be49483e29661874024f5c9faa9321221d0b84c041f1851e50a52b642a646c07c434064d5ba581f13f04d0899d326b0a808ee2304a6c260f981b6ae4323f7a0c84083c4264726ad86c7e00cc2b56d1889e23e220da33b)))
(br 182
(br 70
(k 6 14 0x110045d0baad12182f369017e80c03aa36a33b5d9ec930bf44621d48ed3a1d0d0141c170a6d03e21e85fe52e1538b03d813393c1f1006362358d1a7cec058b1f)
(br 77
(k 8 21 0x1ea4f478c43e17c80d922e66c3937ec2232093f8360d89eed5297080103c74594078a7803c4021b76ab00c3fb1b1705d8687521f07d02115483e24f307e6e6ab13c04560717fd0c0083656a3c328dcd949938c6ce65f0c89ce82b0bfe2b0093dc011bad407aa078a98d10788ac0788af55fc0e1fc340293c93095e8680f19c6531f15414f81fd9fc59088132f8293ea42c11039b456219b15f61219195cc0faa6c7f29e297c5aa9b8cfee62a829f510e31b188342a829f021010cad4b5114da068dbe9f1f3b3d81d21885c2092787ec4fe070c9151087486a6e15db7cfe81278be46d3115fe172790c421d0d28d022fd05fa0bf5a24f150f9f48629058b)
(k 7 16 0x6c3e22f8444e527d0f81b2917a1e83c4368185508122b009bc0a5731e880cab295b6927e8c2e3909eefe2942885c2df2aa7c7cd2a227ca10f885452367d017e8da4422a1a34f8f9d82bd180ac5a2034dbd8fa1d1537653294e9a2293e99c5c29689cc4ee88441f1531502612270b82fdd108ad8ec5c8656746051f8b)))
(br 100
(k 0 0 0x0)
(br 77
(br 196
(br 110
(k 6 20 0x174e84d6a82150bf502870493caa4333874fa0f8b443e30d8c8609166d49e752682a430e8a434414ddc9a62135874864f0b532a44129e487c058f83e265a3df)
(k 8 21 0x4f4b0f843e1af595267d04f30098d6aa70207058257a21e30f8563640c389806e19f46222215ea1d0cbd0498ddcbd012bd10f1ac4353600c098e6401e180d153ba4c3612b9409f4029e49af5aa2b38c6c061f278ba0a853e16a156aa052ca42e0bcc279dc2612552c81c08d18242c55179f196a32aa4264f2fad42c1327a6d02870aaa56a1273530224f26a3c060384a5aa53a73df414fa880a9f41fde36fa1d2c0993d3a55e304fe3039552f7d045789550ea300885e35580d046c138458d0eb5408116300ae5037a091ca36df2063c07d81227a884fa670e8d8f72c0cc36298c4227ea4d3c7d3e760547696017b))
(br 117
(k 5 7 0x5455293281f613dd7d72153f45e8839a350a7c3e2154b17)
(k 8 17 0x5e83e2015a97b9216075cab56264a85964b568c4ac31a06654a55dd2981f6732581333a2bd0470ce60bc95ca6546bd9d02c63108c52c4e2b11a3278374b49828ca1b4987c0c4b55de8b97a17e864121fe6ce64b0c86e13a22df44feee5d86c3273170c697325230d26294c8242c02a754c2e0093dcad624c80fd13864ef3a170d02e1a290715410ea7c4b548ee39b0da3a606c399c0e2a5ea8d9421058190d24c2c141c845041f1a3171a2123b16245c6855194c7393410081f203fee4a97445fb27a8d320941654f952a14f87703d4f21ab531b4542194b45948cad5508037d0ca5a7c5c4ea0a2c0ba750516a173258a9165f1d51)))
(k 7 11 0x499946cfe36bb4987ca421008e8961f0fa1d4b00a84a544f66f94c161b78c162e0eaecf65214b287e2c02beb24f60b328cea9328047349ae4ca36a13d94b482e3d8bfc0db48f42e021f3f)))))))))

set_option maxHeartbeats 0 in
private theorem sh_0_bb : ClosedState 279 (0x20440500000000000000000000000000000000, 0x58000a08800000000000000000000000000000) :=
  (br 115
(br 105
(br 121
(br 159
(k 6 21 0x1f499043744a8a4fb29894ea0d2ca740a771572904e6176a81a253aa5e497c3f0a2d75406793a882be010ba9e34ad528e69301aa407cf69e407c83c4022a1346acd3e812a502894133)
(br 143
(k 6 12 0x787c920f4d9d43f4a0ab91a9b46f0060737051a9243403748bf36490f83e044516a4c820f058088a5f25ac4354989)
(br 167
(k 8 15 0x2044e9b0bee6b70b9641c8f1387e65b8080c6e9a2c8029bd30bc44e468b93e21f45134350389e3725f13e4a5049646e8a03408bdc269dc3ee3507d4660300406810393572aa26ae40eb24d87ee6bb76f24c9246a14661f4db98ee22e4a349a9b59125aa37f46e4d129587c1f1ffcbe374d99aa93a732f9551a2ee205cb2b70b2dc35661dcc2b3953899a145216428a41e942aa142d340b955c48a070a984070789b80e0d42a3c07a501d36e58c8501c4b278acd3e9b0b0180e85208b43e330189)
(k 7 11 0x14e9f1692d1a0e36c2a7d968dc92369dc40a9987c5a3682cf21fd502504042bcc665f151713e4deb30484d04969f0d2cc0189248821f2fcd9369f0b23c1a6107dc0d8c3784ad41a5981))))
(br 116
(br 159
(k 7 13 0x943c0f175328d437b64b2211a97dc45652c92b945a1f20878e42d1283a0fc89c3c3e33770302dd90b018343203c5f6b2451a46d0c6fde5ca2d114b219250c4718d09c287ed4033a83fb65a15a407a83d640f10fbb8481f1984cbee34bb81607e4548acf1687c3c333b83f2120a42874ca2cb640a02899322989406fc3e1e3903e2dd9228e48f1284d0a1fb50989)
(br 163
(k 7 13 0x39214dc66255c9c41a9f58a6c1c9a531a9c4243e0b0dd3e26b55968f0049a6e1bcd83996850490a6e8a26c0fd04a28cd1e2683e0f98be736160d71050242617c9dc4a0f0f9c2530983c3e251b8082f7318dc264083c1f63a0625764d60fd40a6b4fa68e4130989)
(br 139
(k 7 17 0x166e2276e9358c762dd8d720d0287dc2d389083a1389409a47f3058350a3710acd8c21050ea0513de4c83e768eb190a03c442661f050760694f2354943765856143a69208ec21b9094356a3ac0bb8350d0f83e93b54086fb03d5dc690509081999320874d28929)
(br 143
(k 7 13 0x6a04021093702b314a4210a2a049a01532b0f8f2cb00266cb3cc980e1a868a68a19c08e6024a085224a410f0f8182fb3994dca008a8cc79009364c420227389354a8139c289aa5408f8414289e944142908b43e1e0a07d142a2bfc94ca05c984a1e921a806d9050ca0f39b5905b2020ac94a6cb6ca285908515ca1e92105ca02ddbf89)
(k 8 18 0x9ee2683cde6b30842c0f349040ce2853d208ac6e4d0bdc4a059050a0e12729244e030eb88788471690bdd3e1ab94d8197251a12170f925c53b6a1c4061f092483e0465034ea1f07dc0c9509a7d7e92c638afcb30e40c69cb12a7c040318934260fbb1c482936c4ce16e88a6f6c93e46ee2db10a3efc3de45a490b80972949243c948621ee52482fbcb4783572b224a6c0ae5a2b986abba972d2a2e4a4d8070ba542c6e010842503264da044ccc0b0b83c4a496a91a6b1b9244ad5070be40909c1c255ca3c6e9a631500407e8487e623cc1c09316c8dd161433658941e490542f3855c8f84a1f428922509a4c1f5398074a9284b0a2d0f9043c7329018905)))))
(br 101
(br 143
(k 6 10 0x3ece6a6bf0b03816c69616a6070d4b0681c16326e891280c652d12a615ae81c4a0542c7d350213fe8a371146eba0b198163e4101)
(br 167
(k 7 20 0x5500d340d038097c1f25894ba5f09685d52eafd3e2eaf8620d25c901c169b17cba1f0581e2bf37448fec1e606882a50d455faccc27110b3d36d505848ba5f429b8ba07fed512965c441453541f2404254fa6873014d87f712565483ea09184ee212c8250536074f82a8589c0607e86442095303cc0e9b159b99825a98c44a1f4d5f80d1087dc0f109b9)
(k 7 17 0x1c1a1656e5f074f83424930e92d360b2c9b896412ca6802412585fa2092eb441330be8209b91547f71c98c745d0792d3e0f508a070fba7d3612734082c1f7268bdcb21fd4252581896ba5fa531cabb8a66a82c3e4119808825d0fa7d341d3b8e40f3379d0cc3a078ee0107bafce72b6631a041981e6b90e849344fb6da95dd677a21)))
(br 106
(br 96
(k 6 13 0x3c87ea39a983c37308c93c8a0140831352782c2453048d6f7b5122983c4747713dc1b98403da0788bfea61733)
(br 76
(k 7 13 0xc814560b05fa194aa6c56060d58c8a195a9b849955de0fa87e42fb0b0bf232b501408be850e8b2163327aa74aa350c8d2132a85a6c212296607740fc475da1fed7c2a4b1646399279bd7a4f507d90a557377214aa258e25f5fae53d7a5c85fa0105965366a42954960a1f9134e2068dcd40fecd2590d019153c2127ae49a9b0507e8332aa15bc42051a53c0798be2e2ee228dc16b9b509)
(br 86
(k 6 10 0x1c1cd1ae68d34bb86ee93dc020ee55229d1986e090ac5f21d825521b92090bd4c64dbd016a4274eafc6f09120513c4e469cc15c2bd44957745e66d)
(k 8 16 0x4ee9b44f13d5e61fed7a095587eaee9517997a89e11d0d4af34c95594018e89eea92a87815a05de74e6790dcc689034127705950566d0597a352798ddd133aa9254daf22fc8eb248f913f54a1f887eaa94e994e7c2059cca90149e3f5499cc24b6340fdc25327713d406849df257e206544f0f4680d351582c0a4f09a3424b5557c23cd7a89914987f60fede53a00f256a006ee0c8142724b5ab2d3c84fa94081b7bbb1a02f90684dde742f349b75a52c2583a0456014aa0e2b179899810d4489ee3984d2605e60abd01a54e655772d079dd448e8142693e11dd2a130133))))
(br 96
(k 8 15 0xe502a55320fe85d0a4905317e89ee89330ea15e405a98c43f98772c3f53caac1e49428a8bd1d2ea1514032eea80f1228b42fd1fda25ac059507e45fb92d415197b53d7a2e43f997db29e7152f68c8e93ecb2585e6ba02f3796b17e219028aa6ccd0a1aed4be815cb94b905490906f0e8cdc4d41702c0b499927c166ac60cc2d3e1080c04149f05a140f14501d714a9a886d431984a507974ee61b1184c6db1ca967fb416851937)
(k 8 14 0x3265a14bead0ea6410cc8d434db0e8cad5743782ff0381fa7bb5269a93e070ea6416321a4341456960640e8a6d5adf83da25ac8a4f4c85fe8ad2b3ed24c85475e43d9289d263513c2b530aa4c74260280c2fd06b4968d3051a9b532560d0bf46ee10ad15dc0d1bb86d52617896a07d84c9264a4d2a459f29927c39603dc0fb4cc88753a95150ef92cf4aa29ccaa4aba0ef7a054aa74c40e1db943a95299cc329d250ef661cc35e10bcf6dc46237229b54aee17895826490f0bcd1a9504864540945251de4f1534a5435741b45574048a925524a81338501))))))
(br 112
(br 101
(k 7 13 0x345fc27b95602090701aa4435667f959294d146e3320845990941fa2f21cc86650ea4d4c004327aa90ed38adfc0e3aa3cc24e9cc1201274e68f2fab7928e6050ce4aa40f155bf85f627bac48f90069527e83a890f0281e2735306402d1228125344da92bc8a84aef0382b4480c94a62fd5e515be2d5e467363cae40ff36985bf6200432f2b5377b)
(br 116
(br 93
(k 7 16 0x3747ae42999819244687a6ce60973248e4863310904120204a2ae49f228d4dc3f2095c679088dc068ab907e822495c8350310925a2c637c6ad179128084a8a0e4494d3a4121a2c5992a2c6e9f49b504a8f278740c92d117)
(k 8 18 0x3f80ad468bfaad3a411990c351ddb0453d15bf9040e334e8655643124c6b511c12b507b46a43326de299dc9275074648b6200a0219895c85d6a7514dba01b778c74559ea3d6ad29e0e90dc65c8be40a845c692ee170cb752796ab21b95fc030bec4eb4a378c623855603316cb8dfc22820bcce6e56e8dc890a86fc63a1122526378b8d24cc4c01a24752644a4ccc2203e4e69529802451b8c56add299fc3d52028dfeb503e46e7368c981ee6e89f521ac48daa6bd1d088abc801f280e8a93493c8350c9c40c98d6b26491ab797c4094984407c8e63a93cb6eaac4cb21cc0f768c997a530fd475e43690e242e166242e3a194f1525))
(br 106
(k 8 16 0x883d493c264740400c240a0f5f19d498a798cee5a88969e4225e474ba7f115121dc1b9bed7c75163307e12782f511406fe3300b8cb40119fe56195a92671909bae42fb53088981e790bcc29426437307fda2a623424325a3cac4be0e5487c98561fd456334a9b4a6192d06a9568bc97c1c74543713bba46f0af80422474224099b241c2c724660fc2f2228c92283c12010737e300203075886fc6b9df0026d1bae4df6b55365)
(br 151
(k 8 17 0x1976afb18da11130b44a2a1e4fe92150985dee1c7a07ea3cc2329b8ac9eb103fa8a0893cc5653c8ca665d07dae4792c41f9375a93d7293dd01f3b9588ba1545a28cc1537091140eb1844dd7232a601eeb3748640f97b34a4c5f12a7807128c46f12d45ae46e01653c87b0050e13edc51e4020f713cc6d22a03dc5eac32c2a5d371561c252ea2ac52415804b2f6b107b9a4590c8f22a551d00e37b5124863f932792bdb6ca28040a5d0e9084500ae4f2d21d4f0f)
(k 7 14 0x238a9e5b415073f8323853656438727818652b18a28577204d9e5346a65249e27e44aca871281d2aa9c90996818bd93de40880de4262d279961ccc3fc84c2fb1b596a6249ec0f90e85f64a2a158452a33094557405621165f490d442110c99bd86d0887e2ba19064cc4c18844cd16ca22ac432b51537)))))
(br 98
(br 176
(br 163
(k 5 9 0x1ca546611a87416038d6729f058011509b08d58c1f518ed2213110bf6d103e452037b)
(br 167
(k 7 12 0x21c1a9352220681c5609213e8554aa4d8d2265893919f211f258fae30357c8e070bf485538fdc16771585df44e220bf526a3210fa939f01882930d05b0817ea4b6c0ff469a8983e931b6e2110383e41f059e4532971b98d46318cdfd01fb8a06acb7835a703c4c20b1f7d15)
(br 166
(k 7 14 0x9f1eb783b1a82fb43507880b598ecee2901b690b180c563dcf3c81bc617e81c8d248842ffcb0e81d3e17ee8825c40d0bf584612384fd23dc0ee20d27dbcd594471c6de17e834d50e2101bd8a60d19fc6530bcc1206688bf4625d00f1a705fa163e2a3a41a0b6d3b8246a0327c0e17e80c1f3a7b13)
(k 8 15 0x840fc45fe1ffa3cda1c484726101f226153e9382c441042767b9081d94072c8acc803fd94f60e0b1cbbc7d1c88962ad1cb89a82e1509bbc934e290397c210e97d8a0b1f03e3a2b327d04c2e0385e54b377111429b2e83e5d259e43e6a63282907fb757c3a32874277a5d9f124274e07d100e33d59e071cb69c66d1c04e8d2a7b23b987787de8d7ad11d1b54e9f0ee471335d1be80b7d6884cbaa74935631ec03711b607ee7a943b39194269226d24ca1f1d9c546422224b14132f844927b1ef443ee0997cf64259a3d41f716387))))
(br 155
(br 164
(k 7 14 0x50480cf2132993ca33291e23b3b908423d85c424f898824764f18d942b0a04884c5028981258b88a8142e9d1a898547665018880a03630ee12054fa700a0a9947f254a141eed1aa740a26221b455266505f67b328fe5c58a0f42406054f0103a07b8a8844331a759439c99943a771341)
(k 8 14 0x9ea6e113c6217fc531d9942ea36d111f13c1235089dc11329245e2329df6e772041f09b8e6c5e2da05095363d0f91f2623a53622574e13aa6da53988650985dd231113b95a08222789ac8e08a24770bb893eb41156db80f878ee7c8209e23f4e2f1018bfa470f1cacdd2138728ec624888e239088d62481238988e9e3b85e2250bcc0db41b4a6074e2d2e827b8f85cee2cbd93c273e188b26f5ad0634e09cf8bc4f4651023843c7f2037b09512ca02a758aa5368fe851fc8a826a4e5298940f2980dec0bcd42d1db088c455e4090c4e96d048d4447a1685e62503132b01))
(br 190
(k 7 17 0x688c40e4144815074494c15021ed120e3204212ca913e85f130f889ec0f981ee490987c434e7fb9f422da316304624070514e0e37a8c81a7c650f8261f7d0be6a7b7704e94226dc0edb8f13ec72613b888b91f09a9c0e5394ca30b8f8883f977051e86981cc312a311190b)
(br 106
(br 87
(k 7 15 0x3e2d0bf4529b4120130c48ac0c5f44412770085fa0a499e6743e16308aee40885fa0fd3185c343c8098c1a0bed3c7d0483cd5a23082c645d15bb8fe8131432d140d4896b33b9551277311ab47745988a94ee161fec0f1094087df44b2e87e4c1432f1874f293189121fed94321d3fa4cb6747fa168addd368d7b43bee9e4bb3a1fb1)
(br 96
(k 6 12 0x2982a0185fa03f2771fdbcbb8740217e9b412a7da05e6917f7094c1e24f4883f2771d994131e17ef185ac40bf45ff53b9)
(k 8 16 0x5688d68146b440fb2544207d90ca6d107b888408047526d1029fc842322066a5620937884530e81c06248d22474fa7f02a4d3c428086412d11583eac51a864021798285c0f1694f476c1a10a937d03dc340f1db8d0a7d012240ff03c0f749a147fa0ede00cac2fd0c817e8086477630b03e62b00b441cef038c4730e81eee2113786bc8ba531690a93399e40f17d0ff6893b05fa16a9a14f23a9e0ea44ad4ea4c2fb531f42fb15a243a078c28a6f3622a15402078b850a5ef182a40fb094f0d0c457720fd37d87f30041617ebbf8d6227952475ea0427844740ee87e408664253a6338ca60211a338c0f1218a4dd9d11c5e6b1708384fb9d165)))
(br 204
(k 7 17 0xf417261e8a9dd3c320587c23a958d0233d4a090b3181231085b47206174f04d5a9119933b8710903dc5f880c12315c9bc6f0d1aa79ddc4de07b84c4eb91881c6a476301c3f88182c64569c01e654207b89c3884aa465123b8758c5502527b0a60f13f43b984f455bab90ee09150b4f5682603c44e3d89c266a2a1a817d)
(br 99
(br 180
(k 5 6 0xa70090c0aa11b43e8280b45e499008142fd6f)
(br 164
(k 7 14 0x2b054c8641227e47b1a8e81ee5f29aa4860f7398d4eea31109d8de4731dcef35314144e597d10c1eede0e83cde3b824de05a7089cc13ec1e20f09c0207e41e2171fb875f53c2fc85b8885c9f4f520156e3517d97ce6e33c85fa4f0f13)
(k 8 19 0x2b189c46a6107e48f388c4ee61631f40a1707e4ee1d4f0c222320900f982977a42fb448ec124a03f24fe5a62352988ea302fd13a98794676e96d18a6a0913964f43d1963e17d8f5922d310471884e8cee3b0e8f88e522fd0b08f18952b14ee1e87f21702c5f60296826a45905fee2111ebc86a028889958088e353e83f91106ae2023897c6f5088be1617e8c83f92fa78db278581fa31050de930107d4ac77379f42217e8227903c51a3769cc27d1d4f0ee1617e828ac2b18c760938c483c09078e8d4de03de060257a5f6d0d41fd303f59f4e610c8ee0c45f635369841f9892faf412162bb9)))
(k 7 16 0x1098c9e0869c1e712193d9447ea241f3295279c421050ffa71a3015c817c53d2bca05518485c7cbe5083c32051581c07b9d13e813f8552e329808784318834c746070593e9da205e2471a8c4041a710c8560f991c33a2f60501f6cb42902fad15f196256d07cc2fd0638940844e9712fb685fa061c404be8f3118c3ffbe887264f394747605fa02ca770b1f79)))))))
(br 175
(br 106
(br 91
(k 7 14 0x3fe2a5f15c4a051a2104d1ab57680424065f2a68c3e425516a0700938843eed09c4b28024f488dc1bee9c6017697d033aca44957ba4b2e8dc4da457b87c058453a275f0f8062454afa754e2e92c842b588b4025d53c48983f20f71125aa3538ba89151d)
(k 8 16 0x10c2e910b31253a78e81955108be208624094f1d219684081eee303c5542f5205865a2e3550e85c0f1a9630df6090ec49a2092100d1d3eb8c24321168a7afb6c2fb53558371d36bc9fc2bd108916fa73218babd37ce81098c6f3038dc2fd0ddd0dc566d0b02c657c0d1b975122104864144c012ba8f3c97c97beda1903f2770b8018904be87546163e10c058653c742f5226d540201c2c323b22732744b07e2075f4e83dc0fd0b8d15f26c1ee17029083f13f82c0e17018154e0c80c758c7d0ba7898be15745462b0183423ba013142ce6089349f10df44c503f54eb54f4c84c0212ca2becef03fe0968a6dc407e425a29e3a11158d))
(br 96
(k 7 15 0xe8222ea12591d2207caa45c07dc322202d8c0a098bed329b93c5a4d865624f2243884b44ee636a3d2681219268185a6d0114e2219029bc385549328016d5dd529c535097d0a458b5620085801cb5ad387a48a72799251217e8045a11203011889e74e1efa768eb1401aac96a1312985e610c74fada3a8bf4610125150a61e8510a4a053fa481e2a179)
(br 116
(k 8 15 0x15e60f5018dfa13a8ea0f513d41e269103d947f2190e0bd58c3211130430eca4f171421340a484aa144b2875564304cca9d0bd4861d284a19d0e87b4843329bfc07ba840b9e1fd83ab5ab13c39684e9c4c41127869d49a378748c59e4278e91c0f921a241e9d0de1a757f09e890b0481e2189621692191703e4264f03c53a05378444d05a4c6879dd36834a62245f60ff899bbc621c5f67f7193462928d0e87c280f529a74399940f94e87a3432924e61e5484c9e07cc6bfe4865565a3f8fa730e9243ee245249e9d3e8743cb5278040a13090276a75438ac0b36192515)
(br 121
(k 7 12 0x146c62b07aa44260f00abe2d7552a961100d3c5c2b254942f317d4060927985fa7f3c8ac854a81ea790fc40d7f0f10d424a962a2844c8d496e89e052d5552c4f318e8240a6f1580c031250924e61d63074079a3804fe2607a83f21d0f4f6909f4207c84c4f0087802dedb5a93c3c26fe251ac260f1d152d09e2be42e732183c3a26d2258b)
(k 8 16 0x71245315099962cbe9f2e845869b66e7526c3b542b09524322a791b65a4f4781a2c459093c356b0e0b12c21d240f70c89ae9b84d6da497c96193bd0e2b89278a9e43c44278270f691b87f30c9b427b8d4c4a1e2a049b5b219d55d058b223f556d205fa6d49348755607058a968087f54d81096a7c3d3622c5a22793493db4dd03cd22a24eaa6c1ed42e95a7c45b782e5d7127c46d4074fb180f705370562a10a0e9b1e8ac542faa0eaa6053f8ac5dc82a211a4425a24a146ecb2e83cde67901d1)))))
(br 182
(br 106
(k 8 15 0x300ac44291158c43a006249e0fc845fc5c8341eea31088168a8d3243220b274ba6d04a656312345a53d7c57f9123a935a83f23b03a1f88640bbeba16f18f89154a757c0b0681da3c61f6538c3fb98740f70d0fb441d2d1538c275a476658555f09a25a8b0fae4fe2605e4468884162221b45525507a783a7d05c8af8be03dc7622028011da94f319685a1701c56ee3704b441ee736f0dd72033180707bc2a694ad1038b457622bc432bd688e8a62d0b474769e2a204033200ad563a23478c5c0d19f60f6887e40fb50ba7b29aa02f1aadda0bf61d3ece8163705531a2b5059f444c6212784fe10194c7572be26c2216b90bcdc60d7f138d)
(br 96
(k 7 13 0x58ba8b4342a7c3a3be507602030c92a7a0546190bad5a3620ccd8164c991320f51902819a37283d3ad1028880a0e84c9907ab188654dc3b215740670806a7ca1d85c5886406527fe529974b5855092ea9167f2acb45f50858a67f44817ea98b6ac43a12fa141ea2182788fecfe17ab1d62ca32485c0b0a192515)
(br 108
(k 7 14 0x132781c4f2843a9e1307d91faab03b484c9e995311e64d09bfb8c4f099284b560715012fac4695896a0fc814066f4f0eb49acf6110f00a4f015a8b8008293dc6a90f1287455f4078ac04be19049640a13cba2b0380814c6d2028070f0c8082259b515d1)
(k 8 14 0x95be8d20412b302864165246832024043213029282c6e2a09a22990c9244705250324a37530594c28370692a93533f894a4951727b767c21b45a41e65089ec6992aa4a603a8c928985073110e934944d53290b1b93883e6a6d902e88a8da0e86815be074554cde2ce32c46e8b0f03a6f0a2fcc213193c222bd109ee114494af9264a15e2b55337856088680d090c92ac5b30a0a634dac432a95a8dc1a1d290149eb501f50151ad406d10c9280a4f0d0f1502e0b808656a4a5f0264a27b8f46d775ab65623785d55d))))
(br 189
(br 84
(br 164
(k 6 13 0x1f452089ec0a1d7d189959492a10ed3b94b4be5d452589e01588096527d3c38054c81eede0769ce6112597c057d4f1505fe8a8e4434e4979)
(br 180
(k 6 15 0x344123ba640a79248058bbd2a98c2a81ad2483b0ba20ca953a344577437cad4c53f4e1e45512128a17e94a6d258240c9a318742a6b0add529134569d3e24c2b5ab52d01)
(br 158
(k 5 12 0x1798b42ff0255b36b11aa9bd13b87d56e7703dc0ff35564426b0158914776331)
(k 8 16 0x4f987cfa290eecb14975d4a61bccbe850bcdd211c22996513f6bee942948f22a32a343a7f108de255a042f4ee52d05512ba5627d40885d4677050840a928904d383f7108247cc5146524b3c3f942d39753e1f13f9204d38747ee43d993d12e90fdc424f12269d3e09ad3117cc891d4bd470bdc43d223884926f4487912569ac3a77d53cd9b680a8923854c91e4569c2141e174d048aaea7c03ea4ee01eacf14d04e49695808090f994c07b8f85ee6f2cb1532776310824998144805b46e8f26f3f89de9cba6d4d87c77368243e662054f2810ed3974524510e8fa72f975cc47a043b4fba008f6ee214481502990f2b03))))
(br 70
(k 8 18 0x1fd9e4221799fca49e171f43729949e5bb3e014c65abcb6a04322b6f27d54c2f5d5498c6d27f294393c87688bb752c57ed390e05d3a22993874452caa78b13c424eaa40532046d48a7f2788473079242e03a249803690f0b8d29350a488e027f7d01f2df0dfefe93449521e17a72d146924f3293a77458643a0ea640485b440ad98b1324903ddfcee912d451943aa90294e1d2937ed0b50bf51fdafe0bf46ed10794d121f9258753bdb1613d49609292745c923fa145343261fd4edf0e84fd9d29d503a7f53f69253aa1791f)
(br 91
(br 117
(k 5 9 0x2a211126a1c32d18b4f804248744231d10082219069340203872d)
(br 99
(k 8 15 0x1bd366d268056a3988a1c09174056a1641a1f75183ea6b1103ee6b8707d4a07fa74651aee4d83512010c86402093b858ac0e374d07e21951804fa0922432013e8b676a48d01ee825f2594d4249791161645974b49171bb69c7c148d14a9404c29e43ee3a729a2ad4b20107b8015a8fa359285122bab12d32c3eb122a981cf2922c864774401c6ea318d2a2812590d02813133265b65a26f6e8c41f7b424de5d08964349a0e85822d600624d2111bc018903d5f49c048ec680104b49cd328d054f)
(k 8 19 0x1a25a835740f551a449e1141a9ed289299f4470399a77c2f5c9299fc4e992191449492405265b659d1778378a9d24fa9d14e0a550140fb874ed494e8222056a72e8082a6413120296416015033a211d7772421a12eb4a4c3a02c6c89548d104747d45c9d485d2581fa5f693e9541ea9e5a13c1944a649e1d451bf68965f2e8046e1ba9e8546e39307e2991b9123a07b8448fe3410744f7791f10e816959873092f81fa2354e4709410fa2caaa50044145966d40fd894f0e61a4f4480e8a4d1bcc85f104f5456f964da15a08b2521f4580484aba22a61da2794965)))
(k 8 19 0x1ef521d01ee492ab743a7d910490a634e8882e9e0bfd0c955a29e2ac88450402c843322630bf332732901ea92be8b09e8211134174f7d538fa925a344be28717d5520c8042f8bed420ab51394896a302e991bb75a29b260f907fd029649ba2011535a7f850069c2e0f71321750a68beae616a01d107f54ccb42d3a48095893433a23a13dc07bc297d424b24bc9a20283e4e602d05a2a71d08a78a822532f92ce6872081fa12112a8e54a9e4904d079a1d6e4f11170266445954925f508ea4171954b4a69f452c98c6d111042fd65a7c041692d249e2fa22dc1f92ae8a64a59412f4432521d28e2c5a68b854685177b))))
(br 91
(br 203
(br 117
(k 5 13 0x3b884625a8545a75153644a5454d6227d03b0e022ca2c9279d1)
(br 153
(k 7 15 0x240247190d69b11348b30e4504452336600df42fd0540ff0bf5666bd30f85a1c069b4d052826b43a6c448a0acd6ba109bc927d20a4c5f30fdcb424cfa264931109bc9a2f98f80828034da688202b1126649392442029b4599)
(k 8 16 0x7c0c84899ac1e607228ac120f75180209690f8285f5098ecd21f7700e9b0f8281eafa1d0640a1f0ecc84d05239b4d27d0499492de2a02b4420807a53fbc681f25907fcb5160711abe13410f9e6a43b3c87e4452098ec121f548a83dc153c9168d2f81c2a7914d4b6caa0ee1c0e790ab2a480507ddde6b2ca6db62a8b7d11102b51d4822203ee224d8713114a53487c0f5870ebb82ac04b644208480c092581fed28d55a2c4c3e0a148ca826b2f8240f59921)))
(br 196
(br 159
(k 7 11 0x59a1c87032e8af122c1f9657301776b02d1d4eb94c909542f8815d36c8586b6dc3b640c21018938c412d36cb22a891d001a70e8aa04be8d4590df403008065a9f015aa384259ad00dac1a1d346e40e96b2cc91683f2ed15a769)
(k 8 21 0x2e90854aa1b2266516894060721473d80a1c3290acc356a5a83ea6b23a94065a8b519948bdb05d73519953ee7700f6c4c131657427b83ed16ab1f2151e8b4d1dc860d2c90c384265018f65f32c38275d069bed4dcf2379e4e627cc6e13da8050edb130a44f31f44f3733d80fb8fc76cb2ee6505aa7b523a94493780ae74454b317546a9154883fb9741ee1f132a99504449b1042a2259188260204111359344f6613010a8861e24104842a020d99))
(br 117
(k 6 16 0x22d0a43453c8541a2b542560b068c514b50a0682c0f167925952794a8a888471081c5231458550a8a192cae7440b4d042894501)
(br 153
(k 7 16 0x29a14541562192f8ac2d5385fa32a782603fd3c0ffa523c5366b5982a68d6295181ea320624d050c8aa6cd6220a97c826b090b43867d397d3e622951c1c162c81c5612210c814ba8a26c442ff4388f6c85895360709b502a56a84b4c42b4b4c4942fd0c53e855d03ff378b4c4d65d4101)
(br 159
(k 7 19 0x472c94e5302799a724a74ea11501f2a907e54cf22546a6454761d4b4f8538b1d8f87fb3b81fadf0fa08483106894968b468aa64427329d528d0ab7d048610a9cfa3e0a0059422aa4f8956a1d4543574034d616b968a087c227d5f)
(br 177
(k 7 12 0x11e5181ea055c8a41fe0a565460fb45a35360ad1398fee07aa541f5c8349a0b00cc8820d4980604d32276a1cf29510536229047db287736d8b506ae8edba4b05b48983c889340241130d2414587d157201d1082020d9965)
(k 8 20 0xb24d03fd722706853a3988621259268577219146ad31298082c050d09c1be5153617e828db14a2c0217e82d4847a700905424ba32f8383ea951c4e094526ae4b2049ac4e59298f40432b506b78a805b7567b68a7913cc826782c7a3145039693406afa09e45d1f45a8c07a9cd42520afb26c39692a3e6b6d9e524fb522a52a52b9b6c76194525877fa95cdb63b873c85f258ec3e5d3f83dd044c472944f354b987649149e44f35481fed13cd52e60727d8fa730f8ec9227590250bf4ac5096894c51416989adc6530103ad4050bdb00e0d07b8ec16a3191502aa5d111b0e2723a2c963b3c90546269d6511)))))))
(br 84
(br 196
(br 166
(k 7 13 0xa6153e9685c6aa547d7452239921d294a97a2901c8e2a03a70549a75018f822034493c9a2149ad5743ee496f4c49bc426503b941577278d6448a826214fa49969cba2242a953c9772c65448922b0ab51f0074e85085020aa3ea949d814909acb25ebb8ac08de9f4f66f15a3ea876652485fe791244717b9ac44f689295129a4f87b3)
(k 8 18 0x23f4476b33791c5d258491f1126c3a049e08897a28b045a29a12d16856897c5566628118c5f313aa7dc9e400f72f9e5888769b048ee1d36c524a3d1a3ba3c84239df2c74f2c60e8843ea93285d3c279dc0d38172590cf29e2b40be83bc912e3c9381290309f13b9641c127b68879017bc38fc48e4be8b9b03dc449f6a45812653994209b128c65210182407e824063b110253e1cf20893c125915a72c44252589ad32957d0d))
(br 96
(k 6 13 0xc3e60bd42fd278a7c7ee22210bf4ef5a0f98050968844428a07cdd51e10da80a0662b105feb53a8846211b9)
(k 8 16 0x74f8c432750ad15027900e2a224ac1a1931aea7c05624ca4c938b0060e769d2d41a454ca4d126315ee0e43a4512993b4900aa324838350e9519e2b1fc462054ad080c8449111724c2fa83e4532e58c623a089641292890240fb025251295050ec1107c994df3a2b4e1334e5d3ca28224d0449ab1b31366c6509092214088a64ec0bcc1ca633aa0c97c1b261e4a74ab50c4a64500a84f6095ac49dc9d03d4f20f71e47454a41485cac172498a29e45d0b864040eb54aae4443a12ca42e492ca2dec2483a3cb2b963d104c6f0baa6e4be046e58c0bf46323874b20fb5082754239d49a09e9508a80a041a8b7d)))
(k 8 18 0x206994be09210a86e173297c52c63ea05462d45b9542cb65134f2a315355ecfa8617cba535aa08023101a3f540b31ad4566e5acd898c620855e4e90587f27513109ad364d9ae05dc4d108ba269b17110e32fb544c9a79115484e8898db2264d04c85061c03ccdc2fa2c963b85dd2ba6e4d01ee45ac6811368f0388da85aa7329e40e16977a407442be75467a0812a950b44b492ca12c92688b4ee3a7963048acc817110ee112c8693410cc87f61d035a8b53b298089ab52c824ee550b4101100a98ab54f3a219424861dd05960617a705fa5482db62f81844b282750090d16177d4f)))))))))
(br 117
(br 151
(br 97
(br 99
(k 6 12 0x22c539e8fd6a29899a9144f98f2b613de2cbe3f50878ae111887e66522d389ee1fd98d725ca99e5fc2fad89df9424a4b)
(k 8 18 0xb5008948a0bf2a107dc9a37570d6d51b9095c6a0208c3f23710a2b78012b8defc011b9a8ce1c1bb5536b25f8b4c24d1291914446310aeeb7218ccfa294a8538cd0a6f061b984eac61f96f0cc460f89cc5322008d61cbf07e2736dd4b2d36455fd3a3cc29b3c93572533ea14524a4b11130a4961307c48a632ed362bd09146e63913981f907c52aa161a6c8abf113490a35214e64350a6c949604c049666bf871716e1183fc0e1fe045a253c9a8a72565a2c5a236a4d2d4eb061646a1f10622242b2db235713b8ead96f26c3853cb690bf40404b4ead0bf43a460fbba99ea729a2c27db6dc57e421e8c56e234588a0d148516a33c18cf2c4ce63f1d4c4222914c5fa8f370f))
(br 90
(k 8 17 0x152b708ac4278807ea6d626a0bdf8a56e0e61570cc7175832c45b83b14c27141b78c98c6218a6ca607e8de617aa14ac7ad9188222751da6dc3c3f90a87599d41f50f28454ac7a310eb888e75054262d3f85e201f28e571085e3560b85e217f8bd4ac17ab2c2f10718df8266f2bc1a285889e2623d22a0c221a44243618397e7a836f03f6b404c520e3d5b851e40ff03807bb0d36de07f9a80e9b1141b6896089681cf22ffb518d6a6101931a0c4ccb7e335318852c950a742f965aac3f9a9b74f203aac170caac4d077f3e18d0626651cc6619419d45c7fc2218839f2598c3a52cbdf37)
(br 158
(k 0 0 0x0)
(br 188
(br 76
(k 7 15 0x1511a575b5896279bf0a8cdab7213426d55f9c4a44b87373545a5b2fcad2b45fecf2516c66290fdc5e2099950a293ccf8884a473780fb3787c4f2291b81f9a84cb0e77238ab883d0bc44ab62d4fa68082123aadca0107d57e1ea1284219f2d39494f2375f85fa1e07ca14a4429284a850f2bad85a32b741e5b69dfa183fad88c260f0edfb542fd1545)
(k 8 20 0x14e2e226e5b02f14f83cd4b22cd6c5a3f078c2148bc494599f4d0c22a67eadc2d3a9acd4d51ba38386603a6a85469be1d6e471b9e4521e3bcf462291571254e61e615b5f9ac7e294ebbcae431b6869f2d8c42549b863f3395c953e318721c0ff1887c45cbf0bc4622a33ac88808754d9aaccc2bf5bdc8bf4e83d6e13b91c56e1d23b540e57018115c0f013a8290f7785cde0ca11424a674fada1ce6468e61d1099d6d7e37234fc4191e36edb290f106bf2525506bf5b878b97e2a3ca1407d83c6e2308b4efc0f74345))
(k 7 13 0xf25894dabb11c0f8b0a0c75269844e7a0f98082f89cc47bf139e89515161c4c93cdf984a403dd0dc3160fbb42b551a611b4e71617ea84962a3685fa23065064b118790cccdc11045b4577520c8e6d21a6ac41f3b9)))))
(br 155
(br 141
(br 163
(k 6 12 0x340ead8b8cc874e3ba53394ae2231d868dc0cbe2d06e0f738b7a8c168087f24b0cc9643078ecaa062389)
(k 8 16 0x1bdf92c4a7712a7312889c4461e03ee89116c8983d28c041ae2010692c66e29b269b80f34d9367206385421f51421f5098950a33b34907f83ee391100f75283c56390d1980c8c422e0080d162105edd2a05c8695113bd1c421e0950c2a17bf15e24701a6c4266768d015450decc4c962307fc2fcace23d53ba8dc022329c6e0103258b806764e1591e2b67c48e40f7124dc5a210ac0f76d8e42ff03cc566b6d8785dc447b89e946460ac5c860f2107f4b175381f71a442568f119c47a395b030d6c8dad96782a198b55a3f0f1b406bf168449a2e5601eb6cf09b4d18569e8941100d9f566d2b2687c49ca168359ee0f368dc9a714901071269b4ac3c92395935))
(br 116
(br 103
(k 7 14 0x5285463867519cfe03c87b62215099340413372281a371d6c56a0dc339914d352571141a424d0e61e251989d1afc6d08434ea37228041150b646a211326a48ae3b1b8690f33aace62d19864b63b1316c1e0883d2a21353bd5ea412e49b46e5b4d03)
(br 95
(k 7 10 0x3cde111c8ecae4d2ec0e04323c8dc3c030d1344786a603c5a8b812b8478669a937cfe16b680d2301964d453068046e133307626673fdf94285254915c6abf044133d1c8be6190315c6b6a4589)
(k 8 16 0x10a3f10e9da49ba008dc062149bf22cb506ad8b4d401c09037e66190c42d5981f675118f462ee22ced462219239644edea96d9344713a243226088f49a6a0216422da009eda8266e998421108c426ab61ab484608c42dea65a118d4429212a1542761a2d8b44084406888c4460ff3507d864112f26fcb5b1d9344a098cc9a5a4e19e7aec0c328d427163b370f2c44e07ab0c6d3a844e2ee045e56246045e4926a094d406372ba6811352baacff520e6ea9b19ad57e6a2143c4e760d4662389191315)))
(br 166
(k 8 17 0x549ada0d1f9280aaec450c6e133304c7a9f1b834d4e2268b88a170768d1205c4512193891c2a1681f62aa345a47172181ee89dba90e2b2471b84a061bed87e860687a226af2146495bbbacc446e01a384903dd6e2237239a8644e0f5b26acf8913068dc7e8116f2c03254f854761944bb862273a91c6e71b31dd6a893491d0dbc8507ee5a1e9fa6878371983c4c9a188262225102261735b6807d6a45c2f771269580e89aa44ada7126818bf7a367)
(k 8 15 0xca6cf4d9641d2488c4203bf1c22e5936c8a59b34db886f9d4a696950e8cd16310d6d0490d2c9184b0d71679a875bf42a84ac9a1e4d4e2152988bc34695c248a9a9c413170d4082f540da9d40d0b9642a7121a29343122cdc8b2f86a249a04d24ce89109d896099359c422e33252d21935b477311188d573e5336a2c2e6ed35b82d1732d0c4ff85d5243310dc308434c84af6c460ac4c7a2d03dc620610a26d4ea4d19403f76c5623c32481ee4d373523ca32a88c2ff3d07e2f11ea28d4ab2d8d446bb03810f11))))
(br 163
(br 103
(k 8 15 0x1b9990c3e2d51347e851788c8a7a376ca6c9a072287c5aa155503d54e419141a17d6c5fbb0d17a92aa4aa07ab1bcc07012687c44741aec0263d513422b1178aa330f88a86f1370039629199345a431282613d5560d0bd44f314dd9fc5a25c9a703508372f6289426a0e9c22a95717c6e179895424501f62d8fc4aea2d83c7e5f0d1239625468cd0a965e1100c0d5989cbd8a1111adcc2ae38806710d2682203375bc187c4332344b8607c94e851281f2552f15a3)
(br 161
(k 0 0 0x0)
(br 95
(k 8 16 0x1168c3a032f3383f2615f81ee308676b1bcdc46450f1105e61891145f461f94617891d14c2370f185aace022a57e61030cc6a1683c486661a301e536f238742685804c31227fc5e179995476610303d466c53395d6cbb2f30d19e8d712a32c91c048a4e87f21a068185aa63f32f8761da2474037f1544b53428061ff1d83ccc1ee314ce571281cc34607d94cbf421f12e4d50a9428eb96113eab568fdfd737e0382cbc6e521fd41a33008dc4613d4d4810525327a8b466252f0667b7e379a81a843b0027ab9bf07dc27a82c1e6aa18904f53533b948507979144aa1a3a7)
(k 8 15 0xa32844a33518881a070167a0d7709827723561ad834161983a8c46225081ee3981ee1d50a99c6166e1e255350a14761d2aa25460bdccaa0ff83ec079783fe02c455b1239e29a88fb07894ae07b8bcc23fdfce8b65f1fefc5e03e57ea11d198987c41283cea07880d4ca58907fcaa1ff5496bf03fe1ea107d97e004f46e5cd885faa6018682c068aa0f52283dc9542a99d2fc3a5f198954226523a81e0fb2367473131a88c268096c3a07fcae5b03fe1e0fb00f71783eec4b3a14cbc6283eefc6626230bd8a11350317e33776280f2d898391cae110580b00bbcf4226a23892745e8d186fe1e11198941f9a3a7))))
(br 162
(k 7 16 0x72a151a6cb68513c47093fa8510abaccac1a6309b378a8c2b523d00cb607f8e5461f110b889ee7f0982dcaa91e8553ebe5551803912aa8dc56e1e16c0c6da3c54651cd89d570589ce2720359958061a31a8d5203378311c471483139ab07396d3a7009588e0187c4f4c607d54e3b37bf)
(k 8 18 0x2aa8d3a0324afc12a1554061f700d76bf2ae593612402a3574d8ec84490de0c02b94d950983d335396d1a3987ad4c31284b420113328031880ae40fd4d150b95abf95452434aa496c012681884bfaa1a8332b924d4430e21f7658ed54e462560f109544f96e5309242f9198fc634603c166d35030e4864a9ac292b5519d2a351095c725b05a857c731855e8c355d8a48639a853a0fb8a4aa852192a48b7354a8186a6c17986aa31ccf92ccb21439cb3885e3464b03fc2c2485a2fea857cd472710d5b84a934d47607f959841a39748dc0e0c9b09c0fd0bfd36be21a481e1283ea071c9395cc3476a1f1)))))
(br 121
(br 151
(k 8 26 0x8a50856e941458fdbaa75892542172cc9cdd36b7169d60c4a15a289919524d9152441198378a2b0daa414594aa86e1256baa332d1f80e17eae4469b1bad5051645131047e5f43114451eb9891d509752331ba1618b888c2350ace604a31552b249bcb40147e65649598c5041f904926ad20217c5a41112c8040f6a0145d668a1f12dc0f13485a255511706a73b8cc1129acee45a751a40401450363318a08b7138b128c207ccaedd184c4048a5aaade1709b7237419d4c2351682b18ea45198b241045d48a335f748053ca7158147e5a969848a1682ea10f8c5368a3f2797c94821b8c605148394c310294e9d423f03f355128629505648f4b49e5f3315)
(br 143
(br 105
(br 83
(k 7 13 0x6f308ac0cef020595d1427a80cde07de4ea2bb9051b817ba6cde0645037aa6e753a80c722b4d9342c0b388acdc4bc21f9c18af50283b33059b48c05932b8dc2338aed043401829b5b23d1489c4107d761b6e8949e241a4485f2451b84a3f50b43e82de0f01)
(br 91
(k 7 15 0x4e1f5cacc7a45068dcee311146e31591dc1e62798dcda2d3391605930d0b4bf0606885a716894361fd305a29187e8b148560dc9cd6b31591a280706b91141a370500a5f67817104c46b3006cb4a92c2e0c05058c516244519e3d01b6d16246a02114620a1347a6118a3c2cb2453bc4827d8d89c0c03014f)
(k 8 21 0x7e1f86f360a4d9147f024da48ec7500f0386311a90602a28f66c4c033b5646a4d0dc1401892253d0c72b74cd76010a5764bc91132a1f98ec96bb8d234be7e4b5283ee39031bae416d3228455c8de94149a26c19b7120df7416bb1280899aa308d836a60106c3e0dafa2576531f98be531f9ea185fb0045ee711728cbb325764b07ac487abb0f92c7ede05b0d3c8914d1546418166c6e260d82625a30dc26a686278b87e49d521366a17b81fb067511a04030d27902e2c30232cc08a786310de6d1e21d406830090e041f79d034023f44925366a00604ea8920cb29366de0c5d237dd00127c89a7e0f9c48da01a3134023527818584a3f14c6c83bb9b09e0607c32791)))
(br 159
(k 8 19 0x6cda1148ac4ee1e8d4aa69851ed50e86623fc6c3aef08c0a81188f44e1e061f83a4695088681b0e8e4dee28a012d06d0b03f40b1fd8c981643450ec59e43306dba259e5b40680c12166d0fd2e0c8e11d720bc9034160a46a74971266267111c75040d87402260863f511238f21d009143cce20c0f13382c6d1a0f03a269633c9031f807d46636db3381e6430b308236a81e643d9138187e026f22c49d8ea3bf54820d1e8c40f7799f64724513818b95490d4baa450517)
(br 153
(k 7 17 0x824d9adaa5f1f8b4564587916c222d1eb33c87c3ce2614d0b06a076a96a6c35410302d221342c06c235573686a9b314ac0fc4dd2584c6cb4769b45837224f8dbbbc22952a82696dd1da0b542cdf060be25a1aab84c3102c7fa272b826831f9d87e67dd41010047a459882c77710b1270b3788c3f38345)
(k 8 19 0x1f3ca282cc24d09e64121ab48f5458346eda39482daa104b4c7e8b1e9dd5a2a9fdbac90d655be1e6f489543a5a3f1a613163b8d476821a498aa1ab7b6b14079d8cc7ea9371bc61356289c360c270284f060b4513105aa1aab9b41845a3fd549bd467adcd4419b3a95c9b3b2b184961f97c4e56028ac4ecf37497aa0f0be410307d66c4c8ba90b1047e658ec0626a9378300f132d218fd163716e07dc2cdaa51889c122667410fe4ae1a1d9e4dd1dab84c238669d1d8ff492261f1fa08081a7489c208fe6c726f2b00cdc270d83188f514440fd140a370f3c9045486cda350491cb5164d5c8dcf23c8dc2791292084e455c8345f0f93586cea9171171))))
(br 159
(br 103
(k 8 14 0x251fc5a1e3907e222831980a8989c72078844344716b64368a0fd07a0d0105b1aa7ef1ddb22f0b1ddbbbc546977986ef77118783faba85ee611e98c1e217ec6a333bcd2356d1ea38c2774191c8a222291c36723a91cb73b91c3ea30a75626a4a8cd7d1e3927035c82f538cc82690103c064b0d21e1693d991c0fab4c1f1046d3a72f3087e1b16c1ba85f11f07dc2a5f4120f541f12188858e28a138c44a1888b1437fbadc831988ccc2710f8862272fa081ed218b144e46450d05)
(br 95
(k 8 18 0x4e37db562c21304c3411979a4221575228961d6192b64c239199d827988ac5b2390686d04d20f01e2811c804bc19964e6827507833232c8e4bcd2a6062ccde455911a048e01349678a03eead5088591427119a4c21aa60a3f03c660517a3426088dab4134592f7c1517d38967f1fa2c8a4a1e972452c80d6a620b116220f17ac4463d3503c4451183ecc1502acd1b8a0fb1a5162f3984c30b148e230b0522a9c480d1cc961d8d0aa0b947e25078cc15036cb1285eaab0788565415332f5f)
(br 91
(br 113
(k 8 22 0x790d813cc2c06795300635751b0284f71d4b2dd17e86a5874451c4ef121a8040c1509114dab317dc2fd379172526830906a02458908fb6e8ff3924b03006ee8bd43f59541a74258bd724febe671308e358936586123fb742ff20c8e7f2289a857c4700818eece4e12c34060122c0896059157c62150183dc011433add0485496473105e2c32599c0f90d0500f519e040c74b4450a81f22d4188319c6d225a060d8de97120d3b0a607b815ba1d2d8b)
(br 109
(k 7 14 0xf323339dc349a456c82c02470891ab25b91bb6099188ab204a1d1b33804b51a1bec3a67468952c2d3399e48188d018d91c664183d276d8591c06266d99cb22501a352c474689e6131189)
(br 110
(k 6 9 0x3f0d26ab5b681224b2059300f1028cc7e1d0d0f8ae4068b2830b1884b642385c488e830545)
(k 8 16 0x7913cc3a0f53387e2078b6d121f91b6351f899c3aed0148dfc8512aec9d02999e44c3bad49e72a19f7526fe09859de55266733230cc3311c3f70527985fa2a64b8d4e0fe8081205478ea6147858136a1cc3f1338284c04308142c0501330f88756789c160580a0b5a8bd49a6f513f12055480a66021f18d03fb9cc0a01c91cd1205838d22655144488c4eef088180423cc8a06052a425ba1103e45892c81e607b816cc021600725122fd1b01eab354a044606ec5022322818e968020f4ee02661b0e9f817aa9894253f08a890fc80f55d99c4cf21f408b69c23f40f1338040c270b43e830505f7123981858ea2fd2dee433819140302365f2f))))
(k 8 17 0x43a5a3b03c576058347ebb0f802b50e96986090ed39a8030484a24ee2216950eab56203f2776493dc270eec26d0180f187434315d804065c82c6a9d028980209d9c2417d8281f9028d44ea6770e86d38062744e06018293ccc309a84741dcfe6261050d80c04b4013f044e61b1680f1008966730e4818962d893b2f9982fc4377411098d4fe1b0900a1a23c311401648183a450bf54d1250914360a5a3681f538bf6334ab69841a061684e24ec7e5f250a6a90902a24025f0f9e40fc43f2012144a1a2ec3fa2689169e69ce61520f11a89c021a1e898b4cc050080ca72ec77725f751b2f))))
(br 103
(br 171
(br 141
(k 7 16 0x156dc863d1c8b36984cf56ea1351d8e11d8fc83a62f819842c17deccaa47aa34163b570860ff19a7cd43f91c93e0f33a8c486cb2b1040c0f9041f6856590c660aa30104fd2fd186a063a49ea9f1db081b6ea11856e0ac60b4271a5187da8ea5f0f542a77145)
(k 8 19 0x5a004fc2707fd05d38fc5a0d13c18997c7a8a1f004164d1191d56911983c00c8d186e012682802060295c37fc198d6a12a291e3e5a3b11e6370dd8c9f02c4f068ab95a97c02263624aecce062c63d04a3fd23aec048a064903fabe12828984b030943085ae5bfe0a5f1f0b94782bf91c0fd01a6d375417ab84bb0d90d0a7ed52f91a47a8c2ac18071b5216418d837c23e6185f248bf48acf1181fb529d0f9840c1a4b832de34e6262f8896c370b386247992d3a4edb835c2368f99a094e614287f21692c363f5da850a5f0f2a8aa3b07fc57984f31f3f97fc133f9ea84be6624867425f2515))
(k 8 15 0x3091ea4702c8f5094c22a3523b88ae0e0203a280c0187c46e09cbd8a47453082d06135de62c19842c624711cdd8c8323755c91e359f47a6858c40e26a95d48a372948a8ec606c9617b8dcbdc40b41ce238a298c9dde105aa2d0738db85ee1f1b303e2d2dc4ea1228981eac6521acd2b709d66c6072b9169457f9848ce23182d2293fc26509848d5403d5c5de058de6460322878e20949fe317305a841e2a1f10d))
(br 105
(k 7 12 0xdc024485adc4a09404b49e2ab168c44a852597e54575c98c476e25a3cc212ea7530a997c4a0f0b2deb72748c232727983e20ed3229c471b71df4a168791958bb096dda74e5f0a4e60b41078954571474aa9332ed045a021a79)
(k 8 19 0x3898c349b753c8a10d03c402e33c83f1549c792658d81aa245f6270a790e63503df2c7e9c1b0099cbfe0903dc03535486f243f86c049a53a14792c3e5a3f0f00201ea1a314780c3e1e5a37612094e070f9721dedc12164d81ee095d83818e9b182602b90490e9c6e220bcd2609138c58a9511adc378b8c46078b79c62611992138790d0ade38c0fb23130e2120b2bb8c3e34e1aa11f849d389d4a89a0ee86cfee302223718683e2a6a100e672cb14161a3781cae62030100c7cb4cc2b80ae48a0095c312b87c4261a0f0550f884ca61a0108f0c2326849141e01f1089986c04a64da12d25))))))
(br 125
(br 113
(br 155
(k 7 14 0xa7104925b448060d448292d6ab3368343e2109b86d1b91d751202261b8c45d015a82fd05258177104cf246a70d1514e26216540878ab17b86ebe01b28060f628a8fc3e2a70d085136a570750f883c54031304e2404828135)
(br 139
(k 8 24 0x8620c8908d4024425b0f0dcba6a109d60c35ca10c920f0d1d44eb505a860d2c3e22b906571082446679f21d5b850a3d07e4e142c5821831e95d7c9d02aeba90401c196b4e0119d0e0473204740220aaa9d224306fb078156cde8b2e90c1e21a042090788695c36810153a1705c1a5978cee51e81c86b709682852f12c8c6a1e92c091aa0c343e27e24807a87c4e224885421e6a01f6dd532099c1f3a09243069d0921ee52ac1ea6b2a1789ea86ca0f4ea6a23228b65d0da843cae2f01572574b15)
(k 7 10 0xe61f1208d42092cb61f10f1ce160d4e0d03421cb27d2c3c4c7e07a441a20c0396914e899ccbc2e9a825254e0930b0c34ae16cba4b75039a82407c9b8054e1a1e0343c0d4a8b95c125e2a81)))
(br 90
(k 0 0 0x0)
(br 109
(br 155
(k 7 14 0x88128130c444d3a0a8b83482448921344888256a054ce221563e55114092c0d6a0d6d2506e0d5390a740845c47861bec23d4446e79234913023861f5a93eeda46190085e2556708d11834de23861f883ee491507f30122866243c4e8a8fc151733)
(br 143
(k 8 16 0x1046e03637119143c44720ff57a45632188a0f890b8f9422850a3e1bfc4b2d81f31f26e858c12db1a06c9864c74e6750a14360b17fa791e45e693508f9988a1908a55420906928311123b74a10d11d1432890f150b730896f58c1a81228469b22a0423c35b85f53c8041f704a0525121e2631a04320a83c2c1a0db641e9a1c91572118682d124d0ebdeb36311a6488e749a79153983f2ae1399d1a0bdedc034d078cd396cba1b0f89fe41309bc9c078101c642a3089a61098582a552e9881d8c1e81c543a5506ab80805f21f70397f4bac64d8c83c4645372f)
(k 8 15 0x1863edb9101f860122899862a0062502256981a3a912ef4e0107cdcbc30896ac374b05e820f12a9c34330799c445417b8341e4b05445262e831901f91f104832298c8339888fc8821830422795118cc1e3ece611361149824b90692b69b80406450684fb5b87e2421b80c9a22228dc672109a6e22ea0becc1823856101f8ca894f292093387899222584cea2307fb4dc0783d5da4309bc8e1133c90c1e5518c02370bcc960e08c4caace3607fa55851e82e092a8643c3e2321a283919c3fa460ca1a09782f701e250d22919340210cbd8a3204e9c6e61508058c07d9242e431115bd)))
(br 116
(br 99
(br 105
(k 7 11 0x788029504828b60fa83f5195e8957609ab5b0baec6a0f12824bb1283c64921a11934c64301f524a36dd2a090252a351290c3415122604d6c4abb0d4460596d5c5b3c8c84e74488d8957603e44c5cce02a2402450c8790a135d894ce0f4999)
(br 98
(k 6 10 0x132ce83fe175db188c0f8924c1f15d85c054c90c2f4a3aed33b0ccabba904e0571119bc3c340d03c462bd06a13761bcf2270fe1a243c8d17112a53a6702a25da1d13)
(k 8 18 0x481e2054ee19361d4c84d25123b81512493389212650250a1f3b934860ffada6d5c1902ad70c26388e89532825fc36990fa4a24d419c36851384e54cac66183ea220944b6c680788c814051380b1267248883fba4a540f532a25c601a6849cb1a9347dba19c46b53d797f00a1881c9a370241f34a02235c9141922b380b1249992a446b88444e05c303e4231d248681103ffb68fb1fdbae30faed3b4a791e4276d674489878126d10c4409329b422c3ab1bc620129a796e9bc14323aabdc8ac8a4336cc856450cad5fc2fc8147522a7ec57fbb43a991a84a544c430d25)))
(br 105
(br 139
(k 8 15 0xb50343d04d28193481028648cc608435d3418688c35763d1881ad485370581ab520d6a6e0b00c6aa53d10e041ea39848bdc1e826ec5d8744307af68247c4a0f13f56991b20e783d9d0b8825f13990c1a86864193187fa9f75bba432230d05adc140b1ebab643e3660156ae48223408c41940a6c6e235b8281f111babb82310bc832011b8d9043c3fdadc462046cf2410f090706cea0f88644f50598c41211b81f13d048751274c3416b503414c61923670dc173ad5839195299d063731b9814208c98c6f320971)
(k 7 16 0x4f32288a5703c43f2078685f9228dc4ce607c4414a9144a0f13384a3620c68e63325634821b03c42f710d2a252083c345c64812044e84c025f11fdc5c9c57910797103d43512013384142b649d14794a9060401cce730799c72c6e40802375cf0ee88a4a36426d5c83416354484e0a4d084620237131048a921e09d2b3a812199c1e333209))
(br 93
(k 7 13 0x5a87c46e010d8061bbabbe0ce20f1c514820fc413a6c6e750f89354b06ae0d89483861b8110f4ea080f4ea081ea02890cd3aae4885d8c1b9c6cf90fa843c4a434e95c0f545992747107c48e2e17e438869145c9522332080f501e2279a2542e3352a4e62e9d1cc9289130f87)
(k 8 21 0x1303c3984645023506f062319a044c1f7a99490cf3a45438118d22a18ce49498781a114498c02450cc334919d06493987806f40119934064500d6a7545834929d22866ce1f0e26b61fd422cc9fd0e3980c6e8f1291e179dc8883519a342ce6451bb844ab9096858c6c350c81f229d2344b532a71c99d4c60313a542c6e232b8c47a1bda8146a5ac3914831907fa22ad4f4033718a54daa1128887c422c3815060089fb02c985f2b5439068a4273014e64543b18b7034eb06b5bd0ce1c6a270f88428703e2e612a483722c19cc4e0a22262e41))))
(br 143
(k 6 10 0x15c33721961a24541f57368461a0843d6e492ba2888bc1f00a2a1f0f0bd438914340f0c854aa1607cc1f0b4d2f41)
(br 103
(k 7 12 0xbb06f0e248a91426050df0c42918701b862a1e229316c3742a29b40d0cc9c18571109b643204c0a3907451a8dc3712454264186e7e151784c1517b68787a08b28742a37229c45f561a1f1174c34da0c8e0f05b2827784ca1b76ab2f41)
(br 99
(k 7 14 0x228af0e190287f73303d47f74681e24d0c8754cba0bf44b53198f9b80f51de750d449a84c07864de616d86a24156a1f102d860f36a1d5a028ca093316cfe5d0f14cbc3504016243c0f17680c8786e187f703c4cb7a1aab81f88fee650f4911)
(k 8 15 0x18c0a450bd41ff42a04a66700a0d4e83d4c66719915240a92a90cad46a9d03d44a0d035088f49fa1a4d1ba04fc0841f10d086d4d4379d22b281a888c44e1a7526827c845b5c207c4d4dc0d1e9dd6e9d1ba289a243c4908a2b869b5565e59b2c187411864aa65370381141e26e5e4e9147ecbba4d15ef26085943b0e1e01d2a97994426e091149227da099964c223e27d40a4b16cfe85728cc4c7e115244a1187e209a0b4ae639a48987f33f0f04ce223028247a1953039b9140fc81c8a1a5e1243c07a1c126e17a0d147f07b8c344c870ea210487869ab287c440896276ec1c92330d229781e9d6541bd))))))))
(br 113
(br 139
(br 105
(br 157
(k 6 13 0x1d0f015385f9648fc04aeb506c190652a720bb80c2b89c3a0607308ea57779d05fb848399e830689c0cea0a0680a1200c3e9c8c1f86c04cacb43)
(br 101
(k 6 11 0x2aab83f241aa72444e5725c180615a9d72ae7101e29b059541e65839d06e09214f25d0125e48061b2fae92c066e0b8306e9c189d536094db90509ba75cabbb4450543)
(k 8 18 0x931f97c8ab901f958287c4ae215c8219f01eb5673173b8d4be364e8762d0a3f2ec1867075380d0a67a8f4ba3f0175208015a9ccae0b0541ea07ce8ab05878290d4cb622814050f8a0d7d262448302d5801dde50f2fafc32aa44f5550148a832bc8a4d046cb4231a95c0a7506a1e175c86f7036a8b56a0b834b32d0608c7a9d0f8a0d2c41a9c587ff12c1504675d0541f93290c424b0460507e43c2a651950c7e22590c2a3fb027a87c442153502a125ffa748c757227474150f218b69c0ffc1ea0b1bc426a9d83ed10a1f10387a022f923ba09413f0d)))
(br 99
(k 7 16 0x54487c446571bf444b07c40a07e29d2f8f4de048187c5da230d3a9a9a21b1497cce8502446d10dc02a72fab78142e8beaa1014d0750101fa9d258af30701869a85c01c05c68f2d2d92c160fc434060a1f100eb667258dc341452e30e92592a10dbc878030f8a9cae3500c6afe0ddc68aea2188617bb4514095707e1f12a9e4120a52188af6a032dbf)
(br 153
(k 7 14 0x8b03ec05c1afcfc0b5f6a916009fb554e5f3d004270f882d4e0921b012287c522a7e5114164d0422fabb90c2fa9a80a2c921e07f412551a80caf7e05a4c0605ce8da6a8b832d09a6a2f881e6674985ad4ee03834395d2c013884e013697d721fec2c07065721806832b826fc913c81e2650f29)
(br 141
(br 120
(k 5 8 0x6f74ba033572a14040f4066a314280c385a0383)
(br 102
(k 5 10 0x2db7cf2e32fdfb94527583728c4423d012586a160d)
(br 108
(k 8 17 0x58288c29a497c973ab31d46249593581c432116e422b38a38240471229ac8f6a232744616438253a5b8dad64905918680e00e98823103a2d1e27fb893459232582c143c1d03143213885ee4707d41227010581f50501ede0702c8c120bc41435840c20e2b1ea7c59e0d939740410f6b8c0a0bdcaa9d028e804c209628ac4fb8562f7359e83a0f2111f69ca210388d8aab5387f7429f12483a2be5fdc7161a6a38c1cce7f298f462270f4628a2996c360a35bf042de07982c0b07a2c4e4d3583)
(k 7 17 0x1744b07e24907a8ea4bd14e8785b2097434d4459d452ad208dd146b7e12407892656cc0f30181a376786cea6b060c4ff7e854536a0c1609755a974825b2d438c18242d2c238143c79059b60ca403d46e49729a825974524307e7b566a19538dfc921e309144275830d5f))))
(br 93
(k 8 15 0x428a48a4108b678c44e57048dd1746fccf1b824b32489c6eb94d0ec122b068dc0e0c0fc506e1811060f501fe618107dc93661b88b67a38dd14279c1927441b8680c9a83350f0ce0fc8e5011bcaae43c036549237913730b3c1f903f436df061bdf82d6789c370606ab47a07012b9aa1cbf1cb2607ec18d4cf5c93e8307dd968a1e3743e881f9248d50e2f70046e41432110a928103f176c1a943fa49e4961e6714827eac48b07023b60d028717bce8209743c0412b93571)
(k 7 16 0x825d24c19066ee51e89202aacd5ca3b50a4d5602230f219427f1d85ea0fa724c1d1d87a09682d831bea84fd3f057d11ba9efc2fc8786edb6ab09343f87b94bfe012682d4e008be2da06d58e5038093406c20ba0a1ee25ad51f96218b2d14da031ea9c6f7e05d7c2fcaa6c4e17b9aa2e051bc88a5950b83c0b270642ce29))))))
(br 155
(br 112
(k 7 16 0x13c862a5f1fb448281168472b00ad5c68f11cc6231a91c3a0fb995c68a231a9b8e345008d6b44c060d58a434482404628f0b8d407cd37968f037f150a62a0f2485ea00ab51eb57f45916ba263f3d14c9217e6052485e68b5b0db8c54e364a2ce549650fe47cb64ab4b6be3f750e59f2b208c447158f4728adfcc4051e324c615728ecc47b6a5a1f120426411ba9da23fc3)
(br 91
(k 8 14 0x3f140ad41a6500a1221409940920b2cf2810302403152486d3885154f8856a355b9b49ba24481aa12e8a8329ac493c4c040b8856665711a9bab4b50a412e812473a9e88217f989fcc26752393e2d2e958dd2b56bf974b4c416e7cba492d3d01258be4b188b67a410308d5a7f05c42e20312dc90eac84db4376a4f9beba4b0e9b862b3378ce3b19554ba8501f61f90d45441168547e2562dd1e2b0184854711687b56b71c62c2a03357f08492248a9e474343e20093418bc934d54ad106e0ab5589e44b0b868a87f9024062b238148cfe262680f709ab4ed470480a9c0a5f4fc3)
(k 7 13 0xea8b05e64b0d8844e7e1f153b0c8909f874e1342d4f824f45b16855b46e024f5f029943745aac4ce2284b6be159f8b83aa4b88a868ea0f50bd54ee692d52f9942f55b1882536061f10e2024b018c4049188406710d1ba089b40da82e9e80a6c12b11888c3e221d135)))
(br 151
(br 161
(k 5 10 0x36d66c52389cdc5a751c66e5f5a8b5941621b6f130b9b9d44ec618404ea4b4f)
(br 91
(k 8 21 0x2e88c49210382ff91896ca07b9a91614cb6794715338dc29e9afcf25b0dcf8751615658312d0f44dbe735d0a4dd1c3e22e8741d0fb87fb0ee99088d142485adf5d1751c0ff0567ab21f133819cb4e6ba1f10e85fa42021841c0f75291413c59e56e3082264f9683823ce75165d65854c4ea8a149b92c3e233b2c6a4b0bf485720a027b607b874f2a710984d4310488c428a067534f83e61b1330cb574042fd19442792c8c567729e0053c120581)
(k 7 14 0x851c4e213787c4c6c32d808dd721fe2d425f1e83d1581c3602b10bf4b7940ab18f4ad3a83e59753e7a1f10d6276d03b193c42021399409009853c271510da83d2da795ee44f81352284600a785c4217ee5a650eb2cbe671145b04ba8a61880ad4b4522a3193c271588f14707d8d40fa8d4244c2e1f1029156f2cac4463081cf23284cd66e27631665d014fc3bf)))
(br 159
(br 141
(k 8 15 0x2240341f7730d96c0c1689350280d05b15b613508360584ce20f55f9d5ccd40198efcec54379e8cf3d030de1f727d9bc46d6b7098682c1b034161b6b098aa2c0fb84cec3787f4378d4f46f0d37cc36b36b07e4351e4548e261203cc8e0a2b4add303ff228f10eb5a832f1d40a4b6f0186b03059a938784e02a7e152daf9a89e21a1b6cad41fa01015353186915740c6dcb66a06f78c24e0609c1e73b30517)
(k 8 14 0x61dbba041a01bbc5d17204fe731fc4c3cc51502d1c04228548e16c482d3513a942a7703028781a06818baa69c05cbc5486e503a1adf0d8de064704b5806478111c1226136dc1277052d1847a310c4b6fc06c54caa65d2a8b56c3c1700c2fd2582c5f0bf4137f0e868782f7e82238270a0580cc218412711385ba80b6b09ee0b529d49d161749d1626358b40c343e0ccf1d454464d0540689cb5021e835f828284349c0a810f09a7c3))
(k 8 18 0x3c4c5b068fcbe41259781383069054e2a83cbc4786148830841e2260263b314db9cc96371140b131b826ea292e92c9c4596c96077514aa89a71119165b3388ce3961899d74524b0f0cb5f098de6210181ce23735274965e384bc261ea70d0f88090f895c52370c66f3886b0d126a449bc0c4048a5b2d259c65b38d2a2e819a824343e20b4265d1e40c0447861e1ba9c5a1492d2a1f101a1e00b9a6c166a548b62d01c30679a28c4e24d118792c24ae2fa2c960d172f18c6e0713c48a090128a6311ba81887c47e028f0184cb6fc557281)))))
(br 109
(br 139
(br 112
(k 8 16 0x5aab46508a285c2eb8c4c2e6e109bc8922a0c9244b78840f921888671e4bd0e9513cd162665199322a6e1e1068a2613dcb23f04de46663151e41b132e9b948266b0c22513328b58c5b6585ea133c88a0c36198a44741899dd0e3d1190c3206148cb4704844cb458245f32fea0eac2565976b51412a87cb13328630ca0cc22615b3d589ee3607872362979199b87c44c8790c08a2c420e310f24e2b4fe84446e31897fc3907c50e23188447b960c88dc63d8f0308a6c46dd0fcc12ad07438f4636a1e4322bc60c86875a8db8cdc4c663bc64753188c220608c1cb243b90a48613b515a7)
(br 116
(br 161
(k 7 15 0x2d4c97a4c6f168a624068b5260f514c89c6cf4ca242f916a8411284121607e80f8b6b74f25b035a8046707b74f209509bef8340be42d7201068dca1112922c1f9b42832270f88444d3704ba8981303468a522130be4d6164709dd56a0be4d62f3709c358c751b93413338187c43384ce4032d04c342d4985a36ea4204c3e2d51117)
(br 105
(k 7 15 0x784c6e422dc4c72751b9ac25323b8ce073a9084a2a277281fb4ea2d339186a6c339181c0245a361d4699c4c8606078820e21018100b23ed13f6d4068183dd9073a91a078a047213b7048dc46320640769f097f42a2345c276e3763)
(k 8 15 0x1103e62109808d5951c89ea0a8b8b765a143fa26c60906a0417ec5c92434c8a41a8126c1fd06a4d0e0f881f1038458aea07c4a44cb22710844214701004b2114ddaae4230a84c22790d0222627ec0ca96a0d090a5022d43e22e318340218ef91252264926426b903c42307c92456dc943b4928721130dc2607f49246214385d9c3100a1e24320468789248981f36e06846998904d240d099e59c322a1e08864199918c320d0459c1f105968738d0db8c0f11502f70698c54320f88322e528133)))
(k 8 16 0x110823f5108082502b9026810445c861f13b87d0a33c088e211cab51c0ff2487ea392eef89b680ae48a4a064c6375ca08ba1b10e1443410f8086e09b1a24560990c043e25e17ea1521a1426113b8ef024701004dc06b90031a82c2408df6c8bd560f8aa83d4268dc4b66059688a0cf78897302039518c22650c66f8903fde232b32338420323a585f92d22a645f9888b85a45179050a2e85a0632c3f51f24ab4baa1429b8448ab9df1383)))
(br 143
(br 112
(k 7 13 0x1b4f659125e248985e27981f22a02b90bc2a6e13c542d97995c61319a4a4cc62f151c81c8657098ca008990d260087a0d1404abdcc4d38f26d5586c1ba4975261b13648245c89c48250d90e2479551529)
(br 124
(k 6 11 0x1360707d24ba0f2a9bcde0c570d650988a487c560d4084cde25230cd1a2509822470c84d758c01faca2d0988d543e5d4f03e4d0c7a64db111a3d36165789)
(br 116
(br 153
(k 7 14 0x1726308926132481e22a0861b33a781cc62a5896c4c01256d1248510e340f11533033ab81ddcde2315099789c12db08934ce43178585e04a94222a0b4c50404060709c473105a287846030886983ea2b270b1284446030f83)
(k 8 17 0x37928dc03e53c329b33004563d03f53607268a46e0f9a50f056dc725703c530604c07fb6928408096e74ce07885ccc11830464e5e0460c5e1e01f21e2f044320f0641e15339e4bc6c04433062f1b2d02ff2b039341186906c526804afa40d15fe0d47f84fd729598c02da1bc729b3187ccc4945ba0c0f16501ff4ebc9bc9e67150785c09404f33a152f33c903066ca132181e26726c4461b284c1bc184c1a851297878120481f24a16e145a1f0023f503e40f51b1297813110f1549))
(k 7 12 0x184564f4089502da610c8f85b6d15a050426888e361411047ee4045b412898d15858dc8a10aaa82812f1026f35e182502dac50c818364d9b5746d08818821b1495824dc33c449e1f62818242c038983))))
(br 141
(br 155
(k 7 14 0x2d0440675130a82e890a80c46564b44b558a471380c2a02b545b6812130d15e60ac8e022224ba86442232ac341f370f0546527454421b8044ccb434905ff21a747a3110c851403121705c6713a241e4908a544c67449241f90d81f22a24a181833ad4372a3f4589aedf8124706a6c3f9834722703034226e4b33)
(k 8 15 0xf86c9643308cc1e6484c865a807557e335d0273eaa05ef6e00626fcaa11128347a33259543e069f0b41a255d171977e8b32c1b3706895741312b5516aa863216afc9665458ea2d5f8a844720e837923307a11068ce9c962a430781817878e5bc160903ea1704ea85516aa09cde338891c1202632281ff078192c0483ec66630d5d00f36a9353e8301229aa83308590661032cce497129e49))
(k 8 15 0x6a844960d4eb6493bf05ee5f4ed5119849606378bc9613890bd7eaa0a482375510452ba8600a7c1a09fada2b0693a06b68024e8c5141a1913a72522402191b9546501202270cc48dc434e1e032014d8ad3998110300b84420a87dfc38119540cba32291710f125d0181e0206f9118972a7d163e0b62a136d408bc8e82468222d150bd1ae513234261e8101e4e13c083ec0b0782f03229942a5a0103d5a6f1091c22263989a74f))))
(br 171
(k 0 0 0x0)
(br 139
(br 120
(br 141
(k 6 13 0xb363028247a0741f34d984d67a320365a1fe1328ab0f8c8acf496090b05c2623218f40a4b031743e0e8e62e355990ce40a2186cba5a3d1893ec0ff5289d6e190499d66051301)
(br 161
(k 7 16 0x599947ff709748a1faa6c350c81b12cd9c4320613f514ae850e9b4c2d913c992ce646b285cc8ca5d2d00a06b90cc080fa24ba65935d90664412d550e54dc68f925762d329041b4b171045302c120307a8165a0582517b4ce1094a9a274d98412810513)
(k 8 17 0x1946a771e8628a0d8d465360940812850a85caa0e432b816e46218856128a6d3188a22a9b84566e8203da53b838d4d6ef1342c2d03048123533a6c466e320d41637993b8245a2b18828da0b1a813a5b770ab46ec66484e266d2dc24866b15c1372ad81a707cba09214165b0f86c1906e1fbd3bb9ac9da573049c8490d90d9c125b209683a67048413cd3a14ceb302974874a5319c7ea2607e6771e9941c2b679b44e06219080ab7098101)))
(br 112
(br 161
(k 6 10 0xae9b3a902cb0b9d5b427b138885d4ae3a818ea0fa84a2ad47519d74ca249d44e0971024842704a280cdc89b9)
(k 8 18 0x30295cc94c87442d94d9b40e3504d3232b50ba319904d3a790d8e8aca4dc8d0fc4f22b1880b721ada88a0615c0b7218a280c24da63023192b98ec51e31019ba087a1d5d90cd68f078d643208f5b43d09449022ba6c867a3238ab6c4b6cb2de6cea049190c7703ef36292088c14274e90c12390bab838095709989b6e4c61de6d76e51e88c39352b98ed401fa7a394d88c063221319bd38c23aa6cc2ad359e88c0bb29742ac6711580990cf4ea326d1c8723763028ac0c5a1b882072b94c7a03569d46e7104c24ac0a90dd45ad6235dcae63358ea28a70867a091184c5a0e326d188e4568723a539b94cc226290c4b58c2d0b4f46eaf6a1f1))
(br 116
(br 181
(k 7 13 0x373b80399c36043246893981a6a2908d0271168a414710c99c2d894d9cd1a3b93ccaf37783c3436570c9181a6a2a51a851388c34e20a2a0282f71a81f10573107629b0283e2b5b706ade4d1e8e4ce32058d30d4282c6eead9028d4324607c415298913)
(br 192
(k 7 16 0x7577dc8dc530e46a5703c7a6c8f4fa68eb724c935926484e946b0f4d8181e1983a13150bdc0fd5981c3ee673719359b8b40e390c40e0b5713884da23698726a0dc6442350f0d02f90686b388c9255bde31151c407568c8d4dc6f1a8ceb6755701116326b1689cda359dc2689068c477230b05c32b74488d5c0237b51366d23fc0c4275009dcae2381)
(br 203
(k 8 17 0x14d96236e81ea0b168cd0abb9d12607c9de64066749416535daa4a5562d151120fe8bf607c81eb320fc8b452810f03aab754c8b40288c3332295aa045a1e01f33229168a8d807e43c421a03d59e728913a391959a24a42ffc083c40f17dc82930ffe710381e20f4487e4578107c49d498cc1f12d49365068100f17526a7516791980f164aad02532631074cf1ca045a639d29a086a050e8a8816d0cae44d58858c56a028d41e6cb5029351263230645b0c94c3512b50f889806c5dd5121f91de644987cb6419d0d9482fbc989a0441084c607a8345c2689e18d)
(br 214
(k 7 20 0xbdc412127cac1f16988315716aec1c892484d6c3ebb18ba41e234d90467320388d12722d1c42ff1689c464d89d626b11b681d770219031760eef3581a81d366415025736a0ee404d4a77071900a0caf6a138546a0f8864478c8c456351ca044eb12955c1c6b7795c8435230d)
(br 60
(k 7 16 0x773595ceecf1aa6c9b75834489cac62106b4408d45ad69d2255c26412b01e710e81e2d65731010d4011a83da845a682ad46a572d60ee408ce5633aef03e20f5338019d5994a0a0190446ee2cf4caeea0e078ccb43426cc89a720d15c320d5a87dc4c839a9d4467137)
(k 8 22 0x3472d35982d9eb5008c4ea6d1a8190083934075767b78f2671d435020b4d814ae421092429b30c9ac0a356301c39031a60e033692416350d0d4b56a1f136624cb10b3a17cb2c4c0fed01ea920b87c263a40dbb3271012b88d022d5a8da2c6706a772b8393443321a95c8cab17850d4af121fd14a261f2992423448643cae03c59c1f107c811f686a245a1703fa263a0ccb40f109aac1a9b2b83e20d84cce3210842ce57815aa250c57388af020529064131c6642e388c8785a0f4c9c5dcae0dc156a810e864aece0687c4029bcef32526cc493d51a3fd))))))
(k 7 24 0x11ce8ff207a9dc0a572740a531287f65f55ab3985f2378974961fa85c86917299c523301fd0e879cc6e878f44f75f2e92c11fa059d0e87c4626604a1f19d07815da5729c90025b12b383c3e4d4905314d8c3512450f880e896c8f48a024d13))))
(br 103
(br 116
(k 8 18 0x1344a9d1ab14ae2f058ea2d05a4e4d1ab643c729e01f2673268a8a44a67178b46426cd5b226650a99c628f456fc662f0624e3506878a4e20fb0423fb71a35b6131092db82b0f888efc11b4c2c022b22978dc6310b4cd415388ae02629c51f4a3719e84340f33adc0f3384e0f0d13645190843c82265f66079487c1b0f845c947a2da24d252d0500402c4ce62d91026c34a97a6d7e2ab30506d0d00934064a5704cd57e338749)
(k 7 21 0xc95c0a8a491798cea0d0586a214d81da2571ac64c61846a0717a98c345fe331bcdb20a0b0f924028acbe2131868c53a91658cc3eba159387c50a4d008dc0a8bcaa0153cae2167010ba151f80ad43d2ea795c7f191fc143e2064ba72154116abe01249740ba22480cea5a29bf))
(k 8 16 0x2448e9541c2937bf268361309474d62dd502ee4378b1985a8b1b8461a4b6d9dd2a0692d161e08e9cf216554d5f8dc1e2b068070c33924e20f6186a6d7ed5258486e630047a1fd8dc3ab929118b457b80907898ddc2f7619360f09ce8169b0491e0312ba84e1a2d0515fe2d059ae24474e4b00bc94a9840bb91b87412522da58b75464540e465022d0aea9921c80ae6fd16448464493c9a740aa9004d6711ee188a0b4ce3110b3cef6259359140c450500c2605890fa74f))))))))))

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x20440500000000000000000000000000000000, 0x58000a00000000000000000000000000000000) :=
  (br 119
sh_0_r
(br 123
sh_0_br
sh_0_bb))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, true), (138, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x20440500000000000000000000000000000000, 0x58000a00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1.result
