import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-!
Extend the coloring by blue at 217. The certificate branches on unassigned cells,
then checks the leaves in parallel by forcing colors in nearly monochromatic
progressions. A blue progression ending at 217 gives the requested witness.
The certificate is specific to the indicated case of W(3,15) (Ahmed, Kullmann, Snevily).
The bitmask checker is due to Michael Siebert. The blue endpoint lemma and checker
are reused from the following merged proof.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H4.lean (via LTS Wiki)
namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_or]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_and]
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right K hle2
  omega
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject2 (N g r0 r1 r2 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let clashes := Nat.land (Nat.land s2.1 s2.2) M2
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    Nat.beq (Nat.land (diffuse 9 clashes) active2) active2
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject2_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 height code : Nat}
    {s : Nat × Nat} (hchk : reject2 N g r0 r1 r2 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject2 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s2.1 s2.2) (tiles (g + 2) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have heq : Nat.land (diffuse 9 clashes) active2 = active2 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j2) := by
    have := ha2
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j2)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 2) (low_lt_512 hN) hj2g hxpow).mp hxm)
  have hct : c x = true := fr2' x hxN hxr
  have hcf : c x = false := fb2' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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

lemma chk (g r0 r1 r2 h c : Nat) {s : Nat × Nat}
    (hk : reject2 218 g r0 r1 r2 h c s = true) : ClosedState 218 s :=
  reject2_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject2 218 g 3 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject2_sound (by decide) hk


lemma via {s : Nat × Nat} (r b : Nat) (h : ClosedState 218 (r, b))
    (e : s = (r, b) := by decide +kernel) : ClosedState 218 s := by
  rw [e]
  exact h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part0 : ClosedState 218 (0x800602001800000000000000000000000000, 0x2000000000000000000000001ffe000000000000000000000000000) :=
(br 92
(br 144
(k 7 11 0x13e9513e972242c68f150d357d2916f37b692742c61a1645adc8342a4aa5116618c3134538b74d53761d558229cc34654a92a7445a4a9b88b495062dda63448b24b0b2b2a287ba3a832b4baf4286829289f5a9a2cd)
(br 140
(k 8 15 0x2dc9f57c9728e7eca485a3737302a4abaa28d115d50bf6525766ea52824e94951d4f95a6a9e85aa7a57d4151e567d50eba1f4bd3f4a0a6b752c258a829da285ea764e5ce36cf143aa91da094f5067a55452cf5a2256b714a4096f3d4dd4750eba9ab04576bea1a8ea286196a57da345938d151d43948a38b18ea1468bf468947aeb067a27cb530c4ba9c575833d0c329ec2bd9ada4102c1af94f2f682038d0d3e5a98653a344ba82bd9a8a7d24a4963475145ecd6571514f2af1d4d54728e5d69f459599723)
(br 160
(k 7 12 0x2253ecd2f467a7e334bd33d3f0b15194e41dac5194f472ac9c4e8c145841a74a2a2d662d49522cc127422d7a4ecd53e1f492916bd2752f0b0ee4e935438ff1f4b08d64ea2d2e10a8b5385d22a4b88b60bfd3e8d0c324ab14b94ed31124587316c44a2d3e30c399169f29d1a22c4fd169f5e8d34fd3ab7)
(k 8 15 0x1350d37ecac468bb3d27b252469a88d334a3bf4669fb351ee9fc76566249fc949fbf67aa114553dfa1fb3f5163a2c6a7da5892d29fbf67b711022cc9f1464bb0c4fcc54d50b92a052a284ea2253d5a82056a92a7c92add9a26a5ba2cc31024fad4a708b6194ea146d84859a69e8a52dd864f54e1a73d474cd92ac43f67e474b11a64ba473f9288b12e53b4c4b98646bf446ade7ad11fa4acc1528a55b8ac92f2b4f955147aed8425d23b5cf44b9a72b5385b89750bf433c97469614e9c45867e9b8d3234b74767ac161862a84a3a86c11599a9a6a1d844f94211a62dac30da662d75833d5a9534dc62a6a6996e91cfc9fa373d9288d16a45a949528c295a693a5da329))))
(br 141
(br 155
(k 7 10 0xc32cc9ac84a3957a6c6490a922af4d26aac94ac19e8c130d3551e3379151a69620a5aba8b4d8c8b156642d12b69f9514f4bb89fadaceb256e9b250d12656a2d49d4fd5b6197a255274f5661a24ae044aa7eaadb49ed658341)
(br 65
(k 7 11 0xa3aa616da9c656b3528e2daacb06a73d1355253d4c89eb048cad4b15193d216b559858aa73d1825e91b3553dac314c12f427d8b4917b519ed3c448895b89d46427d1a4ea85826689d22b195e8c12f52b4113d5294d5b4f5506b65a5515069e2a656e6a9f53ca98b5adca5495067f25)
(k 8 14 0xb5a4a1a359526533f149ad95b9fcd45a9466796658d1c4a8b12ce4a28f194d45aa3458966cda4d041328d3149e9423151664a9d820c5388c54d4c953a2cac9924f53262a8c2553264a6d6a095a0a7c60916a75e8a322d6e2b73f27ed153d412ddcc1de4a8c8a6844a9450ad66ac32ce922ce8e09f26e924a89d2354ec3132c129a4eacc4f966cd23292af682464a9b454f16b54d4e5acd4bcac6b5959a78a7a9cf45b8f6598bd17eda346b62cd2b41b99bc9ea4a3391234468d2471255250da4fca5929fd6a1c499494675893d2a2908fa4a936a52924fd3d3e8714d9214aad4526329ed3c5897a4ad04588b59f89526d4b254f8a52c44fb144d547398d6c1141ad97cada9f255391511a4ca4aa50a525a24399129f099275865893e2d4a531a9d6ed3)))
(br 155
(br 133
(k 7 13 0x1254a5412a71952416a5896e61d363227e82f524a68a92a0929506e6a9d646097a2656e619255993e24a68ac4bda99412c4c316e61a836d46d44a695d9aa522de8226a94b0ca4ad6da54eb3571865a9553d4d19485bbd4534c14d966d1a095957d5392c9c8c94d4668345)
(br 173
(k 7 14 0x61bd4c1a9943a39a3212da339825b6aa58da32918a6196a2c75d688b1d85592c6acd466a2d4a390e1c2f4cd68de430cc17a85a904991865a9625ea55a34117a5b6ba504b130d535b6a29fac72515f5a935505824fc4fa8c8d618a330c546b2b1a6c6496a4fc52a8d86f5929ac4d95d4a58a2baa8d4e4acb)
(k 8 14 0x34419a4ea456f4113eb194157d4d0ce64d4d63c9833d7521bbb04a4ac63dc9f62a94619829717a5b9821bcb73994d50d3e7b9795049717a4c9824493d4f9ef732522de8343a885897a5e541345835350e4e27c73162345255ea5ec6f92e6a6a922bb3d4644a6b2d10ff2f5a35f496a252551b1979a2c8c4b98a49d5d5a9620ffaec6549232a8ddd4a4656d2329ea94bbd65823148d2ba92a94b17c8b699b412db5d12a2d54144d24c54945364e5768b19a1860cf48c8c19ea7446ab38714a6698a3f4b72c67a186a58c93d464629635351eda7fd74574c54f58259ad42c5f2599595467b25b19514d53d2aea7252236325767ab52bea8c9646cb)))
(br 127
(k 8 14 0x2936b0f569868b06a2b6d6c3d45ab46b74518216297699fab59974716a53860c753623ac10d160d468232ed7430b72d5a3230bd4ba4614ec518ab5141ababeb72f6f6142a4a945094ec1151132c12749b53b14b72f4b5ad8a514ac32dc22d4a5bd2429d4a618a55b88d16f6f283435ac641fc8d2754e5a87f23252a7586c565cd450551a69694ba2a544a8d3e462dca6a2aa114d61d4433d155a9155bd048aac45a951a7c8d96149428a17e9324b9294a96ac32f4b70b72c6be91b2ed73d1629e85e98a58d1c65d0e3214e6892acf30c2552eb10cb29e3246b04518d129d82b7a083454ac32dc29c9b294976892ab1a495d3445bd04b0a6a5ce9aa7a8f19286a7d268a2dc19ecbba99a2de9a534cda4d7c8cd1e432b)
(br 162
(k 8 14 0x5653f4a49a8a558a34fd16a48d622c65254d4f30ea33d11d5b94a6497a5889d294528cb4eacc90af45bac6ba5753532c7e922a53242954eb12c24d52b4594ebda7814663409f43e864e469a4ec843e8d32756eb15a89595d949f5862db474d467a2abda0c64948cf90959a094f504458df0b28285ad44fb349921694b256616a4ea435d27e4593222d3f5a93b415b85bd042dd3e4e92e4d8974aad4992a2a75894d4f529324b1242389624aa7586f512e2dd4a2554f4a6462f4a52cc5996a5892aa3c8ef60a569adc5b97a52a2c5a96261a549493fac8cf2c4b73353f53e47499585e96a5296ed33f53f48c5899a5ba465aca6b6d1)
(br 148
(k 8 15 0x8d334ae99ac514ead99af514a62ab27a99b250c51a64ba748d242a5618b0adac54658226d250a1b6c656b530b5669fa29459b36a24847c86f678f734e3a33d23acd5e574912e85ab69588ca5c3dccb53d46d624e2dcb3304c5296a31d16e59b35a23dccb3443459ab12dcc592d0c66ada7a96d959232c6919f434e92b6d6c4b98269cac95aa759ae8cd5752b6895d1ccaead4aecac525194bb2ed74718234ec6ac83ed8d595ae8e958cb12f6b938c11a2f919695d744b9ee345836babcf433d6a28c97588a1344956095149d665d4b31a634ccbbaac459a6428495b6b068e2345d53268b349d1964593acf2cc2d49d509a2c134d6f411ee50d6a5b8fd2dc5bad5062d4b34b8b5aae5d543acd24ae9864b9a6505ea2d58a27c4ad06936d958b6d04c334468a564d53ab505b9367daea821ac9b928f52a2b0a83254ea7eb73f)
(br 78
(br 160
(k 7 11 0xc32dc509065651d65cf4116a732cb78ec6456d530d645dac4d9e54ef51f2ad8bd2d6a72515b92cfc7a841be67a484f99297a32c61922a14951914e59986f59a8b12d4bd29d5b0fa45b2c33cc12f6aa9fd868e7b2b229b6fc0860dbeba0c134edf5d7a95356d5917aa9dae4a3d6c233cc118250b0cbdaa8aead6c324abd3ca7e95)
(k 8 13 0x50e04c50f5ae845ade7e7ed851d0acb04912c5865bc3f6c357538aba9e9e29d6f14f61aecf4c08fd2bb3d153adcfec32527e0bd295367ad4d3f928a73349fab656ccb24648a9ec2c52aa56dfa9f94d56d3f53ede2953fa9c9430471619610e37d5389fadc50b0e4af59a839a9d2553d2312353d4e92ded6b24ea7a3a102c1a995f16353c296b2bf25a6a46cb9ed4426d4e5ad6a53453dbe56544b5c9c61d8cb7971a6a474f2c62d6c1b7a475d9e8b0a474f060a9597639ac645569a2d4f55be4a14dacb0c5bd5baab0252c94295825b95361bd5199a8a9b2d35a388cd1caed365721))
(k 7 9 0x2d52ecb18fa69f29b11a32d6a51d625ed043d6422c4bd17a97a88bda0c94265f2528a312a2658aa7608a7c94c54656a4649b29d7b3509b7a89f26ec61eac111665d444bd8d9e344a329c2654ec50d1a8ac5f25ad411825ad8b51a6cf45a862a7c9b25e4a0e241a5ed73f))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part1 : ClosedState 218 (0x4000602001800000000000000000000000000, 0x2000000000000000000800001ffe000000000000000000000000000) :=
(br 159
(br 141
(k 8 13 0x5556d4dc4deca91dfc529a62945897b233f8cd324b9246b12a6bb8fea55192b14ad3619655be5c6987f45899324b12569ba467f1a248d6257518b3b4d3707f5897b2316a59e46a54d96713a275164a54b2b26d6e52452a6a1f5a7512a224751b2a833705b26d6e4a54b2b4fe0c6990e458b13f94a325350d15a8fe43a954624e1fd02649419a95c9a89ecdcfe87598c52a2b09eb352a63f69253cf5a8a953e27c4fa2c458be4facc58652a09a64d5515066e7f5bdbc9b9a64d50e162a89a2a55193526a6d2725aa9536345412835126c61a83355996d545532a28128284cd53e30e27da6a8a836d1a29caa234ed71d5bd6c3f535ada9e294c93f42d67b3523abbada344b3adade9653e46cf)
(br 145
(k 6 12 0x3143e4b326d6e2f5a662d953d0bda794fb5d449e96a4e99a13a931a2a4e5d8a13eb52dda65a55d5866aa8ca48e93e5ea7627ccf9589d244a312695add8a2dda64f66ab929e4f6bf37)
(br 136
(k 7 13 0x56d6b17a5ad5b4ed6b5f18a5e9465b8bd314b7ad8a3b5a0c1f56ad31865e962971062d4b1a95a61a2b52f52e22c5aa8c5ea6c5ea5d035316a3e9352dcd33167a26c9aced9b292a2b08c5306a0cd543b18bacd551a795553c1f56a668bdb7c9e5737106a19a6af8a327695a7d9a2c4a51a6972b69f5e8b73156353e7ab9)
(k 8 13 0xb32f45997a9329ec926e4f65264d0c4f87b5a9726194f5a4bda8cd42e53e61aa22f52664b144c93a27686274bd1068b4f88b20ccf5aadc5466a6296e09d49adecea7929a1867926b72525c8f95bd0c59972a9d3d176b252a989fa18933258a1869d334bd9ad6c4f96a2a2c9a9a6a3dc5ea7cb5afa6c2d5722044faf4b527a5096ab7326c23245cd553d5766e2d45756e5a992c519a619925a96e2d53762db54394cac3167a0a5a7b16a22dc812f6825b462d245b98b5d28669ac4b28d32dca4d0d6ad12cead8fda4d04bface27d41346b634c62b46d751949494e452a52d116f415c89f26d7d2d29c95ba8a94a7a8628c97addaea71d))))
(br 155
(br 145
(k 6 10 0x135544a8ddc9da377f2b24f53b27acbb193d9c89f1624fd6ccba8d7c604d18ca7aad86732c9ad6ec68d86297a9f1665e85197b775893f5b46c9eb2ea34f)
(br 75
(k 7 12 0x2c4f930c7ba6c5293a26d7a5d5632049d5a8c924d661f4b313a9b61859b0d962747c936bd2b6b50fe546b64995185accde424aeaa34d272a8d6d1f5f1ee4653da587f3d6b657e56162c709dadae4d654cadae6162e516274a52e5969f)
(br 124
(k 7 13 0x5fc58d4c2756e574af93eb32deb257e8213f8362e9ea9c9c458f7bf93e16759a7aa74b14354ebeb2aef3929a9a84cb14bd2c6a63d4d1a19531a2a7aa70b17a62959a7cae4e2b29ad6c5b93d58b2ec60c5276c2315a2b7252b12a6bda5c2464936528b72c4ad95b4da96ba4d495c9cada96c714ac91434d696b74e95b2bb270f756cde4f91e4ea6caf94193cad7b21)
(k 8 14 0x4d543909593d4d1a8dbc30eb2aa93d9c8f5a8d7cb1aa288d3c9ca1656ea2b79194448894751a78a1a324dc85110fa4d8c52f5061975350d453f772f216261bde2230c284916195f6391926d8a9f119b7abecba8d346889ad44a8d049da3268d364e12a5d16e52962839e8870b56496257519274e55128685997191925296288a4f2b27695ab73d1925a8c9295869b0a326d62489425296ad1052932cba8951a6951ad9bebe2f4a524d1b26b091866499357e568d95fb1c9c68962508b129506afcf44a942325622c54aa324e14a40d6ea3111a2889514651161911a084cd454d1a22749561a9b27859be9e2e45c9c44092a5cd0484ac5112224897a2f4e25096550d5d58ca1d7c5754b41abea1ddd73190b5444e2197274f5422d572530de3f8b5244ae40a6d3eb3))))
(br 147
(br 103
(k 7 10 0x58cb729f35163a7ce45aa7253ebe4bb2c50962859411064bc2d3a24c85a128309da0a7a975cdac1625ea5e161725a93e8309d5c96a8ca5d97532a21024fae52e3dd0c2e5434b96f27b09afcac2ccdf1b)
(k 8 14 0x9f13bb093550ea653e3664ad43f8d34794ec3276a193b4ac47b35261068f31e2264ac468a1650ea2545024f44fa6a9ca7ad35458e2c4d12b29ad463627ad15c8a8c652129e9d8d3a1d4c53c95a7da654535afb1ca8c6e9aa5276a1823d62c721753216b9af84ab1c359434a96a52ae53e2c44db0c27aa0a56c33256a4ac8f58d7c6198e9fa6a5c2831ba788d9b49aa72266825755958d4f4e9bf0e50d2e505512834d09f95dbc1eec6a892b42cbe53d2b3fb1c4ec9d2df633dd3eb9afacc53d3daca42216b72f68257d7b58d3b0a16196e5893d4ad3b4ed354111e69ab2a0a6b4fb08d14f43d4d19dd354153d8e1a258c2ca797a5894e51dbea6f9))
(br 167
(k 8 16 0xa08c9a8b3c4f96626b414e59eb92d29cb0f532d234cb9a4ac25354326e225049f584b92cc8e97a54f0e302a569d6cb0972f79c8d327c7bb1c5c9ee85ddc85919639774eacc2f4b3b098ef9a5cec3e4cf34f1a2f4c934dfa1673534eba50559a58934455b42ca52ba286f7a5b3cd35c82549d56cdeb32958e294d3292ac8d3566829ad2edf2b16a619624f4c3ac9920d3314fd29b0ba4ceca688e9636b316d27e94d8cab33d1421864fc2cd358ce452eb2474bdbbd454a2e47bce541282fd27aa0868acb3b4f5417e9418c85a6ff490bdb5aef39185b5d06174b16f8c8b2ced417e86f85e1d6623b5923a5ed45194f47e90bc2d052b0b3466738767c6cb0ab65c8d32e49d0a7699735d09f29cb969d6e769a89f29c5993f6318a69ae4aeab29d9e84fb1cbd4f6a227cc51653ec6559544b4a325948cda5599ecee3723)
(k 7 12 0x2969ca169188f24c2e4c6274e29715d546b283a1b3c5ae7a4666a14a9f629491bcd30cf3e5419a8bb9a2a5628a569d2e562f50b14ac511152b4ca3088b14d39ea569f9d85715d95859a9b0ba590669a7ccfa1dbc9c89f6391913f3d5c8a34f413ebd9e9a2c72e6760d14589d3b89d2f52e42c714fae6875f)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part2 : ClosedState 218 (0x602001800000000000000000000000000, 0x2000000000000000004800001ffe000000000000000000000000000) :=
(br 140
(br 155
(br 145
(k 7 11 0x9cd3484d442f68aa6acf2b16368cec849514f54553b2c3392e594de525573454795860a8ed19d90965d7c5754a648570bd2cec653c6cb2965baaaf3b2cb2b3e8bd2c52b0a534565a8ced274f29e5254d17b51848c52f53b17a53a12a7c6c3989229d8a9b3e8a7cac53ced269f)
(br 89
(k 7 10 0x5bd04a0c6d2b32ca6cf4295a2a303eaf6822f4a5688c92956a4f5862d4bd0fa5167a7ea7485a94df5f16a3f53a42d4a324ba8bda8c46ee16a4e94b4d37d3c5a97a1f4b52b8a52d47d408fd2947d28c529fa3ecf53a425410faa0d745e8faaed7c4e8835e8b728cfa4bddd729f)
(k 8 14 0x145544aedbc6595d9489b32e8eff2be30e1629c3fa8cc7a3868902a3b7d3c3e96d618c754d4ea1853d765228ab52a34f576de9f0812853e49eba117112869e1225096f4fd750b5b8c908f65a9d622c511216a15a8c54d4b1244a88791f54ea1618588a726d86f753c22d4e4d88f51ad5a207984a74a5324c511e1fd3e8589d53853a84914d54952b0c46902619924448152ad51228491344a71926889fa1ad4958c34793eb14bd345296e2347baf4a514a674d84da94bd4b926276a714f6f14a53a4e9e2dc485392ba6c40a8c971624091653e5629f519d86497a52a2c97a5a9c6590e4b946595295054d4ad36f71a2a0d1c2af3b4d8a765d0c136d14251a2748da0962937f853d4453d042f6836f26b4d0bd235862f68284e148594b3dc9dc2c9b5aa124ec9b32d4f432de2955d5389da0a12575410c752a9d09a6a4d3ec1)))
(br 147
(br 103
(k 6 12 0x4b840cf612294976183da74a52dc8f29c970b74186d4bd0d6acb16a5e84ba9ca18c1a0dbd3a23c88a8e9c96ca0a86a3a5d7215ca09a31da2cac2e66f29f23539731b)
(k 8 14 0x196a1d348d99646d06b3052acd8e26c93bf87ba6d061865ead665d1463cec63dcc5353b2b3fd7c7a8b15a8f72a65d68986424d119c58d0d2e1a2b51a64754ab714e418a7106c73d92eb1068ceefec3a6a3c4f58684a82424a7498cba18cb1378f287632df3b13b4f5735f5986297b3b54c628b95eb0d0927684a4c389664f4b95aa1343b486995741c6c9b32ca28b530e777f2bf2b09b426fe5389d29d9743a6a7c53936498a52a6afd9ca3a8a750c19ea8751b494750cb5a575f13ed3316a9ad68da0c959478d9060cc9f69a9c5294e6196f4fb2e9b4f0d1a298e5c9965cd3958d5f14f3b4f85e96b450b2e4d4ea2963a3c6c2f4b153a8b6b32e9f23))
(br 145
(k 8 13 0x7b2e4aed24cb95d2c4a6968da5617251cad1b6786796e5e96b3517a5c96e5acec9adcdff572568489d93b95a4d6e4ec9dd253611ab5a96a6cac4985e93b794197933ced4e3fd394ad9f6709ea56b125697256b70715e9829b688b932d6a14a9331c9f2ccbf9ec5256a68a6def5f212a298e5c94542562252a2caccb46d9f472769a89b2a2ae9518da9e7a29ca68d1b2d24a2d1c8aaeaa6a92222a7526a33b2c6a2abaa8a9a514b1abab988cf4fa14f355ac9aa6c59833b3c50a7d721fea153cac2a3753469227d4e2c45894ebd7f93a4f49f5cced274f)
(br 157
(k 8 13 0xa350d2b29a6093a20d1620ed7670832c5464f95f50cfe52ca31fd8725d4eb516a4b951608b7a6b442e6da7e8fd8a829d82b72deb5a6d043d8d31eca35a94d68a869597950c3f62b2b0f65854d5a9a37f4791514ec116a2d546c912e6086d2f4c15a9a2b17f89aa8abd1836d4f4d1afd1ca68a3d369214a454faa72e57a314bd166609a25e8a52cd4d53969534b3a4b1c59982b954e3a2eb495342f572a4ce4b7ac25cd5e564e4ba8ff13eb960c566b4f)
(br 141
(k 8 15 0x4a4a0cd42e48334d3e20d478b28aaaa737727a29e6b7f1829c93d14f35b7bdc534cf2f4a6cf494bdede213355deff5313d5bc9ebdd539494934c830c71ef6b61d4f4b9cd9c2dc60a2d4e5c8c15a55594935506de504b929c53adb6f7b94514b53d356fb3cac304b7146cf2f4b7ad4c30cf9ed045a94eb5a82f79a89d1a267a2b454f43f59e60d06525bccf95d5c2c56f94863a9c9b9c8538d1304c7418d1519372909b85cd6fe0f6a714ed328cb317a5894a8f1725394aa688b31ca3a5bfc5b612cf95d1c5893e1f57a1a6b5d34cf13a2c4a152851f0f4d3edc4222a533d153eaf54e2045393e62af57251d7d14a5a98961d42294c958d3692524a4d04a4dbcb7d1c4d94e4fb4c60d2e574f)
(br 149
(br 167
(k 7 13 0x14122d269f22a4553f6f26a536929cbfc455a751d8e294c14e5697f935456de6f14ab28bb94ad1a28fd575715a565a489d0fa28e3a4e982ffa08aaa74bd4566b4b29631cff4269221233d84c7658b4a4d114d49a97a8f17acf13e67e2cff11e4fb1c17acf8a99d735f09f5a96232d4a2c46153972d3)
(k 8 13 0x514b90f6498decf09317a5063a975cd9ca0a6a13a9314335599355291e1bc5eada5063b4b67dbc698c7848d32754a28d660b184c551e2c2a6a74306db291575748db0a9b4967d1c14a5e99eb9306da274c70b5504bdb6d86135f14357d47215725a97a13950adc5192eb11424e54e4bae415d4e2848129d4623b434bad4ae972514ba4d48ed14e257e729d13a53af59e4e55d15d94935b7d2ca2a862ba7eca697672935f0c5aea42a2a924456347528b948453adebb9675be3b4b1960c7b79269d5cd7cafcd450696afce425d9e7b95f25d266588e91d506ef4b25d4f43162a18b15069690d1d821ee504f7539f432e974314511a67d2d4f6713a33cc15189d5b56b5f0cba5adaa2d1e9aff))
(k 5 8 0x53d4716f84957a28b0c545ad369e53447d0c479362dc9b84dfc5c97aa6d3e8f3528b29)))))))
(br 122
(br 144
(k 8 12 0x13b14a668cd58c8c5bcff9d849ac49966d1c919826794652d165053b5b54229d6d0ee37a47672b69da922dcb5306735f4d8cf0b7aeaaf5f34e8f2b0cbb7aa64799f4316e59982a3ade51d9625d9e51d4350555272a3b1c67d16572724e49d4a28493b044fa956e51d6f56d6a56d8616a5bd1d6f09fadd0d2714b513e83f9365ba8c30d4a60852a6ebe2c35b9a8c1a1d4c4d92b6392365c9d3a13f233e49194126c8b7c9bc9d1f2b1084d7d2791ad59b37)
(br 142
(k 8 16 0x4e41a2a74f52916f5ba0943a496f16349aea372b069ad4c19cc8c284618c359d4442f0ac18d8b12ba16250a1462b058e8dd4442d82a8ce42cea246d5158d24599824ead7419d87f9a68dd24add065646e474f0a19c95b5456db58b5272c55b48da7351a78add04b4aea56471b6ca6560b312eb16896b292bec3ce68634468a64c331461932b11a258981b6aa31b4a6933f07cceea29cad64a5325a860d452968a8223665d448dcfc5463653997395069e18f4195868a825a99f2954c94b2e8727)
(br 145
(k 7 12 0x19737136b52dcd328a9ba922bb3784cd414eff4698927d4a5995d6289f1659f99ed15a9373fc64ed73f46d622b69d99632e9f370b368d15f33d0a1ae9664fc9f3fd824dccf11a4fa6aff538ada7c4deba9ed8467a849ba7ac15ace42d5a69aa6e424cbbe8932c45996309256a4ad4939fed16692726b3f18a6999e28b279fb467b29)
(br 141
(k 8 15 0x1873727ea38accfe1213f5b06d50aa33f18627d6e46962c48c32c6a34d51ca8d3e6e5f4b126eb71634726e9dd464f3d0b78498659852adcc3478ad8a6dbd5b58d830909596958e7ac12ce13274f89d2dcc130dfe16e59c246996f545612a35b9bb0e7f351864f5a652450b0eda938142c326eb73d13f4913e835b92727d6227aa4ad49f5289f29216b6dba9333f59ca49fa4e314c730d4b20495a78a3d3e6e4dc9aa92ff26e545873f1a6a38d3304b330e174fa68b53149f93eb727e9bb0cc10c52a2d3a7a7e9bd667b39)
(k 7 11 0x2a28d132cd2c2a8986a0a744c89d4793eb125ca509729e4facc2fb3d1a64bcd53ec10b72d4c113ab19eb3d9627f290934fa7f4311e4f997374d84ad044acd49eb1ca0a7b379584a8c163d054d4e469d14a0962515394d4a54f8b1498a0a8a256729d59d3c529354e54550484d356e5a84ed053960cde1727)))))
(br 98
(br 136
(k 7 11 0x14b372b68aa3c8a8b527b099b8a3639735f16a4f55b48e128da725364e9f16549e6eb0852ac26496b378d95b535159a91b4de734f11e51e6a9ebfc529925e96a4f6b61874d4f45eb24a6a7ab59b88b294d309f9ead5733f)
(br 104
(k 6 9 0x29d3f30427f3761a8e3fe9b1b18e7fa7f2305bcfe92638a714b497fc74474a526ea4a969ec8dfe2dcb548e7f29)
(k 8 13 0x46c8d8ff8ecfc458f629d3e61a164a63aa52be272b946e9e16a2d6db292e67f15084a7f6d94be469ada9c8a6cfe929bad6a7a1646c8dd3c5ca7294cfe2a911239b91d27c27d6a61cfe522958e295235c93f48dfe14a91a2aa72d49f9235396b29217394094927f151fea7c8c9aa930948dc429df24d54d4a61626c9f13e61936b72f4acaeea3a9a7b26a4fd359ca263616a84d7c84bfc2b29f5aa133f53e4642d5f2f45a95948d355c89b26aa75e85ca85874f07140a46618b5146715b97a16a9f30d733f8ad842558e5a9154754e5b8aca52b557434d5f50e4e13b554a422c89acabf3d9bc24274aa93b099aa3a4551b9cd3d3e136b70a15ca6e2e537a79320b935a04b748d6a1294752691ae4459265aa76129f9f8a7d551b26e9fab216a53db6372911a5a96f29e862d54394c75fec1)))
(br 104
(br 103
(k 7 11 0x163411634914ab9147230fe1728d29d16524469c44695f45d1d4627eaf97228d2991a3526b714a508ff3d8a1172a55995f498a72e4714b894d1e4211c1c67e45a5e2343242a28975c9738dc9c5ca530b)
(k 8 13 0x85b4cf90deb31667c91b7ea17372127cc9c85a92888fd42cf7ad94742d1d7ca3c3354d908a0be54d93860a944b8972951eb124eb363890d6d724251148c5285eaab75ada47219bd7c425591728d8b5294fda2d263a2b3372e4a5a8b1d127136d3ac893ace8f1ba0893cdc58d842c68f1b2de2ccc193d06234f212ba949529825253da693d5e47114b4d888c12e4bd2cea7a8e9b2ce1fc8ba5ade362d44baf4a2a8ea4a94c153449936a698252ade4224c9ea6cad8675392128a9bc24c149ade46ff17217a61d666e5645ba8e51e8b0916e7e9270feb7598ffada8f410b326cc3b689b69ca63646d2909b8489b34eb29491b4a5675b252710cd535622956629aa52dd6b490b3528b5518fd1c52eb98e8baaab3718630cb19bd35291fa16d6e598b0ab35f3f52a2cd7257e6f3d8889b1362c53d4a4af99c5097d26b734e473f))
(br 92
(br 164
(k 7 12 0x27c7baeb0b2dc5894ad31474fce29ba162c34f16aa7c2c4f942589c62a8d16e295a61cd5f34c2d67ea78814fc551b5d08b116a55b89ba468ad866a69cf49f90b34e9e50dfe23541c4c7458a6a162930e28b08b509229f468398b645a7c4fa356ecd23a12647a848ea6a9fa78ff53c4591a9f5385b94b3f3fd86fd)
(br 142
(k 6 10 0x5b9434fa34a114360a0450d832916e468c14097b41282a1c84b889734c9fced43948aeabf3b9090b34c4fa168d12e5994e4f96ebda0db4a0b1208d4fa05833d)
(br 158
(k 6 11 0x1150accd52716eb39b92e91a7c93b3c7e92e9ba46ff1652349f08d4fad622234c134e8255d3f16f8919e234b72053ec1102b4d8460ac3152ae9fc46135f)
(k 8 15 0x12734cb716f5d48c5ba46698ff4baf45b93591b347fbf4468ea4a867d752951612454cf3e947486964254f24e7ecfe6e4fd359193f6995c5e91a56521a188d274bd698a0a9e9d252cd8589d2f45096acd9a8c31154f8ff61ca5fb7504569ebd3f6722f4cd51cb744682334fd9ad7c608c14e68234d2a0e29734e4234c711426094a485a62426938a749a85b93557d3f0929e464a55f8aa228dae88d14e8112b1113e50d2725d4e49cd361c84484aa8596e4451a698a734c8d4bd057a2ea28ca142d05216689fc544f8d33e8bd27d4e61c45fb552524de6a85a2a88a426994f296cf14ba7c549b85aca55952e2b3f34cae45445517112c29b8d3306161f459d76234119a4252e564ff2956a69c86bf6d))))
(br 158
(k 8 15 0xb1304b31667c8f94d6aea1a7cb089f608b17cd7c30ec2187599bcfc6797a30ca52f5222cccfa089b34d6233d831b149425622c484c6d459fc5434d6a4889fb4d6216b5f33d3f60c8c59a12b0ade67a3615f84d5d399b95d4e5fe2df433f67f1111a598cf2de125e96a2d6e222ac316e598bd2dd3b094889bd6d1526f574e4519666192a9b95f4de133f8885abfc5a9eea3a6f1b065d853a8ea363e66f27a086f25d3f48c5b86f53c74ac8a32f869a74cf53c6c7ea72a095f236129fcdd828914e12ea732ec255c60d7caccfe6e2cd8e4e56b2da27cc333c9b13f61adeb2a3867b055b9ac242dd9e7ba8e938c19bd06360b15a8fd8dcfe2a15f50d4da5bfc1836d9496d84a933f2127cc9e3a51d5f27337296ff4fe46a1)
(br 164
(k 8 13 0x7fc744fe3a27ec3b6a9f1b1374fd1e7f98e30cc73ff2a46cff186c73b861bfd1b67a949b8a6bfd3753a1632c7fb0c538ff51b3d621cc39ac4911fca35ba344de124fca557d3623c9f4fccf3fe8617c8db3c9f59b3490866a3acf16d67d1c3896ea1cfe522be9ac8d0b9b94719eb719ea6cd636b528e7f93b514ffa1867bdd098585292936ac436ad5a625ca514acb33c52b0ca295f91ad51a58485ca49b9ff21121648c92d4d358869ac4b528c85a36cf388c9142b1429f452830d2e715892920467a174119eb15aa36da2b2589873f48448e9ec74dc9f8a3b4e9f1b3fe9a3fc63a168d922a52cdfa95)
(k 7 12 0x498cd3d94a7f2168e99649cfd6490b3e51d5293a6f077236851027d66a7ca0a429186f85a3a52c9ad1e5251d278db3c939fa28d1546833c6f4586f27d2e9512e3d8de9d59894d7490d351d13794a354ac3212a69fa425410dec324e49d9e49c753a1164ab3d1a49c9b1371d12961a354ac127229c5b1fd4a468cb16665c24a7166c34e88d1023ba7546b7))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part3 : ClosedState 218 (0x100402001808000000000000000000000000, 0x2000000000000000000000201ffe000000000000000000000000000) :=
(br 94
(br 62
(k 7 15 0x13b49abc499214191aa71414993b7fa7c324713dcf608553e4a7f1624683714cf6af4988d1071b172908e269962419ee7b3ed3e3ec429ec1cc7ba14f6930f68d53c8c7b8c98592322b2f25f0b4ed2624a9da4d62276933fc7b9f7234fc1c09a7b1ad223c90a1ed150f28553a5c648c33ed2528845a151580869a5d02a5)
(br 98
(k 6 12 0x29c8b4dd0b4ac88bf480c6c4086f48ce4408ab24d4e7dc9c4e4ab46c8dc94fb80a221ee7727c9320d23232463ee4f0727229c47a16a540853972814684fc2d2315)
(k 8 14 0x46c8b12ec329e93bec69a7caf1263ec9d4f89d2455e830a515502304f746d0a1fd3aa7107579564992e2743d8f24b92146d0a4053a2368546c8c42902215161ed3ac1538b140458c1d1e25c8b0f293202289013489c9a63d155028f5299422c7f5792355935454456770748d3e4992f4ec4588b24d3e58c551e2141548127d06204f69d10a8b26a97a5620c792167645a4c49d453d8ab4f87b4688d2aca29ed272325e1a52f4592622d0a1a51b15539c4588496570949a0252ca0a9721276619f7278392f2bcf712e2747325e97242853da9c4ae4a84a4e462c45794e589c44594e4ba04136164ad2f26afb38a4446d4e858a83390a6912e499161a50b0112e0f2c342c444551622cd34ba054ab9)))
(br 98
(br 85
(k 6 11 0x7f91d80850c2527230674ad025083da354e2bd1625e4069f398d88722c937e9010d653a349393a94a0a7a848a718450c251a42c930ee8d21c2374f33a0497c054b15)
(k 8 14 0xe65d2026f22a91901204de7d07b22c835c8516087d07d418dea740a7423d3a204b923cfa305a6911ee498813e8409cc9d2448b5c88b1972353884a0c40ae5828d0309fec148c5124d1a0f54194445a4cda1f67341c5cc5502a112f538a73d92b29d9647516a89355753748d0b4ae720a152e5e9b94d95d3c538671f4c26086150d74a894325226fb7e89bb047d5343eb0aa4bf4a3a6e9794da7ce636196534f6958cb14248a4ca89eebaa72a6256cb40abb2507d4ad3efb0368fec149946d1938b0922609425c9974d1477d860a353da7cd4489023e85b404913d98914f95a468dd351a85d2422cfa2492b44cce29e8b2169799c85a4d424885911a8160d762aa5))
(br 70
(br 62
(k 7 10 0x11f1502e9ad2697127231154987f24e46af14e50b0c50853abc8b226a34085d68a94a6a467b909ae8ae9ec3468b0748e4e5745192647d362a24c408b2a541c7dc8c9ec54918f75d9c89307baec8c93a470708157a12aec54e2b1)
(br 73
(k 7 10 0x2e4a10a52ad422840a2c13590738a7d728b15e48dee8a8589954a15f3b22d7222c37a952350a9c42c8b5c894a6f0b4ad622e450906c17e91d2e49da56c193b444ba464dc85a856245495bfcaf0a77fa5d5709)
(br 51
(k 7 12 0xa31425ca2c2e4f645a9c8db441ee464ae2a4dd238d91b68895bfc95c8e12b117229c7da6e4e4fe85c6c8dbdd4a3dca52c443a84a320d828394f4bc97cd48dbfe2ac312b2374f0a1539a32f2bd4a29cf791891bfc15e2653cbe2aab)
(k 8 16 0x4dd230a751dff2b0b92854a4dd82fd060b454a919474de731b0a550982a08a52e452a854e29d86305a3270af3fd56618715c96260c545465e918a548e56204d15345198622ca329d0a1874ba6a94a4c8e3613a50ae4af295fa48e121465794f112a2a548e4e5354514f2325691d262a20cf74247bc8c32deea51825c86590aa752c566a51d0b0ff5c9624515e3fc8ad057225d4a8b1150e3233fd621e48b52a9c8891b4a4526372b7fb0c919fa27ca548e364a54151e4ed1c294449c8b5c927419093fd4220484942c11feb98a835ae52e10b1b4811fcf745a843d8c11acf745ae43d4854589d3da9c93b454a4ad2712e528718a9eea712b7bb444acf64adff095882f9222455e84838c25631525c278be50a95576f))))
(br 78
(br 154
(k 6 10 0x30d25186b3122c1053b04caa514f2305132a47452769b892cbd3ba68fb91c84495417b8c1106b94f9259192342885a83474be731b182a6a4632c9f48d2f09)
(br 144
(k 7 13 0x49e12710c957869c9423c9f93a0d627d0714f962b9127426aa2c4c327c7fced069725e5590b4bd86b308150545325f6326960c992d2ccb2e65f0712f55855a5c65a6f27848a71fc4f957451625ccedf72314d9da7225e7fb0c30d0938ac449e12c90e281aab044595e4dd274ed8648c91923a2c9d3b7d840963475564a2e4405f67d27725a682e4d23c8fa5898240b4c9392b9294b9b9febaa5)
(k 8 12 0x4dca39ff1b3f484a5c3f54a7fce4a394b2724a26e83c9672163094b848a94a3ac54f28f09939b4508b1388af324a528871214ce28a7114ab380893c1ca514ab325cfa8117229d09978912e47d3264e49d094b94f272c32c458d1d6624434cfa8152dc46494a5851b94a8255d1b49e9a29aff9c8b3294a0c743ed341224bbfe9a91916e2163253ec84a5c294c924d82928a3c969b2715392ce4da4252528a849475364a711269192ea114a4e6461bd664b9f5032b137808af2ccb13e92f3fd238e972304815289bb2c9bc2c7fcae720b3389832b2173748e8a40481122409734d1870720249b0453c8c4bd023483ea04694f8fb166919f562619c420c7d5794d2467d588b11629314e7b6487d528c9295867f938972ccc115e59962609fc4785592595ac68e9b881a29c6135d)))
(br 122
(k 7 10 0x30460a4ea10b35089f609b42c5831d26a4e692938fb494929f72725e4bea2a3d74da5449cde4a8d748094b4e6a3258ea942bc48acd9224c472368329e97acd624055152c8094339151a68d3284b1273854debb2714b97a6ea3c854a7d)
(br 82
(br 126
(k 7 11 0x4443b90e3c90aa109721ccac1127888a753d2515d9ca9a4eea31d27d4209f49a85826d14e5087b26e4dd3ba7a4b1d17b4ad4ea7a4b2f338652a325288b8c7453abcb33ea049eaba9288b25c35a7cfaa8853b2c932a31d2a2a58a72cc93a7a4b2f0fa3cb0d4349)
(br 142
(k 6 10 0x151a787dbfada9b95d4e54ba9cbc9bc8c92a9a534c1a2cac61951928aba7a562465b69751ae9252a695a7692b4c40b05a327)
(br 62
(k 8 13 0x21629b732ce960d659d2ea72f14d516173716723139928d34088150836d35a32b1471eea3bfe5651e4652ca3a176397a6e173496972f4acb7aa24968f3ba6869a9af724a13f6fa48af34e972f292534d1b7af2a89ff3b13ea89ef37b6c849da5ea3a7a24aaf24a6da694f0ad45101578f4809f66d202a28a9c94db3d9c86d1a33d137688fb908b1344da53c1456339a4d34495ee3f94f2342c6c26f5d0a79dd446d3c84f9b449c1da61666d8d86984329cf68f12590a4d5f272aaa28a117253a069a51c2eca4a7a7616250d3e574d14f91cf69249c9da4ec30d3939279d94d97db64210227d428b2bc2eb4ebb15)
(k 8 12 0x2f32f4dd250d24893429c5399d0a3b8f2a104bc04d2524f2b913742922284429a642284459223fd2e3646cd31dc7f93b448d9014086f206ba2d257c6c57a03159a8a16150113e61c569252ca48a113f0142c6c428ff276892346c809831520349236a28c120e8a9f655a86ba1f6851e48aa86925926e526361dc7f93b44bb3d1398d853a4701456929a9152473949df62024f9631b49e4a30459a148f296f70a791963276891526ea7236fb49449df692a8497a469ba562848f52e3624d5193b469a29c30a2c4592b48d4e24cc2a12464be16958b39bb445092f1d83fac4a1345272709f42cb150c56ba6d))))
(k 4 4 0x25cab1023facc50a22b9)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part4 : ClosedState 218 (0x406001808000000000000000000000000, 0x2000000000000000000100201ffe000000000000000000000000000) :=
(br 144
(k 7 12 0x9319a9f24aa54ec2758658cdc42c6c9f9664fd8225c9bd7caf528af13ec32ac27e369b9fd3a2859b350a74e84ebed2b578ae86a585415464a7d0a0c96961f29fc96763352595a4c668e66593f30657475895128eaf1a31d14e7da754a23a66be4a555c9c5584bd6d2b4ecaf0ba9cc7434cb54a23ca714aaf1f2ab4e89f24ca718630d4e9d24e4fd074aa9582d3)
(br 132
(k 8 14 0x19a4b963371a257549588ab9a95b2ccab12a2c59b4d52412a4ed8f02a8cd44ab4e5e51c3466ab395885aaca8ac44e962f926a7cd8e6e4d67f25282588b1282ab09f5596337156324bb3d13a13b474f56254d57257c850a349510b2ad42af26e9e92d5053d3d92eb1a68fb4ac3d96f51e56b19f8cb0cb97aad664f420d4e9d12640a5441a842053ab125a9fb25832724a60a9a3054d2af0a2c54d2ccfa27cab2c48596242d354eacd9b1b)
(br 141
(k 8 16 0x12723492a6a939a2951a240b146498aa718a46abca8ac4525fe9789da4aa714f5b2c280b145194f51a79491867f09525ea748855a5ea740b4c2854e80a8e9b89127a8ea0692c542c4ea8e4b4c397cd6721394dd867f0912054e3e9a2d326e9ca5f0b29aa8ab250a73354292553c9bad33914e68ca4a9a8f0193a943f983142c91f6a514b475789f3347da4a68a532758cfc42a8e19261ce67e1a261cfd2f9a84892b2512aa70809ed1d3fa94a7a52b12ae4e042d25a32f85acc14ea51f69d9384ecd50a49c4f54e689871d24f2d808aca5afb12a7fa6aa718a1a6957d8c54d4379ec97b4d4ea527a2849596b244fd3a5289569a6a85b0e72c1)
(br 147
(k 8 13 0x912949f14ab5a5693256489394a84edf27f52acc4f53a9689d1a32da0953346a2b10fa41d37588a6cad375589bce4a0a52b114a3d996296aa50656af29a7c95eab7d85092a9320eb12ac58956b36889d254a1142c90819c94b808409f6a250a943792d544afa58b0cb53954592b314aa09f2534f94f8f9142a557aac15f4dae9a2544af15f6b51e824b4b4a75f2b192c2c11acb4ad4e42d2b304a15789e94fa8a52808a8a6f3b7ca56a70811035da8c945990154582d15288123449602a510a2154a7ca8428d4ad1558d1282a89f4a50a77ca14c114a27569346824fcd1a8c95631d)
(k 7 13 0x4e452e932f1562ef4958cdc25e52abda6574b7cac649411f64bd256255858a56a4d3450acc58be55f4728220eadd46ba5756f52e932f15654cf958cde17251a24a549544a8a5c4bc054a5045d4e897509412a285d356234d0b0a74ada685a7452b1582059314a5608f94fc7f315434f1538598337526731d)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part5 : ClosedState 218 (0x502001808000000000000000000000000, 0x2000000000000000000100205ffe000000000000000000000000000) :=
(br 133
(k 8 13 0xaf5b4d1141a5cbd3708f9b9575bca09a33597c4c292a59bc74608c5295565c92f59865a9423d8650956f915ec13285764a618a5132afc2acc9795e167475053954e4af93b849a944b54aab2cda23452524b2f0c3598cb13a995789f5ed045c87cabc954c94a61d14a0a4a1a6af15f632ab5fae852af49fa9ce60f270c38385293ac315e59aa75515ea9c96722a7252f66a15f6117a5596657c94d1a38b353456d4a59a9a5e9dc96a9a4a93a5ec1ca68a3a9b63ad8f92ccb6d6e962cab32e4bd0c3b1d360f2514a2956655b465f210d1183274f95e52541121528a559895242a555b465f1b)
(br 105
(k 8 14 0x28caf12d4fc53a78b6345465c8a79ed5e5392d474954948ad3c90b44a7a9d561214cabc53d3aab2e5972315e28c3c91e41abc9fa829295e9f499414968e30ca329cd628ca7b5853b24bd27d217d841d32af2e59618af915e13d4b51d37a9d47a7c8c4ac54314a6344d73f55c9c12a9930d4604fd1e2fad93f3faf53e09d4cb144569e9f87b3fd3fa3a5424e91689ad562833f29e7f29e2f4992564a456834757827d828ad3d4f1b)
(br 98
(br 131
(k 6 11 0xaf4e4afad6284bd2656b32e829cc9c8ea5a5064e9ca2b2f24e2f65a496732324a4c88ea4a89a2d433f)
(br 104
(k 5 7 0x48cb51d0918f71b4ca9c4b52737a946693f254a593891a6422cd24ca965aab)
(br 59
(k 7 10 0x15d2973f17a5594a2ba9fd3e3b2d0ab7dc54578ab3ee7f3915b4d69e2934b4b63a26b4b5ecab5062b2f057ce5f69284ea0d7a29f394b5250be8b5584ea5a9caacc14cc6c479462448f20d7a25e8ea8d321bc479eccb4989d2644c95c37a4c499ad5727)
(k 8 13 0x4d696296f71523b370f63056b359f7271f68ea2a29d5d96c8c1331d4b54a7914a4e8990a724e469d388a5274d61166d12f9aa5b2309996a952aab2967d892d2ccb3ed4a474f94fd324fca5455561f34b16d9ac565e5749ac545ad2f9ac9c55cfe46272a3a949cb045ecfc45452ce54f498d89abfc2655d4d65b4f0f67d89d2944ea65573f04cd265a5267227c991e44e8d6ab9fc6c92a9e50453932a0aae362ae2b2f07d2757213a83538f94c85b24c969e54a14f231233e53a9913249a955727b094c574a8ac32f938bd26ea71f2fb9c9351333f56e5a27ea99f297ce54118254d2f52cb62614b3727e60c9d23888a991653a94992f54129e60cb63614f045d3e5f3596a962a27eae9277ca663a65))))
(br 154
(k 8 13 0x5798327454a7860b45222275ba2cb4918ab1fda34d24627e2a4fcaf0f6c193cf491891d4468a4a4ccfc0f6a74ca4aaf196c1938af10ec18a92325f154869a21c7f26ea722697a4e771824dd4e4ad8449e2229e474f22648d2e5464ed196a9493927484a09567dc4e7e24b2f25f13ad852d3e2553fa0987272b61c55ba7cbe2a29e9929cfb24a558ab53cbe46bd09ea9e7b538b0d7455996add3d250a5a9e7b93946a72b653bece21ec4fb2cfb3f89fc9c53c8c459f629cfb328fb3b9a42d2c34510a32cc314efb2c32593954b0ae656e4656cfb9b9fe4214e61beccb0da658ab539f6619c4659867f27e9b92fadcb6269d)
(br 147
(k 8 18 0x9d2cc509729f0fea5038abc9f41af42cca53fb0c2758208f378fa9f22a4ba9d7a1bc3ca7ca3146f91831513ab361868a0e29e4a9f12627ece9fd3d4a6b15f09d336429fcbc6b29c66d1e4a4fd47a08a54fe9e4b4a2a9cc30a74fe5aa2d3c6697a598d62f68e53c94e223caf242b9923a7a9c61accfe7b0f64a89d51891a755e123578c151a75320f947a9c5389f9c5233dabd7a2725794f5f13d53c8d4715ea35293d27a4f57b5913a810a651a943f94f234f89eb052d11e4b4c125d3ebd2743cabea561bec5992530d1d25e25aa151547a7b04b3a98af3069f1471fd5e1fd3e7b0d64f4a513a99a3a8c20d234cace7f1b1234e89d5c98253832abd32474fb4944f91e4bd4d4acb25a51d2329eaa929252459a2f4c34948aabc499073f32896c542b93f3fa78990f636a548524cee2472d335a2ab)
(k 6 10 0x4745e8f7230296ee83bfd378987b132cb3ee472d1f63ee7e9bc845394a5994714a5ecfc30d4b499c8bd1ec68acd0b1b))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part6 : ClosedState 218 (0xc02001808000000000000000000000000, 0x2000000000000000000100305ffe000000000000000000000000000) :=
(br 98
(k 8 13 0x246712541269d388cb08b499c51a0de934aabc4983ed748b8a9ee2743ea4c8b46ae43f9024552d4587322d26a11eea8866cb49fc545ca228ad3d16534b927f290956092b88cb52349c9ca56273279489f4ae5b0b7d894a4440d4511122a1222b99291d0ee3f93e519172d68a94255263ec8b0be770aa9551a6445a9e25691aa69120442d2348b4e4a4e5f224c8b216244f60ba6f4584a9bd26af0c21851649a7e822573915f2724e95c5622bd)
(br 147
(br 104
(k 6 10 0x12696a54518954989385892a3c9f13f0b61a9427d265289f1fc4aa4a939d87f0e68f27e5648df60fe47a4c9f85ac4b793b4ad2611d60a7e16b906f1fd4ab3)
(br 92
(k 7 13 0xb128c959397da7c379476f11e5793e27b3b1ed211a62bedf2b3796b32e9e4ec698508c2955acbd5be7f414445bd3f958b12f559a5c864a932d62349d4f8af27d7a5144795e4fcadf64bc4e93952a3c95a7d861f45893ea9a74a9af458565a5959a0c84af8d3a9ce64b0b)
(k 8 15 0x85a74a52f460672911a6418fb20ca9b4e72b1216275615969657d6315eb7d4e72256932576f9fc844856240858dad5913e855ed044c8933248ea04cd5796b54c3259b215894b4fd394b54b510931eda67d8de1bc97598834f83d9bd861067d205621469927288a42b1668a7a729312685a5e272931fabc3792685a7d7a7103eac4af2ccfe264af2f41b506b1498499465295e90cfcaaab2a9ce42756341b795515f53273211634185a5440b02588c9204a52d6b1a88f925abda092332c5664b2b2769fca40de9357966586b3414acf465a1630521959294aed632e9e4756b5668212e4793f0b6194113261ceca0cac2c52a4694afb09f3f926cb9e83f8af85acc519669910666a7c85b0c20c7328cfa4ad92b109f23d86598fea50fe2424ad044ba972b58a4e4aa1)))
(br 133
(k 8 13 0xa4cb42bb5f52e4a16caf32e5252d5d2962cd9ad196894d262b3b0972b35d474bd14257c542beb32d1215296230d734524a2e6caa99252e6b33912db58b3274c3acd06de5244f9625c97ab7959a0c84ac8d35c92d50a77152f6167252e6b339afcac968af2ce421632d48586a092152d1522ac3505495094152450a9351192529f2a097ba4cb4a6864af42c93ea5a58cd27c4faf4af53541b1c864a5854d16f90d2490921a4d04296b1d354950643255c8ae99b4b166a599b2d162142855289f66c85a32f)
(k 8 13 0x12d0a1505164fae4a4b447c96126692689ef231a22f4a52c458b465b111625254a50458d254224d731514a91889d265a3ed3f9094129f232d73f92852cb45994b21689414fd3d525232465287dc8c61c4e932d1824be262c6467bb451b51162a0a52186b1959419792d15d9caf4af07d49ac64228caf0b1a4d3e4627f2125ef72224fd2f90af4b7a46a791d1eca312a979f92b52ca325e5eb127e97a42af928a52c4619265194a24d6325445231ee588af5e93f27f254e89723c92a4c4bd3f45bdd4b212b6948fb17b5b908a324caf959294849ed065f155c88d08f22c9790845cbdee60a941267ba9642b924628e561cc49a8c92a2295a4697a5e5a12e9590ac5a2d3))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part7 : ClosedState 218 (0x402001808000000000000000000000000, 0x2000000000000000000100b05ffe000000000000000000000000000) :=
(br 146
(br 104
(k 8 13 0x14eb306f29c9959a84b9084a5b2f5592f46d625c8851fa93849c9d626d9f89fc6c97c2458cb45ccd64611e38cb52e9527e8894d8586d42ea234c4fc2ca3a1634c34e7b59a8a16361428590885b4c544db4d085264b14bc9fa8cf4a8c764e242d31327f0bda96ab85847a1c7f6993cada5629e4644cfe9728e24616264ff2796a943d8ee488992049348d422430b5292f49d0b24e9124e1be164747b3fa956616f888b32146d4988353caba394b2725e0fe43a8493599564fc2d6224d0b1232a92742cf21e5229f5cb344a92246cf94c88b1ed4a23696c8c51be41ee7e4b6469512d9193f49df29923693a9556c5)
(br 167
(k 8 16 0xfd26a32455dae7f0925a9fc44166adbf6a234c5ecd3b0963c0be47e99ab384cbca8850c2541545110f27114252abc889263d986529fc506de9eaa369599610c39ac45412df532829adaca092da3cae9a1fc31622a0a962e54d506561aea69f1578f9f8264936296f29cc538aad4b7cc9c4f5479383d9fc3fb24558f64fd6e7e1bd2727c9384fb4d8a9112761a84255a6b1293515294919240aa250a82143414299afd2a62ae8f2759c6c9aaa218a66aacb32b69f1fec64d5519f94b4fd112d666abb51151a5a7ed3968854fc539695d55142a7ed327e66b163723)
(br 158
(k 8 15 0x2b6b596d166a142c6c9fbdca9a7f3715152d422f49ba7e958493751d3f52e37350f655a82a8a2251d2f4fd1196858d6cb912958a552b848b15045463b3f8db4ca3a12a894b5655f17335a09620b159d042ce82b9b48296a335a684fa04c9302b11322ccfe50902588b14fa7451ec2bd17b23713a3ce4a5ad7519f858d85412823f8b3296932ad4aa17cc9c4a83d93e7d5284fa957230c9f12784be4a588b25c8f6193ea52da264c9849274bd4b910c324f2f5994b815084d6269b8ab97a86a21f449d35599f2a1a0bf441ab24e5278d89927d4d1322bc9f5ec8c8d8599ca4e379273ca95224b45653e48d59499026d0cb24c814fa3aa50ba368994e49d9572753be542264919ee93859698f2a51239ba5e3993f93a044c92752a86a224ef9a09094b452cfe22c5)
(br 149
(k 8 13 0x9cc8c96a42a59a691d1c859fa3f521a3855d1d4b7b8a9ce488852c46b33b173413ded24e5414b5214244f95690bdeb626e939fd676f222a09fa52d6f90858c8e124e52d28c9ca94b39b85094aaf0d34e535a989d2e457ace82a5da44aad6163478894790d364f5f26a7e97b5bca3aeeb7abf4954e124ed4756cf7534d390cbc518c9b2a72948bd1566494a7b19252b0c9fb08a11865593a4a97b6b51e82484909f48f246b92436d2831d699294e4b6866aae1361040aacda27d4aa1505116299b444c9282b099288dec88992bdd7c69dac5c96650911504bdd7eaa12a5cc46bb6f0c9d9461555c9d06de2136516741b5941bdd1e4f3f)
(br 59
(k 8 13 0x73a5af77f052acd4d57c6c3e55f1325b2317f578ad8b1a6d1e3691bdc4e4296b290d2ec22c32d4d6475f282a58f9a3852a4c3d9394b616b30cb51d2e4e54a5053951df28f0d61ad667d9febe16639d2c59e3c3e4b3a0a735f1667f14aa6859aca39d2c296fe7b7cd1d5f27162284b12cca53f8a32ccab14a30ca5314d33ea1eb63f4d36168e56c7cd1d41192888fd4e43ed4e8f511f2a0953a8941a3cd6263ec9ac4e46444c924ca9893b5d441f761b1aa6b58ab52efebdd1e4f3f2c69197b1f2a6d8c91b16122db5d58d539693529a3e430ada5c99b5b9ad8e421ef7b18b5b9f8486febd8f94b4adc86c70ba59515ec2ae9b632cb4b2a25042054a4bd36c6bdabe484f9a5c2c9a9f29faa60e74bbfd1e4f2f)
(br 50
(k 8 12 0x2cd133ec309f737282b49f32721658a362c51b7b858a16a524284be66e5bca5947506def993a3c2cc9ca12f9a39353de6e2a69ad449ada469a12f99393591d7c4e9922ba9ac2c9dbdc0fea185d1ca3ddd4a91abc58eee51e1256d3b52e425b4a5c85097c84ed4badc8509699219a9510fa5e93af993cbc4253a2959a5e8adaa6b28f9a3a831317a52a971b7e8fd2f56f1ef5d2bb6d9a836963473ed5b58d6d698589925e9fc4bd5fa5a76b5a4cbda76b5dbc5b696a98bd4e6d75123655855dac336433b44c5c97a55beeca9cd1e4f3f)
(k 8 13 0x1f249d3eaf2c42a87948acc3d92755899618f948d3ea707b9387f25c4c9bd660de3e593273f48da5e9fa46d3579f457a7e1fc49cfc53be64e29cb14ba8497a7e48c974f89342cd358ae49b87b0da9793a16246a1559271f41ecfa50cfc9ac8d5e24437902a1122c924eb159861274912162aa0485ac572cd10b968f92464e0f32713f0b2e93f2459a29dfa12f6190b49d964f2167e9ec93858d1d239f92397b4cfa1629d1f4fd2169a93f7ed2572a504ecd4d39f8d3918792054a4bc3f93e5ccfcf9388a548c91a5ed31264f9474bd4b0b3eaf452a3613ea9a94f9939274b50997899294a38d649aad2f14a264a5a3c6e7e25a49cfc96996a5cbe46c5)))))))
(br 137
(br 104
(k 7 14 0x96ac4a551c539672723a49ea2122ab2c6ca294b12ac5894a55a1c419f6445355595ede14a8b25c22caeabc1862cb52b4d6b61662c54155c9d35a3893d1e4630cb314793ac4ff3f1462954e4252d5951b9b9273e4b33792d11648acc93be466a361764ea5559274d44992752a6a474b9352a32d28eb3c9d2b91cbc539623355129d4a29556304b91424baadfaff)
(br 98
(k 8 15 0x28493d451125a4cb041832f9cc8c9ca831525ef921249e2248cc14fd2f9ca2a306835528e939821832746e6a132c12833f968c14b62b6d12f7e8fb42523213151faf912696a2a4b51b539f6a5109475f252a654248d3f29452a6497bf49184cc9d4aa1a8852a6522093cbd32f9a08b28a596a133f48e224b52f26e5789397a9c51e7e57946fb083538fb28c939fa5e9960cf4559094464629c468a740aae2a27f391152451650a9c579fe9fc454a2bca7126458a73fa65832b)
(br 92
(k 7 11 0x10a38c55232722362ac327a4688da4a948a8a4bfd3f5293f618a52564d67ec38d8a13063a4f4c32ba61d249ec265efd0974191b9789ea0e7e0e315246bd57c9c4ba6e93935505090b384d265e24cb33055f0b)
(br 158
(k 8 13 0x1667c9542cd32649f44bd1b9a9512735d156bcbe44794ec37e8ab0ab46d4f2f16649ac447b0e4ea52467c90a608fb424fe4244b982c92043ebe5fa9d18249d4a21291cd481162454b1849b455be4c10af4595653986a50da52a4cca15c295167f24cee8d2569b888986a5455fe257399f8a552481424c128f41978a5a3691cdcff2b68a9158dcbc45612455f691cfe6a25c8324cb330c8aa3c28c8324d8250aca4ad62454c1a0abca08cbaecbc4bd861875951df62847dcd52f2c34784cfe4e95)
(k 8 12 0x9f983411f32f24f3914130d399f939529f33526b230a3d067e97a524fe6a2b68dcbc3e9273f9c909919dc8a95d4fe72566822529c95d97c56164a6a22349d282cd9a9154e5357ed841fea3cfe8228261cfc9fabe72272a0cbe1646d0948e6a4553f93cac3e9fa3f5356691b48c969479aa46ff25a91cfc3f47ed5d565ce362949712eb9dee172f3b8ab30c972ba61a9446e5e24ca59facc30e7f151fe97cd4a395e97c2e5654c7fb0c5994b2f5045be5f3502f4b18a96709a3a5f0b252919470c351d4a51e2afd7f896a5d2346e5e4bd419f9dd2b49)))))
(br 125
(br 158
(br 145
(k 6 9 0x28b3f12d4fd1a68d444fe728d97b4fe2ac522b351f227cafaf832cfab113e3d996af3f8b127eab32e8e0e69f2a20f73907b39947513e862be49facd7d4f27)
(k 8 14 0x9f2c4d1192a38afc9959326ce25491234996289f2354268b04b5a6aa397a2658a1574f2bd060ff6b9b8c553be4419594d56b4a8afd8ca7dae6e28cab17a55d868f3f11a4a8ab2c5a34d09f2458a589a22144faf4af2c45e96224551629a27b9f8d10fd949f52d2ce9f94f271a28514e2c5a62856162ce54a2b73f0a5102996293f4a97a344a142d6453e7293cb5831b0b1314a7a8f2d28e9fcd6361a6b12b22c59250850d258b3f9584192d424af27d4e65a34a51822ac9f408c15289f2048d2954253522c503f946c960850cd6829593c549f9154fe124fd1b11a4f957377e88dc553f9a84b66e13f3795b048dd3427c7f9bcfc9fa7695c558a13e4ca54c512eab23696ac496a95a311))
(br 104
(k 7 11 0x2548d30c88a460e7112649162846c44812469695d2a9f12d2163628e4e4b6424844d50b1b2432709f93c2d86a50f6428fa3f43dc2c94a36939274ba468d4f8d342c6988546c6c51c9d4ab91374fe5234d0b9088f27d233363628f2948494a944fc8e4e42d1b4452309f85a4ea596ac4a6a7e9b8cd2344a91ac527f2d9192b48c9f93f91cd52d8d8959091b7e8f92942b92ba3cfc9192e9f9392d49e16ab)
(br 92
(k 8 12 0x1f4bd25c26a9f2c64e91a7462a6a8589d93a94a3a1691d248da6a93a173709fce63629cc54d64612f3f162af93890adf3f9b994618f63989ca95161630b4dd270b1213278a92144493ce54b5f4796f42caca6a48559b7c9d3e2b29ac54c15789f1a662abe162a322cae4453f6f0a5458a322c3891a7b47d1e7e4d451b15ff2b2129c8fd1fb659f8fd4fca594834d1e2c55e1c4fd1f4a12353f2b8a858ca53918a94a6f5b1621a68f52d1e3627d3f1460f6b15793f212a0ac3354fc54564814fb0457d1e4fa964e57cadcd4a3c9e474f)
(br 80
(k 7 11 0x1bd5620d3f2714a4fc6c9495b9a93f96c8c3fa36564accd646246ab27e9f371321bc53a7d0b5294748c4693f15216a5559472b055a34539569f2c49fb0e5612b4f94753dfa51e6b1514e558a761a96363fc9f25b892769fa735f25b5111a9699b359192390895cde1749)
(k 8 14 0x14acd4e49aa732311ba3ca44fd32528bd29428e7e99328a52aca33bc9c8a91526b2d4fe4607b4fabca31321ad1aab1235593e8309f5594acb938af04fce6b6a3a5aab294bd8dd3c14aaf0c240aaca7918af11a4e532ab11a4fa94a78da174913f93a364fe462364fa94a30997ca4652aae9f3711a5e8a3a9a9fa35564c93f3fd2313eaf28c48a16a509938aae922166f14a9f28c4f8de52aae6e49d1509f3d8a39d9175f2bcff53cac2f53e1cc8b579415584ca949693252b041ed3242d4a1cc969ed3e3f52d5055641958bd216a528215c6b88aacee4854d48c1a6b18a8b148ebf470c9486de1a6b1a3cfc9a98aff1a6a08bd4b45ea8f1b283353f4834f12234d622f4af122a515eb18da42235212c646859de9295)))))
(br 98
(br 85
(k 7 10 0xd124f0908b4ac4493a22212714e83991ad1a69ec688d10e6a13361229c6899b0922268cb4f7232224b54922ca70718494f114684f916a7408858de1c53e8b24c9e94e812128d50c547f9164c92f4750b1bc37a9c99508a78892d49da2a5)
(k 8 17 0x752047d2443da743f5828aa2c48cfa24d2aaf13a274cb122939da9c84909344a79187129cda42445b4449a54459ac388d645ae5828d1095055e122931cc8b53b4c66891c24e61cd4e424378a63fa9d960e29f94e6d06d1c4732eb0516a1049abc6f4687f1bcf611ab94f929978a4c5616204c18e8f751d378d8cb4dcb925a6f8883dabc4fa2cfa32c48a4c7b23611b4d8aa2c25f151031d27d161e526a111646c6f34d391a727a688b9bc454e4a5111a651c9da2a512a3b87324c7b0f68ecec3fa849692da592f9cc8d4e4451d1278e91651cdc3b92240a7445c2d4a990f645a161ed2d91846a2caca7c45a94a78a814e818aa2ee222a8b14a91a6522848a507b4aa6f092642352639916a788a82bd))
(br 104
(k 8 14 0x4442ce22a7053b0d66a12e41553224c49b4ca1204498f6991424c93b3d92ec3538445fa4ba7d72246d325d6234d271fa859ec9ac8c22e5a9755a5449d5644455cfcf64d53d28f3f08f5c9331d0995393f8493f5cc452e17c96d7c4fae49aa5aab918992843590b4585d1c49549ae5828d24684a4e8592355849a16b15991149d0b12e46a7d72cd25a8e92f25e9fa8e94b4e3626a4fda72d8888e95b51cfb2f29a56e3a96cfe421a7475351d33466cb616334b31669fcb54d23a699479fc864ea5)
(br 92
(br 133
(k 6 7 0xaca8f2116660c9c234715894522b4924e8acd53f091160a5afc9d1e57c9724f374f94929b214d65ec3)
(k 8 13 0x17d4a4fa2c57916a714ac327e60a225264613f27e2260cf5491c62b0904fd3c57a9d1a3052f6188893d60c552313a669c61228e22c7b5391e22d3e57a36373517a12f7727d0229d2f14e9f0a746b0d422358225ea714ebd29e9f296c30b3a793e52d87298d8428851e54a2951a29425d4a46dc503498e846a8446b051b848974fc4251a4a94e9f06f27d26214790f245a5d4ea513f4bb0e22fd0a3c54b38491d608a6c841549f538a727d86c109f24c8d60a2b09af8a751c9a967090952748d4fb069e2354753cb095588ad60f697a3c241ad3e2bb0e7e213152cca7d2ca70c1499666f57c9c4555e1f47328c1f8ee84a4c338d6a725d6253d2f13a8b23c21582a725d8651cf706b22ebe4ec8b97a9c4b86b5191147916c311545835a8c9e47d3d4ad3))
(br 80
(k 8 13 0x45466ce49f9654fc8491554ebb479093f534c1a08c14fd1b9cc9c939152ce12579ee48461c565f0b24693939506363052384cd49a9274fc9a9831ba09159cbf4919238487128c8494eb130e2a25c9f95e61a94618fe6692652acc14eab10ac35293f335671b0ab8e8ab4693e14b3f32587157e8c32b6b3055a353e29453a35871525a84c8e6a2ccab25a84cdc5364284cbc42bde17491398a9158491b213159a87fa7ea0a149cc55fa4fc24c9faad3e619624e93f3051b090932149d23582a6d064f3d)
(k 8 13 0xa54fd234549f84fb04b18ac2452e368a860de61335282428b35353f16f9ba7ec1888813062afd13997a7e4bc27d8258c262a4be46d327e13faca8e910c928ebe9f8af469864fb04b184824ebe57b04b346e832712d538fa8da1626b2314e3eab3155e9352731b14f1542c9ba170914e4561371408a7236c34245e94ad322a61a130b48a8214ac327f2d12e51d4a8aaf42954d9795e7b953b7c2e424550906d2152617d4e849864cb4c4c98684c2d6349))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part8 : ClosedState 218 (0x200402001800020000000000000000000000, 0x2000000000000000000000201ffe008000000000000000000000000) :=
(br 102
(br 87
(k 6 9 0x2168b112a3202918f69b2260de91a064a9d11229301495364ac95d250949542c9081a0a4a495014eaf4404ea4e9ea20cb51bc7aa5647408814d86f1eb0944a7c22e5689a022764aa5)
(k 8 14 0xf516e4385ba74af6f1ea1f56f5b16e438b7ad9eb4f2de4053785cbc324325129b274fa2ac44a6da217a5288555a6d6b1f29e7a906438656488510c872254a0bd326a7014dc85d3c4450e54d4144c7d3626c9ac9cb94e9bc858de4d4ee438b55287b4eb3ca487e9ec9d27c9b95a0233ca5a7c9b282fd1424f8cf4dd2433d43359292b2248729495a7c4fa6d6a20c8fa949b2929ba464884da156a44457524f249d011fb3741a7da2f7125345fa858be10c371dc1bea68106537b25421c4858debd4e8a7c9497c04fd528870e26f4d8a3cfca0c7d6e0e3494ac4eae45290b5082bcdc6f4dc941bd370167a2c136cf21d4244867a85166888933c9f5a8d11c49b0815ab244493621c7b6482d9f562a1a48cf136b58e8a52c4b753c7e96f1f1a2225155b9fa8fa7d06a3))
(br 138
(k 8 12 0xb529e5bcf54113da0cd46196a2f56e13b5aa7cc35066a27c5c93f50b0dfb491fa50509aaada2b25bc267a15b51d4ba0cf66a5041fb6f5067b3b1095056f3f51e931329a8e9fa27f1115993a6aa393597c267a0c35b9fb3f30e5b9fb4f16347a48af4748888b2bd7b3513e58a3a5eadc9fa9e296524fd4f88bf5732b0a51f69a30258cf6463f6523249daf50b17ab15068e5a54719230d421f4bd58ced418f8b120450902b516a2e450902b53ed3427e9e53d1f6194f97bf44898258a5ebd9593d27a61a94a09638fa5ebd9ac64a096d29a5ecee3e27b2717a5bd067f01)
(br 147
(br 149
(k 7 11 0x51c4d95cb7a3e6711f1bc9f3696c53aaaa287aa54a72e6a69fdcc9aa3251cb724abd0bd2668eb5a094727a4f68f0913f2be8f413e94796973acd2c566e6a59733f96550451dad9e111c58bd464b9516d765a78b5b3e7e61d8b0fe9fe3edf3727e53c50d4e3e27deeab)
(br 159
(k 7 11 0x13a8317c80a4a3d525649a25a96f1f33c17c83a385f344b116ac92b86b13d6e1a33d13241c7d3e2d51d67a8c2d49bb0e7a141b5cdda21873d0b15094ad18996d4f51d17b41088a7d7a52b46020ba5b9b49bc743b89f68a0e4a25440592b50b12dc9f9ec2441c945b93ed17a9fca089f41a262651d19f4180899325ea5045fe8e67d2e4aaf)
(k 8 13 0x25210a48ab33d918a724525a6a7ca29faa68a7536472f0a744c53abc515418f8a3a9cfe274a7578a54453e838c853aacb523e6714e618a730d068e9fd418094133d1f23e51d41a79fcaf9289f47c8323e9786f6799c4dae62949f4189fa59fc80a32a5906a368d4ca089f137b1b0c12b81b5a8f419e94d09f5aabd722d4996887e97ab90af296cfa098697cf44c92f2a697cb54a5e96ad18989f2b2aace42457b6104fa869a16ac327e7a5ed445a9694e97a7e94b19f4754d4f4116a2827e97a9f41932d19289eb249ea65090ab4be7a96b4468c95eb35)))
(br 156
(k 8 15 0x56c5ed060230c91cf4a7af452a471d92892b24c37acfc9ba8e27ebd30e0224696d1d3f53ca7c764a324917ad24a48a34f890c954167aa233e8e4ed473d450549968f5a689f5ecae9e404bd4ac7ad3c4e89f5ea572517b4113ac39fadc3e942608b907da4d3ca4b0d4a3d47a9b4a4a427d5a83ed3ca3c94c314280ad67a4dd4f4bd4d19e4beaa52c853a083524a4aa7255055e4854967d1c4f9215259f372832f16fb9925559062a76f9585c94b6f1f6934f5ec6492a0223a2ac928fb195ed3c7a8f5a7cbc7a9574729e5ccde9251d2f90c2c8c8bd9285e99eadc945854542d7aa094167c65493d54d4b68e25b134649692d27586f5979550bdb0a77253d67f35)
(br 66
(br 63
(k 7 11 0x8914aa1254b106d3d8f5465254f4fd95b244a8debd192324ba284c97e89b254b15e85d142fd2089f0f658a849b36a3a8117a2849526cda28c95418bd8e9945b87ea4337378528debd0a51bcb19eb0d069d)
(br 51
(k 8 14 0x17227a94c918c5b0f74594e4d9355ccdc2e94a648a99fa9aa9c7eab08614c1fb3b239ec3b53a166f11953c8ca996914f23a490b7aa56256b724a95bf5512564ad6f5b2829da6e95dbc68c2cdf4f1626496e0bd5cc84b7d266e3f4b742c2a9ecde4844c92abd2c437a749a8fd52962b92dd062e4a114292bf50b2dc8c899495fa4dbdc38ad5571f13521c21add2fad8fd224b58f92f282871ea43cd48fadedf3f0b79583e90245a949d2d93d4ac92a574f37a46cf)
(k 8 16 0xde20caba3a769bc2c8c9025089968bf461a82b709e2dcde892164dad420caba48ab958fd42c8caa2a08b79ea6e2e44ec66576f37d3c344c9808a5324fa324ab14ebd15637a744e8ab539c480a92275495cc2edf2f08717c2e9496493e6e3f4b726cb63f4decf28e1364f4387551d6e2945096a871dd9e2fcfc9e9728084f1fa8b538a0c04ee22c7ea0c7b1fa1724fb7a02485499ba1c55906778f94d275355250126a64cac27a8ca1c8b9b97741c7cbe1a2fd16a509194e877464bd55cd44f47d20da22c5014ea941c4b64da049a9214d66f111374be325666b234f94129691d2426e6f211599acad0167bdc5a9925b8a5325361924fc64b72e8b72e4fa2e4a1325fa142fd1365b909225fac94c86514f5bae63a23e5f192588fc2c63eb727d06a3)))
(br 39
(k 8 13 0x1a22464abd2741b54a2445294f2f14eaf1069f5e85eabccf4bd4f4e901484d108b68cf46d0a5448a545922bd23c6452895609354e8a09a32f25ea733d1651bf45293a52535928a5274f54053713a809499bb3ca4d3d163d422e5f191357bc945cd3d5f0b14a5892b4d67a519214d5093459e26b3d33dee3249aaf43d962d11932b13aa8a6acfa387aa74a5324929a252992fd24a688c37acd67e294d10aebd32452a46649eb3f14a64cae9e7f0b6224a39b88e962a50de9d163476793e17a52c94d122cc92acf59f90b1565e9eb492a2a0a925e9a27acfc244b1528b94ecae9eb7)
(k 7 12 0xab17ccf27cc10be6793eb50be678b54f96c4090e4886f2dc3b51ca096295d3d4e3448111944af44747140ad53e48490a83353f52a5353544c3ec950124a7aa02a9a5690c749aa423888c9757a834e9fc4a93a19e7d19e9d8c84ca95fa264d133c41a7d6e2d45ab241954a4756ad13fa8c64a924057a12b3d494f59a848b249f2949aa748496a304715387192a02bd8c94f1eb2f24b530f592cd616af)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part9 : ClosedState 218 (0x402001800020000000000000000000000, 0x2000000000000000000200201ffe008000000000000000000000000) :=
(br 87
(br 92
(k 8 15 0x4d4379ec8b4ac8592f42c859ed16a111642c7b1d419a7140a2d42b5093ae8a11c491282489d4939a9251d48908392a4e429d1fa49d4b8592645a5418d0b3f4fa3f5490ab21284790831bcfa8192a123f49a9c41d469928ab214e842c893f4ba6f1967e83792e7e976167d4a821a0c8102ea0632204e34b1032b14b4fe0e409ec408861a43c97506318f70b5aa7c25cfa49cde2587d1bc4b0de409223e94e71a58328fa3f4a638a4c9f0714992ca7212538fa97222408e2259be56424a70fa52d4e8313a5389313aa72a9bcf606f4987b489c51624c93a0c970f68b42616bd)
(br 78
(k 8 14 0xa74e49b272244ba9509b4092212d919a51d244e3250f22125ac4c7ea9d120f6a724ab538c644492a2056a53a4a4c91d10253a0c979364a9bce3010fa378fe26a1964f2525e90c64e214f9faa7254bc92c1c4e67a1c64a495358cc4cf624e8c87f0e33549d5f9296c52d43928933de32494ff230259ec5b9389e6f958a50f54964e830e26f1278984aa04910baa116a4e4de7192d2e1624637c9437a5536cf06f227094084da041fc9b40a8424e4224e6a1f4831bd021bd7a719290b1422847d40c95ea2f427ca590c9602cd0fe418a126a4a9c4ea48c830e23d9063c8f5021027d1027e8814d4e3094f8553f54a1c47725d32cb)
(k 8 13 0xa726442d2a528714f932b53244da1614e651c632bd0b52f4c14a8bd296322d4c980c542649f5a92a07d85c6485a557a970e23e92e4f94a28c9f7ab3432d4a1826f106379f52a284710c67d24b1d5a86d2949126c10c9b3e8e24ac957a2d4539921fc9f5a91c958c18582f53727b19bc3d9966097a830e229452cf512295ea41cf54f52a1924c954713ed2c7a48541227092427ba974907120e6f20d4222d4a1dc7d4f86793e6f07137af537250ba419464d93ef566831ad495a96112b51f61645936bd0e22f4c69927d2f530daa49025091549c99049cfd3c902999eb0440b3d2a2847d1369f136c91421e52a494e299092c74e24a8c927c4fa5cfa815a9190d285a449a92a4662aa11329cc844a8a38aa054a20437a1624ea5c2c7b4183dc953620d131fb490a1cae7ea4a6b2564865a042b9753ea116a4592532a959b29)))
(br 147
(br 81
(k 8 12 0x13b4ac9714a3e96a5454ecf10a5296a4754e7f16a688faa589595a7c4b853d7cb11a2a53f89112a669ed2b4f92b3f43da0d9f530b73593616a6695c15d367f0ae53a0d9e19f4b1ac2d47d35cad3e334b716e2b97c4ad6e2b9fc5292a15cb69583f9f536cf32cdc6784f1fccfb587f1ea68c7c9a8a51f5a33d0b568cdd199d8d112d1f54ef5466972914e1fc811ed2b5a841bd45bc0532494b727c929ea5b93f09668b51f451d5954e4a4d54e7b0a7474f615d254dcb72b0ae2da6d9e9d1066892b849234e8b516a7b5285b10a4197c4f5b85a94b25225191dd9706b5a95c3d96a2d4a568cec3e8815a8b52547d4bcad3eb9)
(br 63
(br 148
(k 6 11 0x4d430e76a58c116a529f2a19a861a554b9fcf48593fa090b8496a53996205212e94153ca732e72f54643e9225085d5296a608714d8a12c4a9a9ef51062ea94b585848974c120696d1)
(br 64
(k 8 14 0x19aa116c970da4bc243892a22471254ce2f541809bc2a8572c912678714053eb517a4f9f2a70de24a8c9bcf66588ec242f67644c95959bc6793e8ead4b76f1091bd3a2c50b5e85d2f56a5049b4ad0b232c110a608c19da5685b446793e85ad444d9695a9ebe294b519628612539a2b12969c8b0c95019ac2cda2d4b9a9eafa429f9a24327695a96f98ecdc4a9825e8a527d014f44fbd44ea7a5e8be955a8bd1969f2c4f923280c754e24c5aa7c912944894a3b13e6b0de3ca6da3451ea68a0253d5f4dc7613e4aa026f3584bc7d01017b795a64b1faf92e57e6f3b12f6b09f9b92ecbb192533cbd29441d195e87b32d9e4f8ec20e9f33da233e4b5913e33c66a7cd6584b0d04a7494f665c069753)
(br 78
(br 169
(k 7 11 0xf54ac9b2f42bac4c31627b16a29d7a2d59e14c6b1ed865d202349016683b0e27b26c4855138c944dc057a07192a031d20c9b0e28ca027b6189b2327a9ed9e6f121449213e8b11f64a7a8a72d44db0c379ee02a5)
(br 155
(k 7 14 0x1191262b8a54fa0c8ca0290c7447525464ba5b8c12431d379ac12a80b0cc19e9122d480b0d259a889496422df655052552ca58ccec589866794a33cc14987118649b04de2d4c32c437a94939da6cc98ae8a761a594b80892a034b9ac2c92884adcb1c8e321433d4966acb0b724edeb9a9e125c1d7c84a3373218afa4cb71bcb9987b5d74b64d57315935e0e972b)
(k 8 15 0xfb01203390fa44d016194e84cf4528d251c5ecece22dc932956252c7b50c94b1a8e5ed7324b7f18692d7e7628e5bb2ccfa1c84604939e869334911968596ea19296b151619f244e835f1f34758e0214b25196a77acd48997a4956e495869d8494ba9f2dcd62f4cf17a91a4ca514ac34d86794ab52470930cf73f0de16e5d27cafa4c38893609bc3e0cc24cfa5a96c509bcaf2b2d624cc3286cb41895a869f24d2e1019e9ea4f4f51eb7f50e4a8ccec8383e8e2509bcb5af92e4a8bd3e4b189cac5893e1f4a15b94716f43908b727c80b0e6acb2d87aa7a57e4a8ccec5ba8e2dc9f3d66a4bb2ec76f2a216295304a77c853af43e8c3506aa52c86322146f2d46596ea77a8a5cf54318653c85354fe0345)))
(k 6 12 0xa113f485264888592eb16880a26d92a4268a4c6f50b3418c5b1bd2e0fa85ac52624c6f4daf42dcb62425da58939583e8dea105da5b46164da94295091b42e94b3d6194e19c8528471304de95))))
(br 75
(k 8 13 0x9d23a3896c95a6e4de3a4b18d4724a688d665a162268cca47ea74963446b42cc72f125464d1388d17e9013d513858a1c954b44d479faac2c4c34e97244d232274728e26e028ca275317a4ea5b4b05ba3d0d562acb0a027aa8683d2d3b13652d011332b44d57479f93c5899210753618cb275321ad56178c326c7c9454de1621681162b93197ebe18c4c8b642cbeaba3c7c2f68e2752630e3e1333913747e562d98c96172630c64ea64d622ac913ac38590b11d92a268c9c416a9938c7d5616b1f3248092a408cebd2168faad366f12a174fa0eac14e911345560fa55902b50b635a5452cd6859092429a987251271995a74e2254b50860a6936589914cb585a04224773592b85aac8e2f4952d4c69f)
(k 8 13 0x9920d3a265567726c5c956928b995d1c4c8a548d3a3d85ac8d362df190c3a9a970155868a6b4b48d4f2f156418ee1ec4e95677156832b87b26ebe53c7c15d7294a6e3da5632d2b8f94134525464cb42e5e5f038a74ae284950be2948133a759652d258592925433892d2d2b2da74f61c47b2149d05ccae122e5a26749936cf1369184cad47ba58a51ec52e0f0b4187b4650b48d2b26a466474b558ac90991aac5aa4a68a523d8d14dcab4294158519172d17e85cc249ab0c9aad4d138d2c6895952e4a3896a4a8b54e866b45092d572137594d5572b2d892a6f0b1ac42879216565b216830cd41aac869f))))
(br 123
(br 85
(k 8 13 0x85ae49694a918a8ac2719aa4325122389722f535122c9296df190852951d8c89930d37012167e892bf433c2e5629c29e7291274b50e29713a3f50a5294e938c8618b552c66023f12597871404bd99b234d9fa0a15cc749b95cfc4a93a274bd42836a549d4b925668a517238a5466a84990a1428ee4bb0c284b9ad94595a9c97a6e4d51d9f9639ec95fa2949d2d6b1a5e516562e55d5ad2b58e9a91a1429cc37ea5e3210a40af461a5c5ab35371f0ee4957a2d49d215018c91917a5c99b1f19a40cadfa4dc774652b85842af44390ab5335369f)
(br 92
(k 8 12 0x41c4860e8fa2ccb12f27ccf91884aee9799f23a5cac4855f25e5e8f8a512652a759617a529268517a8f94313a932053e974e65606b4b916bd2954f14a5a88324c38a2d3acf13a2d497918974094a9fa5c642f4856884094b4b8c861d2452a2ccb8f91d47c2d8a18e9029f142a595bf45ea9aa2a728e8a2d265225cb54a65e27c42a3a25d7b494e64a272494b54253e9795845cbc9f116a392624c814fa5e430b)
(br 78
(k 8 15 0x197092468e8859088584b3cc323e244715e94342c83a0d9e22c4fa5ca595d53c9f33edf433f6561292861343282fd9f89794b85986a127361143419a8b184ba6e5f350cf4dd0d2b143418774bc2e43250978f8a74964652d099a8850f661ce43058640a5d3612f1f7ecf452e6e29c4be1252b2c4ba6e425395048e9c64abd0e22949312645cdd25a5a72cf9594b2736313e67aab092c2a0d166a26aa3d4ca30ca9cb3c32ac6a590c6497a3e91a4a10252c7d233f94510a1967f4bc7c3da97239a9234dd2f4e54511f4bd97218c8a509797b0d3701)
(br 148
(k 7 10 0xb152c48c64a5b4458885b2516106991e5820c19ac8d0ba5a54958c1a593542d2a30d361c532b507f5292b3f67a0fea126a7ea169592ce45887ea9c7d4093d26485a7d6a9729632d239c9099a89a9245d09f8fbf6922944ba2c7ea874b216a19fb2b2565459e5a9222464ba6d4358d244ad3e85cd64a24b2b23f3526c9b9064bc9fa5c2da2cd)
(k 8 17 0x25a58696f91a3351372127e4fe86a8a6a68c8c2f8f94d4fe2959f0b19a4b9fa9a8cf85cac6689ecfd6d475163351d4953d6585ea5ccd4dc7c19e9326c444be975e9391a265d2d4b1919e4f8f217b194ad221dc9f3041c53eb52d93714b2b0db2516b1d233233f8c127a8cb267247ca5a5652d2b22cbe21d9f2f2124c94a7ebe4b10bd3f8a12548726c8b67a330b1193f656859369f17b1d16a29cca44453af4b5688b142cfd2227ccf52a4f51d80d144ad46b187fa58959fc95a12cf23d4d0a2545b42ccb26e26e5b4fe562f51665a165f17a5149916c8b388d12545b319371f0b68596242c9b5e8bd499fc85a7d2e4dd231518e951a0c7ca2a829b9379193748e22d113697a468ec045292e4d86526c85cad9e4fd3588c959a81)))))
(br 159
(br 75
(k 8 15 0x3445309d6196a6896d2b22c8e9a295a5e88932589924308eae6126891641c4a52192cad3a4fa4c8990e1f899424d1405259791f618689ad1f4fcd44f9869584a97ab93598c8e937afade444c9358506bf1d49892a1268a4d114f909149849a28aa4cc92825467a27cab10ab968c965e16cab13a5c8b64310e34499559ac3463a4ec55a2e5e9389899494d11a31d0b988b0c68a5630c99345569f8fbf427d0230d3a9b887274d67f2124a8589fd865e892a02bd23ec34e85316c44c7c48e122c5a2439fd024052b20295d1c8e9ac689860d244a1c755ac7d569b)
(br 81
(k 8 12 0x20cfa9516b011a24f51d80a147e9a2459924d56acd20252e4a26e0e10621e96cf0a57e99a8e9fe263f63f531fa918cd4b4fdad8d147696294cd2dc4f6da8123a47502254ae4fbf6573709ecd52a3e9fa545353f6722dcfd8a848bd4d112540a6a4dad47e8fd95a859b290719a96e214794d9257e88b2644cad4a1608671ecb126a8366a748f8d6334856891644c50cae1213ab71a25aa7e6a1a31f11595a7c88a95fab9)
(k 8 13 0x52c048507b52b348319e47c52c4cff530be388ae9fb2b41d2a1929520f152d850b3507418712dc4abf52fa5ca457e564aa3e61869224c3294cf1c49b5a85747c619c47f33d069d10e61926186751ec934e84994b2b14a41c7dfa404c320d6eb914a4e97233c61adeda19a7f17ebe5051d7e9534745bcae262936d474cd19a42a3afd8fcdc92a262428aa4e5651c9e254c923a4e97e3e102389418aa4c2e9131f7e85712ba3c4d6eab)))
(k 8 14 0x11916c5b8f67f48c4b6be2755f16e5895cff2b1092d4d64d484c66562dc8b26a5b87e204b72bcacfe1fd3f372321ad6e4656a46496add9e0a58ecdc571096694a811253d63a8ca74fe5451919b3526a8cc5494cb6474f08b6793e4852b8a9212dd194e9730724a809a24747d2129d8c9250a564c65fb2f0b922d4e24b29345264acd19a894ad47d08b538d61ac771e526bd2129d8c9193d492ad25cdbc96a43772523052d809eb5b4dc4e9730785949345150ab204b968c945bd7a26e5caf52664c65fa324c32323f5a2930c37e996858b63f1861869d2e616465fa6faf89d24c274d649c64b6a928a85cb464a172938cbf492a330b12b3589312b929adfa27a938c8892a71985cdc2e49d8ca17074f93532d234acadc2c6692a5a8b624cb10fa5aafe9f4ec1c9aa32b787c9bcb10dec328e2685cdcfe97)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part10 : ClosedState 218 (0x412001800000000000000000000000000, 0x2000000000000000000000201ffe008020000000000000000000000) :=
(br 87
(br 85
(br 143
(k 7 11 0x33424af43892b256718a8a17e8a11c4fd648892ba8aa7e715e8716690127e830f5469227114a895ba2c5292a66a64406c6a9832e6b539089ad3d4d504628bda0d4e4e27452a46bd09f93b1493af691ade7f25)
(br 123
(k 6 8 0x65a8448596950fd1c612a0b1448ce248c4a8a54787123d036f62850a42a53152f65c949092193862c964701)
(k 8 13 0xb75645862b231234f925404336469fa7c9c629424a8c519b23116c980cbc94a2692a033f11d11e50c956e9a84851e45adcc99f92b13ef54f44fec6b5c04628bd47c947da4a8097a95938952246599b3511e44916c997844a6b3f2569e9125e8bd4ac9e276f1ea7d8952f64a97a26274bd264474915ec9438902c50fb2058a1f6309e4715ea243c925388408e28abed8a959f8bd1024dbd44697a40b142058a245211c57a8911e3888162a56560be8d1131c57a8910162a5516930931de26959ea29b25b1a9652c62b34a5c942045ea54892846696e8b5358b34e5715a7838a7c4192a3353e4cbd4629323152f56672a0c042de9a27d7b2f69e2834fa592d272a097b4fa9c9417b253bc4ca09454e541535ea534a0af44eade6497b5392cae4f0b)))
(br 78
(k 8 15 0x113227355041f509388a795895838a727f418fd844ad4f174b7408a0bf5223f47d9418994e8162884ac52a2123f8ee42502c92c4b750cf494891b34cf24cd3a7a3e06f2827d4a6168e8c591d3d3d1625293e27cdf1f4192a53bd45b96116c4f8ef0b33c26cb729e39bf502c93e8bd4a89f0c93e87d1bcee0fab74d87949906bca058a20c1f5a6b70fdacaf42729fa0d9e5eac45b97b213884ba04488fa2a8ba1dc4d26c5540b24c512b3b86f0e6814dadd43251f6539323144f9f44cbd6baa08348e2c52566a1023ca9469adc39902c912a38af64a324892567a3144ee4a9ea6b2347c9b7b85bc94a73ee421e4cd14e7d87d1564ac911a6294e1bce250496a42fb44af46698a9f071264894b6164ee3ad30fb448d33e92a3ed3ea3b783ed3c5293ecd2269eb268b01)
(br 148
(k 8 15 0x12d69a548d25a4b66a7e885a468ea7b2d454fd46a847e87ea05214a9217a8fd23d42a504fa851a1f4a152adc2051a234929f6834a89a8775b9028d1029550b3c8ea124a94a28284d842d8fb398994a94aa19eb04425823ec5b5f7151ea95c24e211d95c55021bc7da12c10fa814a86d15d93a2b3548c7d91545a05421834122c4ad1338c2446a4a23612a15b8419f653c9c7dc5453b0447a854ac512165a9212e995886f22c512958acd)
(br 71
(k 8 14 0x2bb01504504975ea64fb2832b0c52f4959ec24142a5628a1142a5648990f24a9c4b15e8c512ebd7b85bb14952f612314c91c45296ea17ec94958b74969610671132539f7011424497ac9282cd93c4c53d4a5e8afd3e9652cd317b09142fb9f853b144f4a57d87129697019394b197134065f1524a52d3b1965ba86ba32dea4acf54a8791049dd74b1106712543ed5da5a77015e8f566c84699925e89fc553d11520d62cb4a8c9046bed4acd8082c48366c85eb450bda0a3a9082f6432b44c85c1c69a3a92cbe9641c92bec649f7139f92b485ee254a741d1316250850a958a25c39848a94f6d320e8326d7b25161929064954a14ea56288366bd64f53)
(k 7 14 0x1f48ea1624a699f51d909faa514a425214a8a746ac449c9524e8d58b3c8f89ea55eac124ec911f49c794cb347e92524a83938928a793a8592c52468992358895a464bcfb2d889a650958a567a21253ac4c119b210a7cb53d60993277a88a92f899138ea34c933602454fd15152979265094acf4224992547d27b2393837962cd90bd48e99a64c050345)))))
(br 85
(br 123
(k 8 13 0xa090964cf44f49d3f592a1135848a5132818e95991b14529925e890a5a9b2345ebf4a6a83274a89b3f52707742916a532c215fa93b25424dd3f49c91a5f5113a22d9a13a66d864e132cda8cd4286ba53d4d93873a8cf449e9a275334162c7c4d55927f213893f49c9f07727e4e49e3e6f509624840ee8522e3ea1528a16589329523246566c290922715e93548d5909399c1dccea514f9c89fa5d653a812164f51d958fd5191d4248fd653aa124e9aab34162c94bdaa647a7e4f94f494bd978c349449e4a64cbe42137a0a7e25d869b2342966a266826682b90e4fa2ccd9fb14acac2a893e324c5a98b5d4e6e23a5ec967e5ae83278f8a712fa5a7f2547453af4cd3264701)
(br 105
(k 8 13 0x2c62abd5352d4bc61a473f12784a822454144cf496923978bd295239f91d42e4ed127a8e91d38a827ea722345ea9b2f0a6d3e5e818a9159f89e93aa793b1452e5a8591d2f52d918c516248af42f5a2a0bf429f4968a832d4865e4bd239f8b7242bd242589324b59254d7a950915e94ad1099295a2a093ac593c949690b4be4a4be3a4b52f91853a747723c4a8712954e92b243892b2754ec59392f90bd4b7a96a98854769e2f4c909d8eade7e4f89aa2a2f65b4f4fe4613f4b54c272c527d3a469395ed3e1701)
(br 147
(k 8 15 0x126bd04a9e64a4e60222495b792b539264ca749ea4a809266197a851a23b8de1bd7a5054354d2b628d12652b5bc7c26d3a404da405255e889a0471628712645ea14ef2f09b214de4046f618812647a9fa7162a7c9791e8f93e265ea254215f623d4f0110a4e89b4892b2525e3791ed15e93f47c4ae3e6f0de9f618952f44a97aa712b092027a9b592972566694a2358a344c94a8c5242573b8d120268c94accac4956e2bdbc9e11ac51534ada2254c5619626495c2559224a95b458a9312b1a3532bdbd1e12ac519254d8b130d162c965e10191b14c34f82fb14c913f3ba56b718a4ca3a5292ec327e3ea3)
(k 8 14 0x9f125648bd46864c95fa4953785cbc44e6a4ad25485922b3135b92544c929018ab248d13242912b7b78669c4455212428aa4a8ecbce2bd2268ab15264b5255052b28231581928cd68dec4694d4a93538afa29b2b30cbdb09292033596d3c8e98a324718a90a8909e9121c656a0c55029f2de3e274c923e80b344498664bf4112935ea3447ac62f45eb44c38fa6d2f3f242314c33444a98a255a24ea3b25898c9052b451223542b70e2225a2c5958c9212295a292adc8091549b16464ac8104a93b3f4058b234f8c93151e1257eb249594a346263249384889a7b09505018ab165e324cd234958ee22516b712b4699a61c545bc844c89f929a261bf63ea3))))
(br 94
(br 78
(k 8 14 0x3da6e89c249ca44848924890958a5414e5bcf6260a5b0a6427eb252a9cf74e64649e3e1ee2654a53c999fc7d23968a1c9d3f276a9d44388a9d45332d2b2b48c130c9993cf63a24e7da9c61ab29caba4d2b29590c044c8d20b752a64692689b1ee5ba951d2c89b1352213669244b14a88b2dc9b29c91927539a45654b4fe031d244e32513d93a3e5664a5643b94a9f8692964f2524e9f9514cc7493a4a29e4648c5529533398092344c698a734c944feb223f27a8c74e2c5)
(br 155
(k 8 13 0xa706f3054a58a6c4acb1295266194e4da3c9594358c6347d2b4d8853ec3f8bf2b5391d48d62286fb13d8ed2d0b125498c124a9e9e6b32b29e4f5f7234f9cc1e43f656859cd3e09f939cd4e0994f9cc8f0934f94e8d4d89f26d86f70fe8587f255623dcfb4ad4e08360a94b14d8afc9cfb0ce29a6c419364aac44192a9f3983fa16c30d152a6d1e9708d4f86f08537a3c0c26f2653647a9425c858f89327ce647a9dee4752547c9b23c47a268fadc7da7e7e8b)
(k 8 14 0xa714f2724e9f23a918b724648d2a9f3de934f12e48d3e48d4f2f25e91a4e53bec25668a9cb793c4c5ba029c8a79e8a5264c942c24f0b52b4493a7e712c64a0e24fe03278993f1172f25e939c4b18a8a5c9d2f1a67babb3b4fc6992b93a729d88b2dc3f916a52c6960d2a55d67f259095113e388f725d6290a5425ed34fd2724f078eb468a3250b2729390a4d89b8091321136b125624b3b0d14b8e72b93a9ea68f)))
(br 91
(br 105
(k 7 10 0x23a93b442652768c1d0125a42e4e90bd4a524e6492141c92a570b49d4a8f24e959277a92748491a1642e4ed152ca427e95c86b629f2349d4e12b91a9e7a1f49109fb0ac44fec27114b9394795a7f21929232428b04ca3c9f93c2e029d)
(br 147
(k 8 15 0x4fcdc4f8ee7f09f9ba4c1ccee4dcabaf67f4fa0c4c8ee4f8b12747709d92a7d2613c899dc9f6189333c4f2267709d92a7ce74b04ed647f11a9f1624fd3ce6584cf29e73a58cd14f12d68a4b4d5888d508a162cdc68d147a98a3264a9d2d8c3d2d3706f52d3aa289f13e3fb166e7361cac2848f93750b042169f1dd830146846a7d1f4a58a304c919345428cf29c92a024dc36a3aa1c959e4f2be8fcac8f9dd3a9b1374a67e16cee107254f907494accdc41a6e83a4acf2f71f4d867c944f99e5b0b76f0b7450ca31881b782f89f6f9f94111309494d1678794fcde56a3)
(k 8 13 0x4c94ad113ac148462c543f58a5289d64c946093a80a4a90c1c4193a19a67a266f1f052cad1f9b8a5478c5405252353b1307144e562272b9188948c4093f5b2b29090a3459a44d599c88ea4afd40cae6e23f5b0d11e47727271b99499ba472b948adcdc45c1c7aa7a3d66e4dd3992cad1323e4252595c8d3a47c4fcdd2324648e5214f234e979344cd1eb21253099bcac6693a90a2a899290cb370c564a76568bab96d2129499f2524ab091d2b6b0c954994cfc2526b2532b9fc8c679169fc4c92916899413468b0708b929a21cd091e53e495099f99e2573f89cde96a3)))
(br 88
(br 105
(k 5 7 0x5250724690a044b69261ca49d042922956490994c94d1)
(br 81
(k 7 12 0x2569ec2499106679f442a9c1c53a27cc33ec9433cc34ea845292d4a59ad112683a3a8f864a7b0929e4e0833ee4e96b3442a95a35124e9187d5292d2530926441b459a1f661bd493c953a9b1232665a4a61248d1f7a84a4f7689134ae1281679828d)
(k 8 14 0x817a92920c3eb24cf4a88f0953da7440b3e4a68a6c66849a4a52a0c954e9029f09b4091ea711e0f647a553a0c68f24a4b48347a554a23da2c323e4f94e13a9b13e4aa9dea25423e4a9d12d4a8daa76483d8c647c9425536a71363ca7d9e6882ca7447a9d867327e6793249c9f8494b42d2b242fb47838a74c99284eb3d4219efb4252a12a46b3da2254cf1063d4c933cf68114a42a3c968da735386d0b238a1642a3c859429d0fe8591e4ea958626ea2cb49d19d0914aa1182848a52354ef510247b4423d4a2128eb3c52b0d3b2511a67986669090e3253d4954e8cf494d14250247cfd36972468f9292da8492f2d2948510a67a349d509454a494c1d2312b66a5b1f688509f490a732d26e65a944b90650d272053661a764af7)))
(br 96
(br 82
(k 8 13 0x939279c9637ed847e9ee9384d9b48daaa849394e3ec9951b148f8a342e4e47e5ad10c64b9f66588fa5d86061369fa46bdc37ac61b4ff274d890a3f3f458c51064dcb43191668a3462bf547370fd539320fefb27c4f4fd4e51d7b9a6a722a8b6286d4851d7a9295141fd365193741cf46d4744694b1471f9ebdda2811864b89a24ed32c93949d364844193669c9d4e1644588b2ca6c4da9e021464fbec8b1067b841c9da645a9d8a9d)
(br 83
(k 8 15 0xd30d32ecf44f9a72d04d648fb32cba174f6514f734d3f5f13721c9f8fa26fd0f67d942648c97b9a66d0a17e8a12e8da3ca648aa263f5158f8da12b3dc9d9e44d151b5921ec9b28af728c3cb4c89a3efd4c9943d84fbece6571a249c93d167a2b93227c57265fa8113623a9f24e564f51da2aa60999bcf4ca0974db450221248e8b3d7b848dea48da33d4051d23b5369a1421c9f849220b2359ee9b34d0221c3d90e45bf54247c34b247b21c8b2649f44e020f64c8834fc9c91a4227e4ed37aa748493924f292063a4752724f297e93a284832522546d409fcd30954da5620d02f710620dee3eda645a753ec5)
(k 8 15 0x565091926193345212a2ca484a2b352468a90994b4c95a3e409a34d2564844c93f1f9b93747c2ecf6532d22a10650a129930e2627cc32663efd10748d3e102cf4d89f0f695a3e48d3e5522c91bec12e8a91a5a992564cc252a47c9f264fb13265808d118c8b0554c9944a8c67350a34959094e5233291d11b0915d8fbf6524a4fd23a7ea64919094765223a346127349a353ec51166188b50891bec8b10620cee9962820506fb1359ba3a8fa2c47d2a26d42c307732a65ea23e9f1234fbec418ee32a6449e3e4fb0e029d)))
(br 97
(k 8 16 0x4accf47c958991ed42648c93c8731fca9a867da3d29848fd2124db450a1e49911ea3628a326c7d93cb4a9e0953f9ec5729e3f8e26fb799e2441f4f6a19e8712858b2b4e83c8de7d9cd3f2706b3ec7d8c52429d959bc39a564da7e4ed31360d34ed7e764f87327c1a32d9a93f292d69e98a4fa763ef727e3dc65a5e3e47c7e18445a8491378a8c7c8595992cb53906f4b8809a2633f87f51c9e6e42d4f22a909424182252290b2546242489a27f4bcfc41e3a85a2a25692cfe42d30959375f649064acfb42d4b4b896b249751883a5692c2d2169c9d1e41d2d09a2cbd4891321ec9b7b84d1ee9b4b8f728c974f91324289ce49745c04418fe44a453aa5)
(k 7 10 0x1cc9d454276564952b48e120e27dca62ad31322748f698d150d370c9518e71fa98a30f2990814e89d4cbec9e4247d9362049939a744e9928f91ea311e5193ad39584188339a747db4d3f2726a4c9434f8a127499928a9c9c93cdc4e90293cae3a5452708d458c293a049593e7307b26d2b27e4e9d8f8a324e9ca7646f7))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part11 : ClosedState 218 (0x200402001900000000000000000000000000, 0x2000000000000000000000211ffe008020000000000000000000000) :=
(br 102
(br 145
(k 6 10 0x3fcc524a80cfc3de5e15e7e9b1017f89b9fadc26d35316b6a791129292d1e7ea327e80a6e4fe4a2dcb14bd4f25f0149451cdeb626e5cc95ee9f)
(k 8 14 0x5052d4d52b25e7fa8411e7145a5692ad4496164ad0146ae45252b4956a42cfd5ca7c519364793eb106f26e8f5a9463fc8fa6ca35b89b234b928d3e22ca32348f93e11a9f11b1f51ade9a89216628854188d2f4c5458339372026b47ad447ac5360a4a026b4689f23eee8b5b82351eb511a2183ba34b78f880cbd3720e168b5582356a49d628f24a95a4e9ba7c9398b2f16a1dd571f51a94479474ac7e97238c7eb22949ba3602234b918b6f1731f4f88d2ac4dd1aa508d20d4a9f5b8b52dc9f2953623aaca5288c9c4a51a50b1454e4a88bf44698aa50c580a427b07b5e87b559623ec58c7d4a9b14a295164a499244a555855c7d36b73384c91a23656b7122404714693258855b153e7b20295a4a5263e47e6e20c9b90a95473f))
(br 147
(br 103
(k 6 9 0x1cc39a9c29a569f1622f48d54ce6142c12f49292ab13fa6c26e91b049f90291ac51a2349296c9fa573748d6a4ad2a2d4a5282ac94b2b4963aa3)
(br 145
(k 5 8 0x14f3d1ef4d4744749f53d3c4d94e2aca7a6cbc9b93d97cd42f8a6bd4acaa337c1a8f3f)
(br 159
(k 8 14 0x8e93261a3c506dea3a4a23a71808893baac588892d4a547a6c20cc1b79535cc5f8fa7caca225a91d27d72618b7a268fa02699ac559dc8e91a4fa0d6e1ac7723a5a88346adc7d92b3586b8fa7cc36082f96e4f886a3a0c2fa644952bb7c754aa30a55a852aad36474b14bd465356e30c9b16e892b85730c978aeab0892f906b7b784494a9b16e4c8aea38f99c225325894a2dcbd17a892953e1ea5727c32a948e93eb50b52951141adcb1518bd29a8ea94444ae4094ab11625e90252a7d36222b128c5195c89a6e2d906b712b8896e52a7d867f)
(k 8 13 0x544a3ca5454ac95cd4a8843156a716af7b3a573d2764ae4a6296e20d6a495632d13e27d2f2d92585af44ad4647d2b5a972444b94f8b914e5cc7d2b6194f47c5063f2b5b8628db1f0834296a4bc9b2dcab36a8b190b527ca7b389f29e3259e4a13f6f59e6e2a6c58fd454b4d153405062e4a10fba089a9c50b5ea0ce6254832163890b41af4a5698d32ce6990ba7a0d6e0a14f8de7325614a96d4e3e4665e18c4756a26b3d429354a9cd3ed32a61cc7a9e53e835389f4bc5b8b3ac7373ed3e4de3e730a529e3e978a7aa69dc7ca74fb4d361ea8ca6a7da7c5296e1954ec323e95a6cfe44c4f87f9b87769c7c8f8fe4654f47d3f5313e3d5328ecad46c1))))
(br 66
(br 126
(k 5 9 0x5093f1069f42c51a851267adc47c7b24acf4f822e6ecf53af42dd1211a8b67946b9)
(br 94
(k 8 15 0x1bd1e41a943791a3f83b1829549452c2c319c480ade858fe2b96da6254cf48ce6202951f41d8fa733d885a24449c51626e4495ca8a32929fd0b41a7c9f8fa41912918d311e83528c11c4919cc3b96c44a2c80a461fd4a44a0d3eb71fe479234f84f0e69f3f93733833906711067f235860ca7f3d81cd3eb71c41a506a50b72366ecf45a9c3f8ff20292cfd2f2d83991e3fd1e6e7d92f1ee9f9183f8ae1fd3e5b1114f9c5a61ff6d2451a27c7fa9c5292a7f4187b0f67f15ca507b2b8ff538a53fa0c608961ce462456e88a37029b)
(br 70
(k 8 13 0xb70ee28d1e509fccf1234187f3d8368aeb545a9cf70b12dd421ed4f1f25e60a823066b0b1063da466789abfd3f33d860b645cac8fcd53720c459073f33d235b99c116b93d88b20c14461519068f1421ad1e41adc2ea6a1751e2c48fa888323e22c329aaa935555068c845ade92b952822d6f4116a4dd865c85aa8e27356785ba84990e63ed069f60dbc9ba46418514c88326c9ea64a56082c8a240a94295464ddb56a29d7301)
(br 62
(k 7 12 0x419fc3b8ce41a6c97a6f0b11f88a322269241b4c5193eb127e919622c69a47c20cfe9f11eb123e9bc2d4ab70ba2c8d29f8d39189b1367b0c24d91f698fe9f42d4a67852a7d0b5b8831ec7f93d919cc20c734fadc8f0a218c5147a8d62b516e58841a8c47b4c90c2c58add4ab9)
(k 8 15 0xb71366789f5bad4810c35b93627da611651adc4594629cf6b90893794228972c3a48c316e4941a943b8de528a5618b734d829914e52873464d3288b733ac4538fb564f5a49069188323cd31fc69a9c47a8d4a42d9e23e95d050b25735464cf295820c669a8ccf5c8830ce7f1730b14ad329e8fc65864fd2b28c47e7e771166993e50c2c92a3246696c35056e13260622aca9452b04b913e27ca531ad4424919056a0ec41a7ca3618835288094ac14cb4c2e54614a80ad53e5a587192463053f4ae120761fd06a548e324de0220c8927f0946586a0ade7a5d07f26cd333c995387f34c9b33d6a26c4ae3e97a22d30d32e9ee11ed39ea9586284990baa50ff5293f4ae974d23e9bc2d6e34c418e64cadd626d)))))
(br 165
(br 57
(k 7 15 0x4d49ba6b672e2aca6a7b94116f59a78a72dcab7fcac3f93e2ac95956b52ddff4d0c5116bd30d4e0a795d3c5094eff5b8476deff2834f23a5ed645e94f41848a9d8b192567fbec95a3a465215466a486b33729f2d216ac9ff014f8b753c468c54dd6e9f51b0453a9e404968d34b64a8cd3cf74fc8c22d4e48c4aa163fad48d4f946cf)
(br 81
(k 8 16 0x1565896e6197c7f0d6468c33f98a2d59e475128f14a5a88d1133f0767f5bcac678fe33c8947d4c2199e2aeb52568cb047eae492a569fadcd6294813fa7c5c8fa5298a13ec53593f5b92f23e8e2dcfe7716e3b93e08d35a7c979dc18b2d4748d9797c698d397a6e8f51c4f89f1dd6e6296a7f528c327c4a63b4f1294063b2f6088d2dcfd1167ec759e25eaba7e464753d49420e7a25290ab2b58e9494a51ab7292929499eb144267b3527a2548da4bf67e6119e33c478ca7f5282a8fd32a6427cfe69a9441a3582588c327c51da6a55c8650f68ea5ea5234a714ec314a47a7c4c91a12c5d4492f4fe461ac8f1dc358ef2f52a8eab628a51161026b1dd4aab1139f8653fa922fa356e4f)
(br 69
(k 7 11 0x6f42c4cbdd2b44c47883608ff20c6f2357a0aaa50e28d5ca7c8e9865251a225321827906b52a353eb7097a268e2e49f2029bcbd4f85aac174b75289f6089567a9c2ea4a2e4b7314bd236d2121a3aac55adc92a7a5b9259a9fa9f9f89f2845ca9c8e91a53add9e172b72843f59e5ba9c508a55e91a62a7d8261)
(k 8 12 0x589e4b3a3215ad42056a5897a7f2465287940582304fe83122106a53f9190c28d13c8327e95ac51ec32ce9593e1ed86264b10f29f418c32787fa9f2b1029f09e4fb0c833fa9c5a8891259fd3cee4f94f10644a273f26aac94e528df2b27d86b729e4888911a85a3c235259fa0c11a7f11f2b494d641a656e23c60a0c8593d2c485af4f6792162f4f6910b129506304760ba95224f67f4f8149529ae574f2572f27d4ed31254aeb22e491b16020953796f47cac49490c051f3f08f254f69f5a84951f3f11e2954d37cac5ea7d22ab))))
(br 57
(k 8 15 0xc313e46ae4b10bd4f47e91aa9c7cb5ac7379a8418ba3f6829aa3a990839aa8a848755c88fa85468d1374d53e4dd4ebd2891d3f46d13d95a6e4f66a950d395a6abdac93780b04538a73c8794a93713e51cd51acf0b77f8cf16e9f59e9ea38cf28b195466e304609728d14ebd9ac8c7f87da548fa356a3f48d5c89a8c59ea5a8e93d3e9f6b51fa9aae53e2448d284a329d8644547588619a6a709e256ff2f827b4c9937aaca306f559a69b86f34cc61bcd34dc9eb708b5a98a29ca36185198c53a2d6f4d448418f64a93734d8620c8b5ea9c459224dc8b20d3250adc4b63e4b51d958f709569c7e7a2565b12ad320e6a4d42ea843c8d23a91647502b523a958839aa340829923506bd0839aa566e9f05d3f85f4698620d6e2dc4acdcfb0fe5ba0d3ea3608a70b52366e7da7c4749f9ba8d9f6f)
(br 96
(k 6 12 0x83102619067f27a9aa5a388814a8955e94ad309fb4ca141adc418833f889254a569a9c29cda27ca72de5a8b0a11a51a2548d2dca5628952327ea048d11ab7419594a63aa3)
(k 8 14 0x142c325627aac28586a312a628495e9729f23e4b51d95a7a1571f9a8832aca39badc27ca7698892355623ca70b65eaac2d956b74888eb4c47cb4539864782db4d6f3d2921ecc37fcd5373f8c54d45d1a63f98b2507d2d9569badd46233372767d957532762ae8f21bb8bd0b79497452676a9a9e7bc949dc46d2a515962455c244f9565189f5ac467a8e8bd27ca59289b93e8b1163587d2da8c2f53e36a0c9484490241a8c8b8eaad6e13ef517427ca5acc443887aad483254b99eca43d54b1d17a528b15b847a953f25698b51865b96a8d0f652af66a1eca1122ab1725ba8dfb3f16a538a713e7f618b9256c311a53add1616e6191c5288d1f51d5a96d46cf)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part12 : ClosedState 218 (0x402001900000000000000000000000000, 0x2000000000000000000200211ffe008020000000000000000000000) :=
(br 147
(br 85
(k 8 13 0x10140a3c9f93f2312b85a3a4750b4091146a944acde17c52bd50147a242d64a2d6024a8b94f44a8b55c98b4d4492f4fc9f919e427e46246bd448bd2dc9952a448e89230c84cf4fd4a8815a91a186951518eab21748d88b149596e419112051eb5a68771f65162624e6e3144f1de5e5f0d69f9185f2dc8123aa9a0c9299a5ba8e4763e499dd4aa325625b2b54e3e13753a7e46730b5a6a8251d6224767126359de5e2d51e4f91348c6b1dd531273f2f65a8df1f0cd25e815a986710a65e94e35a3cda2349689facad41dc8197a949293f3f2ce4fa7f238e91f27c8f30d3297)
(br 92
(k 8 16 0x4f51d1a7210ea28d6e3b945506422949712e77122305232d4e61c52e9fb38a5a9c644296a24d2e34cf752c9425d9e9fc4c9194a399865b8235229f1cd2614ac324d2e19a52a7c4fadc4fa4d465b1262d491a453e1ee835188305a9c64a83a3f3f4b9214951f14a6092547e7e91a8c51926465254f9259fa3e9735cec126c13989314aa76985bb048ea954624a3989f295462c4a569d7d1d4b90729c3786f41ce69312610aa553b4c7b98252861a3aa569a8c7641c732c4a513e9712e52a0ea30a551b4cb72b16225d8648d4130c4fc85224be41d1e41a954624d2341c468d69712a529234243ca12933e9faa34fbec5b9265052b19a6796a52c94127414d42a9fa952d582234b5839cd3f0b)
(br 148
(k 8 12 0x13f2307f41c3f87d519249dc449952b0c4ee0e6791f2cb4b9f92323f3f1379f93f4b19e9b5189f41ccf39853a95a6b716e4d86d4454a8389f26d9e33c33d079faa68d222a55184b536cf4b91f0fe7ba170744d9ab11678993f41d1f23ed39d8a525c83a46529a69f7d8b725ca54d85ba8c6793d9194a48ca57d8fb83d8429d9e5bc4f1220e8ccee22b522625c7f4651f23e4b9d89710239cdca70a34689f5a94b194d89f30c264914fb14619239fa344f50291ad46193e9ba42a57d88fa6c9307f1ce0e9b89b9ccd38fa7e16c1)
(br 155
(br 159
(k 7 12 0xb11029f24c52adc5a96e62a8cc317a5885b5b8cd29415d9e52adc8e88f2245f2bad4c50fe40b054619c7f25d872b09f24cb52c54627d86fb0f27d85896a529fc973eec62c4a55187f162971825ba8d029b)
(k 8 14 0x53c7b9029f11d2828e9036f4f9414769e9308ea5a7364d3e0734fadd270b085902499cd3e4852b2429f51bec29d7a42d6e0de9924cfe0debd8f8bd2164754f95911a9e4d3e16e8f883254852353e7314a3c9fc9728d029b1354753e4d481294c32de1628c731477350c4b8794d44a97aa72c4e76717a4d4a585a7c23d2e2f4b1398a551d4d3629cc111ab70fe4b9625b9829b14a5b96a20582a3146c395b3c7da76282abcec48a167dd2d3e5b56f544544e7575ac55ea33b52e6a33d3b0a5619270b08f16e61962cfb586094a9f0b139b3e169da6c4fbeece1624f88130cb16794a9b1365894b0ba9897048b163288a7a2dc9385b052d04f94ac131632f795d342c59e4742356e5ea3a58b3ece1820debd489cd3e25c9f9d8182bd49a7df723))
(br 169
(k 8 12 0x5a946539354fcac4688d4c97a588bd2c59e9b25e319325884319c734199e1cc80841c2ce6d34f8834b8971fc830a535a7c95b3c41a3a46513a88529fc41a7e76c10a533cd6b15183695142e3aa514e398a569b14b19634b8e669af4b14da0452ace17acf19f67808a325ca58ca0e1fc9730c4f84bc44a558986a334e76294cf14ab114e3896a972964bb0c295860d6a55a8a527d7ad3958bd2d42f52e52837af59f2512e5284baf59f014d87308352b4c39a6e168f)
(br 162
(k 8 14 0x3f51d10638aa28d08346a3aa50fea59a613ed3958a52d8831e536b70e28092a5399a4bc9f3e90129e3a28d4b3ed0616ea323aa70b69f69ad45b8b74d89b1c54ebd2ce47e7e34cf7a583ec665625d36b10ee29ece1f49316b0716b010bd7ba0e8096d3e1625bb3c67a5c3f9124b8b72f4b167dac3aa427ac8d361269aa46bd1234fad5f62349f4748fa336916e588ae8ed345b93e8fc1e56732324669a9f859551b9cfc7bd9e0e29b2114d5299f192427b8f734ecf07a591916b014d8b799e17a959f96da694da3c846794b1995827d4abd0a54fad5f68f)
(k 8 14 0xb596f3f2836716e17a5b9873f59e4b09107afab280a865365ea3c849285898697a68a533642186519a6368c34bc967e4bc2dc97b1965546beb9cfc7bd9e0f3b0970c32f52e5299f6b14a2f4b130d2f3b928a533c97486029b0b5a694d20e4b89716ea1c1ccfb7cb4162a32d8b126cc34bcfc5296ab2a8e53b4e221464b9873f17a5ab3e1224ab689766cfc336caa3d36432b17a27d6a5884faf612fb0fe6984fc1d7a20ec32f501186959fd4a4ad630b)))))))
(br 123
(br 102
(k 6 10 0x4a4a521485907409fe8318a3f9fe7b12d888c646a3c91923445fe47af4958f624ca585ac4889fa85ae41ed6224625d2b8fac4e62c5114793f13f2311e970f647ad6529b)
(br 92
(k 8 16 0x45a7ca713e53af44284ad2f213e815521d1635a5cfb219789488b25e42a56196208f4bc844ad2eb15eb4c4f84fc8d2f4dd4a25c4bb3c429374854b3ea951609748cfa9f0faa59592f13f234dc8392e5394552c97a0e8552a2c4f99e2152e52cad7b192761173712e5292615d2bb094b9c48545cbe3211935a5c41897a7b1935a7c69a9c25d3f3b9193b27e53b4c4b90a33c97a48ae29a9f0714bb3ca545c665625635a5c9da7ca713e52a2e3e8d13e1163054f4b9793b22ca31169f8f82f53e60c665630c9f33e4afd0a5618a5cdd2917a52c9494cac5ec853f0b)
(br 90
(br 127
(k 7 10 0x4851f14d3e93d1f58a7b2324f5211779ec64f6830a123d4a41a2c4a93e0e29f4592113e91c650697111a690e4652b9092b5893e2433b418a520c3697a46a5d16a711a4fd624fc3c8fe9f3d83c8d28d609114dc8324261528c11ec4bd458ca2290a9456e4295a3e8c8a727e46bd4289e9b47d1a429d01bd9ec47a34368de48519349194448f46af49f87195ac52e9b)
(k 8 13 0x34c8b12aa32464f9829b13636a0e42c9b2343aac54a4ec8394e7b052c654669cac1b436a7f3752a6c4965b0b3090b29b1941c6f0616991aa503687b30a9632a7a588d22c41b4c45a9c1753e5296246a8c0db3752a6d0a1f47b1014d8f6a51361f4f6bd2c41f65688a352e8f11634ab249441d669a4953d84830a0c3890a8b46842cf642da6613e86b20c464c530852d45959fc8d429ec11aa542a2d4e1b446a3ca10d2951c47d0c61b4e229d1a8b2323ea0d2e34d09088cf68a80aa245a34445a68c92b4b9f54681))
(br 88
(k 7 11 0x3fccf5343da9a42a944794634c8f428a134d2a7d19e4b87b25ca323d4b2d2223984dc7dfe13651cac5194b2f4a52d12b51c8c8567a3441c7b1fed34f87b539361ec34d0a204f695126398f6a711a8f08d7f90247a6d2ebd)
(br 94
(k 8 14 0x4dc37a6c971199a9269bcad0b26a359368ca5611a9b9bc8c2769790a561ac50d369da569bb04978f84da56c18c8c526e4acac6b1221dc8d42a6e46ff0854488d6788b2160e8f14b27d161fd261fc8b4d83f91642a6d196992144495c6501264772548898242a6d2e47d3724c464d26187f9ba5cca0992165e254f685a6d0213e4f0de8508b69880cbd362549b3da5d1ea507b26d0aa58445fe451fe95937214dd2e4653708b3291f215293b4648ccbc9d8f625d371f2432b6092f4dc4f91a4dbfc3d8794f9ce46a7)
(k 8 13 0x4dc4289b4ba96ff1cc3b92ea591f4666e50c994de16042a2e9626c9b9224b90a53d2e5f192d629b21adc7dfea5132284d32e9fa48c80c7d19277290d640a5c27e3e919cc838919cd332b4687334c3da846523e2e8da3f4ca991454ca044f53226502855386192b46536699426d2228c8ee5454247d111371936a34618a30ee97469948c932418834687b25288a3242a6cda8152b0444488a6582264734de462567323d464449b9373f9175122247cb47f841bfd3748d4e61d2d4ac5))))))
(br 126
(br 105
(k 7 13 0x559722e67f2b05c902bd4b8c18493fa0c749584bcedfe5193f27ca35b8b73054e3142549127cb7b7cfc4898a5ba244a91d4445f07bac922955ea5d56224a329c2f48d55a5c5bcfc2354e1129f92e8d55c45731f17a2f583190bd2e65e2e63e12a42ae67f25)
(k 8 11 0xff4dc9b92ac11094288b46ae47fb0ca11fe08b4ed265ec65255ca7c4269296a9aa092f9288b102bd8ca26ab11a88a4a8f9114951326f1f5b91d4944699b1f5c94224d4713c24e4a4ac9389d2c4dd11495264968ecd13e66c7d561492063a92888ced2b8fae48e88fd2449a131d4691f4952a47c95618499024fc951f1268fcdd7aab4bcfc4b8a126489628cf2ad6e4d5114744b923251571f23e4488fa7d2e951f64b96e855c92f1332b47c8fa3a424ca4ba345bb1582204b718a56d6f4929b412562ad2b5c895b0d2e67c9451e5e51c61a5cc195c646096e9b88114724d8a5baacb99f8b767c4e96a3))
(br 150
(br 105
(k 8 15 0x4fa9f2b29e4fc8c4a8e2539235887d29d6a2c56f1f14e588ae858b7918b5254ada4630d4a5b96b5d1cc5292f58a5e0e1ec5b94e7313e5bc2c5a96252a6c2958258a5e3f290992456e5393e51852cbc5b96a51c1d2b0fb94cfc2648b5b96a4bd4e4f8c351d2c9e27f2144444a9c2f94e92842cfaa54fad48588ec1d0b5aadcc242c46c1ce64ba3c95a3e16e8d2464653c91cfc9fcac45c7d4a0f69523447d4f51cf6438eea32164bd1f52a2c91a568fcfc9e4944c91a295160f646a94528d2aca24c31f14a449224592597a8f0b1224588d4454a44caede56d4d27f2520292c2c9793e9fc8ca7a7f2ba584684b1326f2dd131f0918fc8ce626a4687b52c7c22d2547d4b2f25e4fe561228ec049512252895246b3258faf52eab)
(br 159
(k 8 13 0xacada92aba66d7d3519a3ec7da7707336da48cb599b1f9aca467820d9b5f4d54a2358644467a6d628f0cf47d466191f5b91f3ec295825b9854b16ecd9494326c52adc5b9845297a26441a956ecd47a2c4ca120f68d0e2996688f54c8d4bc875294b23f6fbd821e2692a96da47c48e262963ec529630ad4a3a268fb366a23446a244c91aa55b88ea4b2f16e49a8f2b1271326a5658a5b852d0d352deba1a59b1f45aac2951a295865e88d5884486d1ec88a356a9b11a1c48d5a83fa6c8d52d0c5acd51e24c9192671112235333512548d2ba392b4d4d68fa6d5697)
(k 8 12 0x2770744d1f2567da5e8f91126b2bad8afa6b2b67cdc236469a9233d8b1264b723f234d9f64d48fade5623e83c8d13948234fe2553e4dcacfb9b9cc529264bd2b47c234a58fb0e6a4ad1f22447d3e95c8c44e5e8fa958a1121dd4b1f5baac89890b0460cbccf19e3fd4d2b9b853e56b74d5290c1a7aa6484fb4f99f373984d6469f18a4de9a1dd215290191a4b2f559253ec62cac62c1d1e334b525e22e6e33c9f3992327d5647a344f9214de568988f839fd2f4b)))
(br 144
(br 105
(k 8 14 0x1cc479fe2ac7fa0e8f30851cbcab3fe963fc8fc2c3fcfa9f1ff1d5b84fbfd6219c8720c184fa8f2251f111aea3a8b5c8ff2e582264c12e45591e6d23e478a3c1d194aca6c7d1148d727d4ba94559fe39895a529dc7d2f4fcff368ff2c4fa5744bd3f51d1f0c28b0c234a5d4a589f5723fc7f94e6d60a54559722ad2a1a54a3fca1aac959cc256959196e58833a6cab0c28f52d74da2948fa5e91a7cb713f4b16e0c2a54fd3e8f25e8fae44f9ccfa27f0108f51c1c2dd1e97a7f2b8ead47fa5e5c93b609432de0e2ae4647cab2e52341cc21169f0895296a4fc8b4fa3c4954ab923256d479593f92aae962649b2548348c47d169f1324aac44a81a51635c7c978691846b8f9ed2352ae48f222928919ec8f5289fc952a44aad2e12a368fa4c91260c7c3063f2b48ce6bd)
(k 8 12 0x33c9f13e6795155c8d3516a30cb53e84fa14c15ec641f69f9ba0e1255e9e45eb06567f1722156a11236af4b5335562f42bad452b0cfe224c12d45eae48e8cd41a9441d9a99089296568faad6e3ed0123c2956e7d0ae34906bd0a52851ecd4d92324d3517a58852af4ca4788f619fc5887da02a52c57a23a3d97ab517ab14791d12a44af452b35569b4bcfc8c96e2d51e464b755841d624f89f39ad422d4ab914aa6a7e4fe464fe0e8fadcfa26eb71292ad6eb5095aad6e4da963a1f4a52ac8f9f648ca54dac4b90893989f41d0655add9aa3))
(br 105
(k 7 10 0x5593e4b8b960c642d5562d4855c8ad93ebd4bc941732597a530b0b922222af52e23a9f0a78ed144d92a539865bca4b960cac9aa521625a9565ccbe324bc5ea3ab94a64a51c92d844754e27eb6a391d2f54797d1436ca65723)
(br 81
(k 8 12 0x15733e6aa3a6f2326e4dd9f131193344b93566ad4c1409729492325c66a4d564746698b251479baa719a5cbcb09232b71da2a5226b5b23acf9ba8e19b3507d27b165e26b2326f5f28a948fa9e8a2c8e3a4a53566cbc5589ab34c4c76464a456d3746c75834f07d474cacfabcac55a6e88a8a2ad353165e16ea8d15359188d4acc552c3ea5ccd94861a544292eb53145b9621fcb75a90a26cab50b364a246b5314948ba608975a959575296292966cae3b3f)
(k 8 13 0x1dd9a33656ab30c9f1733513d5593e102711029f3e94721448902c15ec64aea6a29e8624ccfa494324ccf51cc19594d3066e2874d3053715660cae3a1269bb3e260f6a717a9f14e1dd26ab91a347d91907158bfc931255394358b0e5619e49cad37899fc08557e6f3d958bd2e4a4ab2b526ca10e2ab3363a16eb53149b2846296eab18a5093650d572f9284958a495356688927aae2630c66aac8e90c2e556934d44f85896b293694748e922d4ab8ea342872b1029f5888f20d6a7f0a3c8d621628f5a8929ad4755a6d2f3f))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part13 : ClosedState 218 (0x8000000402001800400000000000000000000000, 0x2000000000000000000000211ffe108020000000000000000000000) :=
(br 92
(br 87
(k 8 14 0x13d04b9ec67a0c934e91b4894c9291a4b890a2a9da4da64194f494929c469a4b213d8469ec838d9f42fa4a2352e47a9624c7716246a05561ec834f458c953a496430928290869c8409fafacaacd56425654548d21a49c62a4552180847aac486b2889ecafa1288a5e93909928a1a4b2790a4ede23497a4a48535454e24d51a7b20d9efb0931951a4f8694789ad05251563d92f1fb184fade421061e4f691044a0e3e9f1213c9569322a24e7288a34e28b)
(k 8 16 0xf652aac55adc1ad1a1c4774983b8e2cf5b841a6e90b0c80a42b752852a249d16e7d0d64493a7109bc7e22908a59283ec9390d0d5d494e2445fa790d623e83c44e28d4f9374844325692a4248603470ce1c4a53b8712fa4c5048e1c69e214714496e222714fc7d568b11a1ac8d0e246a2d3e1c46b2343891a8b618fd2448b12145a9556f72421ed215294148490a951e242a55b87b23c49c9447a4a850f661a4417e56125574bf434ae3e8b55b4c8487b6194741df6242c30953da7e6a24e7fb0c1dc8b47e928eaac9f093a0a029d468929f6b124e918531ec8b25e6b9286b8f9f76323e47e5656cb17da8292c844751fa088b3ee025052590a75a63ed254dc7da122049f92a449bc45fa97))
(br 146
(br 141
(k 8 14 0xb72bccd2749aa469f26c8e88b66ce440d25211569a96e6787f33e46670915793e2448136881122409b4a48814dea2a53389185720441a767a4dd454128b147ea4648d365299e950fe47819cf691a6d6a0c51235184b244d9b4cf2a23f99f2357867a469b0da995b93b48d3e4dd5127721529f43ed4a1f68132451cf68e9f6a528e67c8d5e3242449da389b475026d48c4e9164da95562953e13ea519e4fc8d6f01)
(br 155
(k 6 9 0x1872b14a95a6c50656619634d8b2a3a8f29556f71f64f91d1f526618c33f6565597d3ec558ac8faca9189ac04da4e511506bf634da5c4faca9e8c5506de4991150656222a0dae3e8b)
(br 85
(k 7 10 0x246b70d225caf408974883d90297529274744e922d3a9a6c5292e57909505fa2467b2bda6951161a48b4a8f211d459a53a2bc41a2d02c50f722d9a4449f24c531a65788a49a6d221168154e3a0699ee9b48c448126a88902533d8f75f64671)
(k 8 13 0x49cfb34c34e4e13257b4df76b14a5793e5bd2c1c47f1e5a75b16e52d5f1318626ca55b93e1c56a3147114d09578f426cfa6487da6ca52c4ca3c87f0fe45c8506136b520ce2cd1363d8d31169b9784ac8586578951f49b5a962970ce488818484199c2bcf2932058a12641aa29116e45b34e251c4bc7c62cbcbba5e24ca54f92e6d25f3d13f238089f34cb719e3688523a6541d06711fa6993e579223f6129516e1c4935799230c7b1ada607149abc9f7d8c945906c5b7a7451e2226d6234cfb809511364ba4f1109b93c05921f6b6a4f0714a3eccd25cfa25d0a58a6e4247441d16698f69b2c445a7c2eabce216309244c512e2953f010da1a69b22c722e9c53a3ec7ea2c628e2314713ed061c516af0973f9631c55e4e47145a6d0353))))
(br 128
(br 141
(k 8 13 0x4296ea51361eda69f0f634d234d906af2923166e889519e96b565539c8aaad6aca3ac58aa2c56eb2b2aa62dd2316f2709d698c15b95f598e8bbd644fd4e723fd23a489e88f4683f91e8334e3ab71234d916afb5a6444b2e56d37b2a5e4ed4fa495b2b34f11a69d262a34e421154dab2a8aea7d8e89f26d2f49c5593e3353721b69514dc614e491acaacc9c49eb3152721331d2291d8adae7ab50af4c88d26d165b848d4527136cf9bd04479124453e5788b51c10252db642cd455364558a2bd474554193947485a6fb)
(br 155
(k 6 9 0x4851f066ad4937bdac5a9274853f4b1214751e4f92eab24293936fb135a7a263155f50e3a156b18b78edae3e26a4dbee428b)
(k 8 15 0x3ecb709b5a9f72312e5a9171f09356df7211638a8af22cb78995d53d4115f16ad34ddac4fa833b096a82cd5792e4fbee4e3ec9722d159789f56ca592e50e4efb90a3c4a87122481208816694a3344da5df625f130cda7abaa3a82b5c7d16ab14f8887dabe264565e07b5793efb938fb90844d4f1a68911238ad4f6485f641abc939f69f11f45add3a0414492a225ee7111eb71122263ed3071234b7b5a2697a2c97a4225e4efb55dbc22d023ed4a698fb25f1d4445a9031f16a2d52e1ada7274d87dc84419a6459f63ed4a9d4f88903dc7d369711ed33ec2254725c9f8fa2d575311345845a255623b5b4d93b44455c4ca4c7427e764d95723ae8a52ad112931d0b534d3655c8ed60b4ced6b45957112cb1d12635c8e9e1568d2429b25e90a2c90b4df6ff)))
(br 98
(k 8 11 0x931ec47a2c9d08f4889126e8b88b0c3fc8f69841cdc713fcfe1068f4588f92a46a444192b41d86459f6714ea7c2949f8d9364ac389158f8a589c6c9d09f30a22445133694a8fcdd16b70339f6714e84fc6d1525e2b927131114fcac88a82506ba204acc45418ac7d16ab09ba987b47d418d81c48ad86562835d222a0c563eab28283a568f272889158fa831b458489414e9ec8b1418a9414ea4df61949b23c88aacc927612af)
(k 8 14 0xa0bf47ecbc5792258ab72d1faa284f9c4b128eab206c22ac5293e58bfe5b15276a38acaacff618698d37fb0e0e9b8ab22c9b22a25eb6d37da820ff2052e9b84c843dcd37f8fb50e6e424d355c8c265369b8d330c48a8e90a828b55c7c338a511e7b699fb1b127a788d54c46beec222a5dd2f2b49c469372f848d32dc5d21489a9f391564d96f094892f54c4dc6c469365ba7446d27b0cdc4ded6a7ce5824d48549d23049ab2b9c9df62dc99216131323649e9e49c57c6cabb5c7ea21fe84cac7dc6c91a0e29e55b263e831f62149784c4c4ad6b3eebe46ea29acde224dd1546d2741c93927aec4c46d394691b9784790ad34889b2468fb4c33c6d634915e4d845abc9f26d2227caf60991525630920e4555d566568fa4626e7fcac9ba2cfbaf91b9ac452b3d)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part14 : ClosedState 218 (0x402001800400000000000000000000000, 0x2000000000000008000000211ffe108020000000000000000000000) :=
(br 141
(br 149
(k 8 14 0x3fd1113647aac69a7c8489ba133d1ff3988a43670ce558ab27da6b73348ea5e4e92f9b88f1f66293951632890ab27caf92916954889f27ac915b4fcde222731949454d4792d6e42a52224649f1f6cd1f7255794e15e4f92a8d1095066e538af2831d14e57a35724dd4792add194593726ea5c9c8ca2d8621445a544de4f194946695efb4db3c9c939628aca5f39aa8ab2c51115e58a4e5865e5b222c99e8b0aeb5959430eb31f1fa48d1c4fac6924bd351f49aa5e810aba494f978c35866a912c6331513e5b8b727e6e89852d159aa2cb7539134de5a1fc378b6469a67da5f671363f94e8b2bd2a26e9b1354e516a70448e28b53abe32c1)
(br 144
(k 7 11 0x2e49d8add1e729b8305a7394ed37619234bd377dc04a4860ab76f618cf526831f27213a4f94b6f405824d44e9364fcdc9a89aa8f0930e6f4b1fea3a6f39678cf27c5466e9ac249abee4719151a3a6e4dd394d89cd1d378c93551d5323e7727c9ca6eb626a8c9194dd1d1f1474b5368ccdd9f25)
(br 169
(k 8 15 0x80cbc5454e47d2f5583d8493190647b4c7f4fdbca8a162ae27393344f95e4d8af558c5465251a662a321f6af27e4a9124e20c40916ab628539bc4fa0cfe215394dc053a0f63349d22cdf1f0f67f08b478deab06f3da9c14f193eca8c96eeaf0fbadcbd9208b2d51eab23292abca7a4a9f85a94928379f6b94945c87792a44a7578794f86f147294c98c8fd96a4a27ab0d1e6afb458731fc4ea9c7da7c8b61849e3280dcc9a90a6692f57bed36cf0a78f8a72be264d44f992d34a896a7a5cc8334e729b25a53e7234e7a9f2969da729e9394d9394764ea78084ed3d16b3980a6c9d90945a9c47d360c6589fc8b53852c2c9a9c53e8314e4d912116a72d4fb38abe32c1)
(br 154
(k 8 12 0x2835b51c91ab68ab144f96727eb6a3ae4a3941a59514de4e4deb256d231ff15629715048ac452b3d15e51caccf497d862a2e4a730d9e51c55cbeb71313b8aa822c65468327159a0da4506d29515788a83159e91118653a835b49ca0c558a116c315b61c44ada2b415cc7ca3853b06969c8b097264a44c11c62a222fb10a60c24679638ad04a233d154ed1f24667a728aa832f4dcce11152adab512229d830913e4ea6e22d4e4dd9e28f638ad06df1929693a3ea88cd51d39546b626f0b09b48b0c3292a5ad049f67a4725)
(k 8 14 0xa093f4f51c1dd564d9515393f2f16e4f92266a27392b266a831f25aa590a51d2f14f97a8f0b9c90b51c85cbe324ec80a163e5bd477d885ced1f9292525a8fd654723e699f72fada945296e0b73b8e244a2ca52555e2dc38941474a0c64fd9b83265f197d87146a2d4e2953e47464cbd250fa97a6e389511c64acd28e978b1d3c85dae6e51e4b3924a29cfb46a1536cf28ea08abd651f0b7a0975acd3c85963479688c9a658a17479c9013fc58d1c616deb4aeab1c7e771513e2bd574ded609f3fd2c9ea144fb3453932c51329da5a8e93ed3a788a90a9b2949f29e4f92f27d0aa713652a5e26d624fad442aca9bc263213229d0b3d3142165f197d91d5653b12d33d63470a71fccf58a3a1819ec65514fd3e4b23)))))
(br 147
(br 169
(br 131
(k 7 11 0x959bd1f4bc3148892e53cdeb912f9d89734e72a0c94f64eca094192c2d06af12e20253eb26f2953a478579bc92a948592eb923d069f0141929ad1ed3958f79db0c3049d379061258fa5e9d13a8f4b90b06f92a748f5789795ca2a8292c7da69b)
(k 8 13 0x2a31f222a8c945be4a2a3252151153c64b913a4f98651c4ece55652c9ca76a5a9d433fc044d612859618f84ed05112e64a1364ea9c88c944eae63214f1912c4fa5f4b13ab1a966b0d627c8fa1aac29d4351e5e16a9d13a672163e9b13e5ac2e02970892d49726d02388852241ed124da0430e76294734d8f61933b9593e9d538c32be262cb3b4ad4f2a29dc7c9f9b84ecde52a7c20e761fc44a7cf6a719216a975295547d4f37a6c859632ab938fa9e25d0b2167326d3f3780b049089789a4a26ea58c9130a764c64578af32633253d9090a54fc041f55e2be9f25859471358495eb912e84a5a25d5f2514b92b0e562a258c249d2bc579c492a6e0fa53a043eb242bcfa6f39af7190e69687360c0536cf))
(br 149
(br 155
(k 6 9 0x15925a9ca254b64c224815398664d371911a5c8de3187d254fe2e471294448e29f2d96755c5b4d986cf)
(k 8 14 0x9f30d0b2329292a972be57e76a0a9662a7b0716a4bb3c28f2144e329ec5412ac121252c64c5538af41cc324d1989840a949da7a24559a084b9a75fa5c1c1ec9326d2a38b3e4a0815285bd060e16d9f2509724d9e61c4c9d8976188cb04e6a7b7a748888947d1d464a5943b7c952e2c33d4662aab2869ea724893d1873951d62215394968250d194e434d3a5ae1741c589d2125b07b49c2ec25282c68f6142511222b0c862a474234b6234deaf0d646a5c494de282a3c2442a728d4b9ecc36796f25c4f95e6f27657e822be9725282fb0b7d6511579ec5b96f42d5e8fb4c69b0e0eb920e30e4247c8fc1c3d9eecfa09594e541aa857b3d07486da9e961484c109360ac45885cabcd38a9833b09d205831d2721951d60d063345))
(k 8 13 0xa744ca0aa2ab12344ea36110960a47372129521613efb8a91313e225322256b0b14e4dc8d3a15e7716f5786969d9c9f2962c761a7c8d5627c9b14b0b2962d616cf13f239bc040a5246036113f3791855a3e7dd862ac5042c555634c9d618972bd4e4f6122c22bc9fa7c55237dae4a0a22556c2585415c9514454a1361369fa794f26ec70b13753e176b202a0a6e4fd2d9f2507dd0c97d2e2a50d4b838286fb26e5f23216a1a97074e81c485aad0c59cb53ee5e50d3f235588e89b2ad3f2333e6e27485224ab30c61a829d99f1f13e579618abec618a1d85f7075c97b515370a515eb99184fc8e8aa0becb08b68fb6516a53d1e8a9bd2ca5a8ea08b5424b3a9cb92125aabc29cb5216029f91aaca0a6e4e9512be4fd144e97365918b98acee3213f1942c9b15f85a82126af34d41a5c1e4b21)))
(br 123
(br 149
(k 8 13 0x26cab34ca2c1c5aa82cf1027f9571f26e7fb263fe7723159a09350a7a1ce6468ecf4918e22428b2428f14190c7c4851f4b94a91aada6504a3c844b99f098591d425fab9107a09418f897ce50991b142ad6a48d5333e6e505095c92130450c498e74b7fc8c972bd4e1c451647215049bb04922469aa7c47a92174fd5cabc5793967d042255e4bad43fd2f4b9823da9cbe13aa72e43e9724296d2e64248a942e52ecf45c6453e722acd35890b50cd3909232769ea82a5d9c90a9747121a3967a5b3c51e4234d6da5cbc67d3ec22c41ed02951223f50b40ab2b90b97e89f2c5a75b1222ad1990a94a398a274b169c1c2c49d08185ae52e1c696cfb78a513e475414d526485394b536cf48e6f25)
(br 169
(k 7 12 0x18b2f2761575b97c851114f5c8719a84ba2d0b2ae6e09729cd793080a7471b4a2c80922a89014baae5f1914e8093b4a972255012e496ddc80951a2a433b14e4053a7b26a2a33dbbaad4a112a70d6970734f92e7b25a7e98aa899aabad87b12a27ca780ced831f0d34665e56ca4a833b8f9452335d06b23da75b42e4307)
(br 144
(k 7 12 0x27d375b09badcec9da862d6b72f14a55a8656e6e5dd5b9d95d1fe9b2ae92156d35cc7c26b2f2931f3b852cbd1f0a5978a58faac4bcdd36276a3c2c4788f528a555a6eee26ca1c2d9f2523e50e5e2e68e2db0b6084ba870b67c644d8ab5387b13a9b2a2ab5a8b516a84aae332316a56d1e28b495b6324e44bade97a3e0213669a82a4cbd1f9282be8f2530c51d4385a2d7307)
(k 8 13 0x4bbfd3b4dd070c32d5431730b172cf297079789f13e9b9bc645594351d722ac2b761a5ae65e172a3cbd9e12f0b34c28f39859a6b983c94b18959d89b7f9565c84bbfcb9202515014d87ecb54144aaeb64ec45ae60f1f16a26e3e8c919398a72d49f4ee6e424b12764da9dfe2bc9f2c48d50ca1cecd35c84f50b5112a449458cad49bc244fa3e4b65f2555c8c294cf4be4a51ca2b3cc115d11f4b67cdc9ca4ab09832f8c84bbfd4519b635ac316a33b07b5593eae99a495014bd6c9bad69e89bc0676c18f8a28739ba7c29cb52653623526ff2b6a5ac6a2aba8493752d0992cbe4735))))
(br 105
(br 144
(k 8 13 0x12f2b67fbec85a5e56d412d6a62bc57ad51e2c5ff070677f9564f8ff838c34ba2b1f15b9788f2bca394a8aa472f958fb216c312eb1274b7216958934bdf6af839774447b274ab2dc9aa764acab2e8e2c320e4a93b418fae483982454c141cff1159dc7d062244089f5891339a4849db4a592f9cc1c3fd455a9f71513a4fc8ce228f5d2baa5c1d230fb151864e9c4a08ff61ce5731922a27ca9a6eb6306163fc7fad6461feb52bd2d838608b98acee3f012562ac9b4acb99785b956a514a9b8f8a9cac58ea72f14aaca7452d6d97a829cae60f25)
(k 8 12 0x2232b47c918c14ae3f3d1fe12244aad4a8e8a5bfcab91d2441e228f8ff2ac6391c042955652ca0a754753e564bc88a96a7252568e891204aeb144d622b98f88f9492e65e222b995a94c18c8b92964afd1728ea322c24dc96b60b997c6497c9616232929191632597a5e5647441c65825853512f4d5732525e4968e2934758572233474be8b2b91c24162ff96a169d94f2c347406462c33d2b7410b17f9733b8f91905c88bb0d1cc18cc2c295ff232c32f18208561ae62280a824bd931f9a92f42c4d93e34ab27144484a3223a714458a525092c52aab29e4091f53d622c55b5267a2c4b0c7e334525e57a162ace22be2224caf2127da169758ae65715))
(br 87
(br 165
(k 8 12 0xc19aa731949492a2b132332318a91849b06320b767d84b1929259686095d426c3198a8b09095cc6467c96432b22aa09012e5f62e523123b0983092fe5757284a7715327538c893294cf25b23929231831931448e33212c28498a8cc56572f26a4662a05ccd633158584d612b9514ab91919494b0a8b2330491a4b2d0b7c66c258845d84c5539494a9392b2af96f615cc56574f2724bc448e2b796897a8e4956eb3a3c2d60292a747da8292ae642117492b291ae492972282b949526b722ac59588b42ea707)
(br 177
(k 7 12 0x24701052aae3e898ab91d24274ab8fa275312f12aa59292f8c892b363efd23e89a7a304c528a559c6321412d47197a468faae021ec7144d2f42c978b0c6617413ed72283134eca7a8f2d17255c8c53cb527cb155a771fa4c540b98ac6455937259784b9ec80a6cab12e298f6255254db3c558b99dc563e54ca196eb905cdcd162e526504b94bc2c97a82928974e885a5d1e9b3ee0e4ecab3ee4721)
(br 85
(k 6 10 0x2168923eb923e95139449396292a25642a5109a3858a4c45c2d4795919334b189842d732b2164252713979494844aad4a0c4c9adac5c92a2556b2b8fc549a9458c98a5b8a1919a2cae8e4663f23)
(k 8 15 0x12348495ac426ce24ad6226e5e4d449cbd2b85a0497a3e273432de573d11a4887d4b8910fa9741891994711f5260fa974d8a1a77214d442cba1f4f6974589aa171f44c328fa379f72b08d2c4b795a432339c6462a324ad2f8485389da5f394d93b4ad074bc6642053a268916a539f6718cb0413653c665e4863ecf39d4c1633929f11222c546437ade569a93b14e11a8b37cac444b1246569abece21454edf72b1f73585885a5f1f4ac9725e9d89325e56a710b95a5efb7e888915134bc516569ac8c2e96e44d2b4565e9ac2e1242cfb12e37cac2dc85a5e567dc547dc8c8c90b7da830790ae444e7a8091f4d52b7e84d49342c9b8ccbc4acad132c3238488596f2b47d07071419364b8b529e7247d2f48ce71924683c06429d))))
(k 8 16 0x3fc5ca2c7948d072a2cf2aa32ada52b041732f1729f458ff60c54619265583ca14c17f8b51ecc16787d2ac2eae53f0926e8387dd6c3e932a4af6b4c9515149a1a6f1941e5e0eefb464a1a2c58a5b37678791749ac249baad3f0b0a7215723e92a214f26084292b4911595949546476122a8ecf43e92648923246b94298319848c11095893760a544e94e5591f0196a344499e294ca479863d90b30cee4650711241d2a35bfd3e0f69520e9bc944de4b19959fca094195a2a4551d5c96150425737b0ae64a424c94dc9d504425729110653b0632fd))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part15 : ClosedState 218 (0x1000402001800000000000000000000000000, 0x2000000000000000000000211ffe108420000000000000000000000) :=
(br 74
(br 150
(k 8 15 0x9f0da41e4a5160225247c1eba9924ab11565a90748c91abd3234c9f24b0b528d32970748ca558b2c5289aa16611a56a3ed2542c9b58b3c4ea6a14b0114a8fa869da6f25216a1c1dee41c8f12e26497a48ab92a95a68d84dd5b80cd47aa4a7fb4c7da4b0ba58adcdd0747c88a6b6f12b69a6b4b9fb0c4db2a0c4b15a8c32c4859745596a5294699ae8a525d076544cad55d8086195683c2c4dcfc2965e2763e83965525612573b5b67ed346e4ac90979f95e14b7fa9484a824de973f9a8af4fd368d84bcfc8da95a61e53f2649fd144ba9602c1)
(br 78
(k 8 15 0xb133cc921693b0c2ab046496249d8660c7c61c1c618f734d1f5596249e561a6b13b89f2d4b12f6ac8e25892795b0c49e5629c7f47d362acb169b252e0f6b130c2d4fa26d6184909136b52ad2ec99f850ac44093eb51366992e5ab244e469a4f3f64b0d598386f14b28e49cac9b93a6b8111b5a8b557d659f2512524a9b24ab564813cd238a5ca6a2464c1d865545acfd83011564f850d2b91b4c9f15e459430f6cb4ae4ecf5a84d546cf41c4bcfd8614e8112712e815acfd82136349c4c310765abd1b20e1ec836793f60c9d62f516a379123486f6798624c65588c30de9f0d293126b11f61dd2b4b95e5894150d2b6192639859593fc4b90e174de8912e478df2b0973dac5a6b9)
(br 62
(k 8 11 0x2642d8c642d1ea512923cfe285ee23c83a855e204ff69ac44092324a9b41cf5107409fed358ad425c9fc1c4ba0e611fea11fe695a8ff588f720e7aa3ed313969a171b1164b8de22c491b499185a68f52b0c8d8d31fc8b4791b34c9b53823d2f250f3012056a23d0723639a6c3391e7f2368558b24495f62bc9f658af30ccb3b858986559591f3fc34ad49c9f622d860e539929393ed2530e56a52c5a6126b11ee9f0c66596227c8f8aabc478d22053e9720e9592b698f245a9616b9)
(k 8 13 0x891869fd04b51564996a34d872b216fb1862056b0727e4fe0e28c97958f70d2d3ae869c1d6a84d847b8ab2e67e33c50656f746c8da96174908525c4b95ecf5c8a152869aad9233cc33253f294505ee57a1669ae55346e5623d0b34c50abc61a9449a823de569f849bdcaf859a6b983c942847ba36a5618a5608d33ec3dcd34b946c35cc047b9a634cff5287b94907b8fd0da6a523e809a6c9558649046924e1ff2369bd56a12552bdcd329292c256223c9191ecb292cf57929104a526f010a57fbd58214a8b25d091923249f94f59236a561820b256a2956227eb184d241e5565087927f2b1ee9fa6c45a3d1b236a16188dd650713f27e9b559a56a4fc84d1c9346d632511b2368f528a527eab648a560c069a6d))))
(br 69
(br 102
(k 8 14 0x42d291460ab393886315c31c2cba812127da021743dc6c8f92b2442cba40a7c50e568f9f63ed9223d2e46cc925e4a1bc7d9293991ea112b5093647c960e990a9a6502479f60fe8f46e4a23e0242d12a5036a0e994796d40907102cf389072953627e8393f4315e8dc2c6494a9b80907135b0cfc95a0e8f19252a6c9593737256295371b9293f1024da7c9b83d8e69727c8fa1b3deab513f4551f508f55a91f23e97a572540616ab1fe282895a89f838891c49d6791d27d0b20f5d808cf2949fc1e4ab714b4b881106a124d5e12597a4d471539fc7d5609d27d131f0ef259a88fa5c4b90a8faac95a4a83a7e16225071129f13a6f2ad6eb9)
(br 78
(br 92
(k 7 12 0x51c8ea0e32a4c44987350b525dfe1bc974f92651c93838714dd9f1923e4d53e41d35619270b27e47d3f9a9fed31823d9351bd3e3dd3f67837c1ccf5b87b10632b3c2dc9369b04e619e83429d47b96a2d4831bc418de4f214aa1ec8729c6f1fe4ad259fa3e4f06f1ecca27e8fc94fa97698ff47c3290a449bd6ea5)
(k 8 15 0x4fc44a643d51f538a326ca72664aa50fb52b2c3ea020513ea944bcfe4ac9034934e220e4652b8492bac9c64a14b38d0d197ab3c7f87d4969a12f259f84f518692868cbd425c83388289c54325678831067f26c1acd31fea623ed37a93720c518c8d34dd467d2964bc0442a254ac313f2028920d864954d4fd92ab19250c9f91f9aa867f27e4fca36194a9b11f53b4dea564a31924d53951d547dcfc5389721536a5808c327ca3c2427d4e47d5f51d41a291b84d5410681aea02196858f75d32a9632c118252d9e658a333d4e3fd1f33ccb4de3229469a7f070e2cf928c1295074fe02b7))
(br 122
(k 7 14 0x3096e60b4caf13f106479fc4ba6c8fb4d863fd1b14e9ba5d8227d6f2d1365b9a650d3b46d39bc92b50cab3fd37aec7454d5e41da650c51e5e83a7ed32dc3493228e8f304e35d1433c9478399e73136979689da822de6ea1b0452e5654e870728695a6e4bcfca196ecf8ead40b59fa369b1379f8c18dade3a8511d5b8d32a33f0833fa3c41c6d862045b8b71fe8fa95a70714a9c90a4bcfd6a3fc7fa95427d)
(br 90
(k 8 14 0x4542a8594fd07389feb90b99f9154fdfec30ba2b2b917297928b942a943884fa0546b713692902c902c902a5105428088f2044092b47da6b9102659724f91125e95bfd8634d4b5bc1ca3a5e5091934d7280c54fb5d08acfd1e42e3614aa107128464a3ca5b69b4b6a8a4d07b4096e1062f94e81528b72958629497205927d8c8c9075b09c452a84a592e5bd0747d3fa9a049fa3e6791f39c6cab9281ac6a2c9c45520e8a92eff4448c93e4b8eac31074f8816986928632a55cd344d8e2398a592f452949ba864bcfc52912cf14b4794b7fc1e0234ca699e25cab9fcac1cd2e9b2970792cb4174a5679298386794b0b15652b4c50d4b29616295a7075c92f4fd072be9fa5f434de031d)
(k 8 12 0x8f3eccb1f6ab23ac109b7f95646d0b95a0ec30af2dcc110255982a12bb4d3691b13e7fadc52e5e9ba5620d4d8d8d3296974dc8347b0cfb190ab25ac17d9634bd372731b52c8f2ad870112b4fd2f0c6cb4792d8d8d342d561433f0fed314252e9a96c6c50aad861a69f30d6f2509727df60c4a11a685bec924acb7888b79290b216a1428b734ca113e69a16fb4969a1e48352cf713eb71394965e52449c1d3b7f8cb2dc5bb0c3092e659ee3ed3ae8b728695b4ca712b69d763ab9)))))
(br 102
(k 8 13 0x7b26c5796f071bc4089b3da0eb525c41a365193a1f44ba655e2dc4ec9caf46c975895646c8da645b92720a0449cd68d8f67d23c494a2429329b5abd45289d5b88d974a52142091e2dd0b3ea056b0110248e36424852652e2051b07f408e6975a8659fc398de9b0cb42d6d958b5839eb2913685c6d5e13226c5540abd56a11324ae3632d3a46cf58483fa642755e6f5ba248399e499464b88323f4110249c949591283a8caa2d44093b259a92b106cf4548924b0725620e0e730fa5a87d4ae124ea5c8fc6e164947d41c89112399bd6eb9)
(br 78
(br 92
(k 6 10 0x25629a0f2507d61a4a24ca7378928ba269ed6a691f63e8fb0f67d20f25499feb107a26a7fa0c6f279d4499fe4d4ba5287d5a87d37954448deb7)
(k 8 15 0x2c433ce2b530c9aa8c41c7f65abc428c19ac6c286fb224a7608589fc388feaf65c9c204e247927295065392712f1f224a7608a52248323ea7618af65b4c56da653996b719660893b2e12618511a54e2c4c116260c2428a9cc30d2b5268a09437d9378db04cf30c8f15e698b7246af84986cb0e62de3649da6a77a891bd5090cfa1b0c69b04579a651adc5b986a544923294b70a720d4ac33ec64839f6106fb0b2a5099419a652a9d824e4a74fcac94a7a94ec15a89749c2254e25d4a2331b34ea6518a593d2d861a6cb42c7728d6f010fa8ca7e28c7b24ef5528959594666a409c47a94ab1678cf41c6f13f7acd447906146d33ea95862c4970fe3eabc3e962d3658d315e69946a52969fc1d6f25))
(br 92
(k 7 11 0x1cc970b64b8e61ec731ee39d0caa4fc8e811233fe321ee85c9d43839e422b2b938f7859150798a9ee3debb238c8939ccaf3dc579ef0b839190f6518e6348c21a4d6714b9f48587d23c60a3657a06da0f71ee3cc2cfa7183c744185560883a32b50f220c4947a249e63220d6e7d16a5bc754624a790815ac748c9f52ea5)
(k 8 13 0xb7095c74e68d92ec12364cac42bd627d125406b234855abc91b4dea28b4316241cba46d03251598d9fe2bc972ea869a25d0720e1368a26cf3010af156d323d6f4c92ef51fe2bdea2bce64a4ff4ba865a25ccf41c2dc8f5189b2ad5e2dd518d8ab50e4e48d434ac7f8ff41d6ca769bd49f9518d9a6938ff83842932f54dc063a3fcf71a4959f624efb519ef0727f150e69722a919274e4754d847e8a4edff151fe8dc8e324e42735b7f93f40c8dea2373f92b4cfab50cb5784bb0eaa5745a8a723eba6d2724790246d0b5b8a334cf714ba6c6c8f619f63230ca325c5196e4e56a60b4c2094234c69ad63a32cb73ea0469a3dea26ca70fe5192ec309b9689b8ead430d46b71468f2060207f4294650b0c4fda6186d351a3c6596e3ea064aa5))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part16 : ClosedState 218 (0x402001800000000000000000000000000, 0x2000000000000000001000211ffe108420000000000000000000000) :=
(br 149
(br 74
(br 136
(k 8 13 0x12d424ab0ea55b144258ab919e0e2a6aad8a15645a342c67a9ac2455bf572af1fe30d4d11655b2686253439294d57d722ac2bc8b55cb49bce422cc32acc99e8b52acc3a6c558a22c52b0c9eb044b9f65587d956af25d3e2ac8b25d86b97ecfc5791a5a86f16d1e0a54696ac11865acfe6e0eaa32125aabd561625b1bc9714a83a9b5314a16aafa696151c64d74a3d367eab27e12e67e069b37928ab1465792e7d1618f95667ad4c327e33d5f250fa30d82456136d0fa20e9f2acaf0f6558d6972125a96d1b5d21261bf5732719e6189bdbc679a89b93796b05fa29caf1f66194e45a944de728a899968408d23ea7e9ab514a8aa9a294fa2965ac90f65287b8a857a94a3c565aab6284583ea7d6a2d48b55b1467abd731b)
(br 160
(k 8 17 0x7ad14555ef391625c87dac461dae9a2d4af29ab6ae60e1539693af515e2347949ae5822d44dabc57ae59e30cf510ab0ae412e5aa7c932c4c54e96f2df3d2df939b8c35cb0430ec257d5d565559b9eb3f84c9c83a12305fa142c1147072bc60849a75379e89d2bd72cf939473f4c52b3379fc4c53456485ae6bea98af126b130edf071ee28d5ecf938a39269d5367e06f67dac67cd672156ac9eea3a5d3f18658c1c58b3e5a4fdfb250c534e5a2c460bd4a6b14839829a8a36796b1d4a1619629d514579354f87d5189728cd361ae4ab93893a5cab18a7ad647aa5b479fc7c508a5b169a264c52e4c3448fd2847ea7a9913e58abc62cb58215f271374689b2bd3a96cd59f1b)
(br 132
(br 96
(k 7 14 0xa34693269a175d3f4aba6e9f9fe2853250d3730d736d137ae93b55252aa91b3fc4f95eb95e45089f2bd7355468c327cc54e8c3265fb350fd57d14a2bd42366e2873524c93a7e1cd3234d03594f91b13a50c9d3f2868d07322c7f9ba658630c49cde3dd7c1fd873f146499372f6485390a36b248111a4ea4d633d29e2de5667b274fe6e24e25e7ec30ea9f27ab14e9ff2d)
(k 8 15 0x147458da579291569d27f2d91912057a2d1a22e5aab8ab143153a49469ca43e93a694f93225296b151ab524e9f93fac9fec30975a95d3687fc8c55cfe5ac9027e7ad313b715a84fa34939a73d12eb3bf4851fa85c957207f4b9a73d132ab64a0425c897e891c94fd4f8891fa4eae5861d4c36288ab0c25e4aab64a4464972618c3308c9428cb27ec33252e13ac54d45ca3425d9664cb646216c31164fb14750ba2e4c346ca4813262aa11364a5865c8275929fc946724b2d4b87ad1469d249fa9669c947fcb64611ba492f57cc99ea162ab1))
(br 164
(br 88
(k 6 9 0x3ecc319642cfb5cabc5a996388da204b93eb4c3fd863fd5348e96294cf57923097a2922ab69cb43fe5a33cb95352d91a165352d92bdc67853e9a4b5922168f15295a71b)
(k 8 14 0x379325522a579f423d1b6793556d1f46d864b4c550d564fccf19e7d4a51a4b532b523e7b8cf8d892a3623eb68fcb56a42c859748fa167ba366d55b24a1a6a34cc53e93592a162a73d5349fa9b258d827da6b58a92529c928af528a53eb142949742e4ab97e8858d34f99eb50d33f57246cf713e3eb4d6a5fb8a04216ab27d5e7e851aae5a11a3eabd071237fa6e83cb4ada2afda58c34a41ed4a6488d28d86ab11ab90b5326daaca6e7f8a523e51b0cc955cb427d7225cff29586fd9f8cf324c5132b508b46a167eae5ee4554d19e30e2b6d29a8ad6429586565932d0f6528c327e2a2965ac509f528a55c8a6c553f29586fd8da844d9a685a861174327e9b34d0b968d325c92a9c8a9165192ea11562ad2e519371fcfd8d88f69a9586578af0b6379fe40a958a18642d3e7d2165d24a4953e61bf57291))
(br 148
(k 7 11 0x12319f0bae9735517285db4a289ad76473d27ea593529f0baea7ab6c943254a4f5823046499e60cf66a56450a94c16285298233cc19a98b6f1f6db1b0c1628c15c862972af46c1c58b3f3e9893043ea1761182a59a7552e6bb1505761849abeda4fd0b18715050957578a83e987159fa376d6293f1831b9e869d3d1b4fe4afd)
(k 8 14 0x1a4d32c55d2268abf48a88929523456e220581102a526582304608a596c6c9fab32326a53eb230dfb15b0b1453a46314fb3050230d6246c93c2c2951562a9c3e8a5acb0c7d986918d38aa36b114a5cab2c1a68a9c4d23ae9152e4c31024ca85fb551f69b93f6993f13ec133cb3b0c0fab130ed62bcc1b3d364e5c4c115e9fbf4b589761c9e260b94b95669b0ca2bed790afababf2f8a937264fb2bf4b27ed33de473d14d2856a12652d352d27582918c92dec30af1b69a4bd279e92796b0636f515e83a7e7ba362ad2324c81306bbaa75d24f3d1274dcb7a1791ac95931455b252230c9352cb452a7e49d3f61bf6c230c9318630d226920449c52b4eb33d3f7024fcb2a761929d4b6a72715383b4c2e676f746c9f9ee9bc8d6325))))))
(br 92
(br 123
(k 7 13 0x142609bcff12216d23578a1c8ce64bc24a72168c8fa1f53d848fd5764a9d16253a948484898ccf48e4a47b342858a379fe2854a3fc4d274409fe8d112c538a2c7e88b5288106b40c9d6a2d52ea30814688b23512ab)
(br 141
(k 7 13 0x2dcb51412dca562c745296e629f49aa226788fb15821ac8f96c6f5ba3423e6f5b98a1c46f25f399aa749f915539494d63efd16ecd24e445353891f5b8a12442e9028e9113ead4cd26a9d3d847502b52748ea3582731fa8e93a444cd22252a3c38a056a334c555a8c0beb55589aa2d9eaf)
(br 147
(k 8 13 0x92a12712123eb34a0a128d13b590fa5a90941d1b110793191aa50ab24d1a81044c259a1ed074e83ec456a1865ac454a0aab540a8c41c97468a111161a341e50246ad5822822067ac127b1584838a5c7d8dec141c3794b83adc8392e5558238d653a731095bab22d6221c4c516a46c4465adc4e8ea4689d2228d388790f26f19a973ea4eba1847d0fa6f125308facd07d49a343d946b540abc668fb4696a4f43995e8d3f58230467983414e9894947ea7ac116a468cd2748d4bb3c9ec561335)
(k 8 14 0xc1156a092212681b088b24c269ad83092c27d95f17160c76121fe8ec256a4e9c4244c14693a235029a8c12054a13a46c24c37fbf46081c502b50fa97848a54544bb05fa1f497314cd3045592e3349d156c5ad92709aba8c3348d5587d1268d3784f444cf24c3eb16ba0de889f428c7338a0455a3460c2d6a1f49353dfa08d274de3349d4ba4c9aa46cf115a2a921fac19ac2e1225f6111a668713ed3c46bec236c2b519644866ca5268a89360849a359e4749d1268d24649b165f09a5abc60a4a88888aaca106b40a346291a0a63ca3526234c5889c40d68d2dade2a19b1d060a34cd4996e3056152c548a99b111571f7e8424e25b0b67911a7e89311a7ec44e25ba2c4e8a1629117e9ec2258a7e88b46aad5e23cab2dcb8a224e8c555bf5461849d1560ba66c25264248b35a34489021f684a4d1a3fd3a2054a88bf52f3f))))
(br 98
(br 96
(k 7 14 0x13525a9abfc7f8da9a8af08d8aad503291fe8d8823b936368b2408735088127e96a6b0938d6c4490246cfe234811fd1b3dce61cd262b2294712d4a1b7c6d1622c751fe3994a186c28ca34469c48951cdc57b2c5a93a2dc40ad4e62453b102b57ba361442884d3f4663f49d564de814eda60fd4093ad34587322d42a7)
(br 136
(k 6 10 0x4dcab156af34c29438ad4d30e2abad8a7c5469a954e2966f1b1a628cd34789ac555616ea78da6f270e257d093352710293ad4ab9b94d2064b3f)
(k 8 15 0x25309564da9d0fa83a640afaeca4da8d2b27ea92526128907d1168d1bce229a6f49d969287322c8aa4e6f5b8712244ea6457916fb27e91c955629437a743f9168d539252369389c9c4ff9f9ed2324f0708d1f4e234d4f155a8af34cfb2524d11a2d5a613f55edb29579c438a9c9f8cb29d4afd1378cc9c53847c656af7b8a043da0e52902454a7399ee0fa812755e1446d08b369c4274e2af1ee45a9c3b946a546844a8c8129c16d1ea569a442949b8d8558539748d2062b1b398ab2461ec8f4dad5ee47c8fa044085dacc55070e21c50249cfc47902a54584684d409125d0b540b3420e8b2e9c49f93f296365590748ccd40c9455902cb57a840cd40922f716a53c6dfe157494967e49c2ae7f494d424e4ecb448cb54d293fe0f41)))
(br 146
(k 8 15 0x1bd86912044e8912756ecd102a524e5b8812de8249d5d24e8188ad491a225b8b71cd0248cf6445234d92309d57b2cf22951b69ac46685ba6b274fe822dc9b2322de832746d62f50da9a836b4d6e5346d5b509564206daae9f484a46accb4536b2574fa849371f55d96c456a48c9d25c4ba4688b3d62710ab1fc9b1ed029a94a918a524d23588812c59e49c388f746e6a18d1b1f47f528714083fa04f6cf5a8af15e55c9d965b8cf4fc7325d86a1)
(br 140
(k 8 12 0x7da788b53a943e9628884ec51d35027d8a91110a9b1f646b511e3dca6c5497408a19a88191893c6e221472344451a949d58b3c9aa4e4592e444974556a34d2714e9aa929bc6d4a24467a6a714eb0c5a9355047b9418dca47ba36ff25293508814492746c7b8939394d505358da84899b840c9d1b1114296240ad47b902a516a37838916d328a754ec10a12949d578a514ea0a75a62745293ad313b0930e4ecb)
(k 8 14 0x13542445996b701fd4f274e522c32227d9372751161a940d6ada6f094090a23469916b707b37a9d3ac116e3048d8feb705d1cd8220596af468cb2dc7fb044de364bb0d4a535272dc619375b12e4591b49cf74dcdc3f87f45a9c9a8fe204e220440cd4f626d3f1cc9761d256a084c554d9a87d0fe7b20e99409299194b4925255b2c658f746d363de161f4932964eb10f6398813f8a54dad59aa10cd58a7247d3fa089b8cd94c8c60b4d3f848c12bc60a8a9badc60cd45b94a608c19bce45b94154e5a5067a1024eb066b09938a514ab516e2856acd0e6c32c440a6a4d53a4fd3753ca9c9cd32b7359cb0636f5))))))
(br 140
(k 8 13 0xa696aa0b142469ac32825395d9bb0461a9292a6f6316a295823066f6d123928c37fce4296c19b8c33063e91d1460a9e2d4275725ad345ab3ca98b931b065e58d4b33d4d9b8c12bac591c242a7096096355e46304c51829ec2525506964f4b8d04b1cdc4693a67d4c398c17b941ab8cf3066f4bc2a72494b513a11b6d5a89ed4d4b4dc46d56124f56da0b0427582628b9304a55aa4a13a5aae4aab06134d212539424dd6acfb7c6c608a55b65e304849f7230b5304c52e6972f47d462953b48c6296a19e859268d5ccbcb18ab65a771f57844b1429d8a60a95a60e6a72dab8a822d6776f18a5a986a0d5ca0945536771f212316ae5ce96a0cbe3715)
(br 122
(k 7 11 0x182296ba2ad2e2bd9a1169d9fc7c9494e7dc8c9194a1969913a50c959a5353f14f948a7aad3780c8d8a24b4d2773f26e9ca53235b88127441902698e6a7505832713f928cd3149fadc9e90b9bb064e3045b98a66b0250ca6470923e2764a8489c95193bed09629512852566861285861069d25a224834eb0d39146535554bcc0cdd3f56e7a26e834ec25831b)
(br 146
(k 8 14 0x1a73f29ab5172a514a9f97225ccf4fce280a74275723f8b92855ecd18a50a463149d15ecd9da16f716a528c52e53a2bca98af9fa46c516f9fae59b1b27e4fc9712e9fae4e233542fd1273f57212eb9528b7202a0ae53a2e59a47d2f126b6cfc19ecd8fa7f1b0935669a3ed1b9fc9ec27719e9f82bd3a66d4646156a98ab54e3f111864195e1fd9633696cf1a6a5cfe4e1518fcfdfb4f24e425274448094ac30414c902848d2b54a86792e52b0cb70a58d8a71ee12b55090946c939418dad4a51424894afd20248a75720a12464e23f1b4ed4511212b08a10da81a8a233f049da650c6ea288a9446ea32362cf45b9015a8578a146e9ac5202508e284a362869ab53d9094e49ba7f1b9199e30cb511e69c9c50c6d4a7e88d8399ed0248d32af132b70939ed42b52959a9b)
(br 125
(k 8 13 0x4049e91288a02a524e4ba848aa364e92f4dcd304e9ec9926ce669c9d4e46c44a8c9fa2d56c5246978a19384a64e8dc541c52993a367f038c9e52932c229b4f93a5f0b62abc8aa46b686bb0a9258482246994d93f49c8d98b612468a8f652a6d4226d2a455232469bc9e0229ca8c6d154248ac449523693a8493c067ab516d9fa5e4fe460e29d1ccaf2c69f8fd8a96145446c064652d3caaac22752e8aa02899389bb3cada2636b9)
(br 128
(k 7 10 0x57462d345296a60d149d8c5a0cfc25f2e5296d16b4f29f5d9fcb414b0b4e97214a304af5ac2d9e1377b16b3b9fc9c60a7e4ba6e5153f5763e4dcbdcfc2d67f3b93c444feba34ca7658b55584ea9d7228c39a6cab9b8c51363fc9d60a9c4da7ab57b85396aff2ae5b232ae246ba605572ba5aab69dcfe3e28a14aafa7d2e5e4f4a52acb929e462e491d3d6116a5c982b0cf64f15)
(k 8 15 0x2a2a0aba8d3f4cd123a79567ea2a4547315ecf16acd8d8c37b899050c6d4ac32d52b4916a17522888c32d4c11158dc467611a49c6594a46d7652c12dc9f8a5459153992ec319e4b91b8ad0460a7e93a2a545418dad54234c8b27449d3ac10ab4694a2453ac30c18aa4f4f24e8da2b4144cf44f559ae99a574ae8cdb6d067e157411cca79fe9f8cb2754a56d3f27f41b6d74a889da0b365a1138727f4114a4fe838133636304a9a773f2dec3a7b4d0a9a775d25b4f60830ec33b1871b9fca4a796a66c444eaaa4de7f4193855d5b8d956c31feb0d3c30e37492369fd062ac519a19a46a82cb4ed5e11aaf7e8cd2bb3d5044ed86fd9f93d33d3f1969d94e5ac4430617419384ea9cc30fd619dc8a97122b11bc915a0cf636b9)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part17 : ClosedState 218 (0x6001800010000000000000000000000, 0x2000000000000000000000401ffe000000000000000000000000000) :=
(br 129
(br 100
(k 8 13 0x7c9f449936cd22e45e4a1e4a395a3620e4eb31299b91b8ca9498a2a8d8499f48d2b4f20939bb1c4669a56c6d4b4f14231d26518771ac9520d2e4ad15c084db347d2b431ce309454f25242b66f5106763c651552d7ca294b505239295f50e2a45c92d452722e42517a1d2d239484ba544b98281146a5997179b9254249dd3c425239bc9e373f0ee4a892a83150fa46c24468fb190a5a8e4a28499a8e33534083e922b3050a8c9729d1a244fa545272859a8114e9594b3c506a28aa32505514c51916e4bc2e6e2c6a1a4e8caa34d13654b34ad949378dc7c336a2b69332668fd043344b92aada1ca62a48c9733ca546c529f44dd748b88bca58ead8c949255432a453ab662ff)
(br 140
(k 8 12 0x22a0c47a841071b47a94478a1b3d424b9174fad45490231d25a88c7204f21068160850a04a9428811fec15ac7446e2a5994d4758230491252b327d9e12784b3cc15a8ff14a59b1c7f8832d502cf509f42953e638a526d824a4a523d9e33cc13e8ff304cf13659b0d2e166cf1f467966c3508a51f4c114a815aa74598ff49838b3d42ad0ff47d2e29aa525c1f54f154095220c84a4c538e64e840a9cfe7b10929d1e971862751e1ed4ea511b8a8a7528a74bbfd8e53cff48c4e8fe4c5fe919027b14e2751ea5658c325c9d149b6a8aa8a8229c831fc9714e7954509a6a059e8d)
(br 145
(k 7 11 0x9927c9b1369d2846894a8f8676787145cb546e2a84a3410683b3d1fa2a364854547c3451b3123b497f866bfd537b04e89d65adc4fa6c9719e84a368a13f090972853f219b84c9a31d1a219641adc3fa6c4da5d6a4f543217fd7c4f68e26c5b91acb3f93746c40942cd32d3e4f5674851d14e4fb2d9f27)
(k 8 15 0xb74ec5bcac6389d61c2c9b083639fd1f2169f04b42d1e42d3e61a5c3387f2358e19c6326c9761a944a6123349d9089d928b73fe3a49447c2c47d0c9fd6490a1247e7f4727eff3d8cb50d6b19747196b726e0e2351d24b3f4262a2429516e9d16e8aa3aff6084a6874713a8ed642848f20e86810954d91aff4b8a4c74398fe5391e2959627ecf23d06b70cb4792f430cf4792f0b1498e921a1a1641c94a36a51299fa36a35bb441c52e4544bc251b46867a3c9785a5428c8f30d4a8392547465ca67e3fd2ea9a584ec851f21654b0c5b50b2e879a68794ce4a27642a509b4f94349cb790b066eb5))))
(br 141
(br 133
(k 7 11 0x1ecb730ca4ab641a7ca3992ab14f9485beb660d265a4a5451834997d2c528a54a9522a56e4f957371179784b593173facc4259223d865990945c3dabd569b93ec72962dcc727c4c50aa59b8cd19b312cd5611e1fd364fa956ad1)
(k 8 16 0x125204c910298a3429b4714da4a958e5244acf592304a6a952396866d94a7a5f4d9889fd1cb3acaa54c64b2708d24b2d52aa45a88d648a3668c94a89fa9f4d594bfaf6c194e55d1d8e18ea518f6525b234fa6259cad2629f94d1f52da4b1e524fcaf27d362c25f66242a34919474795ecd54c549795249d4d292a7d1d8e90c64939824a9a213f15304ac925a6a8e98d442d73f1032917b5ae7f47639a3277d893b066e08ba064ec70fe4dacca692b45e7a95648d1166c909f32583375b868d3c92cfca494919aa6cc62e4a5a327918a4acca39498ab1d218cc24609a24c43365a64d246696a64cfc98c8cb692131d315265a8e90aa5548a5c851d13a9e8a964a5b310c92d4a9a590aa5136c1a88a329c832a4d110654cb43353d475a32322a26295cb552c95b921146618a4aa6a3bed4e25b155593141b1e32ff))
(br 127
(k 8 13 0x66aa45a94e4acac2d552d10b55493626ca94b63a186a98acfc839824dcfb9f8b78a8c92d49fa5c41a944b87dc1d9b2109494b2d8b84859afb1f646b247da9f232c2b59fc55521ec54a5cab3053ea32626094a4fca0d44cd46893295520a7a4a34a98e93114ea5475298c8fb25b5d4fc4a5f71725e94a5a710fb9f929505172874996a34669f62349529c3e9c65aa94662a0a78bbec4fa7625ca596aa44187122ecb20d3a29c7d45d5a25d15a0c6642c70d18e9176383ee7e29495cb4ab8b8818eb1c4ad2e950975463ad1468a32747dcb4b547d231238392d5954b171319f92da490a31cfa20c8f242292a325e7e7166c544ad2e6898f1d5489e9f696cac4b49d4b87d64aa49f16a38b453733)
(br 133
(br 153
(k 8 13 0x4f305171565f1a217d968f27ccf22a4e89da9a524a49d508cd24d5612d3ec959229b4f2836f4a4679f2a9d7c64926fb19a24d47989927caae562a4a53e44a8814fb044a91e325194193ecb07d64a4c6499a334c9989f2ab8babcaf915494fb4dd872744fb38cf24c83b0cabbd89d334ab4f8b52ac4aadec30cd5492aaf186cf1569f95a5c3986ba58611ce6e57d2e26ea11cd2615939bed962849711540aad3e3ec93098a54e651c9d254ee49aad5e2bc9f09d1cd42649874b0469cd869722a15ac97caae5ec7)
(br 147
(br 142
(k 5 7 0x11734449aac5ad2c344b32acc7a4cb4a492e16ed16798337)
(k 8 16 0x18f254dc639a32d1f6344c79b85fe2e68aa72547d372d655cae5b51296345555265a9bc2434696156d19b868aad37196a3b1df7311964996e1829351d2a598c133466d1cb78b92526e59a84b5897a3bec3caaa4f8a12549357aad8e19e9d3344dcc7a6859a4cb7aecc45a9474e9562cd8f2d68d043ea5a4c52d549092ad66296979494c6c6a895f253eca0aaa25662929313066f096394115b490feb30c796b04a528a968cda0cc62ec929284841d254b2c2ad9291758545496620fa31d4752593250a6aad9a51d8f317d91f4c4ab31c6798e31efe18ea9a8b319295f54e934b0973458e5594d296afd264b2f968b5aa6a28b7a6cc4a5cb4a694dc1a97259bbe4264336134d29684cb4fb7c84b54da4bed096393754ccd1567d96b6d2d65b94952cb496aa6b3a934d68945534b692f96a9b494c62f29))
(br 87
(k 7 11 0x65a5f2547c334f67d9562aca9256971713a559f72b12a508933e92b2961ed4b177db1c7d8b5324fb2ac669834b8b84bca4ab3ee56284c92ac4aeae24696fb63c541de964968e3e4954a65624c8f1ecc11dc954b5298b81f526c92845092aab3ed8f09)
(k 8 16 0x17b25a8aa527725eb30339968d4996630d2e7d87d34450acc97af8c91f69b8525378bbeede839cc46992a904f2754a3e4e61cd2657d173da0f4b16f097474dca4abf4b61a5d1e2ac9716fa494a9ba0efb4f88f3245264a971261cd421ec49be5563e54925252b0d2e770478e29729586689073243d90ea58ba365e0c3aa94b471f7170fa61d7c186fb25ede83846dbe2e11ac35eebe57d071497dc5e968f1f69f22f2f2828b91e558c92344aaae5e6719227df6c18a95552519095499672b1265992f254c48ca9228495afc5c4b8c125d27372928c88aa9afb13a9792897958fb25e62285498b8ad524979ba3c559262ae2e9f11ea0853543ae9a32596a32324ab23497305579b85691aab0e24a91a97a4cbe12c7))))
(br 140
(k 8 12 0x49c96aa491a4e196a548c7d54927a0c845792329592505824c523908c196c5c60a52234579827da683ca5a57d3496ca54a263510fa52abc3e946c16492d182648cb52c9ca4ace2965333a795d12e98d449d3044bc5495cb432d1f33a39474c43e95a4eb042bc9d92a952d4862ec724e4ce4627451d358233d314cd650c14996e5964721183174f820d464ba756630464d35474cc59a2b2b1f62455664ab48a94d24e9225c95c55028d28e40a758f09)
(br 132
(br 99
(k 8 12 0x45d2b5542ac9797cb5372569687d2b652989379292919aaed6642fb2564dd422544a93a8124c97a6e71559830fb3d0d1a6ca5410f23347d50831a86822823ed36528113f4b94e4fd0655d1df617c55a569724c958f649a3c1ed224ad26479f43d91ead12e1ccaa9564c9c8ba6e49d3f24d5926e59a841f4c14986224ca11c50241d3f4a52ac99599625264d0c9487ba3cac4b8cb27e861313999b25afcdc20d9225c5392a7ba3c9df67f28e9b8f99685d50d8328c3ea5aa19ec578beaba687b25eab56838a054926226349a1a670712d25b434f5f2307472acada4c9cb2a532b256a093d4fe5b2f8a8ad1560712f8f6aba387b49cb455a573713f2f85f95b262e8d)
(br 87
(k 7 12 0x2847113acb0712d996c916a4e8651c51aab28b233044687d33652334b732d1e3ed232dd3a2748d558710929c592509f49d19291a35022569724aa2b2446a532331be4679025088125d9a0ae711064d9e47d106388fb1ecfa815a8659c4b74e87155a7c939f21364bd158295)
(br 75
(k 7 13 0x8d325230e62e92691ca46491eab0cf4e8fe2753646a045554396a8a20c9b1ccc130e6e25737649299198c4e89d4d89d2164e468b54092650d274fc93b3e46d11f61dd564acfe30d23468d152496c844e9033f0ca409fd362052330455a56c993a54498fe26f2324e4e3ec7b1f293127919267f4e89513a71409569f0fe4093a24acd2049d4d956b3)
(k 8 14 0xc17c8a7192ab8bcbc659f28f09b41a7c4d93ecf027e9a96c8d6a26d9ed10ee48c815a992598772ccf62d4c9192a0cde5612691b4460a7d297d88f11e8127c49b455633ca287dc9e6ec948c94a4630c7b8ba044fe6e17ed62525f26e96b3e4e514cf19e9f8cf9bc9e46d14684a5f68126e49d1a4dd5ac948c91891cfcf62359ed124620592b34d9170cf46883ad50250b44771424eacc19d27678c92d468cdd299fcac938d19b88d0fa4693acf9fa6c9f5ba8ca9a521f627f51a5ca65653d3f25729918d115f7ccac9f27f239b84092964a469bd2c4a696919ecafcae2e5044a9a26593efb246325f620c952cca7a59972913e4a8d1256960b3a5d1e5a4b4b34accb1f2205668bd2d935306354df226da23ed3e5065691cde4e7f))))
(br 138
(br 99
(k 8 14 0x3e5432e229ca39dc9d2b14a6192f53a5ca09492a64a0934ad4baf9ae2e20c972a5862972d4cc2a54e92cbca4a4a3d896a9e77277cb2457a5a2a48d29e5e93aac94a8e2b4c12bd922b49530d4a254cd408cb20c8525c4bb04a3cb44f896aad2aaf388cb0fe21a0c41a7c4187ba3a5c64886a31923269a256823255a28cfac125252883204a53e841a859aaf25227b694a5f212a8352450906a712a3da5caba394b2d93865a3c2fa8c6590695887949224b8c43e64e95a2e23c5269a29cba569fc9129253a5e8e1f2a49fd4b2d25293a560eaa31cc711ed9215d2b4cd4329295c5c28c6a99d04a1ca50214e7b28d4aaf468ac8e32d1924b94623e5a57b34659469695e42a3552fb)
(k 7 15 0xfb45c4f4ad7dc8425c49abc7951e4e57d2727f4799be45195e4fc99c5d214192d5042ce5ac34b94325c99a2e65c8df24b4af09695a46a473f08d9fb0d2e4851757d0c9689728e7e578faa90af8ba42254ad64c9df72928233499a2e65a3449d2a4699ac97cd1429cc328e4fbed2e152fb10254b24b530d4622ea9040a472711f1738be4549f23e5968d1f29513e4aad55eab))
(br 139
(k 8 15 0x3367b271276899652cb5c9e532d0b724ec74a65a9b93349e563da8449a4223c4192aaf9692d0cd57aa54349e46ab14b4782a6968f5795621c9358d3f038d451a4947154d2cab6388f2bc559973748c4c5532d9994f514b9cb4a5cac928ad2565a53aae4ec91520f95ba74689528fa58a58e6cb1ed5e3354b2972b284a5aa58e16f4b2bccb296a19091f27c54b2c2a54632d5f4b48e67070a16689bb3526304cd0ad336b252b1e862955224d23093578af31c9d92a945351e3069e2bd27519695d5353d0f92959325196989827ca47214b49e9474f54d5299251d3116b2149d9e93f2768ef927a5793aa5928a694f7cd1ca6a965a29642c709351df25282b55663be64a4f452d254190dbc5194a1cd965353f1076b27e0f73f9e94ba6a0428c7b57a958e2556d2dab4ac33d64ca64efb)
(br 145
(k 6 10 0x9d0977cabd2915233d413ecb72a55f2116633e563454190d2c52e421f73d7c8a79a2f928321a28a7be4659f72129e67b465327129252f91966789f33e7a94c864f33)
(k 8 13 0x1210b341a744859a93ca424b2b93b1c31cfe30d1a24e5d18e68a949321c389262754a9f358235a2c730cf62748f13a47982a54da5c68a6632c25d37471a2b79092916e4a6763db445b92a4f8b732d5321093d068b2b96921146b725c51e429523a65aa696b509d335523e454b1e5a10252a5a4b5499d96ba0b1e4e266c709d3353654abc9685aa059a544a5937654e84099e9b2a6a72f057b3cc3266b796f39b1e8624c7d4b449ab6a22aa9d14b2d549435244ed54ad2ab3d93ca4428a14e8fa0fecb498ad4b49bacd0642fb1525bc93638a912624e764edf6c7c6895996a9a88a931ca8849abd534b9987d1514ecb7cae4e1f52b54b1e5a25a95ca63ec9))))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part18 : ClosedState 218 (0x6001810000000000000000000000000, 0x2000000000000000000000401ffe000010000000000000000000000) :=
(br 129
(br 102
(k 8 15 0x7f8c28d91b8487b45a8c1fce69b23e42d0245d0b4991f11b98a2516424991dc4951f67a2c4dd1b4551745a254623e91a0f251f5523fc38a462d99e9356891cfc7caf62064644c7d36b71014587f844a2e82834c845912b707b94a1247e37272a54640492c55094a444d0536b52562566a42ca6d2d230fa4fd2b41929270a14092a5aa473f33c5093649d2b1f12a1524ad2c9fc1d272bd9441e4a91936293417ea4e7b22e8fc2e523f4b713d4f1bc5ac7e36b30fe5195a4252724a8a9274d62f5f22e8da4e29717455093fd3d66c7)
(br 81
(k 8 13 0x46c8dc248b10ab51125396a45b142258a23e9ba2e815a88aad65240491304c752c645399f27236458c746d6654841b04c35288929480aa58afd0fe4fcbe678b529f177f8a7224c30fe5391233d06b740884ad52a46d8e1fd522dc91a365f0be3d8d64dd2353bfc8088b5bb3ece3e4952a463a927c9526104592b53b3c895b8cf254895a95281baa34a991a43853d3724d178487b8d9fc91a4ecf3988b46c9592aafdbc45c5ca97f88ca2e8dbfd8ead)
(br 74
(k 8 14 0x262c32a68fa9c34ad42cd6b430cb1ed4e59c9c47da69383f88fcc5a6c3528cf49d6632ca70e2c35487b30cc15a93549ca52d4859318b9318ab1cffae9b4b2853b4d43a68b37c8a90cf5a9675daca92a0a72204b316745127a6d06125049ba8327949f43c8fe4b94a54884a5ca5929849c5015aa3449a169f9fe67849b4d430d2a942e9631d0924ea1a172926e33cff91cc48494342e523fcc729c9398d2ce250449a8645e4e85cc463a369fc248dcd582ad)
(k 8 14 0xa8a322964a9ac5c7c94b3741c63cb39da6e4dcc78b8a745e361f459a2ea0a6afd18e8dab429ca96198e8d3fd3c9284cacca9294b52b6522b42a4a161c5e6e1294d4c2b315259b0e373f133465234b83eaa4a12648b5b83fa04a9052cde321ee525048d8a8ad234a998a2d4eff0ad3f68a4c51948dfe16ea1a355114a5696b3f26b0994b3c809494c5821254a5faa518e40a344891640b154e29498c2c9da82958a594bf566202a507b22d8aa75a8ff11a3d87b36a9c9294ec709763acd5a790b75096a528a72a4a51665a94b5d3684de468dc244c96a52953254a4fa1829911b59a144b9661c50aa91828fa95fa1fa9913262a9c98a364c58e94a942949ba6ad4f359))))
(br 124
(br 138
(k 8 14 0x244ce405a695294488d3808912694b2d0a4949a6a7b338b9394f63e9792f939b48090138897a4e8bc05521c522cd0a350ab4939a64294a47d27112b8a44a11c4a59688125a93ae2710ca40aa49166df469a86549434f4359532d287338ba162968d2b52d25a56c9445d4a5351b3d14d5495acd93855a44b8a727115a46952a712d54c045695980a832597b1c62895a46978a4a047b93a9cb34a85368280abc22d469eadca94689fdc4a7a6693c0499a4e9cd059b45)
(br 132
(k 8 14 0x4ad2f08f5594e15ac529655cbd473314b4dd473f1425691a234a13983ca35021028d1ccad5188d668cd55abc4dd43459562b4cd85b1c3896e5194e28d424a95a20c9529c5b52a2559a9aa06a611a66946fb42d8e2969e96f4f65a953341e4e250ab55626c99a8c519365b956cd2a299d2c28d8226d6e55cf66f2719a568952ad5da29474ce6f230c73e875146459747d2155a21c9509722d5663a7e1ed42adb085598e9b8ab4dc97b1ebaba893b0ab66325)
(k 8 13 0x14d15155cbccd49c5489566cb40fb279287d2dc0c6a557953332b51e968508fb52abc52a5e51acc3eaa4a0ab58f071564f56750c5795afb4ac56aae4a19b4531ca094eab141a2cae6228a8d2b25368aae8ab2be7a1225791eab66842b1495c9e82516461475d15a55b366f3199854abca08a3294ada88b72a67e5444de62a999a3c5195e5baaca58489434b3351a4dc38d4455cc552c72e652d539593d2922449566a7b6f29d572796c5c15b41928c78b8a52ac56a5b259992d18ea518ead12d52ace4e15b271315053356c944991a225662828f5685d2254a2b5562b425d8e59b05011824695b4197cb4f211e609664bd1747c8bc9d572d097999311569ba5f2d3064ead4a8932a4910c77dd9457d1463956a88ad57cd4678ad57a6b331614c53793ce4578a92b58e254ad55cb59b0b)))
(br 84
(br 74
(k 8 13 0x9ca4aa69a4398de21cd2ad1664ba0ecd2164fd35248a730e5a18707a699a29d5a6d12d31d29519264793f2529fab62a2ac8dbec499870708f55c2d1536863b0c34c541d4633bc2d2e7108390e711d65e268ab28d0725c45acd9a25c8f32c8526a94bec59a9cda0ce389d4fa910876184bb0cea41c4586537acc976687523c8507555bec49a9c42b0cda41d0b0e3293e8a730d1aa119a4691ba68539874d28aa488ba6b348d8a94d22a27f15a6b364a12f8a8b32948f4be362948f85b1c63cfe5a48d3f23e91d348d4b66b01)
(br 81
(k 7 11 0x911d432a7228501428eafd16a7f8d245cb597b343ed42ad08f4890607a69808650c26923e3fb0c329061a51e917e88346a949f8b523495bfc958cefd8c8cd2d450ab480a362a97139464ca194851d54222d1713245a15021d4692146696a8122e53b1e02b324a98a5245d1e9384d90f2f8a83fdf73110e478fb93ca515568612b4a122e5b94a8322b01468b530ca4c5ca4cac5296a46a3c61b1c8bca65b07)
(k 8 16 0x454809f62b48d8acfc9a95195a6623e7e9720e85a2ad31565392e1dd264b485b4d1e23ca746b1c45880a95363f4fb559671b15659a0e2cd23456ca4cc7dcfc8b9f6c715659a0f531fa8ca2b651fa80cd4d22ccc745c2791f3f0d322d1b9fa2e5987d6398411eab1a69b5290129d3f31d6683d4c558ab639dc7ea7e8ba0efb9786d25c5991f4bc045a8a142c542862afb12e96c1d8615a9746a1c599237f88dcc52312250ace2e4cd1b20cada62495294de560fb2563a5c4895f92906b38584be7e9b24a31e5ab3838a4a44a7a56a49c442e4a1f73f49672a10710e29122d2b85a5e1433946cc62a24623e5ea2c5c46d2445ce246e9b3118e59cb457a36638fa46d15b2c9602cd)))
(br 89
(br 141
(k 7 13 0xad4f5274d445e9eb72a229e4e334ad9ad5492a2e3352f9ac8c56c64a3a2e429494d9531479f99b651372f938853356e25f498cc04488835191942a4e66880a4b3fa586f2aca4a4a9594d9384cd25014967e4fe6a57b2896a964192dad94f4f1253fab73f47cf629450a158624f2d29319212a794693949a9d2e5efd14945d5e45e9e22b2d26b4b26280937279788b17c7f25f2d4a93529e57c5d9b0b)
(br 85
(k 6 12 0x7721642e6a3790b8fc9c2262e0ab4b85842c0456ec6a5a5a93c5c22dfa93c544948b3b92545e4f0b1274a8a156c265e2b4914669ec7)
(br 99
(k 8 12 0x12924a80cbc3f64a53ad69da572724e14240c94a79794b45492cb451c9e031901764acd5090a28c87568a1528a52972f4d42958698a5f1527e57a5f2780c5c7ea324665e244ad22c609fb2b4662e13f4a93f4bcae4f092124b484cae2e1bc9318ca094154e9627f259d9fe4f0710966a4e25c24c8192a2e4044b9272545cdecd12ea984325c7f93a56be1132d06f45926cd5786f0de44d2c84a0225ef625b254d450d7696770de254a4a6b2545e964bc9e5f0b)
(k 8 14 0x504518ff4b1278bc047ec6466a9a215fb1519aa587d3349515f4b93c2c25cfb09146858a32be2e8c8af4bc3f96e85c9519848791064db34af880a56967f14b80a2ea393d4c3f47ecbe2a52ccb0ba7f8ba3e52d193f42b62a7e9e44981ed032526c8350b355e5445baa24ad179ac2452e2e5095a5291752d02fd5194b32d3147d0722a83d25172966592a50d318aa0ea48cd9ad944da7665917a5d4c9d9963f6972f22eb3a5e45c4ad24a4abe970b93895c251546495bf44dcbc5a92ac324ea5c2d2f29))))
(br 99
(br 87
(k 8 11 0x1252122464a539ec2851a7314e37925a5a2cab12224c498f6a70ba7ea254a1ec29cf68f10930a2d5a1c4a722ca5871969274be630b46d09469e48d8a7938738b829d5b8bbed1225e93a9c933d895c24fb2967dc5e0e3ec8f22c0ae732f9128d12d469167b568fb3f48d4054aa311223c2f9747145889419151748aa0e8da0cde3f4811b47120d561c41c47b44a8c0c27f3da3d5a22a83a36830fb4ce2a84a0e2262ea32123e91241a4d1acd)
(br 85
(k 7 12 0x8522e849e425a84a83278aa2e4043d95a4e4cea525a7985a542849325e4e25c98c9e168a840923158bb340f709283152964e0f71b15b0969a334f0cd115669b48950884a5c8950425e13312baa0c543890a43912a1568d349c3692e7940494a4f0b4a88b2146d1422849ac065a2855b0b1354486d50bf54b2f1412b4a0d252f699fa12ac33f636454948a596bf62e45c5be5652e2ea314a5095a53cbe32ff)
(br 86
(k 8 14 0x94a4f0b12b2588d35cbc2344b378389bcd6950822328aa0f2f4fe4a41d2726292a86ada572f4fe127b20e8d88d16c6b135929be5e4a86d1e5351843c944953da3c0e68f2248d9781a612734a90923c89234849e48da12953da9c25cfa849f68708ac2cd322a7137853c551b7f8468e26f3588d13197c2c4950b1b424f24c50946d0b454389d418c7f479ed9a4545f0c18aa94465fe9743897c2c8ab4c1eda685b048da128a92f859c52a8b12b8486b8b860c5c8bc1c4b52e4690f09278234d6adc242346135c5cbe11a610ea46a851e524359fa8b29c4a91afb1fb1b1294adfb17046a9e5a8bc65fea3)
(k 8 13 0x13f14920666ff21245cbc4be7a96c6d351f72724a22c97808289b4851850111580a2cd612f0110a893c87f1ec4b916a113585c052a1848c9fb0151842e6e8b21c1fe369389721e5a42e724cc8b24c878c9f47d9264391630cfe4d5278da2e49c97a2c9385a5582a51163d8d6116893c91545c35926449164044b9acf72f1fa69a4e3f5278b9e54a2127dc5c9cc6c4ad2f8a94f4be36d3146498f7274a8fd1315192f19424226971722e45e82988a350c551aa7))))
(br 139
(br 74
(k 7 10 0x1414b509213351fe47a6a04f52a3e161833551ccc618a1224a515a60cd5473f0cd5595a4c5233061207f47a94ab85c6c4789353852d234c9071b4ac98898b068294bed461b531224a50e61ccda4494a6f07ddbe5e8597c38a3d5727)
(br 69
(k 8 14 0x5be5696a527f895b165f15202a51157fb045599a4c529282a32172f8aa5a4248592b2872fa294142d4394c5696af18a224a529315568fd4d5820833f93797a94a11373fa8d8651c9799b0b558c12acad28d6e25a94a6a4b529a793597d2ca5a9e97c554e3ecfd3347ea029894a8d262809354c54f2f42d5f1b1466690b32ede454c1177306932d464a4d2d43978c326ea70da232857ea2a66aae3e1494a54a5062a45582fd089a0987437f885d2c404615294b608cb4b54b8acbc468ab41a8ca490b23602cd57ccc52912202c55a88abf5356099624a98bed4b12d8a95150d2d4d6968d092c55f64a5254d69741126a19f72f15346df6cd578cd2bc98a5a60a8cad2348f94b44983415b8872d444a8c7f8c1a5a6ea5285873f)
(k 6 10 0x55cbc42cc35b9422848948d5648c7353c6c539fc22556454838da3f932b51268d3c88f132235129366abc215425a84795e8d29695ade0e16e16d1b232fb57a348aa32b54487146582a3)))
(k 7 15 0x14ec12b5312ac33c5a9873fa18c32b5a7290a3263331159ea5ad326c8aa6327559415a93554c69a6b292527156891cdd4553d2f26f3f60c2492927478a0ad438ab6530712e2d4ad2ae2a2ac8f9694f09e57d2e8f33e662b5094c455b364f0b23e29aaccb666ff0c3478fe4d8a3a78a726e8e9389892f4d5833d26acd849ff1b)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part19 : ClosedState 218 (0x6001800000400000000000000000000, 0x2000000000000000000000401ffe010010000000000000000000000) :=
(br 140
(br 144
(k 6 10 0x5d2e28509f45ca240b052519e5e5836d23e52d3391d743695e9199e14582ad161c28c73fd4b575832d)
(br 151
(k 8 13 0x20293aac61896d34a5a5aff53a4a9992d151968c17e896d36034f49533a491524a538a12055626e92a4c7fa9d47a5bf46094232e2b0baeb1c5b69223b49ababa9c95752c53a6f51a68ff4a66253ca5d358230452e9e92ca62a30c53dfab688d52ca5bfe9a535f6a7525378dcac26ea1a574d4287b22cc113753d369652c85b1e5a1834d4c498982fb93943304a5ca667170a92ae4630d333ee3642cfb1f77107a4b8da9ba8452ca9618a9a7c0459b3c699464b93a1b58e8bb065b35)
(br 81
(k 8 14 0x1870345cb32a4479fe23e065998e31e2e0ceb7b1df6911664dd8e8bc048ba06248569e47d63b048d8ff9da56938fb4e6de40cfd9b90345d06928c726ec34951780a048b9179b8c240d1731c9d609394ed3747c4dd8263ccd0249d1f4dd33127a4cb6031d11513f032a459925639144954963bed2231c819fb31308b6a2b612ea8ad352518659a6e4dd4f92906fd40ca43fd173eee25c502988836094d4b60246ecf35)
(k 8 12 0x116b714247502b523a29c7d6791d1edfe3b9351ff1d40b045a98aa915a4ccfb47a9e4ed5d3edfec718eb308d4e98e4dd822744eb1cc17e89a9528d284c1968c799c5c4c70a25a98b1d372a2ffae95142d0126e96bfcaba48b32d4fd4cc40d0653b058548d0215eab22e4964e818c1404a13f92757b1c8bbfc32caf6393145c96a62c77fd74939039d92532e562d481a4ecb9ba069a31c969431714e658fd4de5614e92996af8b8cf81e1440cb331d234915e53a4a659278e8b0a9acb7ea065279))))
(br 90
(br 144
(k 8 15 0x8b850aa634cfa8126e8f81d7448d6e699a24488bdb49b2de029d1172d0b30b740964d1b692352c91c0d070d349e0efb28652e4f179e94352c97132a996ca43fea2116ff46d035b89bce4995484ca6e65bfda624e5b9521067f40da75329691a5e9994b958d39cbfc7f9033fe471bbd92948d3710650ccb524a7459a20fe53a2d0146e6e46e46b72469bc9c32d298393d197377fb4cba2dc9b4a50126e2dcd3a5bfc4c9841a536972a65a26cb749c698d351bfd571d)
(k 8 13 0x4b41565247f51b46532712740899a06a22865a52c9d22e9ccb63a48c549a3270d31a72f68cb6530709f6989f99a2e306361674b3c92745ca8983492568b9425253768ca4a5949968d193c965f0b1a2698a354868d2ca98d852ea68db46722368ea56a9236d10a399c5e524f5172a65aff1fe29e56216929488318697a4a7d2cc7dc5c8ba36c207994cad17509173fd8315081609fe4f4a19294b2da92a4e14f4ba7c6c50ca9a5bfe3a11b8eb442050693936c1518a310e51c748d90211e93b4c51c6e3ad122a47502c1a4847da6938b326c47b4c2288f85a0447aa50e5b52751b44344ca3e9023ca8653032165250242d3349da213a7f5988d42e0624e55a372526552236d140d49919331a3279b8a9182d196834617371a33340c9994348c68cde0725123819895b468d46373d21697ada48e7b39456b301))
(br 125
(br 141
(k 7 13 0x4d527285311a69a94359266a326669c84458a7484f651abc7f95e7eaac12aff2bd5627c99a3546a91fa468f24544f9532929654cd53948897c9d154e5422acff68b1423c9f22e18499689027f0fea94a84fa844fd2f7ecc4f222e6897c4f952409a27f518d313a4a65aa914296cd642c304558f599694b215599892d14251e5b159ca42c1)
(br 133
(k 7 14 0xc31871725aaf95ec708f4b88b30cab63855abc9bb0c7e95a4de729988babc9f968c319d42c715f2bd8f4b988ab30da22b25662a07b4fc56629cb1c8160a546994b478fe32e9e67a1c52e5245ca4a9729969351a329999352f73115ec53064f2f)
(k 8 15 0xaf4cc94c9c4b52709f51aa58e61c9430d1e286c73f95e1369d32e5e9187d23ca1b1eb2254a91a69389d4b552c72b463a864e5a6c394c849a848aa46588f618c529ca163d2e523153518aaf26a31535346527cd2c62925638c768a62a9968c130c63a7ea5cd457855946654b58ea990840abc9f14e7ca74ab13a55a8ca5a421f26f2bd215589f2744351b1c4a457cc54b296a1c858ecb1f25192d4eb064f1718a4b4539468d63815e33a54a346b1cc340896b1d824ccafcae720654b440a8c956081a4da2555ad32a4fd988c350b1c53caf63a2eabac8af49ca911a2a48d48846ab4fd988952ad42c715a4087950b14469021fa97508f23f48151b0e521438bb1cab0a156ca6420a98ba1c46902a322f21242cb0a98bb0c3c95a21c7940b14285179091751b05f315)))
(br 145
(k 8 15 0xd190925485f30745c9094f525213464e48468b166652d214cc2be97278b88d484a314e9d34cb32b43c946c58183e58aa14846998a818aca46293560a7a2dccb4ccd12669f9092740c9d13ac1316024ce2f371a61fc99921689214d6069b2063f9034da8426d3e486064752168b4d8215268b4c4c4f30328d8a1a28d22ea31034c9a2d35bbfc27caf202a38b9523fc9b27ca3818a36888726c3e9a2a310e4da844f9a227ca781b4d6e2bc830fe9b0b727da24a8a727e06d3609671b091658af28d8a0f2af1f2c525aa7a3e46d6ed12ce0246c468c57cabe2e34c54946c532dfeab)
(br 105
(br 144
(k 8 14 0x16e61d2ca92672d296182d12a6c3ad95b09b60b44adb0e6e2b6c38d85493f5b0adadb1c9bab622e969cb06671d1064d9962dc797c8a3b0d1e1acc3196acada30e7a8124aaa8871fcb71e5f29da995b32c4aa4a65925ad95b32e6612d99b2ca5ab7257ccbd8e7f8cb56cff31c142c73fd825bb4425cf64bc47cacd6c38e865cb44b56ed11529ca5ac394c1c8f93e475fe32c8f5688fa2ca15b98e26e8b32c1e4a19ba7c4d5831f5388f23e3fe3ac12523fe3ab768841d168f2751b32c3e95ac7928a395b51e6f5f2a6a5a8e4a66eff2ba2866a94c7d870305d30483a85554f4ad2fa29d42142c12b6ab1d6392f558aacbc9eccdfe554aaab65315)
(br 138
(k 8 12 0x519528ea34a69464aaab49292aaca44e4aaca58e4a45ed5b2f6add3d4e4acbd277cd847ca724950e2ad2a1ec53a1c796281ed2e0c68f45a5479618f95ba845a4a14f41432536cb44a946ad15d97bf58e12ac32dd3d28ec78188fc0c819531b2ac459494795a5092f53b1e3a4fc29d8e81dc42358e4ad03618792355a952ea40cf22b6ab4923a92aa653311559ea9a96a3a29c7e8ad30a5662254254a3ac9d555a490b09722cfa508999ad4f2f49ca37c9494ac9fa3e4f53e4ac0e364e549292a340dfec1)
(br 131
(k 7 10 0x30cafa972b18e619e460a1c52e572512b1f29a2fa50b1c3c94228d6ef99284958f3d196a9a1631e934b8ea532723e53c50cbca9a5e4eb2e4a4be53330d11a31d182f94e92f09151d34858a5a172fa6c9c286b65bd2b05f68d6d471d63851b1d1f7f8f931c2172f28d86628a35bb46532d)
(br 133
(k 8 13 0x15f2bc30e4a94be4afa9f031822a6b732d030d6c70cb92d1d1e3053e46cc12de9e8715f27c1f553391334b6629cd1e4a22c7f27e523452d4e5314a64e2652549d2d0f29493796a4f31658a1237313e4992363ea5a1027f25d1a8f6189f1031f13f1b60a5413563cc64a4ae52292284cb7cc9666524f908b275379ac7c34693299689f23d3318631d564fb44688a994d9c9b89f30eb61874b98cd636534a4c9452d8e296aad35a33112d68ca43065a92be64f2f)
(k 8 12 0x131262c110230d0a9f0ab9298606f35d3c29881234d647cbd4e204a114f3142b1c99a7a53cb79432d09724c56942abadccd8e0c798ccd523055306badaa6aacbca8a733d68896a7b330a31fd864c4b4ce666c718e475532156e11f4b9792ad118e23cc39788d1f5464a93196aa63656caace53123699cf48db463eff083a7a7e4f55b296ffa689e94b7fd367227c992623f952c39a8a718e5bb444f89f4ab0e5227ca6a9627e7e1e66ec32de4a49c4d89cd25254792995b0c46c979f91ba7b045094e628a7b1c81608c7116c329e96790a746c8dcfc68996ff6087f19645bfd6e878e86b2532b46caeb14a9a369bb04b729a9aa629488d9ff3160a563f03)))))
(br 150
(br 75
(k 7 11 0x1e4949569520f212b426c9f2a64229b333fc7ca431f8093f25690bfc5191a8f15246a760e4acf98a8a14bc4ddf34b85b0c4ae1641c689f23e60e9b3f44fc2d3a27c2569b27e3b217fb04284d1ada669393315d97d0ca494690cadfe24c8d0d64992125596a91fe0e14e619fc29d228d18692925488c33e47cc9602a98a8a13046089550da4509dc4695b1aebf4b26661959524f992cbe16c7)
(k 8 16 0x11f11f8d98e578c72be970b2962a44cd8f4b8ebfcba94b49e16f90859bd2a4541e54e54bfc57892c9c8d97c2d8e910a9a7a164bd15a484cd263a30cb34752723b4b9a8a332c9292785b1df301054cbd4b1324689954a4f1d23651a4f1f80862cbc1527722e5f1b0459f2929dc3daa27ca365ec749e16d10a9808c732c9b2ddff211012349b25ea5c2cfd27e2171b4ace4959f24d89546c547e936b321642ca726c9f8d94b485fec1156184f2c5458c52cc52e6a3c92a68a431b3f9212549aa4262c6c8f2ad5e30cb30b6931868f1fe488b6871fc8da160ee3ea530b1374be171b4a9251ff1d1fe9ac6d0f390b32ac7cc95014381fc671b66294c2c94a352b15638c73e46098e9518e41cb0a971794cf45798a6083ca4c378eeab63cbe4ea1))
(k 8 11 0x22c9b0fe859fa21c7f4d9948ba4222e3a485034dbfc3c9261fb1b40d1621d3e206794db149090a3160245c42c6dfa21c952372f8587ec5c46c0c52e4e97c2d26c72362450e46d36b711b236b79084fc0cc518e8da070b3c88b46c4190345903478611bc9f23e370b2352ac31fe3e5538f8c7262a5b1451aa62e30c9731e16152a332c25f258581124fa8cbe2ec77e89b32cb712ac79091f314a7b1d0b938a31469aa56404a32a62ec511785b0c8586f0dea742e2e31527a7b1e36ab)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part20 : ClosedState 218 (0x16001800000000000000000000000000, 0x2000000000000000000000401ffe010010400000000000000000000) :=
(br 85
(br 143
(k 6 11 0x30c8ba02909418a98aaf22a8ba46519324bc9aa46a32a6918a3a0b348ea7a10a56d66824f6471711a6694656866946af91c558a4849718aa3454a0a5b1761ccc908af4b62a282993461727)
(br 133
(k 8 14 0x52ccd0af234ada599b4f25a315f65156352c399972d4e431ccdb3ccd263354b29a66ccd032f0d14254b4aa722ccc72bd2f4e884b1d5a4c4d152c4059668cbe5b2525e2366e57a962869895f7d15b59296accde6629607956a459ac709566abc638cd57a4e5b1718a568916689711ad311a66b1c4a99aaf49863a34a0b35031509d25a92ab58e4249d3ec5258ed3628a12ccad2fa56a9a15b494065ec53c92a10a9a92615a9f9bb1c40a563d8811e4e224c814cabd9b2724e25b1749d5eb7)
(br 132
(k 7 12 0x4bca4ab29bc5c4eb0c97936599869709e8aa4622d37479414548d283174f9865ba8c0f32f14b49a464793ea362c9c2158610a1e4a349a468d62b4c4966e28c4f95acd12954d433899a50d5b219385693d96c9c668ada0b148d8b8cd1432533738a7440a6a204922053538a34aca6aad97b1c5b9272353a11a3c9c49187938a74235022627938a559a22448d9a448989e53a7127a38a858aaf)
(k 8 13 0x3152d14690cdc31e4296cbc152856389928d2f62c9c2a27132c66add5e12938a4a50a62a96384a49f6395ea90cd57ade425449098f4313e1bd8f5f1324295a214adac8af2051b4115e4dc669872b54cb457c8e663ec8f48cb71cc204934c881264909c52a58497a7afb48d8aaf125214ad908912149d314f26694b336d63352124a42d05024b4af49b1e4f170a162a522bcd3958c519aaf918a315265838b356e11a5199a0f2a19ec8d4162abc2368296b1e2e14256b1ca695a21448c8b94e8db09e67a51b143c94d293414065a1034d246969c55ecd938d3234a912a46b2cad20249e461bc8b244ada0b344688d408a7508bea34ada08af34ca791b165f15))))
(br 105
(k 8 12 0x24f0308d91c244bd0f1522a5187d47532a913e42d2a4a49d28d8aaf2124544cc50c55f7271972f1430b5787da1c7da8d52c72060fa511952d07d409bc95a467f8492f1fc32a5a3fc254622c6d09a9924e174c78a897b1e3a8513649df68a85d1e502952744ea8d3ec107d25c4e9031d83a122562a14f4a6571509f4298a4549091e8acb6570929e4dcd627d370353890a051523a8aa5212d949c52a256426f22a40e4251a7d52c308ea12996092b4951d4e865a2b3f1964a65a2764b0727f231424b55240d3a8a89d94c2d0e49c9492b93c1c94c2493a5315519074752d0fe4067ec113f54e56a128221c8f6192b9292545a022568b81a7642b7)
(br 125
(k 8 13 0x20ca32848aa2e2766f26693cd6424d546ad25a45d3a4388d51aa44552d2164222e8a83c97499cd642c756b2c45d164e8c70818aa47334392345c8495f2797846c251711b1551b144f64e85a2e12d2ea542ea168a27a484f2953146d40856a8c1bd5b21638954b49fc8493a2ea725a8ba8d3ac108d1029d9392724e95c8e0e24c818589348c93cc5218b90945c66c2c4250b12e3ca0f2145ce6ad6593d24f0b45c938a156c258a54d6d1372d2744da4e91927968654ec242764e96c5c96c2d829912e0834bd3acd41d0b2531557857c5582cf22a2851541c979093f4a8908a154c5d4e275254a49fa532b45454c1c40c5d46c3)
(br 145
(k 7 11 0x2ccc1152cb1662b4810e29d608a965a7c4e89b27c9d6088ea9cad27d8aa10fe09e9d5183d9369931440b2d5e4dccb56a34579065184fe524fe6e53a8e564254b081a4a6e80cfc9fc9cd627d1f4fc8709f4fd9b2713f8fa8c809324a61251abd364fc872bd9614657ca44fd4627ea39bcac4093a9f95e43a6d42b7)
(k 8 12 0x1092b44cd0e9f1351fc8b5193640d274fb0445d1685b1c49e1285b3c55c9d9088f27c9b2a44dc7e064ae2e4ad433149b84a16c31039588fc2c9b438cf13f27f2984a2f2b24e81a129b51adc858fa568a3688751753a28c9b27c265464d99485a758221c8494b8b91726e521f53aa35b8a923e4d9524a54b1cc9d5ba8d8622c49ab30b26a5494b85b0d8e2521c5014e871478cf4ac8f65abc80a164ad21a2937264ca12a9f2173729d3ac10609a29f4eacc5490942e6e41d0b9491e4250742d3ac303fa670745446c2d5a10e90947255490b61b1d2f2d)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part21 : ClosedState 218 (0x6001800000010000000000000000000, 0x2000000000000000000000411ffe010010400000000000000000000) :=
(br 142
(br 144
(k 8 12 0x13724613eb79ba842bd9625ca96196eab09f608b79f827d3ac193b4c698a934cb34fd024dc9b34eb2116c133d6e2bcd31531b136509533791ad4136ab12ea934d862ac968ca50b4d6e1168513a45a5cd36091b1238da7c9593f9ba2c26f3f45a6c9c96e4fd16d309b20e464baa56aff09f22d6ea1a4e49ca916f45952b7152ffa58a5bfca1ca65a1868f27eb72bc7f25697a7f5b0adaa56a65ca4a58a9ada5eff69868b4e4707286838a97f8ad98267add592564dbfe8230454ad45ac6e464a527182196b72d53d91bfda703)
(br 129
(k 7 11 0xa1a168728c2cd3f408da50e72a12367f91ba4b0457e7e18a814e93d4fe370111622e0e9f8c140844a053a9488332dff4116e5a8a91e533a58c15189f93ab7282b59e8a7946c127280b1462a34b58dc8c4795a3054e23cc12a44f91e11f4ba1ad42a54b9fc1c538cb608cb5ad3c65982305235abfd0e46c62c8c60a472729ea9c7c83982b70cb40502a4847c04a136ad67ad3)
(k 8 14 0x11b41c2ac977fa0ea32372f2366995a4c460bf449d5657c065e4ccc0a7e99c067a235473527e2dd318d8a34bc94d2d27968ff22ca4a5285d2c405419f90b60ccc9f93fa4862a16c127e6298281a5a5b1b25a9fad3275a8af46d2d2373155c5c8d90220ea16293a202d30358db0169b048d9fe405a625f1b3fe46c5538a325e8591b7fcc427d4646dff231461a68dbfe621faff4bb0d5648d271a687236699562ac8d80a0ea35bb444e92727451a056a919275590b40497aac2be16b516f238dacc48cb355880b2d2e3453141da6247015a8838516286d2356ed325cb5438ff4acb516a972cd46a9)))
(br 154
(br 125
(k 6 9 0x44a549993f1eeb71b24f0b2469891a48d2755a371712e3f99a27e8b12d93a7d5a262a98593f49e2ecb11b4267e25b1742646c51464fa7e85a2e1fc9f2ae9ba5ea5cc53f2a636c3)
(br 105
(k 7 12 0x2546084593ec125ac34ec84609524acb79e89191213ea7609869d1162474165ab643031522a58611ad15b982274a91fe25a42b73149084853ea74eb04ad8189f032a1546d1262c30a14ab05fb1b15b4c6424889f2b5235b89892e9f2632f6188728d0322d8a12a6d4b450bf58309152112c33052a344971459394552e37313065f0b)
(k 8 15 0x9f40c3683f8e6cd109404d641912a34f866c6da2b72a4ad12a80abc7fa3611b59a550912affac91b9790146cff2b6422bd9a4251b40c8187f8d897a82fd51b044388d51adc22d1a96b14cd116ad9b8c515ecd4dc66c6c6296646d83034048d8a346a5a629826687f56bfe46a113a61845a469d5985496660c8e0613f2d19645abcc130c5693ab384897cb457b3616971a2314b75195e52c3449f2a58a2a5871b212336164fc9c848cd32c95216d193d06621372a616cb09f84a16c34b9331a2519525bc6c13ea34b58b01057b2c6690151b153e32d2b0991897a2c85a5d66ab)))
(br 160
(br 144
(k 8 14 0x12715e5ab4c23cff5a93434d5e5988b27cb35acb4409fe57841b4d6e25d667d0b52bcfe112b52bda6196d35ba744f9662dd167d9424b892adc94a7e7fb2c949fe3fd6a47a55a6ad0839828b284ab5b92327ac193c5c4a95a5a9662d56e2dcb5698af0b35a89d334ad7d9572719a9b13a2750255adc5a8fa2d55ad3448ad3ecd327a6696a25cd356cdc34cb7568ad2549766aae921375b9f4cd15622e6ead50c244f923246a32cccb938cd274892b56e246cd2b5362d48b166618ff609f4939234db3445ab5422d42056a304c7274b8c11126088f2253ab72862253ab50b78f9237fab5a703)
(k 8 16 0x4cd2714b3fe5a2b4b593a549f896aba60b4d2a19a51cdc69b2c519a6b71965a89ecdd829593c243052a336662d4c116e4ab364f0b10b668c17e8a32ac46cbd290b757c8c6090b4acb460bf6964dc65ab653d2552495a5cb5233ec7d95efd9f880996b518a66aac66855a2d8a7e982a32162351291891a359660abe6627a6599b2311e48d562bd96951f62033d91a047e9022d53ac193c5c3d92351936297278585794693ca5421024ec2cfd4b8939fa9755acc4bab29787ecb448cb355891b05f7271015590161983338b834d3b2d08fa5a4eb72ce0e334998b793aacb385b444fc44a8d6e3f582304518ee6895d26d42b7918c31831f246b70ff4aab5a60cf91cf4334a492b3d93a56274cd91c2440893a164ab34ad508ad3353da4ca45699a33d3f49ccda48cd40c956b03))
(br 144
(k 7 13 0xff13d5a9432327a8499f3721283cb44b9f69185bcb5550b32dd3ac320f3d16e9eaaacd848cd58c9ed2d338b93781d0c27f5b50d3319697838b78486792f099b89fa2ecb30c9b12e2b4b530e0ea97ddb49ba464eccf1973781899b2e0e15e4fc1d17345f7272460a1a7b394588b54ad44b56a4eb0c95996b727e9988b2a56a5bab60e30c9ead4ad818b51274f8b597ab612d3)
(k 8 14 0x41c939fe49ca97da462662a67f2d83c5c34ccf4a93a2d4451b4a92555b03091c5d03be8cf7e92b27e93c5c8bcdedaaa8c519ab5a485b9a65d25483b143f9a662841c0c2ea06715aa747d1072556acdb0a0466893b1455b362e32c83b144bb355213e36952b73144695a4f58ad38196691099a069f2a4a5d0c4f4cf818cd4f62f279189716e56c0c3d91a9510e5688728c9546aa5a645c46d528bb0df73126e3c90b48d9a34c84ad442d6acd4a8fd42d2725d6628c7331449e462aca39b9372565acd8b8fd2b456902870fa469faa3045174a34089b3695acd1a63356a59a5606a10a933466ccc54b4dfe48cd32a606858d38390b15251a171b1a70320e85cb58619b1b1370320ea308d33d0751a8466a16ab21683b4d6e4b566d1)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part22 : ClosedState 218 (0x6001800000000000000000000000000, 0x2000000000000000000000411ffe010010410000000000000000000) :=
(br 70
(br 142
(br 158
(k 7 10 0x24e2aea294a72814044e50155b444c54e5053140e4622a815585bc0da2c50d191a6e80829d868131cd1518c52dd0331c1cc7f4f8c38198f3503fade06d143a8446d394a60608999a4f1710634e9244c0e82127a0c5ea219e4da160222ca5d451b08b5bc0c81a4ea4903506ea5d137a98b757d2381ce5a2b5)
(k 8 14 0xab28419eb75088b5696b031865b96a22d564bb4428499b45fe116ff56b1c6184fe06895baa440881628ff2047fa2e45b14524538bad17fb1d5631d5e102c340c4588dbfd2355b456a31ccf569e44d4ff285865b8b72d59e2021ee2ec340853a84c520667a0eb716e83a02b5688ff10229d42c36395230cb716e5ab3c988fd309274ce2e3f5019aa7c4b9124e9428108dade464cd273f55645c91c1d015ab4429dfe9b956c72a6ce2d424cff63a843598e30d2ea9106538c344853b0cc75093954497548972256a811865b9524e60616f2d83b46eaa322e2b4c229c4494ea94088a946a7508af2a2ad26240aa5965252b4d463a9d3322a83c5d8a4c4a12a4ff41c4592313aff55b15a222b2b1571708b83929297514e5fed15a898a0ed114d80a2a83a04639312855268bfc8091b98a7f35619353459f2f))
(br 154
(br 102
(k 6 13 0x2469f1f6859511fe94a932d8ba1249c4bdf71b18e4992b1ec596888f38c245795b8da6ea0c5e6215f094b91715f0991aac7d9124ba46a9116a088bc6d0342646b7)
(br 158
(k 7 11 0xa1a6a62ab13e4a5a2b73142bdfa98884d2d034fe6e2629fc9df717053cc49ba9633b1d5652c4fdf6c55788922f3111298aad8629d09344509a2ada7f375bc6c7f92a819179b903a0c7c9fa6645c6894e9fade362c2b7809413160723)
(k 8 15 0x4fc55a2e9192ed116e2dd430312d4651b7fb1c2dc974588b63ab45baa4458ff639011ff1b0af9ee9a9fc5c4baa5861acd12a45f5b91922cc32b461b459e46d1924f172028d862986ab3ee2e405312a63289112569022ac80adda254c8c6898e46c8dc5d867b186972468cb3ecea30852b4fd98a4627443a844e512a96199e3f4d14c4519a64ba9c44851a26b655d1b52e6267a7ea109ca86b69fb1cada623464624f3148d4ec52b64253e1fb5b4fd8e45d0b6599eaf1966795b4fd8ead2ecbc9895e4b5317f845abe16504a0cbd318ba1250c56a246d216974f8af22c816599e0e68925c3f92ea710629cda3d99ea112e65aa58695)))
(br 160
(br 104
(k 7 10 0x1a70310a3dc5c7fb147ea463f58e48e4e405278f92731c9313a39a24639ee16ab2462532d40498c0cfd51891c0e7a1fe81c8c8966adc47d239c93d33491a5e27c971a52b072071719f0b94852d6f0716f1716e67c2e5ab5)
(k 8 17 0x2d4c52445aa0491a7f2f4f45a96e2acb52dd2384b343f87919655b355e24461292c3256b73348951873274ff07b62aac7f95650b0c83add1609f32ca75a95632e7e938cb57cbc5a81748f8aabd8a790f64493a23d42a30af5b96a19556246af5086515e7d15ea1288c5217271acf62dcb544b3503171020b6a35089d27d9a20414e8151a85865246124e8b96e9193b010b780a8ccd2028b13e3c8cf40434a0c849167d2254627c8966a056a22ca356c0c2f9061e4cd658815194e212792148aa044b9029d0ee41b34164812f8932045d44a855610653a04538815190ea1618a4cbc8c8a722c798bbfc4b9fe51a7d5ac71966788118e3da85561eccf6184eccb3ea87032070b45c50cf26993f3362f152561fc496199b0925a85939176068aa2e6122a8fa4630cba9ca2f015a88b9fec721650c9381b3d5a95))
(br 104
(k 7 12 0x958fb25e7b8ba16334a945dfeab1170e6ff2ea336167fcc44399a425472355b141c516518d30cd4ae123349dc9e0ea3918ff4b91742d1f2568bbfc7fa132325d56b524e819278492785b3c9892e206d325d4e54946c322e8581fc73509370327e67c267a48d0914b297234ae12cf1a649e47075193110626e0620e132310391c1d9ab7)
(k 8 14 0xa722ac532c9fa4c8dbfc5a8fa5692362a8c8da133d246cd0b78a92316e914bc51c9d3e27e91c9c97c55020f2af0f29f16e8b658b716e40a7498a2a40aaca716e40a8c51a858628d3718b2318440956912473111657a859b170a32748fb4ca1618912842f88b67a8d6e4dc4b94e4e8db4b1234f8f233d172327d51a056a33ca35691707d4191726e7d51ad59b031a63c99a5194e4543fe9a9ecc48aa0424e4e4ba748b88184b345399a438ff51a855629c8110ea16184de132f0a7a4bfc292ff51a7d5ac707b21684a5d8e6794b45d6a25ca1a2e30b1c7db3ccd989394dd3d45c69a868bd845856a2d556cd408418a724c53bfc4f9fe5f55b1ccf14e4587b33d46c350a5441c976596a618b516ec331c619b497438812dcc31025396a29d86975189748d172d47d2859a3f461a852aa9)))))
(br 142
(br 64
(br 85
(k 7 9 0xb32dc1e54ec724659aa4639393f68221c7918e30e03214b92149d1b598ff346469d10a2a4a0a74af22d1249c68c6d399192b48c5788b4f52763d062ac516e548d14b91b48646598a0c5d218a89746c8dc5c2dca928e372b2b691a6e5b88f69c85fe4cd1549e16b5)
(br 91
(k 7 11 0x14e47b2c4ea6e53a2c4593a53974a9a028a90b8d89d4864e6b1165484de2f1b113034ea1c3590647c6b29c3591f81a0d82344a7218831ad12a308b11e538fa9f1fe3452b83a8d6a182538f43e94e42e561f4a721e06b54e885a2a4f946b50e22d6426d54b4c818b551c6416da648d378d95e16c9b2469bc6c3bb4d0e2cc5996c68a6d46a1)
(k 8 14 0xd332cb307ea9da68c8a742b0410b1963aa47ea2a9795e548fd8cb145988b1ec45abc4588b53a1d8aa10592844786d41974519c4b61c656455160ec4fe76832851f1fcf68592317c698d39ea42832169094e71608d342d1b2464be0e85c9da21a64588b35cbc41d3d45a1d8ab51526290b4ba7e25e8fc548191f4287f8f546c10428e2512850e1c64221546a96988531444aa427546c129681ace321164185d3eb4c7f0ba42a0ec50d3909c420e7320315203033c8b327b034388aa0eadb4e42a10448e3036089f1a64f90f039f869c0e0e40d669d10740c6143838a1642a9103438819fca990a5c8083fa247fa5c80cdd5241d01699338ca8d6ac3)))
(br 58
(k 8 13 0x22ce63453ac125ecb24251952c725f190a354921568a96293310345c844593aa360b4c3898e569825984de2e68b04b31fe49b1e5e2b48b9a2c12ce42a1065c0d5a57892a1681a8566cf0c75088b2853a12ea104dcbd214ba7519598a348438a6e224973fd46a10de41d15978975190790b4c59935979fe51c6552c315218251845b06429d1a2ac94690aa427c8ba0ab5a640c4eb4caf1a28ba6f1b2462ce363fcd12a5a68711b9196622552a350adc174854c58e4590b166fd46c3fd0ba5cb4628976396645944459c55a31cb322c639e42dd16714e8a32145690a939177ea251518e57a523c8c743a7c21d2f63acd4222a8dcc50108962880cbc9f3fd8e8708b1fec34492ea35488b0fd49cf2a1246a90fd46e62918fd59a75a231ca91fe9d2b642ab)
(k 8 15 0x119274850fa3d83ea8d216991931c3fe42d365ab4b30f231cff4b8d342899c848b116a716645a5d3ac10a915245a8c5694e9a95268cbda6c513a68946344a0c0eb2918d3274a70d1485a646d2b5192e4197c9098225ca968a2dfeb510a4e881a4239a7d5a25c5668250e428b12e51b4491a7d6a42cad12390a7566cf12114e818e220c4fd969d26c8ba9d3790a2c2747d5189d90a7c4f88dbfd360877fa6c8da8d12d10daa95a868a8c9f2144593f3b9461bcb5206a71828b90a744293a184d1484daa912647ab5a6b71a2146d13990a1c42eb45161b4c72cc344a2c55488b97c8b2a4b71128b8894586d4854ec72cd3a2429710a49d46c51fe1e68214697a2b318b87953a42c712eb3568a94845492e44b44225a25bc2d6aab)))
(br 64
(br 154
(k 8 15 0x2acb319e858aeb7166fd18e5996e6d1423edfaa90b769b0425d2355880a9c44a7ec320285b4453b05a61235595f0942df60f627d564065f231a2d314b4fd8efb1a2848d11a284c8d560ab90b1df755288419966791761bec48e4285b4c9c9fa26d2e484fd20d662ccb791aae8212e439469f966c30b361a16b716681a16cf50a7480a1245c67abdf62127e8bea7242c32bda630c91b44fd558ab1a6c1328b30fb4b966c309d5995ecf50a549e897a2f4d48e02c5025613230fd4256691d055642d4d1418bc8ccf7d8af212b318a42c8b599413fd0991aac8495ecf50b345189d14b4bd3acb918af2dcb30a35990b5bc0d9e1465392e47d4b41a75822ba8dcbcc1628d3236848daa1304619f681b169b19)
(br 90
(br 102
(k 6 10 0x3da548f25d51207272070b0c54192a1ed1e51951246a942e4a42c7f22ac524e40d2785cdc62c8cba9f0732bc83a2a8b4f8651f546b718a2de1249e16ab)
(k 8 13 0x11540c42e7234c7f93b4422c7397b144552762a565993949d0968aac41d46b71035b94b938d124f3752e168cb3c8aa4e819524f87da971740c54a2f2f38845a1c43aac97688d31a259b3c42e0679509b49391b40d8a48da634cc5559031a632e4e91c1d6e50c83a13276781238ba7e06c51a66796e49c9f30cf2a1116439565092ed136cf48587da2c87629032972720719256818d12ec2d9e2a51546c9740c4f9ac85a548ca8d86206cf19ea35b88de24346125b93f2707320e8b4fb167a7d06a6998a485397d8a1344c5aa84bb4493c5c5b8b742d9f032165bc946199e71be89f25c85b3c5596f414649c8c58392e5592167bec49e2e8192790867a830b2de4aa2df450895164fe40d076996e45d031430762cf4ba9d))
(k 8 13 0x59a168aa6e91aac6995e6696ec50ab919a645c2ec84d17d88b8cf57bec539865bb4c4d9274264649c9759aae824e48187b610af2dc84aae4220ed32ad4671aa83edfa14efb3f8c369904619566996461b14f240ccf48e329d19e1cc8728d861465742cc35b8b3146cf13312efd51b0c3395e30d46b73e895a2f1522a819e48388bbf62a87628c549c92a4315106b30af938af62c8d3766a848c94219497c64a17e8a33ec4b967190978c9429f2dcfa2cc4ba465ba1c838a250c853a48ca166aa43c99a508fb6785f29cfd274cb0a31ee2e19d210413dc5cde9ba46cd3455625c5599e4fd4ba1c8d661cc3da8c971f43eb44558ab284d33d94638a758695)))
(k 8 15 0x1074564251becd328484a8242642254a322a49e0f217d89554485a2a28d048ac85a623d42255352a49a9f62a4714ea5c548714ab4d96ad24256952255a6254835084ba559666abc334a31c55234d5a0fd54a1d42c523268942b30ba455fa59867368972cc6d5494b2a4a7952b30e2974e8859fa790f2a094459a2b211163ed0b4252e710e6a1569352cc950953c92e0fb4b9e4a21f69738ab4216972cd2aa965851274954847ea42a90c722d66916691b3348599a7b25c84acda2146c722c459c421d3e68a8491aa58aab09115e5191692aa454b455628d2111684ab5a61a68728d42b707112e7d4394625e42152a31664b84bbfcb7519f5421ec711faa325a22f2d8391b536621c64225c4ba8d42a91523eb452a22c50a548710738c844a9523fe9626c714852eab0a196a32b3142b713e4a8f683a8d3ac3))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part23 : ClosedState 218 (0x100042001800000000000000000000000000, 0x2000000000000000000000405ffe000000000000000000000000000) :=
(br 94
(br 123
(k 8 13 0x19e6095d325667113a7f92e59b4467982599526518268ab480869245015c8d129cf62829d2e4ab122c959a14428cf20253d34d2524a9cbd2b505338e8a925c9d25609397aad66855c860a22a0a671d1028888925eb342ae4f355022ea6cf1364993357b068e4e5274cc99d749ca6753889330b3a9c444ccc33ab063a29d1b4cccfa0893ae52b12b2a934a9941346576da6d149ca3a4884fa4692444c9538a98bf4144b149781ad8a32a235d11655ccc6288b20435a1572c3a9897a3a3151d9ba2648a2c8e89797982a795a945259e28e68d24b4cae5e4bd3312f4bcad018e8a4b3e8325)
(br 137
(k 8 14 0x4c4a08cf98d4c8a972306df2b23b371659b93ba4931304d130d1d95854916c3a9bfc498c328f314551e2b460a2295860cae8e9da9c51e6260a2ac345dfe14949a5c60a628acac92a2ab7cec80a628aaae5ec70b34552e4551e51d1754ca99ecb2a2aa9a6e304b3b7cacfe262fb979530b3a99ed9f270b3b7860a2ac3345fe4c515978b31675367c6c33e929594188aa633d312571597845dad1b24b3b038c96c2b894160911506632ba3895a4e52b062eaf)
(br 151
(k 8 13 0xab3ec60a2a8b2a6456669714a29531a98979db1c52a4a2791239a2a12f534cdf6d32ca8a915408fb18b4952c6c4ba02598b3554568caa5608a0a2471554c5a685294f426a71b6792b8ab24429924c556424d11a2ab8d8a9d2c68c6da63050929c3a90a69b452e8abfca694b46e922268249da224459c04b93450a4e5413289720298a244e602b912e9c9826552901202b91264e516a523669abb316292b8a901344c95064a5d10a21471504c13293114b3eeba3fd1b95a9c3fda3492a22cc59995023fd4724e62b9aa847aac4e9a2a72828915d9b94e4dd27316289b95a910cac123a316bb31528a51a71d1262052759b4541928c14c62a79)
(k 8 12 0x2b59e4962a2cccfa8a4495a4a1a49f9b9474b5274dd9e49c81c5d66d10aa4894aaa897294cac113e4090a3eca72e54a224554549a1a2b94c6aa2dc989a2ab22e7d986a5262a762d340f69d205664dd2767a6624c598ff569d4a56096f4ad3328696a671725affa895f53d3b4ce631d1264094d2cd3142824d725395399cc58a15a912054a4ac8dcc62b7111593a8e8b96f45c56d9498b151553915a4881c564b41))))
(br 100
(br 129
(k 7 15 0x4dc5b94e9c89729e6eff1665062b4f28292a3699b3c4ed394ac52983377f89d49d3308399a2d9e4dd1757ca0a9a6094a506762962e9c8c12954929e56294c19bbfc59982504c18ad3c29c9d2b4a594a4a22d4f99b3e9613a52ced2b14e56ccc528a2d067625c8b1824ba9e56ff0295ff4b94a671724a2ccada298a1fcff52cdeeaa3)
(br 139
(k 7 12 0x1a4c309f2f13a5591e4a65f330ab7f8539874f32e534b2bc214931fc8750a023ed2b44e22c708f5198e57aa43a94b49d8a1b4b74294b2bc4be0221d42c70fa80aa54b4d10e4294a97851d7ca5d3c54a4b2f638a39395eb312620440a25460fa814e8468c743d755a52cae984459265192f43b1d4ac1)
(k 8 13 0x12f478f75c4ca88a944bcaf94a36214a350c544892f4943dd43415588fa4f454552524b2f1273ed04a0aad5a4bd275292f28ca0a5ef711b979454bdee22c65425468aab489a5e28cf72baa5a6e8daa32f32853bdd56a595acc07d53cbc539eec35087dc4d3729e224dc96cbe022374f2bc3dc93428a14054b2f0f66190b85598ad24e9d102c28871428dae9944ad374a497c28a749d2f11628c8b97cdeba1ec439266d23692a56092714e8d1522a68a8514f97a6e1167b90e592925114f97a6f013e9494484329c8750a969a13b5794da7c9c56ca52511a56d0497d7446846abd13252a6a4b2f10489a95422b4a560cae2ac7)))
(br 82
(br 136
(k 7 15 0x1a72b46d274ed014dc8bdbc8da6e818b94de564dd2b8b91757d1c5ca6e81a2f3312ecf0a8a66b9153379594f4ac41ccc60e8aa8a67378194f47d3728aa8cce2e4cebb752369baba27cc353ca3a9f1b14da7cdd338191f2a64dd3e2a35363dbca2a6f0304fb4eee55cce2f3d1f651d27ae9472cc57a8f5d28ec39592b4dc51e56af15357a5a32cab2ce8b278bc4c9ba36f7)
(br 142
(br 129
(k 6 10 0x101545294cc595499da66a2a634f2865754d9595d53e62ff2de63a667f81fe87294e5338ba1c60902274b7306021fe8fcc481102c1419012e4c73052ea3)
(k 8 15 0x30cc512eb918a5c9844e88d1b572c111228caf1869734cfa62a046995e116b93c881304b97ba843147da68afa491326630ae662a90a74bdee10ab949caf5085ca8cafa4acc297311824a662536a32b2a6958a75be861267b94f7f0695c94f43a5cbc979ee25f295bd824a6633729727ae8a58a3afcac51c9ca58abcad3b52d4f2f14b97bdd864e498aa25094e18280a4ca7a4d2cb2abb374ec9894b50cac4b69727a78873dcaea86a992f89a57514064ac712f938a32bca7b4d1f9ca662ac256c597b4c31e4a5358b4b17265ccea250c31d4d5266e31e5f4b296a1a5f2715f3380842b4c69a668b2bc63a5a99a4e126c734c7fa59e44fa5e52d8e22e6687286544499576fa595f135096f12b97b4c5c8937fa5e21c9d4f89d106b95186d0de7d15a509fc4ea9d8e11641a9c7f40d2c30ccc63a5e51c9d8317))
(br 148
(br 123
(k 5 9 0x184a1204a31024faccb886198aa44948d54b2c53b0492986173a5cbc7fa62bacacafae952c7)
(br 151
(k 7 13 0x3144593a60986970c5b7b4d571f63eadf1b18a92abc2cb4ba496f0a760942544a1305274b142abae8a6d25865464ac70876395e49cc755acc546665cd4362c609021ec9363d3e961f6c193c5c316923152206d30ae662a9)
(k 8 14 0x126c72cc92972568fa95a4e16d458ba7c1f6ba6184dd2f5d9595d638cb17261da54d3045596e6193ed32c2a195128692c78bbfc51e06cf236699660ff7730ca2a049f49e2e1f49331462dc42cd37bbd258f4f11b2baff63845a347b0ff9bb2c4ce6e9f818468f67f1a69f0cb31d1a284d320d3eff18f4f8ba1c608c233c5c9760612e41ae47d2b53e59830dc58e31cfb30c8193e5b88f61966910656196663984b22e48308362a45522bccf24a52cb341887107715cd3c4b90625c45a0c771f5729f40a8c3ec50d346095f5d938a6c9e367f91f15da4987275996527ca99693066e93d742af1f12f274f84bc9d96c3496062754f40d2706196669d2eeea6a441b43da594b818c393a84a28b5aca234c3aead34fa5a0693b062f3d)))
(br 123
(k 5 6 0x4dd1b08b46d72c31829bd746294f304fa102b91827d3154f2b)
(k 8 13 0xcb2e6bf2b2569bc0c95a4f1724e818ff9592d49e2f711fe304a19b850b1e4e98d749b9278b947958cb4dd2762a0446a869b903ae9f62de9f234b89532d8ba1c698c740ca9628ab31c60902b9ae93730440d066988160a034f3e85596d3fe973718a60cb455a972718a609732b8b9270609029f5ccac968c12064f177d91f1a6813146097c8bc0460a925486b40ae586a308d25d4e25d7257517a886d2054252517808816092b17260b4c60972a710154b0c69d24fb1025c9f621d272bd4230cb969c5eda26ed32bca30a145527a7855a04a1aeb1cb188193c5c80aa58b2f15e4dd4f8da4e2df2f4dc8da4e5098280850983277dd258e46c62bfc18aa1b8de498942285665248160d3c304a153996284c1a487d40a02c38192f31c5c57b69ce4a8c0c205ff4b18a578834894260c9e2f3d)))))
(br 136
(k 7 15 0xd109f1e5a3455348b92728da21020d6309027d4c5a2a32bccac11462adeea28f74baa4609d43dda25491a25cc112e60d74a9a28cf22e68c4c59bdceaad1a23d8d34c5463fd1f4b91b40d2b224a35b84bb0d6623eb355859bdd524f4f72acb9226b72cd5a850a94489cc5cd116f039e8d17b8c7147030ead10d155aa66220689244819ee812dd82c5)
(br 148
(k 8 13 0x5046199e1f58240d665586192f63a069733e4a810fa25e4a36838a5ccb549d4a09492a4f726222c51a4d15a488736b0498adceaad262678af2568b93a57ae4ad6085c90303329524c4972a4f7152c3028cf749a62ad4f8a32b456a7e0636b04ea22ccb14f6750d47156a3b1c27cc12b60679182618c19d8c130e8e53e5653d4729e9dbfd8ea31822e4c130e572f8aa342a66228c1429f60c5c51c0ca93a84f54b93c5c29ccba5cad0325e439035bb048192b97c5502c5)
(br 142
(k 8 20 0x146c12cc10289345828d1a2ad035a4d5a22e68945410d6459a28d224a17f93a4099619625da29d599d4344ad59c944c55a65966850c122498bfd467b931102c16983fa1c54bdc43a0542c5172548812a4ad63842b1cb912b296509031744b169a0a762bfc47d3362b445055d2a4d17f8539a2ff46b1e624bd2712547d72f71422a53ac759aac2053a1d5520fa811c4d12e4a1314751a23dd52508a12e50a97a687fb44a917254a14549d4c59892723475608979ef2522631e5e8f9ee85097c9d033dd3a3dd567559b0c3448fc0e624ad033158247d275984e88162b0454e5699a6f3113981a4eb3a58c12ccaf89adc68881a4c81bfd5a24c9bbfc9394689adc7f8ff13ab751c0d1acf)
(k 7 14 0x30c226b768b3c9b8819f4ada48ad68b04659498189733d522a4c12dda20c7818a7688cf2dd533132d54678651fe63aada2107170af31ccb5d07d44c834093e49841a8d135bb45820ff4f98ec119e1271360b455a1866395e970ff61a06cf54d145592e16ed12a42dda254d16628525e93a923fc5b9071b4ce0715)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part24 : ClosedState 218 (0x62001800000000000000000000000000, 0x2000000000000000000100405ffe000000000000000000000000000) :=
(br 139
(br 96
(k 8 13 0xc929693a944a8d12553d03ab1d8b494c8ad14515e91a4a557a4bc93b1d4b2d1425395a4f856972a527c815184fa94a114ec509962a8e9229495b165e49c990f2811924fab449d4aa19e9451264f95e529dca594ba2caca09321f5454684f9852752cf52b292569491b12a2554b3d968c7a2913256a340428b1b4acf4e64aebb1119228cbd3269212b49a094114a56b267a3251195881102a314e4f9474914a2094b95a565315)
(br 138
(k 8 15 0x28c6995b51b0e146afb19599f94f564a7b1ca7d169701066abec68da963354ba7d242be6a56465ab246e9666cd42352a66af45199ac9a483255e2bd7b0150c5697b610c52f4c98d8c95658e51d5927e1935957b1e9eb0d2683270c72b2c3a794b0af5ca974fa4959b0ce42e4a14f9924fd112e6b2256861947928c328f28d15652a82508a53c946c5057b2cea4688728d4aadb083c9422a4a1648812854a51b145291ab9186a08cb29ec33ba5693290a16497a1e4a5ab2a52f6c2284c95055b251925dc52d959a3269659d4b2c3353267214627ca362993671715869f4b949354e495336232b12b93a029c89f24ac3ac8892b45292746a72a10af46c059249d4b2c3019a92b4d62213511a6288d2b58ec957c9e833d)
(br 82
(k 8 14 0x18e51ae49a8a32be5262a7a652349298a792924a58a10e8b28c795cdc44f95e2099a3c864ce53a1521e48728ec329328654a89acf51256a4463a5a14f5cd2c3f8cb3355e63c9e6a42c85986c724ab09619fcd45bd3f49e5ea5885abd9a34c53abd279ed36722bc30e4f3d18e3fd2c57cbc6384f9e4954bd726198652a10c930e5e30cc993852d27acd8446c64c9eb33d9288b12f27d2aaf4fc57d367215ea92b297ce4a79725358f4b49c324b9469433f9ac041472d2529584fa8d1396aa539629394fd135c89f29e5ed344e67f35808d346d5d56c4092a24abb3f0b5cb51353e7f3915a64986859e8af404c52569aab59b11)
(br 68
(k 8 12 0x1392b2344bd9b911152c50ad89af6c2282a3af6932d08d5c97a282a94e45edd559b08a7d14a5cdc28d1a5e992baab36180cd44295959672445925854b3366b3d1591279e942af334254cd46ae66a2b2b927296b1622234cd25f451d436a1440b159226a80cbca0a022be22953357b4d1565188d5967a2f53da08bd27aaf15e2f67e2f636a90f653a3651d2e6a27a2ada246e7e28e9735978c531ca598a9914e6389525ea957af65b5b)
(k 8 14 0x810794094232aac5495a2b556c712525552c313e46ae4949392a65b1118e285864bcaca4ac327d724959b350ab30e5225eaf9c9019ab24b0a0296897c066a19b3588af447865c4447a4d3e15a50b3449a7d5e26445a0422e5b110c526aa166abc4e91a5793ec732d5628cc76189512a66cd480ac294a3428caf3366b115c9015852d4d51115e5be5e27e962bd9a535e9ec66a4e31516638c5254cd579114d5724d57a18a50abc88ae46399a4a94227c9d6884bd1668a34851a2955c896c458aab1434f45be3693cbc8f55935205421fc9531d4ec3135979352bd9a5050118f114aaf4f74d)))))
(br 138
(br 149
(k 7 12 0x4fad33d18ecd2e2b2a96bd08d6694a6284ed9aa1b2a9ac9296a3aaeaf8c95d54ba7cd4a293f64866d866b3919a51c66a974f9acc42369f2aeaa315311313cae49aa634727298cfd464d53902ad1ab9b0a37316689557d3f9ec445b592a6961534c9b3a8e2e42853e95a793f2ca2e66a618c564d3e9729)
(br 94
(k 8 13 0x4c559444aca628891bb48f44fcaf2630b6382255f2715a93cfd5653d474fca4cd637412228089ad14b9a4a628d2622631ba5941147506367726246e82892364494a53d2e92791615792e46d61a0972276a3a3541a488d5049d8ab10231d12af4fe8301202b9938256228d12226caf4a93f44d050b9890b216234a7d06929511ab99a965504a0cfe4acd0c751cb0a8e4995b419f8a0cfe4a57ca0abcb18ada0cfe4e58ca4c6c30e362bf491124a95b4157c9c30c56d06622836180cfe6b13)
(k 8 15 0x4c4651866685c99a8d05cb351b3199c44222ab658ab628ab11b1b61d04628ca508c32068215a9528d1b2918a3166692933147275592749636504a52365228b2544446ca55ac9142569960ca44a34a55c8ad1314051ab91731b678cd40592156509733f27f1b6188f2ac9ea3680942c309546942b94fcd43f88d2b498cd541ad93f15b414a535a38a09875b14aaca8f492b28894952cc69e4fcc927f411319fcd626325414c535858a10f64c465285864b86523546a515256b244491a4b88d1ac4351aac294ad4a93d51a7ca3986141bdad7471fe7e51ca3a78c7d247f29d3f1b0898591a083a0a16a113d50a34ad64898a027b28d4a234a52b4a34fabc6189ea7d1a25caf11aa3528a1294ad64b064ec7)))
(br 137
(br 104
(k 7 11 0x8151c55a4c514c398d7c2b45cb0cab9f863986116c555cfe5a1864dd573f8dc4456d41559722367b1329761abf350976093f5584baad1b6192711b1b236939274bb0e6b2f0939f9864fd2ebd0c35495a1733f4dd2da5a36cf)
(br 99
(k 7 12 0x21661cd461c9452a4b1b28e3f91a85cdcb1a961877358569a3931296bb2724a324c193dbc55a82283319aabc9c85f68f53172c39893196939495922ee61939a3cc42dea59c96f54cb62230cab20c871ac619fc5722298a02131619fd53479a8832ad6f2df7715c5588d30d1f475e860906619fc56d6c2a4ab2f6c230ca32ac55cc6e656d1e833f)
(k 8 13 0x4c40af5c9968d276a3b0e62314c396c44888af2ad966289533d87410c59ca4ac924e9f8a3c6d270ca5088b469133f295722bc49a8f3f6585048d65cfc2348124e7eaf46d9e24f0128467ab5922544191ab9284a327f4b07f9fc9c9799f1b61cd4558c1938a9d041129d67cc4a9cdc2765e60c9c9b9560f3250812e995724a91256cfd2e0c94d54f1b25e9291249cfd1633c2acef5b54d351352a3538dcc4468992259a4b8b92248895d5624a4093acf4191616c8b49cfc42c77988939fc9d5ebd)))
(br 133
(k 8 12 0x55c9accc2e55ecd2629b9a32d2966994b9a8528ad4fd2d6f638a5958afd6ca4a825ea6b31a381729f33e9699cd452cae5f252962de34e96ad6394d958d329b334ac98d2e9e495515265f29131528a52269268884a7c63972af53e6a2e4bd534a5304a694b5f094b053f4fb3898b445ccd47f0fec326a9709f529824b87957cf6c7a594d4c498d1498ae4a297292aaa5569a514a2b0caaab257ae663353465e1fc55972af14d4c55f2b3444b8809327b11a9aa56ab57b1d9b27)
(br 136
(k 8 13 0x63986a90a79bcd4b0aa6a793915a55b446393ea92f453d8e2a49f18aab6897b539bd6427ec55593f63cf44aa7a14698aa67e4f66a28d314d667292664c443ccc30667671a33d2b6294af99b3499a529e99b47a995b4c45eccd6715a55cf4a08ab9e97b6f19ead94754d59998c52b699d6682948a0a52adaab5998aa4294cfa7a7a26ca533e6e14a56e8b53099a56eb4198b367e51d3f27f674f49e93798b366b1b141b791ba39394d541999559f95f2aaa8dbc3fd1c46c4fccd3713eb9608b952d3c555729b8b9bacfc2e69e9fcc54615e9712a62cfca52a6a08a9ccd3fa3cc59a3042aeaf5f12a4f95fa69652a35f1024cd1b4a94a9f60cdc294b694a9a9bcfe7b2b)
(br 132
(k 8 13 0x31c3053195a644feca4a95a4fd8a5052f28e97a574ba294d3352f98af48098ec918a4fc60cf5314a98f290c32f5371933d978a8cbe625653d678bd17b3f17a56d66962f457d343467b3f1724a8c74c97b3133d9b351866693d51d656384dc9fb1692c7204aaa7e4c4c19ba553227e969a25cd9424e82c55e8ad3053d53462a02bd64895132c5948af2aaa4a7a9f4bc948a5c066e18e5cc04d1aaa7b3f17266942aaa7a27c2ad1ab930c9baf5a34d1726190130ccb9e8b9978d131c996692f3357b319ac9c4c92fa8ab618f519f8a119ac7988b92b59e4dc314a3b0e7f2b1319b8ad4f67ec79489d2b59251cb4cd45f65e4066b3f0ad97b3c26ebeab65e66cc57b25)
(br 154
(k 7 11 0xc393a5e94a849ed84579494f455b465f5b13e2e78125ad149c9ed465f4d27a66846a2d4127a9f9b9494f65ecf282aaa7a949474a64e56e8b3f14130d29ac8a92e4c32f55ba595b152cf5059a31cc34f64e27e6e4f4669a228cc354d6e5f31)
(k 8 16 0x294b5cfc4fd3541344a78c59e860b16925269a29229a33cc199ab653d5b33e8f49aca5453e022e268d656d0d1acd54c5516932f5e9472f54d958a5b1c26d2a306b24be9b494ad4b2d29212b49679495467e5bd5b27ecfa0c94ad95b49d374bc3357aad92b9edae824acc7136558cfa595115e53d6e5ebda6849d2faaa4b492eb3f29ea9a7e2eb5b5465ebd19a97d36b219b5b2a69fa7b592969399a54d8e95d354b3111a4f98a255860cab95284ab0d9e525256496b07f29e96a525ea393f2954fb794f5bd47a5a544a864c94b92554a30e62a9958314952b6b33f25614661a953fadd3c988b94c54aa92c6b3a9ea3967a6a625ac7b505479fc9d8f29))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part25 : ClosedState 218 (0x42001810000000000000000000000000, 0x2000000000000000000100425ffe000000000000000000000000000) :=
(br 128
(br 129
(k 6 11 0x4494e9d29430e9e42e4a31e2a14231cc35299e9f967258dd2c4d62e2ce6e9388326b4b4de9e26e2a4a592c6c46a0492a767e4959e4953526b378fa8c518b333d5252a2a2145049b59aa4a12964acd)
(br 139
(k 8 15 0x14a4fe6a27e8aa2caf99a4e4f525454112c75594e599154ccb9cfd165d10b2ad8e6b9789acfc9a8a54d67b27898a90c74948f45abca9adc85acc4953d215424f51eab66d7c514b7ccca1a8b2f8a9279e8a308951a7aab15928d27448a3a783fa967ac711a25f1556e9f459a985585594d4528a5acc54b0a7a65ace4b4b19a63a369ea9e11a3357b15514a285eb1cafada7f354488912f46e7a44a144caf56741085cd44299a8b13f9a95b4fd4542aac56d3f9aaf51222c85916c72229a8c79e842a2d12ab06554a8d4a23485cd463946a527e52af58210a52cf44fd4b9aa256737)
(br 99
(k 7 13 0x4dc2a6833f14ea09454d6125067b2f1412bd3f55896a7aab13d55cd6124b53585c9c9fa164fca33364f110b0a8aaaa9f3fa0a7a2833f9b9452833d978a54bd4f49c52aa65b1b18629cc38d83069f4b5053f97c549aa5e2833f4be2a2cca0cfe36294549425295ecd4be1725)
(k 8 13 0xa7c7c4cc9d335349392f411ee899138fcb48fc9447d131414dcbe8a282a5d3c9b8dc547ba4e8991a36a2a2748508d8a9968a4948f25e2adeea5a6e6552cd48fa2a4567e54c84cfe36112ab29cba2ac528ab93c4453893a24aea2ca755c7d1b7b89322caf22a4566aa7236978a929caf46d9e9f91b8ad043167e968ab29e6b098991127e54a9627e89a094155c548a89f995022ac974293f52c959abd0cd9e84de1335938bd8f9352f64a8a8852f48912f1131f9fa2c978cd132852963ef75594149452a2a9e866c56834924a5966e4265e425259e94144cfe36b3))))
(br 146
(br 160
(k 7 11 0x204b709757a6446d22175024fd036788142d2ea90b3489528507cadc9eabd02105529d04daf4a98a83eaa4939134f55e817cb1426c35a4c3da8c9959893a5e9fc4d2e42c5ec6d03678a917a66d262aad10344c21c8322d3a5d7c8558feb31dc518baa93147ca752213a63a37131166588532d6689a36873e85d02a90ab32acba810ba1a85d8a92ea927e4bcd59aa1)
(br 168
(k 7 14 0xab25eb4909a5881b3c679671b18f13b2ab22cccf08b9b91412567599aab4c529225ec74b90367a142147f33eb240cd23c855a6c9966af42dcc581846d56851f566156b315ecf14ac55ea445646913626d0acd5e8b72bc9d3e98a811031468508111b3da14919a8c72ad2f25f1315f0b46ecacd59889a16c740d2e22c7f40d2f0b240caf0f65932b354aa1)
(k 8 13 0x2063f8ea22c972e90aa51568d98a45c8990ec72ad4a66d243e96d2e89fc4d4a4551742d13226a5bece44bd6614b9ec4d0b0ba85a7b2f7cc24529021f485ada456cacd5488ba773f19a52d3ca7cbe93292121469b24d6628c8724d032f59e31c734b9592134b44df222caf15ecf2b47d0d247d8aa318a8708a3288b2ac85a4c875990b4bb35522567d25265314af8f98990e27a43be58a9d1166698abd408b319426caf6794b2ad66bd08590b498f625c3d40acd9a7d15d2a4bd52b15221474f5f31746d0911f7c92228ef984a8c5487d7c852d5fa3a7f0956c4c8d9351162ad5ef989a9485859526ca9a92e595353d8c752b354361)))
(br 98
(k 8 14 0xa0c6d291417cc2494c5422aaf4590945445a7f117ccf44dd4a8a853a6f1125315818a11c51508b9b94f112969395e9fa8b097c91113f88be445a371554a8c224f90b7be54ed32be2e426361234546d298acbc7ca12545418dbdc9e9372ad2b518a4aaca34ad37978af85a0625ebd2a65a2a503948a925ea12462a4fc4cd56f926e2144ce7242cddf33d88c7c4c94a2acaf15f099f89fd062a256a0c5488a95523dc84937888f728d45a0cfc8493fa0abcb6a8a50672506929ec9c27e8b257454de824f4a0d16132f044673374593d61c7df24e4a952c272f954a8c9fa5a54abca2a7a52ccb9fc9e2f13)
(br 158
(k 8 13 0x15559511296938c1639f24699b3522260a8a5059b152828888baac49956b348a1497a6a599f22cc5995e89be6a22664798e47d339b8ab96be48a8b39bcd622a5282515824a551183418d93504dbe51ac1848f91664fdf28514e65897969174cc99a2e6d9b9f2a50f99b9969dcd6223e4b6aab118a888accf912d4d62317046ea2c0c44c19ac241966a29246e6a6142863cd4f98ad06264cd3f14ac14544d5825553788acc8888b44c8adb5564ebe63ead09f946f9848f91667c893be51a2d2f94eaa3099a8b33e51702ce831347c46a831766cd41ec8321ca33dc7f59889d05f30942899a1c46b34598a71fd2763c6cb8971b5939ca842b1caf8b8c3186c724ea5c5e6a2ad3912747a3ec345df313528a511acd2bf4d18e61cd47f92f63ce463be47f93566d062aa1)
(br 80
(k 8 12 0x2974f2952d19b350cd5295b19b6f19b279ac5c123357bc2c3dc9ba3655b366b1f26e968488b366934528cd8b8adb3682ad9ac4c5b6964cd1766a3e256c3506271512d85a128988dbdd1324499a82cd9a88da3e7cbdc8da3ecd22e4d6724d457c5e5b1352d848d8f78f8f98991b1562ccaba4c7c1533fa0c4d9a19b1f26a166439f50a27eb32a59b139c8f95b65a28c9ab347c8b315b1b1f32b9ac4c9a9f32d8487ccac9c8f9a0c4d6d2922a4ada0b362b55)
(k 8 13 0x19a978c1a0ca4a59513e54a182a5948c12b6a4d052f3366b17296a49279a92f304a4cb68253d4114a9ad86531b08dcd582a094122e2baa3a0d16c30903e62f4ba494f94c5429d09aa9412942af4f9bcd59b11093d16224d6a24fcb8cb49f9825444bb0567353e6124ad274251522a7ca6a89a09353e45465a9ac5c7c927aa917a295b0bd2a67f659691b4fc4fe8aacc9c30912cd9ad044b49f93fa0cae8b09b095f19f1b4b456d82a894a54449e5ec19ac5d152b66795960a5a15263c9e2b41a4c4c22d568da2e566a245c8b2671b2758222f592b33524e7cb05519692f3dd3722e549ee66d86525262a15245e262ad9b35226599528bd1459a6a89d56231f))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part26 : ClosedState 218 (0x42001a00000000000000000000000000, 0x2000000000000000000100425ffe010000000000000000000000000) :=
(br 143
(br 94
(k 8 12 0x9daab311824bcb44e6ee4e445cc4ca2bcab3ca5a6913a2728db45252a71755840a646f132654d9ec2e51b528a522c459dc2ea5c45a2e9f97d56c31151d89d1ccf61cc85224691e42fa44488e661558614da7c5593e4b94f2d31d15a68cb6e21fe9aa544d92ead25a56a95822b4c557d554b44d92f352b725a88c52e55109122d564d93e4bb46723452526a2adfe6722a8dd66632f1822a646cec9b1599a93f26f358eaac45956b98089b3147329426e6a99a6ead14ab915b4de6661aae22f7)
(br 129
(k 6 10 0x60a64236c398982a509752ae49b89fb49154dd692a661d44266ab319a8408fa5098a4c56e61a969a49429499a9a2e92cde533d)
(k 8 14 0x26c9929d2a29dee2648b51b043b936808f70ee9550b0c22d12b7262948cb88840b05111f4ad314715188da9535979ee2c2a2c551b22a9c89ea8b151871b98cd498a37294acac6295e569824d50219432a04c1529013053254ca9dcc54d3fb9aac4a4c28acad4627cc354c9992b9cd34a8ad29bcd496a8695ca46297228ab727e2a5158226ab93169a27d539bc467a2ad0b4ac95b0c42ea21ed42b9116539462dea161da43154985a574d1724d65715252a4b065f1713a46a624b897538ae92ea312a53a05822ac851564b8ab25e7a4aa35720c12728946a8d6e25c51adc518ca8093a28d2ac14c8a708551adc19546c10893dd1a51956b911a3a9725bab44f94e30c9ca6444aad46c5888ad27426556c50aed25824b97b316629ccbe3ad1)))
(br 128
(k 8 12 0x18253d7b1d17b1124a5e93f888b952d3b8ec0c25c4baf64a17b4b0bda79a3378ec2c5b9a22dd3115e5bcfd32293314b492cfd3718a4ed825ca7e5bc0c9f93f18ac151b463a2e4c710a1728551b46221314967eab25a37ab29f2bd7b1b2222849ca7aa5a366a2357a27a4f697353d8c52dcb92545ccf6a302ad733788a6b3d11d6291d5c97b4b9f9352671d14229f4b4f51a88a3ab93142e51abd8a91122333046d1468b166f1d0b727d1a2848d4a84a93e1951b4b51cd58317)
(br 146
(br 138
(k 6 12 0x14940c40e6210329f0b13e87a5a5ea550ca42acb71f4618874bd1e27e57a54874bd5627b2f63a9542f908bd652a51d2f98af41d4951f5315095a26c97ab434a557b41)
(br 82
(k 7 13 0x3f93e568b72e69f4b15a95a9ef71f294cbc53e7227b3918e458ff4b40e5214b21e7a97b1c3c95eab7cc5ca490e21d3f979ef1d13f53c43d2e531b10a3e87f4593e53ca793e97c74f22e5ef5107f7c9861bcaf5593a29f032f461b02f98589527cbd4dd2d8da44ae95eaf84e54b508c332be44788f24d724aaf69e4a4a5abb594d4bd4b55a4dd3f8194b2b30309f9acdc8189fa5cfe3731)
(k 8 14 0x4bd8ead14268c7463a6496a661a37d4b65e54d1d9b93709368cbed2bd15e56a3a4c92d545412bca0cbd695ec2d0316e5057a5b54553c9a8da99135a89434e54968a8252d463465f1d2824a9515065ebd8b9511a3350b78185bd3d1da5ca49ad048ea824aaf6373f0ab4a9a24bd4f948af1ee5bab66a4a53726b3f8d95d0c34a9432dd5b35848a118a4bcf756b1c9ba7e16e5cd3e1697b44568ad2de7f038e8adc6d0b4cd3715b8dcfd47212950a2266fa1a256cd6172f5ecc45092b4ca06284998b92b40d17619371a25098f2f2be95a6e13ac74ae5f0b12612f52d2ba0b14df175581c52a50b155e42c4f8634394647956a10a3489429d5b88f2ac9f085b452b4f95e4dcbc49956246128ebdc1e5262453e57a8e244ab8588f09397aac49a8e97cc4579561dcf29184a557af9)))
(br 152
(br 138
(k 8 11 0x4a5110875095b350a327d5a0c343a84b92b51a4455914f2f42c95986a321d4ac714229ea75c98a2dd3d5693f51cff4f45c94e8752c0c2854e304b91a58629c97b0e5215ea10dec130e824bd0b13e8d8c197a9c538fec328653c95cbed3292368585cd3e063c9350b931e9f03b4d654a9511d5c899a7ce227ca524d478593f127473fc3498735236136c31fe9f99d65414a8569369515ab91734f1594a92b5cb0c4ad065ebd)
(k 8 16 0xc37bab23e6974f2572f1359b903628d12b4bd29539968a32aabaa7b3f95c444a616295534a67e27d4f9b95b4dc315a3337f8c71334698ad129f0b0d19f8b9a78b9ac90a26d4b0343863bfd4613785b1d2b3e5ee09ba8916bd296ad95ac709d286b69b95baa8ad2849d62b465f1d1115067a9794f42cd14f468d4461a824f5a33fac93526a5069f3d17b2f1674d4a6d3e7a1fe42e6abd979cf0213f9bb4494d3c4769ea7135534c32e48eb15a2344c353d8e214c52944fcbd7a51085b8a920ab28ca76290a996892f31c2151256a7e6a31d532b73f4d52a14f4f1869f5292f5cd3753d5b5ed645052ba79ff2da58b716ed12964ab0c56d044fcdc528833456e6189b30d3f3f04fc76965067a474b90a727d8229a85a55865ca94bdacd3e071b))
(br 136
(k 7 11 0xf9294c3172af06898b339ba7c4a6b73f26a345414558a29573751f2b7909575153e6be5768225e5a18af95b460a9b4114b2d8b8c52b41958256adc314c7b5a2ea51a262a9a7c94a8f0fe3e8f29f9ba7f3d)
(br 138
(k 7 13 0x142608ab62be52928a5867227cb79484f9f251da6da5145ece6ab6716927d5fa4965536c24754db68f908d5c4a1a4c74585825858a5c96f2918250cd69e2e4713e54d29e61ca67e51529a3d2c9c95d14ab930e524e6ab2f2be9c84a94aab515f23e66b3d)
(br 141
(k 7 11 0x12f18a5e96f4118e5ea8b3526b4d13520495518b730c8d9e884cd51d505174f82931d28b414a56f4ba7895264a307353a6cbd11d53a7e5ec1149506969790329f4b94cfca694b4be6a29f4b26e1aca8a9ca197d263a40c27e2ea7d2e52a5)
(k 8 15 0x18a9f53c5694f5cbdc306d2a097253d41a4cbc68a7e2e4a717293c7868be4c15b94a27d4b2974f5184f9269a94ac118e26a9f29582a109f6094ac50975e95152ae5ee183651f260d1450982c51725095a284f9bccd65f1d23a5254a7c8c5524a5ae94113ea2a6729057d16d2a6cd4514b7db5f252ce44e5355bd3e14ac52e55ea3b389528cb2ada8ea945bbe428d4a304a549ddc7c8f9b6a3a2da9d31cff5f0c5255825697a7c89512a2b4bea35296e2bf499aa7c948b95ba6a2a31d293294d494ddd4a1a2b77cd3e9630d414d461868d156ef91869a850adcc37ca9452852a54c57c89bcd46196e55be6135f1f2a6844a53455b94d4a54a9aa7c254c57c939142f952abe7a23ac12a2f902f66f51b787cdbe978f16f609427c96957ea25145971f4b948a8ae4c510242a86729ea945be7a5be92a6cd65f17))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part27 : ClosedState 218 (0x42001800000000000000000000000000, 0x2000000000000000000100425ffe210000000000000000000000000) :=
(br 150
(br 75
(br 146
(k 7 10 0x2a454cadcfd3ad118e95c2c51e128092f0cf93a5e9fc4e8249d2f15a68d2499a4eb08d1a4c26b2bd14b4bd2756a564dcc726f4b15f9bbde6215a97b1d4254d2f08a4e8912757a2b25268ebd4ab4452e8ea9cc612f920231c63d26b230cc726e7b8c7accc5f2a5)
(br 82
(k 7 11 0x2acc118663cc423e925387929cff6095998c4c54d7a32cc37c9533fe5629d8e30495b0c53b1e7b1118e23e227d18e3dc9e9ef110f74598f13538559832b1971d42d1f99ab44ad867fa2625f0b14e25f0b61c4d8ea113e6087522c9d27d8623ca712f276f754d8623af799994116612455647a557a44c89a7b2f22697a9d8f01)
(br 74
(k 8 12 0x61be460a344d6024d547a5a5eacaf45e8bd3e55998a6e95a530b1f22f6031f0c7b59fe18e55b45411a26908b68c266a1ec63b0c9ac249a9869127e4d69341276a0ab27fcc4488912a64feb7099ac0420e6e4e956d15ec4c5598631dfe19e61bdcc785868bde4e0c35ebdd3d808c71fe54b0ccf212618914266a2b70930e7ebd0e66393f55b462627e7fb0c5995e4dd3f5048b29c9fb45564fcff61c4c6396634556114b361cf65711)
(k 8 16 0x1644cab456acc98a02a925e24e7e6153f4063a24d1d4693113f899ee8d88b4444662f915a809424c4c359901549a20daad2b27bb4430cd146aa6224ac32cc395a5f1d47df3550b34ac55cfe263fcf72171f07b236c222cf7546ab135690b47495aa6a8953226ab139891351c105ef1180af444ea2888c184ab23e69244449e8313566c21cc8f152c70cac10f789ab45649fc74ca5470a54422d8e60c751a84a748f8cf47d2f49d3f4dcab272a8e1434d8626bd68899508a730430512688a90898995253b1cc132a645593a4f952579828d1419f951979534ddee12f4fe275b84af60335109445467b89aa230913f5ea6aa4d06268f91d28cf71331f44d421fec730c54ccd4d444569426798663be489af444d7aa68bd889f3459889d186a92cc8eb1c51e7e54ca0913bc9755e613353291d26ac3aaaf60275))))
(br 80
(k 8 15 0xd116ea90a7a7f3168a648fbe47caaa80901848c13e5224046886d2bd8e8918ef92a8c718660b44a923ef94e8304c254a3468839b44ca9956cd480863a9b492a48fbe6aa1346398244e12ad213555845498f019a9d463893c2517618a35b8a342c639d55a0ea1d682c74cc945790923d86304519eec329f293a8c13e460a527cc248d9f331468f91ec98bfc7ca2c9492798b1c2e8931bd294d58eb3093b1d693e5413fd29848f94a4fa98b05329510e2ac8bd2d276395294828d126093e750874f8751827963c752926221c32a8c39a4e798eb4460a52954cb144f94e23c3ba4c3b90e796389531cfe405490c180cd5293e44a4f97b935254b33fdbcc23148fb0c4d4f96198af725e42cc57ba26af053cbd3f8990b216f744e3a1fe2ec79c8578feb326a47a7ca5a4a89c5cf90b33f89f3ca7a9794989b1e4ea5)
(br 104
(k 7 12 0x5e91a47a5f27166a929a5488f9ed3e2974d26ea5a7af9939cc7ca8e4fabe9791d44e7e44d1f9c88facd528b2224d5113d91749d1f7c93a0f27b469111113d91144a658a20c47d32c55ba8c2b566989139f89fc4cad2566a27f134c4a91544c53f4cb14ad8e844e7e992624c5272a67e952b6224fc17e7f1313f314689c89956c95f2c7)
(br 98
(k 7 12 0xad10945c7144d24a0aa5291124ad590e2458c2754a8299468954c448890112b113d9515041173f89c45123fd1b10b46e96951538f92531c8b9f9ff1398af49893122c3fca31c512c7a49110f69ea5731222894a95299085d643dd86538c34ae174d08b4e57a20c8921c619327522d531d988af22c611b430af4999168ea1661a2695a2ea98888b4944793a57916bd14e92b1e02a5)
(k 8 13 0x4c4951f32512f4fc53c9e6a2263b01050533314a895266023e64aa90f929e624c52a29e0292a944ce223dd1145df24688d4e8c718e57a245398e22e929bd5e9552b2c889314c8995992b47d17445f20a3262717ca55014e895468c71063d8929f277548404d6770ee8f518a6c0511639169552b0c2a55eb7166a6a6aac893a275907b4ddc52252d2744e8246d09212a0c4c31caf8991b44e4e42c7fc4d1ba5a5662113554d48487bccc2266b099f93f98994458c322d5230822def3344a9444889a369fd2e622bd4a4889acfc9ac9e1295808ac9f2712627c89ba0a564abd092cc64e425257b8b322692a833f13e92be4858ff8da2731458b33e447df273658f924a283131ff1b42c4fa7f25988b358529494f94c4e34b1259fa8244e2213f0b98c9d8ead)))))
(br 85
(br 160
(br 146
(k 8 17 0x51c344ada8cbc7c95a4b8ada5e8f4b147b094751656f717a4c97f2be6197a952c72f1634da5657d865ebddf23dca4926a3d7cb3cbe6259c9c49c95cbdf2af0c57b92b2c72728af7af93124ef9578f92bc57967b1c9e5f130f79ba4f1d1024996e3453d2b58e50d5361c979594fd8e4e2a49ea049ea545ba855e29ca58adb1cbc97a2d671726e95859d2d494de631b0ad8b89b0f248ab44a95b175e828ec6af95f277c84f58a56942f997c54a287ca86c225c2cd9a93a72274bd4ba4ca96895a126a3c4d5b8b84a9a25e9029a9ecadace362f493a369b1f25eab62a46c24cb72a5432b1524c851916a12a58a5e93ad12b63b3f)
(br 128
(k 8 17 0xaf3dc8a8f74f8cb42cf725d1557c9c5e8bd8e8a9c264f3f15f1726a45d2a2f4af8a9174558a44c57c558ea2cbc3154997897d6e7f1b18e578c717aaf0476397e624fd2f17ab495e9fc9d114752e45ccb30cc531e2a650a9469174e89513240a758e26b0908b428af4fe6b1710aaac6c22cbb1510993a3649d155794b46c9ac267f132664de3697a125555b9abdc579165d612955ea245e82133f7baf51246c50d3f271159acbc4bd5e8dcfcf64bc93915979dd534fd2e27e9713e97a36f759a6c6188946893cd445e6a40ada8499445d1b3492284a544ac557a554514ca8d1179fcd53a4fd1b2cc938cb156691562d84638b32452a32cb74688b94b49e63354e88d66cf418f359f89d2dc46d1d45af5124fd110899fa4f1d4b85d1d49fa5e48b349aaf566d1)
(br 152
(br 138
(k 7 12 0x32cc3196234956184a99a45c458aa91524498a3fd2f2931b4fd5a0e641984ff2249329c5192a7550b1c26c89284ad9fa5eb306127e57a6d2a57cab8a78d89557cbc4bca39271345cfd1231c49cbc44c9345cfd5abd)
(br 142
(k 7 10 0x44cff55c9f9ff1b0933fd4266bdd0b1522dccd6897b332ae9f8ff8d95e8592b335ef350a231d524fd7a2cc7fb1c2e94646aa5422367fa7ec72ccbd56a141124dd0b4cd24569435d63857916755493346c52e3699bfc66a96aecfda244d7ac5)
(br 141
(k 6 12 0x4d46299ad11eeb326e99af40bd346c6abab73597a7e345fe6727e4cd3f24e66d5575a497a334bd9ad643a9166396e4697a12a994fd66a9)
(k 8 16 0xe6932547ca7aa1a7c9eb1cbd28e7b92b9ed54a3a7b350c73e6b2334f79a91e334f751caeaab59af84a93359578c312624d677cb14c726aa3acf459794912a1958af90c718e95b165e9ba4cb794c2c629863fd3f0ffa4a6aa19268908956a5d8e24f2f09d63bfd3f689522c693cbd3f3dd662172718af724e7ba3c3164eaf0899aa8a578c55164eabcbc449ef3f7c82fb1ca9152892b44b8be6598617c7b50a5431dfe2de7ed1468a723c4ea124bce72731cab8959be4eaf2b24996e2a68f3f5ec4c4785ea249eb155e7f8c5112568a9629a35b32e7e3dc6897a59913535554d6c62f4c7849ef5f1553ca12315ee9f0994a8bd2a49562abc618a962865d8e8f3f938ba8c57fccca396142e123155f274fe5711))))
(br 149
(k 8 14 0x28e7f8b3aa91b42e523355b226f99a8f91f24469a59b367a9517a3fd8e27c24f4928a22c729689a5ebd4b885a229f1265ecbd6622f3349df22ab091964996e5e8ff2de931d0bdaac467ead1861dc732749aab49a9528513e54902cb102b7448752544251d9fdac525139793f352dd662bc93a7ec37ca847fa4e9f8a2967358ba16514b38d85d6db3349ca69671b2264aaab3f888afd6d4d29aff26e51913a2cfe3ad10813463a89a8e8887b9471d4469a17b092262a5ee51c748dc4488a3a8b8bd25612af23a32c9588d3432d138e85b926bd84a233f448d14fca5c9c93ade49d5e44e7eb713d9b95f89dac9b889abe4e44d099fc45f2c5)
(k 8 13 0x46d550afd2d63ad9667ccd42264f151f28a9124e4852a48ec54f9aa82462a44a34f9b0a849f93f8e89acfcff8d88f4fe4e4549ad24a4b344d692bd97ab45e9f28a95311da4849a2d025e9533f2be9f92759d3f97be44fe5e50d3f93c5d1225ef945449af49fa5e8b56b1449d2e2bb2f2be2a0c79acbdf249e2e2ba66aae939358dcbd673d24e2a5572c7270a9adc6e5e13b354bd1b296977f8c709ccd6b71d2732f296a3c9c4beb6122a9a3c6e7ed1)))))
(br 99
(k 8 14 0x3e511474848d18e8d154e4b0b19a9e8f9b1c5c425119ecac8da3a9591115a92c2d2e45c569a30b7c8848bd928ad94c2c3466b1d29a8e88d29e6b1b109859ef1198a7c98a12574bd1a2988a2b4672284d19ebe484aa22b4a1345f22a33d40531346c735898b7a02d10d19aa03098e9512b33140456e3a9ab45098d90952d1b54495b144d542ad13550a373d0de59963515f2d114b9a9356894d4d67b018b93542452a6a5ed449a9f20e6f94393ea115b4c63a2169f7cb4456e6a7ca2f3d145a89474d6132b92cbc8b91b19b172188da4e894ac8ec9446c5cd61018d91195a4a4062e6b3dd3f3f)
(br 75
(br 101
(k 6 8 0x44d092669fc4495a3e26a88c267ef924aa923a888a78f8deb322249d114ae120c2ad12240a564a9f)
(br 89
(k 6 10 0x1c495404812224095b0923b2510b4a90280888a549793f31406124c50153861244814064abd0ca4292a23aa72572523a3de5e4fc257a29e22b903c90f1d10f1144e7e113099787ca5f398f93ed1)
(k 8 13 0x49c8eccc4fe2697c2429c89a2e623dd338891126a4fe233184ab49aa1244d0998819e63332630988a544fd314a88b5391f4451d9993f26b2726b1d84c049a88f262798e84fa562208b39a72954bc97ab63e49e26d124e9fa3a23b2b2bf5315a256567bcbd3f15a9f8489aa5498a4ead85c9498a3a2b63e1ee8b2232b53880c742267e95c444455b1f99844e7e95d1432cd61242c7ba12ad4ae4a4041be2333223091ee84c9488cad2a4c5352031d11a408e31f0ce4591f9f91d446573321695c955215b0917a56c948588184a22954f93508d9aa4b0912723f3f9ac4c195025e869569090cd98a126546c743c9023491a15a47a349f4ac45a2b9)))
(br 81
(k 7 14 0x49c75110d14c8692569f22c732543a916a988a2447d168b92f1a28f4984ac249ea645f5125692ad122c56c5c4493213c5f23d16549944793f2b88be4444617c8f220c8921d52224794aa94688d10d311449022a495a2c458654387925e952f91f1752ae422d122a4d609e891e4cd234be2a444b451722e3e11250aa5feb7)
(br 69
(k 8 13 0x1ee6711a2b57a6297c4764a214cd999ee8f17256a569f0b9194ad5e86f2728f688ad0871e51ad12544ca22c52929faf4bf310bd4f8c517a9acc65e153358f8ff4ad174f51123e4c9531e622959988ea12a9a6a95af5ee0933de962567254af42863a49850c75024aca91ee2f99622c523e23b4b3cade7e8915a47d1b1264e63f3f2364a93f88cac106672566f32aa57247d1b0d28e8f250cfc47a2ea92a250a232b629511698ec045c8953091234cc485c449592f3dd123dd5a51053a2662889e57aa51128893d3352baf8a14f8951e4cd2233d8f90b4ad1d44d1f2d69991e4f9552ab394ce3f117b8a892650c5c9eaab111271322688cae7e254cd0d166c7c44656899138fcfc8fa3a15b1f88a4af75e95f47c9991f3f5bbe4294815390b4d63e54c42525a8a624d6032f7b8f72028891215a878ec7c475268f97e7eb3)
(k 8 16 0x3444293ab32f63b3f1671f17a2e4d18ea6a52909346632f1174cd259fa5e27f254bd7a2645ca7b2f59d942269ebe656344bd3e468c4e3e1e44a9115ebe53e2a4c522ebd47c3444d9a254cd53f318d9cc4e92a44d1d4451e575134744a93d575331f4bc8fa9884933119f91d2b2a6a4b0b20420c39a153253c453e4751f4fc7ca6525549534bd4d1f252c76562a62263a9291d4952b4792b4cd259f892cfe3ef923e9fa564ae4aa96592514b2b5c91f524f923b3f4ac4f91d9592b529117ca9c4d65649c44c76030912f959094767e7cc957a1f31f21695cbc13e5f092642f5f2294bd97a9c4a9422b4a1848955c8915ea7d66f7))))))
(br 82
(k 8 13 0x40d4f1f19b1714e8bc4c2e6164bec72523646d6b45e3e52d1b49e2749059d6985a5f25288c74bd333121644d1640c973288322d725b889599370111b49caea2f514066a2672b2069fc7d279c91f14e99c6e634d24a56936468f70b97bcac4fa4eb329666c0c4c92f9592b92b1e1627d3319685a56c70cb4f53e85c0e2f290c17b99a2e4932372f33692525019a90144ccd4cc29c854599b1b8b94f15d8590ba4a52ad21694cac539eecb0cd49e024492f44ccd25e7b99b2995a4d8e4043fa5624c7f45cfd2725298a02f7292334b998c6d671d1164b8b74091e26c3093d81a2d8a1171f45c89cd5820a59ee93ab64b0b10a215163c93f9ea5f1723a9a856a64a798c4d8ef9)
(k 8 13 0x314cb196ad10e49b043fa06b318a4d49531572174379fc9519a33487688ba4accb26e3a8559a04428cb5693f2557221c750e69560a348487925cad65875255821ee9aab58e25465916549744aa4c8162be481a364c440d672923a81131818fef93c86596d8b92784be48d9e93511f4ae6a24d8af91671b898810e64d51d3290a549028d1134750911d424ff3f95936f951adc68849cadf231c63194753fc49a36859364f916c511b5187c9051695609031fc7fa7ca38439966a1967e42cf77c9134bb1d5a27c8124c9b07f689028744c4d8174e6c50e63e4c6850c66568902a35b881a2c1e48737b1c9a9358fa2e8da1625c8b46cde25d3e25e2592f859bd8e852369586f3292b46c8b2133522e81ca494a6b0b2165f63a556699))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part28 : ClosedState 218 (0x140002001800000000000000000000000000, 0x2000000000000000000000445ffe000000000000000000000000000) :=
(br 94
(br 88
(br 92
(k 7 12 0x31caf23492a5c2ad1e4b95e3915e2bcbe930af34d2e25c721e4d32bd273b1272f12e63a36126714955e4961227e072320627c93639a64bc7dced2eff0fb59e4e49d1b9da729e92747d2fae893a96af34ca3c6d0b9589731c4b89323caa27ceaaf34e434d24a15a8d1227d214929e52625c8fa15254094f33c9f47e4625c9125e8fa14adae92324c919a44287a2aa064225d1f12e9f0934e51a4ba3e0741)
(k 8 14 0x12b256a3c2c53a4b0315f131215791329c594696a819a68107b26d6a469063f8409268d216833ec469f72b578a72128381a3c419f68f9395053b4088307547bec3db4e8e28eaf33c9f918b314f4d4be5623e9f08f9da9c48ecb2581c6c42454bec7b06954a051e2767f10a8f499234f8936988316c7319c4991e539ec5f11349b051ac709f9d89f26da624c8d12713639614e5212364d93930676a781bfc548ce2a8f251ca3c2d130a7a3cad038d88f27c49b4c8d6392d34c4991ac740dfe3fc81a6c429fe55a3cd217d3b48c2d672ff2fe53d345a90a23657ad4ab478f325a293b51ca391b7fa9e627112e2cca78d89726d1e34d8e2449b558b311e9734c4b9a6abb589729c3ed3e53c6c69b1cab918d323c2f91eab498d30c75592ea7242fb425fead))
(br 137
(k 8 14 0x5c9528f1fccf304af85d2b61260cd4b8ac32b41c187214d516ff13585a5621335217414090b505354ac23617634792140484cd4a58b1cd617415c95d494b52c292c24aea12a0c05562168f28249616b94ee0e1565fe825ac2c5cd5e5eaf12b849161f6a742cc34251e20d412348491b0b11238aad5e30c126afa5d053b8385691b3514e5691b3b2772d3042acc1a3b0dfe4ad3b27aab2bb7b216426575797b1c2bd56595f62bd8e4c6565c4a499ea2d964612e57966b95156b09357bec57aac57b1e8297c9c9c8234b7c3c06ca9da824be5633ca95bc5a986ff4be6b1b)
(br 144
(br 92
(k 7 13 0x1272c6938d349efa52d2b49ec2c324e9dac615e69a4ebdafb2f4aec32524e9594b069dce96ff97d74938a534cfb9d93b7f88b1fed33589d99c7d3c83fd1657a7c9704192a942cd2e22d56851cd943ee9a3ecadb08adb28852b531586bb3516e54a4a25cb1aa50a15e4991e550f42ada64b95e4d574352e6604abb3aaa2acd739494538a74b85555a150341)
(k 8 13 0x3bafb2f51c56a8f353ec29cc3a1a8e52e5f2728e4bd4e56cc49584f256af8597d325412bf23939418f9414f45d14a4d29c20f4142d5e30d418f9f4859c5020ef0b0eea1c1c34d3e6195f9da8e2b6832747d143fa5e56898a253e1267d2054a42d070ee64cbd1615a52c2c505f69dc9c52a029f24b2f698811f47114a53a249f24c8b1164995244a0d5ec709f24aaf7d92f47cb2c9c44a9602ab056aaec629cfb918b518efb2b452c63dbd637da7e762d50129e5eff))
(k 8 14 0x1494942e6574d24e859fe2acff2d4724ae9a7125681216217498d92d7fa9ac112b11b91a767fd2522244a540dc48d9ff3113b998b311b4f966b79391b33d4f91848d5ab91732581d0448e0253431cfa811fe246fb8da46e21565cc9c605278dc8d1fa088497263d06ba11f6091b48e034d0835ae368f91f91d06064cc5cc8cafac6919714c636ff1317fc7e6a2637129e8fa4a5684c63e4791f4fa0e3741056ccd1f48c99a468faacabac71ba08489031b29a56902ffb8d24f33d05c94e8b496961c5564961618612f414c54f30e1615b414c612b914d506363fe96a718e2cab8d3e9701063aacff16b1b33d4e2ac7fd2c4b50955b1e025d9a94f1a72517292c26572f))))
(br 98
(k 8 13 0x2b52d1a6ff1315055734dff3d13d23572405561452d8d95e3fc8169cbc30506212c124498982831830146a8c2be5e898ff1fe80cbca3a68b08ff2ae02a59694556aa4494b969946898d3424a34fcac50491cd65e22d0e245091f44d5828351909213312260f75d5268261089d0612a15588d11e9acf4509068714e809292bb41898aa4f68aab408a31f73d44d2f0fb8991397c2c40922508fa3051a0fac12169111a43a855a2849ab065b2924e608809aca7182489435d4965e13efb3fd0b24b2f4383ed1ac1405474d52b1c2355a30c8d8c37fa969a1f450a021f5828d14f4a51a212a156b254618663dc463b04c0942236c3988639728d60860a94c340cd67b03)
(br 86
(br 88
(k 8 13 0xb94244bda70b23655accb78fa96a9a25d4f4bc9f368c9284d31223eb04508976994d849b6ba494234e2a724646d23a6c2692c712632546658359969dbfc8f2e53e3fc52a7c8f6385cc24a70c7509a67d18e4ba447f92e479d44b93e4793d4edfe5c9e46593e4784fc8dfe4cd735d18823c7f639a67d09734e76a72369eabb252c89da6651e624ee4b6519e6492529d0963d344f99e7fca4db0311e25d725589734dfe505252e44ba3cff819661c47d34d8f21)
(br 82
(k 8 12 0x928fb28d5e15646ca516911478990ea13045186998f5d2bb1385caca693194864a9ca6a52cbb88a14c53d36c0c3ca7a24ac7898cb0a3a6a16c7156b34892b34c7d4f463b2463a164fca583490b9a793d172a3575fe9794f4be161fe97b1e262365c98f2f051ae4c760c0e6605ec70913067b035388742d3114789a845cabe50a7df735276292c799a4a2de49e8a7fa5e6128469ae93b4f4459435db88b90c71259250d744bd56638ab31d4325a692f44d0b13e3695ea7286a3a07333ee6b21)
(k 8 14 0x2dcab14689a5f2b1822d4fb51a273516a22d6e49a8e51c0c51a5e4cd1b30432cb94592e57cbc17d163f8ff4ba1c60a8e6a22c5c8ff65a7c99a4694a9a79182659723fca391f1b9acf427d82a3818b93fd2b15e8da571309f28a1ca35488725a6b1353590e8b08b3edfe1f646a32ba3fe92a091b236969352944e6aab63a3444cda142650d2851b6ba1c42348f5188f97a9c97c4e6a4cd2550545a492512d5162651cac949964be273514189946a2d256628b4114e4be565148faaf1b9acc55229f1b24ac714198bfc32e63290a760a82a2899a2e6234a12a38188b10e429125b48534b1ca4a7a9788ba0952ff4c4938c254949ae9f62a6829288b24a513050a14e65a16fb1274144d1642c9)))
(br 90
(br 144
(k 6 10 0x32434dfe5cac335156295fe2c68a1a6a55cd34619821a6814789dbedfe039459a681305723fd5d11f4d5884dbfe827d1fe20669992ff24ab9a68b9a08b9312a68ce69bfe6b3d)
(k 8 13 0xab04bb0c51a7cfaa6a045c90b40a02a514ac91a6a6897d865a4051a53455a532d598a1304b91425ca52285a74f25a13384a36025ca8cb68296976d809732f4f881404b9236b39ecd41f53e849474d4c9426962acb913ed34265e4bcc94a62611e94c6c4db4c1b4a1a68d34250b3ea5a9f58cac41c9f34e8a4d69e7f87f88d3069f35b689727ca732d4324694ae74741e9a3fc949ff41040a9d1a4ac813054b4d3c8a114d1c4a1949f4808ff38a34b0a82508834a4abcd6db1b11a20d412967fca4fac10c1a6c254628a9991b9ca7651dfe92d94a39a660ca4a286d494fa505296983fcfa4fca5835d152204fa1465094ecf27c95c7e36182cf27e52256a7c6d0947d3562284c117150a022e583350ff09f60ae51b412369283ed3c5296f1fa6ac67b03))
(br 154
(k 8 14 0x53ccb2e4a121697a9e67172852525d1722e58e2e4c78d863ccd8231cc326c649f683081405868951861a674b1522a587471465798f4f9788db0c30696a3a5ec7898649828340420263cce8e28caf31e9e31e872f28f13be863a448125e89a8440ae450abc08351c0ccac1aea341fdfeae9f685814ea163bfcb9172c118e57c065e4048d12f52e02c310163972fb518b93ecc31f76d90d34b6889a5e5d32861cbc97c4d4253ca1a9e53edb2f0c7a1c4ec22dca593355b0cc90a32ddfe9f2cc53a9ea192f9992f89b1e0231c53995832d0c9638ab9085ba1d424c5215c84cf12b9116c78084f98e46a8497903b195f011237dc869a58d5f1315cdac65a0648d2f33d7429d8e81d3c9098f3318efb24834d1b4fadc52d3e69a0655a36c3156b31563294d508c39086980b1cba2851b18680ae5833d)
(br 148
(k 7 13 0x12f51c21df665a17331133ea5a2e87d29e8160a4b4b29eb393bba94730e2648c64ccd1352d0bae82c50b30e26a19692329eb1a694f51d4d928a322c36a843e974a6c95674924a6094689a5e30697c2eba46d4755d4b4be9b2b0a4db55d2e9491fea5a8f5d60851b04b1a6a4b03)
(br 100
(k 7 12 0xc1494a6a4683a16a124e9698621c4288561926b150853587014490142c85aad67491266095248d0b4bcab516ba96a9b2b14224ea17d844b0ca9268ab31e4a4ed234cc7fb4c92abcc11fe226ff61a2c55ace7a217333ec3ed16ff36c849da4a538da468a72c4c37f85196292d363703)
(k 8 16 0x4ac4e5a692c0c5c8c17fc852f25614f39304b91712a672609f6068d1fe257032ccc7485714287d608b992d7495cb4305fe28450abcc1938a1968b1928a7d1d2d4952748c1f5833b16d5c569a3a4e91a4b3d1965393b46e4a61972216673eac4808a35c8b163956b3a491f2c6b0a8663a972f25e8fcec27e3f3d49c2e4c79da4623cb912e4f9466995ec793bec31df627ca4b0c9a32d0b3fe5f5d1a6638d35ca0e06b368f2b928c55abc32ca95cb4c579a6c7978812acc7051e66c669ae64f2590860972a317228423d734f63ac45c98f2125e24aaecbd8e2e545abc2e5608f61c84b111f4956e52d8614b53b0d2558820d468160c6cafa0e46d4e2c4c128429ca158b4e9e142d392b1c2856e1f4a7609212433d61bfe074d))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part29 : ClosedState 218 (0x40002001800040000000000000000000000, 0x2000000000000000000100445ffe000000000000000000000000000) :=
(br 128
(br 94
(k 8 13 0x12712e57a347f2dcd32668189b9389b97a26a925e898fb6689b2da24a5a2e97a6a27d2f5483f9a65496e3544c844fa5e1ec8b485134bc9b3e9114bd9a712128e96e698a934c469342359a712989fcbc92b34469344fd9a710c238a55362865bcfc586132714a8ec844252e699ac84a5512ab25a52956304714f9214bd3623eaa9354767b211561f53ecd1363887146a566620c54aad2109a485123ec9ec252b3527e90a6d2e2ac9da7e9b23e4da7a9f474558711f49b20d3e9569bfc4793e23c9f4d93f978c38984694a9b09b2950691a243e912358bb3d23e5067f135b91d4ed4109f91a8e4f54b9d93bb3a5429566559364787157b342ce831312f4d91e2ac9f1569b0ce8f44c338e2955793d26cff3f159a0a4a66a5e474cd1fca0ade7b179384489f208af26cfa4cd2584a55a71b)
(br 100
(k 7 15 0xba4bc411b51628cab4a92f0c31fd2a44c6cab26d6612a20d16429a8b352cf40a9256463dd24e2204955042a5038dd964a1ec26cca1034d9e52b414f622cd136549417f941a4a6b2d0cd44a0e5295209b66c6e068d)
(br 82
(k 7 11 0x23e4ecd1831d27a60cd42e9821025c9833d2266a8d2362e8659aaa48b87f59952236a92cd564f535222a92068ba6a8d5c857d6158e7b357fc8c3351a28d864d48d458c326a8b909274d423cb99aa349b4f8899128d33552fb22259a921945d4449f2ce6b2d)
(k 8 14 0x584208412e85d2dec25ccf45b93e558ba33cb934c3696654a4355428d32dc972cca4a0e9f6084f8a72254f559c4116876288b25f4f4f5561433d41d6e8540c745ca3626d56254a08bb1d28a0754fd865a9c84d19432974458ca81a0b35524f54319a9ec7441f0eafccc4d91d5bcfd1b13f92a3ad30cd4f53e3353d5bc8e064fc7dd1483d046288f5496e4fa0ecd1862ac204fa9f6987d5bcf62e23b3d9ac44b0a36a29722259a4bc3e9724083395eb94aa24a5d74cd1432dd0f3d8b869d1499c2491a3eb928a5cd7448d733d16e8fa661e4891a8bacd8198913e4d9239e972c10853067a41c89a0c5ca98e883b349e8cd4f63a22d3f998b991c0c48d27a0a726693348e7b178882e5829f2a454ac32f44c548c1819092e52a891829b0898e9610d32bd638890b415ccf66a8d))))
(br 146
(br 148
(k 7 14 0x859472b41e9a7d2468497485a46cd0a33e972750b7408ba44eda42d9aa509f6996e30cb75096d5293f13e61adc839f6c540d8414d072850242c69c1d2a255520ba9189baca12951a685a075d3693f45ca1a174b287233e850d2491aa59ab120650d03286d38b94d28aa9167a6a8a2e6ba34ec3239f89fd859b111a69f8b9a4945818ab2dcc95699b41)
(br 136
(k 8 13 0xafd3c4a97b3f13f95a2f3d13f54bec4f94a5e952d320658e2f4112790a2e484bd216a96984f9533f153177d858a54bd05d548ea2c4955ed8682152d349c34e8699a47031a6858d38f91fa196750e4f21398af88b5ba4f612c29527e6697a53e467112a2dd9ac516e40d8b3d40d1451d4f9585eac5364b4cd5492b1b52d2f45656111f4f49e5649e2e534a796eafa4f61163459fb34e245c1752a335523353d40cad8a2cc3c8cd38a2c1c61225cd26d0ba4fcd24d884c9e169556aac5492a2c283a829f908aea546995321368ab12a9f5693f152cf1532327e81a4254d059a9e84aeb34d21654a8261c84909b53d24658682cd408ab2429f028aa53ea33a90328d214f54ab9)
(br 160
(k 6 13 0xcd0afc0d5b4509fd160e50869c0d0726d210d381d849fa2f1b3e8691f67a968a166ac44fe0610385d3c25d030727e81a6e8a19a4dc2e3613e47b4c9b42ca2c1d2abd)
(k 8 15 0x2dca9153590698c359548fb2c3594090b0c4d357442ca934e562a4d383d353d5cc8427eb2408d35c843c5e36a11568d91b51495848955161612b7dc6ca2d74b0cb438942cd1a73d8b91b45c8dc8c9e93d8db4e0628b5d1f6cd908a93ec4fe46858cd12ad37dc6cab4247d87934e8a136cd1f69555c869a1f638aa43e95e954b44fd17525524a94d296cd81a131b08f669094aaaecab116e4a89cd650907b42d3e48d361a65f64e53e469f2469b42e361fca942c7da6d1e42ca9409f56208f4fd3685c6d452ce1234dac59a336ca34c8b27c9bacd84b089b586b339388a91524dac458895a2efbac99a712544ad61a59f64ac7da6eb23ec7dcac7da6d3d39d145ba164fcaf7d87da9ce2515594aa0418536136fb38aae42bd10725c6566846cbacd548a2d2481c252a29a2f5369ed14254a91f74da2ab642c9))))
(br 125
(br 94
(k 6 9 0x10653a6c4db4c4b94e608419ae228d29a9a8891568d8677fa6c7fa3735889271fe9b34e421c50b2244f95e9b26a22f599092315e8160d144fa46a382babd8227da69ac6e9295)
(br 144
(k 7 12 0x813eca5453342c523204a594a8424f55a68ea9a95588885a2caab4d4a3fd110ae9395222cea41ca942e229f11654a164fa94fa2a535222ab66ae4b09618884d4eb115c89f1d59e27c8b558411a485a2ca964ab434dfe558ab5888b0411a4baa6a5434ab59209fafd153b0ff2ad2a53a6c6195ad388834a544ab0c52a7e6b3d)
(k 8 13 0x1cc8d3346698a9ecd4a4ca4619492048d64b04a115e3f82fb24cf566aa2ae7b1109b23c699374d4463610b3ed2652b12c234ca340a961724aa04a198ab6cfeb2918b9529230fa69a8413693c6e9b3d5888d98a9523651ae453cf6222545692aa118a9695a51d84a695ab0c4429542b08a72b48da56233d9aa7c6686d4d48d33466b144d53e71b083e8ea56ca5422cf1b5895f564cd48c56ca52d4ac66cd491a5a2e6575588aa495959948ad334a55096253d475153914aa6a5a444ab56d6429cb95698652d2cb1b094b41cb3a5b351619aa346084fa1d42a529a23582c915650b341f5026684fb4caf2ac969a641103074aac6923344f986a10a6a7c52a7e62e9b278d8d37f8c10fad3234ab3fd2ab10d2668ad11a956086958b24b0cd455a469a8ab12ac312a9f2b2a2a9c40d85358d88da9c46d4e9f69c467b17)))
(br 137
(k 7 12 0x11ac1584a5ca494b2493a16b119a9a8579f53d58866c2d9230c7115ab71730b23a5596e568ff9ed0485b251721156283072c29abfe964ae5a4b64e28a5cd04a095a62bfe7e0adb0d053f8daa43a94142d0229696ca494885a5d728dc758642d5610b5cc8485a854a23655ab53d64acc26ac14694585941838c14848d95741127aca829aa567abd)
(br 143
(k 8 12 0x13d17b612c49eaab211a74114e548a748e6a3063a4fc8e95aa934c25c9f609a666a3682b916253e7a2c68e2c5929a8accd42f66aa3a9f3da0c6ca6a3a3168214b1d2068ba5e90d057307025596d346e7a25b3d8ba6a334af8cb69a373d13334ca3c6e7b3515f34ccb9ec5e8227aa52f4b12669db245366632e7b551a634e7b4190bfca092b12b3566a4234cab4ac7fa8b21aa9174853511a9aa36235a6a7166cb13e65ab445e829194545d2baf87fa37419aa567a4d457a362bd1b45d1b3d0a32ad419e8a590952d312b4fccd468ab6997d2fa95b35532311d2b5529ea5630c56a7b4190d557218655a8c9509f2ad524acac9195aa0c5c9595f48c4fb4c55cfe2f3d2362a67e8b89fcad1791b358b11)
(br 131
(k 8 14 0x284484714aaf44aac420c959ec4462846a544aaf61341222204a4ac52a629215682be4260c7420c972cd025256295242ad3169614b32d2f8bb1683450a34458a4b55b52d7a34ccb2c22834b9ecb414288a833d45cce2e474699164fab4658cb5b9373d90bfca299a23b2b40c60902a6a5a4b5553063a5299b49508c128466c0c3a993211923264266d255a2dc9f2564fd2b4f9932f3358b290a32a451c863a888478bea352869ac29ec840cf42d82a5a493d3fccf1a6a4a7aa590c769651c88d853d27a22c45cfd3ec509f8b845a229f81a3682b9)
(k 8 15 0x9e94958b4cb0a434b133a5a46cf2b24d5735f0b7a5a46284b95294546d6228b1b648acc6e7257559584b0c8e533f11b4d69634c4fae6464d4aaa8b4d9cd3c5548113d9f8a496640c76ab1b0818eae42558a5cca5825b4c12044a93d40af6c22e46196e9aca4b0a054248d652375911b2ada664cf4a492a94a856309292588ad908b11624764355a28698d397d56522ac90a3caf5ca5b0b23a425594a9299089723c4d4d38d8d31d51e9f04b9c59a459a6ab0d2b7236c22a454a9c559922ae5a9512a46a46cd628c311d55a7e57c843351a548af28d8a28da7235c85e8bd234b14aa2f2d16e629a64cd5711a6296e65cfe128eaac9f9a6b91a62dcd351d5796c6e7b11)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part30 : ClosedState 218 (0x40002001a00000000000000000000000000, 0x2000000000000000000100445ffe000040000000000000000000000) :=
(br 86
(br 88
(k 8 15 0xda7fa4c8d8ff8491b3fcfa36a6c7f91f92a5ca7090bfcfe2627dbfd0a1fc969c47512e790717fa158232c4316c18c7d0eca78d9fe855ba7c7f9561847d4f94e4942f8e33144434aaca736871286ac90342e922964227d3f4bca7250d63dc244fa7e9097238beca74b818c24fb0e248cbea32620c612ab0fea746b1c47cbe3087fcc6124990924b111567dbfc7fa4d3e1d50b216b9262958ff5cc24424ea5350b2ac14616c742c945c9fefb4b87f9fc974daf43fc5d1cc6b18d2e1d5364f92646c8bbfcc7126653f8931950a1fc7f94a974687f14f4fd1b484fe9b17231c63cfcfe485fe970a51ea7df61f690a3e4b11794a36630962ad26852354e95)
(br 74
(br 100
(k 7 11 0xf6c73fc3d87363a3c3fa6c930f68591249a2c978d2a71f6859232833d63a524f48b266505173fbedfe1a49b24c7f98e559253ecf649a2c5592634a9c6321136498c71cc3ca6c94a4cde42d2f13f4be62a4ca49988d4be3e7dbfc3787f42cfb3db1d164bd4ec108d848c722ca7a490347d0b4bc8d21697aca3feb21ec46bfd2f949bc9792946a9e6271)
(k 8 12 0x1f6c10cb38aac7f8b685a521072f96c7da0f0ba0844d05964c4ff2241e4764d84d3986f1cc933fcbe61608398de53a7ccb12b2fa92c138a347f827c692868d3096c1a6aa46a5b0b6386f224795c8891960f7295c8d2651567f88b1bd7279909293fd0b10b329d4196167f07f47d16165f67b1f646cff4c4958b63fca4c28d1727fa42ac93141e527960a9484a0e2365cbec63c1cb68590311ac73fc81d8c3c90455a6aa0a5a499170b98898a5e266fb4fbfc84a16998614dc6c858f6256859f6731ed3e50430a3516c7608156931ff2db8879accc4e25c43d8d21ed6434ae248cfbac9e4478fb579038f9596391f3ed25a2d0642bd))
(br 81
(k 8 13 0x4fd4f4bca511f3ed92ff12b2f92b8f9feab2e45c8a5559293fd932111e84a4a23df64590922c7da635b29d491c51a42438a4afb22cf62348b116324f7311164ce2e5ca4b1107d478fb4487b45c854a45d2b07b46912508e3092568b10a45c9556c70854788b3a91aa908b23e4a494be17cd23d925484fa2348b26692c44e20be929a43f8faa50893f8fa8d222469c58a3fc468388fe8d95c24388f28fa568b24238bed829f)
(br 144
(k 8 13 0xff30492d0423aff4a4f2929a47d8aabed25639d44b9162248b63aac4ce5622d0b27c5ca4b411fe549293fd3e69889173fc47aa4949fe9f2562ea2e3ab712523d7211d27ae43da16c111f5c8ff1ed965b9e46594465a851645d1f3ec8f4f87b1f48f22c494fe1ac8f27cfa45913550fa45a858ea51fe579563ecab11656df6ff4f8525565cccc445565cc94fb4b8a39feacabf33223252b27fbed1e4ad7123e22d2f31e0e5c617331fead8ff5cbec88ab2296cb25aa88f11e49abc45c7c7d87d92b1cada0e7d87d2e44793e7992d1682bd1421fc929277d9ccea0f637c94a74b9173ec39956a7449174fd2f458549412c88b31c832522f491564d8ab4b90b4bcbd479e4a08a77da268a12e2a51e1e53645ccc8fa929ed0445c5cfb7f84128495d2652c9)
(br 151
(k 7 13 0xc911aa0992ab2527f92922d8aa0850a828b1fecb9a91b3fd2960a7c5591a3899285a0e294c95064ac723a4c51a22d92a911fa0909988694c64a38af45053123c8b29d2511798a9445e6292aad8e23f41213312e49fa6325136715e9174954108d98b25526b1923053e495174248bd057a79)
(k 8 12 0x1932b4945392529d4a23c85a3a4694a8b131459b56f031317f88d5592511f2b256735b8fb0e72b60a7c7d90328f0b2069fa5c9f928a0ab31b3fc51e070b9888b1fe97608475590e6458feff98a7ce2bd0c75297a494c76489acc44592322428ae57a2465caf4c722cb311469334fd23554af91b2dcc42e51ac18e8b7097639568da4a45c479174f5ca3ebd22e224854958ec9a08ab07d4f8b92ca344c63a4c43696f118188896eff4fa947d862d064a9895548d2513e83d0423573315b941246aea2e9891740d4da0ae42ad1ba0c963ebd1495e925524f62acbda0b24f33d))))))
(br 94
(br 88
(k 8 15 0x7918f1113e42a4c2acea9b262619318d83ab05fe1ed560831ac7b3f883578ac9850949b1c4b877428f6ab0d23a8c125e5aff1482a9845793e2be364b5fefb42442a13311e8f93ec1ff4961d142c91b0be67309fe2bce3314251a952922769307749bfc52136c10e67b15e71468511267907929f234f9234ad034fd371b12d145234f842d049ccb4368f64ad0742d5526c7929f47f8c38f911426561dcaf4a83bbfc5f0f2208798392b41cce234839f4f6af4991f4ec3ba56ab25e7f92a469ac4692a7b20683a567da5e30e3e2ad3b3edfe85a152eb9)
(br 74
(k 8 14 0xff225923fcf32105d4b9844b9163fa363edfec10c2618fb42c7b3ca041a4c17f9029b2c285a3e25e2ebfc19e5f0b988b94f48f9fe2e9864242d2147c1e64285c9446833a4a8bcbc8f85cc4e24251f408ff03bccc5d7fa3e9f91e970d2a0a12378c28506922666266ff1ec714688d8fa2e02ab2c685885ce52598849b1c3baac5c95679908f9109308b2449f23d17255a36024bd0b0c28d1e502127011268107920526fb4785598e61484812e8969a4a49f6808fb98a34a4a5692ae29097198c2c929f61e4fb4790155be4e2af0e24c471578612b2713f884a62736082a98484b0417c61accc41fce2448c32113149463b04c3411e8498fe3a8c73fcc244b041f4e6714686f2147db047126242d8238c6c10cde8f0e2ab15622e71988937dbfcf29f)
(k 8 13 0xb90c21857211ab980a14629728112e4050a892029b0fb20d125ca626088bcc5113051d2887d11641a265a1f28964a949588fd058a1fe84a266241c8bcc4e211e63a9498a147d085989c64a4244590a42ca2928e33112585d05732f0ba4790230d171062ac7b64a949c9173ed92304a9aacc42ad9227cc33eeab014484dc944085793e7fbed120eb4592d54e22bc47aa480a4a51504fa2244788f368ea44512a90812252e3d15e8fa4a2a60e2ae7b415cc842898a314e22e46d3e819d6eb94488923d06315022247d8f6b923c814b92122f114c430c8b88a431f2232511a30902c511e4c511469c490a2221497a1671446624463e895584f1bc5f0fb418c235a5c41a4c4990640b14445727d16e2dc922146f2dd721731155a254a4448891e506367d0ff2f96e8f85d236854188317138bfc428e28f0e2ab98a253e79)))
(br 98
(br 100
(k 7 11 0x97a9e8d2944450136aac9ea025795681081538859b4891033d5591b4a41cd1e3b8fea11568195a544051a222809028d5794a2026d55be44588dd3d1f53c0cb8a821c62253d07808fb202c329c98a0e872632f3683494a951c52f10e979b65aa9)
(br 82
(k 8 13 0x17c8f20c479fc2f91e3f9ec5591e27d5e2528b369065d13e3fa1c818c37fa16948ba8e9f27911a3ed2b3c846a54469e4924bc8f1fca90c24784d225073f84d50a547da1e728127e4f89f4a5f227e164f428a8c79103390d28593f590790caa346a5b2918e13ea394be5f6172952051d2aa8e89596ca60e237033fe3ec10ba9e8c711e55a3643c2e5a46cc7186ff22ea7abb0b27a43a176106946b066a5a42ad425d08b2e8a253d2f52d828d9492f4f4691e455952a4ce63b3112b29cfe6092b1726392d47cfd164f48bcc49ec95074384fc5cc70fbadad296cd4968fa8eaa492be54711)
(br 97
(k 7 11 0x13d5043c90f2902fa9cf241d0e10aa15c92f405531d0859aa3e95a022050110ea15c8428f3174ac1ae97035392b22c9f51a3429c55a7d2d8b8a714eb99e92b27c288fa44aa5471112a5154e4052b559462a4fa2a4a5cae3a2848eaae7af9)
(k 8 15 0x42a848110a4a4c745a34388735090220512af282b0a562851f409318eaa439a363e65e4bd292062e44488c9445c0496bed5287073508d24091a32c713e45087d38a055e9507d1f271469311c47b1f45744820c7146a2446a55821c495be489222449f27d54a8c548a39fe5d2148bca51d2367f94f85853b1c8b4290bb0cd48bc7cb68a19aa3a26b2f85cac4592a518a32924e69f4b292a7879b3d04a6c762f014687912a8ecaca091a0e2a6d2e3b014092d15245cfc29d8e458658bac722d125c9033d11211238a7c8b46845c7552a38888ea8411671514a5a7b0946d85112229ec945151a52ca38ec05f2ab))))
(br 146
(k 8 13 0x252c315294b1c639932d1564f58f2118e41d924f48dbed29328ea25cf64a5064a4dab113e639f22068f2acc72526391657a544f91663957211865ba5263be4ba4842ae434d11663be52926885a5ef924242df2c32dc5bca45bc6c1e5f2ab11607f58a5ea7ca458be6dac736a845562224e4f916548c228c856e485868d8208b25b25aa692d7c8a43f939439945194454887588f92c6aa28c8418d0a4988b61895a7b210af2e90ef9b6a858e7d25e56542589474ad6590a22254b14443c91654c869a485119e88fa72a112f2855dac8a3a8a9cc1c518f2b1be8790921ca3ea1a6a7b2120654c44fab9)
(br 152
(k 8 13 0x32c7f9748f1fe8511d234418f2c37f91e325568b0b13f8da4f4f21e43cadcc310e90ac5fe2dd1e9f14e18c9f29d0a53c269fc609950ec71034853523d8629d563fc5ba3d3e4d511638b7222ff23c88b1c88aa51a1fe9f14643b1d492a65a8908708750a1442a2e3a1448894e144d6871e49e8652250e58b1d1a48434cd490d649ad844388740d631114258a14da1b42250e8d54ae4559fe4a49499258df428586648ff589742eaca42e6b612e2206b1bece4838c381a2e3c821cc2b1b290746ee213c835b65257e6ac14693946c8bbfc3ee4230cc18bdf464cd48d982b0d667a2b242ec257d4b4fe722c4b296582c72ad1b0a7abb3d8b834b1d17b2bfe5a95)
(br 92
(k 8 12 0x47a843792ec108f509832f2c447a5f214744e5292c67ea7c0c0a9b2d7e4e4f52323b559fa2f111612c62e4f5359088eb0430d2e9512eb126b2181822c794696291c5c47546a988c7c8187990a9e2931f5ad165948f86fa3b0c4994717958a2cbd4f23e165654d474ac90b8ed244098258aba9e845a869a8ec8697070792552b509622c4952a67211e3067f590933fd4222cf34d909558885892b14e8b90d3458a14486ab113684aa844ab051114e4bac51afb)
(br 80
(k 8 13 0x12f273690a71f55e6198258a34a6c9c939823047fa58f246cc75893f49e4349186215564fe073d0b18b899cf64230c9eac52127a58c6e071f2428190230c5bc5dfe12ac322d1e53c85996318fe971868f11e3fa4c17c8f2167f4aa2d8f071063d8f21e55e31c409ec65924408fa85588c727d2b1ff071e58230c7c89f4a8971fd62439594852b4cd479cb1ca38af8b8876394f49c53c5d3e2be6b1b24258bfe7afb)
(k 8 12 0xc323647a7c53b1c31ebf3515663be45b88b6193e116c37f9564447c9943ed3345c9a3ed4ec963c8422c8328d8615eab09a8b5ba046196153562184652054d6099230cb11e5351f62ac8f45d863fd62c9908649028f2adf21e49cb243ed074689728c7961a043d8ce3a90219cc31f46131c33a06724b426d8665a3492b11fe149f23fcf213f53d8e48e972b0cb53e5307468234c97dc6c7da6a64b1e7a1073a8b2c711aa5a6aff96b069295))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part31 : ClosedState 218 (0x2040002001800000000000000000000000000, 0x2000000000000000000100445ffe200040000000000000000000000) :=
(br 146
(k 8 15 0x1451728d8b9b1961a2a273f27e5c8f919a5868b3f55c7c5e98e4fe032f03ed62951f58e4b545649014457244503202889574f1034fe232b668639dd2b2e45caad7a444f93eca13255a2f54940d3f095a7e38a545167e95b355eab4dd7c558a94a51b284ab5691b24495aa454ab42bd174ad5259aad9a46c57aad7ab712b978bd31c7ccbc2955f17a59013e45359a9ec457d1817c8bd2baafcf4cd88d14b3a965354556858d951166ca67f4314663a3631e8e17a9b4f4949f25e9e67e3e47ca044bd7a2f5f30118e4ad3f4f8ad4f5f31109326ca92555e3e5464fc66a058f41558174ad84be446c81ca53e978ab31df2a55094113f8093fa0c6ca0ca592c5)
(br 128
(br 141
(k 7 11 0x324fb45c46a5426c51a7e7e8bb352f16681a2e29284cfc2cc9f9ec5d4f6689b5eadcaca822f4a7c758e4744755650a942863aa915e97af67e53e06504468ef4914b336834f8bb14294c96394109f7d961a0cf45799e4fb357a4443351a648b3a0af4aaa9ea0c742f5f73d9f82c33f5e94f66d045e992a0cf62f27)
(br 99
(k 7 12 0x29cfb0fb284c960a3a3ee5b271663d8957d9fc96a2e4b99227d137daa44f94a444f9558a515ec914248aae4e49c5b284a50ca49d4f998658baac27e657c88952bec45cfba7b2552cd0a725cf612aaf1fea727c5793e2554e7b7d88517434a544aa44cd2263b85d44aa556bd12a4394614e955e93e0ca3baa44b50ea525a84a54855591d0c18ebe4408fe3ba9542c5)
(k 8 14 0x152af06f0f938abc9b5486f4252a4f90959b3484884a54892a4afa3e3ee7e9b4b8714844d89b38b343093638a555ebd07909b7c88d4fb355e2948d51b1445c79578af27cb313e7dc84a785babe7b176692d42447d2733a129724e26d9a1c52aaf5e8a091f9c8959a8952829cb362eaf13e549f2a362df47d8874454d4691149c54a4ea38b827e228d81a4223a2bd1b350f25654d669471709f29d1b036291d3ec3ee423ed529723a11b352de7b03528ab27c53c0ca09112164e4243dcfd1a27ecd54a5c48455893cf51b17668ab1568d4aabd7ab903ed4aa9152c913ec10adc24fb1f7434f95253885112a95595f24297dec3590a9dcfd36bd4b8b913e11b17425564dadc528a5648a58bb148b9f61f6a513e8d62cd546ff)))
(br 143
(k 7 12 0xc512eb918a9eaac0a36295abaaaec215eab197339ec5c9fcac57e7a568bd9f86299a569499fc5d46314314e2518a69f2c29acfd410a33358a4fe7b1757be4146b931451b06664d57a2dcc55ee2eff0b14d9593366a163639e8b1cf672336824f53fa28b12f4588c54f53960c743354229d1b3511a32d525bd057303)
(br 137
(k 7 11 0x49c315572f4fc93956978c54a4cb5798ea72924a4f9b093516e94be467a6a55acc6493f55b1d5a31c5598ead28215aa196f41b0ae57a4a4ab192950ada0b1cbd62c24559465799e294a92f4c519a5698a4b95eab15a2bd522a4af5eae67e15743161938ff3f63bec6695a5ba6a12e19ab92b4c57daa67e29d7a32462aacadbeca1acebda9d8eff)
(br 149
(k 8 12 0xc53ec444b15268f094bc526124d69e53c67bec97c268a26a639474f18aa28f9336869ac26535715f28e2e47535554a198a3154faad1425d7b611616688d334c962ca6134b18e3e68650949314629f22b4c531cb95ed845896e648b72c2b95e8f92f4c962d14a199a2358b2984862d15290c93358a5e9475587f638c594d245487b2ad5e638c551ae5f73f212af9454a67e2134921229542c5212b0cd427d1a2858a5866ab95169f03)
(br 158
(k 8 13 0x5192e9f1474f26a8b86299a65d864eaf1422357a2bd8a6585e98b4932ec33f266334c93146482ea22af62aacad156bd9f8f927e324bdafc864f452425265a17a3f9462353ec1af8b3ad6a18aac8549afc9d5e2b44f946c12d72d1111f2c5afa4e5d66b33a799759c28d564fdec46d7d351739398b47292659067f9fb1c6397aa198a9a94f4fc9fcd49fd7e6617b35316c6ff29e59d4753e922b2ab324bd313499f8a7d253f938c7c5d274fe6b1b)
(br 164
(k 8 13 0x48463ac455a72204ab31d5f4d69e305369514690921156af6599289112a7a6a5491ab915e2aca529eb16388d548890f957a6d2a1128b98e8d0972358eb15cb344f86b55926c2860a345595e714486395e4fc9ca0cd69e48439b04ff14e9ac6d3612eab2bc7114fa091a950f2a0c842367ea7ac572bd156638c132c2baad5e2f4c9204a6d04c14485ea14c14d87f1f24688d5594ac74389f28a529368d324f95188d3e44087b639527ca959ac5)
(k 8 12 0x324bd1599f9592f65b111679383fe5e7e4fd8e2bd7a59cb1dd66b4128af91565392d4fd0e1273f578f91f34193d0c9a95231d1a505215e85792ebd2a467a4f210bd31d1b35668abbfd5f2bc578b631caf5ccfc9f95f271f26797a6399a31caf659351625291ac72f4a95cd3d5a15652b1cf909f4694a234e25ca8c1b51a52911295522adf2cd62d84af941a194193893ca541628a514ac514162ccc659067f22264a8266941234cd5c88d18ec956aa463a363168225c49d2eb95899abd9f8a32bd0911b5d2f453ce252b344fd5694ab5f219a2f4c756aa42bccf5cd0ca694d5957a2c59a2836313eaf28b3f56c9e4355))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part32 : ClosedState 218 (0x40022001800000000000000000000000000, 0x2000000000000000002100445ffe200040000000000000000000000) :=
(br 94
(br 141
(k 8 14 0x28246aac9b1474fe4ab144c5793e2345655e79b09254b6024b49ecae22112a793f1724b3fa089fd0626c509f2bc2c4c196a7a9fdbca2a969ea9eb227ea2cc44a94b49b2925095578b14f9369eb064f54f49a68abdbd4f2de53b24aca965fd4fb1c5d3fa084da3c1ecc32ae9ec70f641cfe8f27067d1d3f89913334469937158426caf6699f41a494152c57857d6e7f1324eab95b9f99ecd9889f2e2226c229e2298a34b896388a62c95067b35)
(br 147
(br 99
(k 7 12 0x4aa9d4f11a224552354e3248d56a3c4891a4a9629f15a1624196cac9cede22e95a6a0e67b2954e85d2d3e52ca4a7a80dbc55d1e9f2d29e254891ec4492a832345692aa54fb04b3ae622f73478558574194a9f23ede12e7b20caba3cfc5391a0ba388714f91f3307b44a9d062243b85d08139a5512711ed56af)
(k 8 15 0x83234911e40e29366962204933c83e94321cfd0741abc9aa8e234a926ca73e9121629b44ca756a5c234751f4791134f51a389ec92a6c8ba0d5e092c86164d51a2551349682af408aca7c234acab53ec124a9895a4d4f94c541283675652a9e97f2df434ae422b47789abce745079a792d424794f899a9280a7c4f886498b1d268f3f4b8a793e398baa6a4a953144a85d12a7123e6624a95316167716266a02628911c52a9b0a09767a17471908958089342e268957aac9589311256d1e7e212932127b4f847d3c9f29e4f9e5093985899b414d4b08932c34b3368224c731ed625047990d3495c942359a5893598a427126a11a9549ab55eb9))
(br 87
(k 8 14 0xf91e44688d588c758488a7b457cd7c2a48d58d0c4693d66cd42e5612c6929885cb366b0b28a9884acd44ac2e92222cd26288a54468abd3616b15ccac19a8913f3d126ad999495865623c5c88d47a4c3b912ab13e44d128354858a3c1128f19e66ab4d858d65210b1479029b1629ea345ca8b2b27a4853d4f9622c73da6ab21e4a919a8d2d76f95c46862ac5724c5d159559c43d95950572505567944d8a50561404becf43d9564999f139acfc9fa56458954088b1ed8e27f312232b485722432b1624ce4295a3c459419096f55e56b911a45b1e1631c4aae58b0729e162a925ac54d496a6b4f0a9a08a94f64295a6b45a590b4d444b1496a6a8d25a9aa86255314b69e8b19a2566225642929314b69eabb188d11e8327aab24a4f52d62dbc56a7a0f24f68a8f11a3cae4aba1a4e7f17)
(br 75
(k 7 14 0x1070ffa4a7f31126888a4d35fe23ccfa3ccc888cfa3cac8392b225564594115647a247f92d89a43012e811249c8572479573f3fcce4fcff1172156aa48399e2548919a5691280a3c448d6a3aae7e4f4b1485fe9b0cf99a262968d27c3353d4693f33485137f88d12189ab4a091b010852b4953351a31caba0cc42b53346cf67f351724aa26a5a0e4f99f0b)
(k 8 14 0x4091e554ad4f495235fe9b12a20c79235fea708f336be3e438a168fa789a99a8d7faac7f93d10b47c1cff3c8b93fe429f071286ff2e48d0b9469e53e12a5691a4fbfc56a3d362354724c9092157df29a8909c4b92255251c4a97d8a4693f332de548be4fcac4d525a39271355cfc2c53e2b592255131164893f3f12a89cb5562b4113337faaca727c4f956669625388b2ac88a7ca795853ab445a54cd11eb199d7d1a1fea724289ab44f67e9f098cfd2a3fd2d538a722d5a4b53e710714a895538954f89527f1356a366a29e83a3c3ea429f0ee44aad5211a48a7ca510a40aac7f902a711aa0a2e9594a53848cb48d4fa547fc4d8a424425628d27e16c7)))))
(br 98
(br 79
(k 8 12 0xfe45a3463840a3516a51163e42ca2c7346ab4ab1f24f4913054a0609ed8ea596857974638369ecfea5156f9508a11c43b877419564d85d1c46d49abc57907388612e582730612055e528af28596609fd1a9511a3d8a94187fa9f33558e6102a115a9ea2252a351631c9fa9f1b3fa1c429525292d4482ea24852a4953e5562b45166a2b5fe611072f90641d2a2ac8321234a551311061a48be4a9061fc88a0c6944b043ea4452e564a495c5df2293619a8f94d622714051aa3)
(br 97
(k 6 9 0x539467f10e12b4aa9cfe156c90bea514e8d1fd47172528890e28eba28c1fd46a596aa429ca53f9292ad46f9)
(br 100
(k 6 12 0x11aaf15e812a4ad10e3c8ba56a4e518952a49595a494be8b9f9132a55eab27e2acaf09546a8e2e2b54154ca4a095a58d4f468af2ad0217ca74a9531b22eff)
(br 82
(k 8 18 0x12d31c45c8b409015598eaf14f8b854a8cc794bfc4998e28c94b1dfe14ec75786f1359689595889205563348921ccac7c49ec2e5822be6a286522acb98887f1568da2c40881668ab4aabc60a0210e7f45a8e2e2ac8b0af3d916812449eb04a306322c7f20491144a3a690ec4cd460a6b390771fd4260a26245462450f2914e0de3fa2cab4a87b0d6ab6690e0f69551c458e8d0672b5562f8cd2ad8e524b0a9f350ab4acac41cc14a99b1757c2c519135087f29c1e4f6af408469ec8b99a4fe268b226a721c57a8d8e4fc37a2caaa4a80a8c6694692846ccd0b88abd56f9)
(k 8 13 0x9557a270b0b09759b4111336ca49a92a40896a5499a4a96aa46695a8da7b3514f8d95e4b53525b5b15b259fc5e8231c95abe17111095093fb094d53c939139aa8e215033fa09459484f49ed154f99cfe2225451ca44a8b99fc465628c8b14356d9a9e97c1ec8b4f52b88ab649a16af8b96128eab93d3366696d0427b3f99c452912d3358e24d47177fa349389513d4ae9a8d0e289a2517578cd2b52731c24c8b196418e28d6692b2ab1132c99912714aabe9e2668b11a44a8c4a95a2251a2ef334593c23656ad871113114d6660e2951e4a349abe7ef9)))))
(br 102
(br 88
(k 7 16 0x11b29f274f447a372509323d5e51ae499a625c8cb20c909cc9128e41cfe7f87f1ee7e970771cd1aab0f623556afa188d11aa3244a3a5c468a5325312c90290922234714ba3c659064b9fc3f87f47961505312e51aaf9388babe16c709723d5623d8ef91659f92145c55a7e9697455478af2233f4d8cf23d178d88f05d0d51e3fa8c4fe369b18e8da0cfaa9)
(br 92
(k 6 8 0xa150440832d055253caf85c444ba229a91b49c49abc658b8af23c45d5e47a7f1195a340814bcfd2b548a7a56819a899a4d354ad1acf)
(br 86
(k 7 12 0x11b26a4da16ab24a389364c5352ac8724ea30f63fa3d8e4d48b90b63c949a93545e373122f410449fe7e26d0b22517214a89544d251a463c2d52c912a9092d236c92866a31e4e4d87f18e578ff2134812250a2cfe22c7b57b1e16a50de47845c4c712acaaa2248a958e4447933c478f2ab06f559c6c2f9)
(k 8 15 0x46d0711a2351e43a8c968d24451a4b869234ff51a949ca6280824c8d4793701548a91fd0b0ba45a166f09aa669395c6a4e67a98a351b508928a68b28c405127b046a24a13d87f12a8d51a047c836902509ecf93f88ba22f9548a320c225f2639ec4aa4d1a8f26b1b5283e48d3eaa4a50e612639a04e29526b1b67abc7c896c448bbe425cee3251726693be4cb41548f9244a54d888aa498a4f1746885c4541192912964a1c50b20485a944091138a3463a661c4f954a1610238a8e4ec90752046147946388710e28d2b91149616af0a96488d2a6222a527a0836aa48d42d2711a888e285abe2e325115053d909f26508d88992a7854a2d1e5350b3e535262b7a4285c455f2b0e61d48d1f20ea4695e7e7157a6d2a12b4d4d49b1524dd047b42c5493626cf685a0453c92abe164da9412b352b941077196825763a3542ab))))
(br 86
(br 92
(k 7 10 0x1fe7921638aac1469f548abd36169a90b2a5351567590c444f8c70f29f9383ca7c4fa2cc785a948b84fcc66a5489f3c9414a45484f4592e57aab114a8b0cd6268d09711e4ba94939384253e9731e162551ab1)
(br 103
(k 5 10 0x26b336592532e7e4d4e64fd1e4d4a97fa5c24d2a15e7e838f939abc54a6b1b)
(br 96
(k 7 14 0x11a95113a1a4e2bc9f44e16a510b4b9464fac4579464c52945b2428c9f9989544e8627ca5146c993cfc588a52c49f539311168d42c3f91a85a94b125a46a7ca6ab34524f1b2862974398a17294acac589460934f916a732e7a24ca32bca722c98959a1a4f3d4ac5c64888ac450a9451916c9638a18c92949f93d56521164fccd3b7fc848594342e66968a728d139396d2c485b2ca744d412daa3d5652f9)
(br 100
(k 7 14 0x6f14e4da367f26a49d35208e2a312946e221bce21fc9b3fe42236a1cc48d42e2e8b282218c2368b12569fc96128d92746d4e4a5334d49fc9d0b5590923c47c9c47cd5460868f0e2478731ed1aa35787f0c22887f389ec898714ac2c186221fe62184713da3425616468d516c706a46cd22bcc78591aa924a2255e5393f11aaf5188d44c712224fd4238c951622ca331d56f9)
(k 8 14 0x512361c5161473f0e28b4bc4493845c84def92169aa8426aa33894e25d2a8d13f4a52a89a4256531485139a91744df222696a7ef99389aa4e9f858f91167129c3992e308e245a547fc4d1aab10b217312452a2450e2be4225c7b1ac90a166f5589f13132c2c8986f4aa347c8658591346a441fd0e1fc8d42e26a1459131f25793f272264aa3546a50b63889529c7114e8d2567ca5a214979f93f46aae860959fe14539576b11e5382da3d4655d1c27d46a593883a128f27cab85ac43fa4e25435a9e4862ef922e9f88b99c44438552bd2a8d638c70635091a969169f08b9084aa350b63abd4a0871fd3ec75889a91a8b87b9392e9f1f24693363cfd562ac8d425170ff3f08d5597b4fcd4a90ea4d51a52a2dfecb)))))
(br 92
(k 6 12 0x1952b13e23c7b46d8e42c9c4598f0b2a423d8e4f84fa2c60b1e1614665549f46084bb050112e49c44ca305314460e4493f19c83a5c88912c7439173c898b1c898988723c3ca5d628d)
(br 96
(k 7 11 0x49c45e367f87763a347f88d63cb4a1a968d8771ec6763a2e2350b46c8bbfe5b3111a22e7b22c1ed93270c94ce2252539a6a358e19298c9e373d1178d9217f90b29a85a358e22f1b04946b1e7a7d226216851f48d14e2548d4fb0c1747d8583f8de9546a2d8e2bc41a7cc726e36107a4a268d26d217fa849e9217f8a3c4c648fa96c9d8f01)
(br 99
(k 8 16 0x6496240a434d2632d06d648ca8d85b2465a0dac941c6520e91204f6459fc32d5e588af51e225569a27699a8f110974793e57ac65b0b1566189ca4b3114641d3f92c44b196aa496a6622d575ed3f14645ccebe46d3f4ce6a2be61204b19c8770eecb1ec4b95e339464d67281a4830e7b11077658f6b198a3415ecb1ed629090b2a41fd5e28d53212169090eb1929f448a4296854a232d988630d62be267f0670c4a732e2298a34619f226299abc579f34346ce67a8912d618c94b66a1931b2bc9acb64e2bc3e5279aa2289cb5530115e14c44e165d4586d0868d98d0b1624aa34478ce3fd212c4c6a727c49c8627e169761819d5f0b12a43a3556a1)
(k 8 12 0x8307caa44aa2e8d22f0b47890aa51349d0b217175589511a3b87d20d528f58b2c8d946235291531b5790b26ca955b24468812551e94840cac33a3ccf10210d1e1fdf225481549573f13619d0154bfc9f4b898a542551a811565f11a1f52d7c9271547f2352a8f094d267e4fe425253d27a80d2e2eff12a8088f968f29f51893a8c51a7c20298c94813f88128d3f171464c53d4b4a34acd433867192469fc9f51aa636c3))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part33 : ClosedState 218 (0x40002001800000000000000000000000000, 0x2000000000000000002100465ffe200040000000000000000000000) :=
(br 150
(br 75
(br 127
(k 7 11 0x2b4b1262c312f44c2b62258b34e2294b10f61c516ad2769fa92116ad29e873114f134683ed24618faa52b552c7095225565894e29d1311689cfca6d255a163434ecfe19a892969d9f489ab5522c49890680cfd36bd2822835fa48c32f63e22c8326c9f3048994e99b1ca488d26e5e89af60335)
(br 148
(k 4 6 0x1614fcb690b49eb22c59b4929649ccfa4a6b13)
(br 85
(k 8 14 0x27f1108b3a92246c04648f9324e2217111f21dd92889c51623ef937a5423d524693526293c449891395c2c12cc2538de1873f3da6d2a29d0144c989525d44af49893d4c53f24b278889524a22cf96199461a348fa4e17ab0c967e9b80a944d8c7336162350b478859f32b52d3d24acd24a5399266a3cb5a96a1a8292a7e4e475110955e9968d2129b23aa3a624454151e4b279f9413e65e21659d7c9acbc46cfe262c446d063ead)
(k 8 16 0x216cb33cb1216c31315654bafa260954967f11958a6d2c669624f6029b0cd88cae4e9a8a5405359789aa97274be16bd25699afe12a38a3458ada88c95090b185b0c28d3daecec2c4938491661d0ebe2f4a54f4a3282a1d2492a1261cad3e1aca71974306ba5cec44c9ececdf6f17385a7618684d24a4c96564ed2b66a7a4043e64b8b28250693074ae975f13b141a48ad7cd2c9ed0d2b9292b1974384895c2d869f93892a634b2233b32c2b562446baa4a630b1626693128ccd2f438ac6124f622186b119a5e88f58c242a458953591c64a1128d9ec46df2ba390930c49a2c28cbd294fa61aa43d9174320216b57e82a3d2d3b2234392a1252d87272b29da3a0fe54b0c93c96221c48d19a4697b47476132b2ef139f95541c42541469f33d2822c53d505f3250a95297a4f5f2584bd9ac065ec7))))
(br 85
(br 86
(k 7 12 0x92a16bd27c1843c9bd135ec9c45e6232498af4a0be63e2dcc521637d7c9f12a27d9b4f47e562569ac450b8d8ff25f2523a4f5598889eab311b0cac496831f1ff139fa2c4be4a898de285124946f4a9134687105d389428921687368ff42d090e285c94979fe7321c39a9c4a51338a166f488953350b18a85c9466cac9f9ff1345b1c4262627c649864e4ad1322d1a12b84a3446b1c4451a52a2d8aa3)
(br 98
(k 7 12 0x1292569cc750922e31dfea514ac925245d2b3fd4a5ed84858bdac91b3fd928ecc42c97aa6a7292d04519165092a13f36b2492a955244c478e245a557a12abd06945a4aa563c04458614a81852b2b46892a56952569292aa50e22566198a028d668a5266adcfc3348b548a54a97b2b12a528a595c96b22b653c6d3309557916638955ecfc9f94b2528e32e7e22c7b32ca7494c3528955e8bd64cae7b11)
(br 94
(k 7 11 0xcd294a911357a3498a220f2931d56226d2208d4592f92b3513809c41bc2aa2ce25882e8f938abc8b3082f9c4f22442be1248ac4acc4488a8693a1731958f90c23c9fe184798891e3da367a0e2af4da54226913887111142ce2952167fc4e6249c8d14a4feab2f0c749e6a9fc4e021e44194189a2c89abc9c9098898e8d26e7a89)
(k 8 13 0x1531106511552b10ea22c8f3291da484d9167111e45995f249c93be5223e51b0126252602488ff2cc22b1c639956242c2ea7ca926242513524ff4d4bec746a8449d174fd3d4048ba7e809d62216693c05f21f271404338f9388f68b1179ea56444f9389851a262714046f0f224d1f42d3338a2d3d1528588b2b07337a6d929515e2bc9b11a116a926d8685cc47c98693a164dc96224453d4c52242cf94f46399285cc42bc61aa6b230cc726cb79ec4512111329928b19297c9422d873524a26d399792593be445acc186953b90e30cf944b1e022cc44d1e9791a8b0cb4a9f2af12725e778587746b1d42a5))))
(br 100
(k 8 17 0x1167142c3da16405121167b42ce27f10e4ad2f42ce2448baa12568591692a44256839128d50abc85a824682ce0e6f4a8959292580aa41544523542b104794f4958842cea2cd258222f0b988874c445cff3d8886d30485acc5388d47b0c85a2d4222c914c450e7b11448891fd2522697a6a6b1ec8b80a940e246b3512489130f6458fe952354e14e2630b45a5422cfe85a254a4c44794f0154af447858a3e12378b1234a5c9d2f5386f22e8922238982955988f0f6a751846a7b09444a0c9497c4d3145ab46195b8b91792856e2f312b695cf622504a7d36031b20261889ab51615a4f52f4dcfd7a52c9fcec9dc1c226ad4594953d0c6194e56aa58e095a4a8cc732d1f18e5653d998bdab34f8dcc62eff10b5b4508b156d6458b369245d8a50d07283274d62729)
(k 8 15 0x31ca3212950cb4598e2a462a2cc743946ad06f638c71cd292e99e4a4cf0fac754b344a4f243952227295994621d8e7512f858fe1170b579494c5018d917525139483fc0445a37177f89ac042cd4e928a7619294acaca534949d2f85c4c42c7519ca7498772528d0ee4786f60c2d161163fc2d662447723c478de3b91a8b61a549aa4e4d6164686f2349ac2c932ccee2ccad3fb34899358084fa5e7fa2d5a25f0b59a1d8ea511b3995e44ca346d664f4929642a8fa46d2449d46ad1264790e24a3ea4cfea5638af0a7339961fd6661b1d2ab108721647ac44bcb1858b193a9493c058ef9))))
(br 100
(br 86
(br 175
(k 8 12 0x12145c2d0911717127908af22e2f2522290a8284c0c5791684c4c459172be164bd178491715f0b4264a426268f07c9669b1661bdf2714fc495315e9f3094b94644489a3e979f2712268f91f7cadd0b45aaca492b28c8f838af928155174aacc46abcde0de8f24a23c7fa1a5c46a8c4aaae120f92bc92c264e3e65e7b2ad4e1eca71c49ea342367b0942ca0a1697cc47ca5e3344262295257174be172545b1c8992121250d16c71173f08b9fc5e6231c53a8c4fd1746a2e6615251917331471714645c0e3eff)
(br 165
(k 7 10 0x16d4fd4f25e8bbe49aa530911b4fcff1ff3da093d505354a6131314626685c5c4f62f2127b4110b609bd8f071f242d8e8d91b84866aa65225463be446e17494a5621524ab355920745a085488b9fd1649ca99fb1ca495e81d16432521229f0b9a889cd503a09414949ac265e4d49fc0c63a5e2ce9f0b9493549c15eb39390997c2e36116b708d45aa44bd5222eb36d27ea4ab2116c7a0d0dff31)
(br 160
(k 8 16 0x12547c93c4c8ba7e44d664aa0642d1345ca42174f4590392a3e89c6c4a87f2556642d1345b1c92857c9e2647a06485332428bc9d039488fa273529eada4b1723f038d8c57f88521c42cfe950fe5391e7b216928ff89a2d8e6f22e5e9522f93542c8b8574d91e6f4a93545d035392746d3f40e8a50c8b917579170b2870394851abd3f14345a543d916a7638c550dfe4fd274a51b31cff898af28d033fc5796651b1e0e1034d946ff8fdcc819354bd2789903929314951e4fd039492f25e85c248588d97a2c849173f63845a07437fa5c14f178d98e97a7e22cc77f8c53fc45cfe2646c639f34f4bc2dd173f9289fa5c62a2e3eab)
(k 8 12 0x44485ca485cc453d2f9496d88897aae3e4a50b4be635d2522bccf53e167c92140c45be63e31c818a94bca495a067f98e6f838ff1fe85d6485ca494d76633318e16f3390893a372b16f46e573d4862253c7fa9f3147cb2c860631df2a712e51a7e485168887f53d2f11eaf1173f6388596290c468a42cb131c85d2503948cd11f81a7f312c6372527e93a862c485a5485a4f5d21703948954feb251d3f445f220e9523663a077110b50e5681ca4f9469253e69b09))))
(br 98
(k 8 14 0x7cc45012032f20e41ee241e034b30253d2547e8a44a0f41292808af2a6627f84acbb75948ff46d2f1118dcac57c1c7f93f8dc069a6d1365195f52c8fc0c89be49b0a6d2e528dcad4e2451123c81bfc958a6c06971b52907404459272f256a311180be55e8d2121571b8888b20498a22ab266ff27284d2c4cdfe56d258dd062e445457ccf422d4e4d8791125d57838a9c89aa446abce624aaf40d02212774ac88a022253d4aebe10288c2e9e4f63e4065e52d3d27b1f24a80cbd132232b9fa2c409124ac89898a5204f2af55853a2697c049ec449ea2647c98cbd139a8ab4267e2262f4126a85a5e525174fe824be034b8d8a70854aa6cab4bdfebd)
(br 94
(br 146
(k 6 10 0x4b936334b2811366393d26e36a52141e4b30f240a9cfe0915598e8b46d098588127eab28285c6d369514f26caf5592731c81d2d134be8a26e3622caf4fc4ab1d1b80845a7eab3362271)
(k 8 12 0x57936ab26b1b13646a36ff2232b1ff0711ba0c4c4691b31caba0885d251329289cd51629485aae2e4448d53cc47f92645c4c6168b638c146d36262a4898c264e85c6d6652488a930b09133a3684a6d5608b9ac6c338ff4b9169b2228d1fc7cd24939361fc891a66a25c792251b3153a5422d565389b2ac66ccd1722697a9c37899a370b4596640cff1169b53a5662711274fc9fc252e23c9b22445d9a71579130ba669c49545889abc4c65ea70a7909fc8993f2bca797a833504495ea73d9572719a4b91e53aa58e14ea92dc9b1099fa2690d94539368d1524dcbdfe2828f4bc9b13644a2622f412044da1453a367ab714153a1227b418bc9e3701))
(br 102
(br 68
(k 5 9 0x1171ec38a2d0b26253603452171b0af0d695a17170fe85a2d8e42e36b3077469018d917485feb7)
(br 74
(k 7 14 0x28c8d9bc1e525858971cc79388c737833c2c267014c4ea7145849262712631114b25092c5cf93891163d0c63a230b262928df2732a7a4c5114d4a942c1c6128591656504848e68d9bd36ab14642cfe53d1112e3fd2e124a494c0c3fa16c726a859371b10b8198e4a494c9cc73f9ec5598e8d9c4de31c5050b88885c464a654f442e369b2224ae4a194c73f9ec3f936a308250cca4d9c516b3)
(k 8 15 0x1394248d96554cc45342ea7f4554c44b288b4fe229113f45ce242e722bca0a66a7a2c9ac2556506365056d4d65220f171fe1fe8d8bd7ca6d0692216989c44ad499c88da69312a50338ccc236722369b4129b09aa82366b0926b410fe2c51a52d35399e849cad2f27e84c9c97aa541116a0c2c8ba625654b55642a0a12ab14145e171b1032831785adb2992a8463832abd565192e3fc55be4974584baac8b41d662663e69e8399429aab8b9b51e0b2269d428b337c9c5362372549c5552527e46d3f2e8db4d548ab46e4e4dcbc819ec4d8772e8ab2bccb41508509f259c9c268ca92aa455a6d4a2371726693be422d46445524dadd1b01)))
(k 8 13 0x41cab3fc53a4288943250c7909071175f1a43fc4145b0d530115e14d90d2cafcad0763845c5dfe2bc3fb04525862ce768ba5f0115e2bc50b058e55be64e186a5cfcab2bd1b9a8953fd1b4dcf43fcab908ff46ca7588770a97fc466246c589fe7a4d458a141875583d348da6a1fe8dac4ff3d508939fe8d9fc90a6a2bd1b31d1715663a36c354d36026d27a12ec30fe4ba9d6230c97126618838b91b9e9248d9e5822367fa2c3394e45837b0526c7116618c7438c74c563033e5424c44a95f114491b0a38bbfe028d)))))
(br 86
(k 7 12 0x18a5bc5c5894346b1c49a2e4b87945af45bacc22e7e639172f4c72ce4e3144acfd358dc445e8954592e12a6f4bd8f0b1464b85ba1d1628c8b21d8eff24e49cc746e5e485fe2dc5b98a49a2e7f130de4f92226d2e5198e2f511314b7458b74bd2744e7e31e3725117222bd14eb707953b151611345b15463e49f2ce4e184a312562a268b9f846ae4bd2ce371f)
(br 94
(k 8 15 0x19a58c2c468f24fd2242d631110b58a14afa5e9fc4c379211e5171f27e2164e49d1b16eaf85c9442857a269111e855b9132362bd1b8fc451b3d1134893d4289125c8d90a166c29ec4c8bb351a23c26a26830b94b9dd53010d64051f409314688f14442a34819e842b1e2623420c77458e6853cb14578e68fa621a47909397c4d258582f9e58a25c791a4b12051a11b31d0a3d8810c4f2c525e8da4e9aa622bd1b88898c463e25d1e3da367a951164696e5989512a49cbe162373d888b0a4293d7c56e367ccbc84cfe2622f3d484628d22a522f98f913075114d62eaa42555e4ba36028911b4fe222550a2bd1b12a62cfe3e2bd3f46e4a4cc47a5f092bc2559a2bc9397cfc4a99a254cd9fc6e029b)
(br 102
(k 8 13 0x284c545d2113f62c4411b615258af913552566909215252a4e5490c72ce929ad85423e58b1311a2352a508c52e96223535b088d23621e7e46c5cc52864692262cd44fd5246a56233107511e4b8ba65548c50ca1948f2ce2ea918a958885088b0f21e516776283da2d2a4e48f32c5d1a0956291b2f08f994308ca8d256c3332c65986523437a56c3277cc04578a948562314a92542c6655498a22d2b3f486232526a7c8b3194915b911222f96288992f49e02f9226c71fe5ba222b6afc46628fc5d1b3d1664448d9887920440aa58a234a92cd420eab304aabe662be4ef98084ac864a9b)
(k 7 12 0x605494448888ba692f49d1b348792148b10b355c88b27c85848850c23ca2cc72544593e4298f5d9888bcc48b9f32f8f88b42484be48989a342bc8522d1f8b9136391731d0215f47e668dc5e2244d097ccf42162e4d9334fca34466a4464e42c9ac46622233f116a31e63e4451f9e93f31e271d))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part34 : ClosedState 218 (0x12001840000000000000000000000000, 0x2000000000000000000040445ffe000000000000000000000000000) :=
(br 100
(br 128
(k 7 13 0x3ec81a9f171ef130af99823cab26cca3eaa48ba949593c44558a55355e4ed4d216ba8bc84156578af5bc8c5156f179990716e599571713352d864e29691ccca6c5e433d116268fa4491a4e854c468a23e85a4e0e31f42d16ab4a899c454b2d)
(k 8 13 0x3ed0320f2d12716184a056624f095585292a7dc84a0c4c4a921528b32dd0b1744cf496a4e2a52742e664ad1329e99c2d1644d0b49df628a9ecfd278b90b4d49ba6a718488b244712957a24e42d097baad664b50342d412268b12da98712545196657d049ed7d23a290b9bc5c1d447a955efb44cc488913426ea42513aa921137114a917242889fc45a6d4a41c83a135526e556421e46911e5597d3c953318897d22f371571138a5421c8f2ae2e2430b1313cc4516a59689d31c45a670b09b9b485152951c5164ad3d99c44a1a4f130af9393f18e57c9e2631d3f2573388bec2269bc84b22be9bd0e6226f2b137499855b6873138c266aad))
(br 125
(br 154
(k 7 10 0x31c658e29733c9798eaf0ad638d19f9414c40e28d63b464e2b642ab056d845594b315793149e430b18e4bcc75789e9a248d5b3f558a92ac55ab54118f379089898a504adb0abc52b1c4984aabec6ab93c4c4cd214b55a4b44de5aad6898b11)
(k 8 14 0x1534dc9f93f9ba0f2326e51d2f89c245284fe4755295625793f27e95405374dc84568c72ad6221290aac57af52a4fd5f51d2f0a3638c75595f1741d4b2727e23495a955e2644bd5657c4c9bc4612c514f27b3f2bc5ec1e4642c51956c714a41d2aaf046ce55e4bc6395f171395854f57c2d57019385e994a9a0e4be175515657cf41fc8f4fd4a57c06434528a9b8bd2ae9e2b59e2a4b126ead15215d16ab9f9462a4bd294d115252ab58e48d2b15a26e033f5784b92316d98c455157d1468a421315494aaf91b1e0e554af0975897a2cb1148d562b4ab63d0e12116c733c4e93163abc516ab2f85851956c713f2aeb649abc2f4ab2be8b510ad4ad5f0b8b845d0b55a6e95137858951a255d262ea513d4c55e83a1680d164f2d))
(br 85
(br 128
(k 7 12 0x4f51d47c8f8c547e66f718e1e5a231e1629f450f24eb463a9ec9c8fa668bc8427e9b5291a4a9a28b94f4f4888e29ba7e639944293638af4274e25ea4ed18ec8c1ee579bcd18889c895b09a3274be2656d2753cd18b88bccc42c9e7b4124e4be168f8a92351d0ea46d546397aa50de4794695998a50e31114b1f26e8fc2d1623e49c8d88a9488a1693a55a32d)
(br 150
(k 7 12 0x4851122f4924248ce29396e9aa22859278bab44aaca9aaea4cd3f49e228ba16d115a53e469589912ad12a6f7938b72b42bd529508f31caf49c9e2e55495a428ba4e4cd559ba56124dc99c5c9baff27222688f74aa7c93a2eaf85cc44fca9a929eabe2f1f)
(br 160
(k 7 12 0xaf263270c57bc4cbaaa2315ef1109f2748d4c92744d0a4dc4ae268d8886120493c4c40d65114a91156c244c888a6d2b2111a3dc8b59849e5649e631129693a57130821dc852888b2ea9550cc244c85a4c258a4244b8e645a644c944915682353f93c44979619fa3f1368cd42364e24e934d5118584cc9e2649e2e24f2912798c5c144734c953112571362893cc4af93393c449fc4da345)
(k 8 12 0x267270d16289534454666c59e9273466b1f18a2a3339ea6b2b09524ead23dee4f4639ee48516adae89347da31315f53e4e4ce222b54f1a3279ac2c93aaa4458a5563a2233d26c486aa46a54d12aaad0711cda288cae6b0911e5691d959519e888a3ac5849454f643172663dcada9f33a285b92a47caf4fd8b339e94f47d3f49da22569512e63ab49fb46262aaad48456b44389554a9a256cc51d848c52a33148457c9c9095b344af99d162f23))))
(k 8 14 0x10349c99a131d21281cd48ba9e4b53e4ae7f450fa1e50962ca483a1280902389124da748b99625aa580aa42951f4d851d14fab114526439a6d6e1f4954f84dd153abd12a4c53d88895a562e8989ec451740881314714053a45c7d13222ea2c9d3540a5652af109152cb14a7b448fa68b1c58a623288b26ccb5292a294956884ae429884999ead32d54954d61247d370cb52b1c4a94a13327a284cc9e6e2f4994dccb196a524e9f63cc61609593cac17b3316259b46623467b451a24cc47ab4d198cdc52a7a14b0768b1e220fa5eb1c8f2745e99423d5e59a5442d8e2f4ba68a9602196ad28a27e5263ccc4be4ed127a18ead4c92768c4c898d19ea6213f68c7499aa33d9b93d4b5330f6d163c44528b39b8d14cc52b2d8f01196949378e8c72ccaf9ac264697))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part35 : ClosedState 218 (0x12001804000000000000000000000000, 0x2000000000000000000040445ffe040000000000000000000000000) :=
(br 142
(br 145
(k 7 12 0x92cfcd32bc9ea729fbdd270af9795152dee4454950e4f0144c999a288a7f0915e20c87a79273dd3b2d8af0d183a34f644c876589fc9468c249fa5e939ef0144d56c70a78193f53e2228c68d2c9fa9f039587926ca925ea32bc4f6b665a360e2bea727eab89d142a67e4fda62a498ce5ee9389f9494fdef2715968a9f338092b23e9faae264fd331a35d49e1337)
(br 105
(k 8 15 0x20649a94478de53d338b88d4de12ab26628612af0de3e902468fe4e98245d0349d4e102851029d55895c9d0709d5294f0305d50c24f33d27aa5a0e8724e1573f2bc46a7e022973713e99cae2e4f4d127c5583ea353e57cae12296496572783a8caf89f4fd374d85466aa9a784fd37372a69fd3c9fa9f2593931495374f49faa692c9e2249ca18494f49d3f142a298f2518e9fcc6060a55554f4514227d8309958a926292a944daf440b0c4da97274ae0ef72969988f26ca32b6152cba7a4aa52f52783855b444295e2155611aab49a844d5429920ec12f6132f)
(k 8 14 0x9cb453129651c0427b2b5188d21d171114b4e66224a6189f4ca154502350aadc0ccc2251a22cc753eda98ce44cd1227d36a98894527eaea6a4cebf4f0999fa6e02f709b27dee1954611f23ea69f8a922442ab53ef788c9c938ad5182a9e43ca764a2b3271472b88c2499899938195ef3313e51c9d3652c9fce48916f9ca973d132ad27f2b8988b28d4b4f52b8b8d126c54e7a68a9c1fd273c8c0ccd574fd2f5189f7bcae12a1)))
(br 154
(br 132
(k 8 14 0xa1cc5ee89a845584fd5664dbc5793f55d2e264dcab31c3dd1388937609b64e49d7524f139484a4aba5c8c389332744455836aad1268c4c9494125f5193a96fbbe8d149d290c74a6eb310ab68c4eba8d27ea58abcac9b93a4a223254a495c9c94b0494abda649d5144494abdf62a298a6485444889b55628498a228d64cf4919923ec8515731262c7166820ee4aa14288ba98c954214faec8c48e269894b44df75138892aada22572360a742bc6d22cba21d6e0ea389fc8b4c9270f4852869498f23468988e25093af711246b1c7b8f72749e42a2c49a8cac89350e6228da32314642916216222748510aa350d05565542670227e96174a39388728d0aa118e9387311b2755b45117d81e93a22ca3428f736a84aaaa2710e249cda42c4592ad)
(br 137
(k 7 14 0x63c2d2b27e578408e6d115f2b132894e89d56a7a23e9d16fcda22638cf3f9baac9f95e3d8c74fcaf55c8c5465e4dcc3126ab31e7e2b55efb0fb275124e4af959259e8af28d5ac914a9e8a356a564f44c88b53ab52b11a9594b49e7b415592b5148fa9cc72bc4ad5e8fa7eab9188d30ca0caca0a233d2b592f7)
(k 8 13 0x1a6b24feda98a74286ba4291a4e95d234a0a76662c2f793b246491a4c6fb23136688f71617b946ab13f3b93cdc27aa7658654d92a51852bdc7ba7b3153c4ed664627411a812754ef713114228d64a54ea8d93031924bca693b4f0a54eb45a6296fb94a562a44a438b45564fa74c114d494fba5abc57992264d129e68c95a60ab52abc57b4df72f9388d32606514bfac341296a9868d2d3f370af2ad49a08a6aaca0ad6a6a7e6f2b13a56856d2c164a250d05560da4ea569f30c5093aab13aa569c95ef0b0fb578fb12b93aea8d5186d5a55530c9c8a2ab14e54912c90ab988ab8fa35ee3ec4c50a1b64e24ea74cd92f7568c923ea0ccc92c0e7b11)))
(br 158
(br 129
(k 6 9 0x2b2b6b2cb6ab31717d2dc5bd4d5992c243e98247da2a29458892931cf71179491f68a7662126c71ee4ed6427d8f3150c8c9292b496221947927d7a4ac9bc9495a4b1113e45c5d4ed3)
(br 132
(k 8 14 0x14b1965bd3f959534a6971304c9ee99b2d4e4fd4b95c9410a3fa7e572706d2894b49c8a24d1a4952768927a8897abe2bedf3352cbe93795c9c9795f13a0aac68a829b8ab429314a537ae8bd2bcaba596b52c256d6ab2925388d2144555cacb5cde4e2544984993f2b2bcbaa192b4c31cab418a39b92a254a7cdc9b98f593c8952fa9d9794352c53d3f419859b92b6b1064de977d948a329c9fca451b1e8e4fc51a4e57cbc9795f29898ad0a32bce729132c727449cde49aae4afb10a156858b8ab4de4e1742ea164a18453a6e4ac9c2e8c325b093352c20c955095a2850b271eea5a4f13a0aa22a74b10b17095286c32798b242adee699174ad3e16f3727e7e0955588f2ae6612aab579a72b13215656a149564c96df11)
(k 8 13 0x48c516472907f2bd9249c931a654e7231e4e1b49db0d654216f9593e34d1e63c9e832529ea68b6a8541306ba3468a12ac92baa1a56a5a84a5b44b6d064a48caf817ebe4fb4d4f6b1a6a2cae62286ab15f2b32c4a9969384aa850ac915934cc9aed04afab665a3e196adaad5e63c8e671718e68a824fc5799345156c7988fb15eab246a0a9717948638c755c8c61a82c9156a0c95ef131a66489fc8d31558c928325b789b94548e7eab0ab27e7efb131558ab28e8ac916347cc9528c945e8b6f998af96d565634fcc99bc7c2ad3231da3232562c71f9b91715b57e8aaf26f1f9192b7d852aad453ed2328b3764cce7311)))
(br 100
(k 8 13 0xaf1174eaac55ab455a944991e528852029d5583fc5d115385594e9d50a54b187913d5615677579a61a68f1414ee169b24e0e24cd38bcbc8390745d3a11e55c5d1156a8ca59119589d2ad5b1329aae8a35ee5e4043e97b61297312465092398a7495a060e294af15ead17a950ab4e95a4057a69cbe165d62333045aad5a2bc7f22c852754226c9512a28a7497a4649e6ea1ab6622f489ab6230914a22291a9ca120453a752a13748e0250a754703)
(br 80
(k 8 13 0x1314dd0924ea51262aca53ed379387530cb784a06791072e90229c8161923205560ab69c2d0752bdc7ba0f13137266a5d65093ed0e424fb379594093748c9990e3c8817bc2c9cc5c95c4c428919ec8b095588744ca35ba745b95e978d311ec327caf4aa0e3ec699f72f15e3fd2c98d762e4ac699f6871a657d2c2ada72f41d1f9989f1e4b7126a381d343de4e81a2e4bd2725e9324e51d6493c2d17958c72ac9d2573308b21d3e31d33097d82adee819ed2b9185d28c4c9e682ad)
(br 125
(k 6 11 0x12f1415953a7909d2ae832b2b45792b4a856abcd397c2c3c89d146c70f281a0c1c55c4c438f21e481838af1e49b808acab54d88ccc3c8ad4c82e9e53a226bd2669fab62309)
(br 105
(k 8 14 0x29c770e25122e808f7889b4888da7d15e9509f4a552c31268b8f78892745d2aab212889235051154a6449936578d14ce168b8ab2661242d414450131c428fa84a16991114789f63aa485a12ab7b8af3c90923c47abc428f28583d4c612ab4aaf463a525e8bd68830bdcbd0f736b461641c63b4606514a298f03888bd446d226c45956bd3ca945594e57855d34d23e94a2063cd6428e9612657c1cd185a2f311ee41d4691c04a20f301b4823c9321ca2a92bc5792a97835906a92adee9cc2ca5ac22ada251d5995c5e829d)
(k 8 14 0x1273dc274a793ebd2b5169585ea567931e4e204a795b317bc2c7b842bde8a17a56bde7e28c58e9e56bde4f1145c5693a25ebd126ad988399e4a30f29d255a22b2f728c4aaf6230929e9f8ad8889ca962f55d9fc05ee3dd3f52ca18af4fec228da35d84c8c3c95e518204d279256168f8d18989b4ac8144c9fc05ee27e89a1434a74951268b92b899e49fa26858a2a14a988bdd7a21489a74a323e31e168b9e55b41))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part36 : ClosedState 218 (0x12001800000000000000000000000000, 0x2000000000000000000040445ffe044000000000000000000000000) :=
(br 94
(br 142
(k 8 14 0x2ab314f5012422de7a11aad2433d3462e80ccc92c245691a548a992885112a923602f703c8ad7bc962211ef723603270a5a488b22297295a214b179891111e9392688aac4793a2a556a518e52cbc529572180cb48890341d1368855c44d19293f2125b0a73f9ec56a628d20256aad8e0a2c950955bdc80a573f2025b9522a4c7ad88d25d373327f431ee46c9e6f2312640d36126790fe4d994fa137375149b9f45552356e7e57d3f99a764fe6ef74f622297034e662207551572f11e9ea6e49c754f9564e9e49289726e6e1ec9327c9b4e88d24d56b168842aac4dd3631c9347824d373731d3e4944cd0a9f1bc379268f55bdc4dc99aac8602d3)
(br 150
(br 128
(k 7 12 0xaf2dcc929652a5c7b8979787b3de46c7053e4b279b98e1124da955604550523251569c85591e9b4ba967a27e7baad372a7274ac444f95654cb2cde4e2ad37192c724b2797c2c4b9922553f2db552a6a555a6e09b4ba95372da688f72a53952aae5f1f18e14aab31e5e12ea54dca6a7e52aae3e0a925d31a692525e5e91b1e0f21)
(br 131
(k 7 11 0x2bc1dc4f4855ed325e2dc4ca5eaf69c9c484b1136589c64aa91a2a48a914ad192845abc42d86b14aa5c908b14842cb052a2656d1c449e9a38a56624c41652eb1162908a2c85f671928d3041a94956991a9768a7422f3949d4a1532114b3d988fb23452c9c9722d5a27ca9216b114b6992e23c9f25c832c553211215796213e47ac49fc85f6649c442d6f939920d67f29697c2d2e45ab64ac7)
(br 132
(k 8 14 0xa9cdcf74f4859a71732425e7b1148c688d352c88a5d1e98dd49394d305a298d9495a2e4cc8956622132b130692182d329697c8cb69a7116889bc2c246954ca9b4b98d149f91e919223e83aa5cab56847a569248c55832a552e9b25e5268f0b25e26c9f9b92ad3c895d5e44bbdc91a5611ed39b92e93d64a6956266972ac911e6b209932a6cb79eab426d2e578977b9695367e2ad5993a56221477ba6e9fa7a0c94bcfd36950f752d47536162bc58a5cc92ad365bab64229e2dca6adb372ad5b4b16d56c86622dc5ba2c54d595254b2ae4e274954da5c11e9f12aab48b4da325)
(br 136
(k 8 14 0x1371535914e528a556899d0d2b3d2868596d4b9a6d10a7cde7e29425d2b7568869aad3f14a9fa67379ecac5b936859ee2b495485924fc85abcc77d8f71223eac5a63ed3f34c53e7e7baac7b9a685b1eba0b1479439b858a3cab48e7e23c99aacaccddee9b2427b9a2d328a63a6e15b377bc2d2e1627d11e23d45908ab7b9c55250d372baafb4c4fd5a4fe9ebca16ab26e4eefea792ba3af35993c944a8a934d275549fa6e93a56b2295451539ca567b31)
(k 8 13 0x14118ea0ab4d11a6638974789b4ad5eb114d5ad3e6793968cdca48c315ad12647d932a529b459887d95b3130b4126ed192c9c6889f257410a547b4456a82972ae4af716950455b464b2f0ab97c7c7d87d0ab5695315356d7676a50c797a3f6d1ee95d164a49492d14c747e63210a5c2c55b4c95c9d2a29493ab4a089d2ada65064e959e87da569ccf449d4aad1534dda62cb534de7e54ca2cf64e959888f1e45499255ab4859a69524f3109eb1e4e5490b11ea95583e92aaf12a9f2ac55cfda6b126e6389342df631d562bea2abad39ec864a514a4d2ca2cf4aca7b251fc122388aa95055a290b24e6e734f96e2541ed2a9155b4da317)))))
(br 85
(k 8 16 0x1c5272472f24e9f88b9bc84a095293bdc5b9a63c8a934d6215e9b4a827eb33334ca2cfc296669fc7e4214a9723e852456d1459fabe4fe46d312238aa5ee48457e8a9fbdc0be732dcf269879585459085692a99d344fcb33894f99d15ef371454de42c92427bd064f1109157e9e27d4f4a962344a53265e13ed313e57d2c9b926b11f6688fb5287964cbe4e2c672324a2bed4b5044a93a254ad6494b2f272a0c7e42244af23c5155f9ba8311295ef0b27e6988f1a679388d34a8d39e8b731d5a53c3795b2f27c3ece256b1c3ed2b3892aaf052885379ad0b082528be932bd2ad393c5c8f8a92de7e1c48f9e44aabe4e7bc4c1ee63cbc8f9b823def37888a7ab592324b124464a5448d3ad14d89f24c9112125e93b44de1e52625e9bb46464dc8f4c49164a55a62b56f09)
(br 125
(k 8 14 0x97c2c549364449b4bcfc4e84994a8f275524fd36af25e1e4c91c52b15257d5b97c1c499522a62280cfd1e1c5014e89ec466ed313f4ed372b5075495b69852ab50785b1caea8a27c972bd362c5522a49eabcb118e4f66e9f69856d2cb1163471472768b2f8584ba7caf31c27e9f4595e4e98ea906b4b95e588954ea6c163479f84e9bd5e5165ed383ccc2553e5689ba6690ab49f6395e27cad254a1a5c4bcfc4aabd361e4af09f63ac423d5e58a55a7090af5686d4c8ad27e485927d50552192af388713c962245011c432936528349947938d853a4ac53d1c90cf4979362952f2432b26d3e57d4b1372f2555f0b13a9f95f1312ebd97b12a9d578af4fc1e8a2b5614c459d62a5c2e6e2a49927c64a442a5932113f2be2690a7b4113d566430106d1bd524f86d515324e8fa2c521839c451e128589138ab58f27)
(br 145
(k 7 10 0x12f29f034cca184f9375f4bda6f70d12c536549922bc514e29b45da69d13bb1a1225e664ae7e2765690a9b7b8a52123ea7c84a769727e27e129b69888a12f72133fa1cdc84889a0d524bcaf25d17425a6c7)
(br 100
(k 8 15 0x1372120aa49115e4bc9353936711363f8e2950a95155e136855167e41d01255a6255214bcb4c441c47d244854d93126d2e1f55f07998854bc57c4c951e45496190a034b091a2d0426da66f0793da9e4e29698a227521495246128f07312b614ac428f2ad9096113f45c7e02161a2c853d8885bd2c56cfcd38b8598f256d2d2f8589125449e4242ab61337045905013e8a557871031c2c83478834b9f55249ca95387d0fe8f21471266848fe38a2d5ac70b713693cbc34a7e2a54a26c9b21256029d)
(br 78
(k 7 11 0x16e9792a24d63312ba98a1690a026925e85a2ea51365f4e268944528710d193c5eb23445349ca7a4f0745c85a97039884a9c64279202688d13c89513657ac6a625caf24c9b9789151448a4cb729616122954042953ed18bda47b92b09320e4e9cc2da21072ea452b41)
(k 8 14 0x1092be51d4388c9c578af9384992aaf12a9fa78af54d6912b4195c2c2a56e1624ad3d2b5bc4aa433d4f89907a388f29557c5c9e96926e1285cbc4b89f2c4a224c9ea229f25cf225c85a7d0612685a7d2a4244fc4536345112a44467e97a5c424a53fa5e9b0feb732cdc3c897a2242d113aa44791017b88b444889270b2227d262889c4f2854f83d24479578459c47ba14858934d8933de023de226512f428ca7d5490710a97c2caa9f42a483215293d0b63d90a48c241f5270b2421e922a50794ca12af4aa3c38871429224192f0c62d8de8f3e897a134f0fb3d4f823cfa4c8e3210fa79578af26429a7c194794dc83d552642d3e7d588a90c445926611e54ac7))))))))
(br 142
(br 86
(k 7 11 0x992deb2c84d11525ba5632e43172be5b860bdca39a94b4cc5993727136599356587f5bcae4b0918250d8e5b8a39a88ba9535939175493719e658e647cacb796faf8f79a91e4ec2406b52d258e31d97074bcb425d661627f21ca913f3fa5c8d6592529c68a6253a34f627b334852744c4fd3392c266f2326e89a4e25a8ba268d6387ba147b8f79688d898751ee969c6129765889a2d6eab)
(k 8 12 0x7b9164db0cb7116c10fe5b9354adef1316e99c5c30c4eb048311e63c45a22748f2bcc129665b1e024048096e22d868f14349e0e25d2780b1d432d0c125da232c93b066e202c14e83eb2ca70fa44c931eca768a342d87f49d6614e8d65a858f2309ccb662899234cd2d0a746cf6221125b91aaf12d3b912224cac7136c38083bbdc519ee6526cb711e63c9e4a30cc722caf508a32268d26c4dd12468778f916b768aac14d073c90351454ce4ca4e4794e8aaa3e2226e4dcb196cac92c9c304a795a4b172b65196230cb14e8c34794b41847cae4f07182438a718e4ea35630368863957392152515e93a5b2b0fe4091e16ccb63c0c22d8e16e7f408c347c1d42d3))
(br 100
(br 129
(k 6 10 0x10911f90d74294849bd361bcb742516425475f23eafa7e8488baeccca7884a5ca322ebe732ea22ca3509091f5621e6429d10e1ed2e53946c7)
(br 132
(k 7 13 0x156711569b9670b242a3085458ab41d2f3f25e9f94629c4865a4293b2b50d3542d2f3312e3c94629c9b28cca28d2a428971fc3f92e9325a49a8cb39b8951462ea853a1dc9728d57270f25085d4eabc4587f4789e2ac4bcf70b4b855a5c4d4fb3da3e4ec7)
(k 8 12 0xa90b32ae1683a5c5483dd2ca94eabc8b9139a88f11e7316250a14a0a0e97a5e1628d52c708b5b850a95314287d4b81f5436d08a45cc5533f1463f8a35598e42c5192eab0fec71365592a8f3c9370fb444f6c71f6ab9f8c71465b9535f0f24a8ab58c2c254e6499471713d566422868226cfb98c1d3a1f47d9d4c707d56463cc4a21f6a31f5429d57c9c5787d07550c849b98f3154a4e242a924ec78393713aaf0b19883992e7b9088f1e52fa0b1ca9a6ea58792568327858c74fc63cf6232d14ab489b49c589f691cc6ba4f65a3ec5895990a629d31e0e0f26385ba3d3753d2f459949bcae1733)))
(br 125
(k 8 13 0x1ec99a8c850f66f0faa907b85a4e79284898a5a3e8e485339a8e21b46f27d2e425210ff3f26b4b49cf699039873a5a3c8ba7e1627c96a3c53a1658e1347939134244b51f5908498d1f4751ac41e4f62866a45e1642e660b14849ba7d2f0b96841d2eb124448a8e4ea509d4264e4d50b25b171329ac9d3e49e7eab0839fc4590b3ca7c9096242d174fcb4b79624fa0f096384fd7c85cbe6604b90a9f3f89f54b1e7e18ea92670b0a963a7ca55789f25d2f55b2c84a1650ccb9f911216cb999334fd5ecf)
(br 85
(k 6 12 0x88a268fc9c9192344d119a93f5052d122a08853594f1725e9ea6f0944e4e3dc52a4f2f14188a7e16c725e9b8a793f37999377b88523e9f92f3de161d53f84a5d36cb22644d16b7)
(k 8 14 0xa35043f93ecb16e484992c4a507f5b9cd971f1322a74b81865d4ccf9981cd3ab107f59bde4f0b04cacc930ba49a8d9e1fc735b8819945b8f73f9cd9623c8b196b12458f0913f22d96518cb90c5c1fd3a1fd6e1fcaf28c5b95e51d4c9383face1737678a91cd962427bc2d270fe518a339ac4549169f09193a958f2d16e0ff032bd963dd03424a1952cb28d8f231329489b4e90924f0b04f94a6b5bca983a1221c83c84a0cbc9783aa3d2f3dac4a1921478de485162852197a949ba4e9f85cb42d9433dc8d8e122a9216a5283290fe42e5a73039a1c7b1d49f3f92f4fc9f54b1d9642ccb1964ac95a6c9bc2ccb8492b0ea8f1cc9f8e6cb88cb59e97))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part37 : ClosedState 218 (0x102001840000000000000000000000000, 0x2000000000000000000040455ffe000000000000000000000000000) :=
(br 142
(br 150
(k 7 12 0xa9112246bd4853a12e715481a5522257b7532d5450459aacea4853a46d145e98e2bcc70c244af52199846d3446c45a2a509f4fc7b5593a1a41ec8b55c454a1a2a56391154b142cd4aa103daada2598a92367f956bd2cf1214144af468976ea3441c57a1e4a568994558e254b1622b5)
(br 145
(k 8 13 0x14918f033145798e818bd0ab5e9c4c2146a92deea27a4dc845e95281a4261529032069b62ccc5c9422344dade062ad66639755e98b0926e62aaa33c4dabc9f156ff237375e91b5984dc6cab2a44091226ce2bda489e96eff2e44dc6c4097a711764249d4f19f3f0c51ed3e51ae606b51464d91b49d3f6291b5989b13f47d1aa316aa95b84dc6d7a11aa32e8bd2dca92e48d59446a948d96740c8da8d1ac5a68b513326e6f3f1599fb031b88b44314b7819034cc7bcfd8e13db3ccca7936afa873f9b881d3d3704fb454f33ea2a0cfe3725)
(k 8 17 0x54bdc47cb946a2cc710ba793731084a34a911ad15c936970ff45885a2d7a49cb72351e18e8b99445a4e8db458a46cf74da945489b116d152842a6c45adc7b9c57ab305ecc44da23273d88d0ea92aa41d5529b0755493693b452e236b713a42a6c3aaa5674127a599364298a1ec4d90ab3558812a462cdd1a31cb352a84859091ff3f4eca4a8b2712e4f9570b1728d0ff83b150a19442e67752e90740ca92ccbd116205465784091ad14b966ab388972cc68ab27b0b3acaac40e162ad6642da220552a5216548a938af64a22c0ae8d45aac55a6c9e8bd484ca42c751fda257d2713346d6e93cf499a3693b451e508ab4da949f97a9e85491aab22d27688a527eab4da5c68916525524d94a22c9b5ea2444d7a90b3c85a36939121ee8daad369eace6e344bd21c5e92768a5c2f50a891a24d89b5597ab30ca468895eb3e82b5)))
(br 162
(br 100
(k 7 12 0x1dc9b137271464dc6c9791aa5136971ee44d1f45902495375063657692b31274a8fb549472a6360b354d06261fc99d7616c70c78893709b5989b5299ea7c2e4a49d2524a4964f3f18f4f8d8225464dadc92844a54a9a0ace3f0312a23442d5651a554a216b72bd1224f3d59c5c4a85d4495d3eeca16a54bed5db08fb45e9a254a50f697d364b21)
(k 8 15 0x33d1f5345b9564e6268db45030fb53c8998c5c4fd2549d0b4b8d126d665b91b49d0367844d2a62952c70f649e9f17085495025a9524a92746d36b32661522d502b393b45561a285936b3236cf09f6384dd049f5984facda28baae6e2349f13f0716acf2cc2ad2a166ab54b1ca1a368392ed19682be1662952c7236d12631733df711046e22d10d162c5d1a8591b3448fcfd7124b2115625c8d9f8164511847b55a35a3119682758e12a615192f42d171bd1654b1420c9522517859174869a45e22af7d8d11a28f1947912f42cca810b76887b47902890ca235a2235523ec6540c456aa5))
(br 146
(br 82
(k 8 15 0x46d234b463a0e91a5c1a483549272bcc78591b4dbec429164187b328a947ad44d92a63893b1c51d8f218588321c9b28e67c9c57c2e3631e06c91ee4fd1740d1b9191f4bc97068adc9b3155683cfc4e98e0f66955c865a46d17485f60f69526626f518da05215083d8f24aa6c22c6f4790623c6f4aaa5934d21646e4626f1f42c83c9ca59f71ba98a1d2cfb16e85c6e2e31c2cc9b5eb244786528502b5818fb2365792f40ad4328c228c3fa3cab2ccd24ab248d8ab26f1b4da0ea190d647b9278590b5a93718f3318f0364855cfc63c0d33918a9cfdf6324973ed370f6ab24e4fb1c8588f31cab93d4e5b11)
(br 100
(k 8 12 0x45a6c91aac46d9e4791b598b30e69b23d5611eab4ba141fd0b639562048b5b87b2dc25d0a1ecca9b5ea7425e4e53c978589fa5d36519270b64b94655a369b10b63c1d66950de2ea6e4f5076389b8d9231ecb342c9b5588ba4231eca65237411667b57a848b8ab5989b2cc5992e7d908b31ec852ac2ad0a975e8ab40c93a172127e81a360f6ab38af52a28c59a549ea5c8da7e8ba074140ad493a4213657cfca6c863646e0623c348fa4a9dc3e845389029b4b9752bc409567710e5584540a6d6613f4eea6978954dd360ea9)
(k 8 14 0x1524dd344d922a689baccc42dd0b45acc2373f4d96e54c8c4da16548692a420e7e4793629f1b68a444da1695a6cb48d88fa7e47c6d2713aaf5b891c6caf0e7534d9534121642e8224483936a90ba9d24e5a4fc9fa6ca0a0ea991a5c33c49abe1623c8b24c67a4741549272375314148e373f4dbec978fe2ad1e3453e4b86f1ec39a7c9723cfa0715992e3948d2a33c975487d2469b15e8da5448d367112a4ba06b221442a6c4d99e9fa469507f42d2a4ba044092e4daa682b51311e551a9a7e7b86397aa8d4d3f938ab17ab333c5ea7d0b5a82cc3dcfe4e5d27e204a95464ebd15e59a622a4d12f44bcdcb39f9277baae821569dcfc4fa6f030ab16abd4fcce464fcbd7d8b5254bd0a91c57a48d4f4c4b1a872755cfc939f65ecdc216bd9984aaacbd93d4c5595213e55a44955eb1e5b11)))
(br 150
(br 136
(k 8 14 0x51916ab13e55af431556c715621693a54c529452b458e49c93aac52b1c9f5e9ec388fb263335482ad52a56889f0ff7d9a2a55e83eaa4d15aa5c638ab4facc5489dc1d2744c3dd4d062343d91abd3452e2a4af2f5f653d3129f232b6346be3ecd1a9a8313286a79a32755868c4c345572718afb9b855cccfb2d47db3c9709f459970712e15238a2d6a7d89f55af5fe14ac50f65494ad115262822d56c515e478fe43aa54a5ebed8f3f18e1521be4e858ea2168b64aac27d8eaf13693a16578d123d3ebd18eb34a8b727c8d0ca38af493b44afa4e4fc9f918751c52e49d66ab16e558cb8389727cab5ebfd6b5d)
(br 82
(k 7 12 0x2a57507b328a268ce44487b308d21a46122468a468ddd4bb7116a08d5adc5652eb247f85b98b4f3ec9793e4696e62d24a7a92d18da162ad3315659d2455cfc24556d18f850d5451a54fb0c72acd24ab46434d)
(k 8 14 0x2d51f0b71ed8a1e45111e895ab44112a92e8ab152fb388ab2748918491aa4919122a4b73fcfa68dd455899c8df6689c463936559529cd94a492e55a62a790b7d8fb25c7fa473f15321b29d6aa1572718e55830aad1b2318e4dcc2933fc1bd567b11b468ab93a3c48df653468c8c7b55966714a8712dc448e2ff0a99c907388e446c97448ba2ace2511fe9187fa5491a36c22e8919671b42ce37111a48d2a1f48da3c3aa6d5254c9192ab32268da3d13415aaf49fa468d9522a69284a4223438aa6ca49d0b4844d8e2bd1363789b1c5162ae12b308f1c4de2cd16a94a8398a244a5c48e369b0e2ab12e42d3683aa44d89b13693d2636b307d2ec856ac9)))
(br 136
(k 6 8 0x13f345311722e56b032822de6e2955f2069f95e9b20628e7e57ade4733172528b554d030a57ddb536166ab17ac91364f99eb516a45cd191a956f1b)
(br 82
(k 7 11 0x5ac6c68c9d331f65ac843ec2d5a2b78dd64288ab23c895a81371b2c912b5b891346c3fb1cb34843f91b176483ee4e99c5c7d933344fb4d8b55bc6eb28522e2256a1f63ed534d96f1b15f9b9f717acce4246b740e2e1927da6c34646b78d93345cfb2667da8434b26434d)
(k 8 15 0x5053310a50612166855baac12e3da54918e64ba1536fb07b48c8da469b25d0a0b78d91b4da143f89b42a54c20fe9709b9be36908af1bd3791a6c91add1220c41abc972ac7f2dd02b52465aaca3449bc5c44ad6722467baac970fb8da469b19491b448ba12b92460cf479371b5adc50a33c93c4c5a90367c6c27e3681c8c48e068b8b925da285a08b71a22de0723156509731715e40e468da569a8d093c4c24c6d7a9084d8feb323646c8f25d56bd1371368948e3693884d36424fc44c6e2e59833c8f4dc6ecab717a8d428a3117598b3939fc46d662cc971bd569b2352a13f93c4c5796e55937231234dc6c93a4628c9b8dacc3f96e46c5c1ec4508b5ba4f6542c856ac9)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part38 : ClosedState 218 (0x102001804000000000000000000000000, 0x2000000000000000000040455ffe040000000000000000000000000) :=
(br 150
(br 94
(k 7 10 0x13f3fd2309f3b92346da27b0c947932a541c9187b18f2310747916a969845a952313a45abd924249f9ec4ac8c1bd3f1ed1647a9556f708b328a9152498a918516a524622d4a955593f41c3995f234694d48c52d24156f71568b52d4c4595e83a473f64cbc24c8d22d5618e8b7d845aada24e6323260f13)
(br 99
(k 7 11 0x284a9304369224a8a955c442863a8891347511236889f72312b315383c9354e9271063b8be9d8ec8c7ba26a49114acc55628d52991253a8f22a479438a73452a0a3329ec549d4794c869265162a485d2c439564d54626b3f45c4df612a3ca4cab0da329333949d42a5)
(k 8 14 0x127515ef1f16a4ec7493c454d08ea7f2742d19a58af28d392334b4fd2797b0429e53ebaff8489914fa5bfca7927979ee9d8ec8c4769628d1e20cfb4ea944743aa3ad34c889bfd920eaab16ac93684dd466523a7d9329288899516ab07d4948b34a5ec9528fb1262646728d064394d45aac2655644d237dbfc535164ca3c7d9321ee9932a7415711156c3222fb529b66aa9109244f62dd8216e911a45596f4d12339a088dc8c97d343088b9796ec10ab4be9a609a4a98e8950ab9f8b57ba362214e8ea748e94e0cabaa8d82d33ec22e268ea2253d5f4fd2f44e46ab4c91b07b27dee8f0c128a748d8a34781ac9f26d82514ea348d9864ebec27434a0c870b2348c27b5189d2729fcbc3691d34a7f4b27f1345aad4ad1)))
(br 142
(br 129
(k 6 9 0x246a714ea514a98b0c29d864f97a304a5c1d6a09d52c9c63a8a4e983338c8c746ca726e46f71a28384f8ff3f2e4c79193518291ccd3b24a27d8283a46a6d2e32a3)
(br 84
(k 5 6 0x13f31c30d432709d516aa444a2974ca1754d51451a4e7ba0e32a5)
(br 94
(k 6 10 0x41c29c9d2bc7b4dc8c26c4d6327b4fb4c93a3623426e7e8529a5753f92a76460c28b23d4aab039a4e810d1919c53a2467b42883c643995f2346cbc5395e2953f55a3713)
(k 8 12 0x1234fc52a473316aa326615eab93cbc42873215a61cc852acd346843a15427705a9ecc1295ee4de5e9b2129987bccc295ff4b91c64a58a5a8e6e97a0e16b4b4bd379f94b183199992f5053725e52a063628d2f1468cb064f17246608a32467b9831969883bdc875087f9dca141c51923658f6a74c83d49d4a09991d7ca0a128da66ff0be42cfc51a932710a4c93a3d8995bc4cc9d4b4f04ce9693a7646494871852752c6556c7038a7446e46734688da4ed34c89389f4e846c9ea346c8c21c794cb054e44c89c656e24ea32367312751a34af9559fa4e9d14b4e98e47d46848a393d7459e46236127b55860ccd2f03085d39b048dc451aa3039a354689adc7fa3627f5d1469fc251b2232791aad6a274a318319147232471b18297a46106a355c9d4ad1))))
(br 146
(k 8 14 0x444a520654b246895216e915649918f0916a2d5333f2aabecc66a49c5f52b0326291cd49fa06a964885d54fb2731912f54b24205a264d654a9d2a2236d1464a8a8a20e9550c0c544ab51632a952848d573f4cc7b8c369c0e2241ca7c5c136a74a8a354c0ca8a673564d34173235aa3234cb54c89b26291a9cb70c32469a9ed3aa316e5394693c5ca964d74919f6564b969883c9e824245f29c9b41ca56489fc252726693a7efb0c29f95e93b265e2a44ce0ec326c48e8226ca28ca7c8fa36565099188f22d234654a48d41445099faadeebd)
(br 166
(k 7 11 0xab46898a36aaf71a2a311a4fd5628607371529984dd4ef70f6a381b2429cab2a4a36986d2159311296324a381c5c688a1324509935d99a7e9c8a12362e4dcc781c8c61ac653cb1c7d239c91fa28c1272a511a61d8c5e54b4513923cc7529379d88da2a8e0719)
(br 94
(k 7 12 0x99a06c93ec7ba128b89b88b55bde3e425393462645c68c4e5f3f13f3451f426826487f468a72bc24e514f8f63fd1a9b2b25293f84aadee156f7232af232c78984d9192950955bdc9c8ab38abc84b1e5f23132889368992397893a472f44e1226e0731)
(br 174
(k 7 16 0x2d48c9a45ba4468a26849ee6996a99324938a32be12a5909899097b8912e4f68d0f74f8f744d1a649b45096a24689ac2689027b21289d54d30f6b54c87b649031fed1584819138b9ed1a45d132967ba268d15e8ba12c936cfc458d1898a33dd194f9232e52a22ed32d4849232311729da627d6a9d4cb0431e267b8f7699372ad0b2072329f1f15e93c5d13468852648d123ba9b59331)
(k 8 14 0x24e69cc48496f2312784d54c10c145ad48ca724de4e819411375147b93a06b52867e8113f818a94288ba2ca9246814cb247d992a516e25ec740e120ee3dc9c3dbdcd3988b5608548ee458f6993ed19528512dc81a32a5408899032a5333164df45293e48e120ee9f14ad1939191558fa468cbde062969bc5d1346499a1242513a5a075b24e9ca06227274e47bc0d2249c69ce5035c89b17255d2cd140e13230519ee97a7e4e26460c8e9647d2352e0731bea34819a263897a34979926d8b88d3462654cb95063e2272709954a06c9528d144c88a168fb4d8208d446e6d32eaa2b2481a6e636d)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part39 : ClosedState 218 (0x400102001800000000000000000000000000, 0x2000000000000000000040455ffe044000000000000000000000000) :=
(br 94
(br 137
(k 8 13 0xb516a5bed6aec644d56557633372473b2a6a4923469573d2a74114b48e6a9dd4412e4eacd6a11eb555cfc9b85ab04997f89b966970f66887145aae7e24c4bb0c91a9cb311e4fd1138aadee2cd3f2ad5e1ac8b42c60c64ab63cb48394e6889a94a993044eb465a30c7b2cd0b2a4275665bcfc4e9fe91a6ef70e2af5a93f48c63a7e7ba147b95e7155c843fd3fa583fcdd6e294cf4fd524c53f13f5a93fa0aa49badd571b)
(br 144
(k 8 14 0x2662a69629d374dd5414f23aa9232dc2dd4e45d550a3469a46c45b44e2ab1331527112e52e674d30441c7fadcaf32a66aad315242d32224a9304ea29ca92b69ba24d115285a64c19a89d1f454a16655287fa641c5527527e919a335698d11a3555349f91e4488a329a27155cb47f8ca25c8f26c3f89ea6e4608b5baae6e4f039c8d3648d6e411564d9ad1220e7d20e4d9955229d021520f655c8d4e4ea2459a4629d124d5374eb447f93756d122373f3d9664dc9fbfe469b41ce21d47f9f44bd3f24f373fd36083a2ca3554e9c4399fe5392e4ea25822ab5346cff13a5296e2de367fcb5234dc2bee665091bde3625e9fd6dfe56d3f9ba6c52ea64fdff07186579233196e4d833c8b23cd6b71fe9b32cf532b5)
(br 123
(br 85
(k 8 13 0x48d3f13ad313647aa4234b5296f229c9b23e6e59c444b6929faca08b47aa49b52d3430835a3d6a247355249f8b99191952de4aea7f4d11f4bd1b4dacea2224a5112b51728db387727c27d36b326e5aa3cb92a69a89f4d952893a8a51528906d23da646cfcb345a145053726f23232b39a88f1164dd1ea92d624c8f2066e9b9fc9411685a49354949a29cb522c8da4e7b4788508912d1e19c44a3c7b4dad52516646a2e7e71)
(k 8 12 0x4fd36ff4dc4dd3614a9ad4cff16737a5c644789bc44ca23c3aaa66a224adcd53a4c89d1ec8f14e3ea654b2d182388969953daa83da9c9ba6c40c9b1ed4e5cc8c5c8950a4451913d4da6f239aa3438937204713e9373fcaf448a922471538711822753e1f52f53206296962bc9f91c6cf627c9b9fe972365488b4ba258652c974dc38a740fe8993c6d664bc4bcfd0313d91a7eff24648e071b2924ce7e4fd4996cdd36b51165a93f27e7b4f88b24e7b41c974786f2469989748e7eff13556e7e56c9796cdd3623c83a4c9288b24c6f42a5d72d3))
(k 8 11 0x4d8ff3f14e5cc0c9bcd49b93f7fa5c5452345e062750918ec113a4bc964e304c72474f45d3799c644289d5bb4cb894aac96e5072a45d3f13333a989f24e9fa6c4f9234d94e4520693a744da4eb38d869cccb3a7f2724f1b9bad44d98e2d49d11e8525da64fe1226c7f8e6b70612d51a4e91ed331e3634c8f22e2056b3f0b72d67f2593aaca496a9a91a4d64a4b51948e6626a4cdff2d48c5aa2e7e152ab6393324a60a5b3b0e65cd2c9faad23156c7938acad4a79a29f8ab157672cf3f93c8e372f))))
(br 82
(br 150
(k 8 12 0x52c459468f1829d1ee5b899061174ca3ec456a2247fc449961aa461919558ab0f255cbe4e4dd0b41c9a94f79233334b8c3112ab54b1c30d524582dd3335132a94e84be4ea163acc5588faad522ad2e46d0749d195445598349a58a90c254ad431d2f4d1164d8c34ba644698ec19794b4fc9f9529d296ab46cc70994e9562ac8b63a5e26d111e3295668860a6c9f182d10fe85b1d2e2747fb0c68ad463c2d33a58d125cb50cb639861a48f194d15596a991a255d355321)
(br 140
(k 8 15 0x14b4dc97a262cec79191347e8b35151a989d2d4c331c7fa589d3066a33ca6c5d35a187bd163e52cc753ca5cd6464f4a7d2c3054da5d444967aa5d1677030ab7ba9e554c19788f17263a8b5f186234a95c98e31eee31e4660d3c7b982a88f7a2c7e064dd1f2a29184ba74c760cbda252d533044f4b931ca9428d160d14a298e60d462e142c72e455d7257cab63c8e6b33060b45499d8af5589d1336394392d44af07d4eb0696302b4c9465a928b8ab63a4b512bc40d174eb067a4946394b92d44af18e3453ac197823d733d16b5e56940d15ef27)
(br 145
(k 7 12 0x204539214d996ff16f1b1461ec8d4bae444d215b96a0cb251464b93eb524f3516b215caa44da36538b946ed692acc2ac9b485522a427506449032713a8d087549725baad4644492a42b911a4eb052ed116e5486893e8d2dd822de4a2344b99647d465b994a7c589ec9c5ca4f4f13e4d8fe67cfe370307f3d9336591b32d4213344d3cff1264499556c7)
(k 8 15 0x26451b045d13e59a8622c9f2cd9e46c5d6883ea75827f22e344a7cd53b818d18d883a7cb33464e53cd199c2c1a2368f2b91a27d60822e2eb942a347f86d1bd1e558a323d021f4652e86f23d323dd1b16d81a7f6992aa4ada6a9f8c4cfcc111743a592129e4dcd5ee57c45d0c9b1a30b998a90658b9a30b8d8d127a908f7195525989d19521689764e28d2146d2708b12e45b451a46d27484f71467b8f728e22224ba65242ff54ae452d273dea68b88d0ce37aa516c3121344a9998d122ca742e363464eb710b8da4e7bacc2246554b1d5646c90ccc9abdc85b1c458a6448ab4da144c98231cb37ba8653d1719463cce174b27e7b8fe859369707f3dd66525532ad2163c9d4337))))
(br 76
(k 8 13 0x6d08f54a06cf0cb54a072313e54a4a1a7551a7454093f5148bd445ba47211b53a1274fe42d34792f4fca945dff070e6458919ff2122c91aa503368ab59a6c33d0e32cc1116cf48e0634c3c9ec25e7e8b1831724703236b39e8b742d4b34c69a3c8bbfe0e1e4870e68b11f032cd36a112e27ed3839076793f41c27ecb83a4647d3f23d0b4ba044391e4b91b48d366d81857b4c359a66d24234d0ba590ba0c1e2e22c9712e8311639a0e8f10733d1e6d549946792f3fc8525e7e50d4b8391b52d0732d270859f90b5060e8b8b88b11e8d94683a7e811865b94645d0523819111bc938de57a04ab0e237a756689)
(br 70
(k 8 14 0x1191829b27a5906b608732eae4274b94b91b4d91926d3e678479023053b1948d462745d205332372329e478b25ca7e44cd6964445b93e4dc6c1ac79608ba4bae44091b448a727d724511127f3548c9fa5ca75c9128708960a767b0311e3e8a5cbe0e146814489d1729f60c5c978de5b9fe28d134087b1b4919fecf1fe513c93f4d52d2e8511ccff24e91a36a305b1471b1c5060e73d4da7c0b69f28b1b1e4899ea26b7609274fc8f4dd1b2ac91a3681cf48dc4e22d10fa44c4b9fe55bdd12428baa9)
(br 64
(k 8 12 0x2ccd14fc9f96628c4b9473346d27689c447a46d32921c52e598711ef1144aa4838a313d2e946798c90b1c8839b4a3175521fc3fa8c3f9cd3346c3f8a3146719190b83c9c976885d1c47d1ecd10715587b5088c9a27b3ec8da69f1a227f2113b459970324251c9e0e40c4dc7151b4512b70f79390b8f9034f4519ee908718b88723e9728c8f81a26b613e4b9fd2722449d3b47e07195991727a32e4e3de77034860ec3)
(br 58
(k 8 15 0x972968da4227e8f4852e8b23651acc399fe47b448d8fe0b2b94586522289518689ccff4baa4a4867a84719a952978cf23cb91f4822847d23cb93fc152b99192367d049ac46321f49d23c54ae4ff8385ca365d23ca907b928b92bb272e8b9165820fe69c9ce29d03f9a759504ba5645138a227d68823cda3dbdd210f659b45369f1078b832b3e6a20654d3d19283072e89b224ff12e4fa3c65274e21724e9ff190977fc1c5192e890ff4e92e599f5825153329f4b2d7410db5945c81ab73592b0c6790a819363053a1c47d137214f9a2242ff116cf2365d54690a2552b71124b8712e53e13697282428e288a255211ed30e254a2c891064d913230f64451247a5da23dd270714bb440de714ba244ba6d66ab)
(k 6 11 0x46cab10b1c4d34f9721c48a4f4db0315632cd48d91b51893c9493927ac9f491a373d4f95d4b51b1a73f49d56d11a23dce25053f13ed13e88b2accaa9)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part40 : ClosedState 218 (0x102001800000000000000000000000000, 0x2000000000000000000440455ffe044000000000000000000000000) :=
(br 94
(br 146
(br 123
(k 8 15 0x254528ee81a7e7b204850ca8494a8c9fca914a54a4e84927889414bd434cd4b8ca3ca5a764595b22d525052f24e9da232d4d90325e9ad2e333714b8cae440cfe2947d548e2294528b24c9fc713d8a507d54a5d36254592649b1c53a2949ab3d3f13e45acc4a91959b0c598a56193e4865e9b9b82a49b5289f2324dace8291c0cacc8636b507b5a888cfd3e12f411364bb0c8ca469f4e88f27ca0a233f09b4fc8e6e23c9fa468ca7d8e22c40c35cfe829712ec35cb4c2831f2aa8cd345063e4de135b282979515063e4be13239a92f28e9ba5a9ed6c96a334d9094127c4de6aa6a46bb923a0c7c9bc267eab)
(br 74
(k 8 15 0x4bc42b24b52bc969ec9f9931b236fb266818c92d67e26e68ad6122d51657cd4848a523c7b96826e91cd5024cc247d5a832a9cb31327d295927f1f619485204b324ecf25e4c902a59b8691668527e48e067b4e84863e1dc8599927848428ea408f70947e7e9727eaf55852aa7598da6c2cca56496a324b58d8c924eab4e4a6cc52f15623d2e3093321969431934b53cd116b3509796d36130b0a0aacaf27e461933f424558b54fc8cf61a46f08b8587b4853f8faac8fa7e9b21647abc96a7d2e42cb515eb983b4c324b5678d3838ab41d6641c0fa8b5ab3c55a0eb31c8c934c4fccd1b27f2d4be4671)
(br 151
(k 8 13 0xb9204b0a0f0b1164ca0ea90c9858a98396d2da52d853559632af2b226eb6136fb3269a564b53260f3326a4d5f651e5a25a9b64cfc41e967da332712d3d9921c556c7093325078588f54883aa6a617948e13199a95b534a5c1cacd9c2a52e64ab35319226eb73513eb3c8e664cd094b45484752b2438aad8e0851f59291a6c64927071269a89b1c5928b0a964956c79f93b52d414b4a9a629faacac8ab2754a3e8e6b52629fbee4e6b0c9b09522ad370daa92e54d8c92d119a6aca5365aa9a98a6c266a29a4d54d4ec64b494b56d07536432d19255c258e116a51076492da9d355929a31e47359987120ea99f90b262ab28298a0e464fb38a748c9927da6b092d32d1565a9927da6aa0cfe4e5d)
(br 144
(br 46
(k 7 14 0x5743ea163dd843e9324e94b3d09745e6e31c20cfe59c6e8e237372329bc9d9e46d3727b17ada6229669c5c2e5a74783855a367da6eb54b48da7683b267f651431a73b8c89d215926448fafa84d865b4d1f6265a61a2a51a3095a89bb3e3335093b3cb32956a2cc97274a564a9a34c52ad5a23260f59)
(k 8 15 0x4bac2aea169394b4745c3acc4b0aba98cec4c51ba38a554d5b4c62e52e4e9b91b2b69b9f7179f8b946c8d9a73749d3f9dd948ca6e7d8699f73b0d19bc26b62a74b213372db559f95d98cd44c6aa4fdf64d55346c8dd1d4323669cee321527529446cc7429f592262712a47d2965b4d2b6bb9473269a0972948a4f99f373ed3629ad319e2b8f6b56894b0d3a5b260f5911981a3626c98c0e6a4648dcf4b391b34e7b4d0c92de7b5b27a8c91959cdd318b937465319393346ca6b4c55493a96c337131a6cb496b463e4f452cd38bd95591a68fa674d8385bad53b0b76999257e5b4d21259592aacd67e6b))
(k 7 12 0x26b0948c4256a52c4ecee3269c0c91a825a9a71b14a4e91926d6a699412731959c5a9370334e3646c4f89b5a9a70391d3c8c9a612e4fa9733a998f072a24ead64656a698c9246b7156d38dc5c2a303a089d2ce2e9ac9c265a69189740c2a3091f50ac9a687da6f093266a53c9f16b034b6233f)))))
(br 150
(br 74
(br 82
(k 6 10 0x10b18f4b15e63c9c3f86130c697f8591a41cc2c689fd1e1f47723c8b1ec7f63a5c17455224fe126c7938a71fcc74bb2422c68a3c721ed36ab)
(k 8 14 0x12f42d2127f1313f8fa4289a7427e59a74978f92f9389fa2c9789d4c41d27858ab22d2341c9789b1c93a431b22290867a9caf0d297478c934c5a8b32bd8258d5591c9e3625c4ba9c9f7f8d320e9f24e7da9c97639f425d367d94d41d1e689432caa6cd67e4fd2f42c4c9669ba5e2bac126e63a667f358988d34c9d292a1830536979fbfc69b1e4661463ac3652933529e48ec29b92351c47d0692526a79309348c558ba30aa765b0965609d64f090c16992e12e8f57897558ab11f9fd343bcd4d246cc72ac68917351bc4e98e558de4e66a6715644e6a8f08918e8dc8d3f6992e5991f46c68a270b559768211e9722685936ab88a44a0aaa31d559190b49e362acaf50d0b141a49419f91112eaba993f54ecaaac9d078992313ea998f1146c9fc9e7a304d342c19582a6937554e35d21641d0ba6d2e4331))
(br 154
(k 8 14 0x16b4fc2aeb69f8ab52d3c4b87b2cc9bad84da5e7e0b345cfca555db4ff29e4fc64a94ada5e6654d3b9b93f27f5326f3b93c445363e99c6450d49919375258993c2467a462ce6e12647966cf11e55d6c55c8dee5048f2ac8588b55c7d5e4dd8e25cc72bc55acca596654d635ad4b47b3c63c8e4e2748d24441a643d889468cfa9bec1654a4491ab5182bcb13092f6559f62aee6ad95f13a55a46c263d044e956d19fc4c31e269fa4644c7dcfc4493723528c724f3f18f23848898a555c7c15e63d6cadaa6fb89cfeda2f34d11699136c12a242d5393951b7e56ab2f2aa29a18532891a252ca92e8b758c7bceca74c92f42c7b2163d9074b609954a3fc52cc79795314aab8fd6c3da5e38912998717d8ab68cfeda304d153454ede4dd9e918b560a9a8915b48d3f32a661321)
(br 82
(k 8 14 0x4da5e6711106999f64e69f1b24e53d8e998fb4cc9ca6c2248f55916a929f278d855aa4978fcbc539868f888ad64e47d2f4590b1162a5f6ff18668957274b87fa5e8b2ad8f131125393e479274e9661ecb364844d1e8b1ed2e22422d1ea955bdc23cff2ac638995792f93becd111655ade268f88f3fcc72ac53e865bcf4638f71388cfca7a4eb692f42e26465279e92312e54a32116a92e8ab31c8d9565d93cbc49ca924e54a265e31e4713b89392a54fa6d245b87b136fb3295659431cba60c646096a649fe96085bed336090b1fcba691849907b608c24c87f26c994789793f0b1fd8e7d11e55b452e3ecff4ec5aadc2768f7d98765045b0cfa44974418c326cfa9954854a241fc9b31d2e18ec3549f69b21)
(br 90
(k 8 12 0xf748493a7f131117ba43371535393e29f23978b324f497b94919ea98989b56c9f1854b2a6431b0f76794b13f233064226c9f13e4dc45139fbfc5493226566a48ff2271f9f8711fe398ca9919e23e0ea9908f742c3dd27a98a92de7f130ba38c84478d62a6267ba431b1823064212f139fbfcfb6d25e225ee3de26283132d32f938b0a24c12669222cb729723282594b5a262ae97414bec24bd1352ea69bc9e7e3049d1825b8a2890da42c9b32a664309)
(k 7 12 0x1271f71b1525592e59bdc55953131ee9188b2bca90bb091525b91e2a58f4189cfc89d749893f1a74b848736187d54c847f8ab5ba462634728f0b4bc539f697c8e4242c9ecec465ff2f14b4be429fc8cd65d5ee27f3d1fe5b93b48cff9fc4c548e2f70d129d8229cb74c89196e9954c86ca24f534fc2275346e633d1533ebde222273f484c11497ba4298d349f931a996d7bc44eb55)))))
(br 123
(k 8 14 0x67a7e59cdc9ba6c53d379faac649a65589fdacab4ee6f111863d99216b3f55c4c2ad6d27359aa89b27cab9f8af29a45a9cb3133ad951a694a9faad922ac5acaeab33355cfd5ba08b34ecae9669fa2c4fd275a89f5293f48a6cada4e9faae6f1f29a9f95b26668d34c1aa93b56c8faacadd952f1564ceb75564811e9b4f88926d86425a62cd935b21230c9fc26b6ab9bc845aa82978b309f2363e246129b23e6793f3b9b89311aa713e46846a7cb584a6dfe0954fb4d8e14b3314f392c34114ea0c4c4693632a269fc2557230b52bca76094a84861a834b9c957166528a4b06134b9ba3e31c9b9982a4a5a99674b0a527cb3a5cdd2f678ab14384c85574e458c67716cbdb6134b14a326d64855d55c7cae95d0d32ad1f09a5cde9a24c8496a9f29cc71ec5749ed8e6e485574e5fe9b14a5aa66a094d84aae4719)
(br 137
(k 8 13 0x1735b4c44653961bfd372c254abe8c8b9a58ab9195b4c68e8fabca3a6e4dcffa587fbeeb691b1cb08a945d9254c4ba3cab5acfcad8ab54e624c4cf9b8b70b557c952651a971fe7e264c14fd5e3ed31305234fd8f090b330d6a64825e7f533d8b352c2952e59cdc426a69bb26160c791cbd1f12f98a47092126898f3f13148ca55b8e23794b48d6aaf55849abc5c9572f2be2655e97cc45ed5e1074763cfdf727)
(br 74
(k 8 15 0x13f0a5a795e9fc8d6b12f98a7efb18291a7f4b0b59f8f62e48d4f69627eb5325170308d648c14fda6a0857a7f4191cccc28c32644cd9c4ccbe624cca5c9d318bc2c93a7234caba093327e67a2d6a22d2728291ccd9213955c8e5f1f282818ab27ec94de4f1115669842aacfb5952f42c57a466784b95f233054a3049998df4ca45c858a51553f998a696669aea2c52bec26cd2574f64bd232498247a9c31c7f5388b1fd4a47a65920e6611a2712b622d4b9f92f91826a6c892045b595ac841ecc14c541698c12ccaca829bcfd6a2cd9226ec127a3ec9b2ae6f3f137b38eb319386329a8f4fc9e8b34c9124dd82b59082647f9bad43d8ff608ff4ca344fe6e3ad064709)
(br 144
(br 46
(k 6 10 0x9d0d36895425d277d90b55a94216c733d317d93169a466523e9b88b9a36d1094294b712de81aba52d869a3ecd30d355e97650c74cd567dcbe4719119268ab25c91a9c4ca94ca184478ca992067ab5)
(k 8 14 0x1d4a51a625ccf4c5f691994918b9132d11527521665699277dd541174be967ddb44be967dd644284f9368568c26b62ac8b1c47b266fb0d1a5cbe7e3fc9d2ac7b4be46b50826088f428ea2acc75295948d3109b60a94a9a5f3f14a4be7e98a3cca0a54d8fb44d3447aba9926b247fa6e45c97d2c8ba3f6d1024291268c2434da27dcee9a3fc99cbe47190991c4aa132fb2ad4a21289264cf4c4c14e497c8cca2ac999a22dd32b294d305316183469a98c7e16d33eeaa4fc6099e7348c399324d2167da2e896491f0d34fd2fa9d6c54e7f3d48c428e2ab27a55cdc0c220a2532225821556d38d856a47d372de626da22e84b1e5e2bb531a2d38fa774d1a64253e97c8e326b))
(k 7 10 0x14b16a63cfc9f9a7031a69fccc534a6c5d3b81a671908bae49bd060723172b0a6248cfb52e7e598b316ac10c1becc4b58b5a59f73f84c9cada82a5868d063e8c96315e4dc7e464fcaf31c2be971927e16719a59365798f23848fb1f6a5a2f3f17263c8e4f2f)))))))
(br 150
(br 136
(k 7 11 0x27ca513e7d08af7282469571315252acc4653d3dd274f91a25d133de8a1ed0b05f225272a5ee225399ea3c3da16ab52b4456e662833f2c327898d1276a8ac2a7c9dee27c4fccc0ca44bfd521964ef716668c4d4b35)
(k 8 14 0x13f27c67aa42bd12b327e4be1623ca9cfe424fc9509a67aa4b389d146099e4a9664fa9e2549f398c133cb327d2e26cb393c24585a23dc97c2c68c4d19a292f1829b4649f91327582d184a3468ae2344a93291315259aac146b344a748ca468f93eff9c8971164eacc20ccaa94c8ff2164ea5c9f34582a50f24484da5cfa216a52259e25e7e1169b224cf41c41d3f69a169ad2c4dd74859369a912974a83f8ea3684dbfcfaa514e4ab3d2311f0720f3f14b35549090a98fbdc4bc9c4dcfc29e4ea28a75592542ca990c6d66c90871d60e0ca971ff074c844c4c649965ba3cab468c9234890ff8f95b85b3d2319e91a7e6a42c9b4251b2756611b3ece5a341))
(k 8 16 0x8ca42b956427cc37b923acc444da642ad722e52a1ee9f1a2553c8584a9d2d379f884cdd9e59a4735505325b53f24761213591ee93a37412669f867c668aacc443f92740d9e599532c2fb4de7e919238c919566226d40858eb737296819615464f1748c81a66919635b503190b749c91c0cd18dd649a8d199853987371732381c454a27f211078ba0490a22ac92784a5452acc1599ac252a4d64cf4679660e29740890c1c9b1033d4a91740cb2c849fd755241cb348ca1a46cf0fb34d3f3f1d4a1a468ba7e813245c92a648f74ccb740cf6222a427b034088da6e435910340c454a7d084cf51959a469f87f28c7349c972b220aada227c9786d27da73f48cb316640d053228ca715e48d3f5b9f425e7e8b0ba5666a95648b908b5c9444dcf7339465b8a31fda28127a59a643e8ca6896e2cd37593254a9d)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part41 : ClosedState 218 (0x1002001804000000000000000000000000, 0x2000000000000000000040555ffe000000000000000000000000000) :=
(br 100
(k 8 17 0x4590a5d27423c7d96ad488a363de464f64ea7246284459c5119691110aa19e92f49d11223354b5235396a6d146968e30705d57842c45562445595f11223352232d368699167924a9d25453a65112269113793889abd279f97c48a229a8ad4465a6d15e26d3a1fcb74c8ab26d0a519893144c9fa23252a2a0a6335918968914464aaf1234c64a9d3fe0ebd1379aa5a2f4951379fa37351569495e9f93f9ed7455a364aa6b2713d93cb66250498a272d918bd0d35ecb60f172320f645bdca398a7e274ad29cbd14e5ea549a87b56a8e4b03)
(br 94
(br 131
(k 6 8 0x56c4c638c73d9368ec8c48a22458ff4d9720f2932449b24aa593647a555ed31114a8c746495c467a4464afb)
(k 8 14 0xc722242d04545419aa22d30eaa5cb4222af31e5b1313e57a6a27caf15f134d65e96bec22c85888f79aa3a4464a44c4a913579133de4f1196896c4e822ac495112f9364bd3e8b13e27e4ec726aa0a22af7dcfc4dd794689bbdc46a5f13a8a822ba56d06323dcd313e46922ad68857cbc7b8d1a5cac5598f13968d1445198e881d642763215aaf2dcf3512262369f6989d55b447ba7e81c464b231a6558d324d5a34d321128b27445a1426e9f42932d32e8af2ba8b13f45a149d13f4588963cdc45a7e57d2c5798f234662644485085a0932d31328d4a88554c93d74b0a74429324d68288b4c44d4156c667a1e444d0a5144424485288f24ab4e4a504a093fbec9c9f90b93c4c939fea38ff9195b42d33a0d2e5b31))
(br 76
(br 74
(k 7 13 0x216cd09f8bcb49f8c79aa2f3d0ae46c8c9a9233fe5a45c8542e220ce378be791d542116398f2cd3883b9c51a7b25a184491fe2f9cd1a891119684da572d91a9c9699a4b5232091210745cb492a6acd38851a5b2325aa0c1d42b507b26d2b31e5a52494a233d7d8338fe4fa35a64b49b4193d0e630cb5422823ea5ad310a96a854e01cc7f959f635a7cbb3d4b56ac1)
(br 129
(k 6 8 0x2b4cd4f52512b5263a4ac66c5e6a19a51cd48d98f1d50c8c22a6e4d491c75ee3c8c153b4c448a1446464f58292a0eb5)
(k 8 14 0x33444c749b94228d5669d745a8cd175420a39b9a71b146ff6093d42e8349083ad41c656ab5192325b3169c5c4ea4a95931939312859a25e9ba4f313dc7da7aa32f83a8c238aac30a845087338ad4f63dccd2746991a7f1564ac184d6ab46a8d1214ed3136b50e67ba848d91a4ecc583351562852d0715a9433f3d8fb2851216a508e64e9972b60a0e1359ba84a0aac518a189b049ea664d66e157495765a27a8569cc45a9a7078ba2c2248726a1bc5d44a0e8b5087b0f69f26a3ca0e8b6984fcd5f64b46f4443364e89a7e27e6f353fc97a261c483669311dccd44cbf232629f92b494918f73366a7fcc471229ec09e3d8ee49a8e4e17c98a46f744ce689559131575d05597e6b311ed4e4ac3ea4e41b4ca112da4bec9587f5092d7da9d82c7)))
(br 142
(k 8 15 0x3fcb94453eb50d17fa22ab14268c9456aa23896a32d42156b5688ab2e49f96b3d88a32890f7508b9928852d4d32349f9a6215ef4128511958d34949593ea1257118184688d50ab52519a92c458e3fcc71fe63d253711aa72dc4cd5b190f22969fa1d6a4dd1b31d424ec95a3231ee1169d1d4126925c8378ba8b38a34855a87522c3b8e28d1ee856988d215594f5292925c8d346bdd422848316a51bfc50ae491923a09555952b26d0b26e91d0692145239a89bcd67a0d645a56a368a3632524a12daa4a3453a9250cf413b33519353467b195bb04509a64652327ec3818ff2e50346460972114e2b5129aea853e1732319645a858e256a331d190f645a8451a4eb530c4f9264a54650adda307)
(br 136
(k 8 14 0x1eead15b2b2d4fb0fb135398d2b556c944a9ee4acd326af793cb445a5a5c8952e5824b60e26654e6e2be8d95b044d52b4950b3f18f077d8c11174ad0a81cc5a73d092c8c91c1c92ae56acd14e7da5a1722e51a1a52a255133d083a7e4f2d5ab0c44853cf51360903256d18384b6568db4466a7c8d91adc1c51631c3aa2cda12d66b441166395f68cde7a3dd27969b51a2563dc9c2ecf43a91a3893d494dacd4a84ae7a4ae4a6d4291315a7dcfc7b91322e7e1a263c4cf793cb48ba5628da24acaf22c4f92a859fcf512214689ef2718e7bab52510a256833d0a246a4a234b913d30a5682cd1174ad2a689ee22c731167b117308ea9566cb66244c31e273f4ad4512a42c9646ab)
(br 70
(br 160
(k 7 12 0x69a367b26a44cf73f41cc109889d95b065a304568b945d83499e88d8ba98c6451942ad066c8cba511463f8a356a2449d1b6994b3de46113372e6562bcf746d4b1eea5c8e32c19aa7c2bb3520f3d2e87b0e644a849e94228d129f56828d1235cad194b4399122568ccd4c234cf582c713d2c8ba308518ba8913617d2d519858295)
(br 148
(k 7 15 0x13744d3f3ec3452a8995a2551360d544d8adacf4b53d1729ea5df6466989f44c89c5d5a2ba81cdc81a872312b91d2eea4dd9b31040e2e5f69f2398d1412768d84ad7d8fb8382eaba4392268d84ad988d3297373ec27f2b9badd833d2c244e464fc66c5e0e52d2f24f074f4b744d832d)
(k 8 12 0x284d11f6a89c4ad0d15a8d196866916ab31c66c6c49c9df73f0e25b92b226ab2dd8914e4dcff46d6e851ee898f6ad6894b40ccd24e6399afb44c2159a8bb46a32309b4f9162fb191ff235b8a11c48b558a5c4ca8ab71b0ff4deba8193752e36d32169e94f4f60659d13a58c7244b94dc31d372f9a6bb1909f3de064dcc72449b98e69ae88d9564ad729f254c766c8eea464d348c22d574313e930736385f45942389ec34a255b310d345eb63dca2d2c5cd55499187fa4e8db4c1ac9bbe88dcdcd32398841a8cb927aaa8e5312929b973238c895a3248d1b6891945a8c26ed140d318ccf445c4d6ec1)))
(k 6 11 0x5796e912969f9a263a06a11f42858e28e0610e81a84a5a06b568ab44c4c344d4228582345313055b3524698b3456a0e27ea1559078ba6b2d)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part42 : ClosedState 218 (0x1002001840000000000000000000000000, 0x2000000000000000000040555ffe004000000000000000000000000) :=
(br 146
(br 100
(br 94
(k 5 7 0x29a411844d96a8113247c445586f1ec994d8b30b29b1895d13685d850295)
(k 8 14 0xc717426e0663d3481ad49d2161ee9aa110b9489d5b9621432912eab598a10fa22d5a1163dab47d4c8b14e88b24c3889924cff2b509158f5d0992d4e22d6450c65d50871284652d6c21742ea86522147d2d42847d5896b030a158b1e9a8116a5995a1148597542174851f622264b72d4b12cc329561fd0b638a59948559a86ca26c5ba74b10d22c50aad27e97842a6c7f3da869b2104bcac9b4456a26f030aac709963c441850a4cc8463a361c50b315690310ab315a818558fe85599ec25d8e2ac81215672b50cd413549d233da16c788881d3431e8649cd6624fd310f634d36420f3272432f23c389373f12f988719f97c9a937230de4d86b4ace240a5d562049fa4e9aa071114d408559a4814ba0f215a840c9d3726a85895a84813fd3c4192983cfc9392752e1641e6290cbd6695))
(br 125
(k 7 11 0x26d2b33c5789526e7e67c444de7e4cca8acb3f4de422b45796a2bd2b50a566a9910b5090b2b62225442d2aab2b42555e5a55a4ad43354cb1c51d3748d074ac569ecfe2047b13da6a6347938af85ac42bc57b3e160af40a5536bd)
(br 150
(k 6 11 0x121216d12d44512310793d6531688b790d945a9a34d13a1a5594a8fabd121b297a9913e4a87b27d7a2b532195621464b9163cab49916649d0b0e27b4c87b0f69b5ea55561c4b12643cb44952f56b11)
(br 145
(k 7 12 0xa7a067e81ca495cdc25d324f8f6c72f44fd1b5888127e9bcad3e2c49f8184fac5a210395cdebe4dc68aad1b26e8dad57a9b09997894a6c5ca532b7b850a64bd3dd374a67e2bc95ca6974311b9f89b9b9292065626da226d7a172bd55adc3444f92eb92544f91b27cb768ad44f8f6a140831d3795a845b92f56cc53226ed111b68ad57b35)
(k 8 14 0x1a30b2dc678fe5b859aad29a781fd669f2a6cf2de5624e7f1664baacb768cd41e5a21fcb90d14ace2ab2dd022a67f50c74475293fa1640d2156851c0ce20e33541d2a99146368814a42a8baa14f84baac3fa169f2dda2b112a4784fb46165baf4474b1598b15c8b3569352c4ad1629d688b32652a1a2215722cd2a812628ea64a6ac6aa02eb44e227d3622d6f3f09594a2242cb78ecacf22149516e795e847a569085d9fc452913f689534f53f88c74ca2f53d5445593e5e9634d1372909b68c744f97b351a24fd2a42d024c97a3456242d3e970d18e91d49c97c2d0221655c443fa053e42c85a549f26d7ab312115b354f8815997acf5a8678e25d27e8589733cbb2927e0da2eb45634d1596885999e99c2c6396668c9e571d0fea79362ada213e4dad5322cc4faac49d1b28d66cf19e9995cd54337)))))
(br 142
(k 8 16 0x8d1027124620566850ff48d322c42fa7d02b50b54ccd49089323cb734932388752644c9c52e16e8911620a642acd24c9c56a26e908e2b55089b1c448cfe638b342a8438a5d62ad142908b348cb7408369028d156b7ba855ac55ab913715340acd0a4dd1b2c4815a8ab2848d2d57211e49ac4990e22c50a97166a128250cd44c89938942b556d244d45095b4914244b2c4451ab95a8ba99eb4ccd574fca0ab2b596b271666791ba095788cd66f3d27e598b13896e1664bd544da177511bbccd66e2664b93563d6ca498e9bcfe5a26a12e754d526ad44646d10b95685bcad4349eaa17a56adc41996ff2e67a52456e8755919212d490a845ad245ab465b07)
(br 154
(br 152
(k 8 12 0x29a952b4569414ac444b8c70c7a0926975696e31d4108d9ccafaa8afa0a55569904da244ca555e21442b44b9282954b8a0a5556bd063bee56aaa7a13eb72e4bd448971720e64baad7afb10b23688d11562f4af15e6d889841b4c2216fb48d5e5ea6442c9348d5e714aa34a68e2116ab1169f31d72504a0a555e20c771b4712342ad3e2831710f430da389158ead2369498e2426d246714aabd32a110a3884190e959c58e0fe46a64715794d25e71156855992b29f0b0ee50d1b959c44ba6cbd14238acd2a2268b2546395e4592e311b49ba163dd034a537a1a2e590fe4792f498f64dd4345d0aa122e63863c2e6e1cd43a993f217178d9c55ac9)
(br 149
(k 7 12 0x2d442ae4952b44c992a112a7115ad10ff5a97a4dd3f1112f8995788857a845794681857a052a26e9b5ead5135b05692e9f1a2a0cbd56254b912a5ca0488902ab0854aa224448568af56a50455a14715092753caf07f42842a855a4aa233d64acc46818c7b4fad4a5a6e3888da1592b3508b52857213e993255a2e622cf0a1abab6b289b98e9923450ae4ada893750c9ba52b2d5eaa2b456d55a323)
(k 8 15 0x7f2bc8b3245a899578ab32464d354226493a6ec95693f50d1267cf4b927a4f54264846cf49ea85561564b8e29e942990f61c646c956972c718e485114b899186924845ad251222572bd12f4fe3648446c9d2e2928d9191b23c8da46ab2224dd36975eb445097215e5aa642aa815a966a12e5122f4c916a46ae48919246a84b48b9678b9a895b50dd4505171373991e4dd3f8da87215a82056b214a941254ab27e67a2eb550a64649669ba8216667d0573119e896864cfe8649ccf8587ba887b2654224d43a0d5412e1cd6a894c8599ed41166b764825e82c70e6c950cf425d8f495692f2cc97c8c27ab58895b3f12e16a8559af491adda313)))
(br 150
(k 8 13 0x31c990c95352990921596622cb214a4ca68d549086934449d0b68a7a216379c44d8c238cc4eaab8884b8f2d1284689c423e2294912508e2af4684fc4446c8c8591a389ec3ee222ae464a60e44abc136389cc8b55ab5322629ea2e95c9d0b2569b1368594d989552634d908aca9b6129b3138ab426e7a42e4227eab217379887f42d424ad0738acd921929948442c42cf375988af4cc443fd326124e4b88f4fb457a950712652e839125254213d888e29927a8b89b42e4238b2438a34a14a826643110414c91a950ff17562a14f81a5569ec4426c88a555638b2566444895257a23cb716651a4e4b92742cba1467b25d3d46aac4b9661ec9726d1e1668b25d56bd12e9b89755ac483ca5a2b5)
(k 8 17 0xa12e4ad04daf5f68bd34236b38b97ac90b1689312cd731111a508bd7d82ad66a164d94509722bcb326c9ba04b75e8812e51a50468af6b22c541324a094299b29439484d93f2e51b37889112245b91a8b12ebd222235565bb442f4feb38985785e95ab7908b9958b993d2e0e1929b2f449d21a68a3a6d7a50c9ba6e22d17dad44ad274c592aca9a94895a074156493d3529409274c529ae84497226cff2dd27bed0483a8729192112b54cd94989f6284b564d364224f5916b4d4a5a3551325e9217d8ad08195acca5c5d922829ba647da6e2d682bd16a59898d05653fb264e3ec55883c456a991215aa224466e1848116a99a0af48da2257d3711499908ab2cd02c94d893cdc4b8f65355e5c96b41061a0af45a942c906d558af32542991312f44ba0eaf2d5f60c331a093f9bc451a95)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part43 : ClosedState 218 (0x401002001800000000000000000000000000, 0x2000000000000000000040555ffe044000000000000000000000000) :=
(br 94
(br 146
(k 8 13 0x1a29b1a2b70c74dcfe4fd434dd362dd57231354dc8392b9bcf6220d642a5c9925e4c87f4d9949309327cf27d25e49ae56225e4bd374b8b183893919e5a2d324648c4bcde224090713e4b88147a16698a727d6f4b48c4790248cb33ccdda2b527a2ee79a792b4cdee25ca9d2e5e3dd2f919072a72729b3714b2cccf93a6f3d2664d52369a4f2f68897a869727497a6c0d4979952e53c55c9c1fe97372972f5992f83a4ca194b97a6653e8a9bc8d6319)
(k 8 13 0xc1514ff0b7444f2a74dc908b7429374fe22ab28a9a84b96735a08b14d545305a650d0b25b2107ba177146b0491d4460a8335a4ab42dd8225da6304ff91a5a09756d144f622b55889714e9ec445452e69ab4f2d10b15687fac50a4fe222cd6e135216928d15eb7919351627ba14215565b92f4b95f2369ae4a28c14869248490abc49ac57225e95926b168825d8e2dd734528ad1918d325c69b465a3fcb72a74129a49d2f4b6daa4b456b0729a91a6a16651646a72a29ea6ab920629d377b8fa4de8b4d4089e8f2b55149ea6aad68937292538d34cd4b3466a5acbc9b94e26ca7b28ad9a853a04409f56af76083fc8f3c8792a8eaad13312f2b2f82f9950241dfe25655dad794cd5191a143a90a56b0497a562e4ab91a0e2ad66214a2c8e9a1d5836506a3e8a71f50a60ad56319))
(br 90
(br 146
(k 8 13 0x564b32369913b3510b9493f1672b9ba04919234c9592dd1948d024fcd348e6a4ad1948c9195648d3252ca5dad2340d2493a5e53cad9f91b91cd56751095cdd02264712e66b1112334c9f9b60620e8ca470340ac4838b341cfe6994626f2341ce641e4e49c69204a34b91b4bc519373f24ea593f0729681c8c4da5d624bc1472f4ae97232cc9aa329b891cd52b999369729327123445354b9234d94b93cfd5615650d2d2341d6e26e2de7e1169749e5e752064b9a44b8831ed4242c41c9d234eac59ed1)
(br 140
(k 8 12 0x12316f17166691125c94133d5aaa89f3685f2e4712242bd72449b51a4f52713e27d1a2eae692c10b92ce8211ef71734ba4a840fe99a8e2e304b30f24d67b430c19ec5c2e9a67d4f87d1e4a31829a8c1819973d5b92312e93acc97a7a939671755a0430523698812cd3526f235183d9fc6b102a3247334b89b41c9bc8e4e52d0b145a5c8c9ba56ff6788b11aa727c41d02a110229ca167cf43493341d02a35b8b324e99a972355b446094541c3eb062e1e49e9b54981881a8b2327b752d64dd6e91d35a2b1)
(br 131
(k 7 13 0x12926d829f09990a2c9499eb31214cb2c4a4ff4f9235993f50d161a75b32d02a10b7a58a1936265a613f44b2d6f21458c11fea14f8cb4456634c9396e830fe5bb2c2dd0622eb765a25033d29622da6554a0a973d40827c69a3e4260ab68b492b67b99e9188127c67a2d1a22c93a8da6b907f222b14b93f2474b5192350e0652e4e6994b256a127c4fa2c9590294a8d6ed1)
(br 104
(k 7 12 0xb10ff46aad374b42f8de4b91151a2426cff49e4211a979788d2e54629ca10d69b0fea35bb04206962052e55acc938a39a88b7f96e49c972cc9a92e8b9b89749e5acf14349eb227cab7f8ad28cab5b92152d4596855a6d4b2df279bcfc9ba7e19e46a5e961465395b4fd2da634c7fade0723)
(k 8 13 0x4eb04710d349e6e51a64b126e539ee588a751a04409473511656cb34093f1cc4d6df4b45e6e4fcb316ecf0f645946c18dd240851d53e46b04a17b808bac9c66a9f2ad46252889c4ab2dc4f966cf28633c4eb053e27cab599a4599a62cc8b65a66421ee990e2a096d2dd234cc840e73746d32a12366791ac1a4ab408b2e8f29f9ba4259859a4ec334cb74089b25ca727c4ba056219eb705d3c9331109f6787f4b966a10d26791ac1568b72ac50e4228acb8186359a648d0a19eecb4ca221b43d154c3234b760a05133d116478712849fa8d86558ad216c126b11103459c53e30c8892e9f2e8939a6a325c4d523a8a42889a6ab1825b4a18fb5538a7d024d5230bb4109ed04ba8106b4fb049fc451ab9)))))
(br 146
(k 8 13 0xcb1369bb44b913f3fb1c6598e598c758821d66651664b9e5a22cc2673f26d2ed131e46ab12b27b034d62225d031434bc979952ec75882472f4bac43aa4c3ca7c91adda2d312e3c93397893aacb7348558ab689a6a22870331c678b923e065998f4912e1fd26d158c64818976898e0659bacc9790ed11ee43956c7ac855926d32de5232ccf2149711b69a47030852467f25cdaa4acc698ba25c8791b1c478e61a6b73f8da4b8979193a5444790e3f9a75948cca1a6b748caad1588310f22e9b42e90e450b11e4da21e6a6511663ada41da6a895532a1)
(br 131
(k 7 14 0x31d233fca99fe48d8eadd0c65890946c740d2bad8b1486df414fc7f8a4ac4f71a72163cb4a1a5b291662475b2658e1429918eb16599448cb345e322c5a6850b9818a3639a215eacabe97d4543063d6e872d4b8b727a173215ba2c4b8cb0ab494cb1c256754b9265bb45a622f2d4f63345)
(br 140
(k 7 13 0xb3196a1172b13042dd2331cff58891ac527a195148cb7c9e823465a14260c0cc714b91b46669ed54a896fa089740cb311a5522e819662cccb5d588a34f4999d43fd9ea6a46b168d1425da2246d14688d1a69eb447248ee228d23a08d335)
(k 8 16 0x9498e67972a30d360aa2f726e7f966b126e7fa3616e59ac55b546963fdee5beb349151305ee1a67f25d626d1fe4ea066098e216c74b90b2e55648cc169c844fd49297372e4f22ac9734c4bc8d62d119681869a5c3fd2e47ac41bcff48d42991428d6382366e5ccfc7fa6f236889325c9199699196ab5989348d03162d11a2971a28d679947f9722dcff3dcb12e55648c58b05a62cc599e4a316e819232dd66b150858ae4cf13e58b051a852a2246a1a35825895150c919fe5baac9b982d3908c711a552162c5a6c11439193f25d43969374bda7210f7484b4cbe4751a4860b4e7a48ccf30467adca8956699514bac440ca1a5e4625cc1699d5a3451a64b46090ad313d60a3446912a79fe5caac68966cf51851a8468982d314268c8e5e32c91b1c91d4427d421dcc746b05ef35))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part44 : ClosedState 218 (0x1002001800000000000000000000000000, 0x2000000000000000000440555ffe044000000000000000000000000) :=
(br 94
(br 146
(br 140
(br 154
(k 6 9 0x4bd1b13e7bacc7ba372308d87f4ea056acf1724e9ee8989d26689a167a9709734e5e7b8750b927d2e59a171225e92911471732f46e9b21)
(k 8 15 0x44caea7a33d37a2c840a28f34907428f241cfa5c85ca14a38f74d92f41c729d6891b41cb30de44d6e4eac2b916608275ae9074e90a2acd2d14891b0b7cac9b4e9225c89126cfa2d636cf137070fb26e0e25d9e3444ad4b4bacd0749cbd6231c8193a8dae424c9f25c9d215a15cafa8dac44bccf4b93e28e97b4d3355b46476526e46ca9cde7a40dee193539793740ca98d264cbcf71377b8b51564bae65e81b090325b492a623cb540d4423c8525d021d6baa4ae4a48ba40d499188f49ab5622874515e5a92e8131d1b2363c97d24d62ad28624d6210693072ab21642a5d02b99082ad2640cbd232468389f25c42a6e5ed314b97a16516465766ef7162a9a6e1264f6d697558b3cdd53a5c9c54e86a284bd2e6f0328e2a68197da4cf69e48d679bc6da34d))
(br 100
(k 8 11 0x34d131e485adcb31135ba1681045b085b96a6b40d449789b9b84ba6cb79f937205665845aa04c783859adc9b0f64b9069b211664b8f624e9fa0e8f4de422a32789c444c885cb54d3c87d0ca9920e4bab225e9a792164264459a4f0b27f2f585594d4c21f53f214992baa69e44c8f21843d9e50b3d27e5464f1388ab43da1625d365994728f534bc9b42d0216aaed349fe4412f3f4d94d4bda68589b42d03619089741cb325a91d851b26e91a965156146e4241c9b97d3422c538ce972748248cd6622cc4594e599227f12e3da6c639562ad2e59c2e2295)
(br 90
(k 6 11 0xb71fc55a3c49c7320e8f3c8832cc83a3d0a9f24e23c813fa5c0f6a72ccfe9d12e9187b1fc919d4979653a1ad0a9b2221867f1a30b408b2950d28889523c83a469b588952cd0b2dd027d)
(br 150
(k 8 14 0x1312969f89ba3c845e531a3926b12624fec32327ea5a46989494c5621a4b190d34a696629f2b9190726cd358847a9a23e0ed390d64959474dd2b8581ed2f3f4d89fc4cf7226acaae4f11147858b75592b12b4fd62a9a6c7bc2d2e41cf7485a651ca1c4e4e1234ba4e4bd0748da6b11a69396e51eba2cea7110b1479f65596e1328f41da721ac8f7166aca46951a64ba4f312b3110d21fcea368f2b10ab3490b2dcf321a6ab423cad2de9a34cb72c6a5c9c63cad53ac93729a59d4c4bcfe224fd0b0c785936970c783897a6b4e422bc85b1c31e4683b4d627d056c9d2e0613fb4c1fc9f1571119cc215a4f957273c92726d4d34a5d2a2dc3da7c2293e47a5c8592369a4e48c932cd2eab4889b25d3ad1)
(br 125
(k 7 10 0x204ad0c741d3f88a544896241c9b2c4ea484a71a6b1428d34ad725109bcbd659892356562163371633f88885264b915a4ccc44866e26e7f110af8593681296a3a7a26e7eb1be9944f94e49a8e97851d1e1ed2f4bab49992624e4e97abc978f69892688a7da651d1125e3b8af28e7b56d361679)
(br 145
(k 7 12 0x95cdc63a7e9bd0ca4a569faca19d621a232a7f2f2c6a24dd3fa1850d2b3f27e8db45569b2dc53d562555e0954b9367f0975c92aaea56af58895b1cab1224295a4d8793e92b4f0f7428fe4993646cfa4acdd3e09b68df52b515370ad55a56c7051a6897beae65ed31a2545ee9b89b2acd39789f09b2acd368cbefb35)
(k 8 13 0x1534ac3dd1e68cd49f96623c7bcfd2e9b2425988b9fadc978445618593f374cc4da7a27da24d5732fbe893256c09334a89368d642153768cd49ac2c4dda21a299d144f91f437bc46d249d0b4bc47956b09734b0ab68cdc97895344b9a59ec3e8b15c92f6892f10aad24e97ae4f6445212c4368b142b44889a258ae4a37d12f286975697212ed12e50a564934a89724c852e4a369a6824e9a13f3788a8eb1132a3a6f2129a9aa544293249a8e3444cdf66b2f9889b2b72f222a48b9a3cac4ad262c4d1aca2231cb9a6da42656e1ed5e0f6af126b15cd2e0ed3)))))))
(br 150
(br 74
(k 8 13 0x5d0ab3092249d0b3cab42d68e485fec1216909136093d2cd22c926e6498e7f9271ff4b98a640c28d1eed142ede93c4457889aad2e274536c2ab4de4e3dc958ab23e9297156af8592f10b4f92632cdc91a56ab3fc90a3da7930c25254d608ab25e2248d4d4d45a95711688af3dd0712f1219ebfd2e48d5e9b113a49a30b27aa989348d114f70b2726e7f91e535a2d3c99244d67e41dee698c91a28d1a30b34e960de6995e68a26c115e6990b2be9731398a72bcd30ce34d1259aacc20c255b4c328de34a6c23e630b0c14689acbe171306f4d81cd5a614693185c452e8b24e53d3f49e828882be230b1fc8593f88a362634d410e469a82612c23ecaf2acba91226939f627da644e82c128e918c1ac94f26d07a6ac69244c9fa6d0b113b293785a7f5d26e46a174b2caa5c9e6275)
(k 8 15 0x15915fb0ab31112e0f697309623dd41226c12c51a11a4848d4b9a7614c90b3cab44d92b699378594742c85d0697311233047bc451a2c5a6d11212c583190b3458fe39889a667b9a7116894d8c858ac2f734c69cc454d21a6c6456b4696552422dd419584fe228d2dc88c2e2634e9244d0b12ba0921a6d2e6215b2126f4d8c961242c116245ca3cce428308990963132c28981764f1344cc6ca75113a0846c4d82156912745395644cad3051a4e995a23442bcc789b04998ad9ba9b218ccd4899134c85bc4d823fcb716f41908a744c60a3495a5e221e4a6a2497a4289b046088fa6ac6320fa4694e8f0fe45a74ab19e27d0b236962c5a67311e20c7d29cb32acbe4f455c4d6f270d21fc9f1ed3a23cfa48d4d3049ec451a58a5da2b5))
(br 140
(k 8 16 0x9f113344a5c85333dc6a11b53966d14854132c8c266a75253d68da442c8b953a1aae9b9925cc0c9bc6e424dcb934d1b9795f46e27311a24f82cda33db4e244189b34c8325c7f93644d064b9450a25d1320d2213ab52268325d0220c7ba6d1a2bcb314f4bc97c4d669d12b4b88b4283fc4d3aa726cca0bb3d16a95bdc7ba5e6305f7bdacb1a365151ba5c4c4b93a41865538a724c97a5e268144b0410635489822968dcf66222e29e5f6d5c642214aecc53d102204ea42c857248434e5e9096f51d374be971b246216429709716a9b2ce6e2cc97a494b53bdda34d26e899120de7fa4c89a5c85234896088d0b28510a4b9a5a240c1ca14989a5411265597522ad)
(br 152
(k 8 13 0x24c55b4c5c95a2ad0aa5c6c46da25c95b2715a9b9921a2ab69c5c8d91b938a5c6c449a256c9d560655c95aa9c9d2e19455b444891632ab442ae5a65d236939664e92752c42933690b993d05a627e97c6c53c9df6215933d112184ad4c9752ea75093cf5f691a1425d0ad12889964c8444512444976895a31d1a44457d3f5ba142a8ba22d0ab925eafa7eada08631328d15e4ba2242ae455b4442d261d485a2e821169346ab5f62924bea32752cc7918932349922c970d28564c4c60868a14d20c2fb4ca221e93718e57a7e42e228d8ad444eafb0aa4daac27c9b9b8af5c98e42d1e45b4e820fb44c445587fb4c45aac49a24975698417cc2990ea265a6c146897304d32145690a6910a59a445382f9cc59a2cca42a659295)
(br 164
(k 7 10 0x2ccad8f759d04a5ab6254ad2dd82d309940873205824a84aa04850ab4092a5d11ba5d6da2b51ee546ae3fe97232b6265410da46b0460a544a87b4bd2e55b456a156af33c7ba4e7b26f4124f2f91c4c44e825a893d34851565d15713689231a34d0a7a0a146890b135c84792e68ad42bc8f25cd1a69328d2b691d052afb)
(k 8 13 0x46ca08bb2b0b34fc81a08b325cfb48a544bc4419e9fd055b2126e8d8975948d9193349d1b9796d50e4228eadc6c4452e26f11bc899c6eb69516b9bbdc978d3a59ef239593f12e56ebe25d9e274ab46e7e216cf4bd3f9bad425e7e67bec4693f97c8e26d10974447bd06b6599a2132813051111b60a2295236428ba4a91bad88dcbe6ed15a87b93f372362dc4aa7d2f9bb04a8a8260a235b6988512288982956482251b3f2b74115f7ba36939271871b4fe6e23499166add044cc842c96e46b06961828b4a91b274ab4dda2b50734288d4ab2626604a094f27236adc44ad8bccde7f211275a8994451b132b644d2244e225e48990ab44850a44d1a1ecab25c9ba6d6ad124e31e7e44569504a0a35123454127f13445214ba55f73d))))))
(br 146
(br 90
(br 88
(k 8 16 0x1232471b4dd2913748e9a94a933f0835ba46274978cb3c4b8da4dc9bc6507508a19e93a28ca723cfa8123295923a492b2841eca3818e67d40959444a1909112072369a7c94a7a4865a12e478fe90d1c1ed363fa064bb25234e89fa0f4734d1b48c9ea475924e90a7b1121669ca4ba27f2320ec920e4dc869a950735b87b4a92e4a47f4d84dcfd5624e7317d1b34c7b0d34f94e3da841ed4e9519e2f94e464f68f20693a8c4192a47aacba204ab1063d87b4ba843fa6c950973d8f24292a4d1063d93e4795634d034fd27c69767a12b4b15667a0f2707b5586526a5e5a1fc730bf2729a8c88193a8c8da469fa4eab0f62ac7b408813fa5c3d87f0f6711d52e91a6d3ad1)
(br 100
(k 7 9 0x44c42a8c51c0d350979788509d4da5e7e678428f24cab47d59c8424e7d4b6562527d0f694ab60615a4fe7b2b27b3512750e9b0388896d9456cd483a374d0ab2169d34a0e4190a542549d14e4b92a7d8180ff07a6a6a9516646d2f8c96e859f64249c858e297276a281)
(br 76
(k 6 9 0x1ccad27a56d445691b4dcad9ec84174e2285662842ecf60627aa19a9030b72ecf50234d35204ad4aca459a4249d2a9e8b340c6993f45a0659c84954d55b11)
(br 136
(k 7 13 0xb993acc5355a9ec0c6199e30d378187d0792e8d2ad4f8ab598a1a6e9f13e755cc845c89f19e4dccf2e9c4599a55b351564dd2333c93aacba07b4baac4fae41ed3e791274f99e5d0d340c97948ca13e97559a55a4de7a34c5591f2725e5ad11f69183da7cc33889fb449392e9f30cd29524e4d503a7a0e42d2312e559b5a2207351033eadc3ebee7a81)
(k 8 13 0x2a8c33196f3d2266d12b232716196e9d1472db2fa691b51d27236c0a4efb186599539f90313f75adcdd199ec847b9722869a29e714ed449391b4ad3e22e5e1ee832861628c9fa369f2acf61cc632de461164bcbd0b1ec1ec9e5191b28c7b398b39392e9f12e25e5e3da16ab4eb445992e34e069a8b71ee36a6a9f186b35088f4bd3f25c15ab9a592e9f2dda212f5649527f37556da9ecaca78b4d2e56a8cd4156509b42ce163f8b3c2efa9d06d5bcf69618c7f4bb44b68b716f379ea0e21651adda2b0c0d0329)))))
(br 100
(k 8 14 0x14d4a5532149742c2bca325d6d42e5255d741fc7b4ba164b469a164c4cb2f4f44c65e5189758916bac707ba6a5216f3fa98972ce1654d3726d5f0f6935193f13acf58c0c9392f0d397d344bcfd1656d1b2b72f25a49d2f4bc2c4fd3383c4485a5e83d6425e4e97d358e15e49a5b474bc8d997592b657937a3c448dd35672125e3d9262cc7b438c7388a1b1d039889b94ba392fa687b25e7e8b29a98b1c55996b3909132ba4cc853d20659a162335286a692f9a854e4e9f83cb4e5e8d869a3c93a5ec746c634d0b254d4757d2fa689925e7e5997598cd6420942295424ec723cf6312061bd360de7b939e44da4e4f4fe9912e5591e6920631d034cd2e59c2e2231d2324eb325f4d40d3f2064be9a50d0b27f2f9acc4a7a7e89c44e248447b1c2f927215664fc2d8ba319fc854b9141ecfe1ec3da06939fc714ba9d6295)
(br 88
(br 148
(k 6 9 0x1e4b31a70320640c3fa7e9750b1c104b76997232863a848198f0b18e81b4c8b5d0973a8ca136975589750cb79184993e9720e7f69b442574342d2e1fc976989748cfb34cca95)
(k 8 16 0x2dc1264ec652e25c7f6994234c973a89f28a5ca4c49a5c46d6ea142b4451a3655891aad2eb312e27d1b69c0c5592e2acd31a6a108a97a38d3244489cd032ce9791b1c1ed8e1fda64849fc8d2e12763b4c68a5e5a950914b55649d1b7d92b21695cdd270fb25b273da3c50d0b9b8adc2e5b2f0f69f4b92b25e51b4cfb8389707325c7b69cbcaed3c3d9f6a79fe462751b0ca9724e4faaca78fe9687f91b1d6631c69c1d231236393748cfeb365923236b323683b4d6e1949d2468508568a8c96a461cd3e973ed9f5919e5c92b638cf13f28f2795a16c79692134495a429fb1c4b90ab309fa8f2742c9fc858e254a325da32d0974dc8d5628c9725423c7928e973f93125e16c77d8d110751d2ec72565589763a7da711))
(k 8 15 0x34d511a6d10c2790d363a84688a16584bb4566184792858eab15669adc49c90c2c99c8d8e5c89fa0e3a87530a5c42cea7926e9fa6a1e52ecb2e5f6242972467912e919d490b2da63ed9e5b8b30be479ec4ba9e47c2c5c9661c49198430b2cb3ac9234fcb97ba7c9f8974f96e25d666927e4fd2349c971844392e794fa1642c950f29f6589f5c9755711206598a11d58e32c3ed2350b1c63b4c8a28731206cb18eb34a89f2cc4fe2690b1c63c8c9f9432429742d8efb12e12193a7c3de630b6396eab085b1dee41e42d3888c709fa467b2458eab25cd321697a7e6593191893b1df64c5a66511621d3e5b8875987bd0d3f24289a5d232cc25cca8763a866a99))))
(br 147
(k 7 10 0x46458a52a114335182a094128f4958a2244ca692b58d24275833d8ba6a3052341c17656b150a549a84ab0494a853227c992ae222ad1964acc44d565b93533c88aac94a7a89add1a48d19284b720e54d3795c4562d1)
(k 8 14 0x12b2cc4c96164c854119227d1ac10ad235569ad246995a4f9664a91a2cc956494394cf495a16b1056c84b3648ff2dd63191063d912478c14e9139494d3dcd32177d21649287232dd62d110e29c4c93e424bcff257179985bc4c5b933215788cc869a25ed315e6196f211a646d2e0e4659e1c45253546b049ec441752341d3258a843045bd3563194f857b4c8589f23da72b15e9991195a860ab95b2495ac5a69a97c4c9864850b57a9a26cd330e0e8b26a2e90748d62a14a8cf27c8d046913119e90758b4ca6a4667a5234c85a0f752a68bd35634b689cc9aa16285865599e265921d4609f6322ac88869909114867ac90e23fd828d28485942b14a92344412b3d88a3495c2c4465735163194f90726a85a65110e2c94656650d35119157139a89ea26ab88a3446892287233888d88ac5a297))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part45 : ClosedState 218 (0x2001840000000000000000000000000, 0x2000000000000000000041555ffe000000000000000000000000000) :=
(br 125
(br 141
(k 7 13 0x1172bc2c54a9895ea8a6c989174fcaf3454a0dea515f3196aa44b5fe0be952047fa268d5167e2c2548959ecfe4613d9fc8d3215654cb49f97d4a45c81254a92955ec515e3fe9a0d15195f5b4dc56e273d9f9370a315aafadcfe63350b9548ad13f57a5536cf)
(br 153
(k 8 15 0x25ca528a9ab1c2bc8f4b99ea912b4d69aafa46678a3aa4bd11f535145491ec7838afd4d2b08b95b3e6e57c5191663a4426cafa9af42a457af4c7b0a6b3b5167f250ff5698e15e58af44c94aad0de6787957a55362bcafcfd2d48d1b3d11a14a8da794f57c2bd5f92af6a621cad1c5430a9afa87259f841d5e9595cc42367e216578a955ad64a3fc92cfca0b3e6ab908b969fe57a0e4f422d5657cb5250a596a4aa99f8c73fd259a90729452abe56c51434d52e51455b153551845b1ca2a8c9696ac54d4be4fd4514a25ca5b693625cc7506872d12f35478c52d335485fed1)
(br 144
(k 7 12 0xff1438b94a4ac568b19e9734383a46c727a5c93d9593d9190714a83d0d234f62eaf0b5548a19eca531ca9a28b53266a19f355c8ab50cb0a6ead97754d5ba1d149bac2adcd5a25854d28b5b1523266b650ad4c9565897a64953a2d44b289b98e55ab6f219ea95cd064a324b52bd532c5511459292a9ba6c33c9b2b4d15a8c726ea998e9564cd67b3f)
(k 8 13 0x32c8322cff116ab1255497a6889333d174304baada33505f55b142ada292854bfc1dc9bcad2a68952ab6288f53cff2b73718b619a89fcdca38c52faac41d8affab8ab4c455adad158a8c2b649af5352a4b79352baae7e4c455c8ca7a63531562a58a9acfe2eaf276958a51226fa78c51233d9f91e41c68a6a972a41c4f6af1252bcf6a50972955a68ac4fe53d234fc9f883a1cc441cf525045cfd565488b1fd4ac5a3883aa44c95622d4a54ab43f9529514aa1b442bd4d558459ac459fd4ac5b78ad2548b28695abe16c7))))
(br 100
(br 152
(k 8 15 0x10b22e9fd15612d685b1c5eccc58e4e998b19fcdd231521157b2d2668d9335748d93f9ba26a92ba574f24ca2ea5969374cd1713345d0a4cdc44c91645ce35d117898974c8c71166538aa68a4fd174cd0322e4cd8e40e4631e5b5d0e222ccaa99292746c818ab93d4c93a370b047aa51793d7c4592e31d1b5488242d066aad1264ad1b59815c591ec85858911e4854d8931ec6d38acc2b87f3d92d85896c2c9b3c90b1ece2ad11f85aac46e3e6782b95665488572ad4625d5a4790b38aa51606b8597a49d1b9aa2eab1335052796893819418bab4505174b64e50606505178dacc92936838679946d488a0a36c74795a15c9ac2ce2a93790708b206734d82f8ae8b63ab449af4528da1c47b42cd642aad3295)
(br 158
(k 6 11 0x83c841ed7a22d3790cfc5eccc92a9a528f6a08a58b89ba2f3f2bd2d3dc9ac6d6611e4b8791b5321b5167f63ab49fa8213245ab44fcf6b32d42c9ef353f855cfc5186f4b94a55ccd1b4d84dad51a95)
(br 146
(k 8 14 0x4844a98f2724ea2b3c42e4e42e06b341c41d8e166ab2c6a8a9a83b1e4e25685b1e078b1664ed35939354acc733e6649cc72b7539f91f33d2740cadcfe8a4d4638fb4d137452cb3f9092741c7b0e745266ab1665153f4cd352a55ac7a88e485aa2949515294f4ae7e42c9fa569705ed4656cf998952a6bd4d415aab0fb2ba8d3423e56cf0ab4d95195cfe4e594b1d854514a4c8fb51165ada573f90cdc2cc972f4fa58d3f4a84aa9e9fcdc59b1e0633c4ae7f6553643410fa8b88b2b44b9c55212e8b19e4ba6c931ec3d9c57a1fc8b28d2a44d0745c9599e83ccce645d3f0879fa54ad04dcfd2b21558a9154bd09921c3da168b44ce2574f2ad27e898ab938455055241e169563cb453d479f94351d516388725caf2acbd31e6613faf8a92f6a3374a4a8a9e99b1e0723)
(k 6 11 0x4449ba943f8f2548e2858714ca54599524aad445a3640d274b6da46eb64b51b9bcd4908712833710b45aae6b1f10b07196a4e9733e6aa28a90f7350e3455a8b524e9fa5448d53452369fcd68313))))
(br 145
(br 146
(k 7 10 0x2be9ea2a8f3f2568ba9e29f63a39614f5479fb1c26d2d6893b26e94a6c4a97ab196326d522a58aab9fbdc26cab51832936ab4b841aad5e1362bc978e93eab5e84fbdca7d9c4d841aac9b5192f3f6885892a68aacc563ccc1964dadcf22cc94a6dee2dd9728a9bd7e7f03)
(k 8 13 0x999ee9f24f432674f24e999eeb9133a7b1c9fc4c9f8b131473136b37bc7c7b88d2acd15444d862d65577b156f79f8b515654ab49fb1c9fb442c56b218989389f7bb445a98a68c0c68c860e31cd12526398b070d19f98f2b96d845b92e2dc9ba06995a84cad4ab0bd2acb2b0a3431e7e4fdef434a8af2ac8b8f6a1a548522e4fa06b515e55add7247c81cac95a6c26cc79f84dc7def4312b9fa068dadda218e31cab99a37170f78fb452b16b0362cf4518cb237174ad5e27c9b1ed7a1b48babd8a0734f95e8dc5d721374f07346d6e5e98e5ca7c7bc7da22a52726693d3c3ca5a4b64e53e36d1147638c72be662b77b8d94f2669f2be4f1718f2b5589ecb53323a234a94fa3ed14ad2f31))
(br 150
(br 75
(k 8 12 0x18749d570fe45a9452a553511e1fe7155ad4216c70eaa94c84caa49519e4ccd682264ab5ac4c5a93614a9b17a5796a8d4acf4959279f9214dd2b39852962a92543d92abd478bd484af0b54aa6c52aa4569662d4655492a71558ab162528b1216a5ae9e499132a917a459529513225645589c58f25216958c7ae84cb1d524cc4ccfe8a2654a156b32ba9f8f24c95238b1cbd9287b2ac9991a9f24e99af45597a2ad1a389528b4acc444d5641d8e1cc5894a56966958f6c73f88b4a4958d6458f6c704a9e4929de4e234b589aae7e14a5e9564ca632718e2bf339b83eaa41a52a8d16a714de7e1ac9fdbd4793cac549324696a5e86b1ed63074792b0f24192ac72ad3ed1)
(k 8 12 0x8598ea2a4aad2821844c9ad1a2353e2652b85a548596e4c8734690b0f28d24ebd4ab4445846cf62e22c730e69968b1411a34a55a24f4a1b446892ac59f8c512b56d8a45b462651431d3245a54c50c55198e3163685b4662216c73dc6392a5ec9c4d8952f64e1329562cfe4a7b27a3da164683b8deaf22695a2c458378f6954cb1cb089942e624ae4aa96283c922c71325ba168b56837b1c1ec41a34be1a51ea312b2f91b378691ed1e8b68a949391623a8b2f84392aa946c8b3793eb308b558954f83da559e2ad662accf156b389855cfd1b2945593eb3116528bd2ad671308b49cb72be93a8d1e94c1da213ed11a3130ff95a2e12b51adda30762855a6e45a644c84a60e994d83c9ed1a951074ab1422e261a54a59b467a0f224e59aac2acc238af52a2ad4a211662cd5623c54b3cab2e85d4cab64ab5))
(br 155
(br 90
(k 8 13 0x27c8d10246a545488f254c215ce2254973489733d32ad059d8d3f9395b4fe4256d4d4fe36d131421c81235564588b2ad3e5289f599775044fe833524e9a9632127e5891b46c4ec34508b23d39529274b91b116975698b1d0a59093f9591727e95a5c47a951a136a519ead5b8ad3450316667a7f1b07f26d179fc866a2cc9912eb9a887b916ab27d8b3d28a65ab6958aca86a8c845a69aa8cfd0b27e6790b19e2e53f514bcae664cc2ac9f26ebea889f58e873f163a8cd5ee26c58b2d2b10651936a517a42c9b4face0658c58ea64fa569717a528a1bdd3eb32c6a8a4295b3c2b93e25ca3558b728363659694855195cfe4f25)
(k 8 14 0x13f271334fc6c9891b458ad4c89727d2724f1b68cfc5b98a529a28dc5c5893e8b83292ad1a0c844b8c52b53223f6912eb4a833f688d118a8b873295a28d163688ce8bab659d063653cc52b5ee2b69fd06433529a4e48d5291f56cb311aa5a28adc6e6a087519168db458a47d754fc3155a9fbdd1b2373598c744d96ea898a45e6a3149b1e44588b4a88b46da28d5289534468a6d2e236b759cf426b639f81471fa991f5066b6316652d44346be4f98e1332b51cfc27ec6a08af93f639fbde4e12e9f2be8faea2f6a35305f1e497ba94fa8cac27b2baf94da195f53ea33f998b2a4ea2cfc599271a3639fd064325))
(br 90
(k 8 12 0x15b0d240ab7352cc4b96625c55ace6b1324e598958991b9598a56c59c7d133163a1a2c5a6de4598ab33cb349e7e2b4cf12a56ace6a27f270956891b56cd62649ccf236b395d848188fcccf74b84ce5690a36952e59e2e4ab3dd031371b59cf48b8ab16e55b449b4ae7e14681254bd12a5ecfc8fa7e57a5c55a86b32c65868a2bd72cf93893d146898a25d1e5c8c526d573f2c3357b88328c9b25447ab43c946d1172b316393b3c21cb341cfe0725)
(k 8 12 0x47c68b151d12a3288b6896e184d162a174526a9f95f272b693a5626a879f95b2b33f8bc6c53e36939273de4a46d6149d2118b2b1ee14e4f259f8d14fc4ac5cada2f3542c44d1b4fd2af70c79a8994a97b27989ec5491626d5a53531095549bd724d44d972234a94a8b99ac7c9acac93c4da22549b3dd219e84a9373f242549361e5a22a4d18e9322555f273de4a9712e4f897378f74591b25c8b23e93a36a96883cb4442c848b46d5a13f7bc941e64e26ca98d9bc7ba363dc6954a2d2ab3)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part46 : ClosedState 218 (0x2001804000000000000000000000000, 0x2000000000000000000041555ffe040000000000000000000000000) :=
(br 129
(br 74
(k 5 7 0x13f14a3e972c10c19ea4a4ac9f9ef2508d9ea6646b527e5ea5629f455d53f2f64ac9)
(k 8 14 0xc916a4dd8611ea9ac737a7a67192464fd23988cb2e45396b4515227d8298ccd238cc7463899294fe41c37a949947898c9c295368ccdc9bc8d3e17a54a76b5a7cb99f85ca9453d454754b19419352a448e3283a0483ae44f936c32656b2522e998c124c8b11798a0e9f5c89da374d5394f4eca79174fb066e1829f13e535fe8b93b13b4fb066ea714f4dd4e4cd3ef7418399829f3dc4fa7e6089ba6ca77ba36460d663b451749426c8f9ba4ac312624c8f45ae44951e0de52933254d926ad13751d3147a9c2471992a7da646c92a6c8b102929ec349723e90748cc109e3f9ed026b20e4dd254db0cb720e92881918814d66e995acf49e8ff8e9172a4528f67d4f8ff5b86094f45e6b370f6a711d2c94e68c8d1a2b48d4745ca8a306333507346b4444aa56a1ec8c97cad49592a3))
(br 147
(br 137
(k 7 10 0x344a995f3066ea0cac9194598c5c638bc9a36f24cf7559592b2afcdcc795cfc5695398a7e46cf72bc56cfe8231caacfe5a0a746d7b3117a56cfd923456b3525651632648bd2ac96b46623260e3246892d95aae7f25)
(k 8 12 0x7b2acd141c53852aa4d155853aa4d15acaca698230c9f5049fabe4fb4cc998cd46996a34d8e32447b4c55a9552264a568c942649f9691f23c8fa4a95a7d5217d1d495a22a496a4a3053ed15a93f295234b5252568fa4ad155d6417b3f9b93f6496a504b527ec9928b5ac89329d4742c9b94d8bc9498a9a9fcac9ba7e4ca4ab596a545ca3e29cab9ba0e30c9ba7c4c93eb532452925969258eaac495364699209b54c9556bd9f8aaa6f5326e5aa7c6193634cc95493ea5304a08abaaa6f3f14a1573f295a6a091d5ac94569412c29b90ba9b4d3f319a89bced312d48d8be9dcb414a9f478a59a93b9fa325ac95a2f7))
(br 150
(br 84
(k 8 13 0x27c7f93e64c1c7f8c93f861478b7a6719496a61fd8608a3aa0d3ea51fe1a53e4487f13e7f91e92b4c4fa4a8ca0d4a7d1562ae4a95a7e3fcc311ed3838ab4489fcdc1f53e4788f92b4c4f91e27df68312547aad4a18ea51fe55cc4ada46246d3928a51b4891fed398c5d0706d419567fa0e22c3a916ab98cfd0e29418463916d1528a544aacb54ad64959fe3ecab6393125698bfe3641d5e24caf12657aac4991e55a2d250fbaa8b532cc72ae4b6f0af55d6e7f130a7cdccb52868a962634c4caac23d5f69b46621ff3b22c714dca3abe9dc950713eb511ec917d99932a091628eafcc64a89aae7e2953f14fa6c666af7)
(br 156
(k 8 14 0x55a94529228d26e56e637120e41c55a37318b9315b53b95a5453e568ccd44ad314c8fb1649ba326113746cc33146b444f8e6b888dcad2a184591f647a528da9499689f45ae9e41d316994f29f318d95120e9894b4f2ee45e63530a5a795654d0798cfd8e16b9bd5cabd7d319591b0a78dd3c55d5b95db491a5653e3731688ab122c713156d17a7a6f1b2b73f1924c556955ecf43688da6eb6c5c63cad3f27e14f318b8af22e56ab055cfd3d95ad52a14ed30be4a89aab1463e86544847cdd1b10efb2acc2a5688912ac955ed6414e68a94fb2ad8e565518d8a9c5d5e16a51cdc4694a56d2b4a8bd5792b24d16ab043a95f63ed413449922d56c79fc4ca0855c4d7a0c241a94bd34da253d139a8bd2ae7ef7)
(k 8 12 0x8d14e55a1d131829f91e44d57714d46088b9f8d34650e519ee464f79aa7c14b2b20d461832b8d84f9a48d91e995a88b11a8906f57946a555a54449826188728d6e21cf70fe22d0ea31f627da71b09ba4a43a8c83bdda68f5284751a4745b9a512254871ed4aa310e8992b44e7e8b55b449f9fe56e36558ab4a8ab03d9073f55abe2627ca72bc9faadeebd113a9913226d115e9595892bdd59a68d11a3190c7345462352b2b4d45ac4d8231e0e73)))
(br 123
(br 154
(k 8 14 0x325251562ae3e31e4b3f1195699255cc4255364dd5a20c9953b049290b50c5599227e6f1b98853b4d827329ea08c92d541b08a3116ad29d612d5a28984dd3ec11a2b0d36324dd4129a52af463c4d25a889f5048ead4c9137a6c66361a65e87b1163dad53e2d6a0a7d571f16344c6d295565ac967f6f0c948a6226e8c93f98aacd32a28da32b5448999a292b4cc94651d52aa4448aaaada6648c93462623ac114f8fd363339)
(k 8 12 0x7b34c69956157394de334d56c649a707137157338c8832ae36c70c19b8c1236a541853c7da6237399191b1ed235ab446896b9ba624e6473f2669b9062673741da614b1946ca793f3744d5647d334dc4f91e3da0ed323e89a6eab5e84cc1d232ac8389b9191322d56bd17269a469b8a094aab98aa67f1d0a3a3da65a8d32d68a1435eb1cb923abea0e639075caa4a288f13eb954ad4246855e8a0d3c4f91652af51d54aae7f25))
(br 153
(k 8 16 0xc713f7da465a9929516a4acfa34cab294399a664aa55aa32827da4a2836d4acfb4648ca4aad1925b63e53df74d51cd49ba3291844a4622682a934427f232634168a8c8fa7ed328269cac92ad6b31d2569b8bd649178c89f2bd2b7d8b5256a09927da8c959fed322eafad8871f669c6c8b86f95cdc8bd1469b1d8256432e3f4557c3fd5623440ad53efb9f8952f463c642553651bee0e1445e8a2d317a55bec55ad44ab242d4c93ed4669d6cac8c94489f226a24aebe2acc708b5aa7c8d7dcfc17ad33268245c41b463331232649196989f31df70708bc656e638d331d3e4ab046887d9573f63c8d0a1a3412d4c9256fb1465795f2be575b12b9b89f31d358c84fb444fcadf6c11a2346324ad933141d233987dd7d4f1f69ba0f53156a88566d71f9b91f918b3dec48cb53252acbafc5c7d9536495b0c9bbb075f9bcae733d)
(br 142
(k 5 8 0x12327e5e9a35928291cf4344a95a9a6504294c1b78b59fcde7b2b13f558b7cfc54ad66f13)
(br 154
(k 7 11 0x214a73ec4496f4295319152b50f6398d14ac52c66de47d199ca346894e3fd19b7952ad2de54a820e68d2f5924ad6a27f392a5f69523e5566e60a7e47d3f9c8d1b78d12336f2a55a3ed414fd315ec4c7d9559b9925045599269c7d17988d3608d14dc89bee7e344d31f69bd34506ae1071934e3f31398b9464d326e8cd34b6a275b0d189cfedf3d)
(k 8 16 0x9c8a5b79fe559a6bfc6460aaeadbed232de8c91f37146898a54188ca7d6a559a60fe45a7cff7d8a6a0c14e52a0c95a7931a0b24988a750592ab34cfb5e8ab1567da8f3963d4c4a9a62dead869e46b251cd189ce5f6294a2a3455b1c7daf45ed466e4e6473f0ab4a9a60a57fa9df65bc64c7c60d1e823245bb055b23c69956204955aa7c7d96a89959a8cfe6f2b13e5589f52982122aca8cc19f8ada7cc10bdacacaa8951adcfc53c8d0a514b5982a6d649f96ba7cdc5295f6d15ea79c8a729a60d042d4abad98230455d6d3f37959395066317))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part47 : ClosedState 218 (0x400002001800000000000000000000000000, 0x2000000000000000000041555ffe044000000000000000000000000) :=
(br 90
(br 146
(k 8 13 0x5a458a7b3f0d1a989733cd31a74d1a73d9595f34cc4aa5439fcdc4ae6e4b99f1909b2acd10559736751aa67f23069cfd521373f33d0727e33d074fef2652f27d5e82ac9ba0cfcd3688b9205351a69faa4b327e69b454727136938712ac93937375e89ba0e56ae5522b4712b62b54f93cde6af723211e3296319162715e8a18fb192327140952568d327b3f6895d5a4a52b6aec1c51c9c93b4ca09469ecfea650c7ba4e2a67f411532327e538a961b4d7303)
(br 140
(k 7 12 0xb7cdc9b95e7fc4c9ba56d329eb38b9958b4a832b9b8679965066f2b26e4ad9e91b456212e3057b534d67b330fa59952136c1689371969bcac69a5ad158c9c9993353a269b95328b1347cb3a8a67cce6af724e999fe3fcb7539395bd335c93b49d331a23ed14ff1a67128a7fa9ccb5885ca8b3b4cd239e88f27ab917a67d145ca6632e8b2748def03)
(br 158
(k 7 13 0xb716e9acdc44dee47e668da4644c1e66626def5f27f359baf49ca6e559394d636b311b91c0c4c82dcd39b94e83c84adcd53e2ad1b5990781ab48193520e91c0d1a40da6b912b48e7e6989ad05234dc2e55ba08b734e6f2b9982ac9b23c7369a6b3744d398d8afbfe06d1)
(k 8 16 0x4fcff0a9698d33064f37054c6c8f3fd9e55a8c32e42479ff071562adef1f1822ad6616e47cfcf746d53130a98195d304a79394321669953411a73790855912a795a5993ef78f94146d352462a67f212b48dcae26b91751a71b27f27535359b8cf46d3fa0a461359b94f75969232eb374b45c93fafaa6add047fd7642093a8c9b9b9f56257469dd535163278f856e72a327e818b993d04469a7234b60e47c55abe9a8b72ad161027f2352f3f15b9ac6e261a65ccfc698ab5957993cdc11ea524e9ab3cab9b95f2acb99f89bc845eeb32db283e982abcb4b7c6c4b66e8dcfeb6a3121698ff4de7e33cb2acf3f93a36b1069917219fa4e5ac969434fe435ba28d37fc1ca2c7eaad1))))
(br 86
(br 85
(k 8 14 0x1c52544e7e4856e8b28c9988d9fb1c7ba4242c8706152a358e44c4fe4a8c98e5cbdd214591924a89b1d475d1ee909252367bcc5165187549492a5b3129f23639cc909252248d63852b4547270d12367e3c8a726aa2a42d1698c71bc99a889fb1cb92f431d0e8d4593144c7bb2c26cde3dd1345af44668a9a93f26f1f9395590a26d13a8485137f88d44e7ec7116538a71a68b3088b3caf41d5a64592144e5ad1528d351426d7a9ac7c698bd91cfca89a69f9472717a9abde4a970f269830a25161bca74de3634c4bcfd1b589418993d4cd372669bd6d231164dd5f92cfdee46c92a32f71251c4c253ac53e13e45bdd1b5987ba2c7b9bc536a23dd16a744c4fa9e48dee28e4e3de7f256393d5548da4e9fd052313fa0c4e4285)
(br 105
(k 8 13 0x25c3fa4a4cd2e4fd26bd2165194ec711b9f9ff0309f8eb2daa825ccad15768a31c46cfe4bb454a50d534ac4b93e63cce4a2361ed2e4fd26bd42827d1653b1c25cca1455d4b54ad12a5475903ca4a42cdd8e7f88cc9535a8865ab737a293f4de361ff5724b3f27f511a24fe4b4581cf423c9322ca75c93e3fcb95491f464991358cccc9dabe9f93f5ca6f255e88ca4b3309983a4b3f133a9a7f3763bdcaaa822bf554f52d505339b94d4b5412b68dd567e31cb9514adcfd3d24627f5ba2d060f21)
(k 8 13 0x9ec7ca8a867fc0c2e4c74f99e50c2f54f51305632728a939459b9451825e997534d666f724e4f6423de062069fc948524e40e322bd3f54d1572304f70a9659733f9b9254dc9bc9d332673f63c8c45ab627ef75e9333459e49d3f4cd9619667d54d122668cd44d63268d14e61377ba66bd266c17f8899febd47885cc49faab2b2573721654a0f211fe5be7f1363cb4515625167a26b1f4ddee50ca93453d153511ef5d18e68ad2345834519735998c117a68ac45ea669bbde4e44d030792167e7b95eb90a73dcf649d3365b1c152cb9fa573746e462de7fa6ec718ea0cfc63a3631e7ed115d2a58e41ca2a6b195ebde5a8d)))
(br 82
(br 150
(k 7 12 0x46c8f31c47aac4798e9727e4798e2dd564bd643e8c74692eb11a64de7f212b64ed8f0727e16f3f5598e8dc4c9597733c7d29f6f9b854d3e661524ba3cff18653b1d620a77f96f9bb1e2644d370a999b1ca9a9e99cd5ef192765ea5629d3746c9f9564dd2f5913f5598e8dc4da216f5913f68c4cf71feac9ee3fcf79fce51331)
(br 140
(k 7 12 0x345315cc7d3726e34da22573763ac4a291f11660d3da29acf49ca669b88595f4dd96698892bd573348d8e2d6a7cdcb5c7c60a8a57d4f63cce6af7123639962c5235c88b2a4a32e4548fe519168f418c7172a2aa33b13d5cd0e0e32c8f17b452bea7ae465b1d237b9ff0319e2aea22e4639a337608c757881a049595e8f0b3a89a6b915e698d35cb1cd15889b966ab0c332e8a5cc0def27)
(k 8 11 0x6f45adc8d18e9a8c75497b3126a22d6e4688b187551ef2554ae423441add4655642938a38db445b853b1d1a4cc9598e819034ba9d724dd1b9891315695cdcc71364dd132e4c746b051b689372e4c71a3331965c98f0392c8c8d93f8189fcce7a2a4216673d8f88f11e485173f47e5683a4a2673d0a3478b75567e8fcad070f7aa92b9b973253e89ca8ab12561f48b8fa4ea327ea1a569bc849e854ac4b7a8e3628c8fd164e4dc9b9733f28a7fc1e435523e4de362373f4ac9bcecb7588974e495cdd232731b27f039ea35a2d3)))
(br 146
(k 7 12 0x791372313f91b4c67a6f191a29b84b96667d44af8c84bd4d2b27da72704bd46324fc9f69c0c4fd376993f91a3228aa8c64d32473f81cf49989b466469b89fcdcc727e24d62b9699352be1b66e918a95ccfd56f727f13)
(k 8 14 0x46d3724e9fa6e3dc9fa4f3746e4630da6b9206aea5b3113769a4e8d89faacd341c69a4f3790b444f6063de4e96c647b9622ba8b5588b698f71ef2d8c91b40e6256498c6c25cb9698ff8392734e6f21689d48fa6e4ad076992b47c90cdc8191f7ba3723256d3aa85bae47b91b4fd6e46d3f116368f68d5caac4fd2b55b4e7a46c81a372334e6248cf72a27bc9e328512353dee1ee9fc8e2648cd312e93c7cadc848dc4da24fd332074f344999335bcdc83a6668b4e7a54c68aa233cc199d9cb49a703172538aba9a3e33d4f9993391a6ef72a62e4b126ca729eb381cf454def138cd1469a6e8c855cfc9bc6e264f455a36d19088d14f5aca9cb66e898cf99c65ef35)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part48 : ClosedState 218 (0x2001800000000000000000000000000, 0x2000000000000000000441555ffe044000000000000000000000000) :=
(br 146
(br 90
(br 150
(k 8 13 0x90aa4388c233cc92f5528f0952f67a4de42732772712e6787b94d93a5c93acc8ba9f235588b2bea89a29719f2154cf734cb2af2a9c9e6f59061599525e88722d0b0f685aac3dd528f6885ec9ca916234ca3308268de3dc7da8cc29f256b154a3cfaa512a295a22ad7a45ccf24268c1ce607d9faf4a889b1c6862b6a1bde17210c238b452e45d0748d331865892a688fb41d4320f472835b90a273f548d11eea3cfc89c5e4f45)
(br 94
(k 8 14 0x11e8524e7b8f781a04479e4a907b4588b55855ac48c9ed2e1e445a153e4db444f9364fd031ee8b67a461173f34cb144c4d932f70c9c441e164d8599563dc9c4c8f642a6c4da0f0b16a5423c85588f20f74bc9d0222c7b8d358a6c27e46413884dc0c4dccc3c95f274ad6467a4649d034b93f4ccd349c4da0e3ed2a899ee7113e792267baa442c7b418b67dac51e26c9f2c44d93f231167bb3c4dacc4fa5e6e1eca91ee33d528b2321c9133dd529703993a1695409f43dd0227b033c854a3c49e267b88f6186112e473da04fa20685a05a2a5)
(br 158
(k 7 11 0x972ccfb5043d87d4a95654cab2a2586bf457d8afd8d2b9bcfc83907aeb4c9b85cd0537909199a945232cf24627e699ba95a2f70b99a8d30f79d9a75f2a3371a6b9909354a8a514ab713e5bc8c67a471913e5894ad368cccac8d1a297227eb713e9fb4c2c35b53e7f359b868a7eb70b14d9324fb4e462e68224653d5f9dccc322c09750268d163303)
(br 86
(k 8 12 0x93a067b8cf506433726a08f9faa5ee81ca44c9164a93349da2ab0951a69a92af740e5225ca334c5992af7559a440c8f11e9f7ba2629ac9909f44f8991329741c2e8d34ca7c5847155ace4242c6128693a16992069987b93a16c94a8cf22e9f19e9520e9ba4e9f9a72144d522a49740c4d9572720ed344c4fbdda3450f64792a4ad352544b92b2727e9ba8221ca09ecd222c389eceb213dd3e23d2710a27c9593cfc7b9169748d56b909f698a92ac9f344cf48e66156b32bcd393834d3f3717267b45ef59)
(br 166
(k 8 13 0x9b3dc9589b9fa42ab1523692155902a512b48c4f91ed399895cde4e5f64359514549a24dc83aa535345ee20efb90859a2e8148429cd358a42a9a29374854f4ac9ba46d1ac834d572110345d2b345023451740d6359369c44a60e1ef372ac826892324e54c1e8a12b999f68b246afac92740d2112115f2b99a0693d64da951414a92b99893a86918a9a08d169cfdee22e9f9a6fb1274fc9f83a57419093321653d23186d39fbdc5295241df72136ae48c9662e5524ad0210747aa44fa05624dc26e8ac94a8794fc64a543c93757d439f9a6b113748e8b598192b40c7d9519ba07599989741c9b19645a9e8388f4daa48c87b33ca52329bac51e49ca2abe9bd3d0746503037b8a911654b244aec35510a4bbed4128e3ee66a089758507a29cca0a048592ba094113f95d558652ae6427d)
(k 7 11 0x3452924e99a065888ca172944c4b902b11572168a94a19f64cd0391d6441e669f827deea99187950c5593ef78c8a512152b0da6b912a69943515078c89f2c55f09b519a7232be53e332b9984dc8dee27e83b4c4fd6e69c8c4cd272bea7c8e8a3de871981945324a2a87553ee427d))))))
(br 94
(br 123
(k 8 13 0x10b51c81c8c4d94385c640f6d18ca041cc6f4d9432a5279fa6a26eb69da173704d9173b4ce4249ca99f87b0cf99c2e322070b9ba3c50d034dd3342e32b924e56e3e27d039190b30c9f92e52a6c9f9b8a55050b1169d8a92454a40d432773f49cf69f4790b27e22d4a9f13b3da0e9fa3d8e42c8fa7e8b0de932828f5cb4c26ea0a329114193acc9ba32a59a91f13f3728f2d5043897252a5aa0d36429184f91e22c4591eb91c68ad31663d94a14cc34b9414b5229b09127cda244d313e9b61c9c12e45b0c9f5caa67eab)
(br 129
(k 6 10 0x2a45467e9b2a24b858e8b3b3c84dd4442ec627c4fcdea29758c6448e2e57ca548e6e45d3e48c9f9f9372565ccfc3ea7d62345511524de0d1756c93a570790b4c4da6e63883b1c5994b3733e42c9)
(br 147
(k 7 13 0x9f153412c625ccfa88b923d0733ca757c644ba6224455937311f53ed30733c854a16820b995a5cab8c89b1564d95f5345d3f69e0c25c735045584b8f67353cf29fb26ce952a6584a3ded799594753c59d4d2b14f2a31fa992d95cdc59d055641c9b4ac9dc7c3e91f98a7da75915a68a7e9b89aa664ddf48fa8f55504a0c1c8fcfda628a516aa9bd85932113f959538592b8c8cf41d2b1ed9225a579cd5713)
(br 153
(k 8 12 0x53c2bda65b936a50b726caf8cc1c639728c936971365b8918c8a9c1cb714ad33ca7c69a5a31cd325e32c319e0e697294c327d363266a3ec67cde16950f24da7a4d49b2a67e5fd3f2b69fd7c2967e9f698c7534cf29aa3c1c639573f9695b0a996b3d3f15f9fb4e6e20e7d10733e16a564c841cd2e4fdf626e4641c54b1c4a98e48952ab2421d43aa3d3654a5e5a3ec57a0e2e52f0b3c95320ec719e4ba0eaf8c868972972ac9b0b91f5264c9362e52eaf1564dc7c26e7f2310a41891215563ea7da6b1)
(k 8 13 0x54c5cab0e655b248ba6e7d850df717a689ecae0ec704fa14e233c9f2bc67a5d36194a9d55615044f95f5b13f515494526ca928b37153415587d12a3ea5c852a5933f15f506562a4b6ac69aa8b555063e1569f2966e5549ea8f172825583e8f2975c94b1fa68a3a3f41147bdcae0e50c7d2e53b23e3ec9f4988f27cb93ea874515b9b871a294a30d415caa67ed328e51ea6152fb8b91755891d1c5664652d451942c908ab52a0f6f16f95a6e8392144e1641d138ca5c9196f8384195671588a590aa58e1a295a463462e83834656979bac452a8a68a568ba6e4ae0f216985b936459a6ab14f4c5135598f5d25623cab48d362c455c85a69711e1c4ad9f4a59095b89aa67f2d)))))
(br 100
(k 8 13 0x16285b1c5396689cd424c8f51aa463a2e4ac5994b173c8999fa5445a7e25469a175d1464ac1c50ebe9fa5d2314b3d6393154c6927e45a555333127959278b9272a67e2ccc70591e54a34a567b2d166479072ac83b1c4b59e59cdc57885a6a0e67a6f9116667a9b61b69274fc47e7a4fd3257a5c4ab3c93927558a928f2742d8eb3a284aa3c5196642d16ab08b3f90a27f0749cf623c93d85625dd0749e16c752c84459461fd5d21495588b39089717ccf28cb126f21398b31667f53d8f03)
(br 85
(k 7 12 0x42cfb48c2c52ed34649f88fa5d3f69c84519262952e4a93f2713ef71ee3dd1f0d23acfd2e25d3ecb1214cd3f45adc688cb9f9167bacc93a5a9e94d9084cc8dee3dc4aa432725a1ae4e9712d34c9ac2e4e49e667bcc4999ef234f9232332d25a267314fc9cf7a78f712d9ea427bb4c3b92e4fc9e7ec7)
(br 125
(k 7 14 0x41caaaa24f6a62c499a3a0e9727a4ee0ea3d7489cfca91a6a194a9b96f4f44f6df2b8384fd14a9a6a69a967f211a69fa0e41c298d73f4b84fa5cd34c84795f0b0f29f242d30d6a3528d358ccc31e2e9b88ba7c2955b8babe5a22c9320e9f13eaf9983f84853e7f4b87f27d52c79fb2c4b8d35894a1e44793eb129666b925a4855e4d434aa4b91528f1fc24c7b5cabe7ecf)
(k 8 14 0x689623452b4d53eb932c81899a87034d5eecf2bc8588e3f93d4f893a674358b1c9f99e40d9639868c644faa5724cd3f63c8c7b92b3459e42d961329ba56cb3991e464909227f0f289a430b24289a4e1ee7e9921695a4e8396641ca3479279fac44dc4aa0f27ac8a9c9d379883cc9d0b0f27f52a7d8f2d146358f72069188b23def3b3d83f86f47bde160f242cfc3da572322e939271b67e9195531051308da164510f6a3428591b5213ca953e27f210f685bdd3240cf726491a5683a0690a5c3589751cfc14d2e42cf69f5889ba7f030c785bdc548c783a7f2107b458970f737a2d8ea514e63ac42c452c858e9f6584bb44c722c369172128c5188b909e483c641dc7b689221ed2e215260f635a5e3eb15c92d13f031721ac8b51445926b98389ba3cb952c8410a819fd26216734fac56ed3))))))
(br 150
(br 90
(br 140
(k 7 11 0x14f2671716e448b73e91aa70a92ccca12e83235a25bd17a281854a33cd24cd1ad13ecdc478cf3e93e266a98b88da674f11f37515a2b12567f95e5bca9cd4bbcaca8a6b378d8a98b2d45539bcad17145af99ed193c4c26e54a254aa288b14f94d75a246c67abe9b8bd224d1a9c4c99d3c68d166af71621ccf22951244cc126e89a5d392275d689474dc68cce2f3d)
(br 158
(k 7 13 0xfb210db3925c5b8834d8b7528831ed4e558ab26ca74ad13399451f43ea352e1573f061529ae72bd27e53e36558ab4bacc469a660899ae92e11ac133cacd74974f89759ab49f8bd4ee5622f454687faf4c9234b111a692a620efb90d16869523614e9b96ea5478b746cd35586913e5bb04cf3989fcac55c4eba57d432b2d31a71b9c86d1a47d12b47a352ed1)
(k 8 13 0x46d3334ca7cd50b28aaa95551467cd66e8bc84aa9a685d6455ab6afa6a34c588b169cde7611e9f2dcab2942951e23d2eb10ab93a1695ac91b4fc62eab3727e9bcee432b13e7ba424ec97162835292142cd32772794846a4258aa4909ef5f34c5be434325327a2c1c54a4e6796e2dcf7a9893a8d622de1624ecf9485ba8ccf3992733e365050b2be54a4e5b95f4b9173f55c4c41e4226a9f91b2ada313ca953153613441c591aac1c59a2e2564e4fd5ba084baa51a2a521aa9a313166688d183bde8a1a6fb4dc9f96e698d5cfe4e34df63441a532a9116b789d84598694a96516f9f9f69bde64216e47cfc5b93e4ccad524eccf2dc4baacfb68d56b2ad)))
(br 74
(k 8 12 0x19e45e7e25eb626617132a690927ac90b0f2a7264858974dbed4a44d07226fb227272ad5446df64fd560fe37b0cb1234459f69593e730f28f2ad2ed112e898ab13b41d2f3312e45cfd1b4da8644e16515411a35351e4f310a73992b1ee839ed2e0f66088f4b9f460a0e54d333ed2f450f2308399ec8b4b8ff556724ec5551687314693f46caf2ac308fe7b9575d157391569995e7b857b04cf459cc9f846cdce6234b10e6ad7f87b55a5d373d)
(br 154
(k 6 11 0x49e16a0b3d5b08d576df3f0f644d5463a371912e8d84baae7ed12ba1ec8d295a24cc71236a712e54cdc67c4e32f715b9ba7e45d414fe2625da321)
(br 82
(k 7 13 0x22c91b4cab31c910a9bfc61cdda645d378d88963ce46495669984539063d93e9718e558c21069bc652e7916e5792e598972725492f510c78cdbd1649c93aad1b3d85399f1923293b45862a6619a32711256b1e17132a642d07568b32ac8f44c5592ea70ab8994f5d8c847a5da2f71f6558fb4cd2e50d5351eba216699566111e5593e97688ab4495321)
(k 8 14 0x792c52114ef7237132427bcdc2a719899537b8c754ca9cde436d1a65b8ab3ec4ca5c939ec3eac55a12eb12ac4ba0f272dda3591379dab68593756e2634c358f2892beb8abb199ecc42bd366993f558cf13646b0507569333dcd36891345e3227a98ccd0b3dd131a685912a08d368c844693717d5a2268d6893744e633f4b88bd450b2aa83a6f5927ef793897217311078bc648cac5215487db3d0719e83b451915648ea28593f7bc9c4fe466796258642a92ad143ed212deadc5e261569fc4c9bd3c54e6e588a9cdcadcfe26fbaa91726e93c2cb198893c5c4de9e99bde3275)))))
(k 8 13 0xaf1933309f9bc6cfb0c98dcc4959374ee322d4c9504fb4666626e5ca248ba6e679cc4ed179ba824dccf536336f1378c96b038d9413eca08a091afb10ac9c0c6d034acf433e6e33c679ce8e504d19f95b2e5552c7199c93728246ae4ad465524dc67c66de4c53f2369fcdc2ccab25e8285ad428a9929d1798b264f130d352a7e4fd415752a2948d956c91332fa6ed35689bd044f93626e6ed3688a54fc9ba831b21655abaad216a0b462608f4bccd1f28a57d9eb69c4a7a822ad6b1865ac2e8a2d4d12c7418dcdc514a54dd562ae6615f67266ab4de36a71668d87fadf535567246d9f138cbdc6495daaa825553f9e95516aa2cdd4168861cfc9fd04344c3aaa82d35c8c31ee8da7f4114168ad49eb262615a6995e4dd2f5b2aa8bd3454d139e95554cfdf721)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem finish : ClosedState 218 (0x2001800000000000000000000000000, 0x2000000000000000000000001ffe000000000000000000000000000) :=
(br 130
(br 129
(br 143
(via 0x800602001800000000000000000000000000 0x2000000000000000000000001ffe000000000000000000000000000 part0)
(br 146
(via 0x4000602001800000000000000000000000000 0x2000000000000000000800001ffe000000000000000000000000000 part1)
(via 0x602001800000000000000000000000000 0x2000000000000000004800001ffe000000000000000000000000000 part2)))
(br 99
(br 140
(via 0x100402001808000000000000000000000000 0x2000000000000000000000201ffe000000000000000000000000000 part3)
(br 122
(via 0x406001808000000000000000000000000 0x2000000000000000000100201ffe000000000000000000000000000 part4)
(br 128
(via 0x502001808000000000000000000000000 0x2000000000000000000100205ffe000000000000000000000000000 part5)
(br 131
(via 0xc02001808000000000000000000000000 0x2000000000000000000100305ffe000000000000000000000000000 part6)
(via 0x402001808000000000000000000000000 0x2000000000000000000100b05ffe000000000000000000000000000 part7)))))
(br 89
(br 141
(via 0x200402001800020000000000000000000000 0x2000000000000000000000201ffe008000000000000000000000000 part8)
(via 0x402001800020000000000000000000000 0x2000000000000000000200201ffe008000000000000000000000000 part9))
(br 124
(via 0x412001800000000000000000000000000 0x2000000000000000000000201ffe008020000000000000000000000 part10)
(br 104
(br 141
(via 0x200402001900000000000000000000000000 0x2000000000000000000000211ffe008020000000000000000000000 part11)
(via 0x402001900000000000000000000000000 0x2000000000000000000200211ffe008020000000000000000000000 part12))
(br 94
(br 159
(via 0x8000000402001800400000000000000000000000 0x2000000000000000000000211ffe108020000000000000000000000 part13)
(via 0x402001800400000000000000000000000 0x2000000000000008000000211ffe108020000000000000000000000 part14))
(br 144
(via 0x1000402001800000000000000000000000000 0x2000000000000000000000211ffe108420000000000000000000000 part15)
(via 0x402001800000000000000000000000000 0x2000000000000000001000211ffe108420000000000000000000000 part16))))))))
(br 122
(br 88
(via 0x6001800010000000000000000000000 0x2000000000000000000000401ffe000000000000000000000000000 part17)
(br 100
(via 0x6001810000000000000000000000000 0x2000000000000000000000401ffe000010000000000000000000000 part18)
(br 82
(via 0x6001800000400000000000000000000 0x2000000000000000000000401ffe010010000000000000000000000 part19)
(br 124
(via 0x16001800000000000000000000000000 0x2000000000000000000000401ffe010010400000000000000000000 part20)
(br 76
(via 0x6001800000010000000000000000000 0x2000000000000000000000411ffe010010400000000000000000000 part21)
(via 0x6001800000000000000000000000000 0x2000000000000000000000411ffe010010410000000000000000000 part22))))))
(br 126
(br 140
(via 0x100042001800000000000000000000000000 0x2000000000000000000000405ffe000000000000000000000000000 part23)
(br 125
(via 0x62001800000000000000000000000000 0x2000000000000000000100405ffe000000000000000000000000000 part24)
(br 100
(via 0x42001810000000000000000000000000 0x2000000000000000000100425ffe000000000000000000000000000 part25)
(br 105
(via 0x42001a00000000000000000000000000 0x2000000000000000000100425ffe010000000000000000000000000 part26)
(via 0x42001800000000000000000000000000 0x2000000000000000000100425ffe210000000000000000000000000 part27)))))
(br 138
(br 140
(via 0x140002001800000000000000000000000000 0x2000000000000000000000445ffe000000000000000000000000000 part28)
(br 90
(via 0x40002001800040000000000000000000000 0x2000000000000000000100445ffe000000000000000000000000000 part29)
(br 105
(via 0x40002001a00000000000000000000000000 0x2000000000000000000100445ffe000040000000000000000000000 part30)
(br 145
(via 0x2040002001800000000000000000000000000 0x2000000000000000000100445ffe200040000000000000000000000 part31)
(br 125
(via 0x40022001800000000000000000000000000 0x2000000000000000002100445ffe200040000000000000000000000 part32)
(via 0x40002001800000000000000000000000000 0x2000000000000000002100465ffe200040000000000000000000000 part33))))))
(br 124
(br 102
(via 0x12001840000000000000000000000000 0x2000000000000000000040445ffe000000000000000000000000000 part34)
(br 98
(via 0x12001804000000000000000000000000 0x2000000000000000000040445ffe040000000000000000000000000 part35)
(via 0x12001800000000000000000000000000 0x2000000000000000000040445ffe044000000000000000000000000 part36)))
(br 128
(br 102
(via 0x102001840000000000000000000000000 0x2000000000000000000040455ffe000000000000000000000000000 part37)
(br 98
(via 0x102001804000000000000000000000000 0x2000000000000000000040455ffe040000000000000000000000000 part38)
(br 142
(via 0x400102001800000000000000000000000000 0x2000000000000000000040455ffe044000000000000000000000000 part39)
(via 0x102001800000000000000000000000000 0x2000000000000000000440455ffe044000000000000000000000000 part40))))
(br 132
(br 98
(via 0x1002001804000000000000000000000000 0x2000000000000000000040555ffe000000000000000000000000000 part41)
(br 102
(via 0x1002001840000000000000000000000000 0x2000000000000000000040555ffe004000000000000000000000000 part42)
(br 142
(via 0x401002001800000000000000000000000000 0x2000000000000000000040555ffe044000000000000000000000000 part43)
(via 0x1002001800000000000000000000000000 0x2000000000000000000440555ffe044000000000000000000000000 part44))))
(br 102
(via 0x2001840000000000000000000000000 0x2000000000000000000041555ffe000000000000000000000000000 part45)
(br 98
(via 0x2001804000000000000000000000000 0x2000000000000000000041555ffe040000000000000000000000000 part46)
(br 142
(via 0x400002001800000000000000000000000000 0x2000000000000000000041555ffe044000000000000000000000000 part47)
(via 0x2001800000000000000000000000000 0x2000000000000000000441555ffe044000000000000000000000000 part48)))))))))))

end OMA.W315FirstRed

open OMA.W315FirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro r h108 hp hmid e0 h3 h15
  refine closed_to 121 (by decide) [107] [] (by decide) (r_init := 0x2001800000000000000000000000000) (b_init := 0x2000000000000000000000001ffe000000000000000000000000000) ?_ ?_ finish r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl
    · exact e0
  · intro j hj; cases hj
