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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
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
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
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
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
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
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk


lemma via {s : Nat × Nat} (r b : Nat) (h : ClosedState 218 (r, b))
    (e : s = (r, b) := by decide +kernel) : ClosedState 218 s := by
  rw [e]
  exact h

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part0 : ClosedState 218 (0x200022001080020000000000000000000000, 0x2000000000000000000000001ffe920000000000000000000000000) :=
(br 126
(br 155
(k 6 10 0x8b0cda0a7a5ca634f26222c7fc9a6caf901a0c4c4c69a4f5319788499b014c43367a95a0d2444ccd26e6227b5757d5b9789315a54a1c9ea6c9eab6cd19b23a08ad24a56b34b9b293f35)
(br 83
(k 5 6 0x15747c4595e3c9932f095a58d530c9f8f9314f65f35)
(br 99
(k 6 10 0x1012241ecb147ab42e69e3b91244d1ea915a809159e8c3a59254453589962990a0c4cb154a7480a22949292b489a0a0a14b313283aa3c8b1ecf29526a22c4722677a98992a466abcc326b132567f0f)
(k 7 11 0x506625064a4452acd12b4b24aa925e4bd3d0958895b256833103b99662a927a50663159f9192334f545312b27925a9892d14b3137d34aca5a98a9f4125ec9a48cd4bc66d4497d6cadcf4adab4a08f2a48cdaa85d9ea54aa9613352f33ae66b57))))
(br 140
(k 7 11 0x9ac24525358992d4aeee26a9ec26af2f30eafaae456631f22a356d2356722b48aade9ccf4bda98b5455392d2294d514ab5b7cf4bda48274bd82cac439aa2b53d8a9773527a6a93d2ed6a2ed7b49848bd3552b20b5fa2d1c9689ece52d6389ca9a5ec549cadf3d4b497d5c9ca9a9ea5ac7a48c72debda9a5e95297d1e574f)
(br 84
(br 86
(k 5 8 0x405114543e9221425a9fd0e495151f49163c4c1ec8f6386d43b3488a023e64a31e2aaf)
(k 7 14 0x1945094b052024ae0a7cad42247d1968231c87908774dc57a1c43b1d4247c4da57474de4a7c8c9504a09474dd2b9cc1464a8325808b540461abf313e44dc844ae030516a98cd62226226e6a870ca509dc4394f4accf471414d51e43913a38b9a7b1e2acd2428a913226cd4554251d153e64a44515989372849528e9ba9461a26b580cb44b5356692d4d4b988889c960a9d))
(br 77
(k 7 12 0x19aa18ad245291591c043e68a969093e5aa4ad219297758e0a1ab0913e2e48f0519a82c46da243113e47cb5466c944fd763fc16be4f466c4466be45d99b059acdc355495d8d52b4fe414b13346a93a66a848999aad0ff013bd1c9aa0a2b47d428c264869184de2b43357256cd4f20de9ab5442901444b1cdd7729b3516142d507d42a94428a13e5358aab4fe87)
(br 154
(br 63
(k 5 9 0x11142461a12d504be7b1325ac39b8a54268f051139ea8f151aa4de2648889c554a31d5ead)
(k 7 12 0x66c15092631510922b3d5a864a2a82a848aa559a4557a4a55b59067668678990e17aa757a4c6693a5685692acd7c8cd2e62ad51639b8b924a5c87750aae53b0c7c93a1429d3b9159e8774554f13084b35123367a44509456ae8733915142cd0a14f60a9d13a45542d522284a2aad638284913b97c529724a90956a1d7663))
(k 5 7 0x4f490c9461a26a3aaeb50f94e942d51214064a21daaad))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part1 : ClosedState 218 (0x22001080020000000000000000000000, 0x2000000000000000000200001ffe920000000000000000000000000) :=
(br 135
(br 99
(br 140
(k 6 8 0x4d4a0852a74d59abd49acc49aa5a52e622c612354aea6a54ab49c9529d89d1c3f6921ab4b9a856c56433b)
(k 7 11 0x284952b42555b152128ab543354244d5a14a6ac5490bd6e221ca5274a66322aa989cbd6b60af56c5492bd696454f521c4322a7aa2e7619a61a7645cb422e13259bc2c12b25668cd4b5f22933f2973115b1315b3b8aaa433622588a589da0c9429331529632d0a55697329ad8a9294b93d6e22a48acf4cd19b37299254a52d25a2c5ea5693115e8144512831352966288994294ad94a5a449e52afd))
(br 155
(k 7 11 0x16a5e9ab511315265a92c2c26d0b5e9256a8871027f668d54f87f09f3fa5f3d19aad5acd4494b927a96b36424b5314ec5cb366b1107f4245693a54c4daa5e84093a9b15a4a93b3542d9af924aa084eab4a0a552525eb925eab8895049fb1cc66a24b5d52ccd19aada9731262a0c4e7e334a520497a83312822ed029525e94ae692fd)
(br 92
(k 7 12 0x8a8cd7e9eb1f46490a333b1172f12f44e323351154d1c14b198a9aa42c9b7a8f52e8712a4fa42c88aa49b6693149529253110854c54b490a61952a97cd5fa872224657a6a8529aa5ec662a294d5275ea355524bc52ca5357ea9c849aa24266aa5198a9eb07)
(br 78
(k 7 11 0x4d4fd2849aa42f50fd2fcc49d953191354e5ea66c7c89ac6334e23f89da27398c9534726a978f5335133e68e26caf24a7cb3492906f526a978f5464fd9c89b2a519a3c4ea67714b4464226ca97c89b7ac1c3188893e327e952a7)
(br 106
(k 7 14 0x30c92c24cd1579883fcc4cd262ad8a8a515b312ea96c4e324952d25b194c456d44a77a8a52b4a0c65254c4cd84cd41dcfe85898a4b3542e1223e989679ea1c777e8c32cf134962b3f13d3d48b1fc992d4954b43fab421d314ab366a254a18584ab3552f9)
(k 7 14 0x29496a6a9eadacd44c5367a8593683a5485c94aba729692d89c649689566be442976969255e892cd485a949b66c24428a7254495133b9fe6a4b4588af66c9443c4c954d8a5c96162734d4b496cd632f51419291f2a25450f2fb391f466aefd12a899079daaa92a32989152329ecec9e92d8cc4c92c256a2ed2545498a127741d5a15a650ad84d9c989dc9da629aa9dfb29))))))
(br 99
(br 131
(k 6 9 0x213231ea84cec2859aaf20a33523247059084a9633b8aaa43d511ab915bd8c39b888d2c284af4c52da5c56770b1626a95a84a5a4864719)
(br 155
(k 7 10 0x28b0512a4d603131358293520d9b110a9668f989a022749a88f21d52cd82c8420a92b353a5689d6a90513a5287150b366a2b4cd19a8985c24334b913244c264a15ab141646254b942d414d6221ab352833f2a6224656a93fa09633126a568a5a99aa58cb626fd)
(br 163
(k 6 11 0xa90c3a5c64828952859a4ee7e53d3b9690522c80cb66a2972d8cc54668494fecd4166a41633090d58490953e0a29f15548929aa82c2633231314e5359f8cd2b433512a7cd49dc661313)
(br 133
(k 7 13 0xcd19a44ada2c682fd0b9286c2335ea44c9515e4756c546688925454ab5fa828bb5246697741122a0ce5ea4d541808ad3d4a12aa951eb498a8aaab49519b0188cb4528a11164ab26028885092acd2623245d89ab62a10aa12749582c841e5fa1fa96bd6932910a829ea3d91e45921414955787723d864c5492e466c24b396266bd496c46772b)
(k 7 12 0xbb282cd1ea66986a0c84569614e5ea80cb49e95a4065b15202505254060a4ed7b4d62aa926226a88b349abd6435109db0aa24aa769a89d26495a0844cd51115a44513419884cd043d68339282444caa996bf4829aa4548aa03412128099ad59a94f19250a1c7719a5c95192c4492c1489c05523545c8b9abac48992a2269580a4b417ec8c30cd527661ac4cd25a4959b1112a5ca8aa7c15532b)))))
(br 87
(br 131
(k 6 10 0x254929eb0b544a92771914582a327a90b4662a466135315348d3bb1ca494a561f2cd3d4989eb4b15291d8e42136cd84a742334b58e0a7a895c2d198aa12b9)
(br 83
(k 5 8 0x1eb192a4fd135324a54a63254d2c9685c9c62a548a9274b97e9151922e62afd2a6c71f)
(br 171
(k 6 11 0x12b48c90a7a6686696a8726d2a335eb1f1ea848b580cbc9784abd45ac563e3d426a957acbe335313188852bd632246cd848a97e93952ca921288b34ee9d232455527ea5e3f45d1c47ec450eb9)
(k 7 11 0x11520a5493d4a5fa8ad4d4b17a6694a548fd2a53a13a9b2728abf4a994cfc5ca5222b2912ab97e88a9fa50ae5523348097315172a9186a9bf44a5fb3fb1a961fa82ca466a0b210f52b6525c9527ea332f20a968b9548cd2a5fa0cd444cafdb1c7eee87))))
(br 93
(br 131
(k 5 8 0x26cf54648fc5448ea28cc241055cd2e5e19ab99185cc14a8c266f2125290a12f9)
(br 155
(k 7 10 0x12a50c4c2f6269ac0489a6b1126a12acd2e62213f4db360b21172a793e247495bc2baa73f19a6a8b13555a7fa889690594cfc8297a96d261644c88a534f20a4399a3546aab46aa82cd3fd8c2455a44c874ccfe6b0923e89913594d527c8499a899fc94a2289d2c88d5e6a4bc3ecb52910babc7e92fd)
(br 163
(k 7 10 0x19c98d7c438fe284b933cd49a8fe4d4f34b14baf8d52975f98a6b3f1726a8b944cad5495355c3bcfd368cc7c54a3323246355238aa228ccb49493f2a3314a53617a56b546699e6a8c843a6d352931997a4709)
(k 7 12 0x3f4a494992a432f10589a224b55229481405312031f2132920b21446173f08ad4c778f826d73154049a9369095b1322a85bd49e8d56695a2666a4852985c248094192892a03156a9091c652779fd9c859fa1371f48e2a4062223f156a91945662465ea3d453cce1c4d512a678fc543396297bf57357))))
(br 155
(k 6 9 0x2649542c50ac67f0c29c837a3d9a9b0a9a59111facd1fa91c26c62631148e9e2234f19298ce5234d9dc8fa025053588a124845ac26a64443fc2696858fd4264687)
(k 7 11 0x2c71f2228590b4ad3cbb91f22a88a56774711f7e952334f548ec627567a7891bd49ca47251427111f014d9dc4f51f80a4a404f5a28fd2232522b314248a94f4c4bbd2616f59494949498c55aa222cd1c4354e2428da9b2a44a90a98a3e97a462951f4bd233c89537bf57287))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part2 : ClosedState 218 (0x22001080000100000000000000000000, 0x2000000000000000000000001ffe920020000000000000000000000) :=
(br 124
(br 86
(k 6 11 0x26c4d85493e9b8d9fc499064f9521dca93e9223d515305369721e43e2a8482466a9789b1c494570ee83a3d1b4daec25d764d93a11a3fc558eaf)
(br 90
(k 7 12 0x41c54a9e19d3e19d1f1b25b0f2ec31952972528d9074eabc23694c548dc94fa46d3b1310a3ea2a9689bc96160974ec966b0912e4b61e5d92d153aea5b212430909d90c3c53896a1d1e94c55a62ec972bc5ae525b54d9ca0447892a5a870ca979bd6616f5)
(k 7 13 0x2ec42c7147a5d1323e8d84daecc184a348a8952161e60887b4c959a91a31c7f0fa46a2c9b10b2e936975888d11a7b1a64685d4aa0c8b26c20c7d235029aca4459a62268322d1ac75782e9368d0954ba0e5723e8992e2669583a3c85a2646b1d76f50a9898858490f21ed32346390f44c43b0c7b1e90b34d2eaf02be165d4b90ab17aa741c51b12987a368ab4c41e5aa9618f544d82d5)))
(br 84
(br 130
(k 7 10 0x4b96a25d2ac32bc1d5865a9b431eba405259691330cff5a9f43fd7657863a1ca718f353fd864fcc72bc8cc4c24c8b2bcc7a7db5728d1722e47d7fa2692a7421c77459363f8b94b86a93a7fa5d861dd0744c4393a7fb0c3ba2c379073da6d5e11ba7a1d8ecd)
(k 7 11 0x899f42bc3da1d922bd1aad0c3269722367fabcc764863c4c95282b946b345a9250ea4d27e8794e4dc4c29e268d619135c90f16a8b0ca38a3e87949b8a5c4bb1c7f66b548aa6a2bd1515e638af92b359301))
(br 99
(br 93
(br 130
(k 6 11 0x8b1377aa7c41d236692341dfe3349ca4735899fc09723eef2d4266e424cd0da3f99b613d67e52496cde270b13e3fcfe30d1e8d2266193e41d1f19)
(k 7 14 0x2c44aa350b20e2f88da7a7c1dd192551385a5c83a168488d2c5fe2c48d42e267f16235a4a42485c4c8aa127d244ff4b91ead09ebfd4f1de6a46a1612a8d478712270b4b84e66aa7a8f1348cfe27e9bc2c47ab64688d3fcd61250d0b216a580b344647f1d5924a5210ff51e267f1254a4ba4fc2c56c65624644aa270b0b18989fc4e167f5281ae267f21e8ca429f10b41d8689a3d1af5))
(br 97
(br 130
(k 6 10 0x10127e27ca78d8859b98c16e361b52a27d828d272255134a49691b21a483ba5c9f23e562734913f099b93783c2c272a78d9214e6564ba0f19)
(br 102
(k 5 6 0x10f485094544690b4ba949f895389074690e4d489a128aa3506af)
(k 7 12 0x17c9c8cea725a95242850fa42ca489a124850913f0f6989544e164b47d8ca944b6268ca424a84396c43a74879b6961746d3092142a34909213089d1c52e42ac48591a11a699ac63539212553e12b4d4850b51c56686a7a7707478909626334d2e2270b464368fb2910ab1113338953690a8d7ac5425e322747923285a5e5a8089114f1321e2ad5)))
(br 105
(k 7 11 0xa391e4fc253b2bc2352a2bd0e0be3ea2c970be53a1562424a9a0e4bbfd4f35841abd5b1510e21e760fab12b5fe80b548c85d2047527c8d4a89d234af4390f454c19e84f93a810ad4fa9441e728aa3642f5)
(br 65
(br 140
(k 6 10 0xc92c4589f490887a9f135788f58a34469629d08d84a0e2732b7f8c1426270510e48490bd51a58ab47f92b4d5ead5)
(k 7 16 0x1210cd5c921569162c49f57983154043a93a578912bd5a4f9156a884a26f51923a93ead31cd43a93e334829d49f57913243050ff3e99a57c541b59b09589fc3ba562890710a262d8e22e962255726a8af569292e20baaf4a8af3fc549aa420baaf2c52b0f2a29482e95b2d9a8a72be43137a9152428a8b99ab36121073fd5e7f1ea5ca5489b060a8d))
(br 102
(k 6 8 0x324812343ba12991743894c41d3726f258591a06d8ace48ac8cfeb12161c49a90b0b408456730b5891ab9)
(k 7 15 0x18c7f0fe9f0da3e8feb103b8be3eac4952e90a0ff2ec842fa55828d2761218ccee1e2b2b39633b83c2c3046b2151a2c4a51724d5230e2951fcb6b062a304c242a35fe464b142c608c28d84c1457535858c9294b14a90b428c14647f20a8514a95368c110ab13e9392545392a5d1212562a712151af52322e5fe8488d2c5ea9d22a829197a85d3fd0521e8cbd562d5))))))
(br 79
(br 154
(k 7 10 0x4a50511a40aec34d02b52b461b545788b2bd1ab91ea8290930cf5409aa2d46d5ca5c9692b4b4ad8481b52eb927a85a1ebb7a8c32e41748d848f596aec5a9865cc6e0b3708521e122343691a675c86319d86a7)
(k 7 10 0x45485a5d370634b90757d2c23e9729e2a24b3784b4c339371b9364dda64b9292e50757ccc13d82c266f1b212102a52e4ad928a54a494ced3111ab98a8b92c4409734117656a5a9e8bb8392b41e2b297a8b946c4ba0ea526c52a7e26e6e4fc5d8ff3746c242ed1e26e5a46bd60b21))
(br 74
(br 149
(k 7 12 0x8ca36d519ab508d8d9a62428ab4e0eb922a4d4465aa4e96ad37a939405159d9013d51919dfea708cbd51553b0c19b1b3b8235724e9fe670ce235724a5054e9ff074185c9ff0711aa745abc8a9334566a30caf3fc57cce324c4f530cb3ced33106af8588cbfcfe3552942d012524095e2057258c55a697)
(k 7 13 0x4f48590b64b34235021773d1028d30cb17fa522656a14a46c1d722bcb50ee9abfd072e59b151fe3fe0e2ed1f293238cc14828bb2bcfe1c461abcb914a19d32bb9a8409629d4b632174c12833d26aa0a525acb49d69821c7741d0645abc1fcae41cce4788f3baed1af5))
(br 102
(k 7 11 0x5893264a6c48e0a8d0b99fc2c8590b2357248cff1727f91f153d56211b0726aff57e1c858ff5891ab692b1625dcdc5dc1dea23c47c1cff8a8ff0e33780dc43264a9a84dd2525829258088d2c4b5172af7acbc4e9fe2ee0e2d44c8e27faee6e7f)
(k 7 13 0x6d1fe5d2c50b0a49953d649623fe5240919305728d2168c9fe2ecc12e4a4a330946c144a4ba2e65e588c12e45d428a1c548522a42ae49b972bb46bd48a95e5353d2bc87848a54b42c62b3d7f97234d192524660a6d7aad43d5720e242bd56221c25dea812c56a9d)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part3 : ClosedState 218 (0x22001088100000000000000000000000, 0x2000000000000000000000001ffe920020100000000000000000000) :=
(br 126
(br 155
(k 6 12 0x1628320a2c69ca2e7e27e6b230426baa52553556a9e254b17aa0b290955e880a554a9485158a0b2511627e6a29c8b27e931b)
(k 7 11 0x40b0ca5414b14d49aa933124a45a9ea491119b612b66b1b0b14594e25c5891aa741c8c21cca468cd5684a962f51a6ad948bd2c432b0c5e94a8290558c962653cd330c69986872bc9f09f4383c91b29a795e8b8d844d094ed62971159d915a7a7c2948d32895448853344ac569e8b91cfc2f4b1aca9a52c32cfe228d9312f4b1929133348ddc498a22959a85493f52eba9aa4aad14a9dc66530f))
(br 122
(k 7 11 0x5252b15b670f6459773f117370d383a0b25135576968295d58c649f86693b052c64a496262949d256b144e330911a204b8a834b44e6a334a52828cac64b0f109588952264ad0420632124ad4aac51a11ab166c548ca6a3a8479164392ed3529621a6a55699a25699c1483a7f295049c95b351fe9fa663fd3f94a824ed339a99c8aa0ea090f9ad0d1b21)
(br 130
(br 131
(k 6 10 0x5b51148d2511a858af4e8bd29454a769f190adc66469b9522f6b248d337f8a966c84a29fea794f8c8578a712aaf69953453365715)
(k 7 10 0x28f2548c4ea4a9190b9b89d9a8a5274d32529bc2ca7611526990b20c9ad1cbe34d5e20c41a7c85a3c23c9f8dcdd864d4a97fcac9ba669c92b8aa469a847a531b30d523052b09d4795f1b69d3c919114e6668d8bd2944ba761223ca5274a9a789ca96838988b4a4a794f4ece49a97a8dc4c1068d2767323282a48b0d9539a58978488b8dcadff19))
(br 102
(k 6 9 0xad4bc5490a4a80a1225656a5e2b0b07912b4ad06228acd440429a560db3f32c449d4b91ea915258a128d)
(br 138
(k 7 10 0x44c88a54b10c14a9191950e589f42888f11e954096242845a551360a344392a254ea2371913e84c2ca39fe53b4d6211e4852ad35291b26b13254a0c8490a324aac51aad1869d9fe25c9f2790b34c8d12e40a467f91f19589014c456a0f4125683c845888a1ff4d206431915e4592f0b1624095a8d4a846cd44d50f57c64a7b0e26bd)
(k 6 9 0x99a169544cb6ac3212aa8cc04406270927e2c5078c9598790b28aad13fa2a275525683832d155b4190832c8432a32b1232103199090b89af612565094860325))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part4 : ClosedState 218 (0x22001080100000000000000000000000, 0x2000000000000000000000001ffe928020100000000000000000000) :=
(br 94
(br 131
(k 7 11 0x90a32a793f1528288a4253e330513b8ca172514f8ca4a8883fe9626c8f54c16421632584858a42256569b26290a56938ab4c9294552d414bd2524288a3292888a9f193ccce0a1a7258493348525079418913d9375322c1e5269f13649a868593f2b8aabc1a7094664a4c4a9cee2b0f)
(br 83
(br 135
(k 5 8 0x44d21464d51132c537251219ac4492a322a298cbe6afd15e3d92622d3648458bfd3144e3315)
(k 7 11 0x1533fc9296111aad90cdc7ea32416432f135236128acac318ff4982eab5193d9052c53626cff95905256829a5450e28289d9c5624163f192332f45ccc809198a88cc55623f53382a264153311a4dc24498f645bf65e25699c144993645c55feaf26e3395e2233509f9abf6a227c8296233a57474de4a1fe672223390a848699093c339ac359622c5fe8d0fd21298c64e6578637f9e5171b))
(br 155
(k 7 11 0xe64fa6c47d21446668793e8b0b148536d31364fc930f29f87897a42936991ca29134866a5f54d4d64a4844d9a65064295c94859864fcd6222273526a66c94aa8854695592c860242c9b2c2469524dc84a1a17338290f4250508b8793f80a0b1f1099fc8c4da6b112624fe9687c4dfa97)
(br 163
(br 75
(br 135
(k 5 8 0x89aa48d1628995a8324a98a1288a2a54e324713a849169b)
(k 7 11 0x13b4bc8293110e269193148e233f26297d2c92a8a8291a415314bc92c8dfa44e6a49498a6a9dc644788b8ccbc4651e46cae9624b2f25e8292558cada7092328997b58c26ef73f8f8fd9182c5a6a5d345b95c547f93b3fd064bccd415234d888a6c95a3288a4b054bc5e2233b2120bc5b8a8b1888952c6329bb3826d9a4ae0a4a96315444117052c4b69dc651f33))
(k 4 7 0x14f3fe0a23d9aa908f8d91987a74c3))
(br 75
(br 135
(k 6 9 0x9fdfc90a3297d5c8492f485196192f89d9c6a95a26aad27689c65fa831317e93527f25889318a897b5525455358c91c8a8de3d909279169b)
(br 127
(k 5 7 0x8d30d1126b0523291a570913548e1288ccc698abcec8b4d921569234ee3315)
(br 143
(k 7 10 0x9fc9535042a6eb22232b54c1410b5510a8d9aa0b0120b191364acad15a95a566a1377b2f7534ed2b6993b55e33152629d8accd531ab92310569af6356469b262aca2282a2689226ad9fbf458a2a829197e8c615b634ec319cd1e485114146ac653733)
(br 151
(k 6 9 0x1352631322698c8caba97192969f87d24e2657482d5e3252d3f2ae2769719127139a8929fa9acfe470921282a464d53b8cccc4d612263358c93524c50c854d923b0d160b21)
(k 7 11 0x292a90c3a2d0c9ac044066a5849aab62b1322a889095142e95944bf44295b1589cc44266a4d62282a83250a1a6acd8a9614450990a0a2132115b1522290a2b3b24292a6ecf3315e898af1ad164253b44c63419215048d2c482961414b184b5537231214260a3552a2aab0a2a91c1482c268b2b12184a0a26d3b8a882c86164d5114949a8f24d51b2122a908fd92dde26414a6ab29dc5509446568f)))))
(k 6 8 0x51214792368791b34cd6a90be41a74c312154d2a4989d24d2b3d93b4cc5ee3e4f21e3f5158fd4c44a9f3f22a66cad06af))))))
(br 84
(br 126
(k 7 11 0xcd4094a556225114e5792e14b314065e354a54a994336e288c14328cdb092f46d4f22d612b522116651264f92e1951657946622be028d08da674f4995e4f91e43c4da2caf15a48a028d4391311a8b9b86ace5252e3354a4488919494a455ab3140432aab114152f3f)
(br 130
(k 6 11 0xaf1948914e5792e12e8b34cafaecac14f1bb688b40919488af808af06b45a06428d13f4ad573390e21d1622d3621d0726d5e4847f95f2b26d2ecd2aa928446aa124ca9294441a0895a33453fe429d)
(k 7 13 0x8792b41e43111334aca5cfd130ca3a8d2a0c8622ad12194a224a8872554a4444a90ea53e89ac8443a9495468954ad2112a750af46d3f8992a90a355b1526a80907454a0c94458ce3292e5a84bad54116b014c62a59449916b592cfc92cac206824950b5acd622cd0a0cfd5a2451a234ad89834a5d0f12e3291b31097a2d059ad5)))
(br 79
(br 149
(k 6 10 0x9b4dc85937074fc97a6f1b12982936859051271546a22a5abc8887d28a9d829864153b30d1a30e164250b52e5e8fa6e97)
(br 144
(k 7 11 0xaf16252a5c8c887c6507529070a7388d23aab622b50ad4d9418c90f4666a4dd0717647d0f4b8bb9b94f355051af508ca54a54b94e2ee0e204af25c838974de6a41d264f26b41116a7469373d53f2331b20eaf07b9fa6e1c506974ec149d9ea13b87c649b3d42530f5292707468af1195894a46a5d5b15)
(k 7 11 0x8d359373f52c4551f41abc82a128a9fabb2127ac3c88a622b62a929094164622b59415632b3338f95348c84a334b0ad84a333397897c24498f646495298d6f587a5c4152f8d83d51a5acbe1ea72124454f222ada58ad2ed053f67e3f488a554b16b2f878b0bf5114163737)))
(br 144
(br 69
(br 102
(k 6 9 0x95c4444cd50b0d68d0328a63fd1a9738abc888ea24d1a9d10b4b835a5d1ab10de8888512e8890a654088358883a0440a6a379c51a9b)
(k 7 11 0x4648a92e494d23a94ab513552bd43590a3390e53a0e20f2907142e33355a84920e932329bcd483a6e50e9b2326a2bd2626e7e9bc2495a0e4e52b4fd374d9234ae32ff82835ce48526a712c44d4b138935204b142df5ea8d2222534327f6f10e9fa6e83a4cb0a4a26e7e9bc244d92b47e32ff8287509a93ce28d0d246a944bac5ea9d))
(k 7 13 0x5d8af4fd2e20f0b5ac4423d4a26c4bcac94a9aa0c1d1a23446abc46487c2d4a5886f46a5c6988724c8f5d8752355f0756c542b54a12ead4656250419d2e57ce4ad46bd45d8ff4b92b464ff578c11367919c3fd063a8be24d231d44e652499372b838890ba732ec7543abc959ea4d923294f53fc929746855d264789343b4c34d0e49abc6728a33a5d3b0515e25d764d8812d66a41c2066af54051acd))
(k 7 12 0x8d335370711e2b4b14c62ad31a6670f53351a499a6415252171108d568d333c560eaf04d99b37858929aa98a6d1f8c8cd88905234d32230b23c4c4ad2c5a630d1a47858bd5374719a7ac7e2a9715f1b)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part5 : ClosedState 218 (0x22001080004000000000000000000000, 0x2000000000000000000000001ffe920120100000000000000000000) :=
(br 124
(br 93
(br 99
(k 6 8 0x1c485c942449738a02cd115484e292bd43d4cd90935988a9222a0a464a4549aa4b1ba39153d53525e1f13)
(k 7 14 0x26c6313d3f174479e4b51365aa4c8dc44195334995e43d0144d252271524b0921e7a89384ca50f67286858fe499354555e47deb5712987a2284a3624b1b2264a8e2d54d8a925454cfd1e43d292264b59b1b22a9ea4a1e4d24891b669ea6d26292cccef4712584a2640496a1f3121ef524b096a846c4c369333ba6d1e971318f90992890bd499c965307))
(br 77
(k 6 10 0x44d15444899ea4e9ab7b13585a2a2c74784a224726a97a6e8a8734d61224b3788ccc4b535669ea9492d4d4953d53b0f10724ac94eabc163090c92c68e9fc4e4a9689fa6b138a8732bd9b1b)
(br 73
(k 6 10 0x871ea4dc7766838952a715277899cc7f26a1830f455ea669370c6548ee9d0b54ecfe2697125899150e73566c6c2794e29e362a49741d3aaf)
(br 65
(k 7 12 0x115486267f0e642a343f8734558e0e68ab1d357aa7c4689689889c550f39a9c4d4e20e70f3f896cdc9d8587f4d494c54439294dd1f25a6b0b7a894a56f535488a66ab911879595ad4b2233b21e7f0b12227ce6112b543cd6124d54747c9a9ea50e4a4d62b3f131a18951fe6b0f89a5c1dd073349720e7f1c53a1fc89a358eaf)
(k 7 14 0x1473990b41deb25404888798a92a8088fc9463c5490a626a93a3992b0f7a87d3547327e97a1725848878ee5aa74730f551e7e8f89a5c25cc7858c79a896a4ac721f357aa7c389138d90f549134b879234f563a9c4b90f63854a649132497234ee2348aaa54eaf)))))
(br 94
(br 126
(k 7 12 0x97a6c87ceca58f30912e25f3187c4c2ecd398d141dda65d83c8de734b93f53266255a654d768f0952632f4d92f539094f88f27ea71b0a56991313644a3d2f3f26a929622ed4ac725e254a78d841a558eaf)
(br 128
(k 7 12 0x1373549b94f1b25a8a97663a36a51aa5292169cec8da7e24ca51cc9b12ebb46e5e25e9fc944d9a611b375d98f3590c2491a36b3a7634d1912e8d0a54b98e5d86948cb49ea5b1b4a9192548ca949fa77151764d8bb25d1b3590bfc7f89acb66e4dc8d2229a9fe4d66f2d4567e23c90a5ab39dc479fe975d90b25c8aa5a836392d8dc4c47cee2348fcb43ba7f154a8a759e26454a78d8831ed8eaf)
(br 132
(k 7 11 0x44d111d50b04b9773790b4d1925e359064852f26f13858918ca94968f25889b42e260f252e572d8cb548c94d4c5624ae7a163195393f89c549ba2622653cbd261cc9b123136a89b89bc6d26acd6c24d232f9e83fd26918ccd427e64cc496a329197887a5e91a6d1942e2610f4bce64bd5ed325f0b1922665a9b466420e69727c8791132a5f0b0751b52e698ca9b12e48c656325)
(br 136
(k 6 11 0x8dcf4b12321e5a64d9354fd6718f2185a94564a99089294e892444f922832558e31c87a9e36af26e27e9acde5a14e63cd637130ea4652a4862aff)
(k 7 12 0x25d62d546c69885a5c914798e8da9455e42090a628c9a49141a558e8dabc465aa4fd0f46e8e46c8dabd4e13542e7e8f4b8970af9aa328363c4c6994334ea634e7e1c4c93a8389933f8793d27a4aa366a2ae3aabb31136b10793888d48cd632106af2ec4ec95acb4c4d93b4b91f194d4a924c4ee62a68712a66a8d262acac642ff)))))
(br 84
(br 126
(k 5 7 0x10f4fc43abc46a622548757aec46a2257b1c64821d931b23e6a46d8ecd)
(br 128
(k 6 9 0x177134449da5608d9abfece1773531e262bcc70872bd1a64cd643152428d91b31d5f2523646c7fcad5e46d8e10eaf31d92cd)
(br 136
(k 7 14 0x4552524ac714e7fcd46496a952c24fe4a49676455ff2127e4b64b131079289525628a9d8da5d2d67e87c95134b9214544e92f3527f2544d5e485154d51324296a6b3727e8795f252563dcc52628a1c66a1fe4a9d23c43c6d36cd)
(k 7 10 0x46464cc4a749446869a369b649311d48d3268248a542bd1bb088dc668251e621dcc90ee6495f3125e7e11e991d48d63c4c8d98e85885b266a6a8c71924acd682cd0c7262ff9f88f25da63253624b4118e556828d09b7fb24b0ca55e18e57b259b21))))
(br 79
(br 99
(k 7 14 0x12945499b5490c444b66f35243232467d11a8c93f43dfa0ea6acfd4f3d8832362a8713f4547922a690c23f8b6278f27e9d49a9fa8d4188ac1ce609e833dabc9496220f2990843dab5910f46c866af50c64452143ce6a5)
(k 6 11 0x1376992f0910b34c83abe224456252c949892957c5422ad39491948d6223d4af51ea4d94a26cf541cfe29449b4d2e0834ea5d0757cac5392e25b2144501438419cc9d06141a5d5f35))
(br 99
(br 93
(k 7 12 0x791623ca5442d194d54a294f237a4436a423ca642c4e69087a9cd2a484957f86b89a34448f2368791bc7aa2a8d4888d4a8464de9125448a34571b4d6871214d480a6f0b3f519259094dd0e2446d2223e93751d6226e7f5294c1c48d9f8fd2366e6b8984708e91c65fe97222196428aa36252692c5fa2c6322df13115899137acfe1683890c2490c4d1a8f)
(br 87
(k 7 10 0x10708d4ed2b0f14a4e91a5b0fd1fa66a7487648fd244c9348fd274ea4d4874844d62690bd4fd0fd609414c489a1ef530a551a8329690892c459a3fc669218ac3c66d3c438229c4fd669dd324891a2347a9e54e7b)
(br 83
(k 7 12 0x8892183a1e6b10a4b21e0912664b37849414c5377a9cc58a22254256bab14861f3b1124e87ec4d214c925455193f5211fb131faf50918cbfd62162ff1357aa2b132151a830b1484e64ec73425150fd4a91a9aa430f41dea4b53b12d9dc852b46c8ad0c6a93335235fe7b)
(br 71
(k 7 11 0x66c449fc550922639c84455ab350d26a96283c64289324b5194a4d225562fd0fa44c90c24e642a34234a59e87346439a94914052a14af52127ac1c7acfe42d327a9089d9fc9abf59a4851542dea26b094449aa13192963f91b2b26a66c6e8e2570924a90bd60e7b)
(br 61
(k 7 11 0xd33f485a23631fa9a89ac552185a1288cec4548d42c85c44ba8709613c634387316295bd4a658cef471357a8479d884a329491a426225d4384739c3c808c64694b8c9a64442ab3f9dc542566b0f13525b2187c648e4847d26acd2329ac3ceeff)
(k 7 13 0x10f4544459a7ac849d93751e26455fe44c669ea9e931898e70913b88925399eb21a89fc334ea335151c53221280a2a876acd443cff6a9093d43d4c688c3c84bfd63190cd426464ca52334254cd9fc4e220454399a999abf4262a57ea0224ab1849254d4aca9642494a5888b120c7312a575633ba388abd53b9f841c55110b141cedfed3))))))
(br 149
(k 6 9 0x52922237154db4c588d5488d311569ced4a6691525a4ebd4989eac133536465214fd337fa5c3a91a2350629d26af)
(k 7 14 0x57c9464b34ac9599aa828394116a27b014693da0a64a50fe6994ec92769fa7a98a82acac5fe34c2952f3f4790f94c544ec9fa6aff8a86916a71668a741c8fa7f4514166cde4b110794d87f0fe9323da64b52324d1a2ec4b4937f91e8d9a8995654a234a1c545668707286b5949434644da32831764ba3562f5)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part6 : ClosedState 218 (0x22001080000000000000000000000000, 0x2000000000000000000000001ffe920124100000000000000000000) :=
(br 83
(br 122
(br 99
(k 7 12 0x464465029525243d379a93b7cc844d5fe26a94d2e8e9bc4c9bc14234ff44d0f4190743cf6af1160d7131e447a543c87323c794acc4204891e5a64d48546a332161a9482a26c913a52852c861e10264a562a4cd1313b4ae9aa50f652a26c925699c163244d377eb04959471aaff96841a2d3344c98a770f25696bfcfa11548a0c3c92e7b0ff1c6328b2151a4c489cddfab1)
(br 79
(k 6 8 0x7914a3f506b1232b51627c841a766b0f08552897c6418e6a7cc3d3a4548abe4529052953b216088fc149da5e9bcac87be56ad3)
(br 124
(k 6 11 0x9722cb11922750645926af08b1cc60a761e2c425c7940962951928d2755e9b01c53a952bd873516a2d612097c153ac1081416ba9cad6422a2b50d527672c113919d6a60c861e3049ea5a90c3e2ad3)
(k 7 11 0x4d4d3163191674e5318f953354609924b9a64dd1e33330d34790794c541b48d1752e57834c153a34c3c902a51a6996092925a94a356a12d4ba6c8d589154e497a9439a730513b1923442a5a1ed3a4149b4654ac113646ac51721))))
(br 126
(k 7 13 0x12540519192879094b9169b0c94592e4fa944bd3149636c327697854cbe36af1864249da2683918c344e36495152348518298a94ac9412355e89a6227c8d52a541949d9bd11232444caa5988954a64b5d87892a62a544c8da1289d266ec712540455d2f98895878954592e9b2628093ea521e4c51b97abd7a294af6391f4bc9788dc7d2f3b8974d9114c49f9ea5497c058735)
(br 90
(br 127
(k 6 11 0x1010b13061e8dc646a91b351354a8af1128d808419263dd9d132764ed539aa5b0f096d2d3945c6e33211114a91b809212543dabc45c6e332b08b8d93587895c6e02a9)
(k 7 12 0x43c972344fb4c1f57a9292a7c9213e6524e8269c48d1164bd264052122d1a95115468458f71922a8d83a5ebd20292a0ef9a2abc4d4a54492d8093513b0526b2d8c91a4648ca767d4053e40439a2a4ba368795f1911280a357a13b357cc249b8a92f435633093e61e5bc6726a97a3e1f4cf538d95f13))
(br 106
(br 88
(k 5 7 0x13163a9513232ff2368c8c789c146992514d3ec658e4657b09)
(k 7 12 0x4550120a8d92a4bcac82aa484a2a44c4e8d34acf61e44e36f911b42515405198992a4660a232465ff051128cc4d52c722a2548d8da1e1171b4d842cf48dc5496a6654637057f91926c8d0a0a7633058486f2128cc3c8c89d43d37318d62750639b1e26bd1063fc45c052a405094148288389c658e46489c548aa367fa270509d8cc257a44c89c05f2c1))
(br 138
(br 94
(k 7 12 0xa92c47923c932348d9169b09e5496220cb11e5164991aaf236226a950cb14655f2515e4591a2355231cff22345a18a0d164a2c4c11314f5fe828af46e26710ff9e88f425634d8c9f446e26116af31c9ea631b7f91b8fc04458af102c10f63fcc6970afa29fe609e4c98c83ca2d132bce20e28b44caf12ec34690f11a8b1fe3991aaf28a7fa5d3695)
(k 7 12 0x236698d331e0ec32424d4a963bfc63c4c3fd628d1626195e182588972bc40b4c7961845abd1a9515f01908d319d0716260c3d3e2546525c4b9f48092b350c68b16222c734a82c5218cced3187898a560ed30b14c4fa0ce8b4aa358ea5))
(br 130
(br 132
(k 6 10 0x42a22bd1a6c1061a5d7a51d3728f1b4d9a72513a2c53e2966493b2514a40912c15e8730c92749b929622c48960af68e2961134b4bcac9ac8dff19)
(br 137
(k 5 9 0x4dc254c1a59359bb1c51d534d4af4957a2f50128f257c89acdd8f1b)
(k 7 11 0x4f501099a5d7a54c7c2f67a2a6bd486330714a80a228c82355296b4e3e4ac9f31c46553513e6364954318f37052c85a71f14a54825552c79bc6eb2c31514ac54abe42272a6a2c978c89d1418ca34a94b49ca0296c8d8e13a46a2c304b145cac2167a9a9192324acd48d45af48c8c923516a912a4284e9528d10a953d93921516c78d8c92f43890ab11514457a63cf666ff)))
(br 154
(k 6 10 0x89a8aaf23250d2a2a63690a5ac32322330f98919a2d0443c83619369f0793992e214974d91a496330914b5798e2bc89b1e5a23473294af1128cb1e1301)
(k 7 10 0x44491a422bcc7898f988c05190a9448c1535118cd1425e021f5824ac9f88936a521e579163e5011ed2e4694b15f3b44d118ca5430ca2a6ca590a562bc57cb48395f3328e63c6df22631b809138c873274971929911b89a144bd3a40863a37012054a58c661325))))))))
(br 87
(k 7 12 0x1f5154e44ab343f47d4a99a26b1f39d144aca49d256ff0b13047fa652b5719a58a2a948b12344c92acd276422352b4f8952429ca8acd23e92a8a734a43d9269d7cc1c40897a56f94e839a04ff588b13d8b11f58297)
(br 93
(k 5 7 0x3496246a94235629520e2b91e9aa7c41d1f44c8d4a562f9)
(k 7 13 0x3541aa77459153f88cb54ff4ba5434c979693725e0a7f93b210791fd2a3b8ff3552ec322a4552a45642486464f84e99a46c8460947454e6f90fa52a7e662164b633334543989d6089d3fce210560a3292cb48d27e9d4ac844a93a2544a62b7b40885a132f47d3751c9b92b5999be52e1fe971cc9d0e68b14a9f0fe1fce260865264c19b8814ebe61eb1))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part7 : ClosedState 218 (0x22001200000800000000000000000000, 0x2000000000000000000000001ffe9a0000000000000000000000000) :=
(br 139
(br 147
(k 7 13 0x1ab3109f6ab049289f2944faecc31ac5d93e879e94650c9eac2c19784bd4557c9492cb56a4bca2cf4566565167a97c958af9242639023052a5c85c8b9b1d246092b432873d878d531c930959595a7310239a0c6a94ac34f93d162b518e254ce21c694ca942359252ab55f15)
(br 152
(k 6 11 0x40414aa3c3e7a97a02d512a588c990a3651e1e4844fac6c643d0e27d1f28f0f6191f43d7243c63a955f15)
(k 7 11 0x40cf4c14948927a40a54b9095a7b1b4a4b98a851c565ac514a639294a8a1ca4ab8a597c6e7a46ceefd1254f62a4e5254f5fa256fd27a95c56de3f5151f2c50f21fc734aa953e182fd4552122b53064dbdfa8acae3e49460cf65e294b53144ad3d4696a2544ca054a1769924ca556c542552b8a92e2054a18a8197bf55e4bc8fa5ea523e97b557345)))
(br 99
(br 135
(br 88
(k 5 7 0x8b304398d68514a98a4e22c6b2e62aad1250a598d7612d509f52a4a4268e4c66e2b676fd)
(k 7 13 0x12726260bf41cd2752b14f50de4690a398afa964e23460a2b274dd866b071a3a4e1fa991eab39a42f89e811074c9025292c2149935502324f5489474ee626f3984b1194558627212529862964e6f3585f1cc8d459151ea56a953e951094c93e27d275284ebe43049c9529d7cb0cada6a7ca34174ad4e67693a95ea07d9ea949eab461d0ca0ae646676a1c9e2b21))
(br 131
(k 7 10 0x27b094548a9eb2127a90be449643052128a92582a232b1277aa0a425aa18c8b0de7352831c9d3220b5f0d6455ab432426acdc57e2a243252e60b2761a3ca98f5908379ce56a19fc9394349c30d2a3e5326f399153d50520ac32c5061864c9bd46af)
(br 155
(k 6 11 0x1aac314aafaa6959f2b115a3d6bb2112a4c8ad4f64e2b6428f14a4a96230452ab642182f52b41a54a9a98c7a98a8393a7c6191e4fc6c485622953e11298a94b97e98b11)
(br 79
(k 6 10 0x5892a56a9490bd490a7a255217a8c12955b0912a52a6aa58c14d417a42a595890b0452cadeb050c33d46a98a7ab05021e50552c644e91a528f224562294f54660a6315a3058a61921415ea83)
(k 7 10 0x9552bd4c5146d51aa62c044f612909f21f485234f952c14255ea5c88d25586112732154b150a52b62a3e60a15b1548480c14d230c90a950515a4c98652c6e8a1866b14a6a8a51a46f619cd2a454ad102d51aaa530e328f02b9dc5691a619154c9bd460ba5891982a94f53144c94aad3988d08d8a9ea829bcc32c506af)))))
(br 124
(br 135
(br 98
(k 5 8 0x455091ea0f252a54c1938a50a1b0947a09830994cf49d8296533d8490949e6b2f)
(br 90
(k 5 9 0x25aa105353ea15449392ac19694d4b5678a85d305390ba60cee42f5)
(k 7 14 0x1479ed4c549715467b372a613ea52549d13b3912aa99bc849ca5a98a431b1314d636c924e48636bb24230ca50c39ca4f379685d93e97a432d8d9212429912a9f2953ac114a97827d4b279e93346c9ec9dea1f4a12627aa549da6ea3a5227cb393e9593cf5861374be5af51022ed22255864ed2752a533d60b5490a76938a1948c36a8c14b527485eb15)))
(k 7 11 0x1054a49d0992c64b1b13a28c937a9159e8ec5a93a504a32c4a0a9a958d91525b59415215be8b2b18a948992c6364e9dc31545978c5959374be5a9c88f2bcb14c666564a0c1545141829765aa3caf4be4e24e9792f529265d95f4dd86f51275164a49d397aad64251492b162307))
(br 131
(k 7 14 0x1272832d4a45ac942832792c147aa625368a2be5315081305ea5892564a822c515949ab0924a948a09632582929414b18aa22a914d9282847939b04bb1768d23e61ca461a52a57a846bd53151487ca62a16a23c9d61d152716a6093af54960a15b15232929730508d41586f55489ba525a9825c9a4829025a9728d24a4a5ea3d60b2f0979cd295aa625cac51721)
(br 135
(k 7 11 0x3d47aaecc52d4ad4447a9093d5275da24978f59ba4e50d375dcc493a6249d87150893265e889598aaa42e51b30d2726e4fd6d319295b4ec61cd427583417a92730c5cd5b2b4f5526775316254ae49dca62b21)
(br 147
(k 7 11 0xc929439b0caf4bc579dc8aca537282468c14c94a237152770561905588a3a3305405aa2c44151537ade8db0d5f2b186589019889526b6728305187212c44c95a24c834690e4d4ee11b0595962af8aaa44ce0a4a5ea415835290553480880b04b5282c582d648ca4259d3bac93b4860aa59589548498c04528c58ac166a9f)
(br 144
(k 7 11 0xb514b110b527e8a579359884fa5787618a995a46962a55cc5455d2a2324793a952a452952af2e68a29a60c05194a458ae45ccce770509d2e58616a5cced4a29582304c34d49ca76a58c85691a5cd062af5)
(k 7 12 0x182a5324305316a8d558a369abf414ac17a91b61a770520a4d5fa9695e564c998c04608c14c89b648f54c51a61d1b6191b58c549c9193162a415295649ca95157a915446622236722241511529118adbc8da028aa0a88e1d864549b9057aaecb5159829fa969058ab0e6a9f20a20ac32c52e3d6622aaaca8a96c14b12b2988c364cd62aa9))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part8 : ClosedState 218 (0x22001200100000000000000000000000, 0x2000000000000000000000001ffe9a0000800000000000000000000) :=
(br 99
(br 88
(k 6 9 0x8cc44438ff4b9461fe97262ad8ff8ca8d7a25d5b151194562e22f4f4ae7e46451e3256a2e1e2555efd14f12e814467e24299a2c90a928c9274ce0ea325293a3228a5dfe2349d2555f05)
(br 94
(k 7 10 0x46c4b89d47bf43fd2e4051e25c81528fd4e9254cd0b57a548c927849198893f4449ba4f099291b2228da9f3715ea7c5dfa46483a2e9f91c8c8813d9014c58620535a0d3e2aa32aa8493f88a32465595044fe67119289daa49f9fe9722c4cd0b4aabc23a8e2b211618a94a46d2549c888af28e2a52cac80a828dd3e7e22ca32948ca5dfe564a942c889fea7ccca2cad2528a8c96b49682a7c9e0f05)
(br 97
(k 7 11 0x294426526d04b91f2152a7423c9790a345288f1ac4869aa33e89512a9721d1b1513f8889723c8d5089523d4a42ca3c6d1129f1751bf447915b784ea1c8329e8f8d92b0a323e5721858a325c8f2964e07d5193a54c85251465bd1f2b09d4788f52c9e0e25dff05)
(br 71
(k 6 9 0x11542d194447a9fa88d643494240a548887ea333144616a310f49d1928443a362a2748d7ac848da162364e839332668591b3f2569fa670790a2305)
(k 7 10 0x2550521d4706090b391cd1a1bcd26b12a8291590921878894142fa546b3793f43c2c9390e21d27359054853310c9090e99a2c7a9acbe07b236426b21c90bd4358f61ad1b057fa5c2747d3f4be1fa7d2148b3789724a6f0863591c254893597cf649c4712744515839ea0fa8ac85119f97e16a3)))))
(br 87
(br 88
(k 5 9 0x83c248bbf44b8a0c9e0f0520e8c8f65189349d362352f151464d92e7e88aa830725e0a811fa95)
(br 139
(k 5 9 0x13f49449643111260be7915a8d24e422b52a51c54ac9464665efd)
(br 131
(k 6 11 0x12f24251c444996550498a344b926799092556437927412173111e814a93f4ad47151278c933456824bd0b0a94567e97a4c2cb59b0c9c4ce7eff909454fd2b88a4b05)
(k 7 11 0x1cc571eca354d2b0f64943d8e7150e7052b9052545f379051fa731ee5e47d05127157fa5c4d69a2434d1272520a3c9eca7a8c3fc9390ab423642718a884cd44869aaca6a85c54928718ac165642d21255252822570b2c31f90a4b05057518e25687936c567f27))))
(br 75
(br 127
(k 7 11 0x7d0fa49a2c45ab42249b8f94a58883a3e8d275170508d24d16f50fa4695a2948d7a8a52748d82856c55aaa903c91b2184a228c9092629aa4f196a91949ca5949999539aa762c3555267f21829194053144451d34526ee535314d63e41e7e4fe4e56d4947d279dc862abd2426a846a9b6122294a9b0735490af44c6428fab62b17)
(k 7 12 0x58af45157b21098a4258cbd7b0912f2c64a9392595b5436895469526a89b56890d6442cbf31283275e85692a51af44a946a535449d7ab18f84fd2b5ea8c5297a9514b2147c54a4a56505114ad2f5e845a86549273f1272f097a94fa54c7e422a4152c352c844fd1f90a4abdac94352c8f47c5497a56541b08bd2a64b3f29a216bd276829c89592cae4f051024694a455522042b65247c9397a9642f5))
(k 7 12 0x1f5463597649a2c4a8952362ab11ea8aa0a4688d6aaa46a89528e2b1708d8a927829274dc8b30e422370944415d3f51c544ed358aa7f0505192b15243059fc9c84a23375e92514715415111154149d619532b1524588d414a561c842452192a221e495262a0a429fa56a7a8e2a4452545495c9c389023c8954953a459532182af60e8f))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part9 : ClosedState 218 (0x22001204000000000000000000000000, 0x2000000000000000000000001ffe9a0100800000000000000000000) :=
(br 99
(br 87
(k 7 11 0x26af9444831062047d22a834664e20dff05038a225f468913d9114488d2368913d469132745df2a30da2351295041a748d2460a1ec9d0e288a3488a0e91518774042ea04809c44092289147074aaf4494813d8e6828a14450e445462049128d2aa5)
(br 69
(k 5 8 0x10b4453743c2a70792a3243c9f399338ac24829155195af5)
(k 7 12 0x13a468faff2447faa4a50717a906871094551942cf63982e8c2ff4ec734dcfe3fca55ea548393e20ac18089f8c84a97c9f0d6914454a49c52a6a304a541cde43d3c0de52a6b3315b0b93a7e121bc549222249160a7c2b582a57a8c141c30511529275e9ac4a62a45d114a67e2332d9d8bd20c4557a529ae4f6f0ad3d91230460a64bd3bd1c292c1405412833b2862a17a9aa931514aa98d93d88ccdfea3)))
(br 79
(br 139
(k 7 12 0x4943f57a409ec88a033f14b21e22a53e42d48740c547c820e5217d294ac54aca7af94084a6b24068b159a8bb23ea38889528d4ac30c3142a59e9412864a284c127b4115e528bb43a0430c60a952a5195b293562a27f251026ac5452e7f3580a33271764dd4680852a850115f410823bca43f84496d76870ee445419e8448ee93a79638fa8e2aff)
(br 135
(k 6 8 0xbb22b270fe54d77371295dbe427515a084a64f159a8a0cd5150bb424a594cf5f2951357c8fd4d47aa6af99b884cd4949499abe64f2f)
(br 127
(k 6 10 0x24e43c549bc4454d3f56e3656d094665e8f8a6a3f05145296931522b09276a5a7f019391124f099bcd44a93d8f91526a4d51b9fc064e4466ebd)
(k 7 12 0x149494f540438838a1d3d40c5519142808e24082852b353990e4042ea044d88e67498bd20a97be492cd4af1b109103155266a4bc408e305142950e2a6d243892b3d7cca48085f1014960a7785a329d27e8a9154a8894554628240c551926a51c049fa6a203352953a94c164f1f))))
(br 87
(br 94
(k 7 11 0x14aff14a7c88fa94f94ad4d2b04ac568a8793f23f157f9dca0a4a52838a4b6113f8dd062a8488aa4b1b24a9d7c89d25a714947f93aa31f29580c9c51a5e4a87ea3280a550244493c053a405ff170e282a2250438be5114e909445ff07)
(k 7 11 0xfd106874bc4190ea510211b2745e36405254ec88d153a1028710e82a74a36188290e88a054af902ea04731356494a2ea750e136839f26194a7d14b2d08741a0238a760aa91013a9014687140843c6c43a745067a38a05f21ccff21c9111a829f27ea054a95))
(k 5 9 0x3562a80a233f1418aa02888d59689526c899aaec529aa3ea8c1ab15549115294717))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part10 : ClosedState 218 (0x22001200000000000000000000000000, 0x2000000000000000000000001ffe9a4100800000000000000000000) :=
(br 86
(br 99
(br 87
(br 74
(k 6 10 0x61164469c50b06f418433b91e85c1c9fa66890ee45d073fcfe47a643f88336a7c398fe478731fc8f90922a5)
(k 7 13 0x13f9da8b153d42362a7a9c43b8e61dcf628a848735e94a7b479174fcff250a18a97a4cc7f4fa0c09927ca715464ff41e664cd3b1fe47906a1c1eb64f2b6202849ec9d1093a922bd0733da641d5069f0e63d8fea5928c9295ea7e9e41352792549cee7b448371bd1a478888de8d23d7a2347fa22891ed3e23d4aa3))
(br 122
(k 7 11 0x11946c4fce225c8f48a549f9fea323623d2a10a6f2368cbfc8f51b244a8c94d4ff51a341ac3fe2a7f4a8839fcff4b84698491479250c218298c9cd6953fc379228f51a941ad163fd2e27693ccd1e41cff3fc84988e2608d23054a2346a9f485a6e7fab260a95464548a92e8d1373fd27998ff3fa96429f)
(br 127
(k 7 13 0x91425191c49540498a4288a03351321c5621747f12141ac4954f82ba0c248ea449dc4291abd10ab127d461ac4c87158a5c4ecfe9f3989088d27d46bd2829904fdace2b13e894a6258a423792e519334fa554b152328d94d4c53593822c9738ac4a38a89e9464fc9d3346e02d5)
(br 72
(k 5 8 0x24ea325c1bce70f0d54b9fc51a7a4ca3c9384bc9c93a3d7a24f354cc041e54a5196311)
(k 7 12 0x1bc970bd0792257a4d5327b12a8d9e844c3d2741e428f0834b9116087b8790b93a7c27d6227c4f9aa6f5181ec8b64c96427d08f309254b86f25c9626e8f26e9f26ea3c3ce61cc8f0e69f04aa427347c1c2428f27ce70f8484793e953f42561f0909f84cde9e24a5892b3148492bf51108f4ac3c8488f88a424861f379d935162d54944b93e287214792128c952c49f92c564ea5)))))
(br 79
(br 90
(k 5 9 0x50e5321203351218aa033f1354c9aa7b3047f9ea3d583372021f4389a62a6095f17)
(k 7 13 0x42490a7e8fbfc46d5e4d4957f8ff8489abfe032721225b09445fe3fc694483cc84fd4454b370f24aa4e97896a6a90c7c4063e530951e4a5319164991c4cd278f9dc4861288cddfe970954b8f68d9114051922a96c7ca292a937f8ff484fd0e71152c5c254a52428f91f11c399dd2e26e4f153d5fe2024ac548aa4e7fa962ec1))
(br 87
(k 7 13 0x2527f91f0745c498fe8b92ea520e8ba02b522e45e0e41c83a2e23c8d2ec54f564aa48aa22254ee12e771c4831fa958b9251c4959384b9454c5419292a4861228e03272a64ac9892b538a8a388c1d1e1bca94550f22a4451598c5c98925a092b8491725603278d89520f212633507923506389464c48d4ac5441879469471113156c8d9a9192362a4b40de694ba352a51c05febd)
(k 7 12 0xa92542949b90b244aaec8092123f014466e0778ac8427b018acfe4ebd22a7f9ea4a8a92556a4857626c8ca7a98bfc49643092447f9194dd37115ec1c7a88f5da2e5484d9ab1525f0914a6aa6f275e9171212454a22f1558a542952a7ab048fa322628d908484d29ac665a4d480a632729aa293111a97d6e6b218493740490cd4488e696a028d2c6222544693f4ceaa80a322669fa6d1649e77218aaf5fe97))))
(br 80
(br 126
(k 6 10 0x1dc25e6a9f43c4d52a529352953f1706b1fc8ba169727c4961e4a94b4f91727c8f4bb0d4a43d1926e87cc485a2e87b0c5292f095883fc6d0b0c92950e21d622ba170f45d5ec7)
(br 90
(k 7 12 0x11545c952a4528f91f299295ea4ac96be6122a5fe8f08f5293215c9d5892d106f525b074041745f8aa031740843a6441d063f90eb14aabca69593d5fe3d6523d4714965e535253d47d10249483529ab3d3c8ff424f958893264f94a8f914a485f2f51eaff9b87d0fea503f9ee6b093d44b5eaf9106af0f545642455194048ccb66aff43895a7a1fe4aa50fe4abfc4ae2a4ae5a92be46a9ff014662e9f)
(br 106
(k 6 10 0xf94aa5c49e2a8c92a4bb1c8fa7c4658e43c45d3e63cb5f21e62a11a5248ac05193d5fec751b0422aff4b93e25d071ea92946f946446c558ea905d1025ae927d0fa2ea958eb1)
(br 122
(br 93
(k 6 7 0x1dc46a3c52a5c8b12a2bc8f8388f87be447aa42551b9393749c791f295878a52347902ea966a4ba55fe9f)
(k 7 13 0x909f27fa5c9f137495210a5c2d0f2170739a551e27cff0434aa3d2ec709995894c1cff3b92e43815dfe9721d3e42d2b43df23fc9aa0485a0e87be421a168d1022052a20d1a9f04342ce63f90e186950e68747a958e21ca346c3890651b1d92af043a749aa042be1e4fbe44393e28c959aa358615e8d15e7d64aa44bd4a4e9fe10b2f8fe3fd2ea56384ab1d3ec1))
(k 7 12 0x1178fbfc4092aaf21e20e7fa5d2a8f0ff4ba7c57b2422c35c5dfe19c5f1fc975785d49495093a6a9f97dfe970974ac5d3ebb1217f94946c4652aff4fb0420e939cd1e3fc8f4b91642c39a7c4f9fc9f886398fe9705f3fa2c18481107859cd868f4a8ff25c9a8a79b69a4088d41c3a9b52a90b0cd624e8ba4af9093c2ce68f438b697c7d2341f25f2553e3fd2e4597562c7)))))
(k 7 12 0xa309390916b52ec5daa45d887294955a9821a4d5242b507b5aa3d52ff1fe1294bd4795c7c8fbfd5235447daa4e9fea5608f95da5c0d57fa1d05548851ccd55298620a454a590bfd6a14aff60a7c3e47fa7d6a2a592af)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part11 : ClosedState 218 (0x8022001008020000000000000000000000, 0x2000000000000000000000001ffeba0000000000000000000000000) :=
(br 83
(br 98
(k 4 5 0x84922990913ca945292a29626ab)
(k 7 11 0x26295226c927696ac4529922447910252a74c7350956487b3e54a214478f6429f52d58c9c7c92a64962a92629699225ab13264e324b154851cce3ea5b192761747723c7b57c9d4b152127a94b51e4e2753d4b44e92d27543358c84ea5af5548a94252a08593952f542562d51564c9921ed4a15e990fa2854ad50de1bc793d96352c7b9386f1ee76c34a93752c37cec9bd062624e9dd7c7a96393c5d62fd))
(br 93
(br 76
(k 5 9 0x10924448a26971fa379228b216314a989a4e315f2888c51f43ecf4ad8493149cad53dfa87)
(k 7 12 0x4bab440a5443aa48c9222325b1ea8c9fa4b2121fa5f7aa4e634b8a9354cd3f43d4be898fd1e1a47e9ea5f458ad10a568e29715a7943ac47e8f5244cd1ea37a2d421f48b2329387d54a1d2ac92167c9fa8a912488c53f55f0ba899dc7e9423f2266f4585d254891f4458c6651022a90a458ad17463329bc18d5a444ba429e50ea5))
(br 133
(br 69
(k 6 10 0x52bf49092f0926296bd4356969c84bcb5314e5ea84a1c4867e454f5a5abc4495a324a5525ea356324652d3c92d5dd7f4dd1943896bd5622b6433b)
(br 165
(k 7 10 0x131223253d5190a11e4b17a8b930dfb512724c5862b676273317e9554c6227acfc7e9ea354f53c8993786d19ad50c6b12652e3d47aa4b273b879272b1354993da746a9ea3d4f6c10761324b438c9264ee17c6f1e43c99ac9264f6af)
(br 189
(k 7 11 0x84cb5314e4354ad3d65a576723d4f998d6412ef52f888a12bbc95313bb344566b6717261854ab452952f5524951867aa12b1122628b17a852abe1288b365a22b3194cfc478ee304a4be5092628aa127cb368f27)
(k 7 11 0xa543a5290aa73f13f44a73370a143a5225c875899a90cec15e8f242a49debe21ecf272a24d52d33527a39279ba7e354f52551921c66a5e77ab2e6213371fa849eaa9cff26284ab2c52127e872bcafa8f273b8bb95f3f15f273d8cd255374fc9b9821dcf59fe4d2e2b))))
(br 33
(k 7 10 0x99324a68b994a9425e5a9489da1ca557662d51063b88f264f24e8814bac4589176a99245d3b52c643d4cd55932354f92454ac52227c95a33489c25aa44cb98a844942cd25aad14a34bd4c65253549489abad51136abe464956588a52c469304c6f524a9d97b60c564e0c92962625d5d58bd45694b1527a89b563347)
(br 23
(br 173
(k 7 10 0xb13544c6f6cd2b458cb464abc569aa52a2af914a2a3254c5aa58bd46494a14252cb529276aecc5aa3d4ad2e45097281324a558bf444cab142876a84e92ef50977a93a81589092bc8f6489d0ee892428f1aa872c54b19)
(k 7 11 0xa52848aa4a56a6483274c11562c55a528a52c53b190b12daa57aa4a3062a44c50b3444d4af5226ad9a8ad0f2a50f55894a9d8c98c5691b7a8ada59255253125b15262f94459a2b48ca4af5456264951924a6a90af558aa44e8cd559134c869354f912566c454ac5))
(k 6 11 0x49d1914a48b1492898b54c94544b662f944552324ab424f94ee4e222ab62b3409655932a914a4c98cee2324eb0cab2646f418294992d98d1f13))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part12 : ClosedState 218 (0x22001008028000000000000000000000, 0x2000000000000000000008001ffeba0000000000000000000000000) :=
(br 76
(k 7 11 0x8f21c53cd4a91529386f83c2c1ed4e5482860e8acb616a52169ca2e29d0b23c879395222e4308998a028b843a564f0b29d4afd13d44e4e548a742d0182a7454a162564e12194adf272a44950e10e37c9e264ac2e2a25443aa5172de3d91385c9dfaad)
(br 82
(br 83
(k 5 7 0x115464378f23db14fd22a1e58b070de47840c14449e4f727)
(br 133
(k 7 12 0x7f1dc458954792c95a5290911328f27b1ea5147f458f52b52a445014ad2119a8ac2512509bc4094280895406221429ac544ac4662405154164294a1c3347acfc7ad2cbe4fd4b3251f171ea52d3b928908ba339466f4ac1c1dd0e254431dc875684b21d1e2623ea5487518651e4449bc2f9fcf727)
(k 7 12 0x44c2b4de2fa026924a808be7b0fa4492a89b0c44e9e404d2315f2334651e44492a5b61879484f71710e48481245251024897d013d88f1ed87272327c9172435324ef9928c54ac1c14521948379a4c3898fd464511863da3c484f65f1864d5193f51e438be2f5b13107e6930e261a447b0eb61f28723c4450166861cfe427f8b8f930e4e43)))
(br 100
(k 6 10 0x24e8292743a84408f69110ea907114d16418fe45d5b0e27f438871178087b7aa3d52cd06f4183a8ca7f438418fd1c50b3da248751889c2d174590b1fc80a167b21d1ead)
(k 7 9 0x285314ac814442e887509821fd0b9f88f83c1411743c2c9aa2efd50843a049554bd44452a4548bbd49510f0550b344d5f22027f42e223e49c8f62ea05ea05d1ee4e54a05117e85d23c831ec538f6464ba6f1253d4fe85cfc85c1e0a9d))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part13 : ClosedState 218 (0x8000000022001008020000000000000000000000, 0x2000000000000000000008001ffeba0008000000000000000000000) :=
(br 63
(br 97
(k 7 12 0xa90ca9d2444893a2754a7d11524b050bb3516298a22444bafd9e8651bc5ee170533488bf65626aa4c5ca0c4c5894a64c55050fd8b8fd54c469e951355283353a4ab54a584a22891622c4811e4c91be164866a12182b0496a42544fd40ac52e16290a55524b5312c5290bb351bc4d626908daafa053a1e41852b310ca4e92ab14854af5)
(br 85
(k 7 11 0x84a22c525ca12949122a8289194a50b36134f10a18a92c146ac053a4b88ab350548884b35214154b271274d488902c5b19231bc815092e42cc54d440a851620a9d2b5221aa4295aa119a368897e98a3f52c4c3f542628c510aa11784299a48dfaa1314ca4dc88d3d5a354c52951287)
(br 82
(br 31
(k 6 8 0x4042e9137f46d231096a963371094450583cec4c4a16a962445011a480b54509b66a444889958b13)
(k 7 13 0x284b114258c4d0b21731122588d52c5422c51321e6315292858955894305127918a13790f0909acf48a9fb314a93592c445253d14ba4ac50516321939252c505486764953545e2642c93c551b1159dd1d1724f213d890cec828814852b2714290c4cde4d5254c48da2e98a12d51fa48a427b1fab129298c2d0ef512b9d949939271ee2e10aa10ad4acec1ed2b27378184818a9bc7914f414fda4a850f29))
(br 100
(k 7 12 0x7a9a41f9f422a88d3c3dc9c388f65f668712c43f19a6f3ea544a893a544ac24fa11681117a7889939bd9aa10d20de3da543da3d9aa9042bd6ea41692334f51aa2b8ad218f7274a82c52af554a1c24e959e8b11524a963053e8438a97ac559a91)
(br 88
(k 7 13 0x12744c1f64f054550912266a2b3920a24b054559a524a8c9612454ad544fd15a6389c8c488ad668a4a7b272931542ca8a2b131134b92b597a84a52af57e97444ca9275ea1c4630fcf55087b0ca914aa04226ad66c443f45493d7ea54ad9187ea843290af51fa95408ad2562287)
(k 6 10 0x12a80c9d134ec4593a551424b8c627429a559a5f13a549a40e280b353a549314052a3349d2f9ec458813292e25d523d54919a7aa054287))))))
(br 71
(br 133
(k 7 11 0x3e8a91948952c5429512fd14a28e4e57d7b618673550583a546494a2952b44e0a45d134adab011fa1e49d52e0a3f56245495c154ab9080c9c4aced4a488651e50e14afd1215296264c5626ad0b1958b151692295724b527102a088b58cac6a94a648751ed63314a94550539162a0cb4b0cd626f5)
(br 93
(k 4 6 0x876aa64b11aa711ea569153d5aaa9)
(br 163
(k 7 11 0x28c58a2a828a5356025d224264d23d866c55863d5154156219a809ea10d5ac913a56a6444deac39a98c42505133156a9c498962504d52c64e52c66c0443962f58b8b93362241452b34b119a56a1e361ea989a47aac4bb8f5b1c9e26a9)
(k 7 10 0x66c5ca0a5a454cd9a8812948754c4c8b9093368225e2a294fd0a72525552b122a264b9254669e49d25dfac317256a022652d45c4e972c326256972b17e90535482ac5522f24a30e2e19b4f1aa58c4d536f))))
(br 47
(br 133
(br 149
(k 6 13 0x5cc24f525b1115f66c8414a58a7499272912acee4b946244992746f3d4416b2a6ddcf7271154448aa23ab4b8a13d4eec32eeb39463d4b90dea54593114ab92fec9bd4f73b)
(k 7 11 0x13252c54fd26290a845894ab910e489fa49e2a49e1233622c52929890e4a45250f2710f31bdab64c4438994bc9e96531aa2962a295fa424849fb3150852a0a2959b2d1aa4c86ab353a1ed4a48c9c3259b218084054a4895727629dc274a5aa8c94269244d059c9179a85dded3513a4a96341163550955894b4913a4a8a16a8a152ce65a324a529a96ac6521ec969a4529629d4e662f5))
(br 93
(k 6 12 0x991ead505c96285518a5489424b8d54c8a52c4912647aa1c952ac9c588956a9c4202d552832a1c6f22d32c5)
(br 173
(k 7 10 0x334d52e50112e6494a294a16abd433586455aa710b93d4a31464ab363618735504a79eb3b89915334978b852bd4a0c04a0a6a519324ec6cb18a0c953540626a7c5c5efd0f589901157412728ab5486c5)
(br 183
(k 6 10 0x1ec6312e518992ad3a28d9a1ec9728daa571064b8bc5899252bd45295622684a64ab2bb142549d3d90626546424a5c5c9dc4c51c8d2efd)
(k 7 14 0x1012aa92a02952e4a527a52c544aca54ab344c9014150a1b45d43b5415e7a958f6588992c53a21c7b284911570522a82ac59a1dc971ec36932508ba876a9c4284b16687b5298c2e9424b90a6487b5287b2843d90eb1354aaf50ba6aa52355ea30c9d3346494af5318c335466a273938cd4a4866a9727105a4996e6415114544ec2452b36c245488b3493c267a2234b8991327248a95eac5)))))
(br 97
(k 7 11 0x274971527e93b1b0cd25ca58aa1288d1c35552254978289710e4a99b1b7ea1229287254978a90910e4b92b154468e4312a2549d12b05444e2274977e95c4392a19c719c87aa54872e9153d51221282d2483cc4b912b29bd905354873d477226970b)
(br 82
(k 7 15 0x771942f5bc5498b4711362952bb10921331406268a9318d95f22b314062e45652b790112780b148aaa68e4251524f015db542ee2280895215522ee4e691395b6629b9014d4568ad62c45151122b2fdb688910a772b62b310ad8ac849abd6263d531484184a32168a5592b152424a9472b93888a628b28cb095556a5683d143d5475b9dc2c93823d6c628aa44a54a5c9e167b)
(br 85
(k 5 7 0x2b88f13105add3ca38872708193c2c62a8e3161289a4e224ad22e1687)
(k 7 13 0x951424564a2169d8088da16fd4ab34608fd42d2b0909d5192e45d1b4951328d5215250c4d0642d2af524e2547d2b84492b4b859ec41446eaef554889d6d0b50871315470cb0b4aa1c21487305422148754851a8f2707d21aa4668fb0b4ab243c91525cbb518a34552a1fa8a9452560b0b1a4d5898ad3148aa12d521234d6c549096295abb2c2315120da8956c2d0e99)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part14 : ClosedState 218 (0x800000000022001008020000000000000000000000, 0x2000000000000008000008001ffeba0008000000000000000000000) :=
(br 131
(k 6 9 0x2849524ec92644eb0c93851c9d9248d3261dbcbb22e7aa3245cf55894a4ee2a29491d4491c661212af5455050cd4a902274953db544a8f6b10d53d515414f937a964e7f)
(br 155
(k 7 10 0x19aa9314628c59ac4c62ade314629fe3614a43a84c55be4f0520a6a92d48c5dc6d8a4a5579a8529bcc1a1d6f14137aee4f09152254fe2e60a1fc5da6466a8eab62c4423c5048f32a1ca08c54c5aa6f5d8c91316aa945494228592252d5528a158a1cfefd)
(br 139
(br 71
(k 6 11 0xa97a99a2ec7fa5cb44c5aa5894b3d92d7c8bb7ec9c49e5b150a5334c32e62a2a47f7a9fb1b08dd6c86354a530cff730fa2559a3d5624c87c92c3f9ed4a5b)
(br 63
(br 138
(k 5 9 0x3f562f51fac3162a514a5092a6730414258a94c318b4b968b1609176f)
(k 7 13 0x282b4c4d4b4f54d27b312a2a58c59e9594f6631b0a99498621c9517535205aa545592528992a81588514c54b2d16352d1b7a98a49cd5336620f54e8f554b34ad142d52965af91625da9652c52c4e4f190c566c442a49a9eaa14399a21cf53356221ccd2a592204b14d466c4488a758612a4b5354e50e94b54b112ac3162429ed4afd))
(k 7 12 0x444354fafd1464a8f62a4a12550e21ca32544aaa59221d56f50c9988c90e254b562a7c9354e4a9254ad95a54b25fa88b342a4c518af9262f54449a446264aa94a98f6b909d9c895668cd96887334b9192f513af99392d22e2a22a2649d7ea327b20c8aa328bb78cd314c5a5a60a6a3358b1511b4b58b110f64190e2aca562bd489a5b19a39354551922a6688717bf6b65f)))
(br 93
(k 6 11 0x5892a1754a4c8912947d26495648f2871021747d588b14890e7f15256932af84c8ec431dc4c92d0e8f1466494222a848d33128484a26f95291515a96be5326f)
(br 183
(k 7 11 0x5712a6494a29532a30de8313251848a336328cbe22b2b22a7cdcc9e8952e60a5263363a39ec5894a4e6e6bd894a7b0929b19b1919415591928cd06565b5f22c2a6a94c10b152c64588913554b09a486f2947cd656b48c2556261ad6524f9b1d1e267f28246562525f2b996330cfe8f)
(br 63
(k 7 11 0x2a254a5b1912998a7b090912858284c54c1a2aac8c358e8e12ab158e47131fa828ad324a52b289b56128acd47ea2a416322aca50c13f682acac6132b10662a465b4c515a414cd558f558a0e128a861a0cc589be48caa23171527af58d913608f914b1914b093f4a349)
(br 163
(k 7 13 0x3554162d2b4b4c119a6a864b344eb54e23558b0922a45626f514aaea27190954adaaa0c148a8992960a20c4c90f6389be42e62a8c9ea212d5334f5a49134566a13af57c855d045293a4a946d513a52be58a2c4c51324eb5491a2695a6b051ab1919242932335626ac545098af93897c828669ab153d692415159a852d247ab07137c8589730520b1923715226f95484aac4c3354e28f)
(k 6 11 0x9515661a744a9aaa32642559a255aa2749528dea2458a4d43e92b3d48e0a1328318a7e9ea871de26122a38a9232acc910ed58c9725f))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part15 : ClosedState 218 (0x22001008020000000000000000000000, 0x2000000000000808000008001ffeba0008000000000000000000000) :=
(br 71
(br 131
(k 6 9 0xc321661c5424ac97a92582a3248490c16c630cd51aa4c9bc53a16a54ec9cb19864852b3e5091f282a3216d3b5f1412c5217a92182d8e4f6f)
(br 155
(k 7 11 0x1312129099b0118652ae46506f93cac8da12939274261642dfaad12d227096a87f6691345d0b7ea2484a2644d5a44d524ac5dcf982c4c669aa5295a295130993893a13252e4849472b22484ab61644d1717252c2c66d0495a2eb17edbc9dac619b11256b1c16421dd2b1fa57451cae0b0b938b93352730e375f)
(br 139
(br 183
(k 7 12 0x28294a56294cd968cd3d643770fd669252c458cb5217ad8c4b49d1e5fa2c479254b94048925af585894a5afdb1b0c669197a8a52a654ac4d5968b11aa58cb5fb131aa668c92c5ea294a34e92514a2956251c55193d65a5354128301292a6a42a0bd6c727)
(k 7 10 0x66c6c8dddc4e8f2454cd3f636c31aa56a324c49ac85ea325394d5fb6323298a427e8ad46602162f51927ca02cda88c314666a94990f5a394ab14e9153f4f529295976cd8dc9c4398646c7acb494a5afdb191b2ba58e0cc1951b9d647ca4a545eb131f2485ea4853a3f45db36375f282a6921a49fa5054980d8e4f7f))
(br 175
(k 6 14 0xf54ac2c25da3a9a829fa618c36a8ad6490520a58905536429d52c64a5851cae0a414a5908f5416a30b4545292a569494ae027a9554ae0a8c87aac4a530cfe294b1539771b)
(br 183
(k 7 11 0x13d3d50146458a5285a327927b0921289852cf489ab532f90b14aa168c913a889e99a4adcd1384d241fd191aa588d52c65b152d9472b0b14b62a52632424833f8529bd473b2764668e44eeea692912d5894b1915951d62534b12454b09a48991ea82dde4363)
(br 177
(k 4 6 0xd51fc84a9c4d54189d744cc843fa3749)
(k 7 11 0xf59aabb6b0b12660b2b1f2a4dcc2652b82a2a16351899355252b8d974569f24acad848ad8d8a530cd52570912bacaab1b66dec5686194b1b14b09668f53e62689121b09214d64a29c7f959155451ba48bb42c5da166f239475551310e258873c8ad37c2c85a76f6294991470b44c89d44790f9568bb669ea7ec6c4ca75134b26a90909416aa2b30948551958a8c26933b)))))))
(br 175
(br 63
(br 97
(k 6 11 0x22acd19a892323548cbf582466369503d8de1f54b0553a742c5357e94a3f4cd3c8f54653523290a94fd1fb394e9154884f54a951e4cd44c5c80a4a90a3612a4ec6e0b37)
(br 157
(k 6 8 0x21688852c1643372329a8956489d5889524a415aa9d669190f705454c94891913985a428ca754b27)
(k 7 15 0x4553713a9bac6cd11b98bd42acb14e8d51e4b15083eb24b14a882d44791aa951f2829ea3d892c14f5588f945c7cc05569d66840a54cd18c7b2fa3349da09f28ca2a27515415824281764a9b98d5a3dac43d5155899aab4887ea24ad262f52431941d050b1485ea7ea3229c7d8290580a74988b1538f93f6b22c4f982c6d4b27)))
(br 97
(k 6 11 0x8aa361aa851e5478ca548a99a8906582853c14a551e329d0ef0b0a782a2a859159d97b95c1c8384382a1737)
(k 7 12 0xb922e8db345c852c85ea1ea5f669213f4284895db34b99ba0f6309d28502448851527b4a8a1224608f295649215587b28ca1202950835092ac912a4050b4eaad9a5c9394c5072431941466a0a414f52184328d762554f1b19a82946219055393120b2185a754b272168384ac9d9a4844c51653c1c3e54e41d0b46485c853b275290720a7ea2b2722a7ea9d333b)))
(br 131
(k 5 9 0x3d47ab24d50cd4a9221c495589416aa93630d23d8f5335926f1053e6c6a5)
(br 155
(k 6 10 0x58c4ae470921624a62c8c52a261290cec224a4c15019689ea2f2315ab17ea4313149318c92ac5d8b6a537c9c4b6029086694a89849272127cc95214ae0ac3)
(br 139
(k 7 11 0x25a90bd45292324b6b5d8595629ea56f513aa52d9594843d65a5364acdb1c9c335f212d7a9a47aa530b3e54a58c91a72fd0a15299a91cb5aa27a9095996bd491959a5a72fd58c4c49cd58084ac2d278a880a74528a59ea56957e8c929529454294529752a44cb44e95252c85eac3)
(br 177
(k 6 9 0x42494a835529b2520a648913d56251d3d5354b190b13567a1eab13568f1324a28e62cf53949626f9125414f52bc846a96219b472ab4d528d51aaa51eab1486322027cd1e2749)
(k 7 13 0x572124e84ac2491a74af7b1626a8a52c65abb1aa56a168c8f560891849194e8b1354c34a8c9354ab2960a52452cac4256266c542c4a595c14c1c4c4e97cb612b0544c6a94a5f29d77471064864a51cc92965648632426933b)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part16 : ClosedState 218 (0x22001008100000000000000000000000, 0x2000000000000000000000001ffeba0020000000000000000000000) :=
(br 88
(br 126
(br 140
(k 6 9 0x263092bcb2a9a5353153e8f2b0af4e69a9da6249d3b4c6524c6230f28e2965629b47252a59389f44e46928a54967317)
(k 7 12 0x2bc8f2f49d11ea526e8a8952948da7e57c565245672445159889d2aa952a29ca84834f16f277474dd174793e57891ce49ca62a5b894d223395549ca532513fa3cc52b2b095aca461e54a556221e48d214959491111b298a88f27c528a587a7f5b2564aad0af8588129f4b49d3f2be2e51e3654440ca5592564a2062af5))
(br 130
(k 7 13 0x29caf1ea4560e8f0af4ed238aa364ed419088d2767229f3383c6494a829c842a4abd24652a763227f21242aec645292a48d47296334d0c646ce45b60e27632710ff296328528e52c94fa4e4ae97b1928c9c5791e4f85191e4fc1c7b3e9294e44693a8f0f24ea7d4a4e49ccfe8f0b)
(br 122
(k 7 10 0x2922864a90b3492a2a90ab490a742b4a590a524ac9c2b4cd21f5912a93d064a424af1274fab452a76522b62b0b12e42879528ff2123ca955a2953b1912a99a362054908194a56124a49494f4927e57a675b14929b412494156a562a1032721e7fa5ca512a529fe53503158c88f3fcaf102529cc1170714e7b25dfe2b48f52d96428d)
(k 7 11 0x12156a570b49c9510f41c654ac44aea424457b190ca21d4222d215697a9388795ecd10a42502bd21e4f8caad858af10657c1c41ab457a127f94a3291b4255b5b11e0d68b56a551a4ed2b50487d1c57c8c4288d38bfc9195d50529485fead10a3e91a56a128da963315))))
(br 94
(br 130
(br 131
(k 6 10 0x246b8c642cf19a2c445b63341222446571513e30cff2bc9f57d528c8b0a574585c845855910b57d14b0a4b3f9092505d41dae8327)
(k 7 11 0x27c4d60227e42a511e389193d9358da1315242a288d2327b5793ea7c8c5193e459214cc8cc9d2e5851b2433b49c45947338a84fcd4538a74fd253391bfca389d7e98a858469169d2947e91a85a5c2f95e149a3c8d177332893d054522a889c457d525852593c844788fa394a4fc2e56455334d523141b7c9e9f3f2429390b958c32030b0f2458a69f5284b94e8d2569f919271464fc8e9f37))
(br 126
(k 7 12 0x14a32cd51523485a1f7124b0929295a3627e46849452055992d4495827e6f599291325489d566b010f25193715f0b30e2628d9a13b51e7f1324f0b29f0fb891b49d0fa6889cfd4d48c4b92ac308f9f95e8aa375312a9faccc4aa91b9b8a7d353f4565612a8d27e4622666c2c44d1ca3a173719b0f98c444092a80a1e14d409714053143e8f27a59274c62719)
(br 138
(br 70
(k 5 7 0x568f6af2324495a6b10a29ce21c52122d5b1315ecd29a568ad8890295)
(br 75
(k 5 7 0x4c48591154d5454d0485a330904aa3d0f27e161ac7fa56328b)
(k 7 11 0xcd09147a544298a24485278ad41eb6214d2214ad3152a2447fc6c48903098ca8c2564e8c8a354b0c2558a0d2a312234a549d9ae328b24e4ed454d457c9e822bca7282ad8980fa36d046947aa59a27d3f13ea0c6d090d238cd43493f3d85146d3ea931546214ad3152a4d5415548f10247a54618ae229314d4e3131234edfe8793e1bc449ec9f57c863283)))
(k 7 11 0x4fc3dc6d2115d8c94b3363699a4224266d848990b90d567e46e63350e24fefa8c919254cd879352a299aa44ce0f0b90c9451a264de4224331466ba4fc9fc849fc4c899452e2564e464955d4879353167f1321649cf2205358cc864a1129d25c4aa8c85c959b0924262a16233218b8a0c664e504c549e7e42ca78839f95f1313f85a5485ccc49d3f89c244489fd4c9fc2ccb211237fa1299c666b01))))
(br 82
(br 130
(br 127
(k 6 8 0x9721c852769c88593897205015498a7d2024ee324066a6289754a74358855392e205112857625434a1435b051610a4b9168123311304f68d)
(br 71
(k 5 9 0xa71ec3990a549f43da748593f88bf44ae163d52b9fa4e22c9d83a5c7ea842154288911204f68d)
(br 79
(k 6 10 0x13f1213ec1c234d625c81518fd4cd0b2173f41d172b15242c877e91a3f4c1938672360f150a61529d7a8971eb0b13b33938971844b9f49d839ec22d1a2360e2364ea7)
(k 7 10 0x8890250a347e8fa4293aa325683a2c1be16468a91fa5f6186b3d840994f5216470fa7e87e9f52e4050a5f518fd1ec35a344848e4ae730b11a4a6169da266f458a33d47aa343c91a7b43cfc1f4de429021ec3d9fa1ad1a6f458851ed0f4f))))
(br 126
(k 7 12 0x2747b1ac3590f85a2c0e6c387a9c56839a2d4e2b4893da7c1ecbe0f656c2c6b37860a7e5f0be308d66f4b8468f26b1ecbb4f88b0aa459ad5947a544693e2b61627c8f3d85f11b0f27d768712e1ad16539254c453cd61e42c7aa164ea22c347c4c32887a78432570b2ec21a165d91c3c8794b90a49502459acde0d24094484a5c94a2f1910ba49e53e2132b25c8bc651ea3)
(br 122
(k 5 7 0x12a8d10e4a8c536845a551346a844a9468aa12acb048c8f29491956847d0d274d51b21)
(k 7 14 0x48485a4f0112187a7f1124243e231929a8590e8988530430501518c14a8c1908812844a946c194c643d946428a145a1222ca360c2c32aa4fa404c10cb210a3351314aa4243ccb0b20260a43195686715a8b304378d619cbe1ac4097d2e4f91e9506b4b94e47c4c56a42215421129588a1d1b1511a5385d4389544cc14586d22c8d1e488a1cf6119a693b0144546c5))))
(br 97
(br 130
(k 7 12 0x83a1623e32950f68089741d522da95cfc798591b8c9f49f9353fe4e1221ed4e4f89f41c9c4fc2d824fc41c9c93bfd2e4650b24212aa7a3ed67fc9e0e9d24e29c9f215fe24ea73d93f27e7fd252e3fc9720d824844794f270a793bfd1183a34469424a582586222348ca2aa112a46b064efd)
(k 7 10 0x36a5248490c1d3a14e43ca51525494a2b13053a15021033f3fe521073f9ac851af510a232c111ea322aa14a889a8450a02959a8a125513455311ea4aca51a4649fa8ca9152539318ca14305313290f8ca7427d2a89a3622fd))
(br 130
(br 70
(k 5 8 0x12b29d1513b0723283b043d67e7fa0e455073386b48d1941c35bfd828b246939ea4b833bfe0ebb)
(k 7 13 0x1ac572ed1927e5dc2c40906c508c97c7b4185d0ae359fe5d85d2ac643d9424b8f30b0f641b152a7d13b41a4e29a325492b464fa205424ad194abf43e91e14f273d45313c90c1cf64584ce7e7b0e2288eac10fa2892138a33074190720e7b3c90720d521747ea161bd23939fe839ec7aa569ba0e7fa2d2e9d))
(k 7 11 0x4a8a1ac8ad90bd421d5b15202154c51b5ea0bb8c8f250a55357ea048c92a3a83d1d4518a87927485976409294c5172ee323ca55fa254a091b8c9744d5069d123aa8959590f8cbf58b1126a8891622cc19092a1825da558a1165da2a4b8ada08bb13a979ac85ea223150ae5da55fa8d))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part17 : ClosedState 218 (0x2200100c000080000000000000000000, 0x2000000000000000000000001ffeba0120000000000000000000000) :=
(br 81
(br 65
(k 6 10 0x15d07d358f929f5948d3599c9c5690f3f10956a3244a7e304894fc5eaf15e45c46c543dc14e222582f515a448be1ec5f224d64ac7b22a84a22891127a97e66ff)
(br 85
(k 5 8 0x11130a349d127359cc4a91749d12af1127ca2a22582f511a4a9125d88d224d6ff)
(k 7 12 0xaf182912147d12248ce288909212ff213114657a1d471225825f07317e123d4919a8611a4f92454a0e70988844a2a7114b49222950a54aa92c17f9ac182912bce22bca50f6913e8c11ed2a13a15d7a911fe8485e7aa348521695122179f43e90abb2f85e8f52f4ea17c513ea44488612f94a0d2a5245828d2127aa2cd66f)))
(br 74
(k 7 11 0x1074642ea949142452a0a294738888984a342086b5e88cbfc7fc5c4ea1238c1d4e7b0a1919054b6028c93f8886d2147321d198a85dc45120da870e67b0da4ea261210e8957aac1ce122257a608c1105234756088d449fd5e83)
(br 67
(k 7 12 0x21e42ab4a517c224ba338e2568be8d1127c8a1226b282a221ed15205ea15a6d1ec897f8ad1424295a511ec5493a892986a8ba469b48491a8b274beab21e076af11a4c95b0917e4e2bca94dc57a132704f14c5f8aa4e91a7eff1788aa0a448f6a9152444da2d8e63eab4d61ccae83)
(br 130
(br 65
(k 6 9 0xf94d523222496467ccdc9b97a7d115306568c93d4ae7e1f49d0ccfeaf0d22f8bd2bca61fc7b27f239583ec6d098cbfc9da6a274a10faa93063630632f5)
(k 7 11 0x8ca443e9230924e91a32ff3d40baff40922a11234fe12232839aca77f8a793a344dd824dd4e1825f182539ccbb17a5dcfe122ec83a9dea05d29a84858ff0757a2c2bcfe3e88112524a7d969fa3d53aa92f4d63d47abfc2755f93c1d4e7b11a49d5e0a94091b277a8af2a43045f3594e9d26435942539fc398be7aa35feab))
(k 7 12 0xa11828d0e27d0f66088d2f6129113520c910e6815091a13593c6c9ac3d174544091a73558a10fa39a34915dbd460902488c25d8c14582cb549114f112b4c14686097c7342443edb3b49d42a514a46e5214b2d26a8d14aa114f8da5a56d062a4b632184712b4bd296122345591aa720e22ff)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part18 : ClosedState 218 (0x2200100c008000000000000000000000, 0x2000000000000000000000001ffeba0120080000000000000000000) :=
(br 94
(k 7 12 0x4ea9c7ca1246923051e4224ce950f941839c4d1240511504338e24315d0b4a879222951c51aab2267c90b84a02828ad105888e2409762a44ce68b202348e242c88a95563c89d3e50642d1741c20cd238c55161f271213114691520f331192fa343f42c5748a8c1c5161c453a1311468a548d2229430923093f4f211a48d232721653c1e0a7b)
(br 82
(br 81
(k 6 9 0x4048911a41e16950fa4590141ce61823e8f2950868b11a913791c4aa02495013d91124f017c907ad90105148c9c88c1e1677)
(br 61
(k 6 10 0x88a2421a1c489127f0f9668fa5f1164491a1ea83a2c4ea448d12280c2e0a3fd2710c80c2d0e7711a274f2a7)
(k 7 13 0x14c4aa026f21d170538ac1c29889254de1be0e1f2538bdbc878cd1f2a10be8d1f911414cd4543b8bf0743cf53785343ccc2560e8788c982889742e92cbe2b4ee43c2c46a0a284791fa9c4087320a889dd1a4384690c3bc2d2a1bc770890bcee8d116144ef0b12a2551a85c44ba4151323582ab)))
(br 74
(k 6 7 0x141234c195c468ae46616205192222e94c87152221dcea468a12de85c44ba389b45bca091b3325687c2e2289)
(br 70
(k 7 13 0x1cc4b102368c2258dc3fe664f1358b9453d4ff9999c888cd87923225fe3fede2f22a60a0a19d9a7f084a4e8bcd4a29f28ca13235181c6465745e2645d494d49abd49ac2445d2338be59a0ed2d0eb3f8283fa171343c89c5e225f10644c7f4493320a899cc7f9392b464f5224731fdfe470e23c828481a0c5438c248da4ef927f1166888c24ff49e0a77)
(k 6 11 0x42d134948321c2290e751fa368831dcba1dea685a0489a7af905d4d6227ca244399a82a16449f2a9226669520e269828809e4889dca11c438a22897c86f1ec4cc717c8f6831f24490b3d9dd029d)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part19 : ClosedState 218 (0x2200100c000000000000000000000000, 0x2000000000000000000000001ffeba0128080000000000000000000) :=
(br 94
(br 127
(k 6 12 0x6f1e4952a23ea228d12284842923354b4a58089688a918aa222450941d154451aa31330ee916a91a4ce46405090a34c91b1553a0c25b0125a714a90a4488ac451aab)
(br 135
(k 4 7 0x1270a54ac241f28322cfa4894b13)
(k 7 11 0x2ed23271f2958bb9186140491976919388aa4ea312b8aa2e0f091155184aaac8a8f6a307b519f6121071e4df270af1307d1dc5f454debb1132ecbe8b488899575324e7b3e440516559273d9117c97d4b4f202309013783892d809be26568a35491148c91a2a51e4e2b6266f20a14435c4c3b97cdebb2468aa264e95a8b4887d222950de910914053b0d27cc4cde8b1124aa021026f22e2693aad4b3f)))
(br 85
(br 127
(br 70
(k 7 10 0x2c28ccd4a698226b13a28651327766d043068b292368c912529295062af52de1eca58da4e46529504c18a895b34f5142a53065b0519a48c8730821e824cd2448cba4c95b3550896c8c9eca4a8cd4e2415830913346e2a12d8a94b3d44c32b362e2542ee5b139f9334b4c14fe5711)
(br 61
(k 7 9 0x3d44e9154a99a8119a609154d602a51466692a8093d2b4cd8aa6453481102c1102549c53a53439a044552d809c52a134cd2469d4cc14969354fc7f51ca78d93d31280959a18b2cb67b3f998a53347126696d365711)
(k 7 11 0x3d42ec044493d17654cb67e4b69a60c442226d4a93a60c1425a9580932204c19486b12d80a549982ddc2e90a456524b480a6695a5b3f1124d52d4a94f15306222549d096c454d4a84a97543153060a454a918244d8c9695a0ef15669148498244a753341)))
(br 135
(k 7 11 0x3e489234872168aa549f929445f2608c14454b091026a9f2424f930481528f99abd4a38fd9f8d5234f58a8ad454a7a925aea33513f9ac6c56a7b297c8f96084685f5d9354a4d622c8d53a84c152c4c88889a828d2829911b118a9393f50910e4a87746c454a2c244e373526693c548ac45f2cd)
(br 159
(br 137
(k 7 11 0x2144697c889fc22d76ad882c9d2d454de48d354b4a0c54ff4f22a7c8aba36233d0fead11242d1611245a844a91656c04449167ca17113784497c2ea224e91a6b3fa94214bb3591549d5b112bb2230b2f8409422b45d5288da5b11469acfe87)
(br 132
(k 7 14 0x92cd49aa4a5d0f641c8c4aa7a92c44929151494c9064ac8e9e2564e6f0be284992364e7f0ee142608f27746915458d6274f62851248c92b34bb08b224be336024452b4f3788297cfe1ac609ec4a9bc66a0a7f93a94358a227a95284622ecbbaf7339187ca233d44925454a3a17272827cc8c368f99ea24de224468ba44559449acfe87)
(k 7 11 0x9ba7a254a19cc6c8aa232d28b2316148e2a96a4a3e67b7726e929371430591a162b62f632562af33267059199750c48eee265f254cdf334ae2a4d44dc9588cb62e455052f65dc46374f040c14f94e92a0ef054551a1dd323e5051024a9327cc5482a2a80a6f0b3787cc5c46c54fe22b0b2165da1c6b089859ec808878aa0a2244a9127b4552b859bc495f221e2a2b4cd808f9829fd4b27)))
(br 175
(k 6 9 0x11b27a46c51b062a336024f6332719a455eaadc5c8098228d3a495230a59ec9e1245442a8dea213231f2858958ac9c2764f17669bc8ca2a7a9251f32784892c242fa2b172027ca123e5418ac9d9a7f)
(br 167
(br 139
(k 6 8 0x52852cb6b246d2d283159ebd458df21ea7f608c12471196c4c4e5355062a4e6024b496c8c96a8246c562249df2cd)
(br 155
(k 6 11 0x94a82c1087b1a66f924e1f26aa8280cd54584c8c6096363d579187310f63294c12af23246bb938a9b065b132028491aa09332265060a7f7ca571b2564cea646df311)
(k 7 12 0x4f51548d594a47ad04a09aa8cd34a6982528a5255aa334a54550946d7480a0aa69414b62b350d63d4cd2b84e9acbb43be43061280a324ae0a4544aa0b0909d80c4daa25b153054da08274e241c24504d6425235dc4df26f15a8286b5091a26aa3c4c46c15ea0d623c4d4a212f92032311b1522b4d668a55344295aa6be4528ba3897d0e7f)))
(k 6 10 0x1051cc426467cb34f521294a5b132122648d3d47ca960a14a8aa35491517a95aaca46f98994d4544ebe59b2724e4953718288cb4b1c9c3065af58991349c7a97d9b17))))))
(br 82
(br 81
(k 7 12 0x8b2350b1ac35d3c1f54f438d51e52288aec9289a8088d3e8269cd3b18280c9c4342d2a11ac11178ca0e952f8c110760a54455828b1521a4651843d966722369e913586aa168710e4a88092b0b48983270be2464f5f2024a8953d9272ec4391715465ab4f3b9bc3d9aa5249920a956094d4d42f8d67b29a4e95ad58086f2024a9ee222122560ac14451aff)
(br 83
(k 7 10 0x2547a97c7311a1fc9c1fc4c84a2e1e505938731ae266f0f2425aa1bd321e52a0fe35a44a14451aff11a3e4f22448d8992b0f1073d4be41e764b517898609e446a54508a113c4e1e8b08292a81469273c927234f5132408f29d3783ca6488a341e91a3ca55fe7b)
(br 93
(k 7 14 0x1cc949094651550a0288c4c2565aff112489a415a794892ad51422b4cd44be43b830ab5422b52244c9588a34a784891a508fe26101244f23e542630fcbe53d29495231aa85cfd170d648e6e40448c467f133793d424951431387a2c489fe2255a235012e88d11ab3bfcce23232ce50b3e4be22d0f08d88a1e5d2b4ee87)
(k 7 12 0x2762562a30cfc8aa323b8f22330b10c21a16471dd2a29f15359bc454be17e767f085cb67e45c9198491c54ff1314566a4a80945466264051533448a2a8711a668f92362b133fab44567a26f3d9d8c18488a97d094a89da52a3b06270f))))
(br 76
(br 83
(k 7 11 0x4547f20e28c732ee6e4e9070f9938f2831ecff091f22b507132264247c95b1341c3c8292a4f50591a0e4150921288a0ac120b07122428fb1522a256468d5190514715418848a38a94982c8c328f2569ccf6ff)
(k 7 11 0x33443a27153e41ecf9669fc89c3c8586f9388353ce648a2625484a2b497f820e8a9f27737b35132468aa0eff54a8c839f2549424d4cd3fcf92f82fa0ecd19a89ab51643832a9e8713c3190eff22a7c8f92f9bd46bb))
(k 7 12 0x244f527e48a3424e8aa4473849ea6f105464794a88ad243ea551aff2261231543923454f91177a88d93a2643cfc8ca128aa261ee02ff51ab47a87c9bd0e41450923157faa41b48943882a2a875482f9bcff0a248a3546bb0a14583e6270f23696a2aff4190949c8aa1241deb5f1357aa264ac3c0fe513e87ac1522227234191551bfd1a20a51bd44e87d4688d4abfcf6a7)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part20 : ClosedState 218 (0xa2001008000800000000000000000000, 0x2000000000000000000000001ffeba4120000000000000000000000) :=
(br 122
(br 84
(k 6 11 0x2149d0a190cd498a56a3a729aa350520a9f11a3d89dcb498c5d1b51a0a89b543e95a4c51ac912a3e91ab1)
(br 154
(k 6 10 0x9c90a4ba74d51aaad20b6911a6a95b4d08d82a3212d4aa0a81b893d25a81b0889a353d4b5424ed3345e42a529651d4b8794b9392752ca5a964331)
(br 147
(k 7 12 0xc12952911b30693151314b496a52989ed4a4c4bb6ad2c9488bca54a255926acf45691a2631b102a4c65aaa30814b88146842c6c9eabb2d4a8ad2628d55885235462b4a341ac42be9a5054d52d47546ba285454e6370515a2ae5282846d441fd1a4aabcc1588aaa93294154b21)
(k 7 10 0x2c50f45d0520e29696a090782c84909174cd5e4c6371516289889963478d9052c6424a53120e98a841e4a398b2442ac44b889509632146d44a6905a991b45e6251c45e974d9694b45e524b6764c4619aa52d345368e4c652852cea8ce44c696a6cb6564c43e95b3b277051152c67695d064319))))
(br 130
(br 128
(k 6 10 0x14a9acb412b19a6a5a9ec6c9ec8ca28a58da729a9532b27a9592b54ccc4d57a294fa4849cc8d3a17b5f455359e8d52944ed153d52d4151e324e52d25ca3a965727)
(br 80
(k 6 10 0x186a535430e9a9c9aa18739529f484935b6890d353952a344692b12f27619569d0a5468a3a571b4ce9a2353520f5196d24a891b8ca4e4cd4b48c97266a5a966b3d)
(br 74
(k 7 13 0x9aced2328a9194d9dc244e6561e4a553676534a6cee9721054c8567af8a6d9e824ae72177414a696a392129a3254d90a8e772715628cc32ec6d2f8c119315272a52726d2bd171b27295a468c8a5c65094e484cae4e4cd279acf42a5622069a12258c6ca964895d2d1b25aa9256a594d8dc664349)
(k 7 12 0x5894a8d11a4514a5eb246090a2f4b12951b210a348a22294916090a339529d0ab30d3a20e91a76a3c9c9da6b15236675e95228aa6cadaa7108a9c51a6495249d2b277215e89f30d3a49d3b20442ac54a7d))))
(br 106
(k 7 12 0x3248caf446c8b38922ad2844f5318d9192dea0d0c98abb3b96a4617a5095b67237479ac4c4b67a988a19a91a5495a534a6cd632a32322b59249d4912345c64e254ac44cd278a9278d91b5151514d8acd449cc7195189894aa2c6c91a5693c652a48ca3cd51b89c049397649cbb388bb4684d2eeb245464c9cbb0ad9a93b8c98c568978c91998a2a8d518a9a931949c52c556309)
(br 138
(br 82
(k 7 14 0x13508d5688150d342b51ac90ce409238098222901244c1649192aca111493b24aa465311f53d2764b89f50d3461b24fe262a1aba50e2e9a91bb3c443da04558baa146a5499a762b51622d5e45d019a86093d534a6d251621cec9dc8e325348ca634b4cd3b0f6af93c848d8bd2b490a6256a359294891b2529a1846d9d474866b1324e90982428c907f56a35162b49cc647d0fe458ad46b24f6b1)
(br 86
(k 6 10 0x12125445a344aa4225c7f2451aab0e23188923238a54d2484954f9214451abd12a90a64899462ac7b1a52a4c84a9ed1628c519a51ac918245a12254bd348bd3e91a0d2952359222e42b1)
(k 7 11 0x712a48d26a5492d2ea24559922acc93889f1dc8946a54558c928c98a932125a64cf64e9a9530110a0fa579833b48e422248d1124b97498a36853062625c85235464045d146398ab23516579c48da1440992c14a8c112b2111b4291a559c56319)))
(k 6 10 0xe62aa2e90d144b976a1a544fa9427b3b51c4ad34bb8ca4f0922246491c9d2a4ad4749d4b011214c52a23691c85318c95a25c4fa9452e1e8dcc6224ad172864fc8c93cc60335)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part21 : ClosedState 218 (0x8022001008000800000000000000000000, 0x2000000000000000000000081ffeba4120000000000000000000000) :=
(br 122
(br 88
(k 7 11 0xaecccaea43314b43c93e429474b92a2b4854189525c792144a9221ed0a5555c9c8ca4a2966224f2d4de2efd2be99a5a7c857a0c3b8beab10a8bbd87b20c7922c2962e97b2a340f67d0f6959687b2151aa9)
(br 144
(k 6 8 0x1829a87d2755213a42aa5862b556f9112508af1bd5a4ecab7c9514dd3b52c17d56f99aa3493ab24f66aa5)
(br 137
(k 5 7 0x45b2460a2a4d5f2c31aa9a9f2ab22a4d441c9cab7ca34285fa4d63251e4e28f1949d82a5)
(k 7 12 0x4ec9dbf452e2f35081102a1558ab528d529583271022053a4d51a23498bf527528a524e8d648a53e58208b5691ac91358ca96967913d9894d52d09938c17e9358c88913a339ed520a6a5b1960b55024c4b19869dc64455563dc9ca9649274d4aea6b4b14260860a63474ed861e4a14fbf54a14d4b5358ca12a110750d049a935a5cc51a95))))
(br 126
(br 137
(k 5 9 0x8d27298b0c8ca4a8ad74b4ab693931a3a6e4debb41137aecec2558652a2a2bca530e6335)
(k 7 11 0x9ba7c4f8f2a1a6eb125a4e98215ac12acf24b4c14a9632727aae84a93ec1a49633b26a4c5112926b5289f1764f9f4a68ad4f9aa734a9253548ca95630914960931454c12752a2145e2627914a8a9824f662953294b13a974544ab0452e92a528ea0c2488cc494a973b8cb0c1cc8393852a327322d2a49c4acec93c5d62af))
(br 138
(k 7 14 0x12d26b8b12d9e9624f4b1a484292ec113d2b4bdaf93e8b9089092aad4b66a22d1b3b25a9a9524695a1bc37e3c4c57a60d1ca38712bd0ca93e8631bc608c94d4c7472354b132761ec7ca83434ee7a898a5245832712144e322ab1949ca1a8f3126b5944ca197a4ade4acd365a1aa8914aa12542f69290c6582c32320de8322e264648d5888b1ec3d9168d5293d49d1356817632549cc46a2d2aaf)
(k 7 10 0x11257c44a3ab24c51988a5440982889313e64ea5232484ad18190a569a12a992b66227b1942430e7b3188cd44c66a12a7b6494a4d439a4ea54f9473248ca956256c49d434d64258c657a2bcc313161aaca946623251358c91a294aa93baecc4c1899254c52729a51e5b195893b09d529832706350b0c29491569279ec4df2d5))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part22 : ClosedState 218 (0x22001008000800000000000000000000, 0x2000000000000000000008081ffeba4120000000000000000000000) :=
(br 87
(br 131
(k 7 11 0x465272a4939278493249d4a49c58aa57b2513b8c8569627ba185e962831627b1291ccdea393c544668a545199d88d0712f48d418bd2548d519bc3f2969da4a7b93c14468c912a46ac5522344692ab12964ef5)
(br 139
(k 7 11 0x7cb243da9428b3d496428d93149c54c960249ca57caf4519624a8952a8b1549314687b3e48b568329fc8d1627b11a8b52c5439916142ac9cc8b4a93d0f75b4ac4c88d648bd2b6b2b1c9d46495595894355c41987271076f89bf49a9f24a5354683e5314554645a359220c9122c8115c7b106458f68d255621cc3c915469ec7ea2d4af5)
(br 65
(k 6 8 0x1024eaf45ea0a8d1fa7a88d5eac44e89dbbb0c2360a274bd51962274ad2c45e85edde0a3d56243479ec2362a235137e87cc4dea2760a234f920afd11a98a467cc4d7a1ed866f)
(br 61
(k 6 11 0x1193d45e94a3d51b150ad448fd275321127a95b154248a9eb1946a8c46dfa29632484c97a9e43f51a2354a235eab101e6469d0fe3ea960229452a3e322949d7a91b05)
(k 7 11 0xda2e85d32a545285d8aa34255024891a6f13a4a91a7f13a4692a8f04aa3c9912a194fe5d1bcbd8a895162a525252c64a6a6a196b258c55fa1212e93238a541948ca854a7ca3e0a730fa112950955e95a573982f4adac8a2573b8c14149d1822f93abd3244a93a7ca640ba5f8aa467ca34dea3)))))
(br 79
(br 139
(k 7 10 0x1151ec96a2a731013e4f21ac735d8225571548c9cb19534ad7b0f929535909fb63398c12c451535b5c845054990d8e4ef51565088a9fb6f2872746e7a0f25088360bf47ec4515a59111831514a9abd642c3)
(br 131
(k 7 10 0x8ca2a9d8829f26acb4414f27b93a948c8b13e64e49d4a2957a6a92b4cca1abf278ac2446896c1482ced5207f529e4af9212c6d68310552aee4ef52324468650e42bd8d51aaf9213210359bc8d4aa431513b3787352c164ec3)
(br 155
(k 6 11 0x5d94b2746d110956093552c24fd212889fa22d4a424fd91cac4c49588a12529aa7ea24254e61cd4aad0e65d91a7e8732ee6a534b1cd452aec39a6a839388d2a5330ab99841a058252c9e0a22e36f5)
(k 7 11 0x828ad1fe2a416468322a91912bb08290591c652b4a883569cc7c8a125481609154165635515448c122632c30b18aa124e8712748d98291c660a91232224793186b5d8c14ad1912d3060a4a9bc8c9e4ad3989514d8cc8505112569e4f6a514a558a51e4f65f4c12953514d52c551b9e841a04a5589414a4a5282aacd51914b15908485824f5f37d4d43da960af5))))
(br 71
(br 131
(k 7 11 0x52a96f5454a1af7092767c9aa27551425217a83894590942c3244a50918cd460a5054d8ac9c9ba562ed63a18e61768d0e6a97a888a13371aa8ad0d864944ab5492be49ea5b15162f5176b9a5699c164f6f)
(br 139
(k 7 11 0xc9264b1162398b14849d93a947c8958093d146f96a8a5a6b2d0c9afc6e2a28c4aa4f7324eafcf4bfadea2cadfa13ad514afd8cb0c6494a486c623431a2cb19ecbe26b1b1f32145446d622346351dfc5096290a2a51c52c952d14b2b7edbd8625a90a2b4b25a98a4363398c9242a5232204a53d906b193bd45894749c4ba429ca8e8b52ab649df313)
(br 155
(k 6 12 0x3991343256fd4d46a858bd5f29894a0bd7c94b5f1f26f3991327093be64a262bd9a8b1295ea3e4a582c84988ad7c9121fcfd529452550561c44488b17a94a414f51ea5ed7d871b14a44a4249df313)
(br 175
(k 7 11 0x14d2947abe45694a7a9fc9aa62a6a549ea929a9f22b69b5929a2c4a52564a7ac841fd257c84ace699c254b0529241642958c9575219892120b092429d52c64a0a6aa686a95a7f0e2a6a56b227ac95360b1514698a82a48f59a844af4fd2b6b214afd3d47abe56214a8acae0a4145e9bc82aec588a5829eee71b)
(k 7 13 0x8a9014265656a545e9aa6494a1ea7b30c61a8e2a244f5296374b1ea534f69894a5261252471106a4bd49595b098a83dd1e3615b15494f57cac4a5ae699a6a0f7472128acee567cc14829ea287092754b212261c6127a93a3d4994cd494b48ca276320b212754a14a5897b3d27b1915b214169a2267328c575499d913a1af627b4999c262a20b2d27499a863d6e220b3b3fc25f36f)))))
(br 63
(br 175
(br 97
(k 7 11 0x10914d4a895534d584a3690c548a8a530632455099e88da56b24ad62fd27a304a58c890c6676242c1a88a59293d7cc147c9354c49a94a46c85ea48458c6c4ab062a13a7914a3c91a951eab17ec5c848909631b11a2c49d92a37097a88d4949da57271f260c6e0b37)
(br 122
(k 6 10 0xc114458a7a82b54a924212ac92964f070f21e5824f5aa235631720a468a1235628302fc6c90a0a3ca37275293741d2746aec909631cc90c5e6e4e4b18d973425152c4a09179ac864eab)
(k 7 13 0xd53f48dc5445dfa0ad4ac544c942fd6094b2c63652d214e890a36951f3012ee0b2722a2560a4560e41d173b24e237016a93b237278a81f31b5dc9e0a910f615b2535495bf562162f92b2a0a6a98a9afd4567a2c4a6be642099399ecbb828829ab6f46c48d2156a7b631aa4950541c9c7e9aa82aec589fa829ce6e3e49da4eb127629aa593c5458b560f09)))
(br 131
(k 3 4 0xb19bc54bd527)
(br 139
(k 7 14 0xa12c439b049d243631aa8aa4425b278a92749493cf493cadfac314a7c9634b5aa11a304a16a962a50b192b0dfb130a96194d3e51a0e681304f9588b152861d1c8d10250a94b14dc52c94b1ca52b7e8fd8a8f930c8d102b12964251d1348464a0cbb58e4ef5)
(br 147
(k 7 11 0x14d3e4529ab1912d9dc55230c34a9aa14a61a562b591ea294c38ac84b5a4648e6e4f4f5466760f661cee57051f258e522ac8391c4c3e54153523b18a89139358d8623290987633d86348d763f2562b4f558858bd54d3e67a2926acf63218cab30c7b0a5324f6958a87b2ec833e43dcae0a3d433212732ecc320cb4a2b4911a568f261be62747)
(k 6 10 0x18646962f507cc85ea49523829ab091f2a3a0b131eaa9121849136ad0c2b525849ea3553d2b626a49093d656fd)))))
(br 97
(k 7 11 0x929ab091ab1914a2829da558223498a9a95848c14c636fd1463252a8494b12a50a96a38d88590c544a94a8a891276356329507920c859ea844e5454a9224ec0582425257cc147c9824944ae0b27849010857c983058dcdc4152b908d54164e4153b8c8989528cceca0a7684c9e2b07)
(br 82
(k 6 11 0x3046d1e48921493c5c22a92a0b274a93a550f2305091b4794a895828953d62efd234468738b9091e484c850593aec1ecd5848154d2255ab278c86aa55faab)
(k 7 11 0x24a8297a274a36ac9c28e4e38c542647993aec4c8631e4895e8c92648caf52a232958294d32495cddfa1fa95225076a9cc8a907183154045692b096a899176d52345dc260a911fa304bb4891256893a2e2fa8c79468a9234839ed2a0914e502c12aa7e9ec1b51a42912bb1465d97c84a0e3f62e736a84e9fb174548b9094c64e8aa547cc8556f5)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part23 : ClosedState 218 (0xa2001008004000000000000000000000, 0x2000000000000000000000001ffeba4120800000000000000000000) :=
(br 122
(br 137
(k 4 4 0x1414a5211aa4a49fc854b35)
(br 65
(k 6 10 0x22ed52c487a2b431632721e2c48d8ad0450a8652e4f2914b9891b52e533512d116c9a5896a1e9745563192529a9414a55627f274656321)
(k 7 10 0x1352c458a6b194a4948af4a54a58c8493952236b146a6a43c324fe46c56823248d5049125a9391ab1949274d4a99089f15e4fa9491192c114b212beb18ca5454a96519596a88b9598ad0ca3c9d6256e6a116b3b544a946c92ba8aa5ab18c8a126aab23446b244552d4aac652284ab10794a344ed3f9393b8cac64271)))
(br 140
(br 106
(k 5 9 0x27a89c6d2d146348a143ab6898e33512a3892b45563091099aa565164f01)
(k 7 13 0x55454e23450d24fa944693e809018489713ea590cd428c8748506388834a896cd5215590128c60a029544c12a89d4d22809428724e9d891c066b215290126aa3202608bb38a54419562551b13086518af2947d13e578fa714593b4c583215e8c12bd0f22d53146284a35793b45c859229ea3ca4a0c8d274b4a1a5b5308b28cbb38d7c4f676a0c856315))
(br 128
(k 7 12 0x17b4fc4a953575418989fcf54191c544f93248d135297b2d13f8accc5291b6a93f28eaed2c649433d2969ec844a9aa64d062a14acd0c95052b150a566c868a96c9c1449f4853244ca15292745c4383fa2c999aca350c55136a84fc8527424a5a2690cb57b351414c821d1b51c55924b57aa9)
(br 136
(k 7 13 0x15d1174b25ca52a44b9312bc97469334fcd45753f9e93d27b179895514a2955e9fcf64208d4f96255d74bd07f368b15ea0c9e9922bc9722d0e4b455cfcaf10e8b3893b22cfe95a18308e33d9a84ca0c326daa32544c94690d85531512a255159993f4b4969c65644d3d26490a7a4aa966a25d1532552cd)
(br 132
(k 6 9 0x14109551b54a6a822632d25acd919314a44ac8c94895accce2b430c94a94a2957a20cbd2829ea629513d506ce4f6775d8a9154c498a55ab2728222b414867a505433566335)
(br 144
(k 6 11 0x2773155412aa51f67b4d27b410833f886a5827d076f518955d87b17a4fa0c419fd5e554b12f498a558327057b2662a902eeb73f2af3b52d53989312b7179e82666252a3452a7d4244e8335)
(br 160
(k 6 10 0x24e6d028a34d52650e28d92a927a4c6ff3508d588b1305924f69a9508b2ae862a65ce8e51eff3129f3d9a851aa59313)
(k 7 11 0x9f41946899135e889abd92a908b4393f418e215f534fe26574bd0f61ed5ea908b64a56b343286a2a7aae86b28e7e2f49fac50610e5e993595c52b272364589f9e87151821d16d58989f10e89946d529542107752b73d28c38a544493238c4d1b352c252d474fe6244c588e2899b4aaa56862848d11a9932552284a328f132ca5094b46cc66b29))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part24 : ClosedState 218 (0x2200100800c000000000000000000000, 0x2000000000000000000000081ffeba4120800000000000000000000) :=
(br 65
(br 79
(k 6 10 0x1150f53e47aa35192ea471711a8ca470722a4695211588d0c88c64a98387325487878f517a7c8953e64b59212809298acd52393ccc4a4f97a88d4662a495190c28d1d52a1d4f27f)
(k 7 11 0x3f48d1fa8aa4212e7e8722a174de4860e4309e258479ee4e234a99f88d09a3c88d479ec234a911a8f3dcfebe4643e49a94c9c469533f3788d0d2a922aa29253d6332743ccc3c99a46893b34de7f054a2b0709537c3c8622a7cc9c712a44aa342a51e3c88d519ec4fd275188d4a9be66bd))
(br 81
(k 7 10 0x9508671468fa10c4ac2c21a1707459bc42d1a17a953784aa34ae730f20d26f4a8389bd2224a3e4e249e027b2168b64889244808f234883c2d1642d226f528fd11999c9c85a4ea5439dc398ea1cd7a11a7ca2e735293342d0e8f)
(br 61
(k 7 12 0x132712a44c9533f1014953221d4a4fc9c132cd21e1e0cd37a64a59390c3c9224e8991c95c2964e19aa532464d549fa79fc4684c91b27278235533313292890b24a5ad9530f07eb26029294b2742d0e1129d0e292a6492a227e87ea2602a5669dc11a3fc862a7e99a2941f49d18592a90cd1e53f41d927f9284c8a964a1c2a47f49d92cd07f649e6028f)
(k 7 14 0x5299319117648ca7f1324f91a711924690b3f4bd3248d2b8de8788f8bc4c2f45ea964a295ea41c92a033315ce6790ae3c8fd3789fa0f0b3f4858a0a62908e236c2ccb154c883a2e43c7ac1c184892462a7737c2d4a41c91b04308de3c8e6a5132389dd1a950e2194433f899c3d0b3b87142d1739a1c1fd1e1fc898794ac2cf911f174c8f92264a9214450123a2f0b528f913128492c44f985a960ecd))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part25 : ClosedState 218 (0x22001008004080000000000000000000, 0x2000000000000000000000081ffeba4128800000000000000000000) :=
(br 82
(k 7 11 0x1ac7f224610723f824b0b93ac47f23869404c1184d6971014492a3f866359e41e47d318951f449d12793d8950f642934de0c27305b309bd1e2347925c3e51a732127ea4a3052a80c9cd6a326a7ea163f90b3f54522e83c647f928871ce028b)
(br 122
(k 7 12 0x1674847c863a0ace0fa6bc1c9c0e2a3184d63e4a34192a8d11f0b10f45cf992a42948f94a5698a9294fd0714f96c5d1b454fe495154a4929258abe617591aa24e717c8c11a52a49ca0a349da36f9909bc4fe168d9374949587a2e43d291431b2168da32a3256ce12e8d0e69fa4e87be64335)
(br 67
(k 6 9 0x4044bc443fc8c3a89e4449ba67358787b9f8f91597ccd64f2512707f3d9c4bad52469a91a3f96785901504a15ac98cd44ac8e4f15)
(k 7 14 0x2029e92d504a1acc541ee9a7cc94d50c14a91e419bc486fe1eebe3e47ba787bb3cd412b1541c8c9a92312f357e81fd2395a5c5ebe64b372322c5aa5ac6f4462b0712a7c8832826b4b831a3cf70f12922450be47b929456a96b8a86d0d67b0e2a3378f922c7b484ada8e467d))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part26 : ClosedState 218 (0x8022001008004000000000000000000000, 0x2000000000000000000000081ffeba4128880000000000000000000) :=
(br 85
(br 70
(k 5 7 0x44cea870d691212254a0c85357a9744866b110eea5)
(br 126
(k 5 7 0x9757498cd44b9121b4b189a1cf51324452a1cd2ecd0953790e3348744c953b8d6a5)
(br 133
(k 6 12 0x4847ca128ca428aa225291526f093d4ba44a1c4a90e358ee4dd093d48a9226b22a196127a9dce273087bf915aa890c2515928f54947c8d639dbe6f27)
(k 7 11 0xa51ab314849aa42f5183150de438ee3586b1bc73266261bd06f91214d5ea305214d61248a222552144d4b190854e92e21442a84849f28886f35a5d0e21488a544cc6b4b89720c6da1a1c3e4979ac4c64a6a84a428a899275f327669133d515264bd0def919b114884cd1c4ba2a5d0ae278513b91513cd6c925a84c44e671))))
(br 93
(k 7 13 0x8d15d4f44c899bc3789938a324a8531325291a6f0d65789a5c49d13588f544d1a243271f290c4c90a26bd1ea89a34de8f28298898c4c98d6df249c4fd5246c4c8b8a8912249784838c252a4d632213115883696c73194954c95b24288c64950e61bd22449ad4a87)
(br 69
(k 7 14 0x17a58a623891a2c5fa9513164963190956484ac547b58bd432632608c97a9f417a58a54e62c5ea9127a9090b3f582162908b14861319928468fc8591e6f0ca2a87e42cdf3b4aa94294b17ea32468c6b783f3586b282fd14a48c64de1dc469f4912bc4c7e8f538852bf6263d513c38c912f09212a514a4ba8f138c88d1bc3886b328de28298a42f52951b151628525d2a87)
(br 65
(k 6 13 0x1199393c4718c6f11993a1e6624e913346f24e872187ca644a97a6f39cec3499a1f42eb34f61b46b4396c7e97a3f532244cd318f5334a39322457b273d95b2c42eb550e97)
(k 7 13 0x2a4952944f1325e94a2e94c528e24a852c9cba7714a2791c17b112948e731096a9218a9fa668f518423a5ca9135486122c5217a8a9669cc7e890c263254a16871472962e90c9e4a45c5297a912c46694b211925491a87222909222ba90c24995884453148535849eb0b234ea2646f132589548d2b721219cd2a8f)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part27 : ClosedState 218 (0x22001008004000000000000000000000, 0x2000000000000000000008081ffeba4128880000000000000000000) :=
(br 71
(br 67
(br 159
(k 6 10 0x4548d1eaa9109b9ac7271ac6691a235533312a80c2c1b45b3186d7e91a1a47d1b4218b699355528308d1aaa942e6641a8c1a4da404b126489858d55491abb)
(k 7 12 0x2a4790ca3cccc6b0f30b1328d1452429a9f252c0666a3152469210d2f94c962bb11a484f64847b4c96251d434c5257ca0c588f92253225a8ab54da519271acf656c939ad07170e64cd01424c92651242d4a4cc4cd27b2a0df33722645466cb56346cd63d4f93f51546d762c6295fb171ea7cc6e6e2c462e36f928c419ec6b080cd6128cccc7caee4f4f))
(br 137
(k 7 11 0x18e167d244668f23991242d16c924e3e62eb107d3186a98cde0ca7f3f4969318aa430b45a9442cde1f485a9448af49ba2ed5464c63f87d5d9b4244cd7c85b4b82ac2cfd0faa9234de12239c2cb78738598c308da3c9fd169926a938f5a393751d170b12f68f277c8bd0feb14b9271174717a6d22e49c7acfe8ef91224c97a973181ccd25e9aa6d117adbe4de83)
(br 82
(br 81
(k 6 8 0x8bc64fd09bc24e635a347c8d58c873859fa1851a6f10b46d094944266701939070de3095483c24e663)
(k 7 10 0xb119a9da0e8bc85190c92451166830a32971327f908551fc97245632512e1a4999081acaa6926622194750a69720e73589191bd22950912652a3f48b8b67ca5a64c9d9a45c9fa128cc9e4301216358fe838fd2767f9f86b1fcfd0ff0b9b839c84cd808592450b2c46133497037cdd17858aa7e9cd2a8b))
(br 122
(k 7 12 0x42d0746483b34830591a45d48a541a52a8d2163f91a2364c62a834944c62a8da0e7b668750f2730c2695186f20e7b1a52ac912d839f290849c737ca0e4b8c93d9fd1992822a5d18cfe46be42e92739c8506234488d246a5c459ed2ab1)
(br 102
(k 7 11 0x399b43fa244287f3abe43fa0e1bcda449a41b461549fa53cfe0c654d1d331fe4e15325839ec0fe45b262a24f15809351013dc9e12d526aa0931285922ec8b90895283214d6120f7311128aa85fa1b46913f9da9e494e67b8889ac851b45d1511541c9df29913741e428b89dc862a3e43fc552593925455fab1)
(k 7 12 0x22b012840834ba564ab13e45897a46941958809ec8d9a9257ccf47c9313e66b2113212afd5891a36912495357ccdc51932325621f3274664a2c5ab0711a23546233070735e9ec1948d8abe56242c0def94c8f90c27b6491958c96427d10b8092a849191194ecd23d901455257cc9c4a8f30b5e87cc9d32194d54550b4646aa4a8a9257cc9d6291))))))
(br 159
(br 63
(br 65
(k 6 10 0x19a4d62a88a0f3b08ab34915891b1314725a318aea1b3489a762b89691589aa9724e4562622b2744d9aab)
(br 85
(k 5 8 0x12148c909fb1716245d9b4f0b1234a51b4d7270ba528f914a6d35c4c7e8da87)
(br 93
(k 7 11 0x13588a0290b345296241cb190bd49aa1691c24234ae3d46b37d3c0d26d80a4242d2a25c911227aa55622551a12c6f22aa194d332708aa430b22a80cd49892d80a226d5287ca226d5893313122588da87)
(k 7 14 0x1271ad072161333548c4ca0ea593a76472127a9fa1924748d9a3f49ac569e1843ca44528f264b347d1ae764847e9ea8aa430b3543294266be4508f26d115528f2b10ae8d12246a66262846b0ca2c4c90ca6d35c550e8b))))
(br 35
(k 7 11 0x46d1749c9da169385542b3480a12bd11554a4ed510aa792510985a567642c85c1e4ea52164890a216a532545668f5294fd3369e12566d1485992528bd48a56768b26e92916bb2122459aa78f9254991324486d42a945d8d685a464eab)
(k 7 13 0x52a34468a95ea5c5e90b5291a8b216939928712242d0eab12744c955197655885b3516264a51166d439dc2664e3d885c4d2755897274791550e532768990e4959a7a8432f4424aaab9391a830a51ad0e3d88990e71558d52649112a31a951621cfd1228b41a24426c69d9112354154626555139387eaac83b7854d3d3b9992711b1321d7723)))
(br 63
(br 175
(k 7 11 0x464fd454929f29bc242664a8a9aa2349d7a8d53d51548ac485a2e53d6384a2a1224e9ac7722a8393b34445013984eb362e3d44c942cd2964f2124645d4a8aa4248523246486df378489bbd49bd3e362549bc8c9194b07162529567714a5892a2960e6b93aec295fa8a8849fb371dd9a13591b34fd4848ac1e768b)
(br 167
(k 7 13 0x10726a1f5fa6111743a26cd08d22652a662e0ca335224522c6d2268d19a99378891b50e1326d2b8f54544a95e0ebb1ea18252a6af5898f94d59a8aa364449ac4c546aeb7c251b9b8b11dc529ac899227a8f944d1566a0e4eab)
(k 7 12 0x29452ac47cd44c1484cd1627e8b12964248488cb59b630f9a98fda5947bfc4c3344ca948e495594ad2145c4262a994189e906a193d40525b191d56264a514a6b27a90a32b1a864748d77272122232d8b9239092158c39a172711344517369ad5648d2b4b466c85163052b45d2108966a2c89a22908c68b909485174c9aa9741cdc3d5095d92d2229188b90be49ba870926ea1992f5b18831592baee4f07)))
(br 175
(br 69
(k 6 11 0x838fd419cc3f50b9ba0e234fd42d0784a9e41cee4dd0753cd61ae76a522e48d177e883d8c35cee16cd)
(br 93
(k 5 8 0x851e54a39a249912735a44528ee388bd09aa54284d1c4529ad1aa3)
(k 7 12 0x20e7caa47cc5c3e50a104714ab34428c14a9067322e849f28ab547c8631e4731f612bd0ee444c1236852689ba4e9dc2c608c24d1aa431226b1aa774aa9408e91a54239f28522a4c9f28366835dac794893342c6b12260a3647528992248508942bd423a442642aa14912384b3bb36c622a3347ccf61280c9c488a32554b19a78a307584a548bb342427cc264e335277ea0ce6ab)))
(k 7 12 0x8d3f43d982f520e26b273db34872121e51348af412a41c5d09404f6405178ab5424485359aa49c912148e7e82c93430886952266b46a94425154ce6a06b52c1e3258c8315c2354a6b7ea2c3694a08691294d6264fd2347ea9519459152148723446a9546bb25a3d62e8a8f53e441cdc9522a4f5f313048cb4c18a866b5612355ea4251513248b348744df2719392b22693c5e32ab)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part28 : ClosedState 218 (0x22001008000400000000000000000000, 0x2000000000000000000000001ffeba4124800000000000000000000) :=
(br 85
(br 63
(k 6 11 0x21c43a3443be4208f2c11127ca64438f266b54608554296349d5f858857c9aa408cd1048a1eaa78e685369ac3ca424851549d9a13242b34794168e49d130f266d7c7e415fe77)
(k 7 10 0x1ac7705d42b54f90d43b92d7cc1417586829ab1913144e5a44daa44c93abe0a24e87c8421e2b3166895c5489a4f053348c92d7a99b0f102335163babc730b11644cc319a89c2c6b12a19477668d75f378cd44c9512ac319b0b878448ef0b57bf4368d51852a42c2f1b4814590e224ee3d53f2242f0ce42982849ea82bfc2046d3997cd68d))
(br 97
(br 75
(k 7 12 0x1153350512a60a330f0ee2650739a3c2fa7c3fcf248466a04850da668f2429830b103192f837c2cff3b887a32455053d67e84c2c9099a93a1649e32434798c178433793e10b3ca1260c3c4a9622185b1c8c73f2f8318df0b3b8811b4204873f4251efd)
(br 79
(k 7 14 0x95829ac224d65dc645d8ff49d192448f828f21e48923cd66324a3e88123d2a7a8254353a8d61d8ce910e68f2147d82c2c9fa5a60a12425ea1acf5908609ac8f3d4d54a90b2ec478ce4846d609ae0a8d10911a6d42cbb4a86b3c892c9e0afd)
(br 71
(br 53
(k 6 10 0x26ef9485632242a915154db2d424829fa329226706393a328585518cda430fd0ee8d3392b194fd84893e3c8ac5c4dd2719d7caa73)
(k 7 11 0x1cc7aa327e8fd6698c898734aa348aa02849628c8fd0fd39ac446a332141c46a1337ad8bc6687318e4e18c669cdfa1b4954689d9ccb144e3246d2106d7ecfc46cdeb6430851ce0a58896890c5498bf67f132c44266e9fc16b648513416322446d0ee8c9325260e41c6d4685d3f4829fa8d579012a921849cd2b0b))
(k 5 8 0x8d3f62e83d6c8a8f5a1a564e4cd4854b8ba1f0b08d2249919e1677))))
(br 93
(br 79
(k 6 10 0x2569f154147aa0a3d66aff1ea232ff0ab27828f28513d7f8ff7a842c157120a552564e4244ac9e165d20a7a92a1ea8cbfcce8d22a3d50919d2a58a0afd)
(k 7 12 0x94a264ac2d4f0954661657c7e91a3f3bc3c5891aff08d19e326f11a3b90b8393f3e4be1053d6173f8991312a89c54fd1be9e7f9153f47a99a899fe1ff138a9fa670fd589f229ef5045154d6899dd1b1b4288a91283c2c4862af94c9fc5c4b143e4e8c86311931c3c6f858b17e842cbe993f9fe97))
(br 96
(k 7 10 0x1213d4a4b5480c15132424fa326aa0a1f62a7f1137a9194c43f8de9507f96c4e2a41d014dc96c4e0b0b0ff4c47ccf4d61bc5f1dd2a42e2644c89be5aa12a89c660a8d05e3790f358fe254379ad1a52d0544e164153efd)
(k 7 11 0x1b48a9748ba1e4798c2ea724aa1e1dc811026347883c653f0b11e42d3eb8887d1e321b47711f0b1ac874abf43f4f51eb192f8829fa7a97c2fa267742a34254817ea2a479fc1dd1a7e90544c95232770ee991fa8f858f906d1fa3cfeaf)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part29 : ClosedState 218 (0x22001008000000000000000000000000, 0x2000000000000000000000001ffeba4124c00000000000000000000) :=
(br 93
(br 102
(br 88
(k 6 8 0x12349c7ac2c22e2a7ed3c3b932428854bc3c4b91aff121495054c90a7f08a9c4fd2e82ac55054087341d1a8f)
(k 7 13 0x7fa2c8aa12a9a167f23c478a6ad8fe6f04f4958acd50224e8f1fa9782b0c9f9fa389fe4a9154890a214fe0be4ac55234090b1fcff82aac379161b450d2d898e31541d050e6838da95478fd454893f83f9dd568d13d2266a9288f0e2971fc46a2c5141e2a495151164b8fe505352fa14957e892c1e0a99))
(br 126
(k 6 9 0x7f0feb132426a8f27e364b86f4d662c326a9192e2251b0913122444cd51a44ca3649294c442a5d62f5)
(k 7 12 0x9f0554651e41d194fb0c3f91e1327f9ea331313e918993fa330913e41cfe2c4409f46d8c952ff12230d374f51984861a3e264646d41dfe8d0ba0be49d0b2ec153e4145d558388712e8da754a9134646b1743b9fe2f8ea9564841d1e2f92e5d09585a156212f050ff82a7c518ff4f88da14feb116245b24fa3fca322c4a87f9b4e29f1126f1fc558de3f9dc44e321b4c22553e3781cd2a6d12b0761a3d1af5)))
(br 84
(br 79
(k 5 9 0x1191213e440c14fa46bd43e4ba469fe8c9ea1ea8d82b54fd)
(br 85
(k 7 13 0x1133f4f5122409aa46b34489064a9fa57d4f669ea106cd2355e08da7b34fe4311a2447f6ac8c7e9ea2bc7f13aff3d60a0de832447f414810657ea0a7aa359a6d05d234f53f5aa891aa3d51a11343bd41fcaf7ac153af9)
(k 7 15 0x274a090243b348d19a7c84abd51a8f1f22359a335237ea8c4550e48907668874b8f520444a327aa1c3b922669ea4a8f58c9bc82a2aff51b54224f99394f086929dcf5254831ea41be43362a7aa267e25b27095829eb073e441e324a9dd4622ad51aaf920e1f5eb050ba0b6259d45d4a9dd2e4646a91a7aa24275eaf919a4e906978788d2254725dfe11acd21c3ba2e8390c1c5ea4aa4e83c2d5ec3)))
(br 87
(br 102
(br 88
(k 6 13 0x41d232467f11e418ee21c45c28a1eb617c7755a3443932479fe8621c8f20c419fe4e4951385c54a0a6292bf4ac9270be41a0682566421947d2348f565219883fc9c92c2e0ef522a9192742e0f05)
(br 76
(k 6 10 0x458ae7120e22d133b91e8d156399fc1de6a92c2ca0a9223444e7a459a91526b3148d074a93592c24989494f66a0aa3fd05359292afd07f9fa461fd2392a0f05)
(k 7 11 0x1fa8b1fc42c7f1c5161c47f41aac7e8c3388fe871417e8e23fa163f483c2c7f9290b15c2aa24479fdea5050b2a685aac8ab0e6a810ae204873fa161fd1548d0b5590b41d870525698a4256e2a7f92a113173fd0b9a8fd0ca3bc5493a2e989fef50a22e8e210238cf6121ddfa7acd5560ca22ce4713f49abd4849fa44e2a0e3153f5463d1fd922ae0a8d)))
(br 78
(k 6 9 0x131037a8e4ef925242df228c8746b0c7c9027fac458919232c951893a16f921707618406463d4910eea37cc9d570524610eb1162a30a6a630b378a6ab30e4efd)
(br 126
(k 7 13 0x4197d02b13243e9157a8f59a89a944894390b0817ac547ac5c85c9d461027d4c475102f5589194fe0a8d10637a6a24ea6ca54108742e52a0904469324a4ba409f449e524a44fd0562f54d62a234994d6622ac92a3284a62b127e464145d23482a7c94a0a85a658295)
(br 122
(k 7 11 0x810e2b105522d62219271630b839744fb046d18620d6221d922c4c98c89f93929414b110545a7cc9858b1324fe7d15622a3997d160e630ac49fccc3790d061571320f050ab99a1c95339071b439aac588c28b10e185628338821a1c6f0e649cc39a85764883b0cde5f5183990ea314b464a5a551385b0d1e8d)
(k 6 11 0x154a31b4c1242430e33326638cd455a67191fc4ad019f89db0c4567e9dd251983c2c609f240a6a246468c90b13eafa728148c4f889c8ede99cf67e464264fe6d305fe187192460e8d)))))
(br 88
(br 127
(k 7 10 0x49c1f67a96c8c93a330725c8c91946c541fc1fe93431563fc9e2a4852d20e36a360acd2320fe8b49c91a6296c662ad524e4693a49e5a2328b11671232a311a858a88b28e0e12b2d3349d0e64f9fd2ef5)
(br 79
(k 5 7 0x123246fd1fa22cfa21442a2c2552e7c9cc15d0b459f4baf5)
(br 63
(k 6 10 0xdacd1cc318e618d9a8f11a3ea121b48aa274f15f4960a495fa53e2b236684a91a3ec5440c1dea8b09d849233f43f52791c144fd4f178ee32c559a10b153e5eaab)
(br 71
(k 7 12 0xa310a1c52a4ea2c4b90b839f23a842a2cc6469050e2469fa95849cc25dfa41c75414fd214974a881242732147aa62fd4151a2149742c4bd1c4bbf5054eb0c7e8fd10a519928d8a89d7ca1c99a0e84a2a2042e9c48305d18d06f54164e20ef52b64085f39c55054691525c9c9164ba05facd)
(br 135
(k 6 9 0x8d11a5f08d2fa0c0be7c9cdea1b515669dc9c8cd2162a2149d7ca1c18c717aa123f59a1fa950714e90b192328361a5c455317e8429594ba0f410fa4a91b157aa128b)
(k 7 12 0x3549ea62fd1f42360a255fb0908d42cfd4144291a43d6d463f48594d16534418da45c54929aafd41556cd22a283134ed2b2273d425317ea0ac30592042e902630ae714b82349720eb65d5190b0ba5310b2ea5516f51154144562ef5af889bd422ce3150717a99b09a188ab3439bd41659a82a12325eaa393905246d53d63210e18a8c91a6e45531a3a2dfb4f))))))
(br 85
(br 102
(br 145
(k 5 7 0x711fc9924f05101454fe2c33f7ed04938957e9050cb153fb54959358487f7ea0a8d)
(br 152
(k 6 9 0x851358a9c49fc2c496125050b49e2a7f0e2858fe1fe02255fa1443f47f45994918ab549292a20c369dc7f8a97d4d5fa9910b8a90f7a9fa428a4c55aaa687ac3c0e4ef3f53e6a8d)
(k 7 13 0x26b0941482c04204992a8e2204993fc9449dfa21cd538a164f51a27e8d10e41932a09aa5251b27a790b2171345c41883204da48c9c2446d93d3cde1024191a48cfc859232d8781b45135a35fe3fc4d5ff1349c95a4f4f1ccff15)))
(br 126
(k 6 10 0xc14550f27c879414952d4e50f61c4c2667a4d50f89cc4939232250e1d49a9950513291a54e7090815192a25481354c94d61e1e48744cfe234812553ef5)
(br 122
(k 7 14 0xe28590b49e53151aa8910e4193e224ba0eb154acb449c2b9c5923a86b429b4304893e4879388ca26d54148108138be50b217392f8c12041e4e285be61e30dfe9d0da3fc60c9c854e9fc8ba128aa0a21c5d27cff20a4d4ff5197c6e4542e9029f10e7f24e4862aff949153e6268d)
(br 106
(k 7 10 0x28d250d687cf501043cfd2d2e91b151018aa469f93a3f91b0527a8ba1642e0242e0a8c8358ef2742e2a28d0546b0c9384ec9c8ac64de49c7ca0a8d42e7e0f9454892fa1cfe4d527234f912d9ac661f13)
(k 7 13 0xc3186ff13e505018a9252644f9c4db271fe36c64425134067f0b0879389126ac39f8873f92748c814f88cc2484c8c910d63f9b4c17fa3421c4650142d82919f2913787121cfe1c48d1fe7249dfe3e50a9d)))))
(k 6 10 0x1f4890bafd1fa829aa1dd2e355151dd226f232186959e8897e91911948c14fd4eb2448947618fd648d542441d2a229052328ab54d6c337a346a9fa3e8fd37a642760a27592525196a9324151aff))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part30 : ClosedState 218 (0xa2001002000000000000000000000000, 0x2000000000000000000000001ffeba8000000000000000000000000) :=
(br 94
(br 98
(k 6 12 0x83c551f27e8fa0e8ba1245e2abb15184a328a91580c9c9f9154064e8bc6c97c3c3b8831dd4a44d052230944888c3e2a4251183abc266022ee2228caf46c9a9032743e2a22abb49e0ea7)
(br 92
(k 6 8 0x2332145453c144654e6aa2b0f14a83a2a455074f91553a8c4d92187a0249d2125687c661226a87a33096a94b257094fd278288ccd49f97c8cc3e2a97)
(br 135
(k 6 8 0x12a6aa5b3125a297314866b19262909624c52b3d232464a5cc66b1109ac44a5a4f219e9214f49b988c14c4b14863315)
(k 7 12 0x5453d4c49ed8c83dbc4a93551a328f95389c04a5c1426d4a52d319aa2241cada6e95d2e0b2126a4b52b4c6224b4af1514b95f2b58e33091aa0f24acc66a4b535809454f4a28c19ba0f214d460d460b270732bd2a12184c6482cbc243099a8852ecaf8ccf6b641511404889254a424888af2ee332d28a5152da8c158298c6c4f64ea591f49e6a2362e4848ccb4809218ccd4922ecbf15))))
(br 84
(k 7 13 0x24e8aa0f05112a31ea82846bd505274d641946b912d9082e67ebb46e0a9b1ea6a84664ebb41e0aa10ee418773d8c9405114150738893c144ac54ba26acd1ea82a2b1f2ed42af11551e7e8786ac54669276a9064dc7d4210c9d5ca5c6a89688d28cb14b63652d472c61f3108d9096287a5c90c1dea26b1b25c545374ae4f078288da4ea5a8cb125a464c55191a4a91b49e0b3524e7ac862aa7)
(br 79
(br 98
(k 7 11 0x429471b14b96a3e4b52f3d61f37067878a120e36a7112528a584a032714b4fe4f150a5ab7114557626b0f15e5dcb42246b5d852a34b53f91157c548ac052a1768dc450111f2fc55471724e0675386750c6ca6c9d4a5051b4467e13d84c9e0f2b)
(br 83
(k 7 11 0x1191fc1cc9b529aa0e75b82a2a67052a0e14b4b90a6b0527a9aa4315399053fc9ca9a86a59156a8b5ac7371319a8e72f7ac3c8393610aa541cc18c8b1c9e2a21f377a8428cea527a8c92ad5236f59a8284954693552bd44ab562ebb)
(br 92
(k 6 9 0x8ca5709044cd57620e4e49c9faee0e20c711f42fa3e9d2352f05019e6e41d179fa35764d51987a36f507919cc19092714d46cfe0e19e2e1f487a3e8d4b94715)
(k 7 12 0x5ad0f9baec49c58d4b93cd67a293274a44fd4b8b96193cd6424049ea324dc556a48535135938cf1b04dcd53f93a0ebb10624f1f3b8bb83abc2fa3e464ae38a5e0a45d0f11741e3e0e68ca54aeaf20e11252cd5198baec5d8bb38a5dea4550524e33c6d0f25daaa1))))
(br 139
(br 98
(k 5 7 0x1748920c1762a3f9069524e405112229552a0e3d52d11b2ecf49e97657a549ea8e2aa7)
(br 92
(k 6 9 0x1625194e4b89746c548d92145450642899628d4b946f524e8c94612146bd423c7917cc146c552e95)
(k 7 11 0x1cc8392aa3046c5502bb02b9cccd0ee2ba55ea2544d63e5d92a8d8aabc4aa4e274cd809ea24287976f58c88ca86f538a5c4aa7a24e958d93d2c4d524e50d274b95e4b51250d3549c93c6e7a83a562a4a53d13a4695f350c1536972d4549ba324f66b0f25a8aa6b1b11b98890c6d4d4c66a4b50f8ca55eaa7)))
(br 149
(k 6 10 0x731fc5be3641c3069b67182849076290782a8e4e3fa9c3163e262a695cc593a0e2947ab046094a83a854eaf2421ea9692d50a9c7f213478c86a818d4f4b82a84cd9389699a6aa87094467e97)
(k 7 9 0x12f4dcabab29acfc519075d91924e7718257578f520a7a9c482a7a3bc9c4b4c7194ba8441d4647d271373f27e4e91a3ec14f54bae4203194de9626a8915f1926e36465019394109787a369b25ea0a5b1925b357a8af43c9ea6ab7c7c53582304af3bc9e2aa7))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part31 : ClosedState 218 (0x22001002008800000000000000000000, 0x2000000000000000000000081ffeba8000000000000000000000000) :=
(br 135
(k 7 11 0xa5982f51eb1518af92a44ed4b45d2f5292144c7acbd4b4eacc54a329aa4a4248bbe58a11eb345c305138caf489b162a3051513a9a98af91178c9219aa54254fe6291e3e53ab311a4eaa5eb531f29ea5e2a44ea5a9c98af91f2bda995312a62d7c4a98a7eaa54b599313e4a58955d952f527a2a53d97bf62f1b13d7c8b345e2a0879da5eb345dfb29)
(br 131
(k 6 11 0x4bd431525298a4644ee3254c5496b14536564862ef5408a9212c53d49dc153b5711754e3e9d917a1d8c4557a2870525223d6715908bd2a44a90e4f652a2b15f222a82d165727)
(br 147
(br 148
(k 5 9 0x4249a8a4dcd6350e2efd2427cc148b8ef1512a52a2f19)
(br 141
(k 6 10 0x2cf4d29b2f17aa68fd97acc2ce7a9ca8a3f505a68fd0b350c145ed2e832b0a1598b3848b312aa527b317ea2b3518a4d5252ce92cf5fa4f54b8ac5ca0a02528a0c953a414a2aa57a28c951dd8af9)
(br 78
(k 7 10 0x314a54249a91314a59cf62efd0a5909019a871202a55ec1422f3d6287182be423e9ecad177e93b485352f48caa44ba560a44c95a7b057cd148287f20a84a26897c84ac252119252c14a395901282a6bf62f6f)
(k 7 11 0x89895dbe2e8cbf4535352973b59a565be2f153e48284ac550520a8bc657a41441642953e47c8f24852b175298a731f2226fd0caa5c1566468468b340c0446a2484a0b2f464415fa2aa945290232912414e3455e8732952a8f))))
(br 143
(br 141
(k 7 10 0x2a44c47acd4c57c8c52f4a93dd4c7c8f9b78f98a8fd54cac464c51fe2a548a944acc2a56622a8caf6a6152a195905254c57cddc90a6a7c8fd4ac9e9ea90cbede2f4f95d827accf9548f929a7cbd67367)
(br 177
(k 6 9 0x9ad7c29642479214ea52b31ea10eb37ed9c258c5454f50e625672fd1357a9fa9dab9394c521afc5c9aa327a8f531490a6b199688726a8c98a7323e2b53)
(k 7 14 0xf51cd670e75322e979119ea6a45d359693d44e2a909175d8bd5192117aa395822abd3166a4854b2b398c54548abd4103192a5357a94a2a5195e8aca852d629cea641414b193993554bd4548f5415192e9463e50128b0539cb47ace47a889ce62e95898cad1739bf53b57)))
(k 7 12 0x135296b1ade7ccb446c6c52a568092b7c8a6ce65ac527aac99252a4a989294c66a2242555262d6446a325d294a691aada533596840aa51912e5992a2853298cd4a51029894a8d90bd49a840bd4bd468bd5492b4d451ce58b152264bc9a8c997cae8ab189acf44d6aeafcac549772f8d8f5226a2ae614a737acbca4a82a2caedefd)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part32 : ClosedState 218 (0x22001002008000000000000000000000, 0x2000000000000000000000081ffeba8000800000000000000000000) :=
(br 98
(br 131
(k 6 10 0x959cc489421ec9a284bd3e49f2f9113888d3e4889f25d4aa04295115497a4f9112849f4386f27c50a1d2a223172f90b19c889ed669d)
(br 139
(br 81
(k 4 6 0x9f112444a54aa362565277)
(br 61
(k 6 10 0x244a094a889fa9d2ac889153ca272905997cff1b0cd2d4894087ca748d2e8a944ccd889445092228446b362a2f4a58089d285f2336236f)
(k 7 11 0x17c4551a449dc831291e5662044f41c4c4491a44492a24eecd13e112469f30b41826d3c9f59a1c2f4a57e84fa3446992a1294236822948150a562a254a4ac233672958952864b1b1429d7c84ec9492b34419254650e46440a34ee9527b13889748999ab0a4a4949544d1225513335662f4c922264acdfa1931b27602324897a9254a4793247aa85f271)))
(br 135
(k 6 9 0x599fd0b22a222894553e2549d1c455e6b1b4a5f21c4672166559a1c7c89f5593522a26a719ebe65327)
(br 147
(br 124
(k 7 10 0x5e9029f20a51d84448a76f1028094d52ccd53e164f627452825057a668a12829512a2554315a691f22aa2d85513366b1b0f626a7128501299092df1342cce42c27e025343a749aa929c935456c2a69134267b29)
(k 7 11 0x8d9033f454285018dade85a9446e0a28d4a20c8929452c24b0c55019aa7c82a6a44d0b282a893a3f5395463694c167e415354a62aa9080a9495c548e254892944491b6113f5d94d505358fc6c283258ad14eebd19a506264d5418aa0253632255050fe95a92c92948aa13358d88ad25132727b2767127c44d22a5256522569a9fd0b0f65e902425019a95d3ab3))
(k 6 10 0x25653519153119a89f5985099b357cc6c2a6528dcfc27af95091a489451f2714a8bd3e5475722a0ba9d2067e175354f8812222a5119ac6c256365d1ed664943d53a668f5abcd48d8f651c55f287)))))
(br 80
(br 131
(k 6 13 0x3d50919b25455191274662a264714953d49d198284fd4396c2dea5484a952f514b0546ca48aa324f4f522a8cc5d2b54d2a4fd277ca3c6687cc2c8d2a5ea106a90f6b30a942d1937a560a9d)
(br 147
(br 90
(k 5 9 0x4a5354044393e4a91f0504a8daf947955191662b89f25501464e31f2530b)
(k 7 13 0x2426d0daf95bc49459cad3f4d4ae5dc6c7ca6a8cca45885067f1b82881949314a459c6e6afd1524f92a27ea912a80cd60a8d04f933150b34abf6521026712a8f833859dd56076259dc4f9667cc7e36a507722ab7a548f886a95589512b1f1153f4eebb8db3425494acdfa1c423c877c92b4ba548f9f295a028caa417483379353dace0a9d))
(br 135
(k 6 9 0x13e254f91f244a7c29ace3e3e52927cb385a1c42df23f5534f894c2d663e52954a5c7e89712a40a3d7611ef5274fd29e8cca61717)
(br 139
(k 7 13 0x3344a66a52c9527cbb8c9293e55226a9d135296ae95a5eab27ea5ca6164a498cd49a94b1910252a34409299aaa6422ec64a6a5da3466976a98dbd492a624952b133293243e8e5ea5a89521d9a27c5889cc059a485297aa051a335531522a232f54569a454f5949251394959b156491313f94bd43d636cd9a87909f94a5440ac4a4a4a80b349ac4d4afd)
(k 7 12 0x4848c91a549352eca982935669357ec6c8dcfc8aa323e466aa454bf55617666c84b33e4669faa98dd5c828c97a87aa4b05448732062a4a8ab2049911a894f8455058c882a6acd7e9531b1fb295984eaa5f220a7e9eb3f55e168725a808f54163258c7acfc59d5e164fc4ca0a94acc9fa7dfa4fcf919a7aa047eca55297)))))
(br 131
(k 6 8 0x20482a7482c64389054653a4ed2ba288cc1653270f61be4f6f24a8c92f7a93146525132f59486f29e9f8ce834e89d3244acfd1f0b)
(br 147
(br 148
(k 5 6 0x4548a8657e8fd98860c1452bf67a950a57ea2f19)
(br 141
(k 6 9 0x27482a7c6496a3d8a68f0a614d1e9527e3e515464a4bf69a4fd494aca9a09054949557e6b1f1fa1f240a55827f)
(k 7 12 0x12524a304994ac544abf42654a14acd14a7d5ac04535418fc642a8ea3285d12d2e4199a47c7f5a87b47d0b52866c55194141c59a9707d1fd4ac923285dec828fe53d154150185d2e8a44c415418a89cc154180a2f63b7a3c92a127e838c960a8c8f92d505294aecd6023f5052027ea32829fc92a02a7c2c4850182a6b1fa29050e23794a505fa415137ca132507137902951f2257052f4de52c06de9d)))
(br 135
(k 6 10 0x46c40a449d0795289f5a93a668814ac5c3da1c3f4b5336364786696c8f4bc7c5287aa5ca5c5d3a454a5a9e954948ac66530b)
(br 139
(k 7 11 0x10b464bd0b54b92a25d1e4eb3454a164d4a988a332d19a4a4fe8c89d2666a4c54a2055246440aa642f512a668cd257571ea5152992d2e1619a8154c54b9a7a2a4cd13b4112ac17a9412b74544e4a15d0b1394b90c4aa735309520d5244c9abd52e9dab84e51e43a544ab36c6fd0cd2b854bd454c545292a54bf4ff1b)
(k 7 9 0xa51eaa933448891264a9336375712a548e22d5323d4b1a32b59491e2328aad47e952cd8da1c96a02416323d52910637a75525350544494ce44ea7c88888a6a9d9cd5dfa2227a8f5b5ab63f4f5ab90e1697)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part33 : ClosedState 218 (0x822001002000000000000000000000000, 0x2000000000000000000000081ffeba8008000000000000000000000) :=
(br 135
(k 7 13 0x66c54f523e4bc8a9ea8fa5d533f13fa6a229699a23c5da729fa22b94a494ad459b362a5bd650b92551b417ac84356324f9372a7253554e28f255c98a49519232b9316222328f3544c53f90962b98aaf4a1a4e5493a5a8549422ca54cb52b310975992953a764b6873d6a9272a59a4b45d84fcde5a23d538fa6c12a58a9c9f96a42a97a84ed7d27ca59eca58af9)
(br 147
(br 124
(k 7 11 0x494953044a94192a629d4a48f23e2f50585a7c4fa522951e4e84ac956a292929821cc772cd2b1f12a182969ce3e9f16a8f6aa8413a9592a8a528bb305090c95da1c8f8c1194c9389764bcf5aa1cc586af2b4ec9ba76a08b15065b2582a9c5a9095089528d051429f13a94c7d4ec5)
(br 132
(k 5 9 0xcd12e4dcd553cac4798a23d435053b2772f53af42791e97acc51a52484a3359215386aaf5769f)
(br 140
(k 4 7 0x584b5d154382a8250e5f21)
(br 138
(k 7 12 0xd55052955d3b28a6a972bd20a4a9725e85cac6b9a771f131b5a770b598b3478a13149528c62973054f53f3f0cd6aa1650d5f19ad5a6992516632b14e5095710560a9e8a18217b599fa870528a16a46cfedaa493f27e874d5057214da4cfe5321)
(k 7 12 0xb92f4a09592e5291454a4df3b58e3e1bd5585acc59a3c1730b3794a9f27e2b36f2e5452cd1e4dd454f88f4dc9f25aa92f47314e54dae832b25e5393fb08a79b89f26e954bd425bd61494a2a831f4bc9f93a5e9668f29c9f0979f8f2609415853a468b0a4b3f5e9bc8f8bd4f833a8c73478b353a957321)))))
(br 159
(br 75
(br 89
(k 6 11 0x544848b18aa23472a31f1151724e88937c15118f858c5466c468ea90a4ac25eae6d6242aaa5434ae6b29d85ed14a12e45e99b314ee2a454b98897b16266c55eb0b)
(k 7 12 0xa324a5b63ef923e5dc8422b0b3789c93d02a909d26c8d0a585af43891a9f2a60a13e5f54140a34a97a94d2569da62bd26c528be17d6282882c2e768d11182a4251aa62a484a1af612b9102355f284a0a0ee4790655d2b38bd52119a4ecf54c52a204b94fc56163053612948502f51ea929252ec14828cd6ac5552a1))
(k 6 8 0xf54548d22a5eae4bd97a9b13a42ca95ca7c25e81102b56284862a815088aa226d1427d1ea8aa0a8d5c8455eb0b234354f53891ab90b5335f25ea6d1ebb))
(k 6 10 0x12b111414bd539174e915414bd5cc7d4f1f255e428b890c265e1f34745c8bd5c42e2f6f0bd84cbd2e2f4f910b8a9ea42edf17479212435f53c8ba433747d3ebb))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part34 : ClosedState 218 (0x8022001002000000000000000000000000, 0x2000000000000000000000881ffeba8008000000000000000000000) :=
(br 83
(br 124
(br 98
(k 6 11 0x1e51710b2913a508f25d8a152c9c3f95694c2484936950992a49d5466a8a93d949354e5274a5768d94313)
(k 7 12 0x2ab2d13a6094796852a8f2da184ea26a207149d129d5466b3d1352ae7a12d479833d508794b5124d8a16ac545292726d2a25b3d6a8a98aaf410a7d58840c85134e95d4f55144d2146c4e52a13e673884e63713484fe9d1535553790cb66a25cbb236968fa4291b4e93c52a7d361f44ee42589aa2ec994acb44b4a19092189a7552f5))
(br 94
(k 7 14 0x484a0a429511a4acc498c6444936608959ea62306332d040cd632d5079256425884fa6e63251aa26e4ab93149293d9a9318c896d0c2373d26e6335464c54a88cc95622773d30643112a2889822e66254541305178c8b127d36fd136448c144e32227194789b226c5225566a88c9e57315)
(br 144
(k 6 9 0x14a96cd42156252b04ac8aaa9654a744ea7aa51528d9acc4264f20fa7f5983999d3e4f62e2549f6093b505eb15)
(br 139
(k 7 10 0x232b0a8251e5a25239d2cb1b189f3548ca92956093d0c10cb1b9ea56b2fd095aca62255121566acc67b152a258d51a492f2a337151b4cf65a2c5411aa6489758d44a99292d8a94d4d52d4be322a44e9578dcbd474de62f5)
(br 89
(k 7 11 0x9515641a747ea2a295eb5922a6289d254617acb4968834eaa47a98a11b98bd44f636fd979531fa8ad7c5a5ea8ad1d3b8999c284997e8b93d53a3d5aa0c238942d52052a971924b4c98ca6a2c5522a4a11f49527a4a9ea99325fa15351d29968fb1525248902fd2269da5e4c5ea277138a99d4a1942ae7b1514b1914b093d58b49)
(k 6 9 0x9ba5ef51094c6324d8a125f317aa945d89d21450a5abb7aa244a9279e927a5c547a852d3af509d19c97bd93efd98a2aa9))))))
(br 75
(br 92
(k 7 12 0x2945992aacc445493626e1242d47446324c433c25199aaf45992526b195eb54275528b8790869547c6f5986aacc6aa1d132c6c223ebd45e322f4b34dbf42f6322cc9f7e89f2251a4d9133388d1fa5491a6509546a24599525ea6e7e26317037a549f46c858315092a6a8ca431727ca9528465fab325ea0a327ec5ca96a88ca2b1726b214684692a4ec5c4eacd62f5)
(br 80
(k 7 12 0x4f4fd0e2f51eb1926a52a2a456327a93954d3d09d47bf5190719b9aaf58ba546a86a96a952ee6a2c315354a592d27562b3bd616388a52d4c14dbe43e9fa3e4cd9b8cd3d4fd408f54a47aac4f94e93542c85c549abd51923e8c9319abf5aab31f28a9298c881529ea26b29295fa1ea8aa4e8c9fb1f6aa7c7aa523d4957c92f3f4cd254836a89b8836abd47abe53aa9)
(br 89
(br 122
(k 6 8 0xb111710681589f22066a9d22e4c66a8fa8e8983f9329ad1ec6ab13252d064e5352831f1fa9acc42766b194a840a74a92664ad5)
(k 7 12 0x812249512544962cd113255364c49bc9616bd2c214121ccd44cd662d516a66a6a13a950bd9b9ab2d0d52ad9b35989274d44492ad51aa4daf67af902792b099289b42d7a12a9acc454a6a4de172566c442059a5e9aa24a89a3cab24ad54488f4a44d952ab4ac546a8992c4949f64a26a94cc5492229a9112e9356a9633d08e9b4abf44b5298a9fa44d6323f535e91f45c5061298cd5ab19))
(k 5 7 0x9d2ac529622d4a54e8b52c66e55be455890be4a52c53aa9))))
(br 139
(k 7 11 0x1153e4b322ab925a9797259bd47c885a84a9265ea7e97b590a154976988bb4494f42d660feb37e8d52249527ac512133ae62b350e620c95314fe3f4c52e4475d8c52e45c91cd6a529e9b87ea4b6f1fabb5c8670cf6f156456967f14b35aed8b11)
(br 147
(k 6 9 0x454990cea5109455729baf42ed7a59d2f4d8b34c67a0feb3295fa2e4a4a629552d3d8acd45e8ab4a433ae45cb062b210d5988d516d2a2d44ab55424d51517652cf58af9)
(k 7 11 0x3557218af939c7c7aa42315f2bb1365d89d46cd57a8a921248aed124f4d5236f57c93f59d9c3144b6165daf5123145daf5364d4bd26a52b167a0a95eae429a5dcd53f9e889a5b16222844b5424d67ad52f44a6962951f9eb15f21525dcd54d1424a93590a94c116a4e8fe398c528552f92624d6422a47f7ce0c314e65c9215dd05eb37)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part35 : ClosedState 218 (0x22001002000000000000000000000000, 0x2000000000000000000008881ffeba8008000000000000000000000) :=
(br 83
(br 143
(br 141
(br 81
(k 6 10 0x7d8298a315357abe49aa0b212f45497a1f49d2f4f57cd9c1cd15abade939271eac1b38c520a7a9f47aa749a8d5a3cb5f226aa3cb4fd548c13e5151cd7b2b)
(br 93
(k 6 10 0x529fc4f49c8a92d44aa44bd054f827a7e6a4d496c051541482c96a646501b3af42a49b11952983458292925a98cd5eb211ea6a8f562882b54a596890cc57af9)
(br 63
(k 7 12 0x13d1dd194e452a7c52a0a8913a9695930f2f9c931444fd45482d447ec95525442a60b254fcd44152908323553357ac848aa0a3d4c5a6893c143566a9ca8ef54e953614f596be43d4fda88b14145368ef514182b15f32b)
(k 7 12 0x159232f54e56f29aaca62c3adea12ceb7b0e13e6a9f04fc1633211fab7a2abd13a62be43f50a12afd3d9153e4ba3d6de3f4f54549893951deaf92784f4faa44f5151524fc166a59df2535014f47cc149ad9e5727))))
(br 147
(br 149
(k 6 10 0x13d59d0520a7f0a2c66ce9e9624ee425654d2ceacd04304deac8c15bd4b3b13a96cd44d67745829cc9aa5a356321325eb04a11354ea5af9828bd4b62aa3)
(br 79
(k 5 7 0xd5485052336313582941455633b840b0490a96327313d486c680a0abb)
(k 7 12 0x2028aa0b350b98a85cced3782c849c92d44896b55399a9374a64220aa3c189695694be521b98971fc9ea028cb55374a6c63e52158ce67720213729b3b399770590854c15019a84ecd5130609bcc39833b39977057cd9c3885631a8e1c49dd24de35519456c628e4e4f91568ac86d640505486e651e764310e4aa028c96290d8cfeb3)))
(br 93
(k 7 11 0x28a9aa6ebd15f9bc8496be4829357a9fb672ce3d6429789ea72fd4b627172623e4c18287cd44c17a8c18a860c14f528454a6af996d4c4c4b0aba5ecd6b23e5359e8f94d51945c7c850cd62b592333d968b3af49f14a60c5dfa26d354648aa028caf452a6a8aa32f590d8c294c17a921404f53e47cc5e5a1293d6b6b1c5dfb6f)
(k 6 8 0x405192565c93b050b1414fa469054d5174ebd49097a4d4d57c89ac1656354c53e62f2d17a8b98226289cb4c16a895af57315))))
(br 79
(k 7 11 0xf23b89e318e67f052a6af590839952f5166fd9799cafa6e9789ba6af53f5195fec6a588d314fd224314fd52bd6debb22a7e88dbe460bf43f479398891e576bdac87f0d6bb0ee179cd4a4c42c66759bf48d8a1bfc566b27)
(br 151
(k 7 12 0x5292a59a742953abd314c12329ac846494a14b3d9398b1b172a28b951546294c146576534b9919a5cb480a7a59632c1938a6b14a5166c914193cd4aba972b8dbf4565359695126aa8a74c1151bea5225295ac9494654a9acb49a9354e935a89832129a4658264a8e96304c554452d4b2911b21151a6cd49a966a92a22166a54cc636f5)
(br 71
(k 7 11 0x96a54bd2247a895284418e6f50e67912a5ea75fa972961f2f53f6debb166b193a1549d5e87f0b1398cea513a972c6a592eb37e8fd5854b2249ea972d8a8c950c1435f44daa9d2e72d7cc9c46a6a2cdfa0c2955297b1b)
(br 183
(k 7 11 0x3f44aa2a2ad8b590d58091b8a9f32714a4e91a628bc96a0240452c95fa4f54527b278a851c54f96299446df225ac55149298b278a92528d277ecac9ea262365162727809278aa243569295879276522764a3549d54890aa4b1a88328f24e88946a04c9518a93f5215d8a32c4f9544a8cac62aa292cdc7eada92aa33d12a51aa258ca43e66e9ec8636f5)
(k 6 8 0x1ab1522a60bf53724a3d642294c17eaec4f5f258cc17ea2a4955152d136ac9c545ea9a899234854a93113af911b15182fd518f53f5621e49aa36431b))))))
(br 136
(k 6 9 0x4945491b152568cbf4a587f8dacc2d4873f8fd4b4b514f8da5a5ad2c468ae22b3f55a373d5d91517c9693a890be7cad4528ab8aa3546c5)
(br 82
(k 6 11 0x6742cb912a629fc3d4f24a98b1b22a489151e49514e361e46b408492858a20489254339e572bb0fa408bd3f4f262a8c318e6254a6419151aa633f54297)
(br 154
(k 6 8 0x3f89d2f54f98c9c8092a46c4bb5542234bd5c93d27abb27b1b20244a8d8b150974aa022ec975088d12e93a372b5cbf424246ae52e0b990cfd7660c59d6ca92ee36f5)
(k 7 11 0xb527ac52364f56a62c051925292abea29294b69e90896a36c59ec548092a2ed8a2ed425c8c158e32fd142a8a869e87f42e5e518b33044f45636f527e7e8809fa952a45da058a3143f952518a98dbd4255722ec5dcb58afd948a12a480a4a9692b5088da85eab509eaed0216a50d3636c57c841b157b59)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part36 : ClosedState 218 (0xa2001000000000000000000000000000, 0x2000000000000000000000001ffebaa000000000000000000000000) :=
(br 94
(br 98
(k 6 11 0x1534fd1f48d0f27a524958a9518292f80a332706d224a588a028cc5c26c911231788c1c88a2a27c9b939018b89326e0eaf232a884da32818aa12213354b440a944251a96a671580852d4c4fc5e22a7)
(br 86
(k 7 11 0x449015490f8cc5c80a13371154067f271154467e2a5198b9170708ac861e4f48488d80cd6ce2a48d18c8a8954662260c3ea649d0f8b8792ac8d45a9c468de4d446c042551a54c562e203174fe4e83abc234b18886f1e4809a4910d24898c444ea1ad169b9a8a727f094064e47d2f12748e2b2145c87ac655d1790cd63297)
(br 130
(k 6 9 0x13721099c869649d4b4b66e48c91cb515a49334566b01123a895f46d364de6a4064f3d24e20ea59832f90a6b19)
(br 136
(k 5 9 0x89112a293e256a69b40454ebf3108bd2d13a9c64136894688926d3f35)
(br 138
(k 7 11 0x40444cc427b2199889d4e629b21e20f4b4f84aa033db39454c53d2349e9829f90846a8e48501a5cf62f2711280aa49889b2a73d808b527c8d24298a6d2b3525a2c298d6cb0a63472634b9a93d48d35909214f4a3ace51e7b1b0ae96a625792f1343ea719)
(k 7 9 0x2a73114b2725ea993f1911a53553989454b497d4e32d527a256624c5218ccd48c9234cc8bc9e7a14b2325e98d2c91c2458e3f3322e52d2f98c9e6a555512d34948d4d2a254822d4a4ab06335326e91cd65b01))))))
(br 84
(br 86
(k 6 11 0x4049688f3296a3a88f29d074845146c5446bd45c844e7e458824d51a879889891a874884594465464e223498c65ead5)
(br 150
(k 6 10 0x15329452a0a9f2c4d5115295074c9156a844c4482d25012a28aa22809c53e1c55ec50f50ba83c153e41c8992af546a8420a8d7a8f54656a6289aa348cc55056a8c51138ac3d32a7)
(k 7 10 0x4fae4951aa4846f4fa6c6a8d54da3c4fa9c5c92a22ad547882a2ad55390c0e31562a0a7aabc294b15a9421730713ea513683cfc4f9625289b41e7f5d828a5262c92c5ea7d0d64291e28248a1daa14b1922507829ea112d526a2c29aa6642f52324662a8391305538a3254c912b35415428d)))
(br 139
(br 122
(br 79
(k 6 11 0x9ac8426b21469c4ac91a4c9824b8c152a5442a4e8cac45a9aa4851b43e6a4d52d43e324864ea72429aa3213fa8a929aa832146ae41516aa832d24e9f94a50ca67a29546c5)
(k 7 13 0x14f3106d14e89a0c846a9624692153850acf2927f219e92198c9c2851a07f5793d4b6469fd0531285324c5aa4c4a14854b35282589829893587856963414d6424c4c196c64324d55397212e8d097469429911aa53566a182a5354b143ca094b9ac86328b))
(br 140
(k 3 6 0x13d29d1396b14d5)
(br 136
(k 6 10 0x4c49ecd4a8a6a4d602b526a66ae44f5314a84a9574114a2949745a366aad087cf52d44a0e5789929507538a74096d4d43894e225074a8a5225472d23e87a361f49143d5196cf53ec5)
(br 128
(k 6 11 0x2e4c913d5389f29ca14f66a2864ea5046a2d322348b52ab49e93d8d852aa33d938a79473549d724f5234c51b49d5ad51156494a5c95acd29e9fa4e21c9527d272b66ac5)
(k 7 11 0x131568b940a3cb0a822bc52c3e7a98a9c2833d6689e93d4aa7d4a4c48d941a5cf54e354a5a428d3357225cd508d55ae46aa9c2373146a829556cd428cb113e46962a5286c29889f23c52a826a93ea79e88d2c54111a58a833156c9c579072833d538af20ea74a8a15849aa0e96ac34126a4d52d44d249682ea954252d5ba0cf53ec5)))))
(br 144
(br 79
(br 122
(k 6 10 0xb526aa5162529f42c650ca54193aa29acf482a0e6094a20eb12d6a24de6a8ccb4a8a0a0ba42a9d4a1b44da24a52b707246ada52839c4a714a95508a8917294d57d28483afa9a9c5728d)
(k 7 13 0x4051908d26e0241c22d0aa53063211283a348393780a6c3e90746c65422321363cc9d196092e49ca492fa5a8319839128d08f18c8da4f39506327d5cc144fd6a2934d5292e4c53d24ea5c660e49d3540519232a512e534c19391913fa6c9d4183a34233611c64e7d5c92743c2964e6726a99a968b3054f15))
(br 64
(k 6 10 0x4b90e9b464b105d53a343e8a72851a96a542c51a0a73f8c14fd375308b0ce8553a34b152c543f91a4bc8d5594a2c54214e47a3572b525a8aa0a9a88d2c572cd)
(br 69
(br 83
(k 6 10 0x1351ea8ac646909b4660b2f107124b9339073f90e31a348c88285d254717a99c7f46aac266674683ec660ac9)
(k 7 12 0x2e5191329b11a1eb195894a2469884c4a28d8aa649791aa51234bd4a4f54158c655a11aa5132b108d33962b90da5886b2026f18d4aad4da1c3487aa02ad4c850a64e226f35194f541c558a635ab51a25f078c8270f23a8fc870be9b9bc4fd1556ac5369715a0b5589929b9b91926c4da660e8f))
(k 7 15 0x294b10b51947f4c8da2354a2c6321fcf5405099389935ab446dea2955a162712b65a9b20e4fc8cc1c67499073f8ad438b14dabc1425b14cfe4388d1a4c61eb590713aa332d5893f55a5c8382e446ab62a2c5ea5560b2715a2b4f54dd33359faa68f14246846a860a0ae790fe8d5699224e8c9372f07d319a4184a13185098cce8d52956a7))))
(br 122
(k 5 8 0x4b4a124f1f1514f49ecfe4e4f5615449ea86cf1b43c286ce96a1f19)
(k 7 13 0x10910a35c6446a0a8c87184a246a8e246880a3512b91723090238a6c52e3258e3e48d0913612b1512a46c15121c4d58cc6d4bb388ad9e1ea70d50d5b0d9e9228696988a112b6752d414c67a5349b2b2a5d54a5cc462cf6124fc9ed2e022a363202535735514b508a6a852a52d4e4fd4b80cf60b2709faa24f6c7234b60a4f5631aa62937238492d8891187cdc4550544a320ff052d54297))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part37 : ClosedState 218 (0x822001000000000000000000000000000, 0x2000000000000000000000081ffebaa000000000000000000000000) :=
(br 92
(br 139
(k 5 9 0x4696252bd453846ac51e0f25a91b3f2967353d3e18a532c55f15)
(br 144
(k 6 12 0x85c4429d4aad28a8895a43ca724e9fa528894660a7d4b150ba49d6a22ca70a93ea7d4a588a71029f1525b5411d4a1282b6b053f2746c142955a12627d4b2948c4593f4146bd45092f4690523d66cd)
(k 7 12 0x12749447c49c9daa29d4b15252f541443d2722a82a3d62cd16a49c876a94a1f56214a58c944f95e438db297a8b5294c5848c588813e50d0539494fb278292723c82a1249d318ab559b3f1aa29446bd42829cc9d1b0510546c467ea9)))
(br 106
(br 139
(k 5 9 0x4a95acd262a896647d4e2c458c2ca94793ef54642b59b15)
(br 124
(br 102
(k 4 6 0x12e7a94a4aacc2649523e62ad)
(k 7 13 0xa596a9c244a560891a094529491a4a5452b145067a29c7196ab41b502528629b682093a0ab5232523e585339184f68eac95952c7d0f286a0c8e5a41493a7f3d948ad5843264f4192bd42254a49445a9d5a1529391e10e9fa6d2f2d4a92d4fd3315757d47538a1cb52b0f1274ac8e7a43c9fc969612356d450f97cc4193312b4a6bd497aca98cb64e534ad18b2f9492d12a62a5b2f918ad17a9b3164b09))
(k 7 13 0x216a58c942ca593acc25ca593b350511a1032f4d84c64a8a897a3edf27544979271372f5e92f51e5b1959c2423c9f93893a7e46f524a6295a324b1294ad9892549d312b59a2b440c942064b5107d498954a44ad04b2af6496e72f4783c96a7d4fc9cc509f939255698abd848c53360a0b5c7e83272630b14193d2419341938954dc944991a2350e4faa5eb3f)))
(br 155
(k 7 11 0x48490c94324a559b344c5279692149e7a5692792af4c512598885af59a3362e50caf8ada8c946497a5292a23d5acd90c445464a294a19092f222a8cfc59a84c566c144693e1165715f52a9c24cfe469522c5168f24e9f9412848287f52a9ce62349347a7e421628f2c69f27e2c51e29d3f4fc862ef5)
(br 148
(br 139
(k 6 11 0x4542baa12b4a752cc462aa208f58d8e8e544c5a78b1c2e7e15eb3d3d470b12a5632b4c5286b33f8a8a8cfc9fd0e42f5)
(br 144
(k 6 11 0x50d0c4fe8a5085794b2756c5450c142a4acd46662bc5095a2853f670a12b55e47dbe86166af23cb6a7a9f938a0d6e3e544ad2cc5ad3693a862b6a2ada4c56d6450a967ef5)
(k 7 14 0x115414f527b272b2a7a630b314629318a9c4829ea568f5a898b252229893192a0a11a8f27deaa913151c2c54b2759a0a1525352d85aa2a3a4659d3d93acdeb4902869b6708f5d65a46ac429d2324c49a46b12964ea1cf5ea49c244b14a96653bd456deaa182a4a57429d4b3d51424d3e528a192c2427aa6a9d421433d38bd58a11e53bd484c955af9)))
(br 162
(k 7 12 0x2168ca4ebd1274643bc2d7a224952654aaf16a9f0af45d1a292954660a0faa55a92f13709117a088b46a5eaf5ea9c5e8cd4fe227cb14445171164562ea55698a4bd1718af91f28ba654e2352114a444f95aa9c49d1ac54f9cc3d56a66890a2e88a54a956911415154943892f92a6c84c6485a82829255644da4df3272228493622d22ad04b2355ea75e9093d53e8f)
(k 6 11 0x12527e466927cc9c929258cc248aa4e84a9c136bd242c924b113e47ca8612b51364896a53943051225e882a232558942cd121265164f9521f42e93e64a44992a4b5598cd5089923446a7d4ef5))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part38 : ClosedState 218 (0x22001000008000000000000000000000, 0x2000000000000000000000881ffebaa000000000000000000000000) :=
(br 139
(br 83
(k 7 11 0x10e22d1af50911750e46b144687c8fea11e47e9527d12a54a35ea11a950ca1ccdea956a643491a21c508ca7c92c2587e8b8d83f921304ee951e4874091510e4a9fc4a90efd39a948a91215d164a844a344aa5efd12192a7b15046cf62b53408468e2570866712a4b1cd1e4953d0f94bd5246cc47c92a97c9e36bd)
(br 71
(k 7 14 0x714d4da9912eb11354aa3425d2afd0816483692e3892af5455322051a12525e2a8158b348a92a7a8f5668cd3d562b90a96499ab324a809f24a913404950e6161b4fe40459bf4ca3f4573e5424692ead2028c8cd24a8a9742b9e4653884ac54fd465012a915404fd202444f2552a444cf24aa355abd)
(br 59
(br 86
(k 5 6 0x12c4aca44692a3290e7314a2551a4945d1e446a5636bd)
(k 7 13 0x3f426a4a27ce2871ea205254054a489e49494a27d023c87149d56952024f541445391b52a20288a34891754acd0f94a8f51ea954682ba542e98af906d7a93548d2a8d0fa814f832875185569527c1e4e655b043d46122a8d4f8ca24295559754a1fa7a9759225c7d24664a3448d2a40bf4a5588a522a4a90252aac529631b66a846299a102915e8672054a14d3eb3))
(br 89
(br 92
(k 2 2 0x3f4f5)
(br 141
(k 6 10 0x5e98b010a14f8bd2a4c5808bd334ad7c86f1928712a43a7dfa26a6495c66be49f7ad9c4385297a629e4cd14a669fa5498a87a483caf450b343c9224590e4fb14e22844f8650fd266721d2b4f)
(k 7 12 0x3f48a9945e98a7ecf44068297a164fa7b1f27a27d418a8c57c8c51e6224ad3c649fa5297b190c52f67a295619c8535117e932a52f5124f53e3f47e91162cb52fa7888a94bd8cd4c0794ad3e2a07193a1c3f92e21ca532a55fa2943ea647ec945287d4cc4c4ca55ea1153f69e572955b29)))
(k 7 16 0x13f270b12947f25d2a459524f833a5433a355626a958dbd413ea54a8a525d6222e26fd12acd14a4a8bd2a43ca546494a8b12a7f8d8bd2a43c8e2952242b8891d46e8b113449bd560c1284ae55a553ec508b0fe952b88b4b94a15c931bc7f8d87ea4ea512a12a8d5e95ce6ad08b46866d3e22254fd242f54f9153d562b9)))))
(br 147
(br 79
(br 94
(k 4 7 0x6f057378ce930de9b1cc46912ab)
(k 7 13 0x8125c408fe174ee8ca84b911b25df2908f94e5059190529b2946cb99a926f504ca866afd1424b9fa2c4949cdea7d0f54140ec7d0e4813ba5542484fd0819f8919189b174539ac15728d24a849fa11a2362a236033513d50880a7b4527b0946be52a2a4a0a522567a2ae4af9112285014a89549446912b92ecd60a1c4672cd0ec503c8fd2dacc438e4c14089521c7a8538aa84e6a5))
(br 89
(br 92
(k 0 0 0x0)
(br 71
(k 6 9 0x9087921e6a0ba791d5f2ad15266b2438a420e29964a6a53d02484cd2550521682a1e9929c960e2369053c95c4c99d26bd)
(k 7 12 0x5d334991258590b8aa0a8caf427eb9a9f0b3e50e20a859f2874ca94255ea4544b86543c4c43a555a524c56483f6630b1a48a9ea9e95b210953e50e4ca054b291220ce9b5e8954c85ea9c530f2991323057a9b3782e8e2bd19ac91bc4c97a790792b93f19a56abf4ba0aee53d7303b37d2df247132264ae2f5f2135c5cbca66749866b244fd31404ce19df2a515a3388e2b47111c570def91da4d0f1b)))
(br 59
(k 7 12 0x8d11ac9294b118a668a11429533562284ad2548929c87182815288d144c555be40da9520a8d14acd559052a2f5948c94d846a954e4a55b210de2b98a2344b398ad29c40a6a2e95c539366f8d85d4789523556bd)
(k 7 14 0x12930443a94ab11221d2a5094e46d5af90994a8fa568874694a234ad7caa4498e64551b568569127353af48a844ab4a5a28f55c8894f556236cd254809ea23cb1204972ad2a25d4aa114a2548955b1412a5721e361748724c9547ab5f223458bd4a51921fd561c50ec510ead5486f26c3783e8f25b47ab57b3f))))
(br 135
(br 83
(k 6 8 0x3d4599f2c522a3d53154854bd5f23d566991168c91a7c8fd46c9959a9426b153e46f898c13e44d9bc4a92e36bd)
(k 7 12 0x1426095aa50ba52ca45e982811f26487cc6d7a57095628737aa7c14a8d7a9fa6698aab12a8989b3147ca543f4ba5690225a943e542b18d8f52a4f93155757152224957c89f388a912af912a3b8777ca955a2644a98a2655b290ee264a537c6d6627cb35c8a93e4b347a1c4f8bd599362c44961353479563f65208d7aa7d7297))
(br 83
(k 7 12 0x2cd532844bab4c920a8c9056492e5dcf912e9598af4486ee7ca943d5f228abd3d64222cf582a344156690a632f11a14a7318a817c9214448cc15414bc82a2a9192e8d15339a37134c57a294971ea99599bc328f5548f57c96631592234b311a62be54a87)
(br 75
(k 5 9 0xbd42c5ebf45691a3e56252cbcab17a29542414fd94972559bc5c9668708d3d5729f)
(br 67
(k 6 10 0x27cf9192234957c93e7119c2547ca9477398a532ab42a4e2588714fae4549f28f065568c5335921f4591e4650ca994a44bcf91fc771b5293eb3)
(k 7 12 0x121116599362b4b352c6c5e9828105d1c52a514f54687aa34a911af950aac2352a2056625438a344685d4aaadea9f18a4a9025988d254a1398b317a734d972284b90be13a555611260a5456a94315f2508ca484c526d7a58c6c4a8c52568a810b3529026f1163d4bd4682ed05114a8a523446a16950f546aa41b4714a91af950aacef57)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part39 : ClosedState 218 (0x22001000000000000000000000000000, 0x2000000000000000000000881ffebaa008000000000000000000000) :=
(br 83
(br 139
(br 137
(k 7 10 0x316a6a512e8894a8d2469388cb05fa49e02d51ea9292590be429452a35ea2ac55bd4fe4d5251f27ad446a9667f93899294d514a8d092c8ec62cea26f7ed7c3e64e4b4c92f6de4c493accf9c7a3c5a9522a48d295ea9a935234a53565a11222d2e52a3448e7296b55fb1f15756e5a4651617a9726a6497ab3a88d52946494b19609454e49e982a29735718327808d5495f32f)
(br 147
(br 122
(k 6 9 0x8d24a8cd2c5291b210c16a9573d246af929908a5a59fc90a970f16390a968f28260951306421cc95354a55467a9f)
(k 7 14 0x27b2314292a5c64acc4ab049295a98a7a3f8d54786ab061e1dc894fc54314ad4c91a48d6346cc16ac044b4c19e93d45455c955af911a64c643ca4228496a7af925c3e4d53190eb33f860e921433d809f31b97821daa630d53ba326b1cd3e3f46a92a4fc552d87a9443e2a469fa4546a94a46bf512569253f632b9))
(k 7 12 0x58c8793e6aa5f35087a1d218aa3519115469fa23446a94ca354a9569218c852c54d598ae47e8fd1ae7a9092146d4b478c923460b548f1f31f11e7c8a94d5324d54b21b18a9112968a17e9f2484f954a644588c9f30f4aaac238fe459f2a50a1369826a9f2464fd52a7ce609eb565a4d4f9264a590c7c96a6ea0a429893751d4b9a87cc6d3726f530d559a2b4bcfc3d0ef5)))
(br 135
(br 147
(k 7 10 0x22a7aa64a527c528fd9baf43556654a5a44dfa29531089a5a7c51d1eb3849474b62b352529aa627a8f5a88a6b549e8d52ce26f5848d53d5824a56b27b4396be43e5ea0b950e9b253d6124a44cbd58321)
(br 137
(k 7 11 0x25b1508f7a9fa1c5311bc5ca12816a8fd21498b554a31462953153d4a08d53d66afd4cacc4b6b62866acd6626089b29498cd5fa12da092d60d4e2abd24a54c55973414a4c18a9eb211aa12238ab53d2822a6a2c59a88f2ac9a9e4c10bd2bea59e9832111a56ca62a2a33526b212a29cc6deaf9)
(k 7 11 0x4bc6aacc9ba7c4fa2b4948496be4295664fa9290ae42953e46d7a909f29b17a4c49692ab39a8bd4b5f22f6422948948498a7a96be4e61fab348462a629ebe50e2945ac84f916f27d3354d219b9250963193e958daf537090d52854a989520993493e27d1e5c8a5a8f316aa1d6626255d0f3513ea913e9b2a24aa128ad9c559aa60a2a96cf5f20a8cdd4b9888dd5df33513246d0642f5)))
(br 124
(br 137
(k 6 12 0x15351c2b6c3354e43167a2a673572a6bbabeb789cbd6af211397a8ee458354a59aa5292d1c62e8eaba434124b315697b1b139608bd8d8a5949563548f2f56727)
(k 7 11 0x2025691b4a98c408de9f1565352d12b3d6a91a1dd5a9127a6aa5a8d92d82a524168ea525a9a8baccd276aa23310aba889f265412ad825055130666284b0aa3354ce36236421333528e99a6c9a8d5a3c9e5a49c62a4eab04690f479cc6e2af5))
(br 144
(k 6 10 0x29458e2a8d2b4968bd9aa2b3104fccd4513e5ccd5418a84f94a5cb060b271258892724f418ac4c608c155894a0b272a5352b532504974c5154689f2352725a4693f3526a93ca54af5)
(br 94
(k 7 10 0x11b1fad527d3d0fa4291aa326e8dcbca993e46e5ea50ee4d67a3f519b3a0a4f882a7d4b27236808d51168d8a931454c146c46a2d363f54a49d1b2966a44501166609312953580cb42635758ebe55ef69ac56a713)
(k 7 10 0x102fd4648ca8298c547e9133d51ac924a49d5a48d314d9ea9922a919fa20a8d44a32282a88a58dc15ea12f4f5fa7ac6d15988a1141b38d546e7b15404b9c164e9f22a7e915414fd5c8fd58dea1eb2d2befd14a438df1b898fd455012363565b411ea9e97b82a7e4e4647ecc45ca32808d5253194fa3727089194b5438629ab153f5921aa82cf48d9aa9abf443a25324bd273147f52c4e92b3))))))
(br 79
(br 139
(br 92
(k 6 8 0x52c94232b393b55110531f48da78c529690a351315058a848da78d52951112a97a35124bd2312aa5d1425583278cbf454462c6e529a91b305591832136895564b17e852a6aa0c851af5)
(k 7 13 0x30447af446a848d9021c5253f460c05aac5089928d54aa3246e022448112a7ca324553580a358a2544f62a7ea031b50a943ba36528a7ca543310851d48d2888d1ac234992aa369536895265820da733e8175f2954880fd2a6d52925254b516b1b1624394ad512a3796a8f59891294296932708d6a9562ac7c9c64ea30a56a88955a1d8af5))
(br 147
(k 6 12 0x1093d4456537322b4b2f44d8b96a98a3157a98a7a2e52d7e93d7a92d8acd46a8b5508d57a87ab049ec258af90a53d4bd848b93d58321)
(k 7 11 0x891cc479722ba6c5098a4b66a3f5355cd3c6a84dcd5fb310a159d3d9a82ba6252cd642f52824d49ebe58a1aa79598c54d8f909139cd44aaacd50959aa43377a89abf4d5242f5989dc4656a27af92958a0719ac54fd26a7ec25723e45c9aaa51725585cc853d53490a966f357a80dafd455196aae66287142528d5455193f5727a91906b2e8e2f52cd0e97)))
(br 92
(k 5 9 0x2342b47d8a9eaa5212b11354c62a7aa2c235ea1ad0e93c5c7e8e2409262124db34f53f562b3)
(k 7 13 0x294bd1aa3b9291dc5895652c24c14abe498ad63d6a260c5c29484b546b4a9192127a9ad1687162529164c527224b54a48f7c9375ec4c23d5a254898fc815e8ad2f4fa2b4fd2c481438fd1628123d9a7a8952322b5328724e4c5f249d35849facd1252562e9fa6af56aacc478fa6688f08159b35620be89a2cf91fa849f28152a843d48b15ab3479024a4f92054a2044647e3786f56a3d7a9b))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part40 : ClosedState 218 (0x80200100c000000000000000000000000, 0x2000000000000000000000021ffe920000000000000000000000000) :=
(br 105
(br 76
(k 6 9 0x1fc445ee8292a8f07949a9c22dee518a728e2229c5194e1ed1f2782a44498931c54e518f64547345c244a946ff)
(br 94
(k 7 10 0x88a941ed721ec5b529bc56881529f44889156c241dc8f2d87785884a3c47a1279217053dabc478929e5112454a2e5175490957a4c24d11222a522eff358579334fcbe7b2126bad8af2951145e1657c37a3caf95a8c2e5092f8852453a568848658891d8298440c554a8b)
(br 106
(k 7 11 0x254930be43d2f39a2a1ee529b51ead1ea4ccf72554a2442e9c49549aa44694a498a94546e424f92f8e629493bd42952f93d4d17a58734548124c849ea8d458498de479cc3987347c9e56a706f23d2624cb61273345e16217274249992585c14f6af)
(br 83
(k 6 10 0x8d23c9124c3d54f3e65e3723a819257c97c7311d7a92f24f538290388a2f4b1263f87f23cbf895416be6f3992523e4e57cac425153fa1e4546e07e61454be17ce68b)
(k 7 12 0x7baa498a54f91fc378c63dccc56cf74f0954be563dc24509331f3253c848c960a42d2aaf2b61bd5b85889254a797c4abfc309222452a6f3584acb66f47a8c848f90f2953e8de147252e495213112851e930be0ec3f1ec42c7f2992cc21434cf165f0d6999274f8a88597c358a15ca3ce68b)))))
(br 80
(br 81
(k 5 7 0x15d4a449c1440c6b164be8d0e657be42ecbe7f99a99)
(br 93
(k 7 13 0x1ac9510f40502cd3e48a94e4588b3350249a467fc1489a1253a4a2552544ca78b897d3484c763244d2529d3382884a06a717c4149553a7e6e1129f11aa725e9ba4645525475094a47abe61e8b2e88c97c228da469f27f56a94469f222a829f27f24c20a3cc7482be4fea752838a2e87c550566a642361214b093e4f214c6b24c48a3e2606d48c9452a660ab7)
(br 69
(br 76
(k 3 3 0x1345d1f2ad)
(br 73
(k 4 9 0x14e92a024aa2644e2aa50368ba9f539ccb9)
(k 7 13 0x3d40bb1557a044f52d1f28d4758242cf9404f5474ba4151912556a3b0124a91a3b091ea988a71b45d9ea4a494558ebe4c2244a72132b1031d1ead52344ae5eaf8df0b0ca53be4e62171311a9513b44e53190d629e264a52b0f12d9da262528cced13469018e91385c162a25a4be128aab59aa50ba7c8a61033743cd61ea811ea5d53829a32f723a7a973050a6cd2f8cd14a3dc712e94d5e9f)))
(k 6 9 0x8d3e4992a4959f235a9c4f4b6858751bcd6212953b8359cc7953a94538f211a36a9ca935a444248e93e532d92545e16b9))))
(br 70
(br 145
(k 7 10 0x912b72d2b65b0f7ad85199b092e55e7b1ee51a0a66887bdc579fe26222af2952a215728b2125c8a5498af0be5b95a579cc854588b2b576771fe1c49121496111424df2b518611c457c44a8a570513949d5e3dc794143ca054af93d85790f89a3af923b054248545828ce32d47489c443daa228d230520a3cbe576a7)
(br 135
(k 7 12 0x2bc792264ac246f1dc3ea125b9ac4292a1e46735a9c3e94a0e28894a2e4951c4e648c253e1f47c92a730e7114c89f23c888967718d4ebb0852ecf2829ee4a88cbdc52c4c8894a952f8bb274ad0e6232611cd152fa26a5254d622a7ca327a93e5ea048a90a7ca4c4f84b17ebea54454e8b)
(br 140
(k 7 11 0x17741282a89831d354a092f44d4542e5215f27a6852a54b912f45c4ca594652d16a7a994d81c54898af305fe94a762265cd053b2ec6aa765da9e4e1171d4ddee49d3b99c14a5a869b8a79393717a5cc16664ecbb27733819314cc44e963fc5391f135dcb62f11)
(k 7 14 0x253615442549151819d769f28cfa28cb730d04183378e94f4a5515053f89941959372e5ee44c172c15869f291464a973418aa2c9c860aef379492795929173418accc22d6e5da6444d161ec5da2e52b08ff4ad5317c49a2e8224e9c9331da89f2a70d69589ba26911823dae68213d5299b33308b94ac9fc4d164c87b2268b27245cad4f11))))
(br 60
(br 135
(k 7 13 0x579324c525528999d96c7ca663e4671cd4e5b9ac4787ca3b314644ad0525498b73594e1f28540c379aca79dacc2044fe0a7c95ab74782cc951c61248a6448a9526122a553aec2dd22388b94ec29ea2a0c4e0a295ea102a57c8569329113271204a094ef9398b72647ca1298af4c23d50a8b)
(br 123
(k 5 10 0x5449d22c5996e4594e39a449790195abc5e94ab923a16f1da0923a8cec24a8b52932cd)
(br 150
(k 6 13 0xff56ca74dc60cf4275aa1fe4ea451d1f45db353224b2f14e7b4754b511133fc9bc75330127ab0d04528f53fe9a2dcaf44cff0ff5b95e73a0cac58682294a7ade025064a0ffb0a0299295762659b3f)
(k 7 12 0x4753d0f61f5665d97a5bd04409223d9665d85c92249a74a35b8b91f451976915e8aaab3010f75152c9435976274f65ea9c29f61948ffa089fa5f1d23a53d3b41808294a72472faeaeea242d3d6099a9929a5565233454d2f9399b015464a1ed2714b3b8c9290f64597666d44c140466be64733))))
(br 69
(k 6 11 0x5ccec2dcd74f44caf05ea463a7a8a525572465234746a9dd5e8998422295528a795f018e84ca449c92280a96262045ea945ea55731511e7308f1ad3e575330ff2552932cd)
(br 89
(k 5 9 0x304711ec812a4408fa950514444aa064a4448153a945052b3f89d47adc42e02404a742d4a99)
(br 73
(k 7 13 0x29c288e248a747a9157fd6c3891f3b141a58b94045c9c51e5b12257c2c529226b09d244d6c10b93e8714792524a476c6455ff5b4ecf62f4a51ea528bd48aa4d61529922b3385cfc7f8a92be8292854cfe7644c54dac80a942457217341495533f0b94aa7453abc4a93253b064e29c88cee2a3fe672b12315f254760214eaf3889927582f9)
(br 81
(k 6 11 0x4fd7a529ec5b94b0b27e2f94a2de1677092aa54a4957a6b29c3d8d6244771727b5e87b42c7d1232552a54488f66092a2b65b1ff2b42cee474f92447b53a642d87d54835aa4f9528712457a8f)
(k 7 12 0x4043e929488a5a67273fe026b0fa7a9fe710be8e94abd095218be17d3ab92168e83dce299669ea2754a2740aa914ea957a20495152bd29466a75728f13a4c94a275722949d7aa9c3882329c5f4085f4f8529ee859dc7b97d22af)))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part41 : ClosedState 218 (0x2000200100c002000000000000000000000, 0x2000000000000000000000821ffe920000000000000000000000000) :=
(br 83
(br 127
(k 6 10 0x28926418833fc8d1513249b044c92a48d1a5f0d63c8fe454889ad1a49a942028a9153226280a9496c552a2948ab05261832d4ae2273)
(br 135
(k 5 8 0x48c56be4989274989930502468731ee670825f45a944088520d3a4592622c815291af5)
(br 151
(k 6 10 0x810fec13e4932348b1824e8f249815a04de2844e8ce265764652db18cc568ba4e45d4e9acfe14c208a6811e42e8961748e7f45a94205264292a13281214de07a38a64fe73)
(k 7 15 0x4693c4e91a5d256264a12351196a121952b4664e3305d4e9ac84a2e8b08d9688eb04f99ba8e4a5053e64e2ccf9b29279cbd4568f9509cc599f24691615a209846d1744f19c4591c0ccce2749e6509e2851a6b5287114a4c902a151ce61417ca74424f77c9cc509023c8814e92a49a94de1e48a94a8d12d49c6645d3a28511469173e4409428d7a9fc4e62e8b0ba4092a459ccbf4f))))
(br 89
(br 67
(k 6 10 0x4f5190ba428ce1e43f2146749888c64892b64a6f0c248d3749c33cb4de184952fc5c224369854a19c714ac2422a671e4134ce1f8ba615293d2226a8d54b51134c652a8b)
(k 7 11 0x35a044e9313ca244c9013c9129320284865379255448144512499fc2f865224fe445015bcc24c5018aa2c38a222091120471498811c430a22a5459114a8811029512a49916a59e8528c27f102388811c4a53fa2e56202228ba7f20c8b1013ca955acd1024b48187a5e49849a5f41112a09832d8b8809829d294898486690a569124554b2f43d16f5))
(br 53
(br 139
(k 7 13 0x4bcf710e2fcb4a0c24979ee5461227a9c8c27f4bcffbb82999c2f9fe37a851196901212619ba9450a121a5532362217b0923b0111b119b8ff1fe3f52d4962284a26833f2229ba824de5e4b5ff3124a4967e29e879792f0c266c266ef9)
(br 146
(k 6 10 0x1fcf71272f43c1850944512425119889e95b417c850b54f98aa1c8a837a5e81a884d51544c3e624fe22a52229887f52a2acd)
(br 132
(br 135
(k 5 9 0x9d1faa126a96a5f3f15a6acc416e37ab45b926fd7c95b4c5aa890c250a9424e4ec1)
(k 7 13 0x12d1bcbb9297ccdc9a91552682275057c88d44430a1c5089cfe283153e4de24eb7a92aeb04445124190e8dbe4274a1235823552946df27f1aa4a5f26f9bd3c7c92b4b4fef71424992a468890bd9aa5a829fc3f90b2ec88cb5126f5289aa7b2746cbb2ba5d95a8a9fb4124f0508d19d772d43cfc4496f56c4f2548926e224c127a4ce61e4750c28952839cdd0e2345d26e96919414c2a53f82854a8921cdf2f))
(k 5 8 0x8128c936689d2b50ef913a254f25f13a274be0ba9d1aa568ba7f1850e89))))
(br 65
(br 127
(k 5 7 0x27442d2c509cc7ba8c505fa2b62a08a7f274be1ccfd445129913188a3a7e93f4c65b17)
(br 135
(k 6 9 0x15cf710a951ee9d24c6aa0a24e3a2b6624159b252363e67a56a645793f8d94729f233e4a3d6ce70905f3dd5e8b)
(br 159
(k 7 10 0x56c9307ca74a3569446d0514c91a369161446d2a9fc1e53a2648b3fab64f4ada397c9ea5619c470e26f49865224710de9d3f88b2971704e94d1291a574717abc608f2308ce52c5195cbe4f5110bc308ad36d2c17a8cde87)
(k 7 10 0x4242ba8327212ada245065b1513aadbe47cbdcb7a2ea3ab65f0de45893c24f73992710993be5150be8b6686f22c2228d28612265827324e8ab36de7f29e7ea7256c84c8ede968c14469617c4e8de7f09e238de939388e91a6acc4b7941496cf2308d84b0492a7a4969e91be5eeaf))))
(br 63
(k 7 13 0x9d234469417ca244e85d5053d4485d3351b3f1420baad4e94b2df27448f51830946c5c45cd52b5120fd338e28750845e22425826a892890f2ad469847c8e61cd423f51145488be4308ea404d2228ba8aa94308aa3e46273568889a45d0a2468827344841222505fa8a8e6ad0ba7ea22897fa648b)
(br 69
(k 6 10 0x46cbb28f17296b794b55e16af10e20a8aa834ba3905504715d85d2261646c3c856570570b51cfc389023c8d5234e61ccae3d4a59cd770f)
(k 7 13 0x53c8d19b3d4ae3e49520576425479b9312944a896c8d323e54a8923a7ca044ca361e42d0f112952040da1687a355e088cb4c144c748d7f9cc28c732ba161b44aa747915e3c984bb0f20c2994a9cd121cc42cf29927495409bc3c9174246f4e9091bd46095224da6128cae174554fd93a5a8ac2496c5c44a2e84a2aad85889212a507130a557687)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part42 : ClosedState 218 (0x2000200100c000000000000000000000000, 0x2000000000000000000000821ffe920002000000000000000000000) :=
(br 80
(br 91
(k 6 10 0x9f95e7f8ff25cac1fd15849331b14b8b88f1fe12379ac7f8fe1ccd61327347a4c424d6378114ea469ac6fa791b42d5e7fa8c1bcfe3fc91a6e7f2f843d15849f2732451ebb)
(br 76
(k 6 10 0x7328c8319a4387b830c3ca6454fe5f10b3999a8f45ab44a8573fcfe519153e48a912cd47aec329fe454f95da560de3faed4aa7)
(br 82
(br 93
(k 5 7 0x2e9bc8c9f28597c9b937568be7f24c1be6e234baa7)
(k 7 13 0x959fa96a728d9391cd15878fc9b90e4dcc67f1094650f454cd569bc8b9ee3de324748d42e0a1fd173de46184cd1ce6e354430f9208ad308e66b3de1e5f26e8786b3dc259fc8aa063a1cd156a9f2464a59cc9fc56168f27a4e6ba7ea0a4565a7ba2e3de963dd4f22a95cbc739194f4bc2587f23cc6610be739b88f19c3992e1ea72128b8870fd254261e7f8de4788b11e731e54e93))
(k 6 9 0x388c240aa48b8deaf0be4788c8bf0b3788a9f26f46a8c7c905489ea21f1517d0e0bf153e5028b08b9184ebd5f23e41c60a913d51aa71123992222491929822454e93))))
(br 65
(br 140
(k 7 11 0xb3454549848bcc50115e5193ac11124246d256622bd828d1829313a4946f45c8b5789d5388ed0552811263f4aec3cff22f11988b7c25273fe462831b15e45c3c46d4eff8aaf424e36458b31e4872225e91a8f5693b46c599bc45abc8bbfd46b7)
(br 135
(k 7 15 0x454f9212599524ec8d2d25a8adcc84a2b3116e53b0460843255664e8fd3e55b13249b054f3d1665496ef51ea5995a4564a8492542495274a911ead5e8ad1f2408ca56acd325b08ece67e7c8b760859c14f9a092d27b311830529e5996e56982f94c85ed051d4c505929318483d6727d2bd312cc4893249b054f1b13a548914c4c11827cbd54e4c55a5b9ac568af408ad0ae45502a75e8ad4c8ad2656e8b)
(br 130
(br 127
(k 5 8 0x1410b7a0d3e5a53d1b9aa53152765389fa97013f65723)
(br 155
(k 6 8 0x1711fc354de5bcac2664e1ea7f8dbe45b8b73fb04a896f84a7293c8c48cde1fca35b8930b73f89949d769624c95d0466c26373f)
(k 7 13 0x2646b1464e9328b26a1fc932a75ba7c6c9694991c242be362dd16532728a88ac8d354b55d496964b509496b656553425258dcf484a4aa08ae274b33796f2b2365994646ca35b952f50b34c8d64fca3a72a9941594932de7f4f1519fcf4f58d8809225bacc80c545bb065727)))
(k 5 9 0xa795a8b45c9fcac57a4ef9127a7955b7866a2d2b9fc242bc5195e56a2d2b9fc542bcb6ff))))
(br 70
(br 83
(k 7 11 0x14b4dd0f10a4b1115290f7c9ac1bcf51c62a2bdf217cf924e46a31f28aa462b8613e5232467cdbd153f831a32f7578f920a96a62a50c2989f3371418a90b2397891a625f3e4f787a2c11481244713d62a369f20fb4745c3f8d633cbd0f0fc2b522988ad889bd4abb)
(br 71
(k 5 9 0x8a94a7d22a5b94a6120452c443e8611c5115186f4e91152c14294fa378615dc3c5b9f28aa0a99)
(br 47
(k 6 12 0x111304ad982653d42b6b715cd63dd478d8b6245153782d9bd5e4ed1b7fc647f8389bc872dc8c8c9821c49111591a22444c18ca555e2051124453d178ca1ec152861445151fc488c260c6460c3d5a8b)
(k 7 13 0x25b11225151172ba84a2e7ba2d4a2226f5b93a7f14a569760fa1fa2e45a94529bd4627445a946f49cbc304b75195a37a2eff1227c9823053a2049113f4f613111191853f4bd16c152c142454a10248982a52b5162dc60a95270f))))
(br 135
(k 7 12 0x1ac4c85b1ad0238acca884ca0452a467a295eabb12f494610d691528b34c93a4aa2c2455a4c94a26460a62a53090a06aa3d0e10e38be532ad0de2f85d4150ea55d860a944e9371c49d4ca3d2624c813042b66248a943588545adc7e871304fa4c525529515061246cbb22d220de52a4c42576870d26094a8b11691a783e5768722d5a99598931f252a2c7c9094c4b33e5322049152aed4e79)
(br 60
(k 6 9 0xaf28d3a2eca329d32f911628d76132bb53c8c4e837a3ca35b87111e9153c49e0213d232b4cacc22c9913291a885465a9980a94528e622d4e29c2facd32c1)
(k 7 12 0x8caed5251c544e885c9cbb54946f92b62da164452625f4742d16a50b6466162bd16132a3295765f0b74e952244a98a854496a574f9f94f97a2c88c9448c254a6b1228a9f2294d64bcff4dc52a448f5da9c15f415489511685a3c5dc049fc454a22c40a74a35b8a32745b22c88cf427e97c04fa45cad32b3))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part43 : ClosedState 218 (0x600100c000000000000000000000000, 0x2000000000000000000020821ffe920000000000000000000000000) :=
(br 89
(k 7 11 0x8722cb929cd514e809023c9520f2a724493c054a2056f0510e518a98288714e4090f3d4161e28d6e830834490117d3a294cd21c6690152901439fc21c9a21d070f0cd4e97e2e10680a7452a2612214cd4bc8ac3d16116691e48190f49cbe812320ba7987a1480879499164e48b40a954eab)
(br 83
(br 81
(k 4 4 0x284f90a17ca343e51a7b)
(br 130
(br 82
(k 7 12 0x939ea5ac109350a9620449b05a60c12049f4f559533e49ca032b93823a4c48aec6094240aadfe13995a927cd3c4092f1fc8150a7e6f1b13ebb860c265e7f8c12064e1029dbe8a7c6c4aebb27a6c64084ada4e9bce44eb05022a29eb04a4ce52711b93cddf31d0d68d9564588b478469f28ea84ba2ac7c8f93ca4c96a2d830f)
(k 6 10 0x2343d88306b37a049105d45a853e0831e4da910daa1498692368ea568ca0439a8556c111a9b8c12acbb878a91f4a8a529aa3494a6a9d8d840a74a123446aae3af9))
(br 60
(k 7 13 0x2042fa3424d358da2e4be1e4be4e22c8d2f8e6f906e234be938e63f51d1165d5091746d2b3f497c05099682e8d29322c7b0ba8d09e938f649d56458e72f8c91b49c1574f8ecbc524814de3a8dbf493c25a623a979f233a4c730279ac9394c671cc5d4988146aac9a8ba4d53147522bb22e1ea5)
(br 151
(k 7 11 0x933e4810409cd16a50da429163da34428a9244da7c9020df4f2969592d2709395ab67352893c250f1f31546b4c7c9024991a3050a204e6204328d29310250a354aab1f222c959153e516d34f88b11e52c39cdd0f45a854a2bc8513b56e128aa56d30878eea152a2d1a3d881073409ec2863b150e28d1264591a2348b50a95565d)
(k 6 9 0xd34b48aa132b1f28da3b37099a06f99b8d52965b1722a46d1596bfc468da354816091d8a94f56cbb11a5daadf22448f1f28b2048db4c47a3440aad4b0f)))))
(br 71
(br 149
(k 6 8 0x8d22e84a251511696a94295462374d4c51597c642a512112a34f92f122a311684cdc22d4240ae54ad315e46c8b5b854a7cf60de84a445ca8450c054b05)
(k 7 12 0x28c793e487083408dea914654aec3091a33466a2d426986f1f5525c8a1235769f0bb2e4de3ea4c50a0a20b09142f94183694282aecde234833e90545adc4694212f5653d30c241d9f5a634c7345a945695e172532ec19a814f85d52a2d42284bb1ec5095a3d984389763d9f51a45c35adc819f28a8fb3b1ec3353e5ba2d0625f3b0fb4b22da743))
(br 149
(k 7 12 0x3da8c56a2c234f6af0754986f4588b468378e657c04b906d37a125ca4d42a508b46942b711d45505a795e405fe406820c14e94a9314a8912f38a36121c54f1cc8aabd16ab16e214733fd562bc49d5e7faacf222a8ca7c1426f3995eab1129aa348c956ff182b7519094559a2a4b709fccd414253e559ec27c6d509224eb060a83)
(k 7 12 0xad2a42a61e4f4a38b83350587d0493a1f099d90945c7d27a66a2f352063628c8dc14cd45a7c54a4c0d70f0f98dc24409f22450f17509170e70f3349d9168dc153e304849168906f50be546b720a8ca06414f94748299b418789e84eb060b2726b1b1f29ea0b0f8487928c5188da597c9e94643e9628d52878b84f8ff1b43d16ab)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part44 : ClosedState 218 (0x10200100c000000000000000000000000, 0x2000000000000000000020825ffe920000000000000000000000000) :=
(br 89
(br 85
(k 7 11 0xf240909204ee458de4b22e4aa0a5f1054bd324652d4a93f125424ee8ccbd264151924cff270ee4bec6038a4c853b95a6f20a7f939254251707956a2c952fb348c90a2467bcbc1e4a656cfc8cc5d4a295194a8ad14a56cc51d458919eea52561287)
(k 6 10 0x212d521646e6e91a5e9592313253a833725e57cad198e93926a9cd745da174106f4a90b97c94538a7b89823fcdc4754aaec6428c831bd6e1f46f272a7528914ccae4f05))
(br 83
(br 130
(k 7 11 0x1825594b3314d5562aa5cbca5a367bae496a2a14aab1571d156a9c46664b496aae46454a554e36ff14a14b538d84eae4a53d87b55c9c5e92325aa6a942a6362ae2b2f8e94146c9191d4b54aa17f91d1252ad3aa526a96c564f2b2460c195a9f33256a7c6c60cb63a2ba2965a5763ac126b233e64f37)
(br 105
(k 5 7 0x12a9f24e1e582990fd4a8f78e8ab46d33092e4af)
(br 85
(k 7 16 0xf248dee991aa5ea541be3a8b89d24e4e144792049187f1be4e398512ea6439892c9c34c24da1bd030651de3a7ea5a8c9cc96c9cf29322e5e12c81050a5b2b3fa648b7b8790fc3ca126f1aa8b97c5ea5b274aa942749aa5a997b84e88a96a64f24552d4a9154cd2311d3cd0c29b1d3ccace623a9917a9693a3ca54be12b8e92f968ba7ba64368f29322a5e91196a554aff)
(k 6 9 0x1ed7aa33dc5c9f2244af6a85d0d539a54379fe7c9e42e9097ea5a4563a8b0f23fd2a254babb528608e27fcac3c8955da9532a1))))
(br 71
(k 7 12 0x26481459772f14b2742c52cac6a932354ca3686689ac74e68b52822e3aa57ccdc8a88ea2d4b1909528e4e1ef1d43851c561228d7207d499032b57b4c5292f8a8b72959a25aa6a9457cfd2f8e89928f251c50b15e669b4968af9ac5437a964e24e959278594233516a50a6abb4f8ebe66f05)
(br 149
(br 65
(br 127
(k 5 7 0x1174fc66c247ba968299b2d0a0c4523829aa6d23a9699a578d52ac55a660a2bcc0a7c93356327b)
(br 87
(k 6 11 0x4452313e2f0da355829507b309e44e89d82a22204a113b054f96ecd04b66a4ce0a9f4762a2329f3d87160c9c608f251c5c828c18e923247056a882cd45063b234f96ef7)
(k 7 9 0xa31ee910a15bae4849ee731324aa0a4151d8a92d5055f98c9c4888b2dd9a7f1055c99a42484b048ea1226b0960bdce628c45632b94144762a82b364e9f115849051565b9fd9a5c91d16e5cc14668cd82a7c2dd222acb7669fe4f3f)))
(br 105
(k 4 6 0x55b052717293cfc7f10225556af)
(br 80
(k 6 9 0x11550426b3752c244252624c734c9167f04be2a8b1aa8ea4d4a216a52aca3939bc409aa4c89913284a4d4aff06aa952a51916af)
(k 7 14 0xa52e52714aff14a3dabcb7172304a5939fe930a55c95e8b1253354a2dd461cccd459e4849320f236a4c9522cde2648b25f433f92522a8cc253f0c24b532829feee12a7b20b3f1fe4e4942f52b092127f39836952930f6950f626b054b582990c14c9cc1ef2d13b054c9274b612a57f86125a2953a4ac248b6683a9096a8611bc5352a541cc6f348c23c8a54aa2d5eab))))
(k 6 11 0x6f5ea8ca91f24cadc2759a1e50eab0de4c95648860a7ea33de123e59aad16e1f2cd5584760a66adc33666ab9f909334fe1fd163e47ca3a84a1c8b379dc266ab8ea4e41484b558319)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part45 : ClosedState 218 (0x200100c000000000000000000000000, 0x2000000000000000000020925ffe920000000000000000000000000) :=
(br 89
(k 7 14 0x14f1d98856a4612a514a84b545da2a81a168e853d44af2764e29c952ed273c857903339b49d48a2213d0940c4890252c9c2e53a529bd6e24e43c75096ac14888911bd4621eaf21f096aa0c548fd4291612a7b24a22d4f1d23a6112a828a74963b111163f52a22c3ca4c308f29553cc54a09530a9612ab)
(br 149
(br 127
(k 7 11 0x2ad2a5cd045196e12a9d4989555c244c64e142ab7b881355053e896d2cf78b8bd28c98922a09238ebdd0584a0c3f64624582528d50fd4b49323556a5156c117849a9452a844094283147112968da4e2950346d2750a7705a692328c468834f9ec46a948293148e06429112352752aad3aa7)
(br 151
(k 6 11 0x11b2a291bf5150bd2e4a6abaa57ecc45ea0a9296f9a9055049885392a98a958335ae853ab685cd62b09057aa31749492a6e53caf53c8dfa112a115da4b055184c745294d8a9052a31d456133b)
(br 123
(k 7 12 0x23c504a79194a47dbc52a47771417eabc5796e5e94b4509bdbcc148cb791f773985b8ee53c8c3791e53a944694ac157c242bd2d46869a7c53abd4b3111251c608c182abd56414a6a633515e2851f1723a82ddc3d9562347b47d1d4a11d8491d82a0d6f4f)
(k 7 12 0x14ab92826ac2429613171fa5061220d6e4cca7494958887ec75092133b18252c9c4d6123f5099da4e959bd9ca79118e85cd3d118b91d14e50a945ca4a5392d4ac464e29c9557d2c88a8e276a3c94aea4b3924b4d5289dd362a5055d474a39aa2e6834d60892a6b0949d3b2931d24eb8d35112ba9a92a4689f488205069f5c91d1dd4ac12069da3a526129cc8e6f05))))
(br 155
(br 65
(k 7 11 0x2b4a32dd1260d2c87cec4fa1e8baac8e97a4c44594ec126a81a8292cec9ac6e220933794e45b060ab9091a8c955e8b73060a9126a39a062a227e93054d51d1ef41356461175697b35356622768d8c7354744ecab46e6b053558309)
(br 71
(k 6 9 0x284b917269c446a97b09053ae422ead9ac251a2449a9fb095e9096acc414f11468a7508912354613b42ce6a14587d0d640a9c309028b1319a9aa8ec248ea4e9991653c45a6a5)
(k 7 13 0x12a8d2f4d50938d89f5d83b50d17232364f8e652d1b358d34e5031cc81cec399223cd2c488f31b4991b4ec2ea37390be4f9cd161fa8888dcee0a670f2ad5da9426aa5a772f499aa4f8a51aa9327e3620487a4c429a69f45b0453cc1828f748e222535d12b119893d25505938ad1aa2b4d53f4c250a9449b0612ab)))
(br 83
(br 173
(k 7 12 0x611aaa134c3494a25612ab09528daa5e8ab1569323c4a8ba3ca854a43d3b51454e5e2ec7b284ab4abfe2a236a8a969a91b91bfc1227ed44aeb065f1d22a207517fcee0b4d0c15293b156ff4a93b21e51ae48d982ff8a89f4ec3065f1d1512865e5453d4d64654676ff82914354d63549f3050624641af5461fe811e440a3440982833d83f51743cff40a95569d)
(br 161
(br 123
(k 4 5 0x1ec57a9e98891a96128b)
(k 7 11 0x87a2c296127faacbb2127f840a2253d2752c3d7620d27142469aa4254b0f9d9ac22c52aec7b4688b2ed426990f22a43d27b1a5a4ebfca0c2556952628e9115362e9392d14a9d7f92d27445a941769f52a84d31163da352a1a4bd09d7f91d87a94f34b22aa581cd4a6093b8aa2c52aee1e2ee4645452c246b69931142409824ec9d0f0bbb1a4e284529429539c24454d2254e620bfd572f))
(br 65
(k 6 9 0x23c8aa8c8a9ac8b0a31e55e7b09d8492d43c9693b4b46dfed50a1172818a8f66091b0f6a5a36ff82a7cf70f2428e627612ab)
(br 53
(k 7 10 0x4151513b093fc97a9a4ce2abb20a84a1e2ae222850f7f8ab34e062e4ff29a4f54b63a4c6c445266a888a76ee1ff5d52535609359885ccd62b4b08d8a9034e92d46e9a424ff5265e2deb4d349d52e1f3b)
(k 7 11 0x2c71b236a31424097a499054fa2c276763c85349d82a046112a3097311469ec369112054a3d8a5508a1518a53caec27b098b86093b099789d93888a34931829d22e4995a254f6429a5feab09514b053dc45d0f5293ed31e5160c14e9bcf644493c148da0a236954162aff0a14a93b09558ff42429502a11e57653)))))
(k 6 9 0xd52f449cc445a4a45c8b50a9434e6a4987eaf4d5988512448d2854b09296506625067634c6ac264e294d50c284a34ad8f684a7645b4e5f1524e9d9164c53b17a8b4191b11)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part46 : ClosedState 218 (0x802001204000000000000000000000000, 0x2000000000000000000000021ffe928000000000000000000000000) :=
(br 87
(br 139
(k 7 11 0x355521e57a22280af449ae4812f8ee7b06aa450e2e4d54a8409e44b5096aa547ca86875387f1e425ad53ba54a6bb0a3254a59464a9dc3b8b94a8ee2b0b1153c8d54a9862554649846a547f298425aa9530c61a8cef2b)
(br 149
(k 7 13 0x92d2d3d0a2cbce623e966ac24a088d24ca52060aa5947272023e6624964e9688d4b6121d48d174810f9539bca311a2e9276a9027725a8a8ba40a3d86285313e50512250c254a9522298a3aa288f4c54599861a3c771366f938c924a8e9aa6125aa5a7b27849258aaf41bcf56497a5292661925978354dec32952aa9)
(br 124
(k 7 13 0x8ea045e8713a94a4090e49843a9c7746b5424ca2cfe4a8e8774fe4e4fc8724e5e8f08f2992912380c951125f09ad9ec4751e6a94d51d2f54c6a8be3bc8c4790311998d554c47a4e4e1026accc6ac25774b28a4c47688a524bc80a8294c1421c8fa9c964f0b1021464aa757a4c5250952864b27425aa9b)
(k 7 14 0x7108f5d9253dd2ca594c496964957685c1411e535da172f17685a2a80a54809256a92a9b097cc64a42d2a389aa2173112685d05722545cce50230d2517624b6b4cd3685d060a2e48f1729b41622475331aa5c93b2524e85a544d93a47a8e0230dfe2b6479eca592582c2c84a2a272612232582861204894aa6ea6bd))))
(br 83
(br 139
(k 7 11 0x52c550310ea94243592a9785ccbc93a58964752f13a5d438a0c5443d2c8a902426972f6aa2c1f31d102a59f34f52845cbc958497222cf90813e63a196127f43aec8f88ed2c1fe971597cac8f884cbe56c3)
(br 149
(k 7 12 0xf91727a8f922e121f22e5524aa4d1e2544aa94813f84aa963e254f912a4b379cc848f701fa95164ac244598240c565e254c911d40a64fe3dca92544aa2e3e9b12a1ab594f5f2244a5039d4cde54cae3b09328d5224d2b5f47959325112963f27127425154a8790f24f64e49e0a8aa543592b0347a3e24b151254ac265ec3)
(br 129
(k 7 13 0x119a7cf453d86879eb3750c4991a4c8c340848d026f24657358274817c9873d2352a22a8119246a2a84986959792f1bdee9b11a205321ad4a294c94242054af9979151f24ca3d2abb11e87a3ea392a7b8b94de5e8b11e0df1da7864c5484c94a2aa654c765e21254e2a92cbd174b)
(k 7 13 0x253331378ec3c88a4a21ca58e894ccd87532124bd0192897d15098e9298789d49c8ea4f2f1fc4e52f9389d4f6524f4bccbca98ec3ea62149d234354c95ae4e2a6460f2b5c9ebe6f1fc7b929829930f3ba6c989099188f4264a8e92325f0f4ccc621c7f43ceebb10fb5a52444a143ce6475022353a4792f3dc7ac3d09495aa8b))))
(br 67
(k 7 12 0x49511474b51f4415014463a7aa647aa2213ab982a029b28c4a9725055192931474adc962280bdc20a96a3b114d91525a8ec4576ff2128e9253dc4ddef1d5496a2748f518889ab3f49c93a6f1d43c4da168f6189523aa95dbe42957717)
(br 123
(k 6 12 0x13a27606bd23a5e94a4eaa42450137a22468f92f4a94c90257111405522229d8189d7c9ec6a91d4ad03528a522252c257a7f1014463a2566f93927849922a48b18d4a26ca53fa8cc3)
(br 81
(k 7 13 0xea4694ac307515c6f4da968589b4587f94aad911619ac414adc45870b0ea378fa9b1368b9f8854542147d2362a9b1055051d234de454a54458684c9e56bd1224d86b4ac9b22c7d5e9262247d52aa484837a964e0debd2953628a98c952942485c9d86f9)
(br 77
(k 6 9 0x4dc7cd6c9b90992cac2457a2045dbe448902bd2fcf41bcd53688aa3294a3ab9409f27923a8089d5c9019596d223254044eae499a4e6488b4ed4c2e52593a3b2b5e92956d1d404a9a0299c95f305)
(k 7 10 0xd524c415223ea654f16a1ec914c8993ebfc2664e222997faf450932978994ac0c2a5eaf9101409f2205033e52a1b49512af92163d916bd4e83686b4bd024ac0c133254767af9509113e448af4810a192a2c81cbc459227cc1496a323e5424ad0948a554ac3)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part47 : ClosedState 218 (0x2001204000000000000000000000000, 0x2000000000000000000000821ffe928000000000000000000000000) :=
(br 143
(br 83
(br 139
(k 6 9 0x4aa94918958a89552abc52a2ac307bc75154454a3dd3e8b2222347ba2d721e4454f27b9fd86ab1fa3c852a2ac32bd2abb)
(br 129
(k 7 15 0xa52642662ac322a8d2af1d1164d847a948126d564f9326199226a2a593318a9354dc95936a7c8deb2f19229a9bcbc4da7d1552894ab2a54049aa9a4bd931561a4e9510248d1a48d3261992f724e8ea927e88b2ed1b4888b206a22acf513da8c76468a89b13b1d1224ebd44d8b945aac8ca52a52658305)
(k 7 12 0x2ac294814d8c355c448a9224d82048daaa6def010a50fe8d61891132c322820d4a55c9d3b05061175232645293ac182bd4b48d58c91b4cd151ea8b4ec4d90648a2a52c9e0a4ec8b49c3560a4c5fa9b295ee139a6a9460c6c27c992964f051929198301061d84a109b4fb0461c069a388a564c552b2b20a88823c8b2e8c3264fb05132a32562a1227ab24888958ab0c48e0a7ba7cdaa9)))
(br 87
(br 139
(k 5 9 0x15723224bb7e83caf48d2ec50cae2a951124565685a8c7e9674b62a2729fbf61683)
(br 84
(k 6 12 0x4cd1525aa0a4b4727e4cd4144a2a4454a92c9c4d91e5c9154a4e208f9aa8e64cfca548e4a4103ea3d724fc8f92974929254dcbc47883619aa23d4a95)
(br 79
(k 7 11 0x44a2a67115224ce9514a448e222471408a12052a51a0c1c64e5d89d2f4f6222a0a4b3f15640aed122ee46224718a92312238a027e9b45d9fa890c250902494e3154a8ff0913d9133923685a5727135415124ac554677)
(k 7 11 0x187154e49b0f6a08912249b928a307d51a6eae6711e257232ed158287fccd0542cfd0de4e8fb390fb15519dc40511ac90f9e901324889c461a4b3f24aa582c9c419360965f216a5224ce1861849b37a165f1727f8bb829fa893b8892951513f4494a8a838c56032711a415863f5128a9de5695))))
(br 71
(br 123
(k 7 12 0x2b4b516aff244a5122459563542b69a4e9ec894d911529495044593655c445c89d1b537019faa427d1227d4a46527294889024e94a9b3d888a95162949b14c8b55af49aa5a7e94182840ae4fd4492f4750552cac4d6b6296562955629b1d133312e60303)
(k 6 10 0x26a8a94b2714a9513312b53222a492b639392d9b85064e6f2d44aa655253cc314f8d9dd330bb99cdc4d9565d8a9aed3bae8bb4ed5399c9d7a2ac5718630ece771566194a98c9c7ecde06ff))
(br 79
(br 77
(k 7 11 0x25241a4b27103ab94120c8ac04bd40e4eff20245501938ee9b9015e9378187719e1e9523a4694d4c70248d4d28b1d818ff24e7b5e9819592311ad52067e304c34745e952d52aa52bfe0a4adfa4c4a092792a3a98d5499a4aa51635bd3949ca955cfe22f7)
(k 7 10 0x9dbfc2f5fe9513b2ba8d371ff1714a2324495b5b15292a2ea53d91695bdc4d5417a91549d032a48a956bd7f8bb22ac326655bfd2a4ac85b0c2a6ae99a4e267358dbfd4623363206ff22e818e62545488d88a2586ab4adee77))
(k 5 8 0x1aa9b9fe4454abd1034d96ac322e95916a322e618ff30c2632380c0d36ab)))))
(br 122
(br 127
(k 5 8 0x187370a893f80c1440532874d897a951943e6ea90b593a8e2d5364666f03)
(k 7 14 0x12f2ed432969e89cc060a405521358094b054fcac9188dcde6a15685cdc3fa6e5e14b2711e55a6e0a26d5e1aabb4ec99aa691aac558ab356462ad538ed6c8ecdc55898d9c9ea9898c6cc64f91b9bcbca4a3a8d8a9ced232a64fc9c2747727e731ba7c14a98775da764593e48c9f8291d46c5cd3f2f9bcd47c81f4c331ad8a889d9ca6af982aa4ada6e26b4f14f306771d49e0a97c0d4f0f))
(br 128
(br 127
(k 6 11 0x1473dc7bcec55a632724f3f20a9389fc8dee3dc2650e7bd3c43a4e465ee8f08f12724a233f829b5524552748c9528c42646f75ea6c88a3a4b51d9f8f76091d0bb4f9ee93cd47b9533f91cdd17)
(br 123
(br 71
(k 6 9 0x24aa5a872714b4ae6a9293540e228ecc4425275e93b8189b46509a19ec9394f1562045f9ba6c9bcae3af9)
(br 83
(k 6 8 0x1031171713b7c96b4ee06172ab8b8c13e6566f2060f9a7a2c61aae2e2acc9959fc8ea627c8c35593148c8ebe491a77031fa409ab434d898a4673116912467ea6e569f)
(k 7 13 0x9f0ab7c8ab132a99f91d21281a7ea1c8cfe09ac2646d51828ea322b5253f519060c9e6a7c85f9fc7646264ad2344c91ac12626d26a819ce221b4a940cdd3e9b1562acbd4d8939cc8320a8c9f2988773784251a3bb54929fa55d3f8ecde461b4a940a6d3f2b)))
(br 139
(k 7 12 0x2e42468d25487558ab459e461bf46a9723564621d762e55613264bf4a5c9e566f11a255aa304a32628a9027ca1e3a1565dcd5434952b4c44ad46f9619fc488831428c91aa76187eaac1de86bb2128b14e8343843a0d469f1fa3c8872348124d2a51835686871aa955d82849341be43e5aa1b42368af9216d53b8469fad553a547c84e9aaf9418f953a8e56af)
(k 6 11 0x1f3254544fa7f0528c26cbb7ca9c494b59fd0c4d485be4aca6b154a8951069f1354e97a4fe3ab3877a5be54644488cb52517aac84ec94d5a0959596729aa3af92223e6c26ac560b2b))))
(br 149
(k 7 13 0x1414751108f29d4a4ee2b050fe30c93a0c61a4e954f87729c4ad9d4b5791d30498c265f1720a3f91e2552f13a55903369024a89b979fc82a9a8595a4265e8f528284912554e47c2482c9d9214a9b28c93a122054a8f5e84950653a953118223c8352c2460a0a224c12961298a6c8290552c9d3ef7)
(br 139
(k 6 11 0x2169f12f4092318291a05aa3568a578bb2ad8629655881a6cbcf729e979eec18e85d88ea2d7255a9498a465694a4b52ad51566a92a2ee6235646c9849272be22a7)
(br 83
(k 6 9 0x475094c51513d84a5498a2b2f12f8aaa42954520536424c355952f71824d89f9b89f918c327c81475112561f03)
(br 87
(k 5 7 0xa9254871dc5e8f29b16a4787730d7aff2969792fa989543d0550d3727)
(br 129
(k 6 9 0x2553f3b2467724e49d3f4316a2954b255864fcdc5a9864a93f0f186558ff0ad3048152907374f817b099ba7c495099baad1ef7)
(k 7 11 0x4dc8aa544c66f2f11e1dd3d4552d43c4f4ad84a1e10a54a1eaf434f8a59769ec266eff1364751e604a551498a3c60a8a7fa6211e30536a584cdd3ef724e2452a2ac9f25e93b0ca993e46d233bd3c618a527c3566b3184cddfe1dc8b1117f93548ca59ba7c7fa4e2ac9b849273d88b2051152a3deebd)))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part48 : ClosedState 218 (0x802001004200000000000000000000000, 0x2000000000000000000000021ffeb28000000000000000000000000) :=
(br 129
(br 100
(k 3 4 0x1027acdcb7)
(br 90
(k 6 11 0x1b4953e51123a81046987119ba64255014988eae646099479455cb3443eae4547b478955ccf62243d372032f1114aae44a5234de227ca02cd40a7c88a1297a9c1169910147a7c36a029b66946b7)
(k 7 10 0x2e4a714e6b11e53a541269f2551ea30ae4d8ee5b8a50f2f5444a34bd4f2326e4794e295159791122cc14a9372e44c987296689326cad0f94a68e2534748cae4565ea711d7cadcf30f2527a9297c92947632294b727a9f13eb99189e93dacc2423c9f94bd66ea1)))
(br 124
(br 162
(k 5 7 0xc24be1245a7c22d36af05798444d5e716a902a711a23b09a584f9031d33646b5)
(k 7 12 0x27a5e93661c94f514b939ea2864b09093b0d0992ad42beda29ebaa6a729e8a5abc9dae6a5cfe4b050b784a22499ea254a727b1f82c3c89a4a25450ad4c329d33828979c4c128489cc45294246a3a66c14a793f29c52c26b613e939dcf61e2b4cd113ae99b050a793cf484c96472927a25ea72549fc4c8994b29424849e61e14e8bd352509553a4b3d64895264c9252185017aa360ad5))
(br 139
(br 145
(k 6 9 0xb5324af40498a52f50a11c55b28313949aa19a5aa06232d2ba44c95226bd2d68a0af89b54a5a9e98bfe5b09)
(br 155
(k 7 11 0x50a3c479265a942a927c52dfe618a717a8f8991330c5b93e7fb356a11f132c621c8f2de96ff30d931117196a7a505718e859252a0a556a2542de5abd6488f25e66a7c96a5543090c922d016199a2f6127a82d6227ab0e7e27a5c90166a127a926b508166a853e21c549468f29c2d8ce84a027a94eb512a808a97aa85ff33)
(k 7 12 0x4cd3f479fea344c23ccd11e57a5666284a39f95b89cb499c64226255ff119684a90e4793f45998359464aa2699bfcb950909475113343351340adc66a129f1118994e29e66ff1feb95a8a12f53d3d42a32d7aa12d514623d2a2bd4e445198985ba3c4aa1e66ff64d2c255fe29c8f899314be12424f50a796bfcb9508994751119a23d86812e444e5a53bfd6a17b0914ed513f1425bd2d1e53bfd935f)))
(br 94
(k 6 8 0x9930cd51274ce22ff22693a3b370d5579e482a3a98a1241484c4e6f0f20a26d324f44cc961212226d6f2744ca0c266e28c9b2bc4f613654bdfec9)
(br 89
(k 7 10 0x254a52645284ca4d1f0f28e4991d889023d9364544781a4fa955cc444aa4c82a9687a6e12a5b43d720873743d0e814fad482a029b91143cfa2d4439027d4d905455227a84453d3ea56120b64461e7d4255ec9)
(k 7 12 0x474d60bb1d388713d9368f1011c50288851c443ec15727a92d28d2f2b7057f9114da7c8290ec309295e5d3fe0a61a848a9252827a936b50d52692a990873d4863fd133d4f67d4786ac940b67b479367d30d5ec9))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part49 : ClosedState 218 (0x82001004200000000000000000000000, 0x2000000000000000000000821ffeb28000000000000000000000000) :=
(br 137
(k 7 10 0x2acb515b474dc98a9c4c9922656a324ab3595e3250526288d1c96cdd1f3f262202889873f9b95e32446c5464c4482898c3d234692364a656e53af4a885669e648acabe8f9ecfcc12af318891156cc12825053d8cc8dfb17)
(br 143
(br 139
(k 6 8 0x11527a2992d8ca546493d96a2a99a1ca326e4f5374c6062235b32498cde6626759335319693d2ea57d04af8cdb1cb62a8f)
(br 129
(k 7 12 0x6716a95105204f251adc7e894a7aa1325153d64614264bf66e13e429294d4c93d982950f660a8e32244a123250dd51b13e11b4d3d87f28c7b26e475109b408f6c182a9c518bd3552a49cb729d5b16e9ea5e99c560a0a17ecc66e8f)
(k 7 11 0x46c5360a96c9cb726296cdc9b96e4dcce19cb54a8992d50e9b12d0bb4d11af54de0a20a96aac8da5b1926d2a071318868d2ad0ea70de5a93219ca32545aa1d361744dad4a153aa426d861b54e23c6f29c4ceb737828479114151553d4c369128d14e9bcbd9211e468954fa9d5611a456ce4fa9e46bd)))
(br 122
(k 7 11 0x26294a3448c141ed56244611b5354688d2d50e24491a343066f0382a7c2854682aa4949aa4660a43c8726681a6a988668cd5096b179fcdd3e1133728c355130554a3c5b882a948d53937284608999a88d53c14874f88e94e3251e6a9330528d529b)
(br 128
(k 6 9 0x56cc493927919524fa664cc98a9b2f4642551abda788ad2c9ac8c91cc4a5a67378ba9cada6e2d6b24de0a41464a95524bd1524636a344fd239bc157a9b)
(br 77
(k 6 9 0xa72133d16a8714e5aa550520aa9236938a79788d4a8a751884cde0abd23691a1e19c793045448982b0cb515d3060a9ec266e4dc4266e9f10f48c52cdc679e8c151a9e9f03)
(k 7 12 0x1fa87c5d0309ec5dfa2a31787909416075b24e9aa2e3f607310674691b4267a102a12ac34a352a214b510a8d439094de0a4155214a2dc8591a05115e89ba3419e6f531e4a99fa4c49bc467a950c9919233066ea327627c8d324b7306462dd233066f058190f4b4c121f310bd84a07232c687a97371fa09f9ba470313e546630f9e8fd43cb7a5d6e2ea7))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part50 : ClosedState 218 (0x2001004280000000000000000000000, 0x20000000000000000000008a1ffeb28000000000000000000000000) :=
(br 137
(br 139
(k 7 10 0x7c99248d3752942810f9234a521d021e57aab246a98a53d50949d569b85e88537aac219233e4d68122ebe48d371eb2d8fa9c5e902368bd23a5ebf6b62ad374648b989274fc4948193ad47ea4a7ab25f28f)
(br 124
(k 7 11 0x2128da3c61a8a94956af0873592519a81478a55e888c8cbda289b2ac2f8d74b8dcfc3784097a8f29d5623ca73f44d94ebd64888a4a4097a8fa5d4ca09574590522b419f8abd7cab0a7558bd64c9cfda988f2f48b28245d7c9f916ab8d8ab20b279492991c7c8e887479162bb4113fa0982a8cd49cc9c544c1a1c76a647ca722d3f28e931273923a9acc636204569c445a4e530f)
(k 6 8 0x55c552319255d4c2ad1e294d628a5f1bd373f0a75589f9bc4dcab9f97d9227ea0cdd1b82c7c9ba361371b213379f93f2949c92d4e519b88ab122c9a0c56a70f)))
(br 143
(br 139
(k 6 8 0x10f3719a43a0426e8d6688b43946ab1862043faad0e21cc351a9c2ad2d4dd9a1568945455be50e8f)
(br 94
(k 5 7 0x1414c50314af92364fe6e558a59d89fcde3b050734692252956a3)
(br 129
(k 6 10 0x131246f914e4d89f488c12ae3a29c3e51e55d75ea08a9b51ea10512651e9161c148da529b8a592a46474f94a447cc61e4056a1f28aa3d56cd23621450c6cee4f956a3)
(k 7 11 0xe68d94e47c9c4691ef5141575ea5d0fe445451dc8aa3d1a23d6acd28c3267a66822dfb0548c8299b0f948cd19a939ea506e705136c907766c3e36224509466f10e51c94295013c99a495012360a8b11a458a53c82d48d43c744cbd60aa75590f1925a8a787a1c809015585a8ec7187b3450880cfc7727e4e49d01668872bc7722ca1ca63a27d0129c9943d1b7ac151ef9))))
(br 139
(k 6 10 0x93d0466c3ca4d2c66c0498c646190e22c9f7a8db3721261887a4e91be48b7a8f2246f9246476328111d409bc409eb0f1028f438bd3e546a7)
(k 7 11 0x4145199a4254182bd451a7a7ea2282826e7f0580af4408f517e7e2044051a5ab353e539054784793e0da8f7ac1482956cda1c0c5199a82905455092469b212a77abe4a7a864fcc150e0a669270994399a7126ca9ab682a9df24dccd8191b424c152525213372a69b94ebd40e330f))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part51 : ClosedState 218 (0x2001004200000000000000000000000, 0x20000000000000000000008a1ffeb28080000000000000000000000) :=
(br 87
(br 139
(br 137
(k 6 10 0xc92acfd424404f52259224f2d4250155cfc6491196a333127a7a8f53f592f91313e4de306961ec6f0f6bd284c991a9ca99f2808889c45d94852a2daa19c4087e4996d1eb3)
(k 7 11 0x14356d3f0f67c93d3362333079afb24182ab142957ecb47ea7a25a7eaad2b1912a3f53da1c8cb09ea10f01648a9878fd1730f1fa84a1f5b4c4958c9393e49ec449fc544565e4567a1e6bec94b49e92b198fa3c6a9727a8714e438a2523202792464c5ea5d64acc508c119311052d3d930108d2959250bd696102c91742ea328737846b24bd08d1759287142959188f1e46aa54528234a96a9735b43bd61ea7))
(br 135
(br 137
(k 6 10 0x7a95b3f1538aa62bd1264d88f46e7e324f5458a926ea6f917a424c37c830df227a9c9c8708f254ad7c8bd21d16a709326cde538d50b92e8e2569bd0eb3)
(br 122
(k 5 9 0x5cc14cd2a445be421d528f26c21d1e6a89f5cacc4788d415aa1aaa5598a4c1552a7)
(k 7 10 0x5053111e5c9aab30ab389aa23d4ef906ab25662cc8f08f46a9df28717a7e83cb55f229cab888a52f421d4e29c8761be450bf6ce95266928f92cc7c9668f438b35388f116a99821bd66a79d8b91729f13eb311e559aabd266618772cd4ef993c14928517c966cd0bd479365396647c8da9c294ee53accf215ab329c59a3d0f19)))
(br 143
(br 83
(k 6 8 0x2f48d2842959250911414f9468f94391c82882a357a23446a0446903057c9666f1923256610546b557a22a8d4a5f323)
(br 67
(k 6 9 0x45aac6ab24445051c58646a7c3d8379747b828ab6492991be43e83d88144c955632499aac4152ac37ca3c64882a94deb3)
(br 147
(k 7 12 0x30c2f5366f0ab1ec5330df25e937530535598617a9b37cfc2ad7280a6a5e901495f241423c9182af4f26695f12cab4a9dc8092524b1b24aa0d4d3382a3230467234a14da7c1022e5129f294de1bd92b3)
(k 7 14 0x3243e4f2668d52e60a6f1527c8a497240c14cd4f8bd468f92a4712e51645505354714aaac3f4f997a0b23202404fd919921fa958c89ebf47c902808c157ea63049b5cccc30cf555c6e0b670a14aa0a12afd445055e9055990546df347052aa44960abd27c8e1f49f2d895082a227727ca7250ea30a3d563e466a7cbd2ccde67))))
(k 7 12 0xa13251907ac8df2a709184a168ca0229cb909553c643568301119809232582acc30ca7157015e9052ac59c8c32612f59fd0c9695a1f4929929b9f93d2b5091124092ac31022aca14a97c64a6c4dc8ca77c855c54a095a4dbe4558a2b24c3478c94dcfc8a8f6619375329d7a1f4a71726a9bc9191148e9e26c87928478f643a461224c890ce9b3783da3c9153b256713))))
(br 79
(br 139
(br 89
(k 4 6 0x4449bc7488ae50127a8ea1319132f5)
(k 7 12 0x42557271269abd44556b4b43c8888d439273dab6446631919a98a324d5594f46f24dea22246a1c55942f544cdc5c92a43923469375091d3e56a294444f698a462952b27142c31021ed6a2951a878c92329491c9c52b0c9194a3e4abaca1deaa724627e4fe6e8ca5ac30b66185b30a1d5619a4dcbac35083396a8745443cfc81a02889fb371fb2d2631947855b0c4292a444f95a92d46a1d4f1f))
(br 135
(br 122
(k 7 10 0x49e6a8f2cc23e06234a57c88d11a6d9aa9c4766b3714a215235596a871418f8aba18b347d7221eb62ce9224652be4174993063f3514a91d254e24ca515da68ba4c90960cd66f0508d9733f48c50d32a4cc66a599f2cd)
(k 7 11 0x4c45c9161c583153e48a889235f2ab222b50ee53957236a7989379da4e4c4d53f43ec56ce950ee53853d46fa3054a3564626aaecdc4da9e764d4a52cc53be52d13599b064f0513611e8d2ad0e9b898cd43bbe6364d493c165acd137888c14266a0b384cd65e4c498c6cc10b33066b094a8478c11833147509559155acd50f19))
(k 7 13 0x1fb3748c8e9534cd4393a760b92ae071d26a8dcec81a6b27228812848d175233066e2e4b5598479b44c9748d099234a593a36f915647c0deb050c382923819f21b488a0a81a94f948d1a5a9014b4398ef153e5569520a40a227c919445053d43d56a4abe5564151115691be51a87)))
(br 135
(br 137
(k 7 11 0x48d1b22c544c14267a8e95a23543282989e509152a0a631b08755b049e3f4d51aa8d1aa43a94ab45be47ea4652a2a7c9413e4a5a991511b311924dbe4a545af46a9025a899204b5478d62048f4d49ebe4528f520532790ba38ad50e10a4084d3c9ea991ea3e97225a3cdeb3)
(br 122
(k 6 9 0x12223d32529aab315122d1a529330311a599162a2609b48b55845a35aaf9091294475358da64d55988b2d5534b246608ab142469168f355f25484391e993556705)
(k 7 12 0x117193031022f55aa517a27698cf607151096497a52acc20503559aac12829896630d1d4c6064c51d1929b16664a95f2264a53551d1535593115640c74a53c9162951d60be50e222599f33b1f281cc52704d8f2f96188793d9d2a1f26a98c5ea2cb31663e4b3a88b39690360c9c81966285f260c760b1f)))
(br 139
(br 143
(k 6 10 0x4bc3dc8c7aaac2e5464a92c4448eccd562ae32156f52e64658cc90da52983339ba5a87055cce822963296a6ec324a9e916324a191a6e2aca115259bd65b13)
(br 151
(k 6 13 0x53c378a7b0ca6ae5574124e324a53069f4b29a52ca2a725ea368ecc48dd34c1a78b556cdc1935f24eabaae822ac60c265a192fd2b5634c66f1329a182ab325fa1225aacd313061319)
(br 71
(k 6 9 0x233013d480a327a8952272d22237c64f73106749e2621c6f84891265ea3d56ab305a9934fa588b2cdeb1522644cde3242049564b0ebef9)
(br 55
(k 6 11 0x424f51ea325225ca8c59a320d659d3e962f4b351c9c4266e07aa12d564acc81246f91f2aba7a1c6a9525e86ac8cbd52852a1c9959909988516134f50452d7df313)
(k 7 12 0x21d56529834b26a98c8c2ae9649e47430a5cd6122ce3a12aa561cdc4f4a38e84ab54ab8491d1aa55c250e938559ed871908d1969e186284b5326374fa594faf88728c8d6a82851a7721c8b558a918651c0e6ef517a409f2205425a85290e812f491909b7a2d5713)))))
(br 129
(k 6 10 0x6f12aab29a186ab4a8bd325471928e304811868f379272e4f530d570520a060c14df27a993d4151a97935146f54650561cdc2ae3a22dea26e559732f256c62ae9e1bc3c98c812e53723)
(br 124
(k 7 14 0x10e59c8b89843c55137aaac468f243986458c324f134089b255516a861a543ca1c899ea8b3f5563d422c8726eb34d2f4fd17a7eaae36c925223499204732d6a2264d560951304c9285fa23cd58a88f1ead599852dccf58d83050f1d44c4a9424cb0c5288f5091a4ca3693bd557051563d5133562a3566723)
(k 6 10 0x439b59301444444da619330509b918a5648185869544d562ac89b248c99335888a5325fa49d1d26445974c91931548e0abd20288865899ea4dc939bd238296ab3)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part52 : ClosedState 218 (0x20010040a0000000000000000000000, 0x2000000000000000000000021ffeb28200000000000000000000000) :=
(br 85
(br 123
(k 7 12 0x89098a82fd15b11406268b202870a720d4a5c936ad87c94a53a1c4269e5399c96a2e270f1034154f0b5cf42e6d665338af134581954a8b4389921d371f20a3e55a13c8496d0a2228294a66d3c2f5112057252c4d168f06149483a794f939278f87e9447c9848106b13d4f1189840a3e02444f9294810a589a2c848651c5169d669174248b07692c651f4041acf952a9d0e7f)
(br 69
(k 7 10 0x4b21c478ff1325a185154387719c7c93da08af138d90581c7c4094a4747eae4ad216a5438878f853a04ad295ea2369aa4696a868fbd60a1fd1f0a553a3e2954714a8ca9c9f4314e8d99c4394e8dcb4608872594b8da4e270f)
(br 63
(k 7 11 0x25287a37131054253a5f112408c249481225013c911082809e42f8d637a041851184a2e890be408c28f898a740453a02f982a942e8714994a4047ca0a7aa02819bc808e3094eb341f2614481350230a031d3e62e0c2898481563a7ca047953842c252687)
(k 7 11 0x612644e97d1714e26d331f0795c94a1e53643a0a2949d13af5668a72129b0854da64a52748e932668814ec6e2610b5b2e423d72529394dc645ca0a24a9d66c7cb70f23ea5829d831f82891c7d0912647c5d9b03))))
(br 100
(k 7 12 0x43c21e3e0ca7f878ae21cf71d8961f444d02451a45745a447aa3e46d1311e5b8784f8191341dee2f444dfa43d037aa0281428f705d8f9ef4540c8997a910ca2ea1d1699132479017ba2623d0e7aab417d1f11348c3cce47e0644d050b71b40c3d60a46d1f1ae270f45a6c216853d4874c832a6d1247c5f4a445d134651f7e99522a3)
(br 65
(br 135
(k 7 12 0x20a6696c7e9f28292530d9b1b42c9d9868291b7ba2c52896205168d8ad102a5a589f0898891640a94d6438a514ab914a56d4b8ea051b7bc645c88b4090e2e41fd09488f960c6e0a66bd4474f98d8528d29124c3b1acfe2655b1224299b1b338bd2445d1222a8fa5e8d27ca048a922a50de47a6448ab51713)
(k 7 11 0x27d72fd42503109819038d8529e6964386b0a58d99e261bc7f0fa52a7d472720640d2729e2f6831b51c7c2b491478b92062466a8f8884794645c450106d47a454a1168f20645a949f40bdc3051630c61b36368189927c264be3799c1f281a64be37899103465727d4fa8c449227f9390b424cd14142d228e9276199b1b1224048dc7d4645ae5ef05))
(br 130
(br 55
(k 6 12 0xfe275293351551cfc8ac7c8c8b94383e4fa32903374ec5b03e94a794e9022dcacff2703e9c5112053a1eb353e58227c89a76ada743d53a5b3f9170f1474d9ea22c45a4a9b30e3f03)
(k 7 14 0xd67f1864951329d22609024791d30e071907d5191b3f91f0123693861c6cfe4ad09475274787f23d1b80bdc438b9183294584fe3a9399af74787c9f4a528ca71ee8b3fc1c4593626ca31fc4e97293a36cd454265258e987032d88dc9d0314645a06899b8f711d4dc0e471f23621e161328f24a5c99d364591b1829b081359fc60a2a8b89941141a5be60f0f))
(br 124
(k 6 9 0x23a98a36f7282cd1314e94e498c14d93723c814591d13a5699b358dc4c98a524d93123b095069707)
(k 7 11 0x4dc5ea3b5330ca4ab74126240a833d25a98bdc30e9a475ee66c7c576a2173499898254496c65022648f2744899a81a088b5ec4c898912963244d3644c89227494644cd851e2268ca3a812f4a55c90723a618c39ac4e531519a52e3aa09254c57a1254ea44b92941a522539724ec763227448a95291168daf62709))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part53 : ClosedState 218 (0x2001004480000000000000000000000, 0x2000000000000000000000021ffeb28220000000000000000000000) :=
(br 131
(k 7 12 0x1132bc9b1223ca8c518a399c5c7b93651c0c84a669389b244812e5ee24ca31469b81c8c2941bcee914e853a672b7f8959bd721e47f24aaf49840a744e8fa46a8c2249d37abd361723c94c52a26579fd191195cc55170526224ab9849f24253f3e5ee8293721292d4cf9899093e50544d261f2f71f3054dc3c4889d579090deaf10a17d1a48bfd4620aaf40c7f8ea468ff42a8d36c9)
(br 128
(br 123
(k 6 9 0x13c6b4da34c91024291aab10927eff2e5054d97c8d95664a0af923a7c89b14e409fc3fa2c204fe45a3d56a5)
(br 130
(k 6 9 0x7c94b1d4ec52cb47cc6c5c85ca34c98d91d2e4a555c54465728d88d5593f91895a649f42d4a0a5959fc52aadf32714e578af99a369384ca7c3f95e51a34c92ae2a27d4aff)
(k 7 10 0x85244a510a48c5417d324e93f45612579157fb247fa6e3588abfd4e8d11a528ff29656274852363eab25a8a8ff578c9256559164acff371568abfe7e2464ae2b192a685a5626d4657b24294fe425461fb1757aae4e5552d504a0c64ab232a53e63713)))
(br 143
(br 81
(k 6 10 0x325052228d4d9172312223622a088d14148a0e3226c4dbfd92111828f2b93fe4715042a6d9244d1d82be448a22106914460aa506122c691cd1a528be1849d214eeab)
(br 123
(k 5 6 0x2070532452a9c22d4a2e4af2951eab1723e49fc451a0614299c4ac8137abd569b)
(k 7 11 0x11b26281a2cb087132662a0aac24a4191eaf55916f910b5291b2568da44a53f90b5787f23c8d0a553a755614e20a744899c444c23e8ab92abd362ac55ae45463a476467c9cc9d9418ec550345c14414829fcaf8d882abe1623c53a367f1cd5643c9f93f3e55d1931520abd36216a54fc98bf4a0a627ebe4854e455a8a2468298c551713)))
(br 137
(br 135
(k 7 11 0xa70f954c9bcfe36830f2429479894a3262a7c89929506131465731522a98a948dbe54e8b11614c6f15e52a2d1e2467c88152a2d4eab06f319f222a7ca9ea64fdee54cf956c933dd5e4ed1b29c7cbdd169b)
(br 127
(k 5 7 0x4b5194c4649565392d4c5538bc44296365767f051228c853b266315)
(br 123
(k 5 9 0x5cc8cf925692a2e545094454a4ad3d137257c83fc5c8b26caf918a526e7eab27e918af4f5f2c9)
(k 7 12 0x1474d94e6f0d2469f2416168f09b4acdea31414444e94a8ac14538f952aae5625aaba99fc4787f10c5f42d060be834d88317c4d985561568aa8e9b378ab91abc379062f9360be9b23c85a0ca39566f578296366b0be185112045f20c8f52aacff3f1562ac41ae5463e455cfd160713f91158c714989328d0614d1eab126519070b22d5f17))))
(k 7 13 0x45c8ba2c23c48883529fcaf9390945dff2b08b9888352cdc398813f916a71fe938831acab22ca0893208a540916a74dcf33d22e918915290940c41922a508348c565648c95c54a53fd3614511222ff2567fc554ea30914f8a79189145656424a7445ff050a55588d2ac46a724f9fe22e872329536424ff23a2760a116ab88a954ef7)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part54 : ClosedState 218 (0x202001004080000000000000000000000, 0x2000000000000000000000021ffeb28620000000000000000000000) :=
(br 131
(k 7 12 0x28c538e68b145849338f8f74fa6c7a91d848f942511a28f5222cd949112229291194b348488188cf66e3e51d13e51b34f5a5ad4a591f27d461868b2224e53156e3a9b7bc646191d26ef94d89b12227536775187c9198ea6deea1252137314754b7c8989ea4c5f288a6d9b0f026df29d519eec9)
(br 143
(br 81
(k 7 13 0x1864dbe43e64a99a2e7faac39a564752b7f9372311742cc35289d1564db053d8ec64948a53053629299558a51f43ea6df24a54947525858912258705122619367f8ff4eb2482a32538c329e564145f294648fd9b937448faf94d98c495374ce0a64a323e89486f235054e972c120aa50a7247014e9733320b254d88914a6f1927761a2c46d2b2d5199385abd519399fe1328ca0cee9f)
(br 123
(k 6 10 0x4daac8eae44d839a6d56f932429aa53063b1915db0963a8a4a0f98d9729b11a4d99a5caae4e465490b54da7dfe3fc4f5497fa6c5c8a7398734daac9e92ba4a7e4daa28b8e85ca369b22d8705)
(br 102
(k 7 12 0x133313d5012668bbe480ad44588b559fe1e480a2c7ca3b332d5254dc8c4d8a59489193a55dad5d1162655661c543fd6b4c89927d6a48d232927f25b08c313a4fa2c61a6692a6c4593292aaea30509b414f59aa2a92a5248899a4a9b1f236aae630f)
(k 7 14 0xa2c6487cc4989fe61bf47fa1e98c744953643e621373793986f91820b57abe5258d8f547525252b58588d24b0b14e3092529d024e8a760c744f54913a60a9d332d63aff07f23c8d5388f1c4c15abd4b955879082c127460ad47ca6a8c9fe8eccc8ec9536304612529113d4a582b92529b055a0c85cdcb9ae96a53936f54593742d2b16c1be567f26c1e5223b8914da2d8705))))
(br 128
(k 5 7 0x93a564ad373f27c5a89b4ae46cd11d53656608b7a7f2b91992f7)
(br 122
(k 7 13 0x1391065593660c24425064dad4559374316a4f6121268360cac419564d8c195a9c4e9825a91d13b2323ac15392b4dd86ff127a19514e66f0f1318491b157171159d8b55591743478b543d3616a91bfe56cd2168b9fe0fa4993f859dc61906ff9590b3fd363fd4ea3)
(k 7 11 0x50ca1bfc98c247f9864acc352bf4224c195c743fd364c4a6c56869bcf49b90629cfe13a8ea951e61853a0c2dcec5a8b527a6d43083608c1a6cad3e4ad3726ec10fa4dad484a364984f99d3624660c7556a726e95b0dff0512b9389b14e61cadfe0ff41cad3ea31fe519863fd3642c8b172479fe9ba185cade9b49c7f24e8f0a79abfe56f7)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part55 : ClosedState 218 (0x2001004080080000000000000000000, 0x2000000000000000000000221ffeb28620000000000000000000000) :=
(br 81
(k 7 12 0x1bdf30b2527f8ff3de4620a9d378c31cd295a8c3256ff8b9290fa4a51b0513a94ad5f26b04ecad2277232464b58d8572e516858829057a8b9296032721293a96ff9b88ac143de124a62a8d1ee8aa647a83de127346972c11118c91980880c15721bc8b60a948c8ae15c6b7f830c65728995816c6b95bfc5288b184fab98b882c9c416371f0692b8572f91f39cddf283)
(br 102
(br 65
(k 7 11 0x4543fc148896a56c1fd13410b25cc460b2b10f9490f0e7058d87322e6e3fbe48aa0a416362571b7f8b916a811fe7f938f92373111b7ca061ef50731fe0a4154a0f74688da4f15475454dd02b508f4695b40c15f301)
(k 7 10 0xff2708b5288b7cc0461937399163fc7c5c933809f307045c7c95c1c4ddf3014dc8c56d364dcb930e3e83c3c212f541d014d84dc7d07879274043deb6458ff1f23a94c1e0a6f0e64587310239a2cd6132731f23683aa05328b47888873146028d1117c9f48511a4590a3aa6536b5))
(br 123
(br 131
(k 4 5 0x145284b52c3051095a942136a71864dad68af9)
(br 143
(k 7 11 0x2827328a3986d7f94a5c882bfc5acae765b20a416829a9277cc6c20cf98db0c5c881112c32e4c24284050595a94f9398b9234b5538379ccb547a2c41a1e5aa021ff5d49e0a4b4b9304a53f42e4ffae94d93c16562d487c6df29b)
(k 7 12 0x116a7039c8cf9a1a6c99a4621691d1485a1f313fe8622c45a9e2f190a52931b82a5a20a9fa72b90e6214a541bfe4618252c9c49c5b5296a428e6ff081294b685abc5291a23cde57a2c2058222d4a1cd063796f514244852d4b6ff91a6e332b)))
(br 130
(br 124
(k 7 12 0x2364eb0caf08d60a6c29c839b860a0e1623a0fb37a6a4e56304af4dbd41375b9ba4e918a7ce5358dc3c4e95e2d8fe15f0b0fe3064e7ac6d060e6f5236af0e23fb0d160812648d105827319c1bd0246a2c93a36af4dc7c9b89bada9699895b0c2358257a6e4f07)
(br 154
(k 7 10 0x12b4cc59e571b0b8b0612a0a9e46c1728360c242e507419592b4dc9bcb49d80c9c4595149d1b9b93748e870f136458b9878ff968838d8459367fccc60c6c91c3ce611ab93fd1b8a8299cc5b1fc529725a982294fe832e24cd3758c99abc4160a6e4f1f)
(k 7 12 0x26c8352c4188339a971b15d60ccc4567e20c6f16caf274ff9988b30d49083609cc2935f61c56371f1fe45516a58ff99c1c13b073995e3f8379fcd611a10246a173737b048aa3e5396a60c6c2348937abd3620e338ff370b58396d260f53690246e2ac122a44982529fc3f5128a98252abd0727)))
(k 6 10 0x20d2312b399fcb52465ac6c8b23a91a628d936a1917adc3c5a9f23f84dcfd1626ca187c1c60a622e62a20c9d46dfe24e7f22e2f19)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part56 : ClosedState 218 (0x2001004080000000000000000000000, 0x2000000000000000000000221ffeb28620080000000000000000000) :=
(br 124
(br 135
(br 131
(k 6 9 0x14b30c7a9058e873183053366e2a6732a6af8983c89389a0a7b9cd4e9b2529c9317b93916db7cdd31a593744dea44c94cdca714a38a264766ea59e67a44d370e260ca60a8b)
(br 137
(br 69
(k 7 11 0x4d52912354e7b3914e73156850a7278a72ad0a7124654e3a94dc43d5054e8f5468859e9fa3e89b957431f4c34123a21c3ea74a520e969c8ab4a62ac1085bfa7246cab308ad46842dfc8d286619a91b2ac617e8a5ca67b31)
(k 7 10 0x132529fc3fa0c7324ca9d6c9a91d9c87d9f8af19cc653c63135848b51f51b3f4988f10aa714e225067f61c6c1ce3e9383998c4f948c19b91d4a531056cd6829c93f989a4c18da6c1fc671cd323348d2756a46c275391f2731b2134336898aa64f49b9bd8c4988f57d2c4989b33c6e7eab))
(br 143
(k 7 15 0xa720c45845a9d37304f29b0779994e4583b9171d27e45cc4f2ab15ea8982a793a27551ae89b2ae7a4dc5466e73a093f22d86285513063a2ae2a26cab93c144e63629c9d26c99a7a9f88345aae3a56cab26b1b98bdc4c98613283858990b5264768f0734c9dd5653d33264b509d31902531020e6993baad36cd)
(k 7 10 0x22e3a93cf43063a3064f0533498ade859092d5564591d45c82c2c8299b1b1325aaac82a2e6e8f1316687322d1d49e0a47460c9d3d236cd9ba6cb1a464591749e6e0e643aac9bad88b0458ef4f9ca6b1b27aa7c8c9bc9e0aa7))))
(br 131
(k 7 14 0x10b4d9dc42d3644d051823ccad4e6f23d1f113415234d840c152349abc959fc3f8de4ea52275295089d64a8c9e93d958fe12995cfd4624c9b48d5e2bc284eea3a5c249e9373052b82a46a5a3e2573d41495c951f5194125305082a4e574b0a64a5454dc8d5f3323a416165182d64a8e846abe8b231025098247c1536f7057d15ee9988e86992d2ccd19b3323a445012164af75a89d4ce0a8b)
(br 143
(br 145
(k 6 11 0x55c45d575bd5f1511522aa32bd36454cd44d5695cfc9899a3b95e45c8ea0a771018ea8d5633466cdc5bd0143a625799a19aaf41aad17331394ad3f4d89b4590120c959171d1173127e45c4d56f7)
(br 155
(k 7 12 0x10b44c9b2264da2d570b0c15ea8999a44ccd988cd44e7227f1333505a089ccc64b1b20a284c14fcab08755a7a2253d26e0a8b8e855a8c8b98905156a31568b66ccc46c82a6ce65187342c9b28ea626c4daac559fca39f83060a7313a39c2c3f860d052582c6c5191239aacef27)
(br 130
(k 7 14 0xf72164dc9c49d3f4cd8685860c9d3645a74519ea669674ac7753ccd283133d6be336e64ac89a2c3e94a7aa0cfe20d334554160c6c3d4a0b36364fc60c6cb89829b93ca42948dc4c20abc32b349b9f847936cd3d52795846e26185411c59b3f1ea5047166cacda19b3319b1b49cee574fd1ee731334ad5e1dd0f150ee205064ad333894180b34f513f8dc4d16ab)
(k 7 13 0x2747b9472724e27637133349c91342c9b93c9444d160ad53eb6cd44e37153d47b9463dca32b64aa68a38aa7a4cd1b0f7368ad92a9a9ec9e622173508b49d1a5693315669273dca346c276369fa2e2619a51a27277aaac559361029d459313d5279e8fd2be9d13a7aaad4625727236c37b9151372714645516ab0af418674d9464588b55c6e26c9))))
(br 123
(k 7 13 0x20b3f22c4d89b99a368b916a71928ba47431366684fe931d8293f91cac9a8af7e9254ae7a6693d4692b4d525368af234a72168f458479564da9619b4b9595f8dcd4276832526a95c756a4ad3922ea0a964595695a4f3d23653d2b4ea7a2bc8b56cd5922bc57d9c53a2d3f0ab1cd164d8a32ac6493a53a2c45a6ebe4acab9fd164713)
(br 139
(k 7 10 0x14148c51a0c668ab57a36505168f23651a9c19b3114298c763737246475339b9375192b2d53748d9b011929195652cad916859573f519314a52325664a46fd5794b29e7a93f53c8fa5aac29d5723083858b1a4c47c2d56af28e4f13)
(br 137
(k 7 11 0x1a42f96a53aac2948f958a58d8a52d58626ea4bd54f4ad264dd1b29f5312653cad567f182306528daf64dea651d532ca9acde561754711e6b29c82a6c59eb2abaf9cca994b958938d860c15234d88f55abc498a7558648da46aac42d560beabaf9bce610691a4c418de1bd2991a6c49aad5e2469316a4f67e4aefea791b24b3d2f91e0e72b53aacfe81)
(k 7 11 0x1052ac55847aae12544b7c26361cc82a3e173722a5048aad59a11f372128da0e0b2b1053990557a6c1933f29656a312b848a7c6c8d9fc4e6372b82946a709fcde36858ab0ee479ccc10ee27f378d89d1031d959fc4089fc7656af828a0a730515eb548d9a42c8e99b2b2bd4701)))))))
(br 69
(br 131
(k 5 7 0x2bcf542457ccc2be9699c644e86f1fd469994e20466a651eb5)
(br 137
(k 6 10 0x29c46bdc7bc7c30abc57855a832310a88c649cb25ef311111b56a25a92ce54b10ba5cdd45649093f45ca24a555cfc2e4c24294ec1)
(k 7 12 0x52d0f30c2acfe3b8b53254b8d931295ee6181564b0fcfea33dc235727757cac9f95e45452b351a2ac9d648c31721851557a8c5295e61bdd071f1862e4af7b8f2668cd40885334da3354a0cd40888b3532b5186c943e2a8f14a5186b5bc46a3a6096b9886094b377ac3c7bc7d0ea7)))
(br 97
(k 5 9 0x3dc358f2832847ac3c88a2442e268fcfc95a3e87c5507)
(br 65
(k 6 7 0x2d9eb0f0b68586142e3e40519184f2af1fa126ab42e4f131325291960927578ab0af55c4d1f8889ac9c8d24e91a9602f7)
(k 7 10 0x9399a7f19aaf0a5334fe404f50b72b579ee8f0c26691510e6147852b344559a30a3cfe295ef1f1ea1ad4a3d4a510147e2b1d4387ac9cff338c112b4063a46a95eea713fa0aa60fe8911b2308d3fa9460a46a723dee1bc2351d184be8f57c4c1fc8c88d55a56af4794e2be0e11eab08d4748ea3d56af8982d8cd2fabe1693)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part57 : ClosedState 218 (0x802001004000000000000000000000000, 0x2000000000000000000000021ffeb28280000000000000000000000) :=
(br 135
(k 7 12 0xe6338c6a723cb31295aa7c4f91f3f137254b54792f53c0c2a4bd3e60a6685ebe5ee3dc17e827357857be50e5b040bdd663548f27d7a47450cf50514a5491d50c4c3c96a6909cc151e957c888a552f11597a7e068b1112660a599f210e415117bae4814f833be43ca5e1e52f33c0d4e2f445be435a5e66c0d1e9b)
(br 87
(k 7 10 0x41482992f920a64a8e28e4f2b20a5e889415f229d663e49627e7c9dcb3459051053b90522d673f8584495259b244a88b8987751cb449d3f8f93f85850ce53b27757538ff99c16566f12a898f74ce0a0f63bc14c9216bd12a6488b82ace7e13ac904face768593924ad57ba67057c8204b596a335b25a8cc2e2e5b)
(br 83
(br 129
(k 5 8 0xf728c8d2749e94f47def19127929924f6322132532519ad8c9958a314697b253737)
(k 7 15 0x24a3cc144f64e9ca2a1279da74798291a27446a3cff5084b60288c9c92a23399b8a1325520f3255ecac4791f23c8fcce0a27592f90ff9bc5c8f84acdc84a2a9eb24379424f9524e9253cc164e11e4fcde6613d95c9c2572512b9bcf64ec909b9e6564de67057c9cc9d86f27c9da82389424ccf22763e4de3b0524e28c9d8fb25f2f7))
(br 71
(br 129
(k 5 8 0x1170a5849f3250f53e5470d6819489b1952b49e22b51025e8d64466e4a8bd4454719)
(k 7 12 0xc980a2a828c9236223254a294774ad0b8ba541849d6489f5abe47f8f2244359c5152348a9e60abd26e59c5362b5f27a405093ccde4e20aafa6f274f85be5685cdc829424156b277c9cc5aa0a5e9f24ac791094a9f28ba32a12568bad66e18459b342e9e44a895829723e47ca12959ba844087519a81378819bad67e8b))
(br 67
(k 6 10 0xd52744dd7222d02b5095174f59ba84c92cc6486f8291d284c9136b51165f2ce6e092a3af79ba0447502a14fbe4469422354717)
(br 80
(k 6 9 0x1ad054ac2464a9da564da3303172466064f51d7cbdc829f28ca5e2e52f9f92b46606233033e5ee8b)
(k 7 11 0x274354d68b3dc2f4b94ddee275470311622e07171366a93a2764daf4a5488e60b9308e27709d35a45463dc3553635cfc4e9aa94be426e6b9f93f3d6672b458a322c5c9febd46c1445a06185f240c7cbded61f48b1f240d2a9d06d45ae4358f9257032065f9b9ce223e50305d4f481a7f2f35a2c117379f849e8325475f2f7409feb5)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part58 : ClosedState 218 (0xa001004000000000000000000000000, 0x2000000000000000000000821ffeb28280000000000000000000000) :=
(br 137
(br 83
(k 6 9 0xa1464954c48ca2ea9156bd098a4e7b1fb1b6489b1371b879172a71b55be457a364d51b8787b46d9220c6721d1f22240881529fd56b3)
(br 87
(k 7 13 0x4ec642252a54a63171aa4e95345d5627445c3c2749517916ab9e8508e23da0487a7436aaca923b1722d12f916a878335131b355165e85194b3da74d58b97c2ea363f48125aa9295925a84d5317cc6e1e2045d2227cad48dc3d3ab3)
(br 67
(k 7 11 0x11654e96849722548b55cfd310889ed368c912a913643d424d5922229d13a87845d3c8926e6f1d14b4ea37255a88d99c2d9ac2da6d56f912a0be814c93620e32204b98786523e87a0281102952a59227a8c8889f33d46516951113d91133a6d56b3)
(k 7 15 0x22cbd14aa9061205f23e5530f09baa5099f8a91949d28c9b7cad47c97a2a42666ef99f880a22a529f3f3e62e0caa0be452af4b63e4a52a5462948c912a911622e7a1b512f94197316d36ab09d46d4a444894642253d135a78f99ecdd2d466220b238cf489465029d22220e7a20e3244a942d9358da6d561743e53598922a52bea0935475f281879112229b25449e229d0ba4e9114aa056ab3))))
(br 140
(br 89
(k 7 13 0x214a4a069ac142f4a588887c464a26c8fa76020d62c9fc7b06b3fa0495539112141b8f25d23efd438890952f469889028511222e7e99c6b40a753eab29685ab6404910ce815288b56c93d2e222449f4169212219ca940a7430902809766a831352063a8284ea5b4521f1d24e96c5d0388ad420248c14fa2043d96849ca78da45fac9)
(br 152
(k 5 9 0x6714e20c9d52d0c8eaa43d9568fc5c4cd1b1172ad2a54d3d4e27c4fa9ca99ba3f03)
(k 7 11 0x4591a4aaac46d5283088aad7a23e3faae2e53d1f81a9c23e6f2ae069b1270ab2a66a8bc448ba0e3e13f3516a558f24fc0d368907b5588153840c44a690301244a1942808a146c9b339469f1164d91d41aa66a46d3711a9f156459463d8a34dc7c4e8ff27c9b46cab338811fd1f3da9e0613b4b1ec56d02418f656cfeab15b20ca755c7e2ea5)))
(br 128
(br 89
(k 6 8 0x11b23e4952d8dad426636c911f4393eab0f25c8872649f55899205927713a5c89f0f67f55935125112656a9b)
(br 77
(k 6 9 0x105a684faae633523e1327f1329f9b91d5087f27d6a274d54745a89bc953952c6e0af908d339325096b03)
(k 7 13 0x2951d27c3f8ab4fbe44f8f68d8af27c7c9cd5615643be4ca40c508bd3352a51932f9132a509952939265f2156f9b5a2c284a0c15f281c6c8d846abca322d567b3bc7c81a0a2074f1dd5623f3545c1574d9bc0d4a23ec927c64c0d170da4a93eab9891d20a7b26e41942415931b08714e3e4f8992064fcdd1f3faadf2a7)))
(br 136
(br 139
(k 3 3 0x4cc4fd575b)
(br 159
(k 6 9 0x1469d2e43f94645cdc5999a54a6e5cc14c903fd4cb99dc3c548f64188b5982da6d3e11a5b2b6a322cee56444aa438a4a2345bad9dc4c8f69b20cfeab)
(k 7 13 0x166ab43c5597a548a9ad8c92451d15555af4f614e4d9bc832a49b93754aad0f3254a2d4c9116ab19241a1e23a8755aa54359852aacc92aa5568246d3b87992a998cd49b9414dd539d9312ae9dcd6364c5354953d2948ed544187f539370f16b4ce7a5566b41558cd474b095626cb39ba67255a844a74aabf455cf592f9)))
(br 126
(k 6 12 0x54d3f2845257a19a419574959892a755127a8e93d52a85f3050ab11d50957394f5f229c9b5293f9895346d670f0ab27b1b5989d4e5f2c926656e5b17)
(br 130
(br 160
(k 6 9 0x17b3f1165593653be4b30a928450a75f2274b5936adcde7e2931b24567591523349d7c9619f96654c2653659dad1b938a9aad5ba7cd4ff)
(k 7 10 0xa52b6a7aaaa91365295653c0c52af46a89f0c9368f622d067155cfc27b0319a19523358d89927d56b319a5ea0640c3da469a564559376b4ee7e29c7f27d3727a96ab266c6cb90c98d9729159d249d8a31069dac959928cd5766a27c9947466cd6a22746a9564ecf4295564ec7542f9))
(k 6 11 0xa8cd42cc9b29d5d9acc4a12d429c9d9ab249eab64f525a0c5c2cc8b26e9e29d81546760a9336369dcd455a773d988a994f3b26c59a66296a6b5aae3b0f)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part59 : ClosedState 218 (0x2001004000000000000000000000000, 0x2000000000000000000000829ffeb28280000000000000000000000) :=
(br 127
(br 137
(k 5 7 0x4acceaf15e20e364561e2bca35e854c6c52e36a595a9c9887eabe7f17)
(br 143
(br 87
(k 6 11 0x3da0c0a6ab59e36071505071b93a7c8290541849d1522632829dd56bd23233441aa68e999111ec8ca0a4e992a52228ccc64f2b1063d90520e56a712db19574b55f23c4aa0e66336b65052d3365717)
(k 7 10 0x731fc4b54b274cc9993620e362571b28d56bd09528cee938a6c9e0a2ae6f0309baae071724e818399472740e5620a4f66a1fe568305b28c2d9fd56778d82ae367f4da7c3c906558831ecab20b2b939372ae0613eab0ab8ca6e82c0c40d2b82c9cfe2566f4dd46a7))
(br 128
(k 6 11 0x14f25e93c648d8a799a4f052129993193cdc29d4356e669ba4f3526693a9646caf28d4e9bc5c8e919a2a6a829112665a11728c7ba595251d9b1b20aa58a36689545cf733a68c9146a391193cb6632b)
(br 122
(k 7 11 0x3795641cac818fe1fe0a9b08daaca53f8a3cac8ba33378191b1cc55a8d3e8f1524f90647abc22b0f3f9155792f4ac98cdc98a2b0f466064ad1b11943cfe6b4f90f5484ec0ca98286f4dc508a18aaa546a7)
(br 138
(k 4 6 0xa7c6c4bd4b53c3d270a153cab53a1f03)
(br 83
(k 6 11 0x8bc3c9ba970326b1b14228c509071b49d5228e2e2a32b49d35414a8a4f3d2842852a54cc6067b15e43d1b4f8815e92b1570f2be2e29655c5c2e881284cf3749c53dfaa59e49524e2a3119bc1606a5)
(k 7 10 0x2574d56cb90a352cdc4d95620c7f10691528a551af48191252a048ba068d835a8c409fd4a1fcf69509b19ca34490f2570328d4a26e4aa6c989564da564ae36833f81fe0a4aa6d2b46eb69f12f4154b12d44a54a58fe8325e32517a5d6e56af)))))))
(br 87
(br 135
(k 7 13 0x12745c53e2ea388745a768d92f85acc2ce36a719a45843a2d1b22e27c8f43c2d66263172cd4ef519a45438aa4224f58d8d58585355be4388a685916b3166859568f4389f2ad0b2168f2ce4e12af912aa915353272b34ed4f1f11617a8b2ad1e1f2478ff1b2acce23655c7c8f0f58f8fe45acd0e2cca9aae4e3e441acd4f13)
(br 139
(br 140
(k 6 10 0x99a1642d072b21680a2241c7ca7102308810de9620d524f91323c89aa5135b2222ac54d8dfa52d2b93d3484a264b52788cc445ac64445a93a6ac26964ae4eb3)
(br 150
(k 6 10 0x8f5199b2b29c9799a5189f15695ce5fb1f1065395259a7e324a58493914aa12adfa52c2cc5f2dd6d2b0a9adaae224466313)
(br 165
(k 6 11 0x14d29b2b115a7b24b0a5659ad484a7e4062a1925ac047110945489649dc478ee83959664254ef50892cd6a2d42baae564f6523e50144488c964f13)
(k 7 12 0x53c8abd488a9a445f211a47b35eb2b1392b2f908947c46671f1fa3f6ae93c4c46c8b1ea3d60289866a05f21e489458794aaad1e4049ebd513418f54051159ad48f9168d91f9e85a9128f9792b29d464e52789847aac8b0893bcbc3f516a30ab93c4ebec9))))
(br 147
(br 140
(k 6 9 0x41a7a82c7c20e361dcf6a714f1309182a9697841c6c7b89844ebf1b52e92b312a475014469647d1b5854d1aa8dacc9dc560a2233145429d473dace272b)
(br 137
(k 6 10 0x4fc6520a88a24bd20a50be4a08aba58ab3fa172b2163d8a1294895590242c15e56ab4a8831ec85aad7a8f041be4f6a70f614e838d8832261620c6f9583da3c9ea569111e896488f25685a756ab3)
(br 143
(br 85
(k 6 10 0x105455110712952a41512a9089388f651af45e851d05f2510ba51a5a1125d1126f40446c460a9f1127c93f454c90894fc14ba21cf68322252a2a28c66d0495a664ac15f24157a8f)
(k 7 14 0x88a0264a5a54d3f1f28726a9ea7e0a1f2cd07727e6b0520ab3afc6c80a22454f94fcbd1947b17a8f0f63790eb3166a7828a34153d2a4b364cec326027ea2229c4a97a8f14e167416a9bc276665055f27e368382cac3e56a6487c966b566841a7c9aa76b311e6acac41cfe0b0b))
(k 6 11 0x1432162954b9688f14b47be56a64837d0447ce535474a7a864d6228dac29ca944d6c26ac560b2b2363b88da0c6f13a4a91eb532656b3))))
(br 83
(k 6 9 0x20c59a673b09528e3228e5a59c475faf98288ca0a414963dd7c3e5464652a59c4abe60a6f99cac8c9ea1f2812588d3f905399131f259953051667ca1d071b)
(br 67
(k 7 10 0x10544974449c43f511405567b0e227488ce4893da0c858518e2891b5561b438a25069f1ea3d91e0ee7b28c446668da3d5613a47cec9e93a7eaac8b1071b64823c7b41ccd3b42c4d52a55c6e0af927a8caae2790b158f622cdeb3)
(k 7 13 0x3248da7e55a3c7c8b63793a64acc88a027aa162cd2b4d446d5780c2c95952fd968a697b11256fd22a8593e5ea8c95895c6d63809ea5991b85cbd3d8c891146f92a5921cccd2a42ea82b09843d9122a3337c9c43f5525862a66c447c8f696ca47c8918ab544892a0ed3e4ad494d541af87c93ea119a54d4541445571b2564ae7e07b23c9f7ca7eab9982f4fd175523e59aab26b5f8dd9e0a77))))))
(br 83
(br 135
(br 137
(k 6 9 0x9b4c48aaa4559538d91b31be43c86acd448a9481a5a36102a9a369d55acc55a3626cc64548dbe5523251b2ad6667)
(br 143
(k 5 10 0xa19052557a255054fa067320650e0a7f29e8c9310f5a9ace7a1f2f582c6c9ecec27d03414fe9b)
(k 7 12 0x1030f2bd13a8d93612a795e8bd2554b8b84e8f34b2ac9b81a942053a2c7434dd2f3fa06324790408f29d3faac4ba589799d039d8a4d3e36b31521e57a52c2154ba7aad6652e07151198194b8b855a3646e5e9f989034ec8bd2e2a45d3726c8acec274a18dc15f24bd05549034ec98c6c81a2e9ad2d050514290e40a968dd9d66f5)))
(br 139
(k 7 11 0x28296a6f2f011d674b8993d44c8894aa6d2c52a9a88a272b8c9192972b6484569f4b4dc599f25490ef509bc04f243aae367f135a79ea27d4b46c428f22cc7a9f2790a5a594b7a9acfeab9b8848ff371ec4aaac4795629eab598f74b8cc0c11196cad1b20295d2e2a296a13d84e92a43b25f2a3)
(br 81
(k 5 8 0x44505237151421ecdea92f43d84e9ecdf0311b81cdc2e89d3789d46d37508a12549ca7592f9)
(k 7 11 0xa58290e7ca0c7c8be3e47e9f2854faac4d60a415f21069f9d91910637c16561bcf63e4771194b52a82cac8a8874ddf282a7d572727a3e4b382a2627d363da764f49dc165646505156b30b341888a0abd55d4c1569f82a233505d4d4a541852c155664be4978aca6a53683057ccae367f12a4a4274731fd573d8c83d9366f0feab8289ea0a731053faac82a6e6f03))))
(br 135
(br 143
(k 6 11 0x2627ca22cd1f22a34d3e66a88c147c9528184d9fd2a6691c2a5053d43fa25314566a26c8b2049acf463d35475563351d5ac45f259a1c59a760e239a0cb358d2d858559fd5127a82cb53727)
(k 7 11 0x26252c5c4494a0851fca99acc4a541cdc4de5e4a90e9b16a488812ac4aa0cfe19e16b308b8b85a9acab25e82a2c7c9cca59b896a364d4a58299b3745d061728129423cde2150252cdd362acb916a41c5c5aa1c419fd66f5))
(k 7 12 0x80af47aa0240a228d1fa4796628dea11e4387751cce3f410fd40a232d1f288893a3695c9495c7515236b38083493af912d4de668d92981a05eab52064dd2d2950120d1622e568fa84509022e4ab20e2227b0325a4cd039ec46622567f22ca120d4a12a5ac0d6719)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part60 : ClosedState 218 (0x60010000a0000000000000000000000, 0x2000000000000000000000021ffe924000000000000000000000000) :=
(br 85
(br 143
(k 6 9 0x9746c414db5520a4d2371324243c9722d1b8983794f2740d1b82a748290e44d5ac915a4ea0613a8121e5392a2e09ac4e5a82c6d16cd)
(br 135
(k 7 11 0x8ecf50514f8ed5482934829f222ca78ec4c1333541453c744c916f989a7421c52c152192a2e0ef271161dd5a22d0952a1e8624a2695a87116218d6a514b05a791d13b4151c9392f0914a5689d49a2e26c70872691e7e93554c693e62622ca144d5ac909742e0a3e55a10325549134953a23c4b69e47c5d22cd)
(k 7 11 0x14181c84cd44c2449d0609ad0a44d3a6f63d3c2d8a52428299b2b2f8a5226ad274cda782767a2960a8999b4f3790544c7ca0a9d3254e7f0fe1bd0966a3c528d666a2648493b34a5a1d133f860cf513226cd10e1bd9b1b13a2150e4f6122459a15b3f9272d24e49d2e26c7226334fe8ba788707f22d03a08857cb351f17)))
(br 100
(br 86
(k 7 10 0x47c7f22c419623f88543829925308c444a4a434252e43d16c723e878b121d8e24a89c7d0f45850ac4ff1b1164250f3085b4ec9b22d1b8090b23e4da5c8ba3e87a2e26438849369722c4194944c83459f47ca15628f)
(br 102
(k 7 12 0x19496d04532168fa1e2da4626cce8d9f495840a5e168dc5c20a8599483678838f91f4da2c46d0f45d2222e87a167f3e887a467d429160ce7d23e8b4d8912143b90a4090e3fc5c42c241fd0689a2e0ea40a0e3e8b5182d9168123e87a2e8491747d16752152eb10418fe7d0ee4390b3fc5d2245c6d18e7d0fa814b87f43c3fc5d264ac92a2f1b47841d3d3948c47c5d16a9)
(br 66
(k 7 13 0x9b1fc678fe37a12a30b28b1fa2cd14152fd859865890b21245ac4c340ca43f562518a4ac4c39e8b154d0b1474f10e51a166f0a4cf69e7f939294d4418db4d24b3d8f8a7d2427afda78998fc949a9494d67b1387c6c809862f86b0d66f33d062c4fe43d0e1fc874887d49843c5c899f52e3f485c6d4645b1c22d5242454a127d22d628f)
(k 7 12 0x1823fa849910f63a5c5387f5093222d1b1f32354a1c2a63619e831bc7cc3c4891ea96391f236639230f23e87aa51647c45a3c25b0b22c6b9f86b87b1d294bc4c42d015486390ea927a63a527f25d4249d0331c1b67b1b21224ac721345aec2c2e94546e7292be523052066389b338c746ca1252a70ba8f3f89329c4f10f40c0d1620c8da3c87a2c49e3645c8d52b1))))
(br 75
(br 99
(br 135
(k 6 9 0x182930fa83858c24973b037c4e8e13ab949a2c13dbbe5e2622d25839131bd079d9ac43c2c2d8d6858de92a2f5b)
(k 7 13 0x12715a54885aa50245d094891350ca45190195a26459212ff13618bfc4c8b30e0e1475b4ac5fe7f138ba4f1d20e8ba16f91023f90b16d1e42d0720ec3bd916b11861f4c390a121ac8b4262658461d6d2b25709858912269d9f43eb0c3e98721838809722a4b9929bc8593f0d67f509521d4814e9f43ec264f0511d4165656e2e414b123d6708f58c5ebf19))
(br 96
(k 6 10 0x5f1347c9f487a0a23282c7c58c5cbe26d2d46461c160223a8287d93a2f3f105a2a4f1f2427ca6b0f89a748b85d40884a060a21e8b45c30d1228c153ab9)
(k 7 12 0xafd2c8b4fc9fa764dc9c84917070fd4067f1f22645a2e8484e91f1710247a2d095890122f457c9492268389fa4c5c58c26532d12192844d05218f89fca48f274448815c9bc276c2102535cc964e2e43aac6130513684840a13134953a040d04de84c14b15cc3c2c61656e261732182895ab65cc160623c47a249f297198b88f19a589432910b89a7490c150383826e269d0ce34a0a588b14eae61ec3)))
(br 80
(br 99
(br 135
(k 6 11 0x20c9305c94caa30c899f5821dd3a1f48711320cdf4f09fd063a275632510643c5eb66b20a589261ad0f3b11d2c64a21e2e84986474f948c6ca188750e4b0b)
(k 7 14 0x42ca8c5d075643e9868bc4d210ff2911d3ea0453e4e10f4f8b90b83be4848de4890ea51064e8871f43ea0cfeb1091294fe438f91218e9f2859746d06d42a94408fe9d37814d03678ff2707f939278995b8da173f10b24b3b44cff07256495134ae4e1fcf98dd3cfa10b42a1c8341d8620c23c0e13050b195a26414b12951319f4b2cf3b46c44c2482a2650529a5a374f9395f12b5892b8992da5d3e2f19))
(k 7 12 0x33c4dae437a742b6549826b0754290e58a6d721ad0b0ea58a6d3b0f11387c6c1869389d67c144eac60620c40835b0d095291d2760a46c7727562b98796c928b12b86d4083e4fab14e9051d446e0a3aa75827f03e9d53a1f4204fb29075204fa17cde53a759ea3))
(br 65
(br 140
(k 6 9 0x1052a48e8b92a5fab1162c10fe5198622c8fa8d9e43c2c47f47b1d521465f14f0f2371f14628d8f1d609f423cfe5190343d1611e22d72486370f61a940ba819fd1e10a4ad1b4889145ac58ead)
(k 7 12 0x66ca4b919a2a4fe60a2c1730751d2c9fa3f0346c3f90a5487f4883e94eb12959e212cd5c9832707f3e819c5f3e90ab10fa913054611e7d30d52c719a2649f2d8a5044c554a549a4c14588516c529628b1627f1224c87d42b0448b36361a4991fc424b6495098db351e22ca91d5052c4548fd45a9484b3572236850b124cb656c8ba4e3635aa42192245ab58f0f))
(k 7 15 0x66a8b411865d40428d0327c17e964d29e4f9644d91689a08c79594e812028d88b3e49cc2c95b3d02a508b4e88b44890c050a2144fb3502b91723e51d30e42256c730e02a9264808fe2e4994490226440a7d0ac1))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part61 : ClosedState 218 (0x6001008022000000000000000000000, 0x2000000000000000000000021ffe924080000000000000000000000) :=
(br 135
(br 84
(k 6 8 0x49c33a1c4752643a8f4f24e8988ea8481a79bc4186a53c9653c44ccf9735a16c310e19e8646ccd52e9f17)
(br 133
(k 6 8 0x283531174328611325a9d9c37a12459dca5a724d525b3a865f0d59aa8e97833a2e86c32921134b2764b27)
(k 7 10 0x1210ad58d544a8958189ac74ad429e44750a8ac4c498431ac9384a2e2269d2544aa4cde1626acf44b6a70505f8bd2c4a9aa4ed9c37a5f1353c9c9294b61927b78205866f2372f49d4e1398e8a714e49d066b4b54e2645d835bc438ee93a192d1428494f7b14e282a12c64b650f24b94a8914a29e5a4ece6b6fd)))
(br 151
(br 147
(k 7 11 0x2a258c750b12652a261ac60a4e9f09052a14d63ba9c1b61245e0245e26274428baa510a9125a8dc4d4e7f109416c621341555052a60641515a589512a52a9e36233252328ad04a4a0292c2c2ac6ece5045b2c6c9c6e266f)
(br 37
(k 5 8 0x454539861b51624cee3791c21c9e3789721c45a26933b81bd4258a148b53bf43788561a2ea9)
(br 67
(k 6 9 0xa95550552c92d9c8aa12466374f2128d90346d13a791b9aa8644d554b5fb3d0da2950a2146f4595277)
(k 7 11 0x305431163fbf4428fe45c2c3daa427a8e11cde4588b274fe53d4c4b5054e9624154a22e8ad052d7ecf442962549161e48590a8b5288b11701508891fd4e7722e848a52445d539056189d22b098c905255534f1054b6fe4b496bf67a4247e9538c91960e168bab8cd19b0528625ccd9acb496a73190932559afd2a6c629ca926a54c14548a79acb4a4a6aa9c663713))))
(br 139
(k 7 13 0xb125acd1fa54d3596c4c3f69630d0945656898fd96cf5270a74e879449215287eac4489424ea5acd484a1a9681cf4be29e4e52d6317cdf5f27aa584ed2d2d8993d44c53d2cbe49d3d24f4b19a49d3d26b4b819278490994d0452e4e4f4b18a9353e4a4ca44d66cb4ab9639392796c4cfe0c1c9c9d0940e323344d4d596c4c2559a899bd534f)
(k 7 10 0x912549d11c530f6a724242ece4f423a2b212ce95336821554e2149319a899029d1029512a4291c50902a9a79bc4895a5291320e9e212a509ea0aa5929062848189d3cde243012076f29628491829634f0a517e8e37c4d4e7f))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part62 : ClosedState 218 (0x6001008020008000000000000000000, 0x2000000000000000000000021ffe924082000000000000000000000) :=
(br 97
(k 7 14 0x21f0325e1fe7e8790c9fa5eb388f8398c4b43fb267e878815c8ac0f221a1277978851dca99f8305354e46f23e5b3f0ef2f89896cfe0e182c94bc472a6564b0ae51e762a5174feb61853d1dd0325f1345cfe5b16264a1e9783a9032f43c8e8b)
(br 88
(k 7 13 0x25cbd074fc569848b29c978a98788b0be1165f3c8611e4d2ad116850ea34a559229c8ba125b22e84c2c8b40860916854991c54845ab495649276525a87a2e4590f11e3cc5c8b8c91922e87b340d68b9f8a78797dfa27e8394c478bf1729cc617c49cbb2f94c6129cfe5d)
(br 100
(k 7 11 0xfa750a787a0435a1c43d0b305025f11e2f8a79d83097e16458ad45c6122cea21526472028386b8985f21e8710a3aa464a0d65f11385a3e2e244ad8494e631159e92520b2b12b424fa3496c4892abb938572f88ba5e6b439fc4090e4886f204873ea2e1f54ea9)
(k 6 10 0x1bc878dc691f45f21e284c1238a7318cd5492c669278b90f928fa25a87c95172fc2c17c8e8b21e3f89d34885a8441c3d9a29d5293035a25825082f906a10de87ab4c62ec6b3f95287))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part63 : ClosedState 218 (0x406001008020000000000000000000000, 0x2000000000000000000000021ffe924082008000000000000000000) :=
(br 84
(k 6 10 0xcd10ea1142408cd64901529bc43cea1069140942809015290f08f1fe4a42a0d627d13a1b49d40867508478f67d648649f562a71299694a20e4241e022147721e8321d42c3)
(br 133
(k 7 12 0x952842bb279792724e81cbc58d04fa41d1b4592f61913193079cd2c54d4b9392f2833f459033352784895285076191c5c895608bb40d4228493a544264ea52388da4ea11829514260a76ca25689cbc5062695cfc89c9c9fa9693c1e726f2a2186a19a8b130e82283254d51da482c551a4a5aa089511b43a849d9cc96b70f)
(br 140
(k 6 9 0x5351329e618da53cfa4d53a5754b18652ce4ae9f64284cbc528c93544aeba84a94da53c9ccac5da575d3e9470bb4b142beb5492a1241ac4aea9e9ca953a4ae3b27)
(br 154
(k 6 10 0xa7c94a74244299ac924221495275098994f17449672a79bc42a854a4951b6484eb0501619fc87a121ec9d5390129442a858613a66c94348da3d93aa713a5288550b0e7263)
(br 147
(br 132
(k 5 8 0x3fcaca9aa29e9539591c4f6374f1464acf660a0d0f)
(k 7 13 0x509622c53b610a532464d867e4752f9ea8f012769fa8f212ca5da2681a5f511134acff39147a59478783d9029d254a108724d42d5126a3ac49da56a39fcfa0d64fecb6b4acbb28e18d39b5b3cdf411626a891528d52953a13a4a9ecd5324b140ca28b1a0cac4ec84aa2ec8314a6f101529627b3fa9c4a5411133ea4af9a5895494a8a9e36958489f4294dea71225464aa094f4b28e9ccacff4f))
(k 6 9 0x4949ece69f3f24a163498d8a730c4398653d2c8da966fadcbc9291ba386f97c4c4969652e269da4307))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part64 : ClosedState 218 (0x6001008020000000000000000000000, 0x2000000000000000000000421ffe924082008000000000000000000) :=
(br 135
(br 65
(br 88
(k 6 11 0x44ca111e93354ad09e9d2144b52a4295a470a76093a29e77271314b52a1f4a125481a750229d09334c79f45ca4f1721d26fd1259f8c34e83e9865b96843d6c538878ba4c96d1e36a9)
(k 7 12 0x8da769329c9aa8e4b4ad908968faa12749314256a1e271929646d313e8952761245a2e44d4efd1021ec932555e1ed0e4d5218b94ea90d5539034748ebf6b61bc8ca4f091138c9faa79d8fd45b3c4e86b29d3b46d422549d13acf10289a9dfa25b2125a2053b354763251c13d3aa38811a54f4b29e53c6c35a5552c3))
(br 60
(br 49
(k 6 10 0x14110a9d22433982910a52449624576871622942eac4649623b928276969d9bc466968dc9433c262693112174ad3352219caf109ad97d3a7b0d63d976a7)
(br 42
(k 6 9 0x5259a174fab124490a26175620bab148ab4204ee10a8b204de10a8b1628992d0e35466c4cb949a843f5620bab13ea9c678c12059295)
(br 35
(k 7 12 0x4aa044ab0c3052a50b54c914229c4fa892f30d1d98a9450502b1049a84ad6a92d11b15f5b97931a5d34a8a4e52c8bd6e5e96a7698c7447526215162635db2cd54a25a8e92245a9453a92852b5631912529309939862bcc3a185f4ec49abeb70b)
(k 6 11 0x354b111d92a4e5351d98a94c9103a8adf3508b5293a508a54a8c46096214a6acd5436518258935509746194a4651d103250c95694b4914a95189354644896250c94bb0b))))
(br 80
(br 67
(k 6 14 0x1ad0b29e0d53e4c92e95463359251833985885b0e368514a44df285842e2ea58ea446a8d524e3aa90ee0ed0b8dabc21515898937e89292b652b33924aa9d9e168b)
(br 69
(k 6 9 0x4ab246aa4c568da44e3aa50d610a8ac4cba810ba2ee5a4e95a8eac4144811bd8624ca76a92a25442a0562fd037a952a8e95f0b)
(k 7 11 0x12a4b10abb08da950a46c6d2746313a3eaa5026b24e7ea36b121642d0246c5f0a944c94a76a85f0de4646ba59771329d9210b8d94e85216915282f9f54f46ca710284a7562770a54486d3e84e974b1296244a98d977132e4ee12c8bd3c84c4d3b23a58a128bc6d0b338488ce6b27254c6d4e93)))
(k 7 13 0x89a44428fab11494966210e84a4a6342d2242c92a5b1924afd5887eac4849169189a9410e2fac513458b146c7b22c58c2d1ead226489312454a1273ea448b58a9c1718acb4ad2948f0f643962bba992d22d9e52c84aee4e2133b30d2785a542c51e1ed2246c8f8b98610248a1c0f67d48b347e8fab1928489632530e261227d538a721c7d2b43e94e9114e3eac52aa9))))
(br 140
(br 65
(k 7 11 0x48509243031154e697130932c6564aeae1926aa6b6f8491396a424d49ac8422592fda584d6974f81c5c8e8a92549d25a6087f5693a46e9e44cbb4724a8485d1a4b62548da149d47a4d621faa1a9f4b19ebbc4d9327)
(br 100
(br 139
(k 6 10 0x12b26295d3cada9e40d2d49c5f23ebeb12b684a5a93cbc95a1296a4f1324e81a5a116a723d122ef2d2a2ad982fd40e9f4b)
(k 7 14 0x1091632b44c2bd168d8af519092bd9e227392772d27689a4a579871506d528fa4ac251b2d8518f75b0daa4cec539471b12a8094e7f12d51a370b3792d46c96a37010c3809515764a53bf6be5551b14e92cb44b6870b2022a5495764a53bf6972f14a4286f5692a27647589492933b978a929c950fa53ac52faf9133f4a898257d04af95ea4c955d28294d3e9727))
(br 88
(k 5 7 0x8552c3fc9d170fe1fd0a1fc3fc5d1643a9419cfe930b61febf47)
(k 7 13 0x1bc8b15e379f444e4e5f10b4e9273e9134852740daacf0853b8cf45845a16215032f37b0c1f59e29e53e2f3551c819168d917859bdaa8713949d0348449cde876aa4c898c357445926b92a3252baa725a8a94e1e49522d870115e3f8df1325a4e6bb0b06d8ac265e4a481a4ad52971d4264e4d5472972b49c90d7c93abc52d4f2f09acb503a5d3e2ea5))))
(br 100
(br 175
(br 133
(k 6 10 0x1070a192a727d45cc312a28ca52a49322a2864a95b286698d124ac61c1e726f19a5193f49d2a151b3c9c578df2f9285f49e2e2948f2558647)
(k 7 13 0x97aa44e553031494bcaa2827f4be7e2833d4be5a40d2fa8c9c6193b19b2f1864065f2d1873f2bd522032f7e8a3202968fe95292a0a5a4ad5f251621254d3052aa793c54618bea794341c2b9262a44297c7f35d3e96153152aea5912a7bf44989325c9e56127270968f14249a06ad9bd7717017653c9ca9a7cb5250a3adcc62e30d3524f2581861aa49699ab3c9e02454c1050b0e6a92d4492a5a97c05fb1b))
(br 165
(br 133
(k 7 11 0x1fc8f2bc8b12a47b0c97a52254cd14a54942fd92d9445d2f24e97d248ac1c5292250abe4a44ca8c1e5a50d1328689c5d25949744bcaf9288f8b87723d8624f0714a6198cde89143283139fa5e4960f39)
(br 131
(k 6 11 0xaf25b1750c22f2d4569e49672a90fe498fa07b24cdf3f2bccf4be4a2bc4ab3ca9abb2f5392d12d9f9fc8acbe9f27)
(br 137
(k 6 9 0x92cfd171293ea2e3794e23caf4951729cc727282a4941ad9824fcc114e60cd64e1462c54a538df4f14e5da3e2efd11e16d5e23d2d3f4ad18842b0e72a9)
(k 7 10 0x579872f15e9faa4a694129d014fcc197bf4a79494b4af9294f272b6277257ea6a1faadb0c7ed3e5e27e57d9c57a5ea753e4f1b12b7ea4e23e864ad272bca723d12126494ff2725aa928697a6b030a7214be2a51e2832529254cb6da1f48735454b0c214beb141bf69f17))))
(br 65
(k 7 13 0x1fb1526a4b5352a676458a995a8f131fa9ac6d03151a79359f8fd9588daa65b171259d81be772d54c1ca98ad1fab14f6128a8b18b909454f627b0941e764b496d3ca7a5acd8d90926b2d29ea3aa7412ee96c6e2727)
(br 55
(k 7 12 0x95c5c9ec6c8d91345cc735113569256689512aad84a724be06226cd115b291289ab6aa1163fa5429626618fe31a265b0b23633616506262b71510a55e1656c4c808c353e364e4ad89d552d9790b2ed2b4b62efd10ea787d539312164553f8990b83ce65aa921229e362944797616202a52867a11ea90bb3fa859a2a4a521c855193b4ad0b2368585d3ecb52b27)
(k 7 13 0x1150c32bdfa548614d4fd84cbc5d93554c36cec4792abb84c9c93c0c1769dc9d2a929870725a8199e838954964f0b29e4267e1faa74265f1b11b4ae4e42c8b6190b4788f4fd4f2fc5cad8fd95a4e1fb3f1fb2f11e4ac9e1281892aa46694197c9e0e4fd2f8d81fd1649abc5f2568da3e2e10b134551b0b7cec49aab2b898c38aa372f15e47c5c15f2b8a91583a2e4bd358d9fc44cfa255868baa70e5b)))))
(br 88
(k 5 8 0x2752f2544395f2f88b23c2c5dbf40a74f4386710e2f94c4e94a8b29d0211c831f5267f)
(br 82
(k 6 9 0x672449315e97a2c9397644d4b49ca5cbc56fd12a8990e0da24db62a2552144d760b48b94e3d6a86d1d487569fc44cfe1b4791fd260fead175221bd0e63)
(k 7 11 0x93a168724e8390785a3a751134264e29d099a9277c9091f4519bc8b85a048ba368591644c3fa548366885b3489c9cbe1bd173a92f49c8b42d2645c4aa268b1526f20d0ed51394be268da2e6686f1028b0de8785828335899134765f397e8891dc7d1d4668ea37a0c9506f33a1d52c3))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part65 : ClosedState 218 (0x6001080020000000000000000000000, 0x2000000000000000000000021ffe92c080000000000000000000000) :=
(br 135
(br 92
(k 6 8 0x90a6b3b16a37aec5294d2e9358e93b1926a4259a2963a2cf25424ee26abb5251f93c2c22c6aa6a7940922232849e562fd1023a845a043b8755d91643a850a9b)
(br 78
(k 6 12 0x6f2d489a4e5b3fc1c4655e59cb67725e35632a72327e8ee53d6c55519339272d95b23f27206a77e9271138496a81c1cff3b0a77e87741cfe8b1778f98b3b90540d6793c2c2bc6f8388522cee9b)
(k 7 11 0x7e91f3dcecb3a7647e4f0b24ebf8ee12784cee0e7f1774963ea5a4e2849913e4c94eb513ecd3dabc4289957a6ca588cacf4b26e8e1329b8393b52e4e5b0ba42a0e3390653a2c2644498649858bf533131353f6828c89ec9d1990a54f20677ea14af126838d67f12a4cc2c8b41893a16850f630d2549e16af24e8386b3e81f6a30756d0b929fc858fe83a2d422bc7ea2d4ed5)))
(br 90
(br 133
(br 131
(k 6 10 0x19b2d1026494a4e8831bd5e334579f52d25a8f4a420d0252a7547270a4d165a495454b4a29734993d2c94972bb)
(k 7 13 0x9520c41a049d29282949a09298e92923e5a1025c91e52d2e5e4a4519165dcfc20b4537c0e3e8711e4ea5a828b3a66d61065d1ec9929e479fc8092d44d0525a47af9292531327292c1506a32023fc0d022a280c154a25a338fe952648f12aa4ca592252a0d2450693255ac1928f5dd9ca497227549a2d3e9727))
(br 140
(k 6 11 0xa7257472135717284892a053a52889cb5092bd928e8c928294a9a81a48a5ad691a74a590c9cbb0811925da297251482d1d279495a8e86920a812953b03)
(br 63
(k 6 11 0x52a844f92a5095c22e8eab81ee86af83907818851744a88e2f9ec2e96ca1cec4a94da2cae4e811923252a498839eca3408309025b22d4a8f2260f6af83a061753b4ac2e8d2409ee4e9d)
(k 7 13 0x2ba3c478fa6f20e84cec6b07d63d3b40896a0501649eca6a0ab58cd64cac49883be440932a3c84f653482a27532262860a9d1023dae51d95abc57d2313d90a3a64a465b28a8ea529ec1d439d9452e65703226112f92547ca3a99478a15caec4042dc4c324f6afa58b9204409927b12a4791d4e94d4168aa3959091411ee0a84ae57663))))
(br 100
(br 71
(k 6 10 0x15ab133453232859f441e4a808a541c2421e7e3385b10e8324e372970784875214a512d85a54de53a8c2147d589322652abb09ba394e8b)
(br 64
(k 7 13 0x2149324aa108537a54378378caa18486f132a2c050a41c336729290b2726c994a94ea30ba50932439364247d1759aaf0a33386f48d0e53a2c24c892559a3e8a13f443a4e4892620d2550b344959a950a7459f65303)
(k 6 9 0x5050924e7d142488da2c6922170349d2acd21684ac291a3242d19a88a4a6682fd142495220f69120636a849b3e9093f50b2ed034c89b21c7f28d5a2173f2ed07217030f6284de2853253c9d2a57)))
(br 130
(br 129
(k 6 10 0x1625c92a29d3b1f09fc94a71ab0911e564246f5dc9c8f8a59794b11ca2a7e6fb3847081294fa8312a255254e94a6f93c2c529259f891d8c91d3c91a1e8e24a84dcd7b50c4fd4353e4aa2cae4e7f)
(br 147
(br 83
(k 4 5 0x26a7b13b2b1aa1e4b9284f6af)
(br 132
(k 6 9 0x4e91e7c90a282812c5ab130894094a1b47d08144a75432527a142cd2755eb90d28c8a7ae70b3f9532e65683)
(k 7 11 0x10120c854a4d519a42ae49514244881b090b9c90a136d52152a419729d13a528a58c92a17d40a74a50f642a32a15189ad3c9ac2d2b3f8a15d92b0f695abc54d479596c294debb29c9420e3e51e26141a5c4c3da569e29f4b92892a0e1ed5f4b13a509224951f51c2c7f07f28cde494b69b7c94f2725b24a5c65a2bc8f274a59cd4c244814e9634504d92aa157b56567d)))
(k 6 10 0x9092f41e729b14e2332b48d13a39211174342e0e26aa72170751d2c44e9628d0624643a6c1ed36afb387b4ac9b1234da2e8f3f092a6b0989a464d46ac8e8e8f8f928492c860ebb)))
(br 140
(k 7 10 0x45509484538a791929226d5a3d2c918a74266a8fa8c8ea52bb13a5c9aa274a535643270b92569e6190e5386da389d2526a93b674864f030a5b56462527b354ad89850d172181885a8c4386f4e91653a43038f93b141535628ecad034864e83)
(br 145
(k 6 11 0x41c8985ccbe12356073514789a122ee0e9b2526a95e4a44a52189a02d53f87f9d9095ad012e5364d4952e57613b3d0b7672ee0727)
(k 7 12 0x11322a50e0e89a567f22683a6c66a56a1a5ea5c2c8590942d139a843c2e3e474f92432983a8c44e1628c8b1fc959bd5f42501ab91fa3cfc47c52e6b138587ca3a9d12ad5958cd0be238df134d92935420cfa4ac8353a043552a6f2561aaa72662680a13355190953c7ca6a8ea74a790784a272921649626d53fc9c47e1683a26bb)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part66 : ClosedState 218 (0x6001000020000000000000000000000, 0x2000000000000000000000021ffe9ac080000000000000000000000) :=
(br 97
(br 131
(k 7 11 0x878de8b21ea70f6959924860a87abc8788f20a6f11e8125247b241bc8f968d523d934716a95a76a8a871f1930323f0f4ba6c60962b48ee4d952515292e62a2526a90254cb41629796a0a8f4584aa26a4b552927445854a2d062a52e20d1f3f064a665247c555f0b)
(br 135
(br 83
(br 85
(k 6 11 0x19c9d2c64f5312c636a5a268fbf41351f44d0a1b4692251d4149abe444c828ea32449f2814e93d47d2109a47912815285d3f5627f)
(k 7 12 0x50b549d14a6a93b1913aa9081a74f2649fc1063c9029d3f9ac20d3a58c9f33a061033ca74d519cf73b142589132c5fa464fd4e94f2a2a3a5e15c4c4f2c55214a4e92a8f8c33925a324fa4ec64fd1124e9324392aa95789510e8fb2483095274f20c258a949ea54a9649ecff1b))
(br 75
(k 7 11 0x2faac297358ea5b0b08f2ac9a8d597962b985c5c4da1623d6d4953a4ed0b6a8b12a4a492b690ff3d55885952d52c5734708b2ad5231890dbd8b2e536219251848c89d928fd2766a4d63ab985d9c2ad524d8862054711e9b14b2f8de51cb6ab3fc4ca185ccd5474fd43858c951e771f)
(k 7 11 0x2325484192ad553cfe2a47b23d0f4b12a19e261f52d27632106cd2543da1d522a48745cff1b26a668991ed531f08f1aa8b53e2e2a4992549ca8e8fc6c8f43c2c46c4caae925c8ab216672bc559fd0e54d431067f1730b14f859313fc6e2e9f)))
(br 139
(k 7 11 0x2552f11e0be9d3faac3f4274ff4b4655703041956c93fc6c12f0b05a9fe3e8caae06336369f14b859fa44c95226895489f1aa4fbf4a94b913334a5a1c95a168d9321854a5d0fe89648529ec8b46c8488f9694513329a594f8dc2d6a1fa90aa445a5d6313516eb685a1290d2e32af)
(k 7 11 0x10513e83069204895293a58aac13a58aacff0313a9725247ab64fc2a52e8b958f94ac64bf43b90e418cd44cc95052e82cfe1621ca7232829352a4c94649fddd0e1fac94650553a0c46454c14ee3250553d7e36af))))
(br 131
(br 92
(k 5 6 0x9f4dc3c4d94e57a848584aac536970551e5238294ab5)
(br 71
(k 7 11 0x121334b10b124cfe335370f0750eaad4d87f2e8ad4ca5c8593643d0b2a426a0224cda9b4cad41267d4a895489621f44a88f2d858b54d9314e44a96b2d5483ea5496c2c9b0daa96a866c545a8fa2a50b4acfc85c5e52c9)
(k 7 10 0x64a6c45d25918a3495927f1331f12ea714224b0548d4a33592af0954985d2654f524a750e469f0da3e88b24d2a4f92744c49d5e958787d21ca926c3ea64939274487f4a93254a9d922bc49a7ca71621f53e498c924d0e7f27657a4f0b1921d49558a6d2ed5)))
(br 135
(br 92
(k 6 9 0x174488974a8909e56b0502a9e53e5389f10a9312afd4b952d516a174f2474fd53a94174f21fa851752eb1)
(br 141
(k 6 10 0xa52b4630f6494c6c90caab9bc3d9aa77192928c90ff25a78c9284fd2a6b64ac5c9aa323788bad51e9f13534850cd4f67c8a93f5321ec4912d124c7354648ebf54a232a8a62c96a93ea7)
(k 7 12 0x24b213ca9445aa4305210f2909f50e99126950b12664a26452c5d2a29493a64de9f0551b5325486122c36a24a9152134f63686d448fa9908b1fd829564a9c1b5fa2648cd6cbe1a4872bc8c86927f1657c247d1fa8b4a8ad216991324aac64a53a5c4a9322a4916487d264951bc4cad53e1e44c87f2a4fa2452ac92d54e21245ac4991bd2e8f)))
(br 139
(k 7 11 0xa791e918a91aa89284dec91928f89747a6464a32438c629f4b48d5f3546ac4cfe4b5191724b5ab238fa949192a8d9232471b4c831a652e4050b354859aaa51125494a7c8992a5aa870a9265aa47c4ccd64abc48d2a538a7c8e363f458a43195c83fa8650d0ef910e992e44ca328f5a87e8fe950fd8fa322547d12aaf91b547ea325aae52e9f)
(br 143
(k 7 12 0x2949f1dc8748c4f8c14c94a6f24a1be3646d324f972a10894d87b4c91e0fa9b2248f9388f3b9413e52343b246486a98d322e53e971425a82e4896a94a2a7274fc141f541355323551247b241f26352992b5378fd14ab920ad591831a652ea7)
(k 7 10 0x66c247d29c80836b558299252a515228b2130532529bc4a95a20ab94f87ea1682b548f4ca5c53a264a8958d8952264ac6d4a0ba9519a82c6d3e25572a107d84a024050e455099e9010fa50a028cc954382941455232125164aa0cfc6acd4f98999ac9))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part67 : ClosedState 218 (0x6001008002800000000000000000000, 0x2000000000000000000000021ffe924020000000000000000000000) :=
(br 152
(br 88
(k 5 9 0x850851e52e4587f3e522ad23684926969298ca5427d2afd1fe8d)
(br 74
(k 6 9 0x34d09112489422ece30f3f4878778c86f0f281cbc2449a3cc3da6c9091285030ce56c3da61aaa17ea943886d1c5428d)
(br 144
(k 6 13 0x354a11a634d3549df2272696aa7469887cd5277c8696aab43fe5a8c9a6499161947b22d3a509192850a215122b41953a44982569fcf2a51fe26aff568311e489528d515471215428d)
(k 7 13 0x182850ee369262326942a941b50aa11f252a741b54a4d4d3466a62964e910529fead488d50da85508e28d1223050a2447c9a53a06f42a84911a54a214188ca2a9aa42a847f9c51b3d0551fcff5693a08ec0d0949e5e206aecf52787b4c2b49e2f912289fd4a1a6329b446d0f9a8da1fd2e45ab5922b421f1d5293ad325e4f64e7f7c836bfca525a2965e7cab51a79))))
(br 80
(br 82
(k 7 11 0x4297422c6b229b44090a458730a6671ae1e49c3c902449170f2fb4c368f21e516475131e47fa1e19cde6d429121b48b1e52a30d1d40bf48788b1b42ea14ee2f8288ba6d2442ea14d68d0ce428da0da6aa3436a14d62346d828f27f)
(k 7 12 0x3548d1194288c97435a430f0fe8cc149391949e5e46527878ff130e6aebf5aa17592c10d65889121519252d3162fd24e699b52a1dc1ad133699c3b90635a1489913458fe5f0933fcd689a451b150d342840b4cda34c7f4e90544c1c4d65897d1af9))
(br 53
(br 170
(k 7 11 0x3692e25d62850733c90a4fab460a123c90a3687b1b485238851e5a64844749a9406f3f8e27fa5cd20d2829c5022049390ac1183651194088136ce4428f240b4d4a9d0e23fc791c55a17d622b442a054a8d)
(br 188
(k 7 11 0x102a525429522ad21442bf42748ca15828a954428c1214792324092d7ca454a414d53044e642a51059c98281226f94e89d21458a44589924854a79569fc8a91595891304f9456a61e44ea04919e852a0a8e89d215f34f09f2f9389d2561ed30a2294f24549ea267fa94f94883390aa54082fa5c42be5628d)
(k 7 14 0x13515a4a838be4a54e9bca09a646c52b4e2a7ed7c8c8952048d82a7c99a367e9862353f372327e9a64151d4651544cc3468537271b9390345434d4a2462b2744c3053ac337882a83271f8f93f5152353f2f042b0448993152a93d135a7d7c7c8a2305aa5890249c9ce22049514a9306f529f291699352049325ea514ac346c3c588ee4d53d3889d255fa242a54551a4d51d2a34d5ac60d064eff)))
(k 6 12 0x289021b4d285065408da428f61fd2f3fd164988510b2144a94409128d24e46ab4465273f50a3fc855687f97d1ab1))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part68 : ClosedState 218 (0x6001008200800000000000000000000, 0x2000000000000000000000021ffe924022000000000000000000000) :=
(br 79
(k 7 11 0xa51524590b2108d529e443e6a7e8fe1fe427c86d4d4f91371848b214bb2146a84529ab1910f4685d0671fd4a8d50a5490a668d8ff2a61e22c7f19c850fa1b54223696c25333390a8d9b83f92149d1aa53fe0f05)
(br 82
(br 135
(k 6 10 0x91214c31ec50a552111d42c4c45912486321ec2e95a912264e63226909214c66a18c309ec1e5fe1e69e6faf86f1ac309ed868d03091a959891325542fd)
(k 7 11 0x55446a85030a11424bc66262866f171428ca0a9bc9c9ba4f0708d90a0a424950d584c85059392146d4b1bcb1a3637cde2e4ed27284235433722e93b2493c160f5f2be4c62e8a9fa14295485174ee3248490ccc3ec6e0a4ec90ccc5765b27839050fa56a3a96c64359211acde8d13550bf626ff08924448a54fe7e89514437a451a3f4ff0413e6264a9fc21479368897e86b1e4fe469bd434f))
(br 100
(k 7 10 0x1b47d06d488913eaa42ea845490f464368ba49cfa714048787d93c1cf69521e8a8fa3e46d4d5224551723735348691f4514e29121e83d2cf249c83bfc7ca0e8f5186b20e4b9126920e7d0ee3ea852a1b43894244a0e45d2eff0e241cfa50c3c3ea3e268d)
(k 6 10 0x28d123fe0e1acda8d071484a146ae43e5424492122b1341d370f70f4151aa907750a5425b215492a28c951b4898c848a360a43cff1f49120e3e9ed2ed5))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part69 : ClosedState 218 (0x6001008000800002000000000000000, 0x2000000000000000000000021ffe924222000000000000000000000) :=
(br 131
(br 135
(k 6 10 0x11f2f2430327a8292a5ee5e90ac6486975f15e298ad2c4a52765e4a87d4c5924b53d0ad215637914958d56772709f3588d47890c148f378af23d2623d92a9)
(k 7 11 0x56ac4408fa4ad3b61a345284bd25528e68f3fd63270d63e91ea91125684a9f5525252b17c46aa62a574954ac3c8f9204a95893b2829dcac794252a8f1624a9f64ec91522a64a2a52b908a911f259995150492d4c596aa92c8492aab3b15f54e4a9dcae4f05))
(br 149
(br 130
(k 7 11 0x2fa76ff10a4a9013fd4a4714d5893a2c54a7d25e8f0b910ab17f90325c7da389cc854a8d092cbcd64bd1f3529a4a5fea91627f84692a4293a5f1724ec959e2bd395069a485015293b17ca512e2f91d8327)
(br 100
(k 6 10 0x40d152a252e52304af8aa062aea8c66123f53d2bea5d448b8dcbc679629e85691aa32c49598854ac495478a9254fb2711a4592a978b1254fa40d2d358a92c5310f2891529522e36ff)
(k 7 12 0x7d24ed51464aaa49d24247ae4909212547940a9452a5e1f68e4c5feb10d64d4fe295174783ed1d9e203574d449ca65e1b458a42979274bcd62a4fb512433b22dfe970790a947ac68e9a8a3484b12433b7fa0c589211fe836a8ff8ea6a13b4954a23d632733c54962529169dbfd2f2d)))
(br 173
(br 139
(k 6 7 0xc7a9e2c4a91528d3e8b114f58d44a998c3c9792e184975288d11ab1294fa484b112f2f24297c3e6319)
(br 135
(k 7 11 0x2045692ad510a214f23fd2eb102c52123d55313ca944991214b3b4ab2426279529aa255624ec9322592fd192909154b4fd5892e4bd390b1afccece242a09e4b1aa879254215f24aac662184c91ad051e4950814292eb1bca341f555828851f48d5892aa9)
(k 7 11 0x59d63485151512a63a64ccc243194160747242589062249ea55922148d274a911a94a7a9aa665f82c6c7f88acb47d2a4de546962bafd1fb1b4247e91ab388daa95d98c548da2b4b649415745454948632ff23296c542947d8c87d96c252e27d1b5cc969526f24b4b2767fa5c4ee322a28d276428dd5446894aa4de234a94b9f60b2f)))
(br 130
(k 7 11 0x1725894d2c5528523293a945895252a3493a1e2e4a90b11851aa521ec1152f98d8a927c8ea32aa9fc526a25494d8cbfc40d1a54c3e766b19e2334d3e454a3b0f9d854a54f906146a96368f09d534a58c94d3e430a951a2c50113e5899246be5527d)
(br 135
(k 6 10 0x1029d3244ee068d206608c11595299331a59e452873479160d652a04f91c4f21e4a9215060c4812a454c6498a770346ac48c95219ca9358c9262a53c8792a47d4c43c9ad1a95)
(k 7 12 0x4994a4e5fe81ced1b0ff51a5e22a98cbe766f20640d177f9319ad2c408cf5193b1318dbfd628311957cfd0fdafdee2a3f515a592f818a93f4a5a5a52e5f197f8812c48922c2cf198aa9681a54a915f3e62a54a06454a93f503544a8952f93793140e972f8d8f90f997dcc544f997d7c832368ad2e4ec9))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part70 : ClosedState 218 (0x6001008000800200000000000000000, 0x2000000000000000000000021ffe924222000002000000000000000) :=
(br 105
(k 7 11 0x10523a475fa484970c14f9ce1337149a5a76096a53249f9584c6564b276959cc1ce569784890cae0a0973b52c52d555291a8e8ad64cae2b2f12a255214be7624c82a7e9f0f1aa2434b19f332670f0e61cef72f0fe474be39cad4a0fe87a5e33d2f95a951a12c734bd4f43d2707)
(br 126
(k 7 15 0x97d2ccf45caea5a4562e294b114a58bfc12d2b529632fa5a848aa2e2368b8c1899298abfd2f33e96c915e324b17f8ff4f99e831024993e4c5621629f419392153146858a942f8e6c1648c967cdc8b92b4ec319cc17959ea2aea93194b6f625ab13251f139799e2251d45c64b0e9da5ea3c4dfe9718214b4b3c92a2635d5882854a64917589044fa3e6e142a512ec1162a0a3a97c56270f)
(br 154
(k 7 14 0xc2399741ccbaa52543993e43d4b22639cdcc6297393f92a6d089c754a4fa149d12a42831a955a7913a0e7214153e830cf43c609139c904795292a0f26156b2450a62568ff1fe90a3acf3e51343e72284f94c4cf42a3445d0f2272f3fd4a49856c3ccf4bc9799313318e24bc6b4c51a97)
(br 140
(br 155
(k 6 10 0x11744c8ea9b0f4ed1b0c14269e39a272b07118d623241cd3b31a5d4a2953e67a3c31890ced1b978938791b4ec428e6792353e4ed9f672964ce3731)
(k 7 12 0x139454a491b575ff4b14946dfe83106a5c5c3055d277155891d50517a5c3c4555e9da961cd2e11a8325e8e12f098b8d5204b12945299e790335292167a3452a36c91124e59e83112977fcac3262a8b84b592c119315a58ff4192b51c9695d8acbc44bfd2e14b8ea5a9da8f69192a0c561f13))
(k 4 6 0x82a1e852e6971375293e469927f)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part71 : ClosedState 218 (0x200006001008000800000000000000000000, 0x2000000000000000000000021ffe924222000202000000000000000) :=
(br 53
(br 105
(k 7 11 0xa195cbc454f9102a89f24f9783c90ac1182f923d26544f91f24b37d3c54cf92584ace52d4c4de54e7b0f29e474f98797ca5a0a9b8f92969ea0aa514aaf92c7cabe93a78b9b26a53264b2927ca4e5f27)
(k 7 11 0x6711a305924f105609926f24e296be37a3c57c6d82937bba7c52982369154e5272a490a568d9688eb060aff08d428da5e54f0db391353ca15827c84286946be5530f1925887f8952fb262a2c425502c9608b108f56b244dd42588ad64cbdf2a329e60a2e9394f11ac92c4fe046d3e2ec94793d183054f864c55fe242408855893ec1058d3d13549139abe61e83))
(br 81
(k 6 11 0x64a0cd31353fd1a64962234a495a4ab24b18a97c2b48d54a4e30cb1afa5e2bc9b992324df2fada26f90fa186509f4de41b04478ff1928f20d1a1f260cdc83588af3fc571dd263b)
(br 73
(k 7 14 0x85234a5071324835886d2bd2b3105d6a86d529624aa8441895648f930485588c1294b12555e7d0f22bc7914a46992952327e91ab198891174529277c8f925592c111a42ac4fa1f50511d4849f529627c92a790d3528d37c9b4a9508a90c6b10da298c6af478ec9588e4ec2c6628b8d32a5f34f0c13e4fa2a54313878c17f931578f92951e4b)
(br 65
(k 7 12 0x9d2a4892847c90f278348a97cc3cff898a106d21542c182b0c455861f53122ac327a344795e455fe11e91284c182b247913b45c9dab70f3fe421f49d28527142c182a7c4c498bfe3221542234a112249d13319868f24e12d1aaf08554c3c93a7df21fd3127d82b1)
(k 7 12 0x1521b44f255024150a6f1927f192408fe1fd1a22a8d2247f8998c378ee4783ca34c92c50508d9793f371530f13a1b47d469628f318ec304814a87113d1a12a82aa5192350a0da9520a8508d42953373b8950b198a344ab24fe274649fc1d94237a14215426488558cc442be437c551e4b14251c3ccdd1e2626f1592b2844ac3d37258c343c87846a74a91fd3e9789f3ccdcc6d3)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part72 : ClosedState 218 (0x6001008000800000000000000000000, 0x2000000000000000000200021ffe924222000202000000000000000) :=
(br 149
(br 37
(br 105
(k 7 12 0x30420542a54c53751c52993152b22948d9e856b3e421f48d14a46a846a94a4991b3197c2433d026a927649fb010a325592528a15dcc93f86ac9541263291271d678a15792152c7d50426ea8c252152a52a12f6a0a973114b90d565f0724e214932964a3e9274eeab05)
(br 73
(k 6 9 0x182d529414a8f33e6e2947d23b2441e6e23a342327d2e485678cf4b5fe2346d57a0c60a1211a3ecb4c17f99e97)
(br 65
(k 6 9 0xa120e60c1469152508a93e95ac9142186a9304fa3043eb3d3a811527e871569073fccf304fa4283f9f48550ac43fcc98391920e8bb262a8d)
(br 81
(k 6 10 0x1f4852a46910709d8ca4ecf508471aaa94ba04204854bac423c814a95ac91fe1172fb262a2c43593937b260e122409632d4252e8d)
(k 7 13 0x9d478611a452974fa4a895589fc204cf9689560962472a42a4b192c14528fd2a4fa4790945484c952ac911e608c98a8338ba811f48e41c429bcb13888f4546a9926f0af4a99296a944bac5fa2144ba0552a12962bd09588ff908b1326622144785d3ea5c58cc464c1ea220485296219ac770433586d4a9bd428d)))))
(br 29
(br 105
(br 131
(k 6 9 0xd520a949a4bfa4e49cc3af8af978d2c92344792f3987349cd6a525e4784758292d7e4e26247cbd5e93)
(k 7 12 0x9caa2a5324b7a0aa5c0c509121ac9367982576630914a468c381a0b2106b2544ab0467a7b314854a468891fc8d64c542132f8c92f8a880b564233e0b471864f9aa40d0190867a4c6199ea526a9f8c9018ecdc6aa3a828d54766a2ba9ecd490c0c60a4305528c14c4a34f4a6a771945452c159252d214168f27))
(br 130
(k 6 10 0x142589f4952752712740d063fd35519268d08546858a428d61a94908b124c9f4ed522be4f071424f8a51b452c749d8c8fec1)
(k 7 11 0x1fb172128aa34a51fa8aac47e94a818fd8b88d84cdc4f87d2a5260e6470731e52a90b0d4a23c853fca324d624cc7fa8c9d909938b17f95e93468a319e3fdab2119e49856c0dfeb141c643f51e1e51a1e43f9fa54857b3d1ab1418ad25441a35461f43e95458bf48d2a41cd6251abd26c9)))
(br 105
(k 6 9 0x53d5f212cf14a4e4afa3c52b3d8639c1c40d9e3987d5bc83a2a84d648ca3b3527a4551e46b25872f22a4266a22a9ab3d023048f0d28e972cf4994b23b3d4848ea4a90c154b27)
(br 100
(k 6 9 0x254ad1522a4d22a8792fa343787d2359e8303f947192a52a2950705d96c551a1b4fd0f28d1fd1ec325e8a9523054b898e693)
(br 130
(k 6 10 0xf24ea5b214245354a9789ca844a927674ec4ec85ff192de9ba6633c97b06124de5b352669693a24d2ea90ff5893e27650b05262354b27)
(k 7 10 0x33c939527eb544259e8d24e4b99eb10de46986a51272a4fd6a836d2c36aa51546893c1ccf24f155888d1fd4a2c4a51fe93162cf4bcb44bd821bd2e6789712e37a3445e6681b0d4a4250345d2f9a89f24c812c4b987937a94678a533d0361881a4e9cb3d468d152468c149a5c24d2e0e26aac4ad67a0dff19))))))
(br 53
(br 157
(br 147
(k 6 11 0xb17c982529275f1bc82905305069f0a146612cf0de67a96c9ad6aac3ca58d53e65a5ccb1cf54b8784f94b5d1fe52d4e0b07)
(br 131
(k 6 7 0x25ca4ce54b0c38ec0c4e63a425498ad7c469154fa067f0f99694b40e3a8992d8a8a5c751520a5892a46cb61ea9)
(br 155
(k 6 9 0xf94b4a896f8cc24fd26a3f5354661225ec133e5a232cf90c4c2a498cd6422974f59e33030c1619522d6f93053e4759e978a4a831d2ba54cb6aa296baa9a97d449a9218cd96630f)
(br 135
(k 7 10 0x4f51acf11a2a48d258c6b111a54a7caf92f25b218c8aea93317e8369552d54a4c82962a594b7e9521f2a9968a926260bf62a5c5535249ad2e334f08d90a5e22b2f53c58a0c865e54fa5867ac467a4ce713)
(k 7 11 0x4b5093f464c547cccc466c773049a96321fb1564842a960a6f04f1bc7f84a0a9725a84a3a1831d829155255752e334f146378c924d2f132ce7ea5e40d4ba7a5a464c14b62a4164225a64a0c46a5c73115bca9eb3d2e26ff)))))
(br 173
(br 105
(k 6 12 0x11d0ad1cd9f2129f030df331265291a4e50967892a327ea12cf1f2929be9e23a2548d90a4b0508d90c1d090fe4090a46c558614a48502cf06e5c8b927a4ce72f19e2f89ba4ce62bea99be9f0f)
(br 135
(k 6 12 0x6092eb129a1163a31a94d5226c90a55c8c125d62fd2f222f4fafa342e51a11a6d2a88d96aa4464fd2a4de8b9fe898e645c4b44c733fd62235376787922aff1cd3e83)
(br 155
(k 7 11 0xa599e60b0c52e9e92cb4fd119b193ea789713c7f27ce661c244751a574a7d4d1d0e72154c1ca7abe0e6b1cb5337c87325e127e890aa5353f71653d3398c5c2a48d11a92c15194f9352a4fd1fa64a6a4d6631714a52cb198c669f03)
(k 7 12 0x53c4e91a2a63a64bfc2a47fa79217fc4c898e6618325874b4cebe2be4b25a8aa0f4b1868324c8c8a364926529be9e4cd3124298c65fe2a437907194fc5c4b515519867faae4646db18cf0cf499ccc30c31fccebe26aa13fc9a94a60c16960c182bfd13192a314a18485509070fec18287f2a48aa3592c33784f1bc1f626305fa2947d1b48d84913278de7fa4d2f2f))))
(br 131
(k 7 11 0x96ac498a3a45e5a2b642455211512865a90c5ca7c3ebe8d16b25aff5890f0f32106d82a1e50b05261f46d1e48d52c9c28d9258850c5d1a49a7239846b24732a93aa924267890b55052a5264692d25b2513197c5498a932719e4e4569ce5f215292f15397c5592d3)
(br 137
(k 6 9 0x3249d15a0f2c39693aa5135879359388d9088cc85273c8b12b4a1143372521cea69ac9e5acf1fa3f87ec7467cd69e465213f44bcd5fe274ad474fd26aa0c661e5046acd64ec124e14fa0c9e5b15)
(k 7 12 0x4544d450c758267a6234e06192468da8eb4c69d762b2f14a8ca0a8ac9c2f8c32349d5289ac642966b276091d8ac3c4e89396a2b1723a90892b3d35939192332f7e860c848ead692935a7c9e0a13197c860630c23ac1939064c4c1619bc3c9824648d61b3c276bb2f8792d27439a5e2f37)))))
(k 7 13 0x304cf0812152eb11022052a56b2437884cdc64a6f137c893b260e49d073fc6f2f8811bc7d4ba343e4c13992a3694a1830f3fccf3e8fd1b4399827d648f941c52a14711f46d46881234851f52e9311324248502c1879fe2059e23460c143799e7fc4d9220f272a42e87f2a45133cfa244715689146cb4465223f527518fe464fd6a8911c55a1fd1b0909187a62c158a0c45485678de3fa1e49c41c3e6ed3)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part73 : ClosedState 218 (0x6001008100000000000000000000000, 0x2000000000000000000000021ffe924020800000000000000000000) :=
(br 131
(br 130
(k 7 12 0x30cb12dc9f13a5496e4ce16931a68b1265d90b459dc1ecbb2353e30d2e2950b4597c4f89d5b893cac9599e7b4ecbb13b0b92895c9c3db4cbb24a4e91b0b999331ed3b2ed0b618d342d168f0c3908bb54925297215b84ac948e99a46aee4e49494a829ccce16a1)
(k 7 11 0x3349793a7522e61916255295361290a344856e235764592749616b116e49c45ce6164850946a945b9525c4c193c742429d61902116cf13ac38e895c2450c5428683210a1619171d4683d91649d0ca111a42c8b50a3d4ad311e508b758858c5458c969a1ecb712f49e2a18645ac4a190a36824953b24a619ecbb16e69a2e3b0f))
(br 137
(br 130
(k 6 10 0x35916b7186a924a9fc9c4e9270909d93893b349d9298624c5da169aa845095e8d27612cf08f61a4a234a987a4e52612a512a5288b30c834ea3ac1)
(br 135
(k 7 11 0x152c330424d9a57b3c92916678b72a49d61c7449a12459861873f21261b3e6a24c8b19e8a93a5492ec38ea34ac84093a5691a8b30e3a4244bb0d9e234ad5651d8aac43c91d50844c76325b91a2852f2c51d9292f236122dd8622d1ea5)
(k 7 10 0x4251d0c322d09478fd42e5ea50fd8e8b7469624d49aa167ec754b3f30450d864a53584b3c4091730c9728315056cd61261b3d1a4bcff2122549d61b3c46883116b73fd5b15588ff2723799e7f9ac45516909628d1fa4bcff8ea844591d508c346a3d4b19)))
(br 149
(br 130
(br 71
(k 6 11 0x4648d2dc37a129312681a42d310a66a2c859a634eb29ab0c8488323a34a4d3b2713a49d9a548c3469ec1c5862756e5891a9708b5b89d5492169850a42c34251aa5)
(k 7 11 0x22c931a654a5c5192e182389629d1628d498c354d544988d1cd162dd823d93f4bcff4b897679ac10a8d1bd1611a6f4989d608a94b88d52a846099e1e5fe0aa42952cd0a9289629d10a3da36aa49d19067379864590a8d2dc4ea5c30d2a4eb054283))
(br 105
(k 6 10 0x4541ad1e4595251823d46c34aa0451a4220690a5e75678a3275871d1151cc9d20c976191615acf456128d212a8881a3285a125d11a849093a90245a554242642a5)
(k 7 10 0xa311a1ad6e40e16c314a8b0de5188d42cb1459034248ec2d8642d9e772122c49312a9f4b98267a0c3796e33cff458cf3fd2e13ab111633d268d08d4588d49a95424545ba941628b5ba5c90838a4cde14d33cdd2f45d868d478fd1428d1e45ba8d2122a11e57bf68e33d6e22ccf7fac50719)))
(br 71
(br 161
(k 7 13 0x1411fb1724a4753f99c2d0327e52c2420c5d13ab724d6206b1edfa95408bb1764251585b0d1a29685b0c7b1428b52c6450a3242e7e2dc5bd35158e84d50b2ee7e8a92e3db0d1a2b4832343891a5b92546445aded2971254851d42c8d3dcfc57986458cd508814b91b155887b18645a8410a399ac7b61a354b0f0a54ccc3a587b33cc39d90943d16d3)
(k 7 13 0x33502a110f61b4c84a34349021446912a816191a10a5d2343125445a0461a2e45d944a91a7358a5c1bc819764eb0d1a891629988cc26764145691b095d87ed2e5e49c82c242548b34ca73385b3c5092e11b1b42e668b93b46c4693b0b6188b234722788ec94c34242844ab0e660daa1928a384c2c36aa2908859b6125b09585a2da6a5))
(k 7 9 0x23638a7cb70c32c61e4fa5c6190a4e89d474eac10c3a59169d85b4ee4ecf109ada069495b4ce3a20660c254b939334244e91a82b0cb18dd545890f9993f27e9f8b89dcd4b716eb1848274b7a5c3d8643cc3212609219393530e1f3b1874b2d84692a58c3d1743)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part74 : ClosedState 218 (0x6001008004000000000000000000000, 0x2000000000000000000000021ffe924120800000000000000000000) :=
(br 137
(br 85
(br 53
(k 6 10 0x1dd272dc93cbc49c7fa78a991aa8cd541878aeaef3753c3fa865f0928653cfe979ff17122254918a87f528a525cba274971c4509fd126f)
(k 7 12 0x8b29e5061f091274568245d9c8488d1fc6a0f23f8d48d45d0c454ae2248b5d9351163549c8d87845aedfe3fa843fa1637a122168b216d5b383e6821fe4f2f09ad1d5b849170f3fe8649c2b9bc529f29a86da38f9454af0f1153e4a585cbc668a5459fc3fbfd427721215c7f458453548d0de3e61e57116379fd4283))
(br 65
(br 100
(k 6 11 0x12f09109358ff2bd1743236519163067e41cf94fcde10d5e45ca97f92511949e822366a7cc259ea10da7c8f9548f91cd2e7d063b789724ef90bb3fa38378fb3b4ad9e8f)
(k 7 13 0x12d12d46c3d191196a90f7c9094b435c3cea2927c9f44d51e3e5430946b3c47a8e67890d1c733f88f1fccf07f2ea5e5a3049723c9587da5b3e3249d2512e479761e19e4bc644fd17437fac42848f969098c894a5c948611cd1a25a5f214971cd62a127e1d8974fe8e67a3e5656ca5cfc468f94b9f4610fe7ca1e5510c839f267a7e87c24d63e487c948ca1f098d87d25c465627ca3d16b7))
(br 81
(k 7 10 0x37a94a0a12cf14a9a91d4d5417fa2e5f0b152a2a8f1f221c8f2b68c9bd9e33d1919e83cdcff58a842351e23c7ed65173fd621228f1f484a2f1952a5c1d916426aa25c8710a6f22d4224a84c2c97a6e8b3b92d0df2525b171154692b0914a45d250af4f3fcbe8b35846a929a9526119e17473859bc45d3731a2d1ec9)
(br 93
(k 7 11 0x7114a8a9414259e4248b8783e535849170f3b867a1e7d212879846f47a34528ea0fa6b4683ea34de19e7523445e3a83ac51e42c771bc379fc8ca6e878aeb123516a108b9a56e7c81ac5f3aadcff589173fd1a5285887523a8f5b8e21dc8f46cb4ad8e246c3cba184cf3e45b8de3087d848ff8ba351297)
(br 70
(k 6 10 0x1f491294484fd19287c554a6114a851fe879cc50696878ff4dd0f398a5429dc8c99287895484fd41d15309454290f3997c399fe3787d1ac6f3b8be97)
(k 7 11 0xb17ea9410c428c26b23afd1158cc2c94a428ca2a7f5291d43c858fea53e4456170758a842150e1b436c54f93786b42c8a90f3fcd66352838a166b4a90b12c6f10a42cf9a090f8a98c43e2a7cadd1ec90ea0be6f3883aa3cc61ad0e11e3598c308ee715882990b478d6635286b0b13267e87a3d6e97))))))
(br 131
(br 100
(br 81
(k 6 11 0x127404c128456da693d048aa5a8088f1ae670b18280a82506526113349c952a60238883509492a4c32514294a2a9895217caf23e17172569692f4ada64ee4f09)
(k 7 12 0x47c948aa4a42c5b0c2379ad1f2f06f3592b16c6b47a543feb61be161744f0c27f43cff3581c8731ada6469526f14194a129292580984588be92a027d47897879858fe8f579ec4c49728484c5450c959a3e4425173f9fe9707d3f9f28f5891723d2a83))
(br 105
(k 7 11 0x283211294a95b90d6490a4eff0fa509224a9091f49986b3a9bd1e25a909d546cf1aa3888323ca5a429722ed647499c848b7fa349092a4b92111a954592b1ec8b26692c2d4642439a4f2f1bcff29e3fa2c3065a22d092352d48a8cd6244a10c248a8c2d8d63d91622cff2111a9547a943e86b4b93a50a4a84916b7)
(br 135
(k 6 10 0x4552117727083589414a839aee4245a344f8d515b4cdaaa90e28d3d9166f17625f4925f312552146a946695b35a7624e975d916b7)
(k 7 10 0x1bcff1168d08d458fa25f271165f3787b22dfe9f1432288d458967fac417c45a7c4598e1607984916b12451a0fabb3fa94848fa212b1418b123516b7162294b12348f5d8a50529fe4ab1235161468d27ea19fe95adc5b8633f921848b71ce2eb116246a2d0628cbb21642cbab123446a4e2350b45a7c28d9e19a834f9bc8588bac5215da945da562067d1cc4b91ebb58ade6ea1))))
(br 71
(br 149
(br 105
(k 7 13 0x109454b72948aa34431fca0a6e4c51597c2c33c8d27d2a33e428311a528fa2964a3789f2dc5652984a964223437b24908fea54a96c4ce12418ee106691dcb60b6a53e880c2ccf37a8c6781fa42614cc97c254a1851a5b84aa9690c9d2f379ac2545f3791d25f0942d4a5b8294e72f4cd3e8b)
(k 7 12 0x51a42a5152d52342dd16b113e6a91a485620de8d2b2b1518858feb145a84458fe468b15092112141a3490a944b91633c7b23506b1a3867d2d2f9a90922ca0c856f191469799e22c7b3f87b5496e22ca546d1924b3f12f80963157e83f9d41d6829a9a43f9ec3f89ac04f646cbc7e897cd51aa32c41ecfe4688ca2d629584858c9d3f1419fcbc9b8959f8739795e8b13f2bcc2174549ccde0bf3745a8e16c9))
(br 161
(br 69
(k 6 12 0x9734c3995e6692a3184fe16879e4cd254f6c90fe25cea17c73318970fe2f92ac93dac43d85f5892a18d4218c7b4b84ac3c7b69a94334da464f2419a69f08aac5922c61e25e16b7)
(k 7 12 0x7916ed316e530c64396c978c9678fa40415f1564c9e6681935294c90c26b879352947f8b9ec81a428a81132169d1c7f21e939ac43e8e7b848b7324d321ea7a4a464c9679ecfb3b0b1354c22c4a54b87d0be612551a0e657ccc98a674724a4ac3c84cfd930b12a4396233cb14b82eac5421847d4686d0d6692c47505f3aa841ccc23ea356ebb))
(br 105
(k 6 9 0x13309f3c85294d2a51c2c6a91a5b83f8db09146909f4535296c8d927858ea5b8a5999271cd1b849ac4250f42d4a5b93e8b)
(k 7 10 0x3c891379ac84a073b1922a51999c6c468a511aa1324c21225d27cdf0b02eac458add2e33c2e872b1508679846f19e7d46aec588b1214cd648a55091912eb12dc858b12545f87a66c9a0839a85228b21e3c848be4cf3788d21cb733cb614290c242dd2e7cc0ca3c3e761cc9716f0f4589f2347cac427b263683))))
(br 65
(br 155
(br 135
(k 6 10 0x30a7c4fcd46f08639a9669adc4396e4d5472dc5b9f6762de965b26a21d6f1b1622c53e2456e8b1621cc2e9e521334b1508489bcd6ab)
(br 103
(k 5 6 0x4ac8cbf4649429093546450c84505929ac9e5709)
(br 79
(k 6 11 0x50a032734c46da7590a18ba3624eab13184ced1b22c9fc5e42185312850346d9b350cd3f9fa3887d8c8cd509bc9fa627c845cd645a5cf95899ab7)
(k 7 10 0x1f2b10fa87081cc6324248b46aac48adc2570945d6245884a5cf92627cc8484b356e2849145c8b559fc335215092719b093f455c0c6496e49d575f988c9609593341ad6e335575f7c9bc8da2e5888b4690e2148ba5c8d90d6e42484c6d172368bd3ca5a37273f88da2ec92dc8749cdf3f))))
(br 139
(k 6 10 0xff11a379fe57b244551a7e931304973f93e17c93916975b92725dfeb11622c65aa0d645596e3f4de5dede3044a593152de9e2c4c90a1adbf4a1ca54f7f95f4b)
(k 7 11 0x12309335212128aabc9da5c8e867957470fe4f9094b99eb758867a628d9098ab348ad2d93272b26796e485aa29ea3c6d9222ac97e94748559234d50fe38871589425191a49c6f4ab26133f16255a424b49acce3648433d4658a427d296a0a42aeade4ba2e32ff)))
(k 7 13 0x2bc64d2c294c9a5cbc46992ff1fe7ea1646879255925b9bc3790b9786f2de7f3714a4690b1be5e7fa5c4589521497378ff25d620defd42d4aa32125791942cff4585d10a8b468a92344f232cf49c8ea32ff4b9ec5195e0e69722d1a6788d22d6ed311a5b8ae22cfe16ea512a5f1461c52b4f3791507fa7889234e618250c654b090ae858fe8b22a389be5e4cc3f91b99a2dfeab)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part75 : ClosedState 218 (0x806001008000000000000000000000000, 0x2000000000000000000000021ffe924124800000000000000000000) :=
(br 93
(br 70
(k 5 10 0xff16e0e67d19d2a3e4e29f22c9ba265b90a7f0fa43d1612b0922cfe772823f8e2216a1b0d2a8f)
(br 102
(k 4 5 0xba5924eff4847fa0a9f)
(k 7 13 0x19ca32a49cc8413e3fcb643290188da975b8b724293bfd3e33cff27c7f1b44f8ff2149c143f926c91161fc7122e42b110b589272e9137f91d164a93e56e64a1440e4a848b127c6d226425179bd0c82a14fe33c4960a9f0f992a2e7f8588920a7f1dc45cfe449232d4256ea5192588c93f94a5055d4845064b2d25b39938c324c93a7c98a9433b244558622a96b0e862832d89cfc27d1f178595295)))
(br 69
(k 7 10 0x13744c9da561027fac59a7f1265289ca96024855d8984991a95878b19bd0c47a5e2fe67a95824ad430a589d2d5e45c98cac4bd05624b52f25e4b52ab1304af9988d27246a94b18ac2c4bc47a544f63a85a5e9090b4ab054ad3)
(br 133
(br 97
(k 7 11 0x12aa91cccf0cd4692a5f12a3993f1bcd33babc4a8e65499a9f2d2255464bcee9712a518a30f23196e4b4b84acdc9bced434bce68f14d4152d4aa5e12d4793f378b92f92ccca6a3a4fcb14966245e5227f132548530460d75256492525456d314a92d476273f5768227e9511e92cbda715)
(k 6 11 0x8f11aaf304a5a661f582cf08d308fab122a0df13968af4a64a17d132be2eb716e58897d449d2ba95cb4a5ce5159288f0a589a5ca91cd158b839aa44793eb199a4c578a5abd2f928a92be66d3))
(br 157
(k 7 13 0x192a311d87a2a93a1292840c748d125a5a4e264ad5d2ba60c3d274960a29eae9027d115ada072542546b712a254c23e8961f5095b88d254848f23fa943f8d67d4987d0fa8319c41bfc30a3c2deb65f51ac428d6e4f91592a66a922aa893e17d46a18a35489693e609073f43d6e28c519ac9fab68333cb6c3)
(br 53
(br 165
(k 7 13 0xc92945455d8e91d44df227e37831a7f21454bf5b29e7fa1e28c85678fe37c4e824151d3e47f1f269a14a507f7ca764a4748d146f927e9694a8ea827fc844965b158badc3699a3e91a24daa414c93e48d11a735baa45b879275261fe67adc97c9d46b1)
(br 149
(k 7 12 0x90a2a84a06b110a58d447f50c2a3254cd0958c9c496829b91d4951796a2a28294cdd2d849130c137b0e7e4dd0144d254264eb716e49daa8e84f9fed59692d4fd3349e0a4fc46a732d64aa419246a8d862dc5bd6ec34782964eb730d9e47481234fe30e5ed3)
(k 7 12 0xd330c64926a305f24c7fa889f24cc3a1ac44688d6492e498cd1f461234ff4faa411a8ba8cbe39841cfc9f618a0a4b3f8289289d2a5873f6992149461d0d1315fa0a4a61cfc9fc5e5a27e4fe872d24a28d8657521a1b4e2a44c7353c909419fc961eb7)))
(k 7 10 0x3ea12b107d58a4c519261fd2f57a344687f3fd623248d2c5461fcff30527271921f60a4687d42562206576189d234b14985733c162cf3e91a5f51adc5b86491b33578648954697d4697b4c9399e49d054f94632484a044aa34a569852b4d825050519e2b8ee2fa8d6e27c49b5466b25175488d1fc93b3c2baa46787f0ff2582adc2b88d20c8f67a8c174a31cd6e54a4e965b))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part76 : ClosedState 218 (0x6001008000000000000000000000000, 0x2000000000000000000000821ffe924124800000000000000000000) :=
(br 71
(br 93
(k 7 11 0xf946c369847c86d649bc242b78e9357e8da7520a9f0ba7cac41b4713f58667838a5ccf0712e9fa75589261b449ac433cbb054fa54649264f8fd27c9358b34909463999a206c33699e454f919a6d388398c26d33d2a30c4851961c76268d)
(br 69
(k 7 11 0x854cc69a16216331d10b89887c4cd6fd0618592f3192f699b4699fa3f4d336a5423a8c974fd428fd1fd9a10b679f25d4e84197c9733d2a2042ea554ab119a4a8448651b4fecd4083690225c2cfd0c2408e6630953686d309fd4aaf)
(br 97
(br 53
(k 7 11 0x10b4ac2164a4aa268787341c5427616f90661e4859b906cf12a8991310cc66993744cfd0be89a342f9f2d34292d3f42f92a8d21642e5e87b4ce6a524a2762e8991334c89c5e56274864250b21695c5c14a98a33379dc3ce6b7)
(br 37
(k 6 10 0x12d57c81a2f3347440c857c94b1b2168b885cb5192de2a29b0b4bcb74b84297c2ec040c28d3f4e64ba554a4dd192959f2b0866789fc761713)
(k 7 11 0x17b34d3f40c52a6e3790ca6a2e9fccc4694acf0f910aa59ba564ae671b04063b4b29842c14952dcb10f9a09a6731d836a55052dcb115f12b33a69378b9034e531232aac565e7328e562948724ab1162a594c23562294af4a915979ce8625d174fca30c65191757d2e270b)))
(br 55
(k 5 8 0xdacd2344b8b689a1695b549f11b2199e428d6b7)
(br 41
(k 5 8 0x3544aa1cb72c4a519e2c4b733c9627cb710f4b2d8318feb18da0c858b727c815485bcad5ed3)
(k 7 11 0x8e848fea53e44b875ae919909f2a32763385d1d4f2256121cc4697e5617cf98da0c2f8aa698859ac875287c9cc2e9b44190e89c5d1ab712a44c7c8da8306d4192b3346aa42dc872d8c6235135183fc6c6496f2b41abc9d879a191d8988d418a53e5138d8d35b8cd1b441a268d5483a8da8328d5e44c52c65031024ea66419158dac4978cd8dabe1237))))))
(br 137
(br 65
(br 103
(k 6 9 0x7d0c321d2e1ff192332751ac4234a3c658649cfa115a5d1d3f0751756237c9e56af0b1ae858d746d2065625c3a9027ca8cd61467d4287c9f495c251ab7)
(br 127
(k 6 8 0x2431708d8ca36c31866a92d6483fadc9336cfc9f8b725ab18b98645a5c96962a088b4b63a2b29dcb4ada5b1d5067e4664315)
(br 135
(k 6 9 0xc30ea469aa234d5ada24a0ada8da4e30e3af923242a5c5b9868e8b77c8ab24daac1242282acc95270b7a0cb562235277c82ae72fd2a4b724e3b15)
(k 7 13 0xab12d3f505618b78e8fd6ab051522a8da4ef90fd2356246c4315c52e8252d868b8a325c85236b61f27d609ad6f3f2124a5418a8b74d455c9df230cb79f9bc19a8b19a6f558ab3e4970f93ea4d6206b7c9f47c90ab10c13e962750f93ea128ba356e7f12b4167e22eab1566f08d8d956b73f89fa2c86af))))
(br 47
(br 87
(k 6 10 0x27e5b19e2ab4b45c2349537cfe16a308e91b153e4ae1cc6f42e4e1ce2e45cfeab061609f252c42c7e5b14a4a9be7e4548d08da58fd8dd1e1e8b)
(br 85
(k 6 9 0x35b04f927a4699a96c5c8a9f21bc6d358f95dc9c668cd8b9167f060cd5fa30c7c9b4e222cc346c3ca0a4230c61a9461b066a4f541297354852d3362eff)
(k 7 12 0x4dd4b35adc5b8860b7258c66d14a6084292d6f1d858b6970d63fd0f2171d8c8359752a0fd8790c475fa319ad0b608f90fb1d1b4fe1f30f25c8590b29a32454ff1d58a2c8488e1b4b13887d13f3ebfd6e3f519135475fa85a943f5198eac5161f4b72c44652d9291684a94febb1163792e324fd182679927cadcad99e7ca36ea26a469625bcfcff33c6f1fe971414e6165d92167cde3aa3)))
(br 53
(br 63
(k 5 9 0xa7c949aa5a12e6f174243e96e42a342151a11442a34f9529bc5d86aa95628b1f284915294deab)
(br 103
(k 5 6 0x4244b91ab716e60a8c5b87d3888d2ba4a9f546bb2969fa5e9b90ec3)
(br 55
(k 6 9 0x24c54aacbb0ab87adc5bcfc2a59a425414687d10e522dcab8ec544988d519765b85490a9d55be414d0f5ba5c7c8ba2490a3f48d5d95625d6ea5)
(k 7 11 0x1765716254a4c304a584986ab1525588aac5162ad86871f2274735b90960909559095d8f9305152dd8622a7cac452aed161fa31a2c398f945ac4c30c19ba8c7ca2a234a5848a361aae5e3f16e5d9461834b28d86186a50fd52ac44694abb45896a9496cfe2e45d2eff))))
(br 87
(k 6 11 0x9d7c9130b08ea5a8acfd472da3627ecf51c2c2a0cb67f0ba5b0c4567e3e495cfcde1fe961bc5787a2c6096e49e163f889234b714639ac70b1feb6ab)
(br 103
(k 5 9 0x1092dc428338ba37cb69e43e4a1045784aec979fe42cc63890ec3)
(br 63
(k 6 9 0x90c94bb96f4f1824ae9eff1416090b84cdc970a59f8a52d884a94899b92ebb1372ed4a295628b07fa9516ab)
(k 7 11 0x11b30d0b058a4d1685a5caea5642f264b509ad986ab22a7cab64b54118622442a95575b3e65e2164b89751926a9146b723a29aee7e6f1095b96254889454a53e51d23a1c4de975d8d5295151f26094b0914a6f55852aac7c8fd4762ab114a8c91a38aed170f0a930d562b860cac5893587a2c6f2ac4b8de2c51655d0526ff)))))))
(br 65
(br 155
(br 103
(k 5 8 0x2c4b712d52d6e60c9c4ad6f0111a5b9822c4c193c244ed6f0f)
(br 135
(k 6 10 0x4fa3a7cc9c711127ca346aa3afd11211a8961837922893e5564f8914baa48291b1adf2428379ac44a1d1ab71277c85ba5e82b1)
(br 63
(k 6 10 0x3e99a9f0f93e91a236f911b45c6f7ca1484a2e8d35adc334de45aac84a2e334734b91b40d272748d215f2b1)
(k 7 11 0x356323e51aab1f2b111a9488d2c5fab71273f5624051b2371722e61d6cc110d6f3f11d559862346d5b84e8a946a1ccd449272dc6abf5822a4b7237277c8c130c8d886304d6b711b619aa8e9fa28c6d7caaebe25693aa4b730e7e6f2361271b828989f27346c39a34d61c4872568dc14cd5482dcd645a5c42be5621cc2e8df330ba22d82431ad569f))))
(br 139
(k 6 10 0x671c49d3548525ab710a6aa2a4b982951aa7908d5b85596f15304de4cc5ba24977f95ea324e84a2a3fc7f2dc7330d2eb1)
(br 127
(k 6 10 0x4cd27067adcab519632d0a99693393c144c454cfe5a2dc9396ecf82c84619924e4a949c468dac998866b25131b098d2dfa3f6724164e908cf0d59899f4b414b1a796d4b44bbf444c6d8719)
(k 7 10 0x4650119b094542e8fe46ac482a42b7212204cd46e6a4f5218e84693e4252d5bb3c4a93ac18288d25455b35056491513e972aa3cb3d6327129648c332636355411524b56f1d80959183414a61224246d213e91ab723a4baa43068290921504c184c9e0b3f))))
(br 127
(k 6 9 0x668a5cfccdb6c149fcb4459462347f55ab649c54a4f2d16f4180c745191651d5b619354b455aa6671b11d2ac4aac5162bc4495c6b08957d6ccf25d8633d5b14d5d5fa954068319)
(br 151
(k 7 11 0x4dc97304a90e242e6e60a2c4254aab162548fd2c516192c15186d1167f335574f0c142d21a091592a122acfe7327e52d7b46c60912a315297ad9412af0940d1512eafcfe16a3846a2d9ec32423892a1c51a5290b378459bd4b618859bc575190946c571167f2128ac2d56af)
(k 7 14 0xd52a45ba8cab0895597c359464bb0c549165596e47546414a916eab182a3938466074711a69ccd270e6572662ba8c46a8e8b2fd3c54946458a32dd8614715d628b28cb72fcfc49509162669a74f16f2718273498cd5581c5633f459fc2b895378b75190512b0b618c32dda62dc6f16ed3081224de224a6ab93abc578698e2976188d10b37abc42e6eb14587f2dd26cf))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part77 : ClosedState 218 (0x206001080000000000000000000000000, 0x2000000000000000000000021ffe92c020000000000000000000000) :=
(br 83
(br 69
(k 7 10 0x4654b297334bc2e66a234c97ec8c918a291f4b97b4c1f28eb0447ae5a60e643c8c41cec8f5bc1c41a0221c8f1cd6248d7213e7308d5cc3c561928748c7fa0d6f1f232aa88d2c646838aab4e5e123978d382962b917345a782f324c111a17922b91825a9934b29e53d73232f96f11d486df4b0a2dbd6e9ac8c4d4c646a5dff2b)
(br 61
(k 7 14 0xc34087d3f47fac482ae4ce39841572414faff12a368c6c306d238c6734bc7d071067e972588e64649ac152f471475caa64cdff0f121a388ca0e9e83890c64fd41e1f3b05c9ce1ea7a0f4b0c915aa893a94d1c20cce13b4b2a3474ed2eff8c85c983053266a3249d2eeb9973b3bfe4f2b)
(k 7 12 0xaba8f270a2c1521939fe8314f1ba4e2d4c149cb927a4c2e51a4a91e4c9820fa47b4d3ac32960677fa06463fd06a321e28a53cc395cbc6099261c7d0f9a94b12a3392f2b0a352e9eb3cec486770f12e33946618ff30e571f8c84669eb3cec5cc3d2f1398c99287c7dfa48d0f0975c9ff2b9394141d4f0e6304a08fac3409731f14f97d2c409722e5862e69e102b993cada66b)))
(br 86
(br 131
(k 6 11 0x1ac771724a56b210fe8719223d295a93a60a5416a9d49ccd2c65633676b70b98792791a7c91992a311a13321698931dd7225493a8e4ab4d1ebb)
(k 7 11 0x107272dc9716f4b121938975dc6435893c8576d3242698b51ccf6504b11a72f8590b25e7b4f8951aa7f9ac8f518d35b8919727fa5c4696a871416999a21c974aa3c5c91e775dc7c2e4ff5a9066489f698b93fc4e9729da4e4fc9d7fa0c5a9a68f4b87f27c9723c4852eff3b8f9252831dcff08f5ab343bac56f2b))
(br 92
(br 131
(k 6 9 0x4752624ca55dc9c475868d2dc20ca11068b5b8bb93c8c48e528e94ab51aa22d1a22e3a1768724c8323d4a11a4392a8b12a47ad443b0d3ad3)
(br 143
(k 7 11 0x1ec3f52ebb16ed30368e2973d8a125c8f5dccc3b879588469dd42478b12043591e20c8f69a9435a352e21c46a5c8323d3e12e8f10552a0d6e8b0f645a4e41523284a55d9273049d22c4094a8f20a8ca46529ac35a352eb5022d1a9f2848f438c122c85a6a46c1445b4cee182829a75b2323891a69cac5da160e2469ec4b95a3d2ec3)
(k 7 12 0x93a3297176d31763c906204b72952e295a66109f5d88d29485a052eb513f3fd2e2333ba38b13356e8b232698d3618c35dc30d1f2f23246bfd2e20c41a5eae1a6771a63bb0c232ff2d48cb0ce213a8f6982d4f68f46a5e8e26a8310a3096a41a4c8493a5a85a9c5069712a14a6b4bb4e4e24c529624699a8314a3fcee47a2d6f2b)))
(br 131
(k 6 12 0x5aa8cc32dc5b8c32dc4c91abb69a3c9396e19aa0a4a4aaec51add9256c92aecb714ac3698d328258ade47290c305d92be51d5a8c35889da1cb128d6e9d18622d62d5)
(br 149
(k 6 10 0x49c20e4ea324e3f9fe9728e1dd164f9461fe7711c714b9a6c3052986979489fc9dfeb51063b93a1ddfec10699dc5f1473b948b52829328dfeb7)
(k 7 12 0x45a8c9384a49d85c9d4611683274ff4bad44189d2952e45845a0d46b10a09a697859161168735b0c41946b7091c945f30cee22c4aa5dfebb21622d626194724a8093e19cd34ac9c975d86b1fc8b25c45ac434e8e34e4e4baee8620a3baec1323a97c775dc7d6e8f))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part78 : ClosedState 218 (0x16001080000000000000000000000000, 0x2000000000000000000000221ffe92c020000000000000000000000) :=
(br 86
(br 135
(k 6 10 0x9695b84a4c5b42c3aa6c4193549c4bc7d0729cf612e8fa0e162263e94f6516e589cd369d0f68584cc1c84c4d76d5)
(k 7 12 0x4550b47d2b1338582de173184cdc5d88323e520f29794658c9c974e9aa27c5b92610eb72c5369707d58a8e6ea116793a662de9642533858791642cc845ba865212b2d4244f9e4499fc9711250a8c899135ba1625cfe4aaed1e255090f695c4c3da4a94a126320e609427f2dc4794641c2d3ab510b939278986312a31879424f61dd36970b58392784a2a7f14e2d4a74aa8d1ec9))
(br 83
(br 69
(k 6 9 0x25cb132423b2b47d5f3516264a6cb71218a860c548acae5e4266e47439c84c1256b783b4c2d5a64d96e16e9d8f8b726a5b9066f0f)
(br 77
(k 6 12 0xda22a8eb4d0f25d0a43d1f1b52a22a8eb4c40c3cfac10f257a1e4a89746ac45792744d0f3992e0f239b044b8e67d4a87d0d4894e4711951ac908fc152e69847cc6978790f44c4ba1f1f6096e9d)
(br 61
(k 5 7 0x6325cc913aaf43c9684eabea66aa7727030a04b15185d2552e43c99a2a9387d4bcad5e8d)
(k 7 13 0x25ed311d4bda70f0811cc9f12e1e648b125d0f27d1a69cec2de4284a2a998609f48d16a8f3545ba745054d5a89da287d60a041f582959389ec9c9984ec164f1d13a54d1d4164f211464287d215825ac2493a8a1f4b747a531523a20a9d90a128ab0da64251f1028525442502899f49d2d4b12664dda6c34b88fce44a5a71528a4e9ab270b5948a16a8d34e92d5f2b))))
(br 77
(br 91
(k 7 13 0x10513b1f192509824ea4a24b2b44e1233447e0a7d2128d2754647c3ed152911f82a755e41492c251520a8ac2c4559282c7d173f27e85943838994a63ebb19a16251cdd420fa42a84a2a6eb090a9d3049ea5295a6f090734ec960a25c589cc3ea14cd2128d64c9c89ab6608335328496c7322e6e23e98cdd1320a7d2270927238a2d3b0f)
(k 7 10 0x398d3409f450a744c8d56099213f2911e8d50aec1c51a1f52a2659a4143eb0449cfac9a2a52414a134daa0f6a0c3c408e28fc153aaf13a455094b8c14950912ea19b88f266939cca489d929164b61227c733ea060a0c34248b4e92c61909485153887d27582818793123f2d2931522a8b11a49cfb090af22c2be4e733ec9592b1))
(br 93
(k 5 9 0x4950b23a96c1d1316e8995c42c4f9163f97d135a85ac9d1f41c69cf48fa0f2d4a91a8f)
(br 91
(k 6 11 0x25cd328c0fe7d358da18cbe3b9940f46d418671fcd62bc7f2f816d06af0d6a325cfa28c7f4690a81126698a61f4933ba744983f9ad0b244876992e8f)
(br 87
(k 6 9 0x4950756c19cba9511a3e9dc89a0e9a88393907699132bca48590542e5625b0b49e0e89b549383da572721689a1d0614b95c9c31a562fc2e0e1ab2b4b8ee9d)
(br 88
(k 6 9 0x41c9d206168b21e3fa7c4252d45616a321e10294cb49d8590b2750e971924093a2048f4f8c92054727)
(k 7 11 0x1f48fa26d50c645a261f48b41a748591628cd3b588725c9311707126519165f3292725694b4c93a725513e6192e6d1a647e2a27ca39386d4bcb45187a4b9f50220497107458ce4b52e43c2c858858492b8a85f3690b49c43c565a2b33741e3ad31fd1e28c7f34c0c67b2e8d31fd023d14b2d8f69588151c9c47a5d3ab5))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part79 : ClosedState 218 (0x6001080000000000000000000000000, 0x2000000000000000000000231ffe92c020000000000000000000000) :=
(br 79
(br 149
(br 147
(k 6 11 0x14d1a65187f34d370510941daa354b98e8305aa5cabca7a8a304a1a6ad60a932a620cd34de9a2d51e4e8d36a972a510651885a0d2e4250b69dac4267a6684eb0484ae60b35)
(k 7 10 0x2ae1724ea0e66699dc3f9a68593315e3e4ccd33b8d69710b146c326e7e2d50b16b0969869ca48cc1425c8b28d870b16269a6e673709b9b90912d8fa049d2424760247e0ab513a1e536c369a9c6aa0a9194626c42cbbd0e0aaf28c51cde6707))
(br 154
(br 83
(k 5 6 0x4dc3c409aa2147961b4c2763e3594220c5293a46c3d728b)
(br 71
(k 5 7 0x2ed0515ad3050a0a9fc2d773710b19b095084266ea12560a08d5dc157327)
(k 7 11 0x304af2ec488f24b8f63589991b051763c91b0f21697619053f50f45ae425cf635ab4698c31728bab8b9938c3105334486133b87866c2e4e43d16b910f10987d64cd9da16ad9ba0c66a0a3f957213235d830e0282c7da6304aba12b98785ca1e8b1fc87aecd3438b908b2658261c3c84986d320a294c1264e61c5723f5096aaee6e0e66aaecb90af354d39290f4cc7e4e9b)))
(br 131
(k 7 10 0x1ec2357253a2c5887939846a2ccd5ca6c2845ca0d1611b0f24d3622e46af28c504d5879572d70f9b845a825ad0e46bb09ba2cbba18bb2bc5792652c153691ccc1fc50d455055791abd36504af94b0543c57982849095c9425ac8d7727)
(k 7 12 0x2d8e70f109939a61cc9896e1f3b1864b90f5ca2c9792524b05938b130c23516b98785da3445976a118256b4c5da4e11ad52b5a7011334257693c145c9262c5030f9ba6c4164e1a62ee83271a7014166e8f10f4d9a62770f458d3ada9c30ca76a91934c45a34589729ba08d31a759808d314e28ca734eb62344595ecd4da045d840972c14da960b1f))))
(br 144
(br 69
(br 83
(k 7 12 0xff08ea949d2356e58cc48c97221ca56096246a8499a6a6996e8f0d58c9a6988974ecb734d1e52cd3978a117d3b26c5b93705137019b84ea5aaea83192dc4dccdff2b10a14aa123c528d635542c12e5a61ad36274b12346b23d6f070a52355e41666267191629b2352e233339b882a945b96a8d6988d2c56325b5328258cee1f1f)
(br 77
(br 135
(k 7 10 0xb70da2963a214c346ae45896e9d11a23a5051b432857230450ae4b72c53b070b1b194713b65b5959162a3dad63b388d2c51d988bb27244ae4b114a9cb0e862e4bb2c5433714a29572255359e937968734e51a2dcb14e53b1f)
(br 131
(k 6 11 0x12b47c50d7221539609633311aaf11abb286968b1215439b976a11762aea0aee87230de4789e28c730a152ce5156082760aa093946d0d1f2848f5c87507921c7f36a3aa52843894252a3576d3)
(k 7 14 0x9a9338c9a72311a66a3a97c04426ae9f95d99a5f0512d5d8b92eda65ae7e2352d183512db1d99bfc2cf3f55e0a28f578ca4612d3060a84aa25752d8cccc82a12a8cfe6e202b90a54bb05a64dc84a5a59c8f82cfd6f2b26e9789b9a72f26f2382d0c11b418c92d23559808713044bac4af2ec5db4c4e8b766a260b1f)))
(br 80
(k 7 12 0x52cd31197f8b130466b0c771a69741cdc30d069ba1e2f70543ce2204a54b44ba1e9d8c84ba95a60eec321e41abc30ceebb46c7c848af52d2325c91d1ca5c0515a192d0b94ba7430a2a8d8c90969cac299762d4af21ebb3f89ba1ec329691986af2ec23d767f0b95790f619768da1852b04b92722362ac314a46aeda707)
(k 7 12 0x1432dcd31052c857987439f9fe202b70972de1f439ba0c698af5b861a34712bcb7126234b14e954528a0a34b54e8d6870713a25d62528d343c58aecaf2f8cd2344ba75071f0ff5b92e16ea1cfcd3958b12963e6b26a2756e1054ba75a612e58a76322956a8f))))
(br 77
(k 7 17 0x9fc4c5791541d43a0858e929ec1e665392f2309930cf20a72653d3c9b4ad528bb468999863baee5a4b6521aa30ae453932c12ee8227a5691b418a89913240cf4ad0b961a352d80b4c9291396869b0d254ce6a3548da092520c8d58c645c95e2e4ad468af1fead4c85cab44b46d61b054a4b4ad274619328312e57a35630f0528790f29753b04af1254bac46aa4abb9686acb51a2c45c95e6f162c329d3b05)
(br 93
(k 7 10 0x8727e5aa5c8093534e1e7709949e6a34d2d05ab4cce4bc7dfe4b60a8f08f469371c48d5088c91aa161a4a27f272c447a356b130a511e92a824cab5a630c99469234dc46d05052c56a494c3186929dd4307)
(br 61
(k 7 11 0x41d0e3bb4c7f19a4e91a12d8c91ac35886f5688ca0c5891a408e28f5aa5c569134ac6706b23e968794295c1d6a931863050649e262b60ea31278291a355826189391eb53990544c9dbfc80a2630e0b35257272352e25c989ce1ea7)
(k 7 13 0xa723f3f11a4cd578c856d064e15f252d452c9c7f4b86f20c96a5c7f618ad2348394eaf4990530c7fa6e998a7abc6441e8229c8d82c9d4616a5c92d27246264d5234a1a0a5aaf25abdaaec327a4695b011826191e1269d5cc15a72b0b1928b15a8b92b434cd246ad52641d29414c1518a325c4c94a21daa4b502d312d4083890e4ba3c8146ad4b15381cc7969a9c2388d34d4e83a8d866b)))))
(br 147
(k 7 12 0x2d44eab4569629b1255696a4ec9d1827d5388d5c8b10c25a9fe4eab45894ab94186093aa74943e93b334da5c35444daaa122652c647fb24508a153c15821ff2d264205430508f96982c95aa8c12c6f5386aa62a741d264653917458a748c962ff11a85ae5064648f8fb054dabc6495da0a6aa5a7a4c464d060e11f5394ac111e4ead45792e49536b982892a5c5696a282b94bd9e16d3)
(br 153
(k 7 11 0x142d30d33365a34c69a145c91a698d5b3a5e0b1f1813068e26c4da5ca33066e23c8db6c6498a9696c5496a5226eceab82c4ee8b11ea30a123c529627761a5c304b13ea6e6e17c4c5395054247946c30fa989169b20aa093169abe0f0b)
(k 7 11 0x80c7c51c1c9cc2d190af2856f192a2a9f018c89726b378994383d2c4da3e89945355574de173f1928f9378584bc7e0a4dd6f4e54b83b4c232af52cd3a98972025a986d34fd1e25cd32c57252c204c32354298b4e5315)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part80 : ClosedState 218 (0x6001000080020000000000000000000, 0x2000000000000000000000021ffe9ac020000000000000000000000) :=
(br 79
(br 102
(k 6 11 0x11251112810fa91122b9089132812e507458e6102b92255e2128d9ccaf87a0c144fa144f91652222c7ec25728d10a7c91a1cc26a3d3211e929f562b5)
(k 7 11 0x15b23e53a3673060cfe3e53a2caf0be2b91e234e62d4a5378378e6a1264fabb04588d479c40d51a529f441e1ec33056a22c891f45d9728d132388a526582b58293c4687324301186849c4f90e67d14239a9576285821f4349828b1f2609cc4588d414e28f5a9ac3982a8ce399f54224292851389f438b056ab1))
(br 124
(br 135
(br 102
(k 6 7 0x2343ba64b50e62053a27f134795b4fe6e530e65a9234de7e3388d4ec0c4888f0e2772053223c7744d378496aab)
(k 7 11 0x58d74829632d46c85162b51158995b9ea344b91589962ad14a648972828496e6e0fb392d4858d909212a52d5562cb37117132cb0922643916b523ea74eb0482962838e22b445ad45a86956d862620a5a94f1f26a9cc4e36bb1164295350d1f177134784296c529625a86542a2c58a5c90c0e6e10a81cdca72f7134e96d29c9cc4c58cde36c3))
(br 143
(br 85
(k 4 7 0x102992d59aaf16a53a4b1b14e244992d59b03)
(br 141
(k 6 10 0x4e5314d525087335395a8b1539865354792cb4608c3a8858a9c2d5836b4968e252b530d259fc14668cd48535b78cd939359f856b264b37)
(k 7 12 0x3245a91ecd13ac110e5899222c811c46d668a09029d60a5c2049dad87d27582a32524eab623d9260abc1c4739683794c690c945dbd1ebb16a2d5055d881648b5253050af47b26e2324d212e9d0b5518a354c7739cdd83270b53691a948c94091e20ac34e8609f48d0b5415869d5189d4a4c90e64956b3748d62089a0cdd2948c5066ec914194ad59b03)))
(br 147
(k 7 12 0x14ea34144b9ac5aa2651b24a3b34bb14348e065196a4a49d2052e146b5146a107d40a5d8242ca328650837a16973ea04988ad9296b1b648b51bd1b5dcfc484b14056a4252e1cd92545054b4775da3c1f4c1588c92d45aaad9a0fb45828cd24cbb8389314546d92324b5609f44b9568f2165da8626af)
(k 7 15 0x28c91b3420a5b279294154128b2544e8e35a162746689e8128abd95d0b518b1334a2a53471ad0b0d2358deb5415164760641482a5a975dcfcbd866962b54151625c969176f57d7619b3781a3c859265d8932ee46af))))
(br 129
(br 102
(k 6 10 0xb50de47a25311769fc8c3262a4d4234be81918649333520b2119281448495414caac61889a0c14a0ad4db1f1325891f91929246812531f64c1c2c437a47413996a0469b51ebb9f85c9b4ce41d3b0f)
(br 81
(k 6 9 0xbb41c59c77859764ecbb83cfc30542419920fa2953ab5234c9458c90fac140c7c23483538a72ee6e20c3054e61a0491a6e8b25e3eff)
(br 88
(k 7 13 0x1074e9730f12314a8d25cb55d8a553a56a1bfc2b47da087330c38ad44e8e7252c85693a97324b5ae8468e2b590c7c5aa3c5698643d1f5d8c9192911cc8b8394a4e87d275827712e528fd42422e1e8312ea52758281)
(k 7 11 0x15cbb23c50d472ee0e9bab70f23a529869bbfc1f67e234b515c9311aa0cddfe24292cde1e4789f95cadc750b182bba1c145596a2747d408b54c853c750b5288f93b0b14e8fc760a20ac12d42d63f1b11a22d6aff07146d6a8f5d845ad444c149723e9bc1c98a32928bb8393751d3f16b538fc3d8647d0f1a442bf4ad2359287))))
(k 7 11 0x4dd4154c416f74726ebb28296a8e829bc5056a82882a5d768f1235dabc5060e808b120f2920f415aa322d46d224a52d6a0ac7072364eb060b1f26e8f92b44c83acf6f1ae7e8d93f41cb50b59fcdc47a768393b8f8894fe6e975dbfc3fc9d2956a1ad1a45632474a512eb115a5294c58c65761766d14a25cb58e9f4283070d71d4ba75830f))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part81 : ClosedState 218 (0x6001000080000000000000000000000, 0x2000000000000000000000021ffe9ac020020000000000000000000) :=
(br 92
(br 105
(k 7 9 0x8f23a9fa6e83c3c47a0eff15a46c7c368754e94a41d1a2b48ea9441d4e8d90890a95462949d12280a428d82aa422e1e7f8c38f88d212559868f41ca7438a52353f4ac2748d459871f1233051b2ac8b8fa9e0b03)
(br 102
(k 7 12 0x4248b08545ac426a4b952ff459034188b8394145d038fa349384493a9f2c642a092b47d0746d164ac8f849094948f1171f48e070511e8fa0e47e6a54a068bc3c54a0647d1622c40e8290ca62a2a48b4ba0aab)
(br 96
(k 6 11 0x20a0e66b36a7ca320a8108340a5c8e9198590b42436a9e068708aa431f559174861e3f444d031d8c91d82a2c2ac8f8ab1b542a70a782a0e0613453887559b5168511617c47d166b4b9429d)
(k 7 12 0x10f0328c4fa064293a97090c7e3647c52a860623d1f4bc64518a528d521218fa951629d1f8191f4ba0f0511a1bc6b4e88d23a1128b25e6b1313741ca78ec8441d1f90c155214e2963e83a372112e4ec153e22c22d1e11a8b35cdca78b90729e070f))))
(br 86
(br 105
(k 7 11 0x141262a1c744c9293f88d5d9dc47d3740e3623cb69f13787a0e4a63e468fa145192354a8b08d4748dcfca521f434ad1e23a52cacab2769393badc3d4e23cbb08f53a52a91fe8b8393c80a4a538ff9489fc1d0f3fe3a21e7328252d534fe0e8fbfd166b)
(br 93
(br 84
(k 6 9 0xa714e911f225b238bc4c4781ae47134062e1446153c8403994653214690141c36a028f4c91b22636a3d017cad423cd6a1)
(k 7 11 0x29447a5cb5097295074fe268d2268ca1e23d2eb114a8fa0e1f4715382b9ac8f4b836a3c39a356a11aa723d57211422856a8994e8f89721e378daa113f49e429687345ad51e48d2743c1433587c4c5a92d4d53187c7e3625a3bc9c3b92723e2e2127722e1f1311e90a2656d2144e1e93a9c4791353890cb62e29c8da1ccd3b8a0c4d171f55be48f8a7558f946c439dc8b4788b7f87c8eeab66845a3d6303))
(br 100
(k 7 12 0x1312023093f3348b412270b2345391e23d2eb110b9388b8790f2bc508cd25caf31a0c8996287a2d1e4dc6d15e87c4c508c68329c47a3e3fa2e361dccd2362861f1325c87a2d56f920e2ac45a0d0710693668a721e731164bbfd63031fe234af478af46eb223c8dbe5263e5161fe9724c7fa2c30a028f6690b46d0f23646d26af0ff4191e10cd69721e91a2a7ca2e26a9)
(k 7 10 0x91162245417ca3c54bfc589f31b04798d0625b2921f0b106f95482d8e6834f83985747dfe831626b1628f45a5c40d1b418a222a4ba7c28a2e824a51b06d4ca3d27145017cad493a1e8d85aa3e063e428a64ee11e9911b1de3e47be516ab))))
(br 83
(br 93
(br 84
(k 6 10 0x8f284244a136c141a6969b43686d23d12877c9921b4d2b51054c93141d927d127113353e62641c4890ef92254614444b0c28a1c7d90889187073e60a8d)
(br 79
(k 6 9 0x9a9f252a34b50e61acfa224d352845a9447be56a06b289f4a12951b2116a60a0e2427d214338da35a3450ad5fe484a52d442836a166a46df2a1398f941d1f05)
(br 69
(k 6 10 0x206c91f243cff82a147ca348e91a4160626f074148d9088d0c634a25f2b51fe21ed32acd218298c3e3a10f1f43cff818b58b8349ad1340c474fa1f4c321468b5414d343c414878faadf2a5)
(k 7 12 0x2648f14a27a34558c38f87d284fe47c145296a3fc865591e8710a5291a2948d8d95610eab879dc2148d35860a5b1f43881c7d278291789882a5b1f24289c3c90c5e3641c96c5c2ae0a91a5b1f949072a71f23f0325b17206a7c6c8dc4d1e21e94956a1234244de8788955a94ee43d1f4a447d4544ad4c6f9))))
(br 69
(k 7 12 0x40c7c94b0f23640dfe40cf94848e9f313879f43e61e6b2368192140e1f1f2368191b3f8828a5359cd3e3e41950b1b0fa2267dbca061e830f92430f1fe43c0e3eab11e41447a9ea9c1c54a7a4ee433787895a1e81c14a30e64165623482a9677218fb4c8191e47c8f7c889a0af9224da2c460a4698c3c47d822c60a43c0ca91038f93723d1387be4fa47c44e1ef91b51ac9)
(br 85
(k 7 12 0x872346f1fc398de44cfea14c40a582a149169a3c4dc96cf521a98c989842b04c914a43a85313bc3c8d8671de1e64c7c8da1e226f964c5c3687321d31878c17f91e0fe3045f294ce1fc8f20cda3b8e7050fe878f890a3c0ce1fcee332f9413e52139c7c408ce19cee64bfe5703)
(br 129
(k 6 11 0x23c4851f27082d14a39384a545829ccb128d871f1924dcce24ca360bfc4f91e8b8b5262c930c6491a1cc8e41cadfe4dc28a3067ac32360ad31fe2d47d27c8d828c15890e8328e3f1b)
(br 79
(k 7 11 0x414528ae6b26a2ba0a589158fa2f1b39a0c3060a9088f10f428428fa7382a848d14a2b8c12960a3fa0e36c31f25068aa9a3e56c9aa531f8d8a694a13a5f2951f2b060d164e90a524f45298335486371f23e4e521adc3e0ad3)
(br 124
(br 149
(k 6 8 0x9693a94c7c6194620ac3146c98fc6c498838284ea8d422d4838f847ad4829fc46a8d932723617e9e514a8aa6a2c848da8b05479454dd092ff212a64850547c9e0ed3)
(k 7 11 0x4551734c10ed39b8a9b4ce64dd314ec3c1a624e8b675ecb1a7a2649c58e6ea330c9bdbc61a3c3f93748d634f8b85a9933908769cc423ab14862f3725a9ca624c5621de0b4f2a6a3a6e4dd479ac4e1e0eec126e82a1e324773fb0c9b87d274c63ba8e3f1b))
(k 7 11 0xff20e6b0d72743c4694626ea143d8660c6c9587d0fe49a36368781ae0e8d5188941c8294648451a0b2b3f8b128dfe8bc6c9090544a2a83c3d8623f0511e8f88fb0c82c9e570711d9088fab71b82c3da6a9)))))))
(br 79
(k 7 12 0x2948f18647da649cac3991e959353e4d33063f1b07326e9fa4eff838851f2839cc3990a5f47aec4dc8f4f5862428d26a2828d90bfc49c46a4f3743ce627e93c85ff071f20a6731551a8f5d9ac8192b47e367f857a07293fc8f1fe4191f1b618913fc3989fa83217fc1c3e5071b50a3a90146a3d77052427c9fe1f424f37909f2730fe42a2eff838f91c42fa151eb1)
(br 84
(k 7 11 0x8dbe52b34c51aec415293e44b90ec9204fa4ec944692d8988d5183e9ac3ba8d771710b4387f912a305b8f95e83a1cee1ccd31fa2051246a8cd625c6b21c87a37051a68510e34cd68d41b0c8990647835a1ca310e518a335b0d0230e0ab5)
(br 129
(k 7 11 0xadcdc7334c9ba16a316217c44b0d46bb10e1830528d3237aac34e7e30e3e0a360d04c37fcac7e8da2046d3e91a47c7fa1da642c5f1dc95a3f1b06f36aad82832564ed0e20477519622c43f8a32fca577071277c93a24ca52d956216772ad0e42c1ce17374ac4b61842b0c9b8be1d49fc948598646cdd43829b5768f)
(br 124
(br 93
(k 6 10 0x22e2faac9713f45cfe4b93f2fc4c8ba3e4945f359258288dad48d24d1789a3c8b91f070c3478de5581bd0aab529134246f469dc1dc7f8d869a160e63)
(br 85
(k 4 7 0x3f8d620c6b429b49d0d6c921ed3)
(br 96
(k 6 10 0x498ef270fa369fc419bd1f07f35843d17969f4853b8da651173989328d179587d1b63e89c6c8387f3587f368ee9d)
(k 7 11 0x1fc9328c51a368509740a367d106899029588fa5815c9d2fc1c56e5a56c819f93b1f5192b2524ea7e85c7d075788323c9b8a3968579dc2c65a83adc7e3620d1323f0b46e1ec325628d5e48435d2d1b42d1e14190cfc3194f9b892cfcfeadd2c5bc93cfc426de9f9fcd649c7f2bd472b0a393c2e0e20d0b0c390c6e1ed3))))
(k 5 9 0x21c83a8c3f95e51a343992e7d1460e63b9470b16d5e8792b23e36c3))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part82 : ClosedState 218 (0x86001200000000000000000000000000, 0x2000000000000000000000021ffe9ac0a0000000000000000000000) :=
(br 131
(k 7 11 0x132a511e4cab4a114a4cb048f94228682b911f4d9765091e57b0c4c896a6542b51465688711ead14aa15d8a147c5694252a3d721769b23d6a266a396a455736b25b7b142bb0c13c92a55547bd9414dc89b59069761a2c4c559a984dab6b52e65e28caf618b515ec38e88708b6a91a8f116b914a43ad4458d54155b5ad3657b0e42a9)
(br 143
(k 7 12 0x26e2960a4aa6c9b92e1dd36c32b22567a49e0abb25e8291613e4cc15761369761aa46a94a4b88b5689713f274de6611a56c568222a7725c2b8ee4ba6d8624f1509982a956a13252a2c294950ef2d2b5369f608c322d152821dd862948d45a5c5a9aaaf5cc84558ab5a89ba64d55d937618619dc26d77371825dc9d3e2824cb042ac9fa088f4caec52ae45d84aa25361129badb0d2f03)
(br 167
(k 4 6 0x5cc0c4789ea7ebb4fa0737)
(br 161
(k 6 8 0x2bc4751599ae48aa3a20d054f89b4149547ad49bb0c879378e9335c852a1c8ca5496c15833508b23a996089b23d720ae455194750e9b0a58ca2a8ea3d6b03)
(br 129
(k 6 10 0x13e47a84ad324569564f932c1156b914a4c91e13e8b26519608ad64923465735d14a94a3227d062951eb50fe4a95b224954b91e4855b52e3219c5723e1ec3)
(k 7 11 0x296728b0a545ae44c916bb1425292ab516a8313f529864192a971865a8bb52e7e12ac398a3c1431d9189ca6d4a26d86133a9c74774e5276085a94a609431d14298a3d76121a08a147aecadb0e6a9f0991f43694a3ec75765c96a14a9b30c3e84c9f50ebb4f8c34b899224c9116b90a594b1d9fad51ea9))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part83 : ClosedState 218 (0x6001200000000000000000000000000, 0x20000000000000000000000a1ffe9ac0a0000000000000000000000) :=
(br 131
(br 87
(k 7 12 0x14e9188f1f5264388f28532285863554abb1265d8b54ca6c4691e4ce3e5088f2856a11f2510ba08d596a85872b1aa918ad2548d4994a48d254745691b215c881176a76187d21d92a9081508a1528479028728c4bdaaa70a92d60a51a6d9213b33090d1cfa51d1e50cac95a670b6188d2644388739a9c4aa3c1329547a8576f9)
(br 92
(br 83
(k 5 6 0x14a8f20b1f0c32428d8f942a91762ed4226cbb2963f03)
(br 67
(k 5 8 0x50c528a523a2c4ea8413a46a2e8650aa48ea4a61a5f031521269b2ee068f)
(k 7 15 0x2548b24246926a908b81a6c8285a9272151a94456025090252836a3a2953a8b12abb90846aec9d1029b0ba4aa9606c30c3a193324e5e1b54220aa547a3e3549e95aa51335063e47a342e942354a14085923d1a082ab3214e58699c7c46a3ca152cad2a2049311d90a941ed1e45a3426e3e52902c3549232348111a2e88fa352923e97c7502c328e4792522e3e5da9497a4e0697)))
(br 86
(k 7 12 0x15c355295063e45a9c4694e4c9168f14351d2347e420ba3ba8e4aa4d1f030954988d53aa422ca94dad490a06c10de47d4e0e64dcbf01478a30fa39a5c97a9d5229697c9426e5f3717b97ca497a9e06c9)
(br 96
(br 83
(k 7 14 0x355411ab0f4c454d4b1f176a1131286f6454bb3561e8fa2c3549d98a3e4bc8fa5ad5275424dca9a12d524d172b12136a5a8e8a521448a8b2d2ca9dbc90f54c978732053925f271031da984ec3cee9b082bc9aa8b2a649daa264c93fa5f2b3e92b10e1ccd552a2cbb50be497a4e4763e2569ecbd0f9b8a5a569923a98a953b03)
(k 5 8 0xfe81841a75374582065ad54aa946494aa31164aa7a4865a22e3a1068b07f90a5a956a93aa1))
(br 93
(k 7 12 0x28b544985aa4d5264a3c6188d246a94c8d547d2922d4a26323494a3a672149d452632926645a3df2193230c38fca48f81a9c22d4a4c857819f2254570ff374b84a9d4819f21747b4aa643b95230d2a8d24c7cb251ea1)
(br 90
(k 7 11 0x206979746d0ba954c8858f6950f70340b0c41a941e48737926184a15284c91a7921c93296060da3ea3b210e2828718ea643eb2552264a545a6c23e42508a18189d4a51f23c9088f7ca85162429588545be43ec0d0247ca8a4a94aa44be56f9125a5c0d92a7)
(k 7 13 0x12d41435946f940c1ad1622d06a12544cdf24aa061aa9540e3e2064a9d542970ae2065e224de13a9528e3e1b47d20542a91398fa5e7c890c7e064c40f24cc047147c946aa5225e5e2128aa5b6f47a844e9412851d4851ef914d47529294c951e3e24b3797c0c35894a8d214163e1ae5ea9958d52f62a65681cbca3aa6276424de070f2562748981c7d36a7)))))))
(br 135
(br 87
(k 6 10 0x3bc548aaec2655625576a91565d96a6185c986955493f1f0b53e4f2172671dcf94aa6c618186951de9f397c84ac7cb93255214a91b548f06a91b5b90aa45292a2449923446a55aa47be57632536a7)
(br 79
(br 97
(k 7 12 0x4291a4aaacbb29487152858ae43a0c529028f8c1204a59ba6c204734198b2df3b1d896a5505a784ed5729a55054863e40cf91f25487ca548d5083fb55833510a549bc908e6a55d87c982236633711b9890560a0654e431f55896a5440aa442a9536a7)
(br 93
(k 6 11 0x2424688d2652a8f262609aa81859e9f1b355f20fa6a91b21379212366ad3d1f918872a44ab044a91aa19a836be4299832110a299cd4aa7052cdce621c49cdd1e9b)
(k 7 10 0x3e4a549c52a1c4c9f252a3cad15649e3e11ea59ba6c90890aae2a22c9b52822cba1850a7d15645a3ca17ca9c568a52b63e5ad1f14f50be5212f247d3a21cf9485aa8b24e81a42415218f885508a143aad4e12a47ca752a042648521d6a56aad36c1)))
(br 144
(k 7 12 0x274ab4ec4e5369dcf42ea7255ad484ad6254bb40d865044ad1f26c113b277476a8a98e98240d873124e2957620ac350606458a9a77418a8235524d606c398c7c3186d819021f29547d564f455c544e94b0360939474f923a54cdc08d43a56363e4e6a5132468a5234a9a7a46a54772a50ed513d1dc5f21d2aab5d9735b)
(br 124
(br 155
(k 6 12 0x4f45292b2d2724ee4e116a6aa6b5ce5279693d8e92d5053997b041748f2552f9688b2ad2f8ead43193b9ea3a21e36c3)
(k 7 12 0x22a48e7a23e5a9512250a944767254d059693d54d032867627291b549d458818ee8708b43a8556c108ed4e76294a6d9e3610a87254a0a3d56b51471559ca5b5359e36c31525a8651ad312254a11e98a1c2355649d1b2350f674a891aaca3a4e91b567abb14a1de62508d52744ea6c5665a4e69f1b09d214ee50aad8229f1b274ab5a92d29a43cc448e7a2543ba1e62d50ee46a0a1a48d4a93143aad775b))
(k 7 14 0x1054f4256821be7a5093d326632326347131a3a2c3591e5caec439773b23a468bb4c9535288aa049b2ed86a38c1234c353d3d51c61a9b41828a9986ab15661d1d2b1f24aa09254c7169dcdc52a3a4dc9b5a937648a52653d235765cd6c4c9926aa5e30c992346188248b54894a8a4c8e0aa9)))))
(br 87
(k 7 12 0x83192438978ed27671dc3b952bb2425394211e994a849a6d3e1dd3d0fa5a94b0526ca1136a96490504bb551e50a55732b13f5d8bb2d53617305548932ed3e27c2ad024168e49ae4c995d0c558ab5a91525c8c89980a2a82a9d8611a61cd49fc16422465d8bb4d88d5cc144c956529721154ca9d869554849ca96aa6c7ea168a92ec31234dad53f1f)
(br 144
(k 7 12 0x1474956d55427d4a469592a5865c852a74ad60cd5291320fa4ea6583410995d8c32ed2e22c9f2344eec227e4ab50c28192ac32e54a13ea52649535449d3e4594a9d4b58305095829aa51c4698261cd6630128315)
(br 129
(br 151
(k 6 11 0x4a93136a94aa9429aa64a9c748daa7051364c9574128294a364d9295592952ad4959164d95355b241b48b9186b1cc9b15656a2c8d98c6d52ae44ca52b7894a05354dc60c1636c3)
(br 158
(k 6 12 0x7d25515a0a3a9913a4aa7c4da3aa51324691d27d4abb11d409054f9414694ab511d4091a4754ab92baa0a0a545312d298d066abe8a52057d1824c9025720b8fb391b9b929176991f68ec3)
(k 7 11 0x2729886f232576626d64d3461ca4132c955839aac6091ec3a3860992c3186ab37d0428461aa64f942bb2369cb054a25234a826d648649b4a530460bf533591726194f30d822949d236a24d529a3923a293551e8305)))
(k 7 12 0x1aa127a0d754d649394546ad36b2951aa9e9150f2a56193b51c52d35290d5a6b052afd24e808c95a879264a56093d50480c6d86506764cc8da5b5948ca52b252a46b51828da5a52b0d3e1829f294c914a64cb51630d1d4b52954c14608939198d94a4aa5a224954eb053e545521832715245a8c4fd645c89d2558291c1602404c109b808c11314a93197a85016189ea85015da7dfb35))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part84 : ClosedState 218 (0x6001002000800000000000000000000, 0x2000000000000000000000021ffebac0a0000000000000000000000) :=
(br 131
(k 7 12 0x50a1ebb023cff50cdc9bc3d769f11f4b8a127d771708aa84955195f2b11f6487b14790aee1f03085234ff8288d6487f99282ccd2e3244388764a0a7b5791f4de0640c819ee1e3fc4fcdd0f5daa48aa5e4acf98f88fb244aa0a64aa4f95193725c4bbe5765ecf94dcb91535327e1e2344ea944ba044b89719d3a549bc4090f3eb26069b)
(br 135
(br 137
(k 6 9 0xa123246c548aaa44a8d554481254fe46d522549d2365daf67f1564e87d8da6c8d93aa9278a99ec9b1529cc6cc6f9)
(br 143
(br 129
(k 6 9 0x4fd4c7f0de972a63992e4d53714a909636351cfeab12a468e76b23223446b24a52e4a9a889b3f49f25582bb)
(k 7 12 0x13546d9c8ad4c25a952649d278a511b57a5a9504b3992e9d31899274895448d956812545d98cfe2ed53176634dbe49a8974c414335a98af276cef94a95182899254855884b49d9aa6e9dd4c46cc51590aa450850aed4a1e47eaac6aaed822548d2373d9889dcc51590850aec5d98c8d97658d567f26c3e90a4eaa5f29f))
(br 167
(k 7 12 0x558954f576c127b312c65d825582fd545318d8c145697172628aa321e49509d4acc48cc54c1a58950ff4b3d9314644e8b1414ce8d0a545440d2cd67f5583fa948d11a52a7c60a55770320640855cf53e30498a72a12a682cb66af913a3e9922bd42a582ecf67ca852a2356246d2d0a14dc9d8ea6a96be60aa9)
(k 7 12 0x3241fd4a4ecd48d26292a6c53606810a1534c129a4e91b319a87d0fe4ba349d293474ce329512a08d5da848d8a15d936a5a68bb05290abb9aa07551762ee32a16085da35194cc5353546d46629f2768d8b79fc8507f4f9cd0313e818feab073b3c6e6a2c44f9fc974dbe44e91aa3aa22350525446cc5125449b0ff1b7c858a6d2ea9))))
(br 139
(br 140
(k 7 10 0x15f2569712e4855225e56af12e358af25e5623d57331927f8fe2568f2b72f25a908954792d48542ff4b88f11e48542549ed5f4b125284c1529134cd09648894c47fa84c954890a953ebb0989fcf64ce6e3fd2e324c129452a5d762744692ab113b215589ad3e9703)
(br 85
(k 7 11 0x19c81a5c4ab244bcb44a8ce8192e40cbb14a5da54977f84aa6681a5cbb4785dcb63e4fbf42746706b52cde064dc52942951127fa7d7626e898655894a368711e52a8f2824ce5a2547744c7d2e8d14a8d8a53260640c81c7c6b3b889a9464a3e14b4d3e66f0346d022369d10a8db053e7f)
(br 100
(k 6 10 0xa112a8f226af84aa3e96a3146af11f23d2b3315e3b1153e54626b3752e066b26e4252d2844cd2d8f91f354a9f24b5153e552bb07f4a88d518f92a5061cca123c83a588d4d47caa66f1b)
(k 7 11 0x15f0be479ff2b0be4786b7fd2c54a561527ba5abc518c1454a94192b252acd3e971b11ea7ab6898ff23e96bb2961f25299d4b818589468d2a63611e10aa535a265192a8d2a577371823f4a950a6223e50bf48f518a8bfd57899094ce6e2bd334ac47d2cf6284f94dd7697))))
(br 127
(br 129
(k 7 11 0x16f4f4b14cd214544d8b13fc7ca8a627e94b3f63625e2a6674f4c51f8ab24a892b54854cae4226b4b2ae360fe4bd44a692ea92b6a7cd63f0504bd2d420ff4b2ae9e5268e0de2055667b392b53d470ff4b29aa4a9eab8d8371fcab23a2eec6a3a5e3f1920a294fe2953146852a36da5482ed435b2bb319a87f0fe9a952bb0c93f92e9b1633faae3e1925092e7d2928d1825293655a763337)
(k 7 12 0x3043ea94518fe579bc579768d115519762ed5ea12ac508a13d9362ac9b3ba5c7ea9a9893112d8c9faa14b95e47e665bc32505b7a8c7f0dea5abe372b0a182850a143ea3546256a14a9373249786491aa32c6371998851a844b535485430544a2a41482ccd132671f23e9b1213ea6629b0528c3da55432b4baa42333708d08d82d466f335d85091a4e92aab20e369f))
(br 129
(k 7 13 0x3043e53a5351b5113a60cd411252a35761465dcd6362347325c1dc81529627f55cdc98a6e2c54a2629d2c682204b1296522366a25cb18ec641b49f304a12c48d136a5a8825cc199daca58c86d0da4b982952a260a94389421c497224c14a93725cda2ad3e9d09d50a366a2a23ea3a4693a6f25d53050a9368544fe6d3f54a1fc97464fd3e9510da8146d1ac9)
(br 124
(k 7 12 0x9b89528d52a11363faac8da5ac9256558a956c4d4a9abd4d762ad2b2aea0a76bb9088512a4fa744e98c4493e9b1aa5793aa99984b5769b169a694f54537969514e992a91522a4a14294d5465a304a12a53b358dc1427637131563255315)
(k 7 13 0x10144c4ea5a8dc142b2bb808a52a2529831b04a91a42a945cb04ab5dcce0a9f0bb9aa32968bb25aab46ca98984ea5c9da949693ac10ab3f8a525ac15da7c4baa60b2125254a2a90a5a6492d5192d5352123254a8c8cbf48ec5666405150a12ad2a589526a8a994a6b191464ab26364849ea8a578af25d424f8a6a8553330de5595f578855087f4f84669aa154c6e0b2b)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part85 : ClosedState 218 (0x6001002000000000000000000000000, 0x2000000000000000000000021ffebac0a0800000000000000000000) :=
(br 77
(br 79
(br 131
(k 6 10 0xff5acb45494a4fdff050a910ac128b2599882cfc66d5e17371aa16dabab6b5a3b377faec22d025d88f1e54a5ac0c528a55c8a92e5030f)
(k 7 14 0x7725a1355dc767e4751f0c1969218ea3ebb998a54c45596ac10ab3fc7d1981cdc559fe3e4c1182458fe81438b94c4f912ac10b92567e989822e51a7c9bc549163fa043c9061e4ce4091ea50575dad699bfe6e2e48f10a3f916571722a6627c9821fc30aa4b940a1e3f0f))
(br 127
(br 71
(k 6 8 0x176a12d67f3743c82a5e5ad2b2d73744e7e87a5c4668e4cd474b8a3a5e3e16a52d3451963314fe6f03)
(k 7 13 0x4c499c7c60adab78b6dae7ea3a5e5956d5dd470b150a336b9b820ac1a0a6b338f85895d6b47e268b28e4a86acb505304274aca2e3e9599cac2c50526f1d4d495a6e4593a4c52b4dd1f96c8666099cc4a1838b1a1943286272d28689c1428e3a89cde7e44c99cde1ea92b656e0a8e9478c87d13aa14c50f4666e13535573414dc9ae6d5f2429caa2a3cac4a8954496b7312a3c8b558d6e3f03))
(br 131
(br 71
(k 6 10 0x829bc275625a90552a5c4baeca38de3ca5f0f0a10deb5458379ad1f42d463248296b45998a12d4c95d93322cbb87be42ed25af8a516252a2d6a276bdd1c6f09722d628116235a961f03)
(br 135
(k 6 8 0x7cac4812a4a525e8e895a09337cdbca3a662ee429fa073714a378a51bd2a2351d408a52055247606b9)
(k 7 11 0xb11bca525a98dec8f8aea3262287418fccc46a0a6a91f23f2f4591f26f474bc82a554a2e4a53542b9055063e8b3784722437a5f3740c848287e28d058f91d2949996a44c14d53789ccfc449bc50cdd021f51f0fa81266d564aa4409422c482a94813249e2d4a342d33378a0cb496ca4d51aabb1ab338fbe4234de6493f4be6f03)))
(k 7 9 0x9d2aca1a3e9fae4a391d899358f937172c1a088d47458a3a8f8aa2c2c67e908a52057247d564fc32a2e6ea90da5a99a3e92147d6713da3c4d3a558a098c4aa828b9bbe4b19562e716141c5d9e66485192c741141b1c942db59506cea3cce6f03))))
(br 92
(br 131
(k 7 10 0x2549f1064aa2cbb12e4fc0ca3a570b12a4590e2ed528583fd3ebb42d1e22f33046a7c46a3d7721a1cdc8595209f5d9168d0ea529764693aa990c1427d1a3d84fa35761764e63f1d8190322c9f2ed530f)
(br 135
(k 7 12 0x548612a51639a7c459479d93f45e16971334b9474595650515859764fe424fc8593f45577174f89f2968d8bba1a173f11a85a94204e245d0346a5e6e8f106398c145952544a5206c12388d20c8f1524ea245a93a41b05154388b27e8ac0c4593a255055487b22e42834bc7c2352e1164ea5d5313)
(k 7 12 0x5a94252aeca325c20c45a854a608e4aca372b08ac750225d1a234ab9ad042ad462ac834b8a55d91f81c644691651a2e3b9060bb19d1ab517681a2b19117052965da0626a8b40cbb9fcdd1e4851713345962a1112389823d91613d82cce571f44c4a93a40c9547d1a22f4327f1347cf6287332541b5158fc0d5628671464fd4589fa548b5da3c95a7e22d2b2b882cad379988b8fa0d2eff)))
(br 131
(br 133
(k 7 13 0xaf1029f07723e825d9592eeae12e418b527eb7294c67ea393f9bc5c4b882abdaa949579bbe44de7e4793e2548f28c9fb555f2b10625b0559df219aacd365613f3715941a629588f27e6f2d8b92b92ccc4cd3f19256e5b298ba5715)
(k 7 11 0x5b2568fa668b12e9093f0f22e4149595abc8ba4296a5212b1727e6ebb1462a28b117172a32b5788ba3c26f217fa7d764dc8092abb1769f81a34354f6408de20b3f4adfe4590e1ac1ad1687a045dbfd3e4a425cee41917a893fa1cb496a0b2b1068b2ed5ea9))
(br 135
(br 137
(k 5 7 0xbb1f23e51e33abc4fe3647a1c3fcc13892d8c89b93b357c95297)
(br 143
(k 6 8 0x52a045da3c7c93d55952571567c8894f5022a66a8710b7c90b2ac7b23d0eaf1764651608b4ac2c5892a717ca062753b1f30b1ed0697)
(k 7 11 0x854544accc57d2c3355eab1ab0b0e264a6abb0e657a1c4a9254c51545a165d915909f34725e4a933a5a165d919116712ee4242c4a9c5f2970559528b14a734f838a3222d534b4eca0c2d2e233031ff352063348d4fcc48590b235773f13e2ae064a916a53e4389034863211c962c61622c715da5d1f37)))
(br 87
(br 127
(k 7 11 0x14b15c5484ad2e33470a99991b4b6971708ba56669709694199c5c506b699c855645e5656ca3cac294c14acd6371f1562a696305152b91b8fc4c4a94b8c91d243194b8b146c3cd2e2e334fd22a478988b46d3314a3d91ba3cd52b25697039952ab99c5e3e83232256a1c048fa0d138b87711b170c28ba947e9165da5d2a8f)
(br 139
(br 137
(k 6 11 0x972a4bb06aa52772de5fadd2c2d6524e9124d5292354a60c244badefd16f1ee9655977213e45bd165be964d51d2c32d859773f)
(k 7 12 0x7342d5b12a46653331fb1b0f651d330f25755d2c7e94b94a5c504959e82fccd1b58838ac4389098c9e69683051d5796a7f0b4adaa4853f0e6979488cbf44863228f0b96d8c8c9f25060333558fd13a6accc274d599cac17d152a666ab1627e9419fc2d071f0974a9568c852c24f94569612a9a8af4b8d9150a6bb1568ccac9fc2e3e112ab20241b25192024a8a57ea428ad8d3f094ddd094fd1585d2e868f))
(k 7 12 0x146952044aa331b0f6d519a409aa174e6831f228d0b1edaa1f34d19a7ecd6375f19285a0a4166a4164242df2ab14126a9ec6c2a6573323695cfe0a46ca6c1632153197ed9c484f9458f944ea6464d54a6561ec4563254cac89c8485992f98d89a9ab213e6c6454fd2370b9fd1c85a361ec8ac84f9559051f3771f30b1827caac275527b418ab1ed1e8711ead87ca3d764fcf98593f4cc22d1f6f4a65697)))
(br 127
(k 7 13 0x2668b0be8aa8cbb0a54c66f030ee50e2e9b9465dcfc8d8a1c5d37999378192126e8b5d99c4dd564665627e8f20d1647e3654ca0a329bc5c24296cd5194fe6e8f5da7c23c969d54a22f4338822e568b91712a90cad13a3ab74b23a2571f4dd1f038c88ba332b2071f44dfa22d3312b3744d1f13395a268f916775488b2327ea3d7697)
(k 6 9 0x5da3d1b2ac4de36819522ac44a3d764bcd48ca6e9f8459573781895cde364ba045d84ac6c979585da3497c2d2b9b9032ee32a5)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part86 : ClosedState 218 (0x6001000000800000000000000000000, 0x2000000000000000000000021ffebae0a0000000000000000000000) :=
(br 124
(br 131
(k 6 11 0xa3c85134149ea4e24f3d98a3f231279182a60b1f1519ecc61ec9052a7663121b1a467745e3e45cd69704f663234692e5ad14989422864e23e98942a54bca48792e49ca94c93e45d928f)
(br 139
(k 7 13 0x91ac71f2369ed3c255aa47abd1327a4c455a8eac8a53067b1f18252ab34f96856aacb532464a368206ad6e7b4f878c989d44529929196b0d7239e823e7aa2a4ac927a50c8e27271422628d4b59221d132274f14f32663459184b52b314861ea9)
(br 147
(k 7 13 0xa6a54649568aa074129aa9c3c51d4d96961506523249f47925534a8a832d235aa55c141aa54daea23568e306a69d8d52ac8d828ab35683210a53252d5592d949332a260c15ab3d08d2a61e2b64628b15424919ab0f28b039ed3c6a860c3cc912a5295a46aae3e2ad4313)
(br 135
(k 7 12 0x1352d52d2343f890a62ad4d91a2671f2a33153e5aa526690a7244e6a98a5a2628d54a645292a5096a46a7c5496a254a944d1a25446aa5322a53e8f2a69d8af12d4ab266a325524b51b4cd3b15a388714aabd1a32464aa4a3852a7e762555e8dad889294952a42832d14b519ea369e2a41c4893b9168d89b54254a8cf69e1dc8b8995b26a9ed3c9a8a13b917133f88744d1aab)
(k 7 12 0xa927c8d26aa3a5246a944c92d4cd5246b544a8c64693e4b44e65a8d52a844791a4b52952ad441454cb5aa2d49522a9aa268d1514d60b2d8db249691e23499c15aa9711a82a5a40e5323246968ad2d4a53249ea0a89cd4fe113afc8c82a448714248913afa951aab)))))
(br 129
(br 100
(k 6 10 0x21ea52d4a90ce3d8774d4a9153273687fc64438ae3dc9cfa46c50bfc54c3d1a9511f284a946a8c8ca1e26a949b63e4650f47cfb05)
(br 82
(k 7 12 0x29eff41c9aa531f23e4f883370fa9caa22ae630f1428794f47c18e3f370c70f9a9360878fa1eab7ed6450a4e9a9364f91a475359189abfcb911aab8791f4ce33211fe4f89f9b921404a14688fa6e8cbfd2e1ec8d55850bfcab87a543e92e9193e4a9234648d9b927544144fe46a84a89f61e544369328e9fc4fa3a9b2363f05)
(k 7 11 0x17290ad426ab98796a14f5063e50ae64641c87a2a83a46b920e8f90a34465fe4cd3723e3e284b9ad90f4dc5cc7e464649b255830515a5aa423fd150d68fc8c91ad4a125498a3f21468954647f1428d82aacae98230642828da4a5053052a2548d9a8283294d52a51a85fa46c3fd0f23d1a0f25f55a555a4850f4155299)))
(br 84
(k 7 11 0x83c84348fa4390a8d1422466d5a86f3e81f6928f90b2341d1b050894a946a890748836c3c57c8c91c1e422360ad51138f9314062e4b4871f483aceaf908951231f65a57c861e26f2141e0a9911e20298c56a641d316a9312668ac1c4a9b51a48d310d243cf69512a3da366ac9)
(br 79
(br 154
(k 7 10 0x1224293290b5495172a506d11b7fa1e5f4a92343c2e8db212554aa11425293129452a630f22e93a1e4de37239e8a8aaf0f48c48d377fd6e428d06d5586d508428ee3d8daa14a92356d491b4732e436a854a28a50c8c526f25ca951b05)
(br 139
(k 7 11 0x2d487a4627aa17ea649ba1e56d2d4642e6423f6673712a56e430f7f8891b43497321378a2c9d5f2552191a344293291a424a923173212551ad511624e7ec8c469fb37509275a88d48632232ff27a35519236634f2327ecde1ea5)
(k 7 11 0x13b48c9da37190d58c846d46673727aab8b9918b99d860a63514666f0f14243ca160a623054591c9c3060a6a85cc551a21f59266183374cd2d39973054a54b1f15523d6a08d47c9d420a1a0a0b27af93749e1e21ea52e419d3638ad42e6be8d0b993a864707)))
(br 69
(br 144
(k 7 12 0x1fe83d2d050d337142329ff0f23e284ff3513725dfe25e3e87a6c4de3e0edfe47cb90d2ffbca349695a4b51a82c64528b1a6689bfd0f20a87c1d1ad511e1428d1195291b137fa1e4a5352671941452a363eab)
(k 7 10 0x2aca5a6e98a3447d0efd0a1529356491a23e3fa32a514a8d11ac93c94c918c62944bc7d075151a12230a943fa3ec92d46a94b0f439ac3fd372ad4a469371834b9a8c18c8d52acaf23e122845291ac925c8faadfb13))
(br 144
(k 7 10 0x6910734a349aa0a4d436a0ed54141edaa358fb234687f9f46d1ed350fe3ea3542990f60c6ff0da8c86196b552e1f45d12993a327b508ff1b52d4148fca41ca5234b551aa515a969125095349c8ca46d53886d47c35bfc968f236c3c8287b1adfe87942a521d1aab)
(k 7 11 0x1a4712841c487112694691f23d56d507f2bca0a031f2630f4687ec7c8f559273f43dcd5429918291a2618236a1c699a83491e6d22447d82878c84941d3121c7d22a84a37012851ac90f623e3f8fad51ed2e1ad1f1f444a4f532326964848bf556464878fe839ed424041566d3b8fe3da851aa5)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part87 : ClosedState 218 (0x6001000000000000000000000000000, 0x2000000000000000000000021ffebae0a0800000000000000000000) :=
(br 79
(br 77
(br 131
(k 7 11 0x234a10f20f3218292a7c962b511e5cc3c214c14966e414c15c9aaa524e99850d753312d94972b5ab9335152911ad52785c9ab27a085264f290914048b46b55f22e4d581c8c5dcaa91650dad5b9084694260c9e46ff)
(br 127
(k 7 11 0xa9244991f499a944291e49d324768249e662548514a7d1829aa661e79091a2d724854a8d099a83214694a4d52130448e069092196cce0a1d4993c8a558a84878a149e3a48485529199188cc8ca581ad45096a232792025cc14de20b35918a0ad7214cc469425a9822646f13252a34a133c0e6e265334f44cc9982cd49890557983219387d2644ca3490ad50f1f)
(k 6 9 0x16b4d5313044d4a59b9cc425214696225582b911a49c668f25a963374992d1dc17c77a09233737a3c919190b99ac143bc8e3e46e1eaf)))
(br 71
(br 131
(k 6 9 0x485411f29088da094342d219ba847c8e22e51b0f0a185d645a87343d0548471468858e29523542930e2828469532145d42ff)
(k 7 11 0x119255052342fa762d50f3f4543e4e63e484c84909bc7ca4c4c88da8a5b3593866cd52110b2fcfc2a99a4c95246a266ea108daf9355585cab2a1109a7a7f351275ca4e1e2c5358c83786f2d0df198f8910b543cfc2649150a266f1726a9090e25499d05198b846a8448517a892145d1d9a91d1436b93cfc2652a46cc66eff))
(br 131
(k 7 10 0x12271153252424a89138c9c499439197c828adcb62e2434349e461fca94942465a99c5e6e7311a2476b4cc4ad064e549372a62eff16a38a1612a4994a9741442d2a66a842e8e282a34ee11a952c4cd282b512a66c3c2a48d90c14a6b9)
(br 92
(k 7 10 0x4ec1e54a8a86f48583270715aa1c7e8e21bc8b46a5c9a9423f52e4cd2111a90a5cde2428d1fac11c516ff10e40c9eccd217f935a0933486323fc81a668b58e46504a1c8e7f170ce6092233495294f24b85592f37243191aa46c8c2a48d919218ca962e2249111251b34a522e38a34de77)
(k 7 10 0x485331824d52199c9c3e92a466422966a9719a5292f1713352a6e4ce4e2822a667371832790875224a58b8ec2362eab0fa4c88d10cf911aa58b9cc9b88797491308fa1fb234de2e15e3d873353e4298e7171bd5677)))))
(br 87
(br 77
(k 6 10 0x368fa87a644c9128d08d58a5c3fd2383846c3c23e3e1c5fe9748d6221f074ca2c9199287923324d506343e4e990e69388d25daa649be3e132649268f11a6488d4bb560ef90fa5087d64962a9)
(br 124
(k 6 10 0x2948d0534aaac9ea3a2ad1b131564c91722f1346a3c2351f0714248daa49d1f24e90a3e4d6370f2862624e4692ed58384aa648d11a970ba36a851ead)
(br 84
(k 5 7 0x950a637a34a1226ad08d5599250a3c91a2e6494307)
(br 139
(k 6 10 0x404ad162b912e35646224a50ba8b14d569524648d56568ab2471f28572142ab4ac4c50992486470712e43d32588712c4b9558b1648ab0b18788d2c63f1541c1e45d1f471184b146a5d2a8f)
(k 7 12 0x414234b18ac3c5591aa990e21cab3b8b14b824e83154fd239393f25dff1316243d054654a4695622a8f21d331f0714b8b1508a0c3d2346c1c529aa2f88ad1c2a33fa3c4d1e25dfe11a2354a2e5627709758a3e3e2e50f2843fd427f10f48d7250a360e8b)))))
(br 127
(br 84
(k 7 11 0x47d0f3548fa0a1bd56b91aa4c8fa4c4fd1f592294b10a52c6431f5aa6c254b120a5464281c9c5aa0a64956870b18c993178f8a13248b90f4c9933f1aa899b88ead505324a89133751d170b13267f158984863a58ad4a13260e8f)
(br 129
(k 7 12 0x294ad14a46ae45d5638b8fa951324694a37a2c5295625cab56a1c4a9054ca665a9162d4713793356e4620ac122458c8cc90a5878b191923255935d25290921a990fb0a8f330a545a7eb59b8294b190ccc91a2c46516b51623e8a53696a48d4745c7d2e9b1379084c91b375097210f1f4d8569fa9926eab09758a6d164548ccc4298fa5a9169724e988611c45aac4ab4bcdd2a8f)
(br 139
(k 7 11 0x4dc7e8d52948d369353f6671f41c14a294df1f41cd68b12e4c9192942363e974582672345c7d72871429f8fd8a8f62c4ab0fd99c7d134b92d16a50c85318384aa848cad48ca5c4bb54509fa99162c9097455212e5374ce3e89aad168f)
(k 7 12 0xb11f49911541e3eb52ac8392d27eb14d8a53e96a9726649d198a8b5a53414cc9ac4e7e49e0e8f2262e4d627e99a728ccdd2343c588a53ea3eb54d88d4648c91b1341c3e91a4de3a304ad1c5624fd3326f076aa6d2e26d1912e2e60ed52624b8a12d46f43d36992ad1e8b))))
(br 131
(br 71
(k 7 12 0x9393626cfb0f14282a1ef9056a84fe284973e61643ca10ea972d5368b0fe38885975422165d5a87b45cb921c7d46a5407d3fa5c3e92a8d5689723536d50ba7c885ad43da346691f8b85d3348d81a852a19aa10f6711f30b20687a6d16990b946942a91374a93240c3fa169523aa912ab15a84caa4f98288d1625a9aaf908d569422c5370316aa987a4c859325488d7c83eaa536c9)
(k 7 14 0x11708b40d4a9b0e22450b49e3e12aa52068ba4cfe48c1fa4aa54d85f28464a6c4a95a4d9fcaf2910f5052393a163f87f247173591f50c6b48d0f3b94151d232c60612c3097c309ad2a43d162063267f0905721e067d16252a2d36d523e0f282a9536468a520b432850f14b1f4582c5363551d46c3c9196b1f81a2eb9))
(k 6 9 0x7706f3b916ab23a4c962a11625296a2d52a1ad16b91624fcda285f23245aac4ab4a8b91325f06f2f9c5168f0b13891a2c45c956a54a845aadf31316222cc94788d474998a19296b031164aac5729b)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part88 : ClosedState 218 (0x812001000004000000000000000000000, 0x2000000000000000000000025ffe924000000000000000000000000) :=
(br 106
(br 93
(k 7 11 0x11747c9d8a793d4493a134109922d0e2659a22d2b311362354a4593266a132113253a12a18910f2a54d95e4c53d93890a4ea72bc98a432d2430946c8c3f92d14a57a9d0993871485132624855138c24a52269146921504a8a424854a45cf4f30f12590a02b5)
(k 7 12 0x44c84a4a2bc973b24266a266b2265788f529329dacc0a790a4ac93f921335524c509263214689994f3d4954b939ec25d1a3fa2c25c92ced27166cd9683c95e89c95930b18e18e4cc9e5a81846943314a52121266a4f2d1262bd27a0a6653cf61e1134264b2115ea14056acf))
(br 146
(br 99
(k 6 9 0x10913b8493b529fc84880c9d4b2f0b322d4a25aa54884ca4e5babd13a0a8425d7654c8c9083fc9cb711f0b578a712e4795f0b5293b2de12c9)
(k 7 14 0x25c9fa630307326d2e4acfe81c251311eaf0c99baf42c4a393a6649cb17b82748f3fa5f2796a06578b749c939ef1314d2de2250c2442cb7a08b350a52af5a84c54108f1f4a1a0dbd3a11ea31cc28d3695c266f2724e84ccc98c0c8f8fa988772a542af64b3cbb))
(br 90
(k 6 8 0x93ca459a52cd424849014a59ab7142bb0b39b937525014992b556223dc9bd2d2b0d2888a922602cd5b9771d)
(br 142
(br 145
(k 6 10 0x1ec578cd2beaa1ecb352a649087bc4c834696e8b27655693090f6938a52151a54a9c5ba749396f37)
(k 7 10 0x14eb74c4458bb0bb3cadd4e4a5313ad949e893212bb131a7ade52142a9444b763d549fa4e94899424a75d84594984a345dc9c46a9d8ea5159444b704baed265bca6aa0e65da352708b235764064ea122e4c54e80927a4a5c14ebba1a932952cb49d88b508a1946a54695252e4e0fea513659696554a7adc3ca15b927265092aa26d4e84c3d9f37))
(k 7 12 0x14b42527212cf2aa2168490b9d90929e4e9712e51b254ac72525d9336385892f4c976751762648b4dc3fa4f494058ea52565a2dc5ba9452914529096796e6f1212c6aa7d12a0bb63cb54a177212c6aa998784dadc1bd1eb30fa8bb1c99a4248613551093fa949518e4e88f2254a4acb592cd)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part89 : ClosedState 218 (0x10802001000004000000000000000000000, 0x2000000000000000000000035ffe924000000000000000000000000) :=
(br 102
(br 90
(k 6 8 0x1729f2a447acc4a5462e4ff57cac5cc0c8189545d034caec47838a4a994586d1fe69494a2c053e1453ac0552b7)
(br 100
(k 7 12 0x28caf13223c59cde4b2113b0313a4793213d4aa2b0945c254f699a1825663151663da42818a688a7b294994ac964e2631513325548991331507f2bea6a8c9616c7047b1c47acca6aa64a25c9926e2ab7)
(k 7 12 0x485069f22a92aa492a8a94acc1be163f91d42c8b5b88b14a92c85622024a9bc5f20c8b4f854cc48f4cb1c49445933434c48f639661fd2abb2565d827e4f312128b93f432cd8f232862e60609d4dc0ca95b909297255993b2cc98a7626686549ed8e31c63a5d770f)))
(br 138
(br 90
(k 5 9 0x152d3057c859e49d4b4257669d1490ca41a73d8b8bb22c9f1a73d90bfc27ca92559eb9)
(br 100
(k 7 11 0xaf42452a1254b4c468a769a164b533264a79392d9d9272632b4ed0b4855e294468b3b3a549da8cb184b1c40ca910963a56aa8786d2556290ca45399e485334c5a629d6e34eb6254a327ea92f6764fc9dcf457d9c9faa463953213d8a92aaa0c8536ff)
(br 135
(k 6 10 0x8b26c9ea4ed308b3c84fd17212c5a629d2540d9e1a646c0d76b920690ca429d25528a91728d4a927234a52e56252d3f2965dc9e42c7)
(k 7 14 0x1259390b5e5439da9491176555432ab4d63bfd29067ae6062e57a3fcb9173031fe52cadd0572bd14ac79e92931c9f93f7fa2c7f98f41252a727e63917a29915b55b2c69fab75f2d7552b7417fcf4a298f250bd3c8399133d468bd17b3da0ae64221690b1c54b3c5c8ff2eaf5463fc7f9324588b29cb2c719e9fc0c6395531dfe0ff4ce7a8d50573210cf5caf562d3))))
(br 142
(br 90
(k 6 11 0x5bd4cb90ff23d035d88994e38aec3891b3d40d6e8b0b94ac85a7a9b91e5cc859e9f1a6226b740d7633c6522642a92429b976b3)
(br 146
(k 6 9 0xbb0a981b1c459ee678b940d7652d3d63c3c91a4e28b3d9d90f2a42b769a2af6a6aec6487a4e24f53638b149ca2bdc7baa4c79f8a5cf5279589fbdc95a7f4b28aa585ed2e569fcf606d3)
(br 162
(k 7 12 0x1131766798ead8add06a32118f03176c28a1b1d5b84a7f2d13f5755142d8e575415e893c854b818a354b4c2bd4ba19665d8b381a9e31cbd16b9bc25a73d1032a5a70117a7b94f276a5d06061eea5c9ebb19)
(br 82
(k 7 16 0x9097ad31321764592e9ea632317646c3c9ea6245847a2e56d32ba5da7719538a1a9e9ea632314353e5b1989a02c70d393a1e5561221ec721ebb34e7e1a72d27b099587f2ccbb34c69de4639a631cb332c2469cf6433716e5d890a7abd31da608b89cb632ff081a42a7425a64853d4c61e4850921f5d46898d7632b9)
(k 7 11 0xcf30420d5e4d8af304bd69d4c9693656d4b67927234974fd762a4bd69cdc8c8486babd69bfc69a5a959069b8b1264ca4852d5751a20d1329cd3465fe2f48d2643dd06899d55ec70c75d92b27aa5c0caaa5a5ae7b21539034fd2da792309963cb4698c796a1f310f744e6296c66bb65)))))
(br 150
(br 90
(k 5 11 0xd32262ddfe3fda6608cf4a8cf3fd5233d3f2119e69cac4245ba32ff5d9a71721295976b3)
(k 7 15 0x122c7176ff24e69a324f93144c98a66169b9fea51a634d624f9214fd4f9b8990f6a713225d4e4f89985a958f550b79e933505a617689cc4b38b947167175ad7110bb8d56434519e24ecf34cad97669cfd1717652cbb5b9a7219b8bb15ea942cb79220a73c9226b23d31528af1669ea4258a95922bd09699fc9fa5680ade548c985a541e54a89a2f19638a5b1c57aecd3176639a72118e69cfe8b25))
(br 105
(k 7 10 0xcf4fc8f2427bc7ca9a16639521774152e42af1722ee8a52cbb9f8b928e56282b9464226a7455e8b94dd4514e67ac4f781899d2c58c0d1963c9c3dc58d147f6393f54c7f21649e97452c57a8b93f3dd4b81cc40f68f3f8ada9693d4c67ac60624e23d3623d5f53172b15e858cad8f09)
(k 7 11 0xbb26684a26c72664ccbb9389db1c3c95e15e8363ccea6514639772719e5dae6068bc6417257a2cf27b8296327b22d8e14b93c8493c0d9e464b74fc9ec0c5ba4f21252263035c98e975dc3c8595247d092e53e5990995854ae6062429fc4d092e576b5226849279b9092be568189b2a49baf56e43d091fc9894a49d0384cdd295987b2123fa32af0809ecb193a3285a958ec9))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part90 : ClosedState 218 (0x902001000004000000000000000000000, 0x2000000000000000000010035ffe924000000000000000000000000) :=
(br 100
(br 106
(k 6 10 0x3fc53a6c4dc0c2bc69a0e561337fb4cd6232831197f9ac95a9c3dd32af24292a568ca828f3d8af85b1c49e563d8d61ecaf3fa16b3)
(br 138
(k 7 9 0x9b1cca317a598bd4dadc264a94db4c23d465784caf4a94d8a32bca58992d67b21679332645ecec9b5bbfc5999a1bc99578a7232a53347fa4296a5f5b358a5334af53454cbe5628c53bfc93a32a5146af0c284b34f6c7)
(k 7 13 0x48452a4ec72dc5057a26c84b352a4aca31ccff2329191949e5e85b1d4a25634e7ea92cd6b2d051af6122f4a95b84ac25a62a47f1cd032a695a1617a5492b2b4847393b3c84b4e6e2a4954e90b1664b6172725e4be62af0ae97854d35233d93324f3785b344652b97c258f25)))
(br 94
(br 105
(br 127
(k 6 10 0x9723d1a99a7f212ba2ee2e99a4f3d131b2921a6a7a4f6d28cc548a927455462644f62a8d90c749093d8a85d9a52b2d)
(k 7 11 0x96c9428d8f1511e235eed51ee478a33dc378d67ba3e4a23d2a49c7bc75aa910cf25e3a0ff211038ea4ef70fa37922976a87b9bc3f9529347a6c5190b4a9234643888d909259388f49612956aabc466427b8af25c8b9e90325498da44288f49ebaa6c644b91e93d064a13645a3d1f11b211255067e24d1ea38e91911a9514724e828ca8e2ab9))
(k 7 12 0x3fc9092aaf1fea31726a9830320657adc48e128ea267fa963fc8545b1c7b94a3dcbb2bc7bae4c79284f642ff2e47fb1e2a6a8b7212ff31cb92954118f2524e8c8a1aec8b63b564623a85a5ea511d90a26b709b9f916485135bbfc456264890b4251d24b2744d4a1472b16e8b25ebb7fb1e5a97093bfcb9919213dccf968694dd094a8b71218cbfcb98a8af4643493340d211274855f3d91aedaa8d))
(br 106
(br 105
(k 7 10 0xf69726c23d36b524e9ba4648d179eaec4794e40c479fe23537215d88d1e4f75ca2c49a464da124248b265fe818ff2be2e2bccf08b46cc49084d9be8a5654192c7c3a8de45a3d72952460f68f22c50e46999092a49d23265221b437a472111e95578752bc6b22dfec7)
(br 99
(k 6 9 0x50d0b0ff27166508af44cf74268612fa1aecb32864f231fe25e8aa4293bfc4aabd3e12abb12a8b12a4954d369e422889a2c7990a854b19)
(k 7 11 0x49a46b512752d235a92357cac951235a90b4ad4724d410b593c8c8490990c655eb303dd2691a7d6a4646692743ad5670308b132b390a2e4bd1f818ff21c92a12459098ba06a510e938c903115515172114a5394545a544aa66262a6a2e4281c8d1a24c26c6b4b9215389947a2c26d2691acd6abb)))
(br 82
(k 7 12 0xa49ee16663c264e31c46aec5dade431d216938c73dd9e5d8b72ee432518e7f863c247f899424b31ee8b63a843fd3e5ca5681a363a31c9592c8c12e5b8e73711aff25576598a4c2484a4a4856e85d3493a9e848494a321a6a858f2d12f63a4231cb94864a3dd094b48b8c7819b46393d44c93d9581a2d263b19)
(br 76
(k 7 14 0x34c34d5ec71797f976242489215da2c4ad434b4af3fe427bb1c9ba5a46aa5a74519e698af6395226d2a34c5d8c7918819eec7699b4a0aa63b251fe5b98e31e8212ac796c54a2897a4e69d162a92903123819ccff2bc478b74d85496f1739843936a97faec549032a53657b4e3ab5)
(k 7 12 0x2cc5aaa44997291c0c398be3e94220caf67b1c1bd1e8189b54b4c2d59a698a16384558f1318ef716acda48f716acd5492d2d491923212d350d6642b718e48c42cbb63a4254add2e17291c0c47b1c53a12969eeb7699a4548b9679036992b9688183fcdcd32e6428b26e96a463fd6a4de267baa45da4622a7d29c1845528aa0c0c5ccad1e35ad552cf08f1732367a7e3a8d))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part91 : ClosedState 218 (0x40802001000004000000000000000000000, 0x2000000000000000000010135ffe924000000000000000000000000) :=
(br 105
(br 92
(k 7 11 0x2334d11a5ac75594a43a8756a88f22c9b5e91b412066796e2530330445c854a0f685a621fe8b1ee429726290a3d7a791593ca329096553d5915e47a4e82232c752a8c4691f42cacc84504c3315e86f2429891a8ca5c98b1c8f52a543d897519264a84a97a974d8c72dc38cc6121372f0e68ca831f3fc52a16c70eeb745845adc45b1c931fea33e84be2e4be5653e064648d90a2c4689381a6d4eb1)
(br 127
(br 99
(k 6 10 0x1bc7d05f37d6c1f6b6b70b11dcfaa315590a82b39211f441abeb61f4be7b2965ad419f941a187198a5290a5e2c52f12a535212fa96668b)
(k 7 11 0x1411844d83491a8f5d88f57a6449ad44cd36478a5608995a9412951f4cd6e8b24e99a32132c947662324b7193319faa42ecaf176b722ce25652f26d9226c976083faec975892f08baea6498858a4d59aacce42bd0f6254c145838839ac54b41a2d6e5787f25d7717))
(br 77
(k 6 9 0x3546f14e47a9430464cc652264b12941de4f2990a54264a75a86ac84485ab3164aa452962648c94b8c96a898d1ca547c0c51549988b2d252513345908a093149e33210fe4bac5aabd)
(br 87
(k 7 10 0xc915998a3ad50bb2911a6ad14478f629d772f106468794c921499255249925e51cc43c9525151228b49495332147af4a0a4a8c867d2c99d6c67cac9e42d2b29e5e23c8d22447a9546c717a29559638bb2d50f94852b1c5dca66223cbd31e8295)
(br 82
(k 7 11 0x8494eb14848f176d51296091f4bd292ed2e478b111e94c856e8b18253d2529e5e25c42cbe8b11a45a9d62324a4c2c46916c1116b1519192332529c50c7642c710b324e61825dca54e28cbb29d9e28c0b28d42cbe8b0d645a9d8e25b0b32429c93a65932147a5485946458a3256629090b4742fa3a93c851ebd)
(k 6 8 0x94cad2f0bb97c5c4c9623252e3251e9516e8ba4e254b19592b97b1c95a5e589aa3562e23d7a504a1116b15ac58add8e7d))))))
(br 93
(br 90
(k 6 10 0x3fc459fe9914724cff4591d49e1e22e32d527f2916e9fa4e22d3f8e9fe355722350b2dd172e5032925caa4a3411fea1)
(br 135
(k 6 10 0xa788f9da7eb327e978a59d92f8e99b032829fc844696e5289fa5d32538a52dd16c71624988b242a731d4ab918e5ea82908a0c864e8c8bd27e81d0498c851a24f2112152c64f2d5)
(br 140
(k 7 11 0xd53fca91730331c3fcb7639414ce07090a52dcff90a06242ff63a2c63a06116ff294b790a9c2dd36262d5579fe35572484c12c54a31c4898e7faf438a42d524260a94fa50481b545e9aa89848ff354a553a5c8490952884b1ca97f8a920652a2e52a1)
(k 6 11 0x5055916289adc425624fe62a514d6397aff19a2c46b4bd4a4c5fe8b8aec95495984dc94a75eb548b89959aab290cd2a6b2227092456e5c485a9b495288996654d251794893d251316f172a5fea1))))
(br 99
(br 100
(k 7 11 0x4ec4bcfc54a324cca79da8ca0a9228e7e7b2429892e1fd66518b328cb12865a60a9430a1e227214c52992a2e11e7b4c86acc46aa2e859429996b34479661a48d4192511a47d04f608351a343da24de2427b11a47a8d4e1c48f17d2111e3dacd32af0a15892a12b2746546598d511ab74654314e379475b358b1234d545d2f4a6564644ba549da533127a98a32add04f709)
(br 135
(k 6 8 0x29c6a9bc66adc234fa4c86b3356e5b19e5b94a2c4b7294d6b327649e5a57890a354a7b0b1484952951a4eca74ce32262b14856e8b)
(br 140
(k 7 11 0x12942c9524445a16b115d16e52c113144d1721182536124ed1345a5c979629087f484aec2e2644d66a125aad8a7284971aa4257a58a0e76355412c5213d97153498b55414a4b115d97a832145bfc5895e44cb1848a0c4ca1a672129a85ac516b7)
(k 7 12 0x4ed0944ccd1666f0b358982a0a62354b127e16262cd17b1354d64a090b48962b710b58889c2d8216ca492a89c2e62a50a19ec8b6a8a4d5652a6bfc16e266686d588d5294b1265662c546060d25fe52d0c89ab22274952c2d16a1))))
(br 91
(k 7 10 0x14287acc2cca99da5703131137292cca9253218784f5171d4a56acd08712e9b0ff09598cd13666acc42d9aa9949fec91458984594f1922745988a511945abc35a6d45909192270f48898a43191174b95e4db25fe22d13117212164c49e92341459414c62690c6572bd)
(k 7 13 0xc91924b652a30f627727858992d5196aabc7f893354ff5790914e84bfd464247f09b51889a6d5eff64af44d8a32bc99a6dfe19a54ccd41948579825cc9ca2c94a0a633314657a9e322cc4fb0449d663d86aace16af5ac842865a15f2964cac4a58229cb9304a09459d9726ac263219b43465930312529ca1a32af14a795ae4250519818a096281cee520de499ed722bc97a8f210de5eae5370f)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part92 : ClosedState 218 (0x802001000004000000000000000000000, 0x2000000000000000000050135ffe924000000000000000000000000) :=
(br 106
(br 89
(k 7 11 0x1215dc3c526462ee42b53242be4654541484a6cc61e6496b432425464a12644aec98a93234b94949494949919c56a4ed932707f2f64625d231c56a64a6ca1a4e8ba5e64a4620cc925d62243376568216243a5cb513b879764ee06cfa3825d634929a92c86a319)
(br 93
(br 90
(k 3 3 0x26429e4271)
(br 70
(k 6 10 0x2fa98a6469232a49722a2a734d348c9131129531c898d6bd988a52bc6928a246a7a6cc47fafaa089506991a9e9a96c66426125e63aa215e9f92c5d3fc29e9a69909c448d13639238187944d7a91)
(k 7 12 0x1194592b212f49192d48ce243c4ed8e7fa885d2244be9323131919254ac84a4a66bd2ab03938c71c51740ca0c845e8ff15f4590c8c898c92140c2c4915e92f81c8d36971363c8fe18d2e5391e29cee25c8f4583ca44b12b2a2a9a2c479a4899988791a633215e8ff2bc4a932a78b92f33c90a3e06d3)))
(br 99
(br 69
(k 6 10 0x28691a564ae5ed306b389228d1214c4998fe97c95a65053146984479fe9787d3892f0e29546a5ccd1621076f3092f19)
(k 7 12 0x2424a8e23e8ef232624aa4e90a4ac924f0f2464a9494c429caf91a1e71186428d0c925d624952d90c64879924ecfe485312427122691468c948cff255131fe3dac4b3a061feb14aa273b8ca0c184e648873538ff1bd2e4b53324699abc7fa5cf61cc97a5c25f2139a4e8f0cf49e4297abe56d3))
(k 7 12 0x4bcff14a46a9c8f232988afa2a4a2bc8f496569525e578b153c5c2949347c0c1ed2e0f2974d858c965629e2e24a97a5e06c911e29d16b52564585f4bc8fb192b9395b1628b7f8348ff5892297099909228f4d83ca4497cc426d2e938c32157af42bd41418cd3dd27358f62353624eb595848921578914db4c92a4298c3c58c657a2f4b51629091a5aa7e06cf))))
(br 102
(k 7 13 0x1551632513252a62116bb24ab724ab358cb413e5b8c752d563a4753249d6d94929988b71764bacc9396ec758c3c48cff42903252bb12395b1e4a18c3daec9bd443fd772711e5da6d4a31c63c9532a113e9494216e4fcdcff4a532b524a4965228cf747a0629438a54958f693c958e40c1d52547acc81a6d6ec9)
(br 146
(br 148
(k 5 10 0xc72ec58adc33ea295951aec8d0f2d48198e5bb2495a6e9789125ea1142b14c58ed3095ac5a695)
(br 142
(k 6 9 0xc7879a68ca444e93e819a65d84bebaa4d64958af22da69963a84679a64f8d35158e12f4559881a8450a32c712fa4a5681b4cdab11230fad306d49c6562bd)
(br 172
(k 7 10 0x24e4e93ea1096c84a152850adc9ba1f2758b1c2ce922dc97908c750aec5b92a4bc7b1423da644a92f4ace64ad2f4ba4eb163b4c6392b534b39092ac918e968611e49b98f2d6999212e5d91e9b58922bd)
(k 7 10 0x1e52d17663869a3cd321244a1242818b74658e18f2d4b84b9b521242bb3c9422e50307325d16c769ac44d9a634f02095349631918f2d908b118f2d98af45ba6e23d2a485665e8b11333dc858e4bc47acc4c6ba4be42c70fa9b98e98af6fac9))))
(br 142
(br 90
(k 5 7 0x33c4ea52b708f5d889264715ba2c0b9909429367a7c5092338a3223d76b3)
(br 170
(br 99
(k 7 12 0x699d450895a8ca72ee464acbb7fa344b5590f6459467bc8cff3aa7c6987f25b2b2ec30bdcea1a6f750adc2b72d154610aa328d3969043d976890ca2aa86429908d43c5dcb64228c35a3451a2d822ecb31ac59916f750a94a283fa8445b4c5b9fe8d2a8ff3288f11e8d5152d528d320ca11436f0e63292d52a5c95c9c8795b91aee4220c39a2c52a5cdab1)
(k 6 9 0x2852691a5681b3c21e733fc47a530369adc94a9643d6f2266e4dcff9f9379192981aec4e9498c9292751940d426089726f2923d76b3))
(br 162
(k 6 12 0x16b56d5f063d0eb72315d17b4ba184592e818f75eac521bc85891f2b50eb6d328618f2f25f4369d445e982a894352c5da973790cf45f49eaccb39663fef2bd588b3d6e824eea319)
(k 7 13 0xa0af42dcbd8787fa82bd69cf48196e5d9671917a50e42879513291a564c743cad8c76095b30643375089918e5c966154ca1a64bb1cb356e5ab1244c116e5d9664f445ac58ea1a491718e5c8c72cd2218e91a8dc450982a8d7632a5))))
(k 7 10 0xd311e29b315dbfcaca928c93d98b1c90845b1cff6094d1ec9f98a94a484ddb543286c72dd2e4c54122f4b262a51165792e8f09ebfc8f90a2ebb698a1c8633452925094946a9a25c45966bb1833f45e523fc8f2cd92b5)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part93 : ClosedState 218 (0xc02001000120000000000000000000000, 0x2000000000000000000000025ffe924004000000000000000000000) :=
(br 93
(k 7 12 0x9f25c793542d69c89fa08cd8889f52cfe4e2944e6ba7d25e85936cd90c9426c8588720536976a94a42d9a8b29626e1e0f30b11e43aa44fa1e9b16ba1a823cc9e420ea9b25ca512721e1621d369f9fad49093e49d4aa7)
(br 99
(k 7 14 0x4ad0b21660c9c61a325052b4ec8b5bd743da5630d275b89750497c96162c50b8cc849d8b7958b724cc3858c33daa453926404958f65496e8ca17214e8b742d1628c7b29c812169322cf23dd0b29c9322d42a50cf24cf61165894b4b4ee320f6c32955230c3786f1e48b4b9f437a7616950f61ee4a859162449722c92c750b5b92742d62cd)
(br 97
(k 7 11 0x13b0b58fa6c526fa8e83ea549dac96e2dc6ac74bd8ac2c8590b13aa937a2214a37c2d1e5ba2cb6ac25b85ac7d365ac6f2de172719e4d94929e770f0853b93e438875b92e25c908a99fc44a52dd164e497c84ac96e22d069bcfe16f7)
(br 91
(k 7 11 0x669e44dc3c8793e8597a9729620cb64ee1e5189f23d1f0ba4b16d2e7d1279da564da16608908a24b26d0b3052e27cc14ec9b879bc95a9c95a422f52119a4b94cc19f88fa7f4f12e9b12e877b890a82533061e8b)
(k 7 11 0x52c889532b08b29d7a42d3a668a95063a2da9b50ec72112127319242a9458b5484a9959294bd252829ccad21858cd28490c9536f714e26cde4943da16b529e420a9496825b52e564ac929415ac2c9b7bc9c242794585b22d5216e4e2826f22d370f)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part94 : ClosedState 218 (0xc02001008100000000000000000000000, 0x2000000000000000000000025ffe924024000000000000000000000) :=
(br 80
(k 7 12 0x9313a1267d46d0411e51add3a6694b250f741b0c5392622a3fe672b1833b5ba324b12513e3b91ec39f8812951d8c95229d1abb14a5398225715484c14a94b48c4ea773314d5295d46c55218ca2c92a765052593a2a525258e9274751a4bc5f23c2c4ee47a8c8b24d3a13e58c959b0b)
(br 71
(br 93
(k 4 7 0x7d1d48125ccd2a45889f6194e8d)
(br 133
(k 6 11 0x49dad591a6b711a2553a6f17a4ea2ca4a02276560a6318b725916979f93f8a94d13b2b4fe4ec3053a4a6e5654d95ccc9ca660a9e36829ca552f938a694d4bd395053a5ec9e4325)
(br 69
(k 5 7 0x90bdd3313e3c89c4b94a4e94ca79464e94ed329e8ea264ce7719)
(br 61
(k 7 12 0x485112764694f4ee7e579014eaa4a7a7a152954be4a6792f25ea7a7a9d9994e25f3329e762bcb798692cfe572712593a6626727889154ceb69dc641d4834988d2759e2f48d0c333eb249a7440a96b6d3)
(k 7 11 0x57c9f95f2707341986b713f61861d65415364e8e927476be30e5ed312653986266c35ba324b23a93a5e0a29316e518b74e9f461a089f28c4fa4e4a2a4cf0a93ea349f2dc93c96562829314a611f6765b)))))
(br 179
(br 44
(k 7 11 0x16c8592e2da7c2dcb61bd2514b93cce16931862a52625d3e7b12e3361654aec8587fa75a68b06f498a525cf623461a5d7625c89a745ba16a5459dc2167b216bb2353e16cbb4b92b13a95b4c296570b4597c5896e234a92dd3e33cb727cc32d8972a41f5529f3d8950ff4eb4c4fadd1683)
(k 7 12 0x12a39c2c4e95e7b2568ca1693037c2cbb498a5459e43fd16d32165e986126899866f9fa1e1263da748b4fa5c0bb42cf2a5275262349327446a951613a7b5785d8f645a9437b0d2e7707b4f97629452b4c144b152a35161cc5b22cbb4b97c0e28d378b14988d2a53e2bc9f33d6e47438a34952a497274b60a94eca46315e498a94fcfcf6274af27c3dd3e4badd1683))
(br 197
(k 7 11 0x15b49caf933b8c649ca77611a62333313b273d977012662ee4f410af25ca512e5311aa73d87fc64d3458af85d4cc08d330d5db08959292742cd30a32bda65ba165f152a78089d34d33a0cacb08d3928a2c648d34eb614aa915f2712657b4e56584d3465163fc4fc9ca908b53a357627caf49c535415653f3328aa0cbe1721)
(k 7 15 0x16e8791666ce4959251a692ccc5bc3e92b124e928cd958d31a6939c6bb6122aa99334e5279587b2dc5d144b1468b72a53b411395156e6991329552274f713b2734d0ba99274751551491a265dce6bb012564cd417fa1e97822eb3374bd452d7411c4852b2a0c96da25739257414dc8ecbebe24c4be4a7b2722be8b2b93893a34a95d893a7ca299b2f11a49abe1721)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part95 : ClosedState 218 (0xc02001000100000000000000000000000, 0x2000000000000000000000025ffe92c024000000000000000000000) :=
(br 94
(br 97
(br 71
(k 6 8 0x469ed0b0ae4ea6c4dc3c8584ba94f609e9d244854db4c93a762153685a8c20c792789b34d0a26d2e406168b)
(k 7 12 0x80a945b2667ba6d0b05f90a223dd33878791ec854065e223337fd0c1eda64061642c8b0de52a227b5493f4bd2b42c8597d467d1063b88e22c9b4485190a9b7bc7ca1a56858892453620c4711a4b9067d45a7c4e922428a92448516e1e7b93e194a514a8326687c7c4f8a53b8a527d067d45b3c7fa769384ea6e1e10a9b7b946a7))
(br 105
(k 7 12 0x774fc8327f43579274b893a5c3e926af479ec8fa5e8ea4e4be9e2334f49e662a73349d2192c2c90a3a23d1f1f64e2831f0cf24c6f579455bc9e6611e2435d12e5923d2b2792cac4b93f5063e25c91274a3479012873948541308474af9fc7c42a3e4a9b0a515d1f4d830c7c41a3e3723eff5b890c7c17e876323e9b24250e668fbfd2e28c9717c5bd3c4466690bfc449224290238a6d1e8b)
(br 103
(k 7 13 0x24a2d96e29c7da18b716f278fcac174b73ec2c234fa8f9ec99a463d84ac9c3e8f34395a4c99a829193341a869b09f29ca1abcf623eaf4dc3c11f27958479bd36f714fb589998ca5418a4a4a8ca833343e3e4cca0a02f743c488b7a0a22474ff8c9e47f8714650b2dd5e87a0cfa29c9f1366f1fe833dd1e8b)
(k 7 13 0x10f0f247abc4ad0b27cfa9729c9f9251f4794b87d2668ccec90a7299a8b2b14f28b33464fa92c2d5e830af25cc22744693a9728a8cabcde53a6c2be569f93e27e9720e161ee53a672b26c4bc2e3ea30ff53e66878a0c3d33484f248ca0c84408d424526144911c51a23552528631c53e7d0c68f2988ad8499a4627c8f95ce4b6d0499c444791f58caf3ec868a0fab8a833328af72827fc86328b))))
(br 149
(br 105
(k 7 12 0x5947ca191e4b9868fa7e7d0b13ea029d1aa4ed6445480d2d9e14f2f3e91f1d11da0a42888af30d392d49d282a2a722dd6d3e93b2718667c76022423ed1490c76921ab272831d92aa429452a2cc38f8c3a18a53e8a524c8fa6d9e2665ac7c67926589f55e294732bcc34789eccd412868f99e2944ba429d47b0eb22d55d4e5411864ec0461a836d4f42bccf3e8932a6a547c964e95)
(br 97
(k 7 12 0x2a4a72169f152ad9678590b1428faa486115a691da48566bec3c56db0b222566431f458b716e2dd2f1f51cfc25cd52753e27f4d26d2a1749d5485360260c54aca831fa28b71428f91fb6aa44a96f47d2f437fccc8589123e50a358220c8f4e8b72952e5183ca343c9824ec2c9b23e3049d4f91e73136a34a8a2a4a39a755327)
(k 7 12 0x444a2ccd272665b52d230a129e96379264daa44fa4a1f51a49533859264cd254da542747d0f2812964e1f43ea052324e95578a9095418b7274993312b254dbdc468fa3794391850c84a9a5858982526168fd14a1bfe662466690b3e91f452171d7ba2c4693a2bca326c3e91f256690b3dd331330fa4796246c859b712724e66652d3f90d14a5a668e89d2cb051609cd151692b3552b7)))
(br 144
(br 74
(br 78
(k 6 10 0x10b26e4acf10e519192a52e50c8323d164056124ab0c9c3ea868f99e4f899a7ed325d1f598584bc7d36c3)
(br 62
(k 7 11 0x23c3c8c61e51a9f2825064e2a5ff3f22c3fd1a54a2aa2abc49576a2939273334954a58b4cac8de4694a34c8d5d892b4cf620d162a4d33dc8b43885916a321642d16a510b4591ab14789728c9faed3ec3)
(k 7 10 0x143578f6cf24a7f92e494a56996abb1ee25c8f6984792ed33d847b4d76c30af4d91f23da62ed6a50d1f0b5a1a3ebb2bc52a3ecf14d8f942ff4585d2845da3c2ec8b284c1aea948793e47ac31111e5d92e45bfd868d)))
(br 79
(br 91
(k 5 12 0x11653c747d04bb0e162bd364a4751e4a71c45947c7d45a349d13614db69ff33459374fe4acd)
(br 97
(k 6 11 0x1164dbfd110e2548ba3eb545d854a2c94c2cfa24e9fa530b1123ca6ca98ea941dc731e5763051634a5226e2d8f24baec8b7f90f26c8b88a34b2a825064a50c8323d169d)
(k 7 12 0x49552b514a5ac74528a5282ff8c919284c64fc8b285527d1425b54d3fe6626d0f1d56a3fc8e9fe9b4594e8d2164d93f27f3322d1acd19a127889ec52c2c234f2bb5a8b529491a968fa828ea349d24688b35161e49d26c8b5385dad483274286b288b364acf)))
(br 69
(br 102
(k 6 8 0x26ca11622bd3650a34b6848d1a9b5d88d2a4978a692a855ecf07fccd3726685d0ca6a4b3f2996d52e8ab7)
(br 78
(k 5 7 0x85a4a8f2c492b3c3ea3a7fadc8ca16a18a14d9062dcd350d1926669c2d1ec3)
(br 70
(k 7 12 0x29ccf2dd3f1765babc6191c14af76189b4fd765396e590c3504b55d94e6795e4fd6f1f1865d91f2ed4e5b95e7d2baa094d808cf2dc50b056d9b8cf15e9fd145d9a661cbe931d25e30cb73e869cbd4129b338f942ff)
(k 6 11 0x3fc5ac2ca913f4391e4bd4e5892f4fdaa25dfed310b20c85a3d4a7fb0c8588361adc9b8cf27ed30af3ed14bc8d352ebb2fa489b34d6d1a6619f56a1f4a733ca2a5f4919e5d9528596e609dd4b1d))))
(k 6 9 0x32c748d10b4b91d4da9429caf3da1629492a7492b3536cf15e4ea7e4cc66c9616b712521da65196d4967e2949d4da16c308d4794e26c871f4a711a3ea3da69f95ebb))))
(k 7 12 0x26c8713e3d887a04fa8f0529f5111dd3e22d0e1ec889f51e8d23a7f8ea3e91aa1282a488fd063a9291152b4c2351647493a7301859492232947c80c752542d9ab714a47cba2268fd047fa851a514455428f8fb418e846ca47bab68782edacb78fd06da272a10ba5bd064a2745d504a0d3622c3))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part96 : ClosedState 218 (0x40802001000100000000000000000000000, 0x2000000000000000000000425ffe924004000000000000000000000) :=
(br 140
(br 94
(br 105
(k 6 9 0x4bd4347ca6a8e52d2ca192152d4199a3e1c438cc4b14854b97a2c5291240881a083aa0485295462952a58a6c99858cce9e9794b54e630b)
(br 99
(k 5 7 0x9511eb12267f9319da0c8992a8d28249e9a50d319d85b1ec8b46a16af24a294a32c69b09)
(k 7 13 0xb354c7b1069b42c27c6f29cb324ce2234933dd2c9ea4220cb3a58a5a7a83486668b162898f2505494c5170f131a5b16a787923676489530312f4852e1ed3b939412c54929b21879095184252f474ee06c324aa69252ce82988b32154d9e8ff12e37abc3fd16859e6423fc85ac6af0b392a730f15f27898ff1fe4fc24af09f84a5d46b7)))
(k 7 14 0x90b4c8d162508a112ab0a92b1296a1c058e0c734d872f5145d94e69c9c5da96d0a7aa2c96434d262588a6a84b19288d5750360ca422c79152d390867b0503a086d40e52b5162a69419e893d141f4a14593f411865d83d9365dacab530c4d9762cecb419394b0dabed054592d3449e9a2ccbe9fe9fa0cf642234a791fa0847b0c60b3d259dcf606d5))
(br 90
(br 105
(k 7 12 0x872954e7d14333d1f53a34878d52951e23ca167c746a94a23ca16790eff0bb019d4b4397a3e8b5395f1710e4788f21d42444a522d364a51d44488cac2f292c4696a553c0c24d4e474a547897a068e91a8f284529f50e23ca751aa43051a95)
(br 160
(k 6 11 0x10312a43a2e90aec2ee2ec31169d93e2429f5d921678bb53d7d271768b8c333ca124289c744aa351621c9f0a659b0e7ea91264f4954853e242d54446acf489c748d61a6c27e99dae9aa3a4b0b)
(k 7 13 0x48427f4d2b73927f494f642525831d23a51c8d9ea4ed511333466a844fe92b6c855293ca42ed1d9096133d9a33c9b14f9f9868d9ec44a494349ca942e4227a4594342d5f21a69392da9ec8490983498e89f2bd2714e47aa50b888a92927128454c045492f4fcb1a7e89d0d2742c9faa5aa4f52f1e4becfe3b211434592750cb32a67e50cb32a5258bc45774b)))
(br 105
(br 94
(k 7 10 0xa921e45a6c469255488f4dd0427e9ba085050947abd1a9511a578388ce3dabd2623e9fabd36214988be3b8b28d4bac488a021c662206d222c8323c3dd6c2055e1d51e9b1070ba0a8c4c489958d523e163d898a3e1ecb2975888f1168591c56d6e42d1f4f51851916b725d4a79)
(br 106
(k 7 11 0xa512e4d94e650a73ea8492a7b4119e5389729c87989fe8d1027f8790f2812c4875289792f4088b7fa5d4223ebb0b121ca0a065e8b538a157c5c25c8f9088f25d42484269125052590a5c5065e9fa1d3625d63030a58e898c7682508a11964224250a1d1aa9)
(br 135
(k 5 10 0x142988a78ea2c4e547444a3a7f2998a9e14f314851114e8122e3b0308f46aa414eb148516c7)
(br 165
(k 6 10 0x1394843687d3c93f27a9cbfc54cc443a3d1b111824e502588a24c4f250890a235d36d642424a9f4f216f214e51a10e4aa128d479254e50950d349c94323e424e5219e921a48bb256a720663d3e631d)
(k 7 12 0x34a2c7fa4e8ea0431cb78b92753c4441b044597629d366096e6507b14eb79092f4850248525444b733e067912f46942116b725e95a9e2e25c9b8184bd2145a9d8eb11525b98e47a8c458792047d5da16519064d85d99d9e1eca363884a351e95)))))
(br 94
(k 7 9 0x4dac45892b690cf2bd3644d525bd04215163391331d5209cd051713136cd5ba5c255262bca73d9162636b44d9e2632125eb1255862268b3356e8d15e24d273884fb0d1a24c4f9664996c92a625ee42484d24c53b81a2d6e79)
(k 7 13 0x508792860611d81a5ca15d99e59a6c6193e6396625cc14d903304651213e9e516b723a28aa490843db66230521a48c7214a4c86ba4e498b06524e5212433d2da31ebb3113d4858f6188863d8463c4430eda93c869a8d0a7908c32ee4e27b274c5034686d11361a0690a3552d52066396e152b72ec3d976c7998b74449396eb13564acd)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part97 : ClosedState 218 (0x802001000100000000000000000000000, 0x2000000000000000000040425ffe924004000000000000000000000) :=
(br 106
(br 132
(br 105
(k 7 14 0x8197c5c409172112e5791e9512f8b9239584b8ae92e8b2ed4f2f25ea0a3c4aabe427d090a3d3648d1916d2157af41f6069089092a9b2c57b2512e368f22ce47d268215e47a051a29ca0a32970835392e7d12e988a73ea35160b11e48f3dabc578b19892147a6d7a0bb97a5c5dabc58a42a59215da9e2f4d2024ae2e25e065e82954f1740c24d5ebda18a512b4de032124257af51f1d)
(br 70
(k 7 11 0x12f21ccd08f40a5466881524a1a630f11e98c649e11e811a847a052b2124212a4f94e98c861e21f2112a5ec9e32c32468c9272328f2333190b3c40986899375054d909374c45da8298c863244c5793f2140c484bd98b3e4745)
(k 7 10 0x4851727c59a07270b15988166a6c9792193a062cd314853340d9e4943e92f8ba071d5dc643da4648d4e4f89f6192f4dca8c749ba82a48bb90d364e040aee434d2065d8813051797c76321771d33536b52428e91d29b252f64e17692c86330f)))
(br 105
(k 7 10 0x4091a9b29c4091aa113fa1a3e48d3d4955e4fd3d4954225c92a46af23e9b95a543fd2e254a294242d2b215792153c5c23f3f7b88c92a46a5e42495192172723246c855ebd23a23d8647c8f4b89728f1f08722d0249a3d3703)
(k 7 11 0xa74696b2327a92c648ca4652e5639c9c49d21509274848b5abdc9188b4949e92790ad63248490c652346c0c858bd7b92b42e4e2428d49e0616a46c0c4ad6b27a093d484bd2432713790a4a1372711f371364fa5e7a33e3b038cb0c40d3629b2140d1a5049e93d46c0c48cff9e897d34a6d151b218c83ca7c9721c7b5049ec5c469364966e26e46206330324e26e6e8ca4a4667a8ec856abb)))
(br 102
(k 7 12 0xa913ebb10a99a2e8091d4464a2572584adc99a0695a2e13ef71173345d8e5d89547602526128d23a468cf2cc91c9562a120211e8d2430b26e221768590b4a9370f68f206b354c459eb512a8ea4a23c9b49c54b3d6a21446c44b12f45ac745d8cf2c4bd4dc940f29b92ade130f)
(br 94
(br 146
(br 140
(br 89
(k 4 7 0x57c9c9dc0c7ba163dc791bc9f5ba5c90a230f)
(br 62
(k 7 14 0x24ca3226908a3699134b8f28b226909627b42c2bd0651831952af25c88a1e318954794ad33d847a1e24e9ed32dccf1523c92eaf13341b0d134585b98e81a2c6798f092bc979d92185d9c244935791e33c51a3d164861640c854ed0b3c9210852dd1e5288faec052f8b)
(k 6 9 0x30cb724e97a1e0f27b12a3c8da8b6386d1e480a6d6e972764599e5b93b42c8b618b7578c730c90ade128328e5ba4212b5340d218091d49e22d3)))
(k 7 12 0x9f2bc7ba268b2829b18ea92b22888f09d2148f34a8c95b489b27b2728c52d3f4593695bde825bd2349cf74844b9264dac4939319fa3e4790b48d5e7916228b3f7b9035164e1f643418893148457947110fab108f2be2290a622bd62790a325602989636984b4c679525ba4e698a9297272dc4dab6d3a08b32068b16e6195ed349cf22c4af26258ad29b2a68eade130f))
(k 7 10 0x8d0795b9370f0b1468f225698c0e82d310fa08b7282d39ec245b84dd04a369c0446a322dc8d46451b4d0a484b120258a14a6885a4c8c429631984d944867a29f23888b7a14b11ee47d391eea5c9ebb118cd14878c3425a6484879a7114c4f228a2267bce6bb114c4a6c0632a5))
(br 142
(br 90
(br 103
(k 6 9 0x2850b1c4166028d14a539761c429d2652a3517030e21830146923446561c50b90a7c1ee95a431138a16b3141819515164248622a9)
(k 7 11 0x28446a044090f48ce321081c955246c04496969e887a7e91cf60611e8d26e431121642c9b4fa2e14e4f94c9b8189b29d661369f54a94a18b38789f50c8191727d768f468a54d9178c9273dc11e819e847dae830314349d83218092b40d2110392aa495a433724281a4b0f13e47c6622c311e45d1623cbb22e95a9d025488b2845d881295214be068f6195ed3))
(br 128
(k 6 8 0x27a92a13270c1175279e8b7acc8453e629da7a40d4b495099588d29b0990c8c84a4e0da495033d23e54d160625ebb40e2f19)
(br 132
(k 7 12 0x49ca8cad17047c0e5693a87211652874590d2c2f32150cdca8a7e306430f21e6991a2cc81509711a691c869a21e24e8640a3443a85834902de4631da75150c94214929666d588b79ef7154459a1525408855f5650ba5892540d4542205452066394640d258319)
(k 6 9 0x9722d6f0f14e48516d316e4c5256991f4f61e7908f6188f47d4e47c31e074f9189bc853d2073187a34a7a4a50d3128d133deba1768b2965766222d1e59a9c43c979db0c48e7a9dc960719))))
(k 7 12 0x52c93a7e8793f49e82aec848b9373d0f65d9334dd415494b4ce165153b2a52781893c0e56cf11654b4c4b90b25d664ad0b4653e46495c2d2a25c9f12eb35486d23285a7c9529aa90cf81a7e87acc93a1f1f3492b57443e9aa942c9ea9b1940b0c9e95143d196199e698d384ca44649b909a634e5230cbb46490c2c449769b2428490936b4c3a92634c2ea8cf74869aa98884dcf602a5)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part98 : ClosedState 218 (0x8020010000a0000000000000000000000, 0x2000000000000000000000025ffe924104000000000000000000000) :=
(br 94
(br 78
(k 6 9 0x3e487a6c90a02cd0cd8288142c918c9e484a0a49d2d416024b49686b88c950911d92c1492c641bc818290a3ac053697)
(br 50
(k 6 9 0x42d233e4cd1112065a9b2828891d988cd26e4b0f32422d36528cd2943e50b529373792c143dd054d8409e54b19)
(k 7 10 0x116244cd829e43f90f45a0c4db248aa0a428ea425134ec89c2c15e2666a2c1bc75459ee335133de129b4484c922464fb151d47b9168509b37c16029725a87a0a42592414c93880d2a541a2c7f19a3361641536974489728c16d2e9111644a16a512e9b8c8458752153649e169712e3e8a310a974da16c92828594142e4e7bc160281)))
(br 102
(k 7 11 0xf9038c5df2890549027d88c944462e8490992c8c2c62a296f914b09448791f5094545296281a6e4b0f04b91e7d15240c5509928c73e512c9102205525451127f6113f49489622164fa4495929a4a42b13f90b2c431d524e85b21d227f3884f8ff4926e4ec85130522a3a9154263a7c917496462749109bc749f9fa424ac95cfd8f2518e7bb0e0a495153dc8723d9301)
(k 7 14 0x12520445b1c1b58e429463f8f231c63c9cf78c91d11ec344885986c780c1440e2a2061e1bca722e0a1154157b87a2c85bdd8683085a04fe29e8496c6b27f0b1091bcd62d9fd8ea127640d3624a80cfd0f14695b3c67853479ee51a1e158b629d42910de495ee8791622d829b162679124863280a949da568593d4967e23d8e4ee1e43d0b7b91945b0e0a9d)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part99 : ClosedState 218 (0x802001008020000000000000000000000, 0x2000000000000000000000025ffe924184000000000000000000000) :=
(br 102
(br 133
(k 6 12 0x12f354b1222809274b4af24f3709196a424ac464a30c9695f258ab242965a64895c9492b262aa114a22d8612e45b0e0225f5119eaf87f9ba5e80a572d2ba95ce495bdc97c864b05)
(br 84
(k 6 12 0x105454828359bc37cbd9220464c55aa4154a20c9758824495649fc445294a92f4ae0acf3d9ef25048b25053db0c4959252897358af958f717)
(br 161
(k 6 9 0x7f22e892441ecc34787b205171f4fe950c3425114e94a11ec94451520d2b0f0636496261a5c45a2e61857c5c89a94c3808c3474b129612a1)
(k 7 12 0x52c0448b249292214b2b44e022c4c914d9ba9612a125c2c62a2bd0f4b49694b64c049ba7e9c8a1908910fab1294fe2ec5dc052197c14649625284b4f637b252b1192815cbb2563d8de7f4ab2415c6f649629712f1bd924bc7f5894aa1848254a167cec2860a64a6e4bcad8727))))
(br 82
(br 80
(k 7 12 0x8545482a6245d5d8ed2c116a724d2d8a90a81cec92a1297a0a33d0f8eaec18cd62ed093b829d0a6b0c65b3787757c9c96a428190392a724b489a77198a9152ee0a49d234648cc543e94f053dd0a24e6b22daa7f18630d3b4594b22d5e24c255198aa2cde18c931bc5322c89c5cff0b)
(br 130
(k 7 10 0x49c49c7f3cac4811861bc5da9cc393a2a9087920493c84fb1906f29c7d2c4fe29c8b1026f30c7d8c8c31f46f548c3102909e46f85a540b32792891a2657d2d4e22d864b492cf51307b4a91ec36490b1fcaf44cc314e6185d13d97a7e5925a9592c9cf301)
(k 6 12 0x1193548891193c9495085c864a968479fc952424aa5b198482164f3d8085d10b9d8a7939864661206f54cb48599d093a884c9cfe9524a8c93f0feaf9e885a2f314465a89296a68c35352f96c062ac9)))
(br 78
(k 7 14 0x43c81a5a87b0c42d42af085c658648d5f0121e30d2f091515053d4052307f67a0254e732b938b14055225a52e7325406168c8a71fc1bcfe7b42c378f60fe3dc9e561be16cf07192a02a890154a3285a4c24ce25492f858a942e02995787b29c8b232b1202406169948853cecb5a232b12a8892b50a02a91119dc643789f92c478df274bc2d8705)
(br 106
(k 7 12 0x43d152025060a415769f92b60c9c2862b1920a64c2c878950b193c959211620d26b113b93ada958cc2487a5a2129508f82a1e9928497938c922e321169520a415214544492b2d64a641bd2e22a6f45a861625c4b906a10d689a244965a9554b0c809093ea1e24701829010fac94b6164141f503190df0b4a885927192555220c7f42c8aa2d42af)
(k 6 10 0x11942c37aa4548a185a6494a7254a3285b2419c7f508a941ac4408835894e4587b2c41ed92589f4a793a44859165486f0df0b2a532af08f3053f2be5629e761ed5222b3b8c837a2e16c3)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part100 : ClosedState 218 (0x802001000220000000000000000000000, 0x2000000000000000000000025ffe92c184000000000000000000000) :=
(br 80
(k 6 10 0x1324fabc9109f4dad48aa424650b929054a885a3325116955793e49d1948d4ea524284a2e4250b928c9295094ab3426ca55a8cf2129f668a727d0f0a58e99b211414fcfe0b37)
(br 90
(br 82
(k 6 9 0x1aa893f8891f50e81081355123e9052aa9c928c240a7c466128aa06908614f8592254e21c438fea72163ea7d0301)
(br 77
(k 7 11 0x2f43a88912d0ed50e20fa84c65922f62212d4263297b250f439110e243a2484a223c8db014c8790ce751b47ca32650ae15cb6879f43c913474da16cfb0149a3c3e9113887120b0124d1e1f47124daa9f)
(br 102
(k 6 12 0x714dd29084b24e23f8ea43a3c9b911948c92021ec7f64a52889f28112764a1d1e9510223ce285824e7140c943f88143c05aa42d7a9708748c8f0ce414fa25af9414fe81808438f92aa052a406169f)
(k 7 11 0x1fc714447ca23254649b892cdd1e26e4ba04936ac043fa5a448c9444e23e4ca25b4520b371f30f47889465016a88f3546a9c4658e823cf6a725c7f0a947b245492a49902cf21e90a4ed53ec4c6794e09533a053e23c3d92ed533c28d0288a7ce224c6aa7cfe4753d2025151d4a67b4311d484f99288eb56021c52a2533d34c9c96867a05214b5aa1a41c53e818ec650f09))))
(br 75
(br 102
(k 6 11 0x2168ac5c40c2421c81849174248780b542123e9162ba053645c90a232585891c24c6bd1aa1fd029f19288a12b1)
(k 7 11 0x14ec92c4589011c53212b2746444c761212a49d33093e887404859f4408fa955783ec24848fac11160e31925612b14db54232af318af4d8913f877245272bc4c95e471fc1028b22240c251228d13414573e840c96029b478254fe14c990c98c9130947a44424fe8788296297c944490258a2c44c251e9b9b89312a255018583c8fa34902958cabc10a694a8955884b448b10fa9540a6daabd))
(br 100
(k 7 13 0x8e85a32af26c9112a80cb44648e4dc244c8fa26536489134ac141629b4450192a120fe7d4ab3492a1226c9124b09479252954e42492a128092545d014252a8f66819d36cd19b3f26489a9e0b371194960a2442047b47a169566ca42a5323e99a11280a647d4d87d14f3ea5499848808fa1f526a5202415093ea655e07d4cabc908898a8897ca941fd2a3ec254ed5)
(k 7 10 0x2774944d37242b12321aaaf23d2a8b27e9d8d5898bd2c4a53e64e2f4a590c94908919f4a58090b2469b22c9f10b57a3d2a990af5e8909954aa724a8c8994a99a4145ea9e6e2550224e8caf41f53e4ab351e254528a540e4f252262f61281c65ab0f)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part101 : ClosedState 218 (0x802001000020000000000000000000000, 0x2000000000000000000000025ffe92c384000000000000000000000) :=
(br 97
(br 133
(br 123
(k 5 7 0x1933f24e50a626694f13b4713f3792be46494a14acf27e6e20c9f2bcac8af93a5d3b05)
(k 7 13 0x4546a9f2a116a20c6f4ec04949214ed048ab244a62a90c643552e4b5555a8d52bd92162b4a5c4b8deaf23a898ee1dd1612d292755ea1828c988cfc18e3e4165e4f87ca748f293293549699ac92b2255714793b6aa8a23d454a6ceb5c144f91ea4a7f372186f13a94a7c6aa3d2f13b4fdaa47b2497a7f05bd8828634f90e970b52252e4a8766f2929f99282a0d5f27))
(br 149
(k 6 9 0x9b0cf9395229d920cf6ac9e0a21abc1be8e4163e2529bc455247ce20574456a82a6d1e1aa82aa55e8b13625d5214e4fa866e125425aa8aa5d9303)
(br 77
(k 7 14 0x19c8f13743d059fa2c9d9022ba3e47c0c6a8ee318cd4fd1e105649aa7d192829c43e6d69d838916cd44c6a8d5298e2951128992b059f8954fe066f0bd274b1324b54167e81a3cae0666f16c8aa0b3f11947c3c4e892c55aa1f9274792d4551d444494953791f275adae3e97042af5054446315c4b51f88a1e8727852a859e2053ef7)
(br 69
(k 7 12 0x25c949aaaf23d3727e7bc142d63a828cf6ac3c2f52e3552944d21ab9578f9216786a8cf3557b154461e115479252547167cee06445052944baf48192e9d7bc646aa2247d1182a06274d547e1e254cd2229d20440a1dee255054ec87ad6f723287c0d9e334811428aa1e8291d8cb555ea9)
(k 7 10 0x10f4fc4e8954661e24f059fc7c8792e3793fa3abc20c9793a7e4661e9f21e40e32464526330f41b3c464714f94e2329f2d90f16a1c53b1921ca7819ac8c8a9538a12f48ca74d52d8cf1499392f41552526321528937d8c37a5e15288c659ea396d5e13b1923a8a8956ac3c8f29e067b)))))
(br 129
(k 7 12 0x222cd20288a94949253e51d4459a4054aa91aa43c9c4e9aa4064e54c8c8e99a3353a4551d6aa4a93c3c50e2ac92524ee129389da95298a92549c2c67693c25aa2925494ab52f452c54ced4a9d14a48ca52c612d54a63b19)
(br 135
(k 7 13 0x334a8c952f4248ac9c84c6444e0a8e9214451d49509669512a5192dcdc4964215f258a9274c632466124c53d7cb544655e0f24959a6f2d4fe28214321929fc50aa5192da7492a32949aa4e87cb549d9886a93b1984a2c22cd58c93d84898cb498c7466927335ab3d7c90947424f5d474cd94c56933b19a8488b92884a4aa510a92b365223a4464b6320a8b17a66cee6e41450c953a9b)
(br 123
(k 7 14 0x475494848ec9d1128288ad65ae568591d54be42834b93a233d15e9699a2bccd4f622950f996a8a928a519a813f91138925549378ec044856a475090f7275ec642752d7ca128e91d52894a04a54059aa112b8991984885cdd7a445014259ac91119ea323351da4888c9d1da0857a74912951d292cd256839289491e4ec74a4a025264acd45849e56a505b1ee4e2972550d1942d3aaf24a1034950b356b05)
(br 147
(br 87
(br 106
(k 6 10 0x12b14e98be4a5a431912a8089d2543da56a1928a08f29d0b6a13e87b0f6a153c14284fe081389fc7b4f8389ed322030b1ed0e4848ec047d49ad49d93723)
(k 7 11 0x14d5050144496be4a0c645e8fa2947d1c4955a94f0519a849413262a216a88bda0a5f258289f1ec9b8cd4c42d4a1ed0b3e56a3e45ac552a4f60a8cca490a1214e2238a7a3e4cd4754229c85a562832b2d8a9cad062826f29e97252973d8287b26c52e0b218ca469d))
(br 81
(br 78
(k 5 10 0xf92947ca8412a6f28241a6f0b2434b2232b9286f52c1f55fac94b2b9ec1519)
(k 7 14 0x1413e50946442592a0a3315272a0c1433505a88f996d142d52566890a7b054451d26d3bb18a72d47d474f252453aba2864b2b9688ea84a52f4a9a3a4f6761fe56b584cdc5e92a528cd3094e12f52c061221252cec5ea6e32294529f43ca6d0b24b2b29e0a455093e425e81389123e93b5296c6694b2b24a8e88796c2d6a8f14a66a129d9494c61729))
(br 132
(k 5 9 0x2f4cd1425297a2044f9c56b3719a5296a8f1424ac7b5aa747ca632914a35852d24f99d8f6d5)
(k 7 11 0x192f9193491425293a354d74b20b0b0c91bd7a2227d4e84490150901c5a6c7c94b829f5ab4121654c87334a5a589b29656244cd29416cfa8ca750614a4dc95c159a811f23360aa8a5ad519a9d5089daa2cd2f4a8a5a8f2a296cdd93251262543ea7c40a859a4dd230ab4b25b0b1ed0e2148f09ea9715a4cec80c2c47cad4a2953ab5))))
(br 87
(br 177
(k 6 9 0x13912aa950d6f0956ad2d0125eb5a7654696f92a6a390197a862a482a6e462d48b14264aa42d51743a5c846496a0a4a84b56ad2e8715)
(br 165
(k 7 12 0x44501454404f95265a8a92d82c2ca91155ea0aa0a93191458290b8a9258485ea43134bd3b4263353145474f95a88ea849582a32494a915295142f94665a2d4a10a192a630b142a91163c89327d6a4854a54943198a92525a9087927d7a52c6612d52a242e4a9094324288c2d6a484f950a321aa90c66129d)
(k 5 10 0x1093e49d22ad52863e5491ab0185ad44269254d4750d414c50990c644ee3233652c920284a3323)))
(k 7 13 0x2843ead4a528a48e028e93723e56475f2a92930b4648e91d8992d474a54390508754a16b522d9b2116a6494222d2d8588b4b633151015a9423ea3a0fa32af633090814147d50889c86168ca74849365a87ca2294ad54f1370966919233291428ca763a4248cca62b57)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part102 : ClosedState 218 (0x802001000000000000000000000000000, 0x2000000000000000000000025ffe924124000000000000000000000) :=
(br 99
(br 93
(k 6 11 0x21219c7f1546d4cb547faf43f8354fa7f4c87f15512a50ff90a32939927907f4a8ff1093e9fd7a1744f3fc3587b4a8fa7f52a5c4f896c14819548e90b190f982817c534c9e46b8e9fd4aa1)
(k 7 13 0x8993e9d0f74552289b54649febd14292850b04795264ea5095928a518257b546aa7542455054b4bd6489d20a64b542bd92bd50ce23f849a8450a7430e4abd54847b0caf15e23d869d19e5791ed569cac4948311f051274847d82a744c8f74eb555e1fc7924e4c5272faa292b24975284264a2962a6ab252313a5795305959ec4f9262720ce2a7f528828e642a94f24192e1fe57c64975e9a68b))
(br 93
(br 129
(k 3 4 0x23c32484ad57b37)
(br 124
(k 5 7 0x8991a25d4a12ea55ad1420b210ef274b93d4cc5467a98c9e4645c48d5f2149da6d5)
(br 139
(k 7 12 0x4b89564cbd3323225592255a7212664b92f44d215a92169d148caa25466e91a86989a6247313fe673d13e2c6a5cdd4a0a527d6b2f6a8b75e8d53fd2f0b75a8a12dedea5cdcd390c749ba97251434b9093fcc9a5857b55a715)
(br 94
(k 7 12 0x1131ff4b4dc6ac8c96a9691a3a4766f052963f893c8daa22d1e2047f1ac4d91a8b7fa5c425276aa6e4f8d54d94ab511e7f96a5292d82a2ac916e4b9925aa0a11b2311b4b23e35a5c4753191a3e9994b97a2c2d6969f7f9431093f937231fe84c64a6a124c4989a4af4264682a348ea12b56a8979dc2956a4bcff46a2c96a1249d095aa7e6f21)
(k 7 12 0x3e9424593eff51427caf296afa6e8b7f8a6bfc57c75428d16ba288d11a11b4b97a2c9f7f90529649ebeff8a8a5cdc408ca8d25c235fea10a5bfd1a296ff50a7e3aa509f7f89ba2ca529649d4b9b94b7fa7e3a64ad493a8a6095e7f8ff918ff2be7a21236b2436b4e9a0faa294b7d468a513d91a34aea7a4f63ab545891a9493a128ead53ed5)))))
(br 105
(k 7 12 0x23ad5152b711a8e9ab09093a3a8fa743252a8f82927455214148f92149ed647a55aac3093b253a3256a4141ced647a55aaaf20645c968c921d1a8e9ab095a84aad55f4b090b5612242d5425824256e8b08fa56549f2c34e8f913a4ba564844ec9df2c32bdaa42445b556a9b)
(br 91
(k 7 13 0xff13a5a9927316a5e925456a6a315982882bfd473320a6497af70c1828fe549467b87fa8d333dd7b3b26f0313a6496a4f82d66e22a82a1281274de204ff41af5462f5ee48c9f81a6c3fd6a46a0a4547fc158226d3b48d378189d23dee8b)
(br 97
(br 77
(k 6 12 0x4ad3a6aa5e50d2b7fdec8fa5f630ff5e92f2a6ff829ab330975e8276a79bd2fbda760a1226f25daa4fbdc41446cdc47d027fa5d7a3e446af53aa312e64a6f03)
(k 7 12 0x6ac9ca92f482992549cc13a47a6e8d5ea8c9bc0ca988f95e6320aa97ca067b0e21bc834f945548c91f3055286f4dc64c552a325aa3549509d829c48d11abd226a92823890546953334b84a97b2d23e47942a192f505453fd5305578ff23d1f2a454a344dd2a9d11a4795223cff2a52ebd51a072b))
(k 7 10 0x953e46aa3a3d9f2b50f91f23fd532b5a895cdc8f096c9e56ff12b4666e7fa6d7aa318211f0926d7a8b14b20d1649daa116832864dc8c5e94345d2e422865494b93bfc4aa4ed5958b514193b55f2af116326124748d529822957b03))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part103 : ClosedState 218 (0x20002001008100000000000000000000000, 0x2000000000000000000000825ffe924000000000000000000000000) :=
(br 130
(br 133
(k 6 10 0x84a4aa09255068e4266a4244bd5d39a4cbc3055784cdc599619785ec251e2cd5f2717a2aaaf93a3a9593928361525862bc57a6f4555535526133f)
(br 147
(k 7 13 0x4553f16623d9f41166528af67c9450966c31665299e5954f4e89ec3d82494596c292d067e6b29e679152cca553c51e32cf8492529f590b724d016795d335674128292967479f841b3d82424a733cc12cd5f2b06967a5e59853acd5e2a74f2133f2bc61accc141c6c33c46cfcaebb)
(br 140
(k 7 14 0x12b296275671b2ec4595eb189729f23ab98225c609668b2af2b27b3b14a46aee122ea60bf49eaba7d1095d8a5459865391e8d0e2bd276af8a94914a6099f73101529666f8dcbc608b348cc133e9e515574ec91aee12294c126ab2b3e373723abaa7a9199e6085da9c91a2cc1ae92f4f586186952941c46b285161c54e61a34bea7a1468bae95e7d0e257af62a4f461af45d986cf2ea27586a530636ff)
(br 154
(k 7 11 0x92d2c84cad1b212bb1fa53a94404d2bd0a7b0a9e46e9214a6697b494f61280cbc3049708314672cf4e8a92b68aadd9a33cbcc557b4114952911304692144fee260a22a57e8cf29c87acc46e5e4be573921f4f4e867a2a6b0e28f5eb0c57906214459c54e30c45a1297102a4a94a912e67a2a38a9cd62930922cc3126459ac678c322d828319e52a9d4233c9717709176a730d1e8d)
(br 91
(k 7 12 0x1251665069660ca45053fad9833b1828b2462475d879239fc5443d3f9dc24b2a728e95b928a52f67a45458acca5a4c6c4592e5e96624ccf9b8837fcac476921fe8aa56b127aa2c44c14591b11123d3a7fcad861479fcad2384895a84b192bf4458b3ad95e46d9e53c8a9673f1414953d9fc6c60cee1e28cc322dff7b)
(k 7 13 0x4ad0f4bc4b9665712f2f48d95a751d29e92d8c95a9e61a3a2c2bd4ae4b3f12b29e2a5999eaf13b594c3b092b9e8a3a7b8117a529876192c2495a3a30c8db092b27eb8cbc45ae24fe571d11a10ab352b0d434913f1659fce6564f6471125e5067e24a9319ea72cc61a0e3646cbb30c5994b4f50525878a1445faa9))))))
(br 135
(br 138
(k 7 12 0x504c308d498e256abc61b0456919a78de5051e5056621d8614ac153cec538fd2354a30c61c74b095b41277359f8c314aa7609ac5297a58894a94bd2b632294bd2b56e388b12b4a09624a95d4d632bd418b10da9491d7ea954226aa5d1c930ad4aa0c5887323a306534f5295a6b29d1a8b14a568ad4691d2a461cd67ebb)
(br 132
(k 6 8 0x12a928b72366acd15330c989e461a854a0bb4495b83176a746bf417423686ad9a9357e91946e4abd)
(k 7 10 0x12f12e47a7ac34e451cc398aa3250f24a93129eaa92ac429cc398898d76325453192af446542a88c39882f56240d44a89873142856b0ab5987310a760a6349529192d6a12c45097a2b5633192c741e45996ea13341e4a161a5502204c114430e86598c3989e48e8b361a854a1dc60de4438c133d0647b0ca18d6478cf388c398942a746847d4461cc57b35)))
(br 80
(k 7 13 0x2dd0b26f1924e5b86d5753d8cc548a9157f88bbfc8aabc57d76329b8a725f2510a92a034f0b11fe8142a4a0a737a4b2f23c40bfd4b1912fa4aeaaacde3a12b53ca72ee5e7fa9495a36a7a7e4aca74796f379abf446892bf493c5562cd)
(br 145
(k 7 11 0x116af0b2af495c75fa2c4bd8abfc9b89d2d91595b3c459765989329cb31263f54e29cad5e9628b21253962bb978a726e9fa0c163091f5065b2ed9e1dc8a8588e31514a58bf5165da9dfe971158490925e3ddfe57bf449c5516424fd5d8cf3fc4b1fa13acf8496c4a93a8b4192f20c25d157f95e8b2ed4e8d)
(br 138
(k 6 10 0x30caf0de931fe8b0de849864252606f5295aff459ac359863fd763fd16a721257a3c5053526b0914ac1978c1938770e2a7282c17fa5c4251b237414a64e2b49d95e8daf5fe83)
(k 7 10 0x33d1b08333d5a98c2433d629a8cf4acbb3de23251829892541c7433caabfd2e1fe97a5ca292a2c64acf295315e9012bb311fe449663fd2f98a1447962988c322d824dcc328647c5d2ea525e54d774bea3258e8ff33cbb99f4f0a9d2e6293a575d0b395c5e22fd))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part104 : ClosedState 218 (0x20002001000100000000000000000000000, 0x2000000000000000000000825ffe92c000000000000000000000000) :=
(br 93
(br 139
(k 7 11 0x3fc919191bd2355abc6ab351d0a55a891abd9b112ba22d1a12a53c8cab5792366c2422d2e47d82508c326e22e5ea5304d5446323548891a6ac7e4625cc11513066e9ec642c4d59ca7a29c972866b237f8b1354255626a94e59c8d5efd)
(br 89
(k 6 9 0x254cd080c7d6a1541bd42fd09aa3aa17ec7d4aa703ea7b2729e0aaf152335365286ac244284db36123ec14f224c9b2541f45d3b8cea55092723a671424452a7b23c1b6329e9198ea1d6acf)
(br 84
(k 7 13 0x9f94b1535430c7d43cee8c937051054694253d195a88296b1b9bc743e84760288a3d6aad22246bf44d93f22d052ac9b438b523a56c544656ad5414fd47bfc355051f48b4694247492bf556af242469fa829053f586a7)
(k 6 10 0x334ad30cd514e8d0b1356469b26aa08b56ac649bc7c58a6a2bca7469361ab418c846b56130f11a5288b58a124944551ab567884b35254555e18623ebf1526a2b6826ac64619aa5aa6dfe95))))
(br 103
(br 89
(br 123
(k 4 5 0x830b14759aa12226690b4663ab5)
(br 87
(k 7 12 0x2747ec9c3a8754d9110ce3bd053a19d2a1ec1ee4f2b24f1b42cfa1f4bd3f49b24493a7613051224aa0a46e4a3f491276121dd370f08726e3a21cfa4a87b26c956687d4e89d84a8435487a0a9d13aa13da9c498f611b33a4c4e9427b9384e926449ed4e4747b43a16b5)
(k 7 10 0x524475426194f5f19a336928e9bc49d35293052770e2751dafad49aa7a7ec6444a327e8a92dd0946453bf4d61fa8c90e7623aa914eb719a5bc251914efd8d88ca4e672964d9098d86a937099b9dcb70f)))
(br 94
(br 135
(k 7 10 0x109084a355e46447153254252e7b0274f67757884bf52e5ba0cc32362342ea5cf6a712e475197b84f2c54e5f51b4664a12f3f2729294eaf8a89127e8da92b126e4f454c7e3741829251519aa7a92cc6129b)
(br 123
(k 5 6 0xfd21690a572512b1de3a1fb094692542484a353723)
(br 141
(k 5 8 0x772dc26e6e4dd1f5b94e1ec8d4be6a29ea70524e538928f653c7e0aaf)
(br 87
(k 6 8 0x42c26d4f4314e2dc858973dc9d067d1638aa7e3da171f24e3b8fd48484cfc8494f274dc8c1ec7d3b9fea794e1ed2b256a726e4f19)
(k 7 13 0x20cc32124ea0a7b2322630911e9d0611f507052dd4c8c91e5496e2a4f62dcac95986ff1fa09356cd42c6330584cdc4453a84835a2484a6ea6426561e43e91e50553358f64d92595c243d9369d8c85b26e461850925ea714e0de9d42537530d63d89d425371910929d372339c9c2863ea924961a4a2932524c7d8493b52c772128324a84a6e473f)))))
(br 84
(br 90
(k 5 7 0x338677ba4c4485d2b51a23505444f69723a49ce67b882cfd2e8f24e878674ae36a7)
(k 7 12 0x33426e1e24648a355b1521ed50af2363a42cadcd59a1449c90aa14ec1452893c662208f25d9a4ed045059b118284b95e2a865a0b342bc974da743559b1550c94469428790522b2b4b92b4651e7d050937054e95a6a86b20a4ba1e7b4688d454d5908af22a6a89d82c9d1b95a9c438a726e1e7b887c151521e137059fbf52ec3))
(k 6 8 0x3dc9d0b5ac44929196189c98256a356b15046c9c859dc9b579190d72719b0b20a61a344158692a6d2e355ef2b))))
(br 97
(br 123
(k 6 9 0xa98f8df112428b880c85171114bacd6b1d2168093f92a3287af48b97a84b544c5fe494a5354b316653af61efd)
(br 135
(k 7 12 0x16a9b27e6091f45a362a8e8fd1fa8ac6411e8ba384aa2e3e9b5e89d05d5ea6a8ad1c458e24e8bb1f5491f0bd8ad1d66970348fd476328b529054e846a32465671590882a2c3f505459ad52b70275fa7b8d9564b88dacc4ea5d522cd7aa7)
(k 6 11 0x28c7e94a93a5e8f89751c5c9ba8e52d4622b19414678d8a353814ea3cac95a6b057e88b8ad2c0e28f82a6f3f4bbfc8a88dbfdfa22ca325c8dc7d2709793ace0ab7)))
(br 96
(k 5 8 0x10f23e87c5411fa2c451d23e50cd5fb1704bc153ab3)
(br 102
(br 135
(k 6 7 0x2a4b31665e9f49489b5ec94fd1259f88aa7f415e8512831d1f56705097a08ea8296226b3d4957b09)
(br 130
(k 6 8 0x4547d1418a935496371f2564d87d425125062a91c9c8d9563e8a0c551b8f89712e7d9391b49e4aa91564784bc2cde46c55c9e3eb3)
(k 7 11 0x4c5090de549024593d4ac5ec9e022148184a5c5ea431511647d2e26d3d26292a7b11425eeb311f4c51645c8b4252e23e8b0851951684a5d6737037aa51622c4fd171f22eff4b8a30a937a5d564450912b9fa4f37080a2dff214188b15646c7d360d28b2ac47d2e939bd6723)))
(br 135
(k 7 12 0x1392933511aa72ab19494928499e5198e91b3128e91a7e59aa62153f48d1a11b357ea4b091665394114e529e497234a08a229d31484f2469a4a4a625995d5f642262a7d766b19458af2428b4641451945a5c8d4d9474fc4590653c7c4ba3c4bacc2828eacd169f93d57151fa46c8b9c93948a122b67ed263a157150de1bd16b31669bcfe8305)
(br 130
(k 6 10 0x13f44480a83151664553f46c6c4762a8d91b8f851c6cfa46d4eff11e579099f8a3454a595647d3647d4657cfe8248caf13697468a2cfd254261727)
(br 140
(k 6 10 0xa54c445acc9706b4b8b3a7c9c91a9ef7035a5e4e294b325dee8f26226c9748dee938938aabc1118b94ea514f554c5fa9a94f29e2aff)
(k 7 13 0x4864af746c9722e8ea4b3f4c43dd16b32369ac04939664c67f0911e518e623d5e8fc5493a9e53a2e49d1b808a7085a3e9728e7f177e842e7f3527f3d84cdc405317e9270a77fd94798a89fc9457a3f15a089b9573f23e5392eff23e9f95e29dfef78e87f9ac7fa3e9749caf202a094e7ebdd1b23)))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part105 : ClosedState 218 (0x20002001000004000000000000000000000, 0x2000000000000000000000825ffe924100000000000000000000000) :=
(br 99
(br 85
(br 127
(k 5 7 0x22c994549acc44ca848ca6a4ca5e71096c75328b91b45682b7)
(br 151
(k 6 10 0x14f230cda0a3296c2c2861242d17598455ab093586b539c452866d0662509091846f358305152e94a6b22c51515a0cc54e26f17505667f)
(k 7 12 0x12d26b091ac84a8435612b322a9a9aa4c8f953c9c918d58c88e9aa7ccdd2350c5c7b8b322a7ea8646444bd9692d2cd3226b2d48e121432f6422f5fb3714259c8e2e1663594266bf435942598b32851546cbb1acbeb71124447535566509fe833f1aa8a9274566a2dd198e8b73dc50c9ece1aaa28c18a95396c9c5b8459332d3fcfe874f)))
(br 100
(br 133
(k 6 8 0x4248ba42cd039a2e12296736acd445839a3caf8b935a0833ce74184bf4515358481bd4612acd45cfc9fcbe832d)
(br 69
(k 6 8 0x51491a5f154b4579370d73f31cd425f359192f8ac6450e7e2cc8fa993fa0853dee5efd10a6692e0d6ff8a9f2b7)
(k 7 12 0x22a7ed1cf706f5991e4d5153f68e1aa7d9fd04479474f0fd3dd1e59c5c355fe5794e13acd3f4d53e8af335422a4b7478389526f2848f29d4613591c2484a7a9aa5a15dfb411ef1759cac9aa825065a9786f25ca72cc4b8e6b79594f25a9fd049a9357ec5e966b0af23e824c8d5456122ef41425662bc5d22b095187fa0d4f1b)))
(br 80
(k 7 10 0x8ad048badc8abe40e65dcb4f715e43bf66a1fe8b2bd0926b2d8aa644b45dc8ca7c5559978fd4b6163fc50d174f2428cc5e3a48d157ca944866a859352664e14a8b045c851552cd527919274548ba9632d5)
(k 7 13 0x4448eadc919099a86929c8b425418aaf484a3652d1b43b541773f3fd6e1f57a2f51633c88a6b3f26b2f3fc488fa399ff5d4c85da654e2dcad95b4dd3f2de8659cd61229335528a93f53123a7ea62a196c7f8ff538a53baec529fa3e96e8b1769796eb391909222b721242515488fabd1fa84a963297))))
(br 91
(br 94
(k 7 11 0x4c54f504fd0f791a5a3de331d0f791a828c9fa8523a8c893aac47a5e5aa5127a09168487ba15923de3225c458fe235773f0fe42d2e25d77279b88497645cfc2cc8d326122ce5b2712322e3e47966f755891cfc91a9e9fcb5ff3516649e3222d9222c47abc9ea83198d89109764c245da9c5063645c7d564fc5592f2d15ec915e8dc65ff15)
(k 7 12 0x91c75093346691f8ab2448dfa47491a959a4fd23216cd64c5c20cea8a839c456a504872bd2746c8ba6a11f2d4d56a3fe2a97648f72bd1b678cf45429dff2308f43941444fab528576a92829b94a237378e93f46c3263622d574148e2af91167b8f745c7b9238bc44f94b89b2ad0945c55a2c2ac8b47bdd1b6499eb3))
(br 103
(br 89
(k 6 9 0xaf284326ef41424439f2b50f76487f11d66bdc42d461bd76875aa3c15f2746c995083fa4c9926aa387f93837c9e828c9419ba1d6ad5)
(br 94
(k 6 9 0x1aa8a9f49ac243895ea715e425ee49c9b2bd4f230af49e32830a723e364244690647a9d4629cff578a37bb24a09314b419663358482455396d0426d4a464c98ac251e4b515265fe97)
(k 7 13 0x2bd3221cf725d92ac99ab50c99891e5acac4d443c8c77285761cc57936990f77e9f49395e8d9faa76482e91a889467ba3c3592e93a36730870d6971d6824b4754ae22649f4888976487bb251ecd12e21c7393a36a75aaa452d212bcf726a11a549f4cda0c543dd1b9bc756a27e2d4a78dc5592f9)))
(k 7 9 0x4bcb49b9ab231f26aad44654a22c9188b52c25aa8e89718245aadfb171158ca8a8d84a86f066a78ba3f236aabc48d326a8993552a48cb52848ea35198b91548c8baac4866a8aa324d5198ba5d7a48cb528552ff))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part106 : ClosedState 218 (0x20002001000000000000000000000000000, 0x2000000000000000000000825ffe924104000000000000000000000) :=
(br 89
(br 99
(br 140
(k 7 12 0x43b544762e8491ea525a7eb242753d474fd8b91b4ae4eaf1569e93d215922a245e7aa4a95fa4f4a0a724e636939411f62aa1186528692967a4eaadaa2833d2760a14b514b63b2f282ae9fa4743c942c34254a0fa8ea85aacf)
(br 130
(k 7 12 0x859f4cd15393a7e2459a2dd6d3ea9448a822bd4e9d0cf29d1b9b9419f8489aa52a64c329e4f8514b46e6e2165bd067e4e54142d35978b72969930d6f14b96b3caf25aa58d52dc6a96e579bc4aa66833f93caca0a5e9f8a3cac67976558af4acab2ed335d30c4ed064e574c3504a093f52c566a4fd6f3d)
(br 106
(k 7 11 0x475123f65ea727f2b12a3f99b232569f9123fd044854166a2a9a848d411f656992942966a897e848d5f6b14b48dfa93c5c4ad067ac919e48eba2372f4dc57c9e824dd86504a094191cbc4fe46af22a9ccd46795f2726a8ec2e565053542c31935476166f24ecf14a3e941439fd12a1)
(k 7 12 0x2545792d61cd433d8657c445167a3eb24968c39e92d48cfa42c85c5d2f4490b4bc95559351873d22542a527a504935151754838cb438a2461a2ea1cf52a23ca9174fd1fa8552852cb44aa5b2b10a6494b3d888f7224ab0c952cf5f2cd282648a125489156f96692d27e96aac214c6549fac952c543e8c34e8c327e978ee9eaaca16692f45c9b92d2167ea6b37bc9218ba854b1d))))
(br 91
(br 103
(k 5 10 0x13720d231155e99a50a0b3f1fc8f14e2f4cd19d9250c6c9593647a36f7)
(k 7 11 0x26c4e99a5586f4d90517ac92ad174110b668ab9e866b2517171929184baf49d8fa8c5590b4ac9b9f91e334c31869b2ae3e14230e0b0b20a5e94a247174259aab3f84ec2c4dc7d472714130cfe22b4119b059f866d047ea846691528d7ac92821fd87058fc6c8c9864294a2124244d529fc4b51952a2c559363ea5cc95e89b4ad2313f95a2e84aac54b259af7))
(br 103
(br 106
(k 7 11 0x2bc579465390620d2b0510e53a6e4bd3f46c43abc99939354f50927b1b4485ae3657c9e562972b4bca4c9c295218d95f3d15ebd47632b523649d5e3b87f0ff1b4488ea647d0fa7f07d93abd3622a4ae4e7d47632a1)
(br 71
(k 7 12 0x464529413e52d4756b5f1324656a5b21253a0a4dd275a8a5c9d3719249d6a5b9590951c9bc6c294b7278c84750e2dad5121bcc94da8c418858a52d8f7270762dcdd6a7f2124c92a1526f828cd4dc9ea32875aaec424996489abe44d4a995a331d1ed6af7)
(br 141
(k 7 11 0xcd10a51af42a49b2f4fa9513d7ea2a9919a4ddfb0914aa71092959a8ea84409264a90a3c854b345190abd3785e94b274dd86464a9294bd53c1424e9bb34bd82849c99a0d252196a3a49c66d1452d459394f150fea29ee9bcb51d958a0a6f279e9414f48aaf488cb632b5)
(k 7 13 0x9b19c849096695c5a936871053e97aa728e20ab5938ee7f0fe294de8c9361bd0e3baec668529fc875abdc64a0a11219c5f2bcfa96a7b2727a96a1c57a9c4ad9af75ad1466a0a858cd7c8bd212cd2b90e25b052f4fd53884a846194a43ad4fe1fb412850510eb55d8bd19b2b26def37))))
(br 93
(k 6 9 0x64bf43eabe49e5e1126f64b54648875aa3c5a97a528c92d5aa294d53bc7c0fabd3251e193412834b8d899254c96a88f0bd416831b3563e3248f3562eaf)
(k 7 12 0x13a52aac12b4b55a5d1b1321fdaa464b51fc44a9cf652e562748f1dcaf8872b52e1651ca0a625057ba494151e575f20a4ae8e53d2e360f69d23c5264f1b236778f88e9ab19325270c9a291949d2b4e5aa24e9cb566a8ed2e2eaf12e09b3aaf4cd5582e91d4d4e2815a92d4d4474cd55974fd5289716a4baf51d33455a367714a5a90e4ba6e3e19a8b16a7b16a8cc6c1d47f1127b5a9424ba755ef7)))))
(br 99
(br 85
(br 126
(k 5 9 0x26aaea4f4322e6b2846a92a4653112e499024a9ac0acde3fa854a12abb46d872f)
(k 7 11 0x22495354bd23a8aa466f1aa4e97a3e515379c44e89d26a7ca96aa22b27a189d23aa5508d52f49d25a84aa22f49d93d545ead2889153564e4d515a3d0c8e9aa4ea86de7f20a6aa5a2148b5ea3a116d54b49d2f4e24b48dc74d512746daa82a7435889528e6bd3fcbc8292d8e8c31a51d5e88926af746d214550511282a744090a2c85d44af4fe2632d1428dc145ec54e2ff))
(br 93
(k 7 10 0x47484af50523a4ca84649f28f13225cc3325fa0fa4ab25aa0de7d25cc35e842a47271f28291d509fc8c88b225920df3750bf54b2f0fa4a97a1326f528c930c3f4de3e51d1bcfea550d3c5e8a5285059a88ea94d512e91af6322f552ff)
(br 69
(k 6 9 0x3ea847f95e9323a4765a9b9fa4dc9d8289ab55153f5924ba9482923968ff23e967e8fd3088cbfe2a2bc8c94391a62ff4192f25e31bfd2ebd)
(br 141
(k 6 10 0x54454be4829aa8a9fa54b248e879979fe54a84608a97c81f5aa932654264a8c1faa13e4963551d29eb3a4f0511247b269633cf92f433e4ed54766ec317a264a1609277c927579fe83)
(k 7 12 0x20c52d44519268f1fa9692f64cc44c8d52758624e979fed5498cf2327eb0d4aa109360a623fcc924d2e1061f4854b992bd3548e9aa7ecdc25abd3060a6a8d550c9d9e20b1d354a109123d4264b0d4a07d4b8ff41af430515829152054245592c325e354977f9371ab2767a4c47517a59fa9392713a478ff4b61a96566b)))))
(br 103
(br 141
(k 6 10 0x24e9793c649454e52f82a3af9484909f277046ad51d7c8b524e8f8468f6c9b9a96a35ed4c54e4e20a9697b274bee624cb730c3d936afaf85497b2724e2868eafa592d47447af66f2b)
(k 7 12 0x26c48446be5370c920c7325d7a25abd1f2c182d4c2bd1ad54d882a8c82a5b4517a51a3c5e8b525abd51cdc4dd8257b5657271aa5a9fa2d55241423ce24652712e6e7d3fd7a0f6bd16aa9044b05095a8b554cd727398b53f41f56aa91351aea64ad53a38a54244b9b86b25a608d72b7faf52e2f55f4b))
(br 91
(k 7 15 0x26ea9af45ac84f92424d9534dd77570c95ea0a4865a7ec6c609368d9565d87d2362a2acbb06b8d976112a5559fcbd976559678d915a98ab1bc7f28c379476795d3c3f9565da3c518a34d97655c7d7a0bd8abe45e93a44cac82aed532723a3049aa72a0c8dfa2eeae246fd93c5c7e8c11568fc8d7af714a48d5248d535e91d8b88aaa49c976475824ed394f4ab8a8c998af63611a8e8ab5291d60af5eeff)
(br 93
(br 139
(k 7 11 0x2969bd0d271831910949d3146cd4989827c8c193cf45aa32938848af93c8c9095193cc66abd15f2a5439bc7452d6f47c55c64a13249ea3a5099377528ab2858247c2bf358fd8c578af9aa829e93d64b549eade8faae46fd)
(k 7 12 0xab25e8ecdc96992fd1056ac548aa5a8296da0c6c60a628d9632777b50e2b531fa356461de5a4b66e15296c8edf3511a325aaa9aae505058dbe417b359ba5b2104b295562ad924d60a414bd54a424d49ac15f217a4ab551b57c9c55838c551a167a5c55314dc8aa5ea6232a5af44dc714448d5e8bda9cb66a354a90b54b5155e8b56aa3a11a55af4d5aea2e42ff))
(k 7 11 0x236ff15628d928ca2b211538f8ab9388aa35462624c556ff4b8414de4192e7b578ab08955b05eebd11b3fe2aa922a23e0a283058d855c9c54a2b1b8f893b24ab2f51d7bbe43dcd625d27958fd64a6e49c304fe474fd4bd2d5717))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part107 : ClosedState 218 (0x2001008020000000000000000000000, 0x2000000000000000000020825ffe924000000000000000000000000) :=
(br 130
(br 147
(br 149
(k 7 12 0x13ac328e9aa5a9ea72a515657d4b0f61ecea956184eb0d9a07b53d7d4a7f0de51a962da7230ccd5145296ca352e5a51ca392d336735f8da3ca294151d4b9ea3a2852530d9a142cd24aa596b3c33d065acde132266d647d06be57c992ca6f20e8e5044954a4719a47d9696af2168eaca9c8474e491ae8952e4428cd9c90b4756e6a9f44aa66822ef4b2ca5ae3b5d2825b4cdb0977aed1e4b3f)
(k 7 9 0x4d53926a29e735d28a9aa72c312f559765861741272ae92f6693f2ad2f3bc94b58c18a9258d8a70f6559775d91cf48e94b61a4a13b4baea83190a53799e1233f4c93f4954146c53abb239e852aecc2c2c539867f08dd7e165da3caea4a1726f1f499a0cfcee2ed4b46e3337))
(k 7 11 0x1bc798c93b4129c9793514a4ec650b95abc8cab2858cf52ca98d87759d377b8772731b4553d0fa4c93a85a6b2b97b0c9b8bbd067e6192530d5224296cfc92cde162c321455414965e9194142ca0d1442e5ec395b34929ee4fe4628291adc929870b9b8a5132af30cb595e9bc2c928a54c91b3df1661ade562368aade7a14552cae331d))
(br 140
(br 142
(k 7 11 0xc32bc55156850f75b956ad2962165e4f493cbcd64f4a4a5a93cbcba42d4b48d0e4bd2326b6715f2b297377b91749c49e7b5f3dca8844903517ea5a8496793cbd56a526aa1a564266e495172ecab4ae4e10e57c5cc3246b3c9c568a5274ad55c265ed5)
(k 7 10 0x2551152c9c9a89564c24429175150930c2ee134d52893a94af30e22fd0a5848928fa2bd5aa597843a12ad24a61a12a593c5453642ad93d9b99e273175792b0f24e8da16da3cad5f25143410ab46e7a295fa23d2f2bd3ac39387ea54369faa515e51923908c911552aae5ead09797a7612d5))
(br 100
(br 97
(k 7 14 0x12149616958f67f25685a2c8f12ea925e52a84979279e9129583fcbc3fc9cf61fd1e9524e509522552145c96cd4a912a479332752c5490a2e294992be4e26f214545589985c9cee42c47c9e5649d1b133159e866c2d030ff1b25e9aa4f1544b5423d9a439094548dcf484cae5e08f52cf45288f66a5ea5cae2e26b1746deefd)
(br 87
(k 7 10 0x4fd2146c85aba54d150914643c9c46c8b4392329695c9d462b4919128728d4b1522a84851cae4efd11644844c552547892a3d5242d414ac439031550893c850b1e495923939fa85c2498a5644a471752b34958ad97a4e3f44d2844590ead18892c2d1b217272392128d3114249b343d93d49c9e46d5)
(br 132
(k 6 9 0x135494a1ab7152424395ad524690a4a8a92b24f1550b349e9234393d24b2b2b4d5939239a84ae4e92b34ad85a544992a2547d4387ecd47ecf52d24f153683d91e6325b0b1423ebf532a5)
(br 102
(k 7 12 0xb72a49e88324c8f95c9c2152d93c2c4b5274ac445ae4f152361fb2b11bafc2e6e1524ac445052bafa5b0b11e4ad9f1b93856c452b48c43a625064f1b9f82576554a4f2125693c2e5f2526e7ba364bd1b4391bb1a2c90a6291a5e21c98a3d2fbb93f4bec648d2724f2f1ee9e8d542e7e5f1768fa188dd05234f446d0e899b88f1ee46cf74797c47c9e5717)
(k 6 9 0x11b42c85a368540c8db548b91743c544551b48daa3f52d858fd5e54e46c7955485cdc54cb42e8ad3c8ad4ad7e4a3552f48ca5cae2f27)))))
(br 85
(br 159
(k 7 12 0x12509d34ab442a84a90939392b46d1722ea17ea16116ad284fed509513a5692b2545e4f1107b2f8fe45ec659c5f1fe4ea50cd3f8a54544762e4764aa0b34952fa4415b1d22e92b35224452742444a7a56c76464746692a4554b0922325968cd19a950fed50ea42a226aab68287)
(br 151
(k 6 10 0x23a8492a2148b5686f23a8a9dd9afd2a4a09f21b517529178e8d50893fa16a584a1c858fe1fcd566a3a4d51d9683fb5682c31f242646212d510efd55682506cf27)
(k 7 11 0x58c2372529e6e96c9c8188dd06c658e2e12a2545d11d5b4145e4ecd1aa52ace474cd9bb0c5288b66895a4323848a119a56a44309165095aa58b8a745c4495b090f29122e84b364e122cd112d50919b8d54b512a5618295124248b56cdc30e6f2743866cddee7f)))
(br 75
(k 6 9 0x991094cbf4cd0fd49d9a42d86d523a4fe1642e4e21c9d4c89bc2d2b4549ebf5864748aa3ac397cb424e8aa4443c255a4e87f1fa3fa4ecd6a93f22d6f23)
(br 150
(k 6 9 0x1351869d11d4256e2bc8aa1d32ad1f29c97684a4e30cf94be2a3dd271ef0917693e1445612ad2427bcae3aa51092130b4754acd)
(br 155
(k 7 11 0x4252b50d0b10ab725621d9e29ee2214ff2728246d6e2dd2221e1221d321b50949c90a127b8f7439254264f1d52ab48e843c753229b3149c3f9ee4ae5f1d52bf447495a3b0b49c848818ebf54acd1fa568fd42d9a4bd1b0ff2112b7eb3444a1e3a1fc3fa4c92a94879393542c67c9d86d5)
(k 6 10 0xf745467c9c49d479fa5f1b0d529cf77ea2c2947724e4ebb0ee3f92633c4c94aaf21d1649d77432828aa2e57c6ab3c84cbe365dd6caf8b74bc7fbb8d51fa991ee3fa955f2b))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part108 : ClosedState 218 (0x20010000a0000000000000000000000, 0x2000000000000000000020825ffe92c000000000000000000000000) :=
(br 130
(br 123
(k 6 10 0x2644d9326495626c3ea5e3abd27e7c93ea524e13693a5c8395a3626cab23a8dcae4a4fd1f21d16cd12e5ca4e49e36c3)
(k 7 16 0x4543e936859336b23b251459d94596d04a0a1626e3a51572cf28a17b418e94e30cab2f4c98fc6c4799e46cf9af8959f31b2746f3f89f476323e49ea7f1d5584fe56cd159959f31d298b92a45c8f92164da04a92e52e2a5067d10b4b946549f26f0973e8de9d10a4487f3eaf6823049d2953210e2054a7f0914ea8d4e27695a744acde858b6479fc3face8f87f95c6d8727))
(br 100
(k 7 15 0x812ad327bc242ac8f439ee11e9722d36ad2467b84b9ac26f094090aa34daf48aa4a15647c948dcf477212388fa9b4288b902974487f10a8aa3e92a2e84a5c8b2128fbdc8f92645c6c22cea909f28f56840a2d1715456a2f1512746d1e1f43ed35032554b347ba36c3)
(br 80
(k 4 5 0x23a9d2b4819ee40986a5)
(br 85
(k 7 12 0xfe45e7e1fe3647c13aa5496aa8cc9e422c7414652d08f4650a3aae48ca5aa526c2e54f270ea3fc25eebd1525693a1dcad47d0a4451d2470346c1763a88911968bda0c9c3fa3e96840a6d2ba0bde4a4b43b92356a1cf7458bd2948ea46a0bde121f29ec0d1b27abd4ac5297a455f32310e9381d51f27959254567a444f956d062ecd)
(k 7 10 0xfd819ee9388dbdd86a51eead127908b951af44757a2427ba3e9b109aa89b4264acd4e88a8ba4450acd2229d0814d927378f78f93ebd5c84568292b34c317a4ae224ac818a844af64a4567b2721292826d3a47c257a61bde5a127909464ad5349c214759593f097baf63297)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part109 : ClosedState 218 (0x2001000020000000000000000000000, 0x2000000000000000000020825ffe92c080000000000000000000000) :=
(br 103
(br 100
(br 71
(k 7 12 0x1ec8fa6e49cb616e56a312abb0ad93a569bc6c9b8fd2a636f71528b24e53a4a20ca73483fa572785a9419d4a3f456a6e52d3795c9d9a236a32ed0e49c66cadef092128d8bd10e84a15761bc2bc25464dcbb15d169b)
(br 64
(k 7 11 0x8b25624e85c9512a3095c9c93cdc95c6e4a8aa8446cce21d761c4671bd461bcfe496169506f5191610a22547251f45ea664e9b20a7b93d1f56a4959a071668fab5a2abc495156689b33434c8cf75e8cd1f56b09)
(k 7 11 0xb52a442a84338f69528c7ea1c3e95f48e4a458bd4ca6ca288749e4a8288ca4c995aabc4c8fd4393d9592551443ad66f0929c494fd2f45ec164e494939eebd10e45932b55789526e549fa871528b04850f379287545a6d9a49c6697a5acde1257)))
(br 80
(br 106
(k 7 10 0x12b26c4d89b66a8c8e90548d9aaf26a4d88710e9b4594651cfe4bd1f8cc549b923272518ff374d9574de164de331b23ea3a4630d1d8cc0c498f64292b4f50548d193385691295b343ea6d4612b51a6466a545694b486328719a3d8fa9b578abcdcff27)
(br 92
(k 6 10 0x1747b85a9765d2142be567d93c1485a4295845a1536cd21624c8b54a7a8c85d66c748ca9a8289ac663a49d050ee439ef1d23a84a6d0b4288cbdd0324e85a143baecbaa5)
(k 7 12 0x8b264952b4cd127828ad8e88b4bd9a5d20b2316a8a84ab0c95a422eb360a492b2579153ea121f52d11926d0949ea61f4854f987155292b26c42a960a0ee49d239ea9a852567b9473dd2b8d90b23741283639b94126c298ff2b93c159a81)))
(br 130
(br 65
(k 5 9 0x13715e216a343cfc9099a8ea4661bdc528de0f685abca55a94e28c5a96c7b42d1e0a73dabd7327)
(br 55
(k 7 10 0x4ad5f3f29c8d8d546c6ac7d5e15e4dc7d2366d1c13f506369b25b0b6689b25b0b4663a61cdc52a5617a9b295762549b2944d94b2b3f8bd33423d5252c75463544d9265297c26c7144c7c5d8f7675788d8f6af28d4f27)
(br 60
(k 6 11 0x24d2ab909b5c92a52a2c6aa8a3e94a24e8ca365d1f5724f52324ca58e85147f4464e85a7ca566ad4479365c90b23d6a3dd2a52b0c8d857ae457a964ea7)
(k 7 13 0x27d0b13e85a04388f71263f947279592727238927928eaa90ea9329512cd089668afa972712b4fe4f1f8d92b42d191c5aaaf12a4f94a6a86722d1ec31522a6ba4dc7b0f6af1ee57cac2be4f354667a27d0b1ee45aa59ab92168c89348d1954857a4d232951248ce31d))))
(br 90
(br 92
(k 7 10 0x23243b55151458c92b8a9199a92b6ad743590a2e84664a2ecd54a4662223657c9c408fb196acf49292591a6e95a7a0fb3d4ac4990eaf42daacd0f72be56224af9a92b8592740c95bde321ef2510e228b2309d48c975531d)
(br 106
(br 83
(k 4 4 0x22c8c90ea30873e8e2af)
(br 155
(k 6 9 0x10b10e4994b1b23615a8784844a4c3fa7d9a27c8755d4abb056a3244c750e4651d5288e8ff272570b66a8c4650e8b)
(k 7 13 0x95c8d192331f089498c31f53e24d5e4c84f47540a24379f44cabd4628caf15e9323aa58c89f13e7d29423d12528faa3126529fc4c926afa584f926cd294af50e472714657a861ee3e47c7f48c5ea7b1933d1c9aa168da8e978c3a12bb2bc8ed0e4e0de28caf50e97271fe8225e93cf457ab493c763287)))
(br 64
(k 7 12 0x17b1b4a82dc6d3e7f22c93c0c4c93e54bdc90a7e7c9198a87d96842df27da2abc3dd7a30d0b4b4b242cfaa51379a94a96857a8c5295e895e8a542c713ec2446cce5d95e3f87b4987f5193785885d654a47d3d2369bcae224dc42e8a8acac3a8a947d0b2482a4eb39a2a25f2cd)
(k 7 12 0x256f9564cd4742f52a539326f23a66845b367e8f92715245b351d95c448ec8c96a1654844a16cd24a96abc4cb0d7a19b2d4f6224552d21692abc4aa3e9ba1624c87549371532ba2843aa62acd7c92452c518ce832168d9ee5dcdc1b533094388b6184acf6a925a428f21fd1556952f915b1d089518ad3f8e275112bd66885cac8ec6449488c663aa915285a643f8675191d7b86743a254a8f))))
(k 6 9 0x1ee5191d3dd7228f031463fc9cf747a9429d164245292327212244a593a054657af4a39112964e818fe7bab44861252e569ba3e10f0947e06d5)))))
(br 93
(br 87
(br 139
(k 5 7 0xad1dc1ddaab90952b5aa5ec6452ab65ca845159a529aac9)
(k 7 12 0x3eb54cd29427c44a65025c83ea65aa6f0ee282795692a0eed55c8bd2560a254ad12abd8ca5c4c925829f25ca841f284a4b1b5e94a2473d10ea56ab244a94a92a42414811234a95ad515a9919a4a83ea55aabd4b8bd294828da21d4ad564943431323b90e5385e94a53c6cb913e4cb54de4149919a8c8eea512ab95084ca3cb91414d632d54b847a2592334fd2e6471f))
(k 7 11 0x50c59e9691ad46a97a52a46a1c64668d58c893d2d234dc84a3b195aa1c5c897c648dc8d4a29448e32b54f8bd09f5cad4c94794b325234395f1729748e861925aa3c5aa1e6e1aab52441f51d49cde3f47ec9d1d5092d4756a2249523ab56aa9423a15512b50da7ea5daa474fd52ae63ea7))
(br 123
(br 87
(k 6 7 0x1328b16a7b04bd9e4e9788322e45e5f4b3da749e8fd64a0a8c8c92d519ad84ca94c9119ada0e3f1b)
(br 143
(k 7 14 0x5143b8a8af4ff6319a52a6a4852d549fa8cd4c324fe4d8f62d4832069f25d3a21c9b5c8cd13626dfa9711d5a85d6694a7f10c28b0546497cdcff6355d6c6488b5a881ad4a727d3a5c866a6ca71dc6689e8709ba83274e5035e99a0e29b5a889529fc9b90e8b55dac938a52d57a15944682a2c9e0a49c9b27d9a15f93a0741929fb1b)
(br 151
(k 7 12 0x11d254cd1224aaf44abf44d87b44a946696a528cd4f909566a6810a5aae2e908cda993e04f3faac9b4ba7490a2eb912a5a93e475393f91d564c9af95947517a5c6c5aaa626d5b26b4b4e893a97055cd0c9e9524f4fe8c92126b6326a90c0d362328ea5ca905c87f55a5d7b210b753ad93547519a5852a6ca94663737)
(br 63
(k 7 10 0xc954c28b5f54e329d242a2a962f4cd4f8929fb41bfaacaf8b53269693d0c5e8b540c81359363e4aca128eaf4b52a2cd558ab17a2f632466b703afcdc52a325aa0a6485aaad3e292b5c9d190b55ea3a1932782d7e6f1b)
(k 7 12 0x1054453523353293430cd4897b3720a509532e4815a949a189110e6e6b135a59114a96a1dd7a465faab0b6a1a6c4da42504bd8ca4f030b513aa996d6fa589aadf4b56d57170bd9e93d828a4c9e32ad9412836b52ca0d250320a5296a9b4666f1b)))))
(br 87
(br 139
(k 6 9 0x444444ff434d43fc9d0b1099ea56939278d895d151b85d0445a363365633512c91924e85a93a52c74bd849fa4ae4f19)
(br 143
(k 6 11 0xa0c152b4ec4161641677930a0a751248632466d65b14a7e99a4653a6aa563d91757089829054d44ec86324148bb5ab7630c921c54a9c5062a9694182a9327449053b90525b218c90529d271be571b)
(k 7 10 0x15d6723246642416cf3b0ae37906514d548567a59ed0b28264a324148299c974e87742c7b6a91e465051aac92846f2184f50590a3c414c92d51e3db54538f745a5cac648c97cade19a82d7c418a73dd2e571b)))
(k 7 10 0x7edbc7f21231a327e96c849fb0b12b8587fa5a33272321ae9625e1621698cdc5ed2d570312ba08b542e6f1b156648ab959370d59b9927f8d91b4de062548f0f20f28f4aaad2e1ab051ec8c921b1aac3790620a9d1fa27af430a95571b0fe464529fd569bc0c8284ac0d569da5e3ea7)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part110 : ClosedState 218 (0x2001008000800000000000000000000, 0x2000000000000000000020825ffe924020000000000000000000000) :=
(br 155
(br 97
(k 7 11 0x49c97a56972ac479021fd564be565dc64939a68b8cf8c9171a71d12a4bc643b8ff27559212bb0914a47c9e5607f4a8cf51b4c4ea9b1949e362948912aab25d195db54232bb4b82ea244ba043f912a509d38a5556bd2324765e23c41a9ec123a41b3e4e267190f94fc9d56475275d88ec653509f14a4fa85823059f27958a7c65272322864ec106f9389554b3c1dd4f9389d54be63705)
(br 92
(k 5 7 0x9f23aad256459761771926a4d63afd50a946788b4baf4a2a9e54a6a14b1b2ee4f05)
(br 132
(k 7 11 0x3f51d11e3eaf449e3a475fa1cc9745a947e897528d33264ed51255684cbf52a13e955e9aa1cc9749c2257a348a150c90c9e3a484f749daa7f1ee4c52345d49b1a4efd52aac8ea4a5067a81c6c12a99568891f57a1bc91264ab325aa0fe46642d526a50ca1c9e431d06b258e6318988fa5092cfe37cbd4a05d52a853ebb)
(br 82
(k 7 10 0x2ac2ed4228557212572d14255a5a99d0c8b94b4ae8a4be5a4cd4b29f2b7bc64a59762872f559427bbf44bd56484a69ee90b552da889d2f455c74559770311d52d56f79a91b445fb311424f51d23a7ea8492cb5519591d324afa3a7cc1636484fd53c9e91d90a0a7f5585ae7a90a0b5f0fea9d3c88a629191d90a0a6f27d7727)
(k 5 9 0x46cbb23aab14b7ba363045da8c18d9e4f895559431b93b5425582968ab4e8a94663b05)))))
(br 161
(br 123
(k 5 10 0xaf09315e39a2e47091176abfc3db0c7e94b4ad23485aa83192529861acc36aa845c986d3)
(br 127
(k 6 9 0x3245294264a2d2b07f52aac4b94214b15648bd135284fea55581fe3a8aaae5e6b1153d81a54b154587b22d2e49d15508a555a54a592e425279192d49d565683598d3a79)
(br 151
(br 85
(k 7 10 0x264c91fa950895d9fad50957eaf42784f9387349dfa174358ba7324a7c85d2389d35943273fa9447527529491026b0ad35aec9395a793f8e2912aa1127f52829612909fdaa49c3593f1714a4ac65fa4c63a16489284d5112bd2562ac3)
(k 7 11 0x3269f2330c4654a6a93a4644f4b8c36489704ed2d92c3959ac48d195298695884a2b7b40c455259395e61d2d927b2123f49d5c95e2468ac25922e509173634ba2c2f4c90863d8d6464c6a59385e932529fc711e41f9ec3c98d8653c508a14a8ad3cc9e46bb))
(k 7 11 0x12d48495c8c8c8cf276821f32529429696fd3c864c25150f655d1c5d99227d57110f62cf095dc8d2a51c2be2b2315a2ae471d90c9c7e89d13aab5a54d8c8852448124da62ed4b4cd921f3271f229b4b52c74818c9938b914ac3a5bf4f2354a50c9528ab5e92349dfa6ac245292e559921ada6c3116af4a8c352cd321293c6484a4f232be4317))))
(br 149
(br 126
(k 7 10 0x91d3c61a3b6f26a5c852ae68a8ed2ca0a8b3d14153d1d8c8a52bc8ea129726284aae464951515f4518255d2e5053591c25932f26226a91d5d2f14b4f848d35c884a46c92855ef71114753d96979285678c8a521257a8d9327)
(br 82
(k 7 11 0x25b0929a9097a2f34d2f60a96bfc54e6a4168aa6c744569aa289d2f59227445b24d6479033fd2d475425517a8e99282a4223b212744860a96a8498942c92ac9c939fe9692d5589564895828c941464a2cfa0cc185513d8d697478a8a5c8ea6b2322ac9989154748286d8eaad427f)
(br 60
(k 4 5 0x1926d1f44b8d391a74679564c992ad)
(br 71
(k 6 10 0xcf24f213dc5e9aa2f495275861472796a5ca107f5ea2a6a9153555e45586c91469089d20493358d522e8e3551d7bb4c4765e7b86997ca10f69723696b3e4f05)
(k 7 12 0x2acc930c30d926b2844f9f41ff194b8891f59255af433c7d8c857c5592ad127519ee7f9861ac4c93f151154864ed51831d173173dda622a3fb0c8ebfd5623a7f8c927a8ed064ed5508ff33c3064e678cf2a5fe6b11533e4e255523fa84939f60b6b)))))
(br 130
(k 7 13 0x3e4619722e57a0c352d3693191423e53a2e57aa934c7cc94549a72d1521a71d609f24d54a2a5ff331423f8f214a5ec5549a58f918653693191f2a98d827587192331d55cbc2e66a152ff2ae660a55ec64a9474f98d8a596c8c4b62a2f5824e94a126af0f247b0ca5096a858230df26794b538d8af4b4c14552312d67a2a91cd423c79295f31b3d87f264a12541aca14ea443fa955727)
(br 105
(k 6 10 0x1dc7f6a8af49a547e89533926419171da8c618c38b9ac27e2e8b0794888bb5586ab1926a9fa1571d46666f7)
(br 85
(k 7 10 0x12326b2f49c7fa4e6d2967b8d71d08b214ba3692ad514a61885295ee359092952abd14a23aa548ab42631749c4e94a295423547cab49d48cbcd626250a9454e3230ca58dd55ee4b42fa846b0a535ab4f27f22a6a8aab56121234c66abd7f91b4c5192548cb558671)
(br 80
(k 6 11 0x993242bcc364a742ec979931b0c14f66b4b8c88b3f85da97198e92d1eec97e8fd1fa8b0f24aaee46a522a3f63628e4e3f51d2753349d1722a99a2c20d865784ab0d4b1b8c88b116951fa93a8e46d5)
(k 7 14 0x20693a9454bfcaf0799395e54a4c5489d57a8c8a9fa2a6bec304b28d876b0ff5e8995293345d270cd2abb12f5291b57917199fe8b0979ee4e49d1746c4c87d2648f52bf45292d4ac558622b2f0f32746d175792f4cd177fd2c5187f2bc8abfcf63fd160f69512f4c8f6a51aaff5dc8c1e62e7b91b8491b45d862a5fe13aa3938a0a3b2745c3c8ff35535aac8c8b9177b09d6491548c96bfd7a6ac6e3283))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part111 : ClosedState 218 (0x2001080000800000000000000000000, 0x2000000000000000000020825ffe92c020000000000000000000000) :=
(br 129
(k 7 12 0x1194852314a929458e8ad49445a8b1da1909a090964a472f13d8c89296ab93dc9cb5c7c4898616a64a94c3a2893cf52f17a8ec85732b146324de49464bf51919228e3b27918fda588ead5a649e562431934e3f1b)
(br 141
(br 149
(k 7 11 0xbd1ecc30794dabc5e96e20a9b57864c9d477323e508f24649326d2a4e6421ec82b0cce49c2e96b5766d466f0963d8954c5263fc389932710a4664abd186a9518af3fd174b21217b05325362345091ad511abd61884a3b4f1929b45cdc4a84aabd6a2b32747ca68ad4aa7a90dadaa23c2dd1a3052b793245a96e5c91f4747e0ad3)
(k 7 10 0x8d16ea523c9f4c42d48ea123ea3517370b5ac8b53265e82c7c19d2a82946458a322e6228c51a0a6f8fd4c5a9a68e84fc9e0a2be5e24e92b2497cb410f4193c163e34c69a7c2d63a8b9bbe4698b516ad34f882af53d2632d09bafc751651525414a2a632d0bd4b517370ad235aa82b4e3f21))
(br 105
(k 7 11 0x424bda771f29e56a764d93f2709b4766e50d3b12a8e91a5688d2b53e9b938ad22c4f96a6acee3f211215c95e23b2127d5a2d52a23c8e88d9389ca3642b98284da0a9f24218d82956acac8aa423553b1aa9b93a6ef9)
(br 147
(br 149
(k 7 11 0xad2d4608a8a2b193064282af48e88f96aa4618ad4d8ff294d560a545a8bd245aa3e94a354a9278f2354970b5415fe6aa4c8c890c7c7d82a6d2aaf16a548af4a93715e952a55a4b5091928ca0a96ad6ff1824765a84cdc9687d216128f5e84792b4b089608b584cddaaa3)
(br 77
(k 6 11 0x2deb5a3ea31f246642828af0972be0a18252a5dab213e686a7dec1e5216492d1e44292d4a8857cb060a26e8f93747d5ac917a3c89560c15464845297ac94b42e4f217a953e583054bd4c415069f)
(k 7 12 0x47c2d4e65187c92ab51f248e42a31d884a4a8ecdd2d146979253564319a9890953370615aa0d3e2a420e325aaf45c8c64a9529723a61aa67304aa9642484e74317a51d3c3c8a92b56a9fa59ac39883518afa588ec84c616a569e53e7b)))
(br 165
(k 7 11 0x5ea42c32324697a485728b3fc1728ec847e91a8c91990c25161ad532228ea2d090a93588d2a42f4d650c6517217fcdc8e92a548bd11aa528a4165a304b9aec844d48d5ec25fe465052345153196a5496aa5872b2329686322e6e30c8ea2d4f97a4617b0912d4d52a1f57a4b552ff152234988fa9712e8f5eb0e56a305ea2d4352451517219784594ad50a9278f2b912a3c94a5764284bfe56af)
(k 6 10 0x1373544866e6ac744adaa4ae6ec31aa1ab2b0c7375ec24bda42b5ac69d91d4854326c909f33b978fd424b9486464ed437f9434843ec652d2424aa4682b543cae656af))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part112 : ClosedState 218 (0x2001000080800000000000000000000, 0x2000000000000000000020825ffe9ac020000000000000000000000) :=
(br 127
(br 138
(k 6 11 0x4149f2669a92351af451c5c232bd2b5764d9334590655c8446e322acc94ce0a51846c14a313ebb9a8bb28e2f4f2928b92326c5eaae4f43)
(k 7 13 0x9f22c8b88b4cd2790aec90952ad23a4859245d215289f60ad448d6a9a9270be46cce4ad212571b3f976ab26a2fa34c93588b3041f48b4dc8c26e468d2564ae462965aab325ee0be3ea3446c743f9933116ac151af4648a92ed1a2643f96a9f1464588b5c8fa8d3245e9515553e999338faee4626d1b23a4cd214faec5a9324faf54a2428e88b26d6a4ea7c4f94a286b58eaf58305))
(br 123
(k 7 11 0x27cc30734f992ad2124d94ab5052cac9b319864589d116d31368db0d3e30c61be5530523a5c94a47e46295160c142656d34f952fd2465288fa344091a6f23f1b4d822e468d5c87f47c8f0731fd1247c9c8fa6c52a4645ae4958a547c2556bd)
(br 139
(br 81
(k 4 7 0xc311a4e96a2e57a48d774f0c3959771f)
(k 7 13 0x28a46d338e9f33748c81a365f2065da361769fa1e7c849fa34d233f5095d869ae51d22b312f6374f0812566f1fc8f559435d9192ecd335c9c4654a34d1b4eb0c5a9fa3985ab4d56204a95d916156a115669a2ca90a795b1b8e9fa2867b37176558ab93d0cfe2329baed1e0b59ba46bb8fa1c6986491f635d98630e3291850973251458d852cc5771d30e6e1a6b930e3f21))
(br 143
(k 7 11 0x2748ea94b524e61a2a2ed378ebe4469234e8f922c9b5a9154c44eb045f2e57aa329a98898af4f916a61b24d39285c987352f4c934e2a17b3196c8430da68d8d313ac12964e24ea514a8d2e49d9a8939365ca7c4693ac39088d1865cc55235491d13a8ea9451a4e8dae57a1829b2ec266a53b93550656ab07f28d3ac305665727559279bc75f305)
(br 79
(k 7 10 0xa0cac9b16abb14a47891cde6a16ac14b541959f26b18624c831ae9e1cd365d85cc8cbb11a9b9a85e87d2f54a4e9cc7f13a8a89d60b4e570518250a32829a648d1513ac124a8c8c182cacd616a609cd362d41f4e6a52f57721)
(k 7 11 0xa91f3031563e53d81d0c529522f556519872b18654ce648c98c8460c1482aa576958a53e448d1d5d8a19dc847cc145e91d4c64230e0b2b3fd7c9891b7c89baec52a062e57aaba18f9294ab30c1066b4157a549cd0310554b4e568f0ad5d92334c9195b159e8529de0a2ec3f9dc37a360de739591e3fc142ecfa17d365ca8d7a2f44791595c15534f))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part113 : ClosedState 218 (0x2001000000800000000000000000000, 0x2000000000000000000020825ffe9ac0a0000000000000000000000) :=
(br 105
(br 143
(k 7 15 0xd511a989324c48c91e7ecad176aa2ac32322853e0fad54cb04b52368a936c909b7e92a555aa3556a649250818e91a92bf4d55c881a6d3b61bdc7e8c16a8b91fa8ab0c8b8b952a31566a95e6492d1aa4ec758227496a54a961972304c92bc6091a3053ac32e66b05192355821763053ed5988d52d55e11e548ab8a9823053a46c142553a5084fa6d2b988bb608a18ab55863557321)
(br 123
(k 6 11 0x1052427ca2ed511d7caac7e93a8489121d562aa6d254fd2b5369f1f223cc1a78d53061222c4aaac235aa3ea7d36b51174adaa7eb245a9fa828a7c5daab923a8b94f829fac3)
(br 139
(br 87
(k 6 9 0xd550c548abf46a96af91f27913a3f5aa5aa547e840b54fd649721ab67254a15ac6c2648d204d54a8368fad543848c974ab5686bb)
(k 7 11 0x40ae4474f95a992619e446d826489530586fd1722e4469f28ead4f21227c9ac5aa1d76246b97e8c92d46aae6566f08d5a8c17e9374d5434c5216a8ad1326ab04a1a56609f2b58e89ea4231b548da5625695a1bf5867f10e7e8873f53a3e450b552a5688d4848709560a3afd5d87d2846a90e91983095a8c12742acbb9ab55869f))
(k 5 9 0x414b39365dbe4414d591a3b4308f4e8c92748d285aa5a8f947505548f9415152d52b2b))))
(br 93
(br 127
(br 167
(k 6 9 0x123454a31129512aab22ac914a57d924e53d4be329bd4c48d4bb3a6e2345d2466b4588b284b554896c8c97a6e91d2c26e47334fcd49a8359433591a624c49ec8e364f4a94d49ac8c2d66a91d2e2b17)
(br 155
(k 7 11 0x97a3288a3b6323b0923e91a3b330a38e91d052cb51dbbc16a72708cb065a8e90546696544a999891852af583050bd60c764f212328e8c15251d8488b1fd3190855af4474bd84c8ec623a9f20abd4c45e9055493f2393cd48c95a2f66a4863a5351d29b514d6965451d2a66717)
(k 7 12 0x4652d2cea325b2f2670525e4be3249ca4a3b33828a4c152796d4ca8aeaaca0a1432f29b0554858e5e82af5164f8bd2aca4a9b23b39314b4608a943c164f3514d6a93b4bd5f2ad278c8ab5dd1b2bf3326a30676a2c9e0a57c25d7b5327e5b212824d499a831591a3317)))
(br 139
(br 155
(k 7 13 0xd523e3793ea525cc11fa6ad3c13f233989526a8d2844a97a9717a4ab042ca865092f255353494d4d51aa511a50a7dfa534a548c5298291d3c4d54d52982876ac2440d1b528a540c4fc957a2b45ec24a6abf1b4cdab311338c8a17e843bf4a19faa1bb9433f51911b4cd4aa1a68a146c27e8733988ad2f4a52858228709233634bc742ac8f91ec9266976a87f204a52548d25d7ac3)
(br 143
(k 5 8 0x8a9fac31aaaf29a0feab4399257d0429afda2899cbe3b191353566323)
(br 161
(k 7 12 0xb926b0913e1fd56a517252a5c475094c66a88909186bd354fe475097e8b9111559f2875ad041566a9fac3426be354b52f4528530fc6761a5e5e17a4692f094789757b24979fa49642a591d25e061565a9021ad2ed51254f54abd446d3192124d4b917357a787e9aa9f93824e8d4ab555f23)
(k 7 11 0x10e7cad458e6a889794c4a13faac8d96a1e48da4e951ad935f0ad284fe2f46b12a1f57ac125e9aa4ea56482f4c993a6b092e449ece50a956b4b2e231f4b8e945476f254d3d5090957c84aae9a1faa160c648495e5c8ab42435ae4af24e5cde4a19a91b2e4af2867a4944f63693b566323))))
(br 87
(k 6 11 0x4149511923d2e82af427646c1636415aaf917a6a86a97214c89469373b15246d160a2df4d1aa56d1632534ad4c65b2120a9189541552102a520ad52b5f24ec8f46c3e91f431f2448774ba557b27)
(br 144
(k 7 13 0x184c346d1aa68971f536d514ab52364daf40bd64cc64a2f4ad3066b3722aa69355368a93c64a18bd9a8b94d91b30426d192354d8d88d9ba94a6982b99d94da28ab0e69f13bb6be44a89b2957ac193c146082ad4aabd36632d)
(br 130
(k 6 8 0x11522b3b26e96a2b1d1562ac9b64a6f272764ee2a08b8aa368a294a99692d17ac193cd49989b8d8a6c6e7650446cd4a0a872d93846a3c9994393aae3af9)
(k 7 12 0xd50d546881c8dfa2f6323e464cd64ea517a7eb0c5a8ab24e9ab24b55e935454ab2d55a35448d4a61aadfa294ad24656bf448c8ea96062b51d7cad4368fa7eb250f591317ea5a8e830e331546d2da988d11a50bf4a91fa5e89f8ab0c99a5a8ac745062b319a9231429aa4b371928da6c9bb0c4ddfa4de6aa0ae455c76062373115650e471d7ccbc6489916ac981891b55f22d48d0de6a9029712d4bb0d7aa3))))))
(br 130
(br 124
(k 7 14 0x2944e9aaa10f2a0a8a8f05290e831be374f12708eaa6669092d4d54193a74d59584ed849f2249aa3b2b4ce7628c448d527547334d8529cc4bccd5609da0c9c9da4e9593e51a6c9da829b92d4a93a64aa6371f0a89963e4769e112299ab1f3d8a7a3e9d23ed54d84fccc9a96b3f93626e671f5593913e13b418fa9f2712a4e89d5090664aa44f9271de9e8fa6e36f7)
(br 84
(k 5 8 0x1fc671f4a11424e9728d236275ee7f9ec9d9373fd1f4d8ff13b1f95a5c8d91b8f846a85ff15)
(br 79
(k 6 10 0x284791c4d6454ff12528657271fe718d956732eea18733567695936455564dd214ae367f0952742ad3b35156bd6089ad2d1b26d4af7)
(k 7 11 0x9b1576b1128c9373b46c2be4e25def4325a8d9452958337182528de4b92d29aac8c1b3ccc6093a96c9c93c6e3e25c4bccd1b1275195e2952ea115f677fcac26d3b8f91f3fe562367f2bc224feab11f1fcf6559369711f5443fc948fcad3b695291b0fe978892ae9ea1bdc9592b46d4a4c92a554959574344bfc4492a24e99aac93a673b46eaa1369717d4b1f6084d9569da371f0be8dbfe2abd))))
(br 155
(k 7 11 0x13346c7b8f724f1b50a7c7b91b3dd42136f74bbe43f9124d5824684abfc40dee2548d1f5469b4b88f081a24fea50fe6b11f0ff55449024682e9127f52bdc4ba5556bd0ab19c9d1f2917b94b3246489f55c9c466427ca2f1b3f92b2568dc5cbd13a4d542f9519352ae99c65270ee95a6c4a8777baad2ed5)
(br 150
(k 6 8 0x975ebdc25c93aad7aff22a419563dd279a81fd7af77cd3c3f5467b8f7b58529faf72a727559151eeab20cf9486371f22a8d8bda59218f84854a4aaf5ff2b)
(br 100
(k 6 9 0x4da368cc7c5192e28d1b8fcac49e5655a362129740c5c28e664ecab7b84da7457c964e4ae2e49e36f91f2819033689740d1a4ad1b0daf96ac545588da362a2951b2331f8189745552fd)
(br 140
(k 7 10 0x55bdc9dc24418a555b0441895c5cf74bc944e9ee3de9a49cf74f94b102a6bdca2a6b1f818f71ee2964eff5ec743dd2a2752512b88a54929094aaf52e6088f94553e971729aa5a5f2b40d4afd046a8e56558af04ad16571b7f8bd1fc3052aaf182a38f921242af2742f556c19392b12a55884cbe571708ec9e56ff24e243274ce771f4bb5495855d3b95a6b2f29a6095e6a97b218f92746dff15)
(k 5 7 0x3e49511a4a87f7ca747b86b23a8fbdcfe1f2f71ef552553abd12e8a9eefd))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part114 : ClosedState 218 (0x2001008004000000000000000000000, 0x2000000000000000000020825ffe924020800000000000000000000) :=
(br 71
(br 105
(k 7 11 0x1127bcad0b09ea43471ae5685c9c9084de3b2b7b8d593a2a7d1251ee850d2955e96e49d1d42c7b6a86d3dd32910f7484ea888631ec3dc242e9f43da2c7ba4e909bd7a484f75bae495a36254a3858f6af)
(br 100
(br 155
(k 5 8 0x42d270a395a364bd1624e738590b26aaea4f2b6ac243f4a92de56152a38d8fd2dd16cd)
(k 7 12 0x10c93c2cf70f67f2dc6a9f428dfa4652d8590922cfe484a393a9493888a2a84a4a7b7e8611f552152695bb346aa165b9461a4b7418cd0ff4b0f754a0cf6af1ee3dd5e1844fe5711668af3f4472be57af69fcac9fc2cf7848a50facd0f23fa674b9384fe121ed5f2b0f757c5c9593333d4b3dc9d063dc17d2e18ce68ac241edfa3196ecd07b6687b7babd1743))
(k 7 11 0xa5425470998499a4250b22d4b2f09eadd7727212426164264f3702de3a9ac266e44499146a52de7e14acd93cac3293226243a66122dd226a99a2929abf50b5288ea1caf1d48a95e46d0e9912b4ba2a66a965aa126a256cf25e2224e84b3c4854193c549386525612975e83e9ec34a0c508c6872bdaa4752742484cac4ae1293a2e488c27b1fa90a2a28a2c969fa849ee90a854b19)))
(br 65
(br 155
(k 7 12 0x1331d16e25d3264d1451b542acfe22cde1f4a14f99e730b72acf22accf518ab7b84aaf47ba644b956d58492b0dea3264b70e25b8feab93a445594212aab88845aadf21252e8989131b37d0484a863e9a4f964921157436ab3418e7e3786f5b884a5d9e23a2557b194fae46786aa223ea7cd62dc4c9926acfc54a329f8d8fd0e46aa44379ad5687)
(br 80
(k 4 7 0xfa7f95e4559ac92427fa6469a32d5)
(br 62
(k 5 9 0x13f3fc3fe3b2d19e25b215b9415e9154c93f1e5aad317a6ac641bd3a33cff4b8ff35532c9)
(k 7 12 0x1fccf1ab3d22e8493245a54f71aa48e3b212226a8a92dccf64b347b8fe27f0949d222dccf354c93dc55993276694b49d333dc8ecfdfe0f2256329f5791c7f93f49cff969410793f9419fa446ab342de3aff5591d13e27d2abd12a2bd3ed525aa0922996986abfc6aabc45b3593311fe9a91616f4d27437cb55624e6f33c4badda64d511212909febd1fed58c8ff25aa08c245b35926b))))
(k 7 11 0xea938e6970991ccf24aabc17c648a5509be9e4753504bc254b192ddfe3343c99aa157a2c7f95e379270d74f2bcc925d7a12a429bc9752a8c378ff4587d13acd28d5e13c969528cb3c3ea7f2719a335528cbfd2e7b0f73f8fd1fe5e21642e4f3f1425bd3c424f7a7a172f12e1e4892864a1e4a14c9167f5294f1fa85cbc4b9167f6692f1211ad6e0e69922cff1d08b3f8e250b35feab)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part115 : ClosedState 218 (0x2001000004000000000000000000000, 0x2000000000000000000020825ffe92c020800000000000000000000) :=
(br 93
(br 77
(k 7 14 0x4b4d326493a46484953b88fc843ba55276985652334c9491c2424612d523d2ebd2a44bbe44c96a2469911943a951f4585aa6552485272542b91e8d12384a6648c90a2e3e975ebfc5e869a868fa54cd9384aaf52eaf0b58f866c7e0623a93ad5237c8511849722a10a8fbfc8f4bc857ab7)
(br 71
(k 7 11 0xbd1aa4bc5ca795e476322f4a993adc9786acfcbd17a9712a90b4e4ecf2064a9527f96e3fd562f47fcbca299a7fc865a14d4ab548b95ebd24ecf2de322d4992bcff15e7f8af5ba323fe5b2169c7c24c876a9324588bc648b34c45cd2ab0fa44a357a2f5521328b2a42152590af56e0d22547fad53246c5ac852d3f51aa92424a8850de911f4951dd2e1cc771f49546af59f37)
(k 6 11 0x45c8baf48b1194595255a1c2a4bd2564e14ad52e4ff4b89525af92a50ecf11615245a33154b44b916a53e64266adc8d9236a88da557a3349521c976785ea329695f213356e77)))
(br 103
(br 77
(br 124
(k 5 7 0x9896e8f96a82970fa27f259b89545493c9636c9)
(br 79
(k 4 7 0xf710a484773dd5e8d15ea10f21ab274a9eed3)
(br 84
(k 6 10 0x1d49188f3fd469091d7baf47f847657257ba42d328415f1b6693f34caf0cd9fa423352795c6e4a11ba28af46d2b92b34fac924a8a9ee23d1b2bc5153192c859299)
(br 74
(k 6 11 0x49c8dcdc8da5b1f4ac445214ae5a3dd1b8c88fa5c908ea49cdd273dc8fb55a61cd1b64c943b877698fe2367f1cd9299)
(k 7 11 0x13734c69c9c84a5c4bcbc5792d24e91cd42352ed54ae1224ed32126995e8dcb493c664b211221c491929254b88dc94c22148d244ff3549392e4b4919bcc48f8488aa344dc8ed314a9fa3e354ff23e56973ea8c4856b287233b92553d439f87d23cb93565611f35236d52151a4fc9ba332b27e2946a9f48ca5a8f95c252ef7)))))
(br 143
(k 7 12 0x21d3b0992d51e5cc9cff12a8ca5a7324211a952f5215c9aa7fabc66c0c244b93fd2e13e87083439dd5e7b0e62163dae64a4f885a36775793b2bc5cad45a91b4b55f2590b4c14ac992846af49f25cfa2a49527d6a192a92549f0fabd4786119ab506aabccd5a8fa9f057378973eaf506a3)
(br 71
(br 161
(k 6 10 0x12b296831ac7b13ea58f67324ea59278cc0c4c96a909252d632f70d6184b54a8da40cc606d474a15ab345aae47b92aff3da5c4ac8e984b535890c9cf61ed224551d2f5fed3)
(br 155
(br 141
(k 5 9 0x14a2352a7f1cc5492a3353e212c95ea8c12593af4a92565624b279fa42d3)
(k 7 13 0x3dd3f4b12e54a22a09352b71d1ab1984bfc84932194d35a8a92329f2f4b727109518bd7b9a612a5ec9cf734ea634d3f3b0cd25526234852a47c8a18e91a349fc5e96c4fa0dee2f45aa552e193250f78c9f4b5334465274b90a4893f0951842af49112e4291d3dd524aae5a72b13b4252e27cbd2545ea8e4e25c6496a43a8e7e152a3255a70b))
(k 7 10 0x54b34951dc2f506b710b4664e4656f0316e54a3208d4fad484b26962329527d06f71194889516aa96692712ab55c8f7255fe206630d6bd0c25aa5506970cd5a8bd254a964883a387d10a2e9fe48c24b54b9192d4c97ba8c232f75e9920faa3254f71eeb7488909197baf47baa44ba5572d3)))
(k 7 13 0x3dccd27c7fa5c669528183e942ff3f85ebfd2e930b7488a925d7257b4c1c4d31a73f4b92334dee3dcaf25c2424ac9d2e579ef191215e92ad30d54bad57225d3549d1912e57946bd7f869c846690ed50f295a423992b7bae49085aa8c9734e5612eb925b2b85a549f91993a5a4d4d514a9911993c964224c96a7e974a839a44ff04e9fa566f27e7d51af449d21668b54ed2b8ebe66e83))))
(br 91
(br 102
(k 7 13 0x5143a9258894a908b9485161f475549f28307d548f945a3c454a57ca6c23d4a7c852be4529f2772424854a7ca3d16ab1218a92e4591247c8d8e66b54847d2b1ad2ea98888aa6c4dd168f2a4897cad43b91e225155950b9088a9dd1f26e060633c912b508b5588b8dc55f23e4116ff4186947a5d52c9)
(br 123
(k 6 8 0x4ba0c8f11e7fa7c9288f8eaa47c9522a5fac91720854baad4a08b4b89155cb49288b4b94b1947af42f9f22348fbfc47d727fc641d4a57fcb52e47c42a3d569b)
(br 67
(k 3 4 0x771367ca2c455fea9)
(br 158
(k 6 11 0x14f2bc909f327096ccd275ebfc4f9921a66b5e8d346c8f1a7271f2af8b84865abd7fcac458ff3591d908ff649f220c7f9279f9f252a3c4fcf9458fe4b88547897529ad7b3722a7c9431164b9ad7a9b)
(k 7 10 0x465270f992a3a296322cabd13f96c75ff2b14a92a3a08f5ea77351a71d93845a345152ed30a99f94b2d0d3ad9279dcd5ff371f28a8c9464972bd7a2bc84a5c8ea6e8b7fa6c2948d9b9928c845a6caf11657972d32665ac662a2bcd317a69cde4a534a50a592d1455a6a5abfe5b1f)))))
(br 87
(k 7 12 0x454a12a44faf45e91e5aa545493e12646c549f1e498a56574f23aa38b5918f22e4b54ad0c3551b5e93e5a847c552327d4618c8d8976a9bc8d27c992d52b1f09b4a8c909b4a946bd8fbfc27d464c52a172953b9211fa51cae3f17)
(br 79
(k 7 11 0x3dc23d561cd1f1ee8f45bfc6aa4e4a8ab355273fc7d0a996a3c479edee9b1421ed1b7f89512a42a12f74db043e9ee237151edfe47d373dd1e1824552d8fc84951378e89bcd63e47e2207b6a9f47fc7e4660bdd36b5)
(br 71
(k 7 11 0x13f2647d0979b9194b44ccdd231d02ea44991bd2e44c2424a694757a2551a4751f485aab91165492ab517ac903db55725a8455931f458f722ac95486f2651b09fbdca33e8de455329b11a8e8429231d37aac90a3e8a897156a7a3ef78e87ba5d21455196aa2d7aff)
(k 7 12 0x2143baac8e9aa4592a47c7fcfc35a3e5f2868f9ed7a60a6c354ab5ea1220c8897a4688d6ac7d721379fa863e893aacb98faf43793f47d7ad54d8a9a2e9f9334feb6464954588b9daf4c91524c47bd0ca1cfd7a9b1ee909176a98245d924551d116635ec7dfe97)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part116 : ClosedState 218 (0x2001000000020000000000000000000, 0x2000000000000000000020825ffe924024800000000000000000000) :=
(br 91
(br 94
(k 7 12 0xc2850ca89244449226f0ca8108fbde4a05e6b459a447e568189ac7e7f4111622e424fd2740d1f6694347dee8d1094b88d0e61be2a3aa44972159a425252132390892c7c4963f417baac24f25909463f495a87257bc6442c9f9c87fa3eab4282769f550e64ba3c506231f3788ea169715e8f88a8927e8fa44a512244a748fa164a21442a043591e5310a4b94a4851b678858ac651705)
(k 6 9 0xc18e83cb060a8d0c182a74cd2420a26b4588aa2cf761846a0a8b3dd4a3ddfa2248d11246c859a9f11f8e93a18646c7dfa22d1f2ad9b03))
(br 103
(br 94
(k 7 12 0x23c909054852312b2ba3854c866ed307722d1a2552125690cdda71b0ee34d053dabc8484967e2448595c1492c8495699091ed5f271195792148d274ada6256afa092b4fc829a71f10542a3d1620b1f243274dd2b22d8610a8ea7a92c84cd24666cae129720a699434ad2e50c924ac47656d312b6992b4ba2d094292124b2b12595c6445c151ef7)
(k 7 12 0x28e91cac46a7a8ecdc479431923a919434dcf723e32a51434dd1b0547c4766e4ad4391b3412e45c65868a89722e0a4664a6691f48d1915e4b91649e7b0512e49e32919a715494cd95a5441509468a55092746ce64255e19a82a3450a1d1647492c1445a126088b47cadee9f14a7e83d8cb051d59aa9))
(br 87
(k 6 9 0x5acfd4f12a6a8a35ecacff27e54a424a83da049125546484a30ce36a54c25ac7c2431928422d1a4ac153ebb)
(br 93
(k 5 8 0x4f5054748f16a52c7c1b54a354b543a5443a4e9b937829274149ea0a8ecde429f14aa9)
(br 105
(k 7 12 0x414428aebd2048b30c26e858e91d51cae22cd5408d54692555cfc6a8d5908829ab1f959bc2428eb560687040927036a9114244763e9fa2c9312e355059f9bd7a8f2ba9ea3a2d4d58f9521dc2b8df5326e54ca38fb0c3dd339b88d2163e8b4253f24e0eb379085f25d463553f7b8c323e8b82a3d7aff)
(k 6 10 0x26e8b14645a3c82845c157a24f05266546b7379093708f459430523a9ea0b2795a5c12e8d4f5aa5e8d5305278ea320ef5f27cc114660c7c5293f438285ecdc52c7c52a7e06f7))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem part117 : ClosedState 218 (0x2001000000000000000000000000000, 0x2000000000000000000020825ffe924024820000000000000000000) :=
(br 143
(br 93
(k 7 11 0x1571b51d1a6fd2b282c9c23a93c15533f2822d4a1296b248e5e66c0c2956a3351224a46c14cd3b9272d493d76332112e9989f9393349d1e11b05334d534d1916a66905356328f90bfc8e9aa66891d3c97a43194f93748c8ec64ee2a50b1ff3714d6a9fb1947c5c117354a917233216a846c8445cd60a4159a3348d1198bb551eaf)
(br 103
(br 87
(k 6 9 0x95a55211258da42439ec3356e2f4fd3da2c8288b1ed7a235192dd3f34c2350b4ac9e5611a66ad482c964283)
(k 7 13 0x8ea0a9ba947b1214ae368191d1ce4e8f0a981a1c7f90e3b91e414cda090592905619053354222c81b0d4a2327b22c8ca0611b03459ac47606835aa5c46e0a46ca09168d24a46c85a620b2552942b717a4485ea0b218ca562d47b9f92b26b1948e062d4c38d88ea0a8d11afd1425a8b64b99c8323d169f))
(br 97
(k 7 10 0x8b275371aa3063b1955c4dcd64595122cc155c0c456362ad1b4ae4e46cab22d3e20a1de664864eab24f2b4bbfc5291513b2746c5292ea90d349d1a49d3b3512e25c8b3e8972a48b4693b2182adc548a9558bd14a60c74fd8c8d53050e4156e12e5b9830535455c5d0617b1941454a1c6a94d828d37e89728d7aab22c4664281c6ceef7)
(br 105
(br 91
(k 6 10 0x244be1f5254b8774ad198aaf45ea7412e47c75255ebdc46a32929192362b210359127d22d1a4753513a9aa4a8ecfc99c8c4ae3aa0c557a2364305)
(k 7 10 0x5060b2b22d3b116ff0fa378f61fe774083ba0542d524e494d523a6124e6f3588b45d057faac459aa4c53f4ad4f5584551d45af45aa42ab7fa3c29b333f4a6a4b216a9521073f20a6aa4b210ce41a548da16558f61ed06a30ee2b8f68f5e85ec846a8bd51cac242d54a88951aae2eaf))
(k 7 10 0x4754afd0a5235fb3511a4fa33154842349d485170526a8a843244528ee8b5592b4652e22b199087d22c8d13f8e897a091eab157257b93f12b9fa5caf24620e2a4ad2e1f632a312e418ee1379fc74deab2465292e13ea0c5632454a51dc8f55a2e0abd12e45d032f62a25e6e2ad174ac8ec0e4628c4492f45152ab23aa08a9a29572b26692c860acd)))))
(br 149
(br 71
(br 105
(k 7 11 0x35425d2abd22a4843ec157ab70753ea124587d499154c48ecfcde2f5214156e3f51541586c703ca049522c8ead54208e9f52593c149554b3c09392c757a24b1d7e9254749fc85aa1569712754b3e0af7)
(br 99
(k 6 9 0xb78ea94849069a92f3dca58e8bd29a5bc744ac45fa535358ac64a6a8a2953f2bc9d93893cfcaf24e558588329e57a2c4eb0d6e12a4e9ec2f4f68313a972855305)
(k 7 11 0x233213dc4b95e45c142152e8a83e9169782b348da4e28e46a5c46ccd1b12f277f9055bb0c4dc6f0815a96c11a9f2d96e837b90330c83338819ef1942ca914ab74586317ab712582a822d6a23ca127b26e8c8797fa2ca8a1281a4e3c87b46b0d2ecf)))
(br 59
(br 103
(k 7 12 0x63a0c84a5cd314a4748d33446a94919a69baa5265b93f4f1166395222c8c9431b5b9414252eff067528a55491941482c550934d034b93ec312e299825b84699aa14187fa350b285193d8bd1423ea55a6af)
(br 91
(k 6 11 0x246a0af44e8988fa5f5eb4c7fc64a124e98a224e9235287f95eab2357b3d22a2347fc657b210bd8a94a6084e94b4f4fcaf6387d0c199a2c4590646b0dff0511245556cd)
(k 7 12 0x4746a84aa16d5156a38babc558ce518ab4b8a3050c1666977fb0c8aa6220b279f8d31467d1653117e9e979197f90534d5e1f4a112ebd3f586425312a4ff25e7fc6449e4a27f254b925519864584baa4fb0503de3a61bf50b4588ebf50b49a854ac7)))
(br 103
(k 6 11 0x30d2e5d23446b34618634bb5449833502634bad45b890a2a8d25cf74a98e12ecd0ce955eabc05d2f64e9b98d2e2f58e465ee3dd1a9f0b522d3e2f4c33392730c9ba0b0b4b8bd22d6ea5)
(k 7 15 0x3f50511651a2e25c3fe2f3d4847d2366e12ea3a088bd3caf3fc8ac86324cd271ff1b0faaf82af47f84097d5627e25e4e9f11222d2eff11a3eabe0acd04fd46bd5b8d52dc4557aa30c6989462f56f2757b4c4590b15299a4eff4b8ff20aa53f56ec311930e224293a2859a0fa9d3344eaa427e2a22d2e57adcc38293f3fc15d462a4a33795ed30fa50dfb190fa48ed634c4f95eb79fc157ac7))))
(br 71
(br 155
(br 103
(k 7 11 0xd3232f7217272128588cc75059391daeb1c639fa52c954153d93cd4284d32d5091065b18e54aee4e1fa5ec9e173f142284a9235763f4a92dd1669c6c66a7a8e8c3152bb19a8ea2dfe3551d6990930c4ee328b34d7b21)
(k 7 12 0x52a630346c22d2e99a4eff1aa11a35a1e7e354cd448a12549aa7c4c52b271aa93a43192a5febb1aa26b1948451a431d5eb4c8e9fa6a88b0a645aad7af719a26230ca944b4c2149585916975e88b30e0a2a5271056190545a5c9e90b8e9faa152b1c4688b1545592e46a33215e822d0a976689f916978284f3fc466422168b82af54ab7))
(k 7 13 0x4544baf48a88b4ba94484f75e9278aadc93899a2a8b14a419ad0b63b0c42d8e81921939eecf22222e976aaec8c98622ed55788b7f88b08b25e2e81b356eab23261843c0cf7207272067bc6497a4e8cc850b67ad412f4b4fd0b67822e3a61ccdfe16e67c845dcfe4e116cf7bc1421e7e3551d4c488cfc2f676b7206475055497acf03ed2d7ac7938d52433349dee20b154d51d23a3de7693af5fed3))
(br 103
(k 6 11 0xb53f53f16a828b5414fd4bc9c6aa0a6686aa0a8e99a973dd3e474cd45c843f50b52ca5a173f4b8854fd1669af44fc793069645942c7)
(k 7 10 0x25c0d54ac248b4bbfc8eaae7fbdc6184ba2ed5276bd7fb4c558de54a063f4cd0a53992ebd4f8fd13e9f8a3a7af62e2765591651af44cd17052122ae4e41642cd7fadc3795234d3f1bd4646c509bc8b5b89d25cbd61888a5450b341b47d4d4958caf4306963063645c153ec7)))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem finish : ClosedState 218 (0x2001000000000000000000000000000, 0x2000000000000000000000001ffe920000000000000000000000000) :=
(br 125
(br 103
(br 89
(br 141
(via 0x200022001080020000000000000000000000 0x2000000000000000000000001ffe920000000000000000000000000 part0)
(via 0x22001080020000000000000000000000 0x2000000000000000000200001ffe920000000000000000000000000 part1))
(br 80
(via 0x22001080000100000000000000000000 0x2000000000000000000000001ffe920020000000000000000000000 part2)
(br 92
(br 99
(via 0x22001088100000000000000000000000 0x2000000000000000000000001ffe920020100000000000000000000 part3)
(via 0x22001080100000000000000000000000 0x2000000000000000000000001ffe928020100000000000000000000 part4))
(br 86
(via 0x22001080004000000000000000000000 0x2000000000000000000000001ffe920120100000000000000000000 part5)
(via 0x22001080000000000000000000000000 0x2000000000000000000000001ffe920124100000000000000000000 part6)))))
(br 105
(br 83
(via 0x22001200000800000000000000000000 0x2000000000000000000000001ffe9a0000000000000000000000000 part7)
(br 92
(via 0x22001200100000000000000000000000 0x2000000000000000000000001ffe9a0000800000000000000000000 part8)
(br 98
(via 0x22001204000000000000000000000000 0x2000000000000000000000001ffe9a0100800000000000000000000 part9)
(via 0x22001200000000000000000000000000 0x2000000000000000000000001ffe9a4100800000000000000000000 part10))))
(br 99
(br 89
(br 135
(via 0x8022001008020000000000000000000000 0x2000000000000000000000001ffeba0000000000000000000000000 part11)
(br 87
(via 0x22001008028000000000000000000000 0x2000000000000000000008001ffeba0000000000000000000000000 part12)
(br 159
(via 0x8000000022001008020000000000000000000000 0x2000000000000000000008001ffeba0008000000000000000000000 part13)
(br 167
(via 0x800000000022001008020000000000000000000000 0x2000000000000008000008001ffeba0008000000000000000000000 part14)
(via 0x22001008020000000000000000000000 0x2000000000000808000008001ffeba0008000000000000000000000 part15)))))
(br 92
(via 0x22001008100000000000000000000000 0x2000000000000000000000001ffeba0020000000000000000000000 part16)
(br 98
(br 79
(via 0x2200100c000080000000000000000000 0x2000000000000000000000001ffeba0120000000000000000000000 part17)
(br 87
(via 0x2200100c008000000000000000000000 0x2000000000000000000000001ffeba0120080000000000000000000 part18)
(via 0x2200100c000000000000000000000000 0x2000000000000000000000001ffeba0128080000000000000000000 part19)))
(br 83
(br 127
(via 0xa2001008000800000000000000000000 0x2000000000000000000000001ffeba4120000000000000000000000 part20)
(br 135
(via 0x8022001008000800000000000000000000 0x2000000000000000000000081ffeba4120000000000000000000000 part21)
(via 0x22001008000800000000000000000000 0x2000000000000000000008081ffeba4120000000000000000000000 part22)))
(br 86
(br 127
(via 0xa2001008004000000000000000000000 0x2000000000000000000000001ffeba4120800000000000000000000 part23)
(br 87
(via 0x2200100800c000000000000000000000 0x2000000000000000000000081ffeba4120800000000000000000000 part24)
(br 79
(via 0x22001008004080000000000000000000 0x2000000000000000000000081ffeba4128800000000000000000000 part25)
(br 135
(via 0x8022001008004000000000000000000000 0x2000000000000000000000081ffeba4128880000000000000000000 part26)
(via 0x22001008004000000000000000000000 0x2000000000000000000008081ffeba4128880000000000000000000 part27)))))
(br 82
(via 0x22001008000400000000000000000000 0x2000000000000000000000001ffeba4124800000000000000000000 part28)
(via 0x22001008000000000000000000000000 0x2000000000000000000000001ffeba4124c00000000000000000000 part29)))))))
(br 97
(br 127
(via 0xa2001002000000000000000000000000 0x2000000000000000000000001ffeba8000000000000000000000000 part30)
(br 87
(br 83
(via 0x22001002008800000000000000000000 0x2000000000000000000000081ffeba8000000000000000000000000 part31)
(via 0x22001002008000000000000000000000 0x2000000000000000000000081ffeba8000800000000000000000000 part32))
(br 131
(via 0x822001002000000000000000000000000 0x2000000000000000000000081ffeba8008000000000000000000000 part33)
(br 135
(via 0x8022001002000000000000000000000000 0x2000000000000000000000881ffeba8008000000000000000000000 part34)
(via 0x22001002000000000000000000000000 0x2000000000000000000008881ffeba8008000000000000000000000 part35)))))
(br 127
(via 0xa2001000000000000000000000000000 0x2000000000000000000000001ffebaa000000000000000000000000 part36)
(br 131
(via 0x822001000000000000000000000000000 0x2000000000000000000000081ffebaa000000000000000000000000 part37)
(br 87
(via 0x22001000008000000000000000000000 0x2000000000000000000000881ffebaa000000000000000000000000 part38)
(via 0x22001000000000000000000000000000 0x2000000000000000000000881ffebaa008000000000000000000000 part39))))))))
(br 98
(br 99
(br 131
(via 0x80200100c000000000000000000000000 0x2000000000000000000000021ffe920000000000000000000000000 part40)
(br 137
(br 85
(via 0x2000200100c002000000000000000000000 0x2000000000000000000000821ffe920000000000000000000000000 part41)
(via 0x2000200100c000000000000000000000000 0x2000000000000000000000821ffe920002000000000000000000000 part42))
(br 122
(via 0x600100c000000000000000000000000 0x2000000000000000000020821ffe920000000000000000000000000 part43)
(br 128
(via 0x10200100c000000000000000000000000 0x2000000000000000000020825ffe920000000000000000000000000 part44)
(via 0x200100c000000000000000000000000 0x2000000000000000000020925ffe920000000000000000000000000 part45)))))
(br 105
(br 131
(via 0x802001204000000000000000000000000 0x2000000000000000000000021ffe928000000000000000000000000 part46)
(via 0x2001204000000000000000000000000 0x2000000000000000000000821ffe928000000000000000000000000 part47))
(br 93
(br 131
(via 0x802001004200000000000000000000000 0x2000000000000000000000021ffeb28000000000000000000000000 part48)
(br 127
(via 0x82001004200000000000000000000000 0x2000000000000000000000821ffeb28000000000000000000000000 part49)
(br 91
(via 0x2001004280000000000000000000000 0x20000000000000000000008a1ffeb28000000000000000000000000 part50)
(via 0x2001004200000000000000000000000 0x20000000000000000000008a1ffeb28080000000000000000000000 part51))))
(br 91
(br 89
(via 0x20010040a0000000000000000000000 0x2000000000000000000000021ffeb28200000000000000000000000 part52)
(br 94
(via 0x2001004480000000000000000000000 0x2000000000000000000000021ffeb28220000000000000000000000 part53)
(br 129
(via 0x202001004080000000000000000000000 0x2000000000000000000000021ffeb28620000000000000000000000 part54)
(br 79
(via 0x2001004080080000000000000000000 0x2000000000000000000000221ffeb28620000000000000000000000 part55)
(via 0x2001004080000000000000000000000 0x2000000000000000000000221ffeb28620080000000000000000000 part56)))))
(br 131
(via 0x802001004000000000000000000000000 0x2000000000000000000000021ffeb28280000000000000000000000 part57)
(br 123
(via 0xa001004000000000000000000000000 0x2000000000000000000000821ffeb28280000000000000000000000 part58)
(via 0x2001004000000000000000000000000 0x2000000000000000000000829ffeb28280000000000000000000000 part59)))))))
(br 122
(br 89
(br 91
(via 0x60010000a0000000000000000000000 0x2000000000000000000000021ffe924000000000000000000000000 part60)
(br 99
(br 85
(via 0x6001008022000000000000000000000 0x2000000000000000000000021ffe924080000000000000000000000 part61)
(br 75
(via 0x6001008020008000000000000000000 0x2000000000000000000000021ffe924082000000000000000000000 part62)
(br 130
(via 0x406001008020000000000000000000000 0x2000000000000000000000021ffe924082008000000000000000000 part63)
(via 0x6001008020000000000000000000000 0x2000000000000000000000421ffe924082008000000000000000000 part64))))
(br 103
(via 0x6001080020000000000000000000000 0x2000000000000000000000021ffe92c080000000000000000000000 part65)
(via 0x6001000020000000000000000000000 0x2000000000000000000000021ffe9ac080000000000000000000000 part66))))
(br 99
(br 83
(br 85
(via 0x6001008002800000000000000000000 0x2000000000000000000000021ffe924020000000000000000000000 part67)
(br 93
(via 0x6001008200800000000000000000000 0x2000000000000000000000021ffe924022000000000000000000000 part68)
(br 61
(via 0x6001008000800002000000000000000 0x2000000000000000000000021ffe924222000000000000000000000 part69)
(br 69
(via 0x6001008000800200000000000000000 0x2000000000000000000000021ffe924222000002000000000000000 part70)
(br 141
(via 0x200006001008000800000000000000000000 0x2000000000000000000000021ffe924222000202000000000000000 part71)
(via 0x6001008000800000000000000000000 0x2000000000000000000200021ffe924222000202000000000000000 part72))))))
(br 92
(via 0x6001008100000000000000000000000 0x2000000000000000000000021ffe924020800000000000000000000 part73)
(br 86
(via 0x6001008004000000000000000000000 0x2000000000000000000000021ffe924120800000000000000000000 part74)
(br 131
(via 0x806001008000000000000000000000000 0x2000000000000000000000021ffe924124800000000000000000000 part75)
(via 0x6001008000000000000000000000000 0x2000000000000000000000821ffe924124800000000000000000000 part76)))))
(br 103
(br 129
(via 0x206001080000000000000000000000000 0x2000000000000000000000021ffe92c020000000000000000000000 part77)
(br 124
(via 0x16001080000000000000000000000000 0x2000000000000000000000221ffe92c020000000000000000000000 part78)
(via 0x6001080000000000000000000000000 0x2000000000000000000000231ffe92c020000000000000000000000 part79)))
(br 91
(br 77
(via 0x6001000080020000000000000000000 0x2000000000000000000000021ffe9ac020000000000000000000000 part80)
(via 0x6001000080000000000000000000000 0x2000000000000000000000021ffe9ac020020000000000000000000 part81))
(br 105
(br 127
(via 0x86001200000000000000000000000000 0x2000000000000000000000021ffe9ac0a0000000000000000000000 part82)
(via 0x6001200000000000000000000000000 0x20000000000000000000000a1ffe9ac0a0000000000000000000000 part83))
(br 97
(br 83
(via 0x6001002000800000000000000000000 0x2000000000000000000000021ffebac0a0000000000000000000000 part84)
(via 0x6001002000000000000000000000000 0x2000000000000000000000021ffebac0a0800000000000000000000 part85))
(br 83
(via 0x6001000000800000000000000000000 0x2000000000000000000000021ffebae0a0000000000000000000000 part86)
(via 0x6001000000000000000000000000000 0x2000000000000000000000021ffebae0a0800000000000000000000 part87))))))))
(br 131
(br 86
(br 124
(via 0x812001000004000000000000000000000 0x2000000000000000000000025ffe924000000000000000000000000 part88)
(br 136
(via 0x10802001000004000000000000000000000 0x2000000000000000000000035ffe924000000000000000000000000 part89)
(br 128
(via 0x902001000004000000000000000000000 0x2000000000000000000010035ffe924000000000000000000000000 part90)
(br 138
(via 0x40802001000004000000000000000000000 0x2000000000000000000010135ffe924000000000000000000000000 part91)
(via 0x802001000004000000000000000000000 0x2000000000000000000050135ffe924000000000000000000000000 part92)))))
(br 92
(br 130
(br 89
(via 0xc02001000120000000000000000000000 0x2000000000000000000000025ffe924004000000000000000000000 part93)
(br 99
(via 0xc02001008100000000000000000000000 0x2000000000000000000000025ffe924024000000000000000000000 part94)
(via 0xc02001000100000000000000000000000 0x2000000000000000000000025ffe92c024000000000000000000000 part95)))
(br 138
(via 0x40802001000100000000000000000000000 0x2000000000000000000000425ffe924004000000000000000000000 part96)
(via 0x802001000100000000000000000000000 0x2000000000000000000040425ffe924004000000000000000000000 part97)))
(br 89
(br 91
(via 0x8020010000a0000000000000000000000 0x2000000000000000000000025ffe924104000000000000000000000 part98)
(br 99
(via 0x802001008020000000000000000000000 0x2000000000000000000000025ffe924184000000000000000000000 part99)
(br 93
(via 0x802001000220000000000000000000000 0x2000000000000000000000025ffe92c184000000000000000000000 part100)
(via 0x802001000020000000000000000000000 0x2000000000000000000000025ffe92c384000000000000000000000 part101))))
(via 0x802001000000000000000000000000000 0x2000000000000000000000025ffe924124000000000000000000000 part102))))
(br 137
(br 92
(br 99
(via 0x20002001008100000000000000000000000 0x2000000000000000000000825ffe924000000000000000000000000 part103)
(via 0x20002001000100000000000000000000000 0x2000000000000000000000825ffe92c000000000000000000000000 part104))
(br 86
(via 0x20002001000004000000000000000000000 0x2000000000000000000000825ffe924100000000000000000000000 part105)
(via 0x20002001000000000000000000000000000 0x2000000000000000000000825ffe924104000000000000000000000 part106)))
(br 89
(br 99
(via 0x2001008020000000000000000000000 0x2000000000000000000020825ffe924000000000000000000000000 part107)
(br 91
(via 0x20010000a0000000000000000000000 0x2000000000000000000020825ffe92c000000000000000000000000 part108)
(via 0x2001000020000000000000000000000 0x2000000000000000000020825ffe92c080000000000000000000000 part109)))
(br 83
(br 99
(via 0x2001008000800000000000000000000 0x2000000000000000000020825ffe924020000000000000000000000 part110)
(br 103
(via 0x2001080000800000000000000000000 0x2000000000000000000020825ffe92c020000000000000000000000 part111)
(br 91
(via 0x2001000080800000000000000000000 0x2000000000000000000020825ffe9ac020000000000000000000000 part112)
(via 0x2001000000800000000000000000000 0x2000000000000000000020825ffe9ac0a0000000000000000000000 part113))))
(br 86
(br 99
(via 0x2001008004000000000000000000000 0x2000000000000000000020825ffe924020800000000000000000000 part114)
(via 0x2001000004000000000000000000000 0x2000000000000000000020825ffe92c020800000000000000000000 part115))
(br 77
(via 0x2001000000020000000000000000000 0x2000000000000000000020825ffe924024800000000000000000000 part116)
(via 0x2001000000000000000000000000000 0x2000000000000000000020825ffe924024820000000000000000000 part117))))))))))

end OMA.W315FirstRed

open OMA.W315FirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro r h108 hp hmid e0 e1 e2 h3 h15
  refine closed_to 121 (by decide) [] [107, 101, 104] (by decide) (r_init := 0x2001000000000000000000000000000) (b_init := 0x2000000000000000000000001ffe920000000000000000000000000) ?_ ?_ finish r h108 hp hmid ?_ ?_ h3 h15
  · dsimp only [Bit]; decide +kernel
  · dsimp only [Bit]; decide +kernel
  · intro j hj; cases hj
  · intro j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
