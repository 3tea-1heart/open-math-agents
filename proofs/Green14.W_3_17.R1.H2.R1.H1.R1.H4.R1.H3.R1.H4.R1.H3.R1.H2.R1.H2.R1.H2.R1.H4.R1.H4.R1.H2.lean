import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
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
def two15At (M u b d : Nat) : Nat :=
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
  branch p h1 h2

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
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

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
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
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

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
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

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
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
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x10006b8001b4000c2001c6779dd800761dc76cefbb4781d9800684000d6001ff0001d3aaea40005e00024749d13a6e840042a0004e739cd39ee61d672e000e6729c93aee41d871e0017f0006438ae24003be001ce709c18000c4000820004a6f9bd37ede1c06ee001d46e9b98005e1b86dce1b6c719b5800574001f6001bd00038362d81b26bcd9b5d000a7800529ac6acd6b546d1a980055c0037200062699a5800689a468e001ae689a134ed04001a6000fc6799d33ece40017a000946699980033400304cbb2c66195336ca1a864e000750002f8000e4003e6000230000d31ac618e62cc7b15000338000f98861cc4b0c64185322c240030cc1b050007b302c04001be001765f97d2febe4001060007e5e9798002b9785de001925d97580057c002f8b9ae45d1712f6b84002da0017a5b96d80016c003b60002c5a9692d6b440024cb3acd0005c2cab24002e4b1ac45b16180027c00100afabd000512baae40016e000ca569592b6ac16055cb7aac6495580062400260a9aa5000a980066c00110a7a9d000e229aa615052ca8a950002b800814003c0a3a8d0010528aa24003de001ea50941286a01484fe001e44f93d8006393c4ee001704e939800614001689ba6c4e1352929a40014e001cb000862629840012497a5c4c92d8006040020495a544b12980069c0008a00037000048008b40044491a450010d8008592047c90a3c4911d24a8e4003f08da35000a02328c4000a08ba2c4991524e8a40032889a244a1118001cc000f2001ed0003b21a8610e42c87a1500060212844001b2001cd000df20a824003a60009040901206801063fc839fc440fd2667e4001620013700029800084003f60012b0000f1ea7a4000220000c3c8f11e6784004520020e3b8ed1de760f63ac7b9d43e0e98000d0e839e0008a398e51f2720fa38e00099000781c2700e237e0015b000cb1ba6e4002e86d9b4378d98005a4003ae001c8358d58007740036c699a4350d1800218d033e00164338cd1ae6640028e000a8328c980058c0036200166318c518e620c830c65984360c11f6601542fe0008f000878000a4000145d97500003800000b82dc5c96d0010e800818b42cc5a9650010c800050b02bc5895d00112800108ac2ac569542f0a98001640008c5394c2a0a58006a0a428c5e9450004b800524001b84f93c2809d1424e4001a20015500034800804003ee0003c2589512e4a4003e849924260911324809a23e0016e2388d136464003320008422889800694002884390c220858003d400276000da20881106404003a2000541f87d8006307c1ee000e81e8790fe3c0841dc458ed000b08001f4000c8398e50005d0e2380741be001070002e80078c00038358d5000fe0d2344003d0338cc1b0650da32400164318c41b8618006b4002782f8bd000670ba2e4001d6001c1000d50b22c05a15e000c4158550b62a06014c3a8a5000c580070c002642789d000dd09a2640033c258941404980050c0027c2388c120458005ac0036a0008c10841086204003e2001e60f83d8001303c0ee0006e0e83980009c004241b86d00015800010340cc1a8650010406218400406000180b82d05e1640006600211001060521402a09c1584d0002404a1203808e000c2088218002902007c1f83c1101d8002ac00322000be068190360c40018e000a10003d8006c81404c0a8240581102e084001de0009b0005601a0600e02e000e30004e8006700801c0480c0280501e0201c00c288042f801

private theorem pk (g h code : Nat) {e : Nat} {s : Nat × Nat}
    (hok : rejectFast e g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

private lemma four {c : ℕ → Bool} {a b : ℕ} (h1 : c 128 = true) (h2 : c 150 = true)
    (h3 : c a = true) (h4 : c b = false) :
    prescribed c [(128, true), (150, true), (a, true), (b, false)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 0 in
private theorem chunks0 :
    (ClosedState (140 - 7) 279 (0x60001102000010000000000000000000000000, 0x10000002413494046080410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x60001102000000010000000000000000000000, 0x2413494046080410010400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x60001102000000000000000000000000000000, 0x2413494046080410010000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x60001102000000000000000000000000000000, 0x2413494046080410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x10040001102000000000000000000000000000000, 0x5014b4046280c10000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x10040001102000000000000000000000000000000, 0x4014b4046080410000000000000000000000000000)) := by
  have chunk_0 : ClosedState (140 - 7) 279 (0x60001102000010000000000000000000000000, 0x10000002413494046080410000000000000000000000000000) :=
    (br 184
    (br 178
    (pk 8 30 0xf8bce7574cb1f93c36228ad8c94b56602c0ca826b6bb637607aa090fa5897de3be994dbf1dcdecf59097c44573ac85bbff237e2f5cd105ac6531587edf9f4f256527f0c689dbe50e56d1f46f56b6a27779686f17d9e16f1ab2207bf6a8cabf2ef5924d9e16616f26fddb7987ce9bf07c4bbe0876c5aae168573acb55def63f40feae089d442f88eb93b5079c96cf8198d3d84bc8ec780887d2fe57379caf65a67f10de4547b5454573ab3bf4df5c6937d30b71ad3946659bf5d39685b9fe6d8ae6559d3558b6b19cdb470e353cdacf049f70b2b0c4bfc8c3e5aa576336a98d3bc91c93f95f68379f5bf2b829ef4c530cab63997858c9769e495bf76f3e8b50e252b8db4e093)
    (br 187
    (pk 8 30 0x26f3f1c4042beff193fc7281808de228226727da13f230b26ec9098af3c215ac94965bf8d0adbf63cd16404e8c801ed2719c7c1c87ee677338bc550213dfbcfc174cdf1f84c5bce95c6417bca251d3178ed69e43f135f70fac92ccc0114d1c4e2a15d9196d59e1fbbcb59784c3f3a389369b3d030a1d154d3674be0de4d64cc00e9e699edaf9098cd2cd317896675a7d0e43ee55699df92fd1d052ae15e44cb41fbc87c1f07efb969bfad2b4047d31742a1d679c2d13637b)
    (br 97
    (br 214
    (pk 7 21 0x392e9d3f1382cb79bfcd2389f1bc87e5cf14cd3353f7c67b33349e9633d6813aa82a2812782e8b78784e3cb5c0c9cdfbab0283d1e62e693de5ec6fcd3cb8f98dbf2f8620ac52f11ecdc6c51a7390795e4e1f65f793547e1f1b16e35e32d)
    (pk 9 22 0x9837935560b27ed5872d5120095098d8032f824ad5a6f8f95af66a87c3327de272e7fab701628d6ef2b47c1e0073f86e8a336687e7e97d04bd8cf04541f43c2e991eaab9d7f84eb2596289c7d3d8787e9e27e991e2624b2cdef408244cbcd2d58500214d326b98de3a6bb35845e3e628038c3eef03f4de79637263af79a0b9cc3de1f05238a9cf1669d8a36174bfb9cceb317b48acb90789bcb19686fea84cbeeaca28d967ef6022365c8143d65bec2cf78dce2701e36d5e98145f4c40d9cb9fbcd5968b9bf55f67e3a1fb3fb3496f59ae25e11f099720f392270f8c48e358e8b4d719a2d5e5a30be28967ee6eab392ec633f93df84f152f87dde0bbd89c3f1ecb41be733f86f4c0fd5aaf2a87bc23916e7b1fd59ded55167355846c0b8fb56e8c1f471a75baaa4b5143a0a3fcc6e5e669cd3747d66b906d8a5e0bf74adb74163310020de3392bf55660de28de27796fd64f65637ef23e122f6e8aab46f1d2e5858ada58cb50b))
    (br 88
    (br 223
    (pk 8 25 0x16ee515ef339ecae97d8daa12eecd2b3353f0ac6cb72f0e93429cbb9cda5f731156a91e3673bbae6433908e57e4770ace5a73547ccd0db5c21af0eefd4fc54d38c4d725fb71344fcbcda3a330a37ddc212b739b42b18ead64212fa10c0aaa1b2e79a0ae897e2905eb35d0e960f6c3f8a39150d9df9dfa14991bcef7b2e47be90bc495c1f73f2551eff2477c2c741f6737f8c2f2b3b663e52d)
    (pk 9 30 0x66072265ca2b38aaca0656c2c218f17d20bb83c966994c7b673b822828f23ac9a7792669979aa3274d31f4be2cb4c9905dc4d13d64cc14218f179cb63a043fde05d05df1369ca3508ab8bcae6577adaa870bb6a0a75c5f4526b947142b819b58f1784f77345bd859dcce5a5cdbf138e9db5544f2b31e6bc87ed586f63514324d5efc98bc13809905f7b005db973194566cb8a466814b319698e5f028a44e76c9e4fc5a7b790fddc25e689eff298d2e00c1409db4be35f3476ce8177c96669798cb4eedae73185da627e25e496a249fd5e7b67faa839b6814bc741233517bcc627bee737dca2f97cc7014bc1f579084a1c758dca26f25a04afbbcb6b4d9fc5a2973c104c08031e1abf5da75e8a45ea13ae2a872abe9c8f2fa2737f8a2d3f47c73a52698ad710cd7d52aa3b73cde5509945970f803a657f1794084c69d2fea3c51e59a72fbe9c103cc669c9d934c2eb281ef1a74b99a3e77478ac2bdd28d78fc1f968522de71b))
    (pk 9 27 0xbe15b54798f0b5982f95efcdf878023e97cdfb698d6f31a3c4d131535f341336a0669c2afe0bf9a2b3144a5ff206d2f8be4e1f432e2776ad7f5542eed4080b2a9beed40de52f802da3f33417d3d2ccd19d6bf2570ba04f256f6679e504985773199dd2fb1a04c63617a2965e43e261f85d18d45be561f37c29d3182bb66fcce5a12e4d5fc96470782ebb4ae1f0b80b344c5a5e3572e2f37e4e97caeb282cb78b474ef5a00aaa3105c905cfcac04f6e71af9a19ce5b63d9e5b9082b6fc04626740dced22779770c5eb4cb3555e2e779d13bcb7c7c165897ac360257023b9722a210fdcc3bfe9be69dcc64558a7b13bbde47dce81134dacd0a00aff5fc1fcd192ffce7bb31b4624776b4de5550f86734bc138e85f18039adaaca8a7b0fde55a325662f04d173cc086cc6c70bd32c398fab4f3030c6082e3a331e6adce5c01dfe502939ab5c6aab5fe6344d094793d553313c5197a260a583942c773ce3e77934ef4b2ab27f07fc699d5a1dc6285978e83fd20f792d29)))))
    (br 178
    (br 152
    (pk 8 26 0x16b0ac2cc9e5f2f2ad2c959cc955552ab9e67add529beaaab46ad5147abe8b8d29efdcf245462c6acb064dffe65fe779356e24246bf8a3f54985f3959fdaab585c149461a39e4cb67b29aa62517714d98ceda2788e239d74f395dc77ad459289a155f57a65739681396f289ab3f55691799942e47e78aa0992850fa2e671a6ff2987f5ea2099373c136b09a2a85f47a18cfe27ac1791a2a9798a8c52fb555e6d148cb1e3252c3dcee4cd391d8ced9956b0b85596f19d5c3949d7d3b6658f45bb7b4bbc2a8a50373c1)
    (br 180
    (pk 8 29 0xfcb49f8a9ba57b14642e6db96b72df7e359dcb4c269c5464626ba8ba8b357cf89fa2d11747e144fa25fe134f12df12c122f9e17c89ebb214993b88a94cb7b4c0b644a3f31acff02fee17c278fa146b7720b1bc3f26aaa72b49497fc88c2ae35928d83f17893cc2f8b8af4fa3da13436a07ca5acf20636caa1b6a4ae2736d2e670bbbdbf2cae45a313a508d3abd8565aa122a8b4f2585e3c6d09715818c91c529f1e4e628c9a48a589626087d17bc91db641fe7537d6fcdb1a7996379da6dc124565becf698a94c24dbb5932c57edbf945c47d77b62acf267695cb4262eca40c2688187fbb78fa14987e771dc5f2d3c94882654c0c5a9edd8231a0a74ca41df1b44b3c1fd570b)
    (br 192
    (pk 8 20 0x34c5497f16fc3e8bc3e9f3ac2dce1bc8fe2ca239ee5706dcedfac8ef1ee4572bd94eee50aeeb382e2f4b2a43ee781b14c6c97bb92de9f3b65cce818cfab3dc4a915b96f3dc2fa4595bc564ad274b3859679c1f9dd677e19ebc1bdd18adcee17e2d484d0beb2c31e10f7424ad10c813ca9e3a47e96e853be4304dfe346971341b1f0489a77a225d92c8221b6993821bd8add314a87cae72b3c37c4576ea88decf33b147d179b4482f570d99d855e634e48deb211717b4bf87c5e741a31b6292c3e2688baa59130f95e0f9)
    (pk 8 22 0x2f7292c5240c52ad6ac147b8c796bea087782d5b14159e33d14f2b51ed52b99778e2ae3e0ad449aef3392abd04368f431c52daa73f695977929dce5a29546739608c87cae0ffcf62bbc5eda1782f5777a7e6d2d36a197138ae4bdca178b82ac6c9ecf514109dd289660ef83fd035711f5457c42bc7c58afe565dec525273168558ad2d0b90cbce28b6e928558d8368fa2564b486e0847a5d3e06156d51a72193986d9fed514929db0bc69045a2f0b98f2b9a75789f4aaa76c9963e358d3d09285c2fa37f0865e17bb89ed1b415d145b8a6fa479534f3c22ee2a78a215695c482d3b3fd37d6fc363e9db0379da8dda2f5d79b527ea940dbabfad1969b52f1c55d228718adc7d7972d8ae56f9a767894a9dada14471350315ea8d5af6c862f6fa3de493))))
    (br 190
    (br 152
    (pk 7 23 0x72425e60b8c42aff341668cde567e0ba8f2641692ad2ff1f3c92f9ae531a8114b1c57dd38ccc731a81108284dbfcdc1309b030790b055ae5c9cafa3f158c72d0921485ab4562d6682eabe8df4c9728e9a5f4faa427e61b9253f2fe8587e294313fe70174d2e65197358d1ef3154029b936d4b7bcb9543f139a74d2ee70aa590b3b61b90994372bcf)
    (br 180
    (pk 9 29 0xcd548b401a29225e5eb9b4c1e35b156e473bb9666ee8c42f0bf94b5040adca3ca28bd1e35d481f8bf94c905a6701ed29027945a965147d6a80503266e8025a4219f74725620632b096a8a8167f18a441e26a3c1b2b296384fc4fca9b9eebb4297f9e4994022126138f2a4592aaa0426243b8095881f38ce02d2e505d2d002e72d2166ed4817885bfba0545fa1b0058e5fe2c928a24bfe4412565e154b354fda24a2a139be6514395ba67e0a4fccbda0d932bd9caf31ca7f03cb727cb065c1155938f06c9f8b794820a310787e2a8117face70d6146265dd04e683696921c89f21478289b9bbe3bb944f3c82d6b073fa2a120a32935307f2f83f7707e539f1691eb58aad11262b16abb7cdcda3091af67b289a062f31a0a7bb38638aa1a34fd1e1cf69959bce579444da5299da737)
    (pk 9 33 0xe45bd78dc724d68c7d44584cd6734fbe3ba1699649138ea5c69ef95de7aa09d4e902979520207f90b099c7d67b9c9cf7479df00af44e3a976992c5e3729132f36b4d32b05ae7dd77f4b24db5a334e534b8efbeaac8421cd0de7c2acf397c4d0b45f37cee69d85a6271d07f35a52e9f554db1347f9ce0b77573696fd9ba6af549ceb9e29795a134b52cdf4be1fe62a5d142d1dfbcac77334a552bf85e1454942d4b516be99aa2b1cef5137229690089e3c3137cdf3c7e0e75961453fbf7d369779a74b92d2fa8a3f556a90aa2b47b3d9b03043248dc2a85de739e5f71aedecf59bcc9681aff07f3e0fcfa5af4a5c4c6c2f36b5a2405d1722f00b0968147f89c75a53e69ca6a297a76eb52e3f6f802242de351eb327d44a2dcc99ce57da004ad9a256126d2ee472d58eb28a23f4f89c9fa059e0117bb4360a262de5)))
    (br 90
    (pk 8 28 0xee1d2a2bd2e2f79f2dcc1e2676ccffa64fd9e5309faa2a822f6789973ddfd13fe7c61d16a5f48a9f460aa73de0b40449fa2aca6ed14b5876f195ed07757bd602f3077f754e483d0335d9e2f4bb0e309318dc749b15ab32d9791544439f34df464a0719caee493a32b8afda0f779ca4c4b24ef8cbd2f90ce5cf0ddda26976790c5ef297d3f0024ff1bb5bdb0ef2c94147bc84948ce372d09e997367dad4571a3f0ed2617bba8ae613af09c44338a838dc699433e3219aecf768bd452bf95c6b9cdc924650f290b442193717abd4571a652573e9791dd8fbd2e186a40425ce26cf5ac862932b8d8f59a73)
    (br 152
    (pk 6 18 0x38d094912608dbeb94e54f1dfcabeb3ccf3726a9408a427ce42c82138c4fd5e10a1abe9b452d2c2e52d)
    (pk 9 32 0x2bd795e6d1a7372dedf9bf6f6f7c55640fee44e6e4e35a63367129a7338df48ce24dfb8978e84cbef5ad0b39fcc77968dc5edaf2e346b29ac9a72799da50eb595c4e964f9ee9043cf38f66899da76e9b9daacd49043a625f77e997825f3d3671b833ef2fbf1a3468734ead2bac90c4ddd1ecd4fd9e3564c5f451dce8fd0309f809f42e5a6f27c91bf5693f8550799d2c90c8ff32cb92ff283982c19c4eda3fccd2f04e774ba2d8a2fa045e323389db48e2d1a60b4b8bee6023b8cf1e54675309ab2104065926e5442fb38bd52cd5ac4f54ad6eeb98fc2776ae6fdd035a366b3c5e2d157940916d54847b8eb4bbd9e2a37ad6533389c4d3bcbe3b8dd13823058933888bbab952b929b9dbe8184dd30e424efda79d1396773219e089a2d2a1dcb714614bc163b97dcce599c1109bc4a362ea9aa4ff36dcb138031e67154937e5f01f9db3de8582a84275dcb957348b54da818a8b4ce772b8785553d05a669f2c546f008dbe98ecd49394bdce7736b3c98593a02471889acf2c8ff04e17ee13447d9c2216d138ce5a16ae4a3730b43c6e9d5cc2a9e48e442673ba8868cb4bc1cd95ce0609a329ea616931b4779c1cb3e69be3))))))
  have chunk_1 : ClosedState (140 - 7) 279 (0x60001102000000010000000000000000000000, 0x2413494046080410010400000000000000000000000) :=
    (br 184
    (br 122
    (br 65
    (pk 8 29 0xd219dd7eb4d2e8f0b8d60a268e50265a7b13bf9c27f4f44e6eb6b2e738ec797aeb8dc3926bca4fb93b31d9698283addf05ec8232e884da11a7e21f0d608bd6a1d509dee95288bc33f3be08658a43e9251b986ed19704da3ab7916e2944da8489cdaf5b4e011b5d72762159946f4f65cf15423da5829449a2a1363d282ce71ed383744a2948f514ee0904f7e4a25a514f20a4b5565420ad7)
    (br 75
    (pk 8 26 0x25134029739626d137605c43934e2ef243eabec1ce7f6fcc76acdbc501f0f64d73d944f61b35d02fb4915259fa6fc5f4e8ddc6b8bc92c421f35c963c34e510f3ad5972e3417d6f148d70892472433bcbcef2d73bc9e9c665da635c7c4d82417edcdab497390c2493a14383d644eb167f3f49a7ea9853eb108a82b038f12796155cd8d0c93aee345a961792b1b16d667f0cfcc7fadf9bfb24a2b4409e5ee8a607979914dcedd369ce648c8b564569d8110071bc87e2ab1357be32827d9d3565e417641797c5a1fe5b7)
    (pk 8 30 0x1fbc5446f438489e17d5147a049e37fb050e7b1ac5b8c1cfbc47e35705ca89c86a3c4fd977a75096a5728b4e196378d38bd42671bd2f7dcb72a12ef43e91b8d74b99288dde6e60a2fbd1288ccb9a71d7192717d1a7a13197b8924c613eb0bedcc657744d09ab996af24b778a9275469c4ef4e943de0b546e2d0789ab7e71fa3201792bc13ae43408292434f2fc475731f28b5573115de358c92e98f5afbd1c50c76eeb95c398eb8507cb564ce5bf7897b73a55604861b2dc1e10d89ee1c6293edc971f268151ed702fa766739918bbab316bc87cd73d86cbcb769c40dae4915825889ac540ae7f625c97fdb719dae2d3f4648d89c1fb98c7c54a5225b74d72c9af44544ddf)))
    (br 98
    (br 178
    (pk 7 17 0x1ca26b54c9513b8b4d382f8bf743244d7b3746bc50635936e859bacaa4a6aa8932dc69d6f451eed3778b967aee3fa398dd2651268c4271e598984f68538ad53dc38ee179684d5bbdab8ed972e51316929d)
    (br 226
    (pk 8 21 0x771d75795eefc4af51bd61b38a4817dd10f8989bad38661c35b5c1b4ac51b6e8632e8c9ddfadaacc88a8c579938a191ccbfd29ebc3874e72c5c9a698cc787589a24af2e6cfc33b88eb67fdd57cad102f5f024d62690d4473fa1cce7774389d5f6e0fa5dbe124971a76cee3712fd8eeb72172c3957bf4db6997c0f9e93de53bd2edf268f39f0b3316b25ef8995f8c310e72e3ae72ee8ee136e110732dddc040f8707c76fa29dde6d653172bd2f3d07304ee865b563c010b89b7ce7e4ff29b4d2e49349d0fb0b4a69945c654617ba6f73)
    (pk 9 25 0x37ed5adca60fe0b073fb3c8df2b0b972ff97c3ef947ebfef9be8f873c87edfa5f1bb9c041befdccdfcf408803731341e9ea8a7b34e4b6fe30031fa6173c6f2c2f945eae73ad419efa5f728b24af8ed01b98cc49babfadcdcb1496109994d3d6984d2f25dee6fcdcb3fa5fa269f1a1cef9c6b9472ae51c6b98b8ae198bf793d12c049eb1756c669c72479b9cbbf02405dcdff262b19bf7357699ca617a62c91aa66a2805f6e579670268bcaddec7b004a6d3e596a5af95453b3f34e5d3efcb5bb99c53392dfc8b802d316ba287288e65a90cdb4563394e4111bbf585bc8d930732bc3ee72e65f598bc1fab35c24ee79d525924946f1ba3e726fce83ced95ca2e971a67598b96f0e6fc98af2e45dec5177eed5cc4f198f0b18c9df923a15f18de7b1cae65bd5bebb7d15ab79e52d)))
    (br 120
    (pk 6 17 0x691909154121ef13b9eb946fc423757f793053df8a7793421208cfecb8621fa5f0b885ceafd327a97b212938f13f7c4981)
    (br 104
    (pk 9 29 0x818f10273d10f9cfc11768375e0269c8fb39fc3a54812123d6442edc94421f69c1084011bdfc7e0bf5f1caa8fe718e424181206885c9f87dcbfa516a8dbaaa076a1051c364a17510be564971ab505f4793afd3173f8beb276cbd6357d8a4721084ae370dad458e399667fd333f8441da986b1dd525c42ed0e9bb15b4b13bb4e560bfb512588e832372bb55722d70b8f135ca1f06c7e1246158dde43ee52556161f8c95ec573873438325705b42ac9f873b50e91aff2f2061a73ac6c4281178a8c7883997150fdb5b98d3c2d2eafbc8ee3f0052fca7af9fcf3aa1d7957b149a419e8e3665d88175e6064ec469e251ba1b6d85bd6d5578c920b690fcb11f55b1c47c165518863c4e5576c129e93f955a5d8d06344d564258d1288e87567f43baa772be9462a30dab9395462b9d597163a2836d334eab2f0e5be3a0ba9769b7ee5178b8dbf2590c689a7178eabcd3e36e1bde5be7ee99fa3b2f7317a42672767924aaf8c4a93005d1f1c83c6e43ce676164f158558bf8fcbc9db944605e3fbf72876b71bcae2b1df230b235cc5499450fc485240d8af462b986d9fcb513abc9f8c2173e92d)
    (pk 9 28 0x72deb1789e74ce6db15424727609b98d35e0f97bc968211cdb421358a3624657a846223148734a1d63162abe49509ae358d9b536a4f0f8d85f5f148462f1cc261271a46d3a7a1181753cc90be4fb8d7092fa190f8fc1fb683996895479c0134e297b09e256a5eb89b465ebbd6312392b9c5243041d34edf9b6b72642dab508d6d562abec817faebd07ca4bb7df4e18b72471936c16fa84da9693b7adc55ee74304895446304afdb9b4648b542e771268a2364f13564dab710c08aac9f6e541db72164943a5c6e426323930ab6a9ae25031922d52db520f132a85631ef5ca876d5b4264d20fae1cb6e26b6a6709716d2a1a75b8e93b6a9340c3f25918cfb90e089a671557d734a16a9600b694827a4f62690c9d8e349f726deb5b955f11d782a4ec09015cd0ef24bd1b90b555e567b2592a8be0022a5704964fcc6a0442a157b485f9c511ae2f9dc3f192f269c017387f032c498291cdce46b3042d71bddaa871b8f)))))
    (br 178
    (br 102
    (pk 8 24 0x2c94fb6dc65dd3777e556aeaae31b51c9f86dde633299dcf0302903197b71bcd105f0b7b8eeb9fb5e47e23a0767e18c9a0a9158d56329b775ce6ec0c32c87aa9da055ad3ef2e717e896b72dcab1b6cfc71dd368fcc904df5dac6eed17134f7ca23f34f5671d50dfc9ba2a14192179471df6d262a71ad68187e40c3fe725d9cd38b9be2443f2745ce946fb74e23999c32d7a97474b1770db4e0e72e0fd6b36f0e6196f4e1b35f9c4d3b528975a7a263b304475e89d780969caf62bfad625972996e1427f92674be5bd5ee7430863aef72b1a55ba584cef4b7b)
    (br 98
    (pk 9 24 0x18e31348e32311ac92122a4b27b7c86eb9ae6eb4e87075c49abfdba71d57705d295e137f4358a04b191c5edc01686136ff7b0c43137e4ed6dfdac64dfd257930b869be8e1b8cd7c2a83127ba1ec1a53a962e337fece557aff09794fabe228cf69be13f9f256b03f27da2add3da5067e7d99c5de5dbdda1fb750c374f96bc52696b10e1a97c2f52537698ad33b9ef3e22b0b317c86b7b3c9340d2a17ace7baed84baf3da225325c8a122ad3854a35913b0b7d9d1ee57df6ef2632359395647022451d34f6e3d79f063bf3771ef9ec29868ca186b21a50e6911d7af87b276e7dabec64d3ec7ba96165bda63719efe81b75beed632296ed382e75720dc9a359a73c9d2d6edf3d106d6d933dc96728a6dcb7f233f696f662695e1a172dcbc089ecce32b75719c7c0c49b7532c7e1f1350c0f8fdda81b7fce339d2d)
    (pk 9 30 0xf83fce4333b189b5494563f1558ee813470bfba26b1bedeb2480b169ae3197265dd79249ae26fb092f2dcd70162d4a091687c4ccaa269dcd719e5189bac6671921929aeb2c62bd3b9d922d7d8ee5f7fc10ca2ddd339de2d0c97bb6085ff6e73a0ca24fbb134e2a7b82fd54b9c5c31a17db57dacb13446d43ee52daf4885e57c4d0aa6d1493b0f92add5e2a87fb8bd289ee759b4db17d0c8da113c9821bb9cebe1d6eb8cae735acb5426ed17a5cceb2747649e4bdaaed17f741face28261132aff10fcbb78557296817e8a0a7c75aa7758b0b509ae312492b155e2d30b1fe348bec6c06c7ebf9e6c567745889595eaff5fc4aa967b4312ca542915a859654453ebd48d10fcf25b559f87ca36276dcad56164b410d0314b6331ad382358a94b57cf69150bb4da65660d579ca65577a06b37d85505fed31a69c634990c32774dd313d9f6ca6e834f66ba2d50da3aafdd3da84d777151ecc625eac3eef1d7ed7d22edb70d6bdc51f705fa4d1ae0fc1aceb11356e2a7b2d4f636e8d9b64724a5f5fda66b8737ee29190fa84ae4b3dbf4da26b54f5c13ba44622ab7e2df)))
    (br 122
    (pk 9 30 0x2692c8621fac7b2f12ae63e47d966e46b27b8a2a0be96870487211d1393b48faedf8bd55886c70920afbde802438f122d7d32c4dc5469c9637596325293d5ee298a6397a5e72e3c4e4b5553d3393b1510baf44fd4898e2a3590d1e270f8be9b7a84ebae69235c273d218b42904833d259d71ad420a362540df621598bc86358a829a72909da3c6ed334fe2750925ae0bc4b5a7ac51309bd9c4b4432f25dcff6134f5a73291f8c47a1a8af5934534a1691f3de53ee44556274505d67dc1f6340bb8c4d2ba3cfb17cd5d990da62d52f7c4abf8bc2ac3fc9d84aab2bb4d6b589958cc73d2912373510b6e07e3f5405f8c042f264316bc8ab6b445231d54972643d518c045e3f0044ec4e7650f9c58a4ed0e28a0fc6e731cbce31e123244db51505b704feb0dff4aed31bdaa2bcf972aee64fae6271bcbe94c3e870a237fad55177ef2da8bedf1bf5b8be530fd7f62eb567a0914bbdb50fb7d42557156e2d155e82a5dd)
    (br 162
    (pk 9 31 0x395eeff5cc7426e986c728d9ec9fee357f2e595e44e1f77ac4d358a18d5ee96f1f813bac7042ee44d2df76bcdd873747e3b994a4b14319da6c6c577adc3e1fbb96e95eee144b813196f12315faee7b218747ce8c4fc9aab31a5924bc2f0fc4d33fe9bbc5ccfbc9d1ac4779d63670eabc6cc6ca3d8ab4cd6178f9dc98b5e1bcaad30a4a2b6aceeaa876266513805558a424af4b7972aa05aa691f8ea06ef0bf76b7d0ee26290f89c285f43bbc6f156d5e4818fc1aaac1f4b2ff650ba09834024f95c4c364eff746f0ce14492f18af621f13f282f0fc25fb8cce0fc343ee34867b63d141dc5e0f11c07187d6e26856ff277ba97cd2175e5b50212d47e4ec5be8c9dd7a740aff15bf902860fc1742acddbfda5664317886966ea5078771fc507c5e4d0a2ddda5ef60426fba9f21d8f39ce1f5fe6733)
    (br 98
    (br 186
    (pk 8 25 0x9f677db3f8bc67f269cb54ba06bfb1868cdc87cbdb3dda60d178dee61b09bcb1c89efe8093e5ff8cd3d13ed3e819b91c8044e1b6936cd38bd2f6b09a433dcce0d7a3053fbed69b181ab7bfd3d34e34ebdba2f63d89afd1536c66976fda6f59a77a318f13d748acb218053d0d99e3c67055af6dc4a2535be331cbee827f2e677c51dd2896f67a7e730a7474cbfdbe276fefe5cd2e6b9acdf19db86c4d008ef8c4f717747b673f704fea1bfd9fdeb6e89bc4dbaf1bbc477b989de56b1987dded321ea8ae2f778e44e015fc6e977d9d)
    (br 234
    (pk 8 29 0x773caaee597cdc88a0fe0b768fb0da28b94312f383c2b8fce45b9525372395cc25c47c97f54c6df154e20d1b37d45796ab9c0e7fa42e2b2cdfe521acc25dcfd0ff818e7c6dfae6573b64ff07bc8e5c6a06bfa19ccc68ea280837e76a9ee57791c9cbdf31d7ee8bc9f5b95dc5a709774fba2ce0378f9c3e12e3472b9afe3331cf99c865fc3fdf97314f3bfab39ca3be67ef07c9cdd17b1b7ceda8a37b7e576acce531149fe73cfafe0f71a77d30344d699b68f5fc3f17bf46fe88349f69fef6bc96e3e76eac4e393ed9cbfd954fdd53f55dec0354ca34510be731a0bb8c53739b8cd66f234e53df3ceac8fd31391f2e268ae69dce1e3bb4d4579010967c1e69c4ee751154bb38efdf3d)
    (pk 9 25 0x517d8e5036eb4be6ef2a8dc9f1cbdc02d31ad1fda3d8aa97d6b1b8779f248df745cd6b69fcbfd467d1e4fbd92f945b8d6ee0d135fa0f479ec6bf14728a6ffb5a7338eea2a3d0325bbdf62683c2af3e33ec453bbb43795ed67c96934eefdf17fbda8ad6ef0f8e474ce23f1dcca67ef91fe7390bd583e0f5b9381ded7be0da2999f6374be155bef4657bd83c17fb5c6bb784a195e01388a9a5fbd16fc3497b7035b6692d6021e1acb721573b95babd4c3249a4fa5c74946e55dbfb312ea289f941d62f2c9a15b98c52fb5629ab99c5f2d651403ca5171b9c97fb7b7e135b7a5836af69ddf3d1dc95ecedd0ff4b94deda06011cb15bf6e80b957f83c9626b481ff2d796b0d0d6015339dfb6e28e969ce2b75794d5c26abeaf637198a53b98534f8e5035fc3fd207ab9989c359a466b5a59dca2e28a8aef927988b566fc7e69f7c6ff75fbaa1c99d035794cd39ec7cc6888de672b8dc2adfa1f803ba6ee289cbc0fe881a8629cf7bc72dcdc6928abc89ce5d20dae52fa066db1466433387eeffba9)))
    (br 126
    (pk 5 22 0x3ba63af8db155e4fdcaed5fde43f31a297daff31c4d5ba44427b09)
    (br 120
    (pk 5 19 0x6fbaee5338db9eac5eba3cf7265c946433b62a1fb9d0225c4b4e29)
    (pk 9 29 0x123059950e3a97cd39dc5bd9daa37042c696a4757ca67721eea8ab13d81da269d6a6de1a57b6c54a650dbb14c704af87a29459cfdd531a2d453af18d4bf1a67418f38d6552be7b430858a0d3718ebd45dd314ee3bc799cdda2b74123da71d12578c64b9f339449de4dbd7312953f68552b10d41286dd0e124331bf65179498ca6ab3f94c87ba52e70af48e30d7141318e61221b5e314125208e73d3dcb9d08a296d509778738731d1e09b1a79a28cf031485fdd17283ce6316b3f2e0dede3dd34e6528b741ad517cdd154e781a8ab32b0255fdd208692acd0c0d48a8a10c9eeacdb50be4f6d6e7ed2bc188684cf5cef5a846b8e6fd31c8636c4c2fee81ae78180259feea8bda1ad2401911aedd4a40c4c2fbb63cdd0360f1a3b145c654cbe63dd40c6bd7855928492c7e39f4dde0d4129a1cd390c3f4fb94271f6233fbd696af6aa5f738dc95fa6306f287e155da43fb25d7f928f935e292ba84c7128e667f7399f743f8a3606a8af59ae31411356b5b81bb4e4296872850ca9634afdd154bef8eb83682b32499476911535dfb98c350eed0dd01c609652b47adc4d3d88486df81))))))))
  have chunk_2 : ClosedState (140 - 7) 279 (0x60001102000000000000000000000000000000, 0x2413494046080410010000000000000000000000000) :=
    (br 94
    (br 178
    (br 99
    (pk 9 22 0x9f36be9f4ac88a2b046c5a60d328fa2f25189dc633bd9eb93b27986c58deb35895a7076c555b9e3cb110ded67cc1de5bd3acbb9114565326962b63b7cf868ec5ce4fe11f44534e8b2d8eeac5566f7a3eceb9cca672d9dc677b34e8ff21f716751eb591cee3b86f35c62ee44ee73a4d09ab613587565566937f23bcbe131bf4c64e72fad01be9c5c9bf23558c431b58c9225f8a0d64ccac267f4ecce254713b310ebb86fd3052d6b127b3f8c4b78b5e34c98fd69c6b1b82d7b186b79a519247146257b08b8f3bee5bb84c865e11e7d2e6b8940592f158d6b192684d2ab863cd599dfa2cb3ad44b358dda6c65ade5ee772c45cf3de2185f48c868fcfd03f79a7a5d7e83f4312ceb3cd996694191fde868c675dee72682f6cdd8c94cfbbdbd3af4353b06ddc19fb06b0988f4ebd29aab6331a1a26c79e558ce28149e26beceec55e8c46f5e5990cbc4beb09a31279e9d94a9ff14af4ec9752c4ad2bd62a498a4a8725b090eab0c5dc438fada9)
    (pk 9 25 0x9f09b6c6f5f6a95c73b6cd74f8bddb33fab4b9b222e7d626de3052bcd669cca6fcfa97c6e22e9bdce6136fc29ee196d65373e99f6ce698fb8c4a0ffdd17448ae56baa86569b9db6edabe1355ef640d5adf3dc7e6eab4db59bcdf6e72f170371d89a1f0b9ae74b269c9becb276e2c92088c4a8743f249dc5fd6a877ee6d4ba1fc793c4ec6c9f8b13ca82e14347b82ace5b3ab305fec5baf1d71f9ab162f07c4cdcf63b96da7f279134d73545af09249673f131f8f817c2f36d8d7239881faf35e3c36f089ab915ef5eb3cc38f24d35c62bd2bf55dc35f54f5a59acd53b9506db7ece310a61e3d65f6435ebb93dc9ed59bf7707f8414361a0f95e2c2bc7d2f9b57f7d82f945a1c269e653d9431e6145eacee7acabd3b1b4e3257a3dba0d049a73b9f6642ab6b31616d5ddb07f548b34e5b5782dfcfb5f70fb384d47834cedda903eb65e7722f171e9c492af30d1af652e6d9a76eabc5e0b8c1792ebc6436c62a0d39c9b6b2f462f5d7cef1))
    (br 190
    (br 98
    (pk 8 28 0xb997fb55226277b98a4f6726bcf3fd092e711314620598a889ec24bca139f15ce6725fa7bfb1e7aafd15e21895fe69271f59a7439aa7b094441f8434fe6d71dcb7025cda7446a934313db9b4eccfdd8adaa0488a050c3402c26fd1dd1102c558dce612dafd8ebb4d0dba1892484324a4017fa4735deb14a85baafa4486bfdebb15b5f32beccbfc75abeb3fc52b335c343379ad8d3df0fcae9e8e98ab643b98eefd04a19aec55a877f37e83d8a889a61ab584d14a37c99ca5ac9a4aa47d62ea06e70fcb342c5ea237055fbad1d72221be2f2c7c97b90c27f67d9ee77e71ce6fa61b9577b6f8fde591daa2a3a4a39628f9f79fe3babcbe8f3a121864f2c520d2730915e24d)
    (br 104
    (pk 7 19 0x752ecae53393357cccaaf1aff4b60dc9ed4f3f6c652db1dcc17ded7c3f0bd0b148a829359952c26b58f8d86e709090e65ad05e4c6e127f6bcdfda897ce2df91b95cc9462cfedf1d4b84c5fe412f3afafe2b086b67a178fc52b5)
    (br 223
    (pk 6 26 0x97733dd0eb58eccaa97d9ed3d739523f247f7206fba22f2e49eb1ad6b17d86837023306f14292af5ab4159b935be21)
    (pk 9 29 0x1955a6e5b30a48bc668f0d3adb14ee6876114fe4e62f16ac696ca1af05e5cda7fab53957d73dca269d72255ee56b69493cc2e848b5fb6031afb9f2aa1cb917e28372b51294c1b735ac5efb633e5576c31be6a28ac4ed3796fad6fb60ba2d6c424490bee65ca22b58dba2cf4377b210495a835dbdb636fcc24e3b9ad6125cf4b2888b0ad59f72732d9db0dc746fe11cb4dccce920ba61fb661dac7849c63730abe7ab12cd45ec25b309888d379ad5db2e6df2e714b3091f56b63799e78a0d7105d4f472af9b8849b74518d88b29dbe3c3f6bd0343bcb6ac519f2aa8add5631524b677ad15e7bda8bcb68fe53cca86e54b6c755a517954259c394597151795bf6c9a34f3e1355ccab911479cfcb99c3e3ebcac5de3a1e9c847d5a89a1fdf2c4cdf6c6dbca48875c8bf144e2c5a52996e628ac6238f8e4ef7331a271f4c6ca7baf5684d31ca8b14fa54444fd93738a4292447c4ec655cda5eb8db1f4907fc89df2c316bd79ce49a10a76a5787ebe3b7930375a93273c20badab9452e78f2e6a2af8c7cc4b611fbd60fabf141fa7a5b3e49b65e88a04547d98ea43f3ce7ac543d136f5090c52b10d1b))))
    (br 196
    (br 109
    (pk 8 26 0x5b192b8dcee97c476a874ca892c338a569bef9a6d69e7b4fb9cea8ad6976a8dc9543ad5f392e3be9c4e6af907573a4df6d2d8e5df0ee175a416f3f2e58aca19b15aaee4fb6c334b8e8f81f772a4c69b1099898e77616a8dcdb1d2b8c8a9cf020fc4cf6e736d6ca2ca0fe5fef1627b172771dfdc6db147d772d5153bf38956b42bfeb2931d83f09a8f79b5a53eb59728156d49be2077fcb8b09cea2742d567f45289f9dc5f754131f517b0a147bcb64cef650f9e42b21998aa053f3565f4b11d8beeb63ed6a5f3ba7c484f739625674965b27e6d89e3)
    (br 108
    (pk 8 22 0x34a38dcce0a1d7731c1e1f1df7e3bd92e63bdf348909fbe561b0540a3a81d52f5a76109a5efa5c97c5090df92048fde58bc84a5dab62929bec23a970ec56e66fbba1c97634643613ef650998aef3e09b57c82f387e930513ab9944f3b8c5b0cef888f2d1d7f739288f3e0ac677a26f888e15092aacbbdcad22a4f36f261f58d36d026f8ec85a1dfb8286e08a5f5134edf15e30d)
    (br 78
    (pk 3 5 0x2c4f61fb955265)
    (br 89
    (pk 4 9 0x1ce3985029494caeb9b49cf629133)
    (br 105
    (pk 9 28 0x3f4a215acdb356c4d38d51cddc4f3eb492e56739883105d572cee4bee426f66fab879d142ac47d613292e560befeb3fd85931fbaa9e139880bbe263f57c371fb98677eedfa857ab584e5c47c3be6a992e70cdb62739cc4364b9587ca3de2dbdeac3125d4f3bc38430a4972cd39aed2a24b50a7c37b27b32b1a1f88f3130fdcddee513ad6d2e718d19f6ff7cebbed87d2e297988e1f59dab5cc4edf92f3e13ef4fdca7db7b39c2e9731d998957aee8715bbee76396234a793e3f0cc7c8e4d0e2577fdc1b856d86bc63b92e4d941f77ccac2cf61fb9cacb99946e44d23553cfd3335c3b2e62dea8543856ca5af896ba218dfe629739f1b931853d2f7c2b7b30f786cdb2d6df5fc967b1b64f9fc8c59f115bf139a76ac56f2b599c66e70f8fa13ef439b634b7e27b98ade5dee76556d495a6de7e9bef2a2e96551357cc6e4aa6e4366d87dde519f12dbe3f0ae6e7f6f41fb58bc261da7c3e97f9c9f32d48a9211899719d)
    (pk 8 29 0x8625e10525f144b3285aefbf4f662a7e1af18e8fa4d723232dac05263f4392e3736cae276306876fd0ca4ec63726ef69738b9939f25d9c4351159d1ca648daefa7c7d13bbd3f3387ca60456bd58fbbecfe69c4e4d33f369b64aa33bd83e4f93e73bd3e1fb107ebe16d5593126fd68e758acd7ddd73a34f96cda472195cc43e923be1a73959980a5ce7c6efdd5ab35e8eb35d7dc522b34e66a1109958c650d0358e4ba25dc0fdcd5f445ab3bbcc62369415a16771893f7782b6a97566431f4bd098734f99ad6739d2b99436051db98ad2ab6a425efad661b9a5f13bbd2e1b548ac26cbe4889ec14644b3ac3f48f1))))))
    (pk 9 26 0x3981abc36150dbd64aa32442af6d43e6e853162c0a3326945b98ec9fac45e4bb5b9dbee20a75e6615a4645e3a4b10ba2fd0cd7326bee2a8f40897b9bb78153f216e74087e1095a062f71dd0e85e564df303f18a5fe62a4ecac361365f0fbb79ed628192c155cd449afb86d021fa5fe552ccfa15c5a3d3c9960a6b9a7189dc26c0d2e8ad026d0ec325f5a39cac9e3bccb40c5f0e1d4be4ff5ac3315b6652140a4b0cc77a5550ebc97911179110b55967e66f828bf855a334ebee8f88a5d5a7b260a65c75e6d2b12b09e4cda8cc74e810a81ac4578596215295143f61636374289e3e50730f89a5747891caa97dbe75caaf1595e40e157c3f34e7b63698a986fb9ab161dd58d71ccdf4fd3d8a134a5796a3656b4c9426758af3a2e73743b16473db4d8a4a149737fc84f1b4cdf8fc3a5ae9150e43985b982464a3c85a5f72b15ce1085334906dd9188e4452b95ae6df93f2587d5a5cdbfdf40cef29931a756ac8295c24cc26216fd2f87e4f15f90155e4ab5a7a3e898490ccf4c69985dcc9a7ace55b185cf1e16567b0fc96f31e136987ddee5099d1b0dd6d33e737))))
    (br 88
    chunk_1
    (br 178
    (br 82
    (br 104
    (br 236
    (pk 7 24 0x52ad14fe3ead6e20ab461762e9c63c74e58f1a4f328b42d4dbca2bdb288e8b6f5e4bf5c5f924b263c9852f5c2905e24fd7a14b6f2c4b4c68bd255589952c74ee36b5fa2aca21771338b4ed8982bf585f28ca2d6d04f82652921b0b28d7cb5fe98d36d545a82ac5f18cab1051f58fb45a972e56aaf5de4fc2eb956fd6162b16ace6ed1f58c5f0dbd2c9fb958d858a962da6317dda3b)
    (pk 9 30 0x1b5b11f430b5b28c9fed5ed8b15b769d635ad6e76ffc9519cc54c2cb45d3974f5556bb977b6c2d6cad556975ace8a8b53e7d17b63f18d56b6a0a6d539adc5ae55ad8e5d6abb545e55972530ab6fcd38fad5b94eda3c7e1dab58df9221d8ad77f18596b6933b4e9c7696a7d17cede76f1db952e9625aca3b78eab49b1743f2ded5170bfef5aa2d1d0b8fa39f8ab2552f73fc0596733d925fe76fa34e9e43569304d7b76b16b4ffc90b5263157d7f2550bad61f8753c545adbcb587eaf86d7a4aa0ab67f80b792557cab13f542e294e6130e68f616b398519fd5a5895da686c5458559db050d9314f557f15f23932e9d2b94ee7d128fc3e29da96f31562532decbc68c6ca2aa0fd4f3ee3a5b57c55426ad915da730b634e36b41469c3f71ab46535962829cfece60ff1874ed92a9e482dfcc2db4edeb24aac2d94985f9967917b6191383b53c918b562f6d3c4fd127fb7e271b905a705583f475696ff362511ad1e268c87c83c4cec5b58a3e51e310fab44d6b5b3c84d9970ce65172d6fa0bf8c1f96f1715d8dc7f245ed8519f54da2b4f24d188221f1f85ccec66f6d68cda1db95f925a59569d36a1685b27f0f9e49ad84ddb16fb789e3f0e8c43e0526b52c45c2d76fc671a2d2d87602c5237b6b563bfad67d1e7952c9654b))
    (br 192
    (pk 7 22 0xfc12de968e0afdee4740a3f0bbb7f29ca9e67dec4ee8fa2673b7e3028ec0a3fcd53ebec2551f9784aa0b32d1e67628bc3e3ab63ec74a2942945dc3eb162a458f0b17f25628bc4d2deb1996ca30b793d87e97cb785f3b8be899c3fd8c0521b54987f99d8c92b7e2c558a0995d920505ef2d54797b614999d8afb41589949df685e5b1b)
    (br 108
    (pk 8 28 0x7aff6b3b1d58528ec7f651268e9d3c1fe297c14b12d0ff16f0b1853e59223b3fd422ac2dc693b055983e5ed14f1624df2acb12d4be95458a58ab1056e1f4b5176c4fb2c25adea89e7aeda8b7a7a452c3fcb3f1dabed54b327bba3c7d985c1554f6792d5b6a9332904c20a1fa5d8d6f162bdb5989a4f5b2b7551eaa89e5232cbfca2d87c2d934b559669d66c458ae9d6cae57fc92b7ebd396b44f9713a7c98149eee598ff4792eb29cb8ce8d396e921f2dd44d3a85c52c492a1b253b25ca7736a14cb7f83f0996b97171a4d2d5550e626b64907e3efb3b61fe652f16586c48e1356f3b8761c5ed96963aa8f59ccb30a2f63414befb0ef44110cb15aa9ee2d33ef18b51eca2fe2f2697cb63fed)
    (br 117
    (pk 3 4 0xb74386f960dd1)
    (pk 9 30 0x8fa247bec9ff5c287cdbd5f4385a451935d44622b14934750c4f0ba3ebe9f6b39dfe0576c0a957ab1631b5255b8c5728f36bec3a5bed45a4a2f698c499658bc0bc5a63e39fd88276f7a4ed6c0e9359ccdab64f3b69182651ee32571f43e6709a751e05170ff30adcb42dc6aa8b65e47928fd7a826d32ac7940432785adace6b5488d84d04bacf94f1b82269ef4398eb0cb23bd60aaebe9726a7bd7b516d116a2e135b788726d0826a46dc3f0f96e32724a30da443fcb25d310eb285f097a2f76c48d14909a43511880b934b4ce1b510fed48e4948f1288778865de359a77acd77d87328ced8ea8ed426b6f288b8a35a8c4e23e36a2d2693c76d9214afa50a1b1bec51c2b69415df6d316ad93c645bafb56531f2ce6753edfa45658c4ff4fc27a18ff0b83f0f95c5ab3ca3cde88fb51910dae1f5db24a7c1f724afa988611051a3abbbd22a2c63ad3acd8869d2abbd8cce5bcda917ac62bb7d3b6f65e85b34d887fb53ecfbb1594f1be89f86fae483f73f16ca7f07fca08e5733fdb3fabeaff69dab9462f616ee9da4e9b41f56ddb265fdc6b2c120b5639fa39963d2c0b62f431483f02c9a8f0a31fe8a51f6e82aa85b8f76f4117d7ab10d9b5f67165ed)))))
    (pk 9 27 0x4f57daed51889d96fafd1d671f4ebee8891127e98caf454157161a276b606fd9166a9aaa9ed1d1518f1005ef8b82aebe96b1e435eda6269a757d10777e1d8b3d990a0376b7ac289a5b58e28b39b4d7b6815aacfe6febc747b3587d0d06c4d7ac64d71543b68e596c6b4387d3c9f9955f4a40bdaaac0db173af4b4c513cd5b5a2d111c7cb15edce1456446f8dfdfd128e989c77e72ab1f2bef29954293b16a2ccab13daf4da294a2528c621344f1e4996ed64707db58c914263fc51bb67dae6896731f73945ec289ea2d226968a9be7ad3e2d2c5948d7bf4d315e24b7f8af05d28f65a32615c8959540d3ec4a2526b0a552a77c1a4c0d15427a6ed14664b656498895de895ee239875f6542946c50e29430b67d7db4dda4ecd70e5218c584eda58b42af57f934ee91155adc5917fa6512c6cbc7909a4aef34e2a7d8f6456fc94989f5f698cd11ec4c4d2d10dcb770965a3e557ce15c4cab1b7))
    (br 97
    (pk 9 32 0x6b9052fdb9aace35852d389e8f3acfe47b090c6cc70e47628b48fa24b9984e47af81fa44b77205f4c966dab59c5e13337d8a20282a28fa9ebcac9ec5e47db9f78afc918b565c821f515b92a5f1b9d2ddba3923cadf64bc62587c950736d6ef1ab4f31a89abef6a89e3d8a4bb19c86327f23ccd66fb17965e58c271e961363628e5bf13bcf4fe458d8d677a38c71f2f96e1e56a5f1f3742f82c51ac6fa6779684d16278fe6de84c271ecd514661f1dace25e36ac66e5a9fc676134eef4709e90057a27f7fd867658c3a6efb30b8c44362408cc0b6e2f25ae658e7f0e61b669734f15f3a8740c589ecff04138b0bb748eb109f796e86239080d8bf8d8e41d379163de66134b8f2bef20a472d08415831e2d72a05668b23d3c8f17c362fb2c290da3d16b71990cf70522e5cd3b59a75a698445e313bce8f7e4effb2f714d33707ed3ae63edbcdfb7437c675722298ed6ef6c1749f9db8f07ab4057f6ac2baa8dd610123c2afe746b590d5a3a4c725976261ef0facc2d4b0fc7ae318f5116bd8020ab98de5f2fe5efb199462cefd535715e5b9)
    (br 187
    (pk 7 29 0x61dd45b3414bd8f375a72be2df6274191517a271f457358f692cbd358156456afb72b59c573c21f4b78eeca9f7114425c92c5eef7d95c720f18928036274264d0e9689f9a1da157c4b792c95462def194481c60fc5eaf8a478a64c1e26bbe7a3bbbd8a67d32e61c74f08b9e9c0bcfc4d6280b945a571f16555f7928a57337f5a42d2fb143f72bec5a573379)
    (br 162
    (pk 5 9 0x5887dbac20a97c36b1368bf7fca05d2bd79)
    (br 70
    (pk 9 30 0x87588038dda63828cc3112c7ddddd0a4b0b028b7e98e275cc0a2e18cf4c24d1d8eff66d376c4177bc60bbc96d49e1f7623e95ca67b89d3d3de3769583bad12cbc1371e687c660e49ab2d3d18a3c3e87ef2fd4119927f9ea7e09ab718b6abd17c0bba9e9db254119a2c963b05fcd335b4ad2f07d1e32390fde565aac54cb45bec5e79236076c5178da1c624baa9aa1d32ed633d8cc5e5647876cd3c96d55a334ee5f94330df7b4c3de5c7b19628ccae3a69c8e791f0e74f5647ad6ce0efecd2d5831d58e65cb5b383ff619ce4d39d12cbc7b25e0b6e6b48b0ae73a66727e3b2f8ed2bb156e39fa58edf6b592fdccf62134e39c6aa87b8f19a2dca9d8c663393764fe2a47173a6fb17a5f0110959f604f1f8c05e4664b30ed42f626359338e5ab5cde58a8b7d85c0121199b45eee0ee7431b1017696a31c85f62f2587c6e45db519f79b509fc11bb1eb99bb04d3a2c8b34e3e9cc8bc53c923dbaeefb3d76ea588fb501178d81baa8bdf64f3ec366bc5887350b)
    (pk 8 32 0x18cd5bcad64325d2cae4d07ac48e7747d917d8adfb561cd45459b55a2f6a9592ca3f625bb67d8edb50ac841c6b24d3f28ed5ab997351718f57ce597c284edf92c9da2c4d58a08bd5c13b7e3ab26b9a757de4ed96ab31095876da92efb84dcd88856269dd5f31de748b15a8dff2b5622d1fca6e59d631114f8d25f48ebc9312c771d1325cbaed189442f792e12d1e0b2e211589c44cc638e98c4e3e7a053180af5b5411995d9adf898b92e71610bb54aec52392e4d2b4eb744d622788ae625c11509a51f04c560ac4c063f945e3c94aa6ba2cb56d5de76d9a36d3))))))))
  have chunk_3 : ClosedState (140 - 7) 279 (0x60001102000000000000000000000000000000, 0x2413494046080410000000000000000000000000000) :=
    (br 100
    (br 196
    (br 178
    (pk 8 25 0x3173de4b65698ce9a71ad856e9e198234e0ac5f338ddf1c7cc5c13c6e78b96c4536d3e57d5b4ac8a332c4fe37c843e21467d7bc99e4d5ad6ec5a91e53e6fa6d05dde74710a1fef894c2da7458ad8c8f04617e47b9964a2193a7c431f829b464a6fadf7924c57f1ed3b5e7ce769c44b1b14bced0c9c6175492deb6128de6d503fd5af07e9454e33bd120cbe0fccb9d8a362783f265f10ff05045ab5712ad4b9dda134a8626f0c7541f99114e73a20b4e958a3e1d05504432752ee7a0905b5ed1a68dfcd562b88af1a76b9d652f87b61fe0babfb0b1f4a282c571ad35231bfd2216f7982522552b8417db46443fcd5139d0f6d05bf6163e89049fb9e417c45cc2d44777ce267d17b09af3f2f65)
    (br 122
    (pk 9 28 0x633143f1ca9e5563f67f0d89c9ccb1496c0926fdc9cc53c680982d38a7c84f26c715e9f5217184af976326f66ad3e946ad2cc6b6abfd11495c54f66e609445c4b0da50e45ea1148298a96e66375c4f265efd9f882b675deb5cca3be2f6386493ff417cda2937286512735daae3e62183c946ed5132df39f6c52e54bb7c3fd1109248a99c6f2b9ae14a2294f625f3459cbb9b147ca2397453c4fd5396758e5b93dc8ae4fc2096aeac2fb9fca379855032f578a4b9bfe58e87ee61234715fa69caeb5b18e4db35d8516a6631d73bcc4de5ab31c55df526d55f45cf3510becbe9469d6b5495c52df1921cd22f5b8ae68731c5469cbe84be5b18a4ae6d8e573bd15c7cda25a50bc13189a8a3153f7cf24e5dfe416d1513c499c5217b3f2a4c69405938da78227ccb0971a639abcef22a57af2e7afada8b9ce3e638b6289f2e2b12c98db28728b218bcdc874d5fde5bbc1de5d118dee7c7b371527c9faf4a30f12fa05fa304a2bfc9cd660a6d278a4b62ac69e648f2f142faa237149aed2c64e4d)
    (br 186
    (br 167
    (pk 7 21 0x1452ebcc146fbe6657f2cfdd8e57f128abc974cdab7b394969ec219a89ab7bb72dfed8da0a7b2792d8c33b77188842ed8b15f443147c510d6ee34721f8a6666745b147d28bda24df7a337267628dc7d616a927345b882f902e71edc6e52193c4bdf73c104aa6f3f0ada9b61f9be378d1b95e7eed36c8705a5c5737691f5e41e4bb998aa269dfa1fbcad643091b1d173572f)
    (br 123
    (pk 7 25 0x6e6b9c85c4d510cd5e14957fdf36cdfef5ccef27117beafb21f5ec6273db9dedf821b77dc6a0bb940d44ef7b798ada47e51c51050d8a0a242a05629b6b7273f282127b5b0ea08d9cea38c5738e30b96c3f2f)
    (pk 9 33 0x9e074fae7a3649f9fbbd96e66a1188a8621463e59ec3ffa0def31f584f65191c5688e629824ec895c650dc6c3fcb631134a3be57238cce5e2f90dea932b9d67eed06f15aac65793f8d2ca57050f8fa32d56f2df198b82e1ef963725e448e0b9ef1aa60b7ae31062df45ade0b1fe20787de4746f318d8bdb74ba998d2b7cd21b57824ba08654b244dc838d8a7b2b92ec673f43b558a3754a9f2c541b0a2986cde3286c5c31610dc6d8a337136c6ff25f41d27fb1c16632b028ff1c9be7d54dcc34e23dbb9432c6241977e8bc25a5731c8ec160cb0972ae63ae35398f656cff36c94bf94dfa9749fc74d3b48e4db17b94562a4a123795e8a3f15d8a51c6b9a5c9c37b97449462c23936c1e34fe44aac709ed6a93963f0cf9453170e595ec9128e7ef95eda77b7c284faa6fdcc4ab7573c94dbe5c83cf72b9b94bc12fe97373c497fd06ff26513a5c7c273a042f744663f77b824fdda4a51c5e7174eca5e738d8a60a1b093d86fef1d5bd581279a525b147ed5289385dda6fb295c6e6ff90d8bcf2b676e36967)))
    (br 210
    (pk 7 27 0x2d9d3fb141d614cc0b0240a589edaed410cd163aab616313b9ab395979679b4dbd8a670aada9089e03beb58f263a6faed71a01df548ea06b58f86f9f53cac5b7b19dab122d9789c016789a3379051789c95ca12b58ac3fd236f9f3174ca0117)
    (br 74
    (pk 8 26 0xaec8626e00efc2b05d3e883bfa931a996e4d2e6a9199d1939b8e4dbc6282b58cbf257313aa4ae06ddf944d1f4b9053a415489a0ba4b76a86c1516c519090096c7d0f03a27c2c647256016fcb8e5bf07add7a69cae6e5da9fa6fa4aafc905d06e420227695ac36a977f90146677090dbbd3f0e756821b9d6925aa47e09af2b5b94ae0f695b7b16b97cc55ac7f9399ec360aaef25572b6afd3dbc9b6311356f5212ca1bf0ff7ca63700accd3939bbc25da822113a7e7b1f16bc59f)
    (br 82
    (pk 6 25 0x729cb2b3bb567b7929f2aff71a16cac9a43013cc84671f859c61f94cace4ed97c771b1edd18721d19a0bb99e36f3de630f6d43e1ac5d3e65)
    (br 180
    (pk 8 22 0x836e8205c5770ab699f3e268ee651480bf6e67fcb509532e9244131d941731f174815cd42a2a4544f79e0e73f55808b2a0adc4d2d6338a9741b2b33e7d4249cfe328438baa309f85768ac5cdcc0b2e925451c822698e6d1586d158d6bfd4b8a889a17ed06e0417df2df98ca3a172f205e6c6933f33ddcc479e16b22b856f9ecb6a299cca1e73804da723cc6cf31dc6c4d57d158aac875f6afb8dcc128b46a4a2a5a44328da08bc0be63902a023656a1488c44d4fd561d0ba898ef242d95b7e9f0b92aafe0eb77a293f1787f814c44d28aca81949520117fa9458c9b5be154532c08eef62730e86d73a95132e7f28fdf31df3d023598ea2f5a08ac0a54f326836da29fc388502fe98e81678ad4506a7944fe441b3920b293e2b2d78ad54593f6f89ab705b2135eff7)
    (pk 9 32 0x30b822f67a889c661f1dc27f5e7e935859e8bd50cca9de940b92fe8e5113f5ddc57a2a8b51411b0c5e6644e619992b3cd2c71edbff38369094df92268fa56c2ca7f02f5e2b1b79dca6b5e282e951679c1513cd8e813f55e1f25cf0a42e0b88495568ddeda05720f67d565fd452550fdce0119c72370aa0f5ad6c9029922d5e7baf5058ab5bb908558df6df4798b8cd450502c69e5737464b1dd735929bc83c53f87f85d17b65b25804174e8c9bbe2fe0ffc50b8bd7a327469f92c6f2d93cf2e25cb7ac95de4a63757d67bbd022f2732b510f89c1742e3559e0f9b8c8dafedfe7650e96e3ba51babd5210f3b968116dce3656268bc1748958b3e0dc1e26b8a04b63937b65bdbf6ac7d2ab77324361f6cd65030afc937c05da4b2731789d3f25537d953ea9e50170fdc5223e325754a7e0bf999c1ed21dde4ac1e1f19b6817f77299ecaa29f7b))))))))
    chunk_0)
    chunk_2)
  have chunk_4 : ClosedState (140 - 7) 279 (0x10040001102000000000000000000000000000000, 0x5014b4046280c10000000000000000000000000000) :=
    (br 159
    (br 152
    (pk 8 31 0x51e50ecc71593af4028f2fc0e2972cb567837e562ff72ff89bffd38ab97694edfb022f8ef8a59bda352de5f92a0cad09b47ddd96c33cd96d8f4ab40269a931efcbb832ff2e2ecdba77c21eec297e8dff936ad2fc42cd1fcdf26e8d7c13a1df653618a6ec340d38abf360acd2fc941fab37c8bed28c8e5f9dc3faa068e74b83b54cf4ab77fca667bfe166c8f01618ad5a833316ec736d58f36799e1a8101c7c2f99e42b72ba3d9b37a4bf2991f06ad9f0431e0d0448d6361a0dbe5b45804a2bf14b545f04d50da14cd04f3cf23)
    (br 163
    (pk 0 0 0x0)
    (br 202
    (pk 2 1 0x4fff)
    (br 167
    (pk 9 29 0x73d125728a4aaffe1fc5e53548eb5b8ed168f02afcf33be797f693331c774f37ee74fc746bf97e1e0ee0807c0d63ce1fcd2a4efda31c393341ad1ce3ffce4fa28dfd80ec3483cf1bcf74699cc734afd5f2ed3f0f86fcae51a7e97cb976abeb1234e40fb98d3be9419baf3f9cb1663aa40aa9c6e7bf81bff81a3b0f81d5f1bfec06fd81a1ff4a2c1740b52afb5674350fe699a1ffda8343e3aa206f9fd686cf5f353cf77383e86afc7f51f75f2fe8b3cfd4fbfd87f91a67ab9f7033cd3cf76fc3ec9154428b051d13b1844bb53676acd5b9c7c0d0f31e762b4e96e2de1ab113b3b6af9468d0307fc60d9bdb03ef16b7253cc2a3446f68cc1dd4894e3ff5b87f19bb962ed6782e9ff76f0363f94771ed9ca8ffb86681a2c3676d9d99d22e23e2348e558ed9e7753ee346334161f573d70362caefb72d621fc943f4cd84e13e76d58bdd42fa21d756af9d62f1f2162cde6df8730a4a1fc759e7fd9d89c918b7722e8814ccafdb9363e4dc1615faa6cb71d89c671e3b96344bf49c5459d94d8c748d6fc770f87f250ff676a25713e941bcd7e4189cee870bc2304b70fea12541710f23)
    (br 176
    (br 123
    (pk 8 26 0x3487f71008df86cce272b160da182237e37ff38af6b48b820399adc6782336a6aec9bd27250eb46278f17bff5f8365e1d697fc33e2ff5c42a83ee2f1b8cd9c3308a6f272317faf5aadfafdc7438d4943fa65946862ab8b007942f90c3fbfe554236c2c37d480b3fe1fd43665a8cc1a6fc15fde3c946a1d7c76aa1c6736ad1d86633ffe2a4307c9576a691ff45199afcfff1c6a03c39eb8684ed5a947adce485)
    (br 165
    (pk 8 21 0x150b5f711a89c667ee47b71af7a2dc2a51282d6916da8d57a9b4f13d5f1fc2abf75de7e0a8103834bffea8baf5c85804758de4a29a4e07530446c0a8d9ae5f8a45f858b26c36aaac46b02150772c86e2ad19ea976d2746a957c088eb690adf9bf9b2da5ffe09c431ef377f8f57dff03829b3a065b1b1093f206455f88755548cc8f0d17c11aa22cac17fcd508905f1c535c89ff2ef7095ff3ad9ce251938ffbdc6a9b5ba2cce76dcb3fffba46787f5fd548213e9af9c7085958241d50fee4918d529af452fb6b70fe820890b3395cd)
    (br 116
    (pk 8 24 0x383fd35ffdf96f07f27a3de8d620cfdbf20b7bd4ea9bf1fccfba7f829ffae4a31aa3d662076643071bd2533540ec73ff766ac189b1ae8fffe9418d4521ade81ca64dd343b25ad39c81d2014790c6bd15993814b3f56a494ce3503acc07da8510e36a231d3e099e71ff75e9d70fe29af85544b791a7efa55f478a46ff485251394c84e537e355bdbd25339263a3d7a51a08848fafb966d0755)
    (pk 9 27 0x71c4ea216f1385d24ecffa795fdfa842aeb95f35005fee5eaa8ffc58d8363f9ff87335281bfde09fba190484670eb6bd34b7fb2b9ee35c73711a8374608865baff7e5361c270a73749c4848b22f6a720de566c0d93ca4a36eb2df7ee2d5a5ce3a50e3971d55a106da48636f9b253948dbacf771d551ca1c2741df9b5e2715338c19eb9a6ff77ff3fe199486d16fd92dfa1c284e41a68d6f47299caaaabd632d472ff82a8d7c235ea9abb2de4a33d6a0c867462719e79162775f33928044e5fdc4113346d3704cd0092a2c9d8d93b514c944e7266ba36399e5968b050be219b669cac73fe361d704660e0369ebf0ed7a27dbb3fa6c6bb1c6a212094654d355046543b28c4235250db3c86e29b7242727bfe022dca928bfffaab9a7fc1c66ffc86252b0e7fd6f5f12855cc794dd5))))
    (pk 5 11 0x1b82ff87caaa8afc8331cbf079d711981ba4ffb68143fbecd))))))
    (br 169
    (br 152
    (pk 8 24 0x4f8356e8119f47fe21129148d079ff9967ffd6691d92eb710a1c3bef0e4a996e214f6c9d6647999ffcf2fe2e0ffe4a90e67bca7d03a532e2c25c30ba6c9bbf959a53f5229b483d6ec35733cffc7b4a4fe0f1514e7c8d07ea58ba9965fc9e7bb7c426d157ea7cae4d8ec8d0b868db86860eec96ecf5f9a4591ddb96f8c6f17e395b0e75672dc7ef4d85c390700fa529372e11b365fb0c1e4fd527ba5cc3c6839f1c79f06ab8da0eecd1e0ed1f4503ff852847ee15c4a817fdffe15605975557998ebd1487f03f3cbc17206c6ef8f82051ebe2d344f3b308bc71481c3fabc47d159c58561cbf01cde3cf48d4823eff9b5665cb56e381c6f4a6954a0e7d2e71d3e170f076b328f7b8e82d5ac83cae8339f8de9f4b939aab7fcd)
    (br 161
    (pk 8 24 0x3edc71cf1e260a3345db872a30cd046abd7738e361fc77076fb738d63c5e29a873c660a8b3a71c27262b0d10ebf937dac44fc762738e54dbb37a83ea760d888721387bd2fe560aaed4694ce2af5b84f4bcbb70cb7618270e74a6b671791a9b432cfd2abf374f882360f0ec7ba89abc5353bb73cdb42be382b4f8b3fe8b2f085e616e3c5363edc3b04a3459509dfe88e699dbc94c8d799468b9f3b89ba85bc9cf8d57ef4e8727621690ee57023b8fe0ff7f83c1ffccff9509f1c6f0e62cc34ff3c8f5b97eaf7fd44283615a8b49d6f93f134f8293f863786e3)
    (br 202
    (pk 0 0 0x0)
    (br 176
    (pk 8 27 0x3f7fe11c986f9b1a8848d3ff622286a1e1bea40e3f57e8b33d37ff1f17eee1ad113e86a34ab771c17f9fffc61722291a260f414fadc8e0ddfe6da7c80e6e2f4ffafffbcd8f728c9b9cc1b7fecc521d1839b9a46f2e86832ac997f0d47b7c520fc6b71b89db54f3fe7fcffe9578851e0d5b9462927dc917ecff5a8a52881e1c9e7ff8e139bbc851e6220769cd036ee2f4a43408841d45620f00f05fee8f392473f405a059eeb8d3f852797fb72de1c4cfdf209938a4cc1493868a5ee365b378848fe55129a32489bd6a2519dd7a1fd0e0d1abc93c668b718206c7cce5b82945fb954de51a2cb7acd9ed2393b8cc1a26bd27a1dc5e4150b21d661fc6626cf0691a290d97fff029b93ff148bda4e5fa332de4a0a26cde395)
    (pk 8 26 0x51cbcffc9da1d52ed5f70b9cfaf20c1c5e7fd441a14e37fa099e3f946b72633e227723bae7d949ff1d8763cf733c57e795e15ff261dc2998a5160d50c7fff5dd228b056eb418d942a31084c3c1b50c29b78c97d9ff1b5fe1fe2f10a47cc13677386d5f873f328d866f06c509d772cee0726917af3c668b6384dffb1014eb93a2148d2864cafcf8f0f4e4c3fe7b3b6925d57148688fff834f75b9461de34a5fcf77fc7a727447273d0fc704abfcf7972ac4438f97c638bda44de426f327dff34134bacedc70bbed28ebe947adcd344a6f2ffb893c19dba7617c4ee059a0f9b)))))
    (br 167
    (pk 0 0 0x0)
    (br 174
    (br 99
    (br 116
    (pk 7 21 0x6ad52f617df8d5bdbc85d4c876ba5f2cdfc6742c05137ebfe077b0b9bd044f3a2be0a6ee3a5f557a80508bff65a7189eeb364a13555d4b2ad4bf9ecef544f799733c4e8379fabf9caae199e54badfc42c365)
    (br 158
    (pk 8 27 0x31c9bd95e42c35fd8c5fd55ca6a97e88af5da8761a3f3ceb02b367d795bff2d1e6a3ccfafa2267207cd7f8ce6ebb12a6ade99b55631d464afde617d6eb3e5354acd58233ebd8d8e2fcd53c67e92fcce2a8f37039c14a10abd047619c8ffdffe5185f1579884942bb70ed0403365ea09363b7520a533ee42555c9618ddaab35a9f603908de82b14be675fd8cb54d98ebe4a3f8bf9649e7a65a1de47d4128d6e5fb7eb14db18a8764799217c8ccd3d3a459e3503ea8ce6f335ed047b8f2d586c667cd9288c3b8b)
    (pk 9 26 0x3cecffe47579c9438500bdbed556d43fa058d7a132c4276417cc0b368763548eb0c842a075940f505fbdba93823dc58f6ff8fa9b2fd16fb75cf164577e1df3119ebd78435f37e83488ee79065c1195b70f1d4f617d6e34bd8de67618add48427ff41cd10fe76275bf88cbfba865b1852bd16bfc3f97f6666afe8b5558e3fe531f516817b7dbabcf3c2757cdccf759b4f19c7b829479e3085ec97370ad89a529fb8856a699b085076a7ee5fc08ceaac58e9c972b3cf3f9c7b17f29930bec6720f3fe6df47d0f64e0b5540217ef64209fcc64a0c1e888f642017daab6e1eec81d8e06be6bdb0d8eaa85c5623099d6fe085fdde87670781d55b7e544fb741b56aab8e2105ea2dc6f1144ecedbf4b87fbec6a3a3dc1262b0b88cf30f9b04e671c85ec996fd4bfc5b0cbfc13ee6d5500d881dfeeb737106f65ef5cf003052c781c90b66a6d624dbf71cdff723244e97d259ff9068e2fcd439cedce824a07d5)))
    (br 94
    (pk 9 24 0x833baa6af16927e677795a6b916052ff19d0cb3fece38eaf1dbf27f64d5bfce2462799cd509f42e7109abf6df959d0ca9ed573f137e4e71038538919539c6506b9de4b6346e3b7e1f7a341ea93348f3a442369e74869a5e62c3ae2243f683923f9bfaff1a7ffaa6aaf6bd966cdf916aff100e1a75aafdce2460a535075e273735506ffb8ea699c4e940175e26470f82bf51eef4199c55660d0362dff1192bd81ae2e351e5f83cce271588cf2676fc9a0d022e4cfcaac09ce02ca9aa07de8345492e3aa83439abbf3380b35517ff10a6eb47ff56bd3c26e2c8e67114bfad76c27e95371838faaaf7fdbf4f4185eb486ef03b1d49ff31d7b1a7fd5ed52c9c9320c4193fdd28812a55f2b1615477af137799c0e7ee32520454344ab3cb0a1309fd7c42ffe870bcd9a4dc9ba68de134a27c184c0587dde0fb23ff5)
    (pk 9 28 0x7b038fe36a51aadcc6bcc373ccfdede6d04958ba913f74f1dc5f0ae2cb718e9f64d2f6713d8ff09e56ad01348b869171c8e88a1568237ffbbc8faf4e21e0bd352e91e6c2c90ded1b9497a8bfc1459ed7e7ea446497e3a677789e75c94fdd9e081c9c797a7aeeabd4da7bf46bd7ce383a2c3faa495ff1d58f042e1a7ee03c5d9b186b4ba91c05a444edf8c76517a9f0e1dacd02f37391e6e357ee4320afc49d53d92aa4a4fdcbf711d0bf8b3f7e3d40e59b3133a86bcc9429e6ff99c0591dde76a48d40e4a79c1279ff36afd52174cb0feb345b548c3291dd4d7016bd8261efc8241ffce826dfc11723edc2fa58dbf11a88ff37531e0448c7f1c8707053170446ae3a1dc57f3f74bb1e5f83fa9bf7b1d590763d3cea5f9f71ec3079db139663ff94f5c6f58bfe08a0c4e673dbf505c41ec36365318dc4e27eaac905eeab1abf6996175495856b3018b0bf8b5985cd)))
    (pk 8 26 0x30ccf5f878cb791a2283f9d0dc8d45267deaec9e5d18039d99fc9c270697cb211f9339cfc85b8e3af5811afa0de8d86170f03705deffb3b216076fdc55faa18f95de0afd03bfe275bab42f9a1d89e923dded294272e41f38672739167cdd6c41cb3a391e26c62377cd8bf2bf1e229cb9a9b234af8ac4fbccd071a847e5ce77cb8edf377b390ef366a05ca2b73bca2ec4b12df560f6791f2f0634e19624e2e27635c948f9707e690d622345c17b)))))
  have chunk_5 : ClosedState (140 - 7) 279 (0x10040001102000000000000000000000000000000, 0x4014b4046080410000000000000000000000000000) :=
    (br 164
    (br 163
    (pk 8 35 0x7b1d08a8b23ca876a922c66f615ad17f10d5e12694a27b388a5034fa0b1c7bfe4b9a24b8885443986d3e37416fbfeb2c774e30f10a5fc2a2c4277286cf396a4b9078a8b9e9fddbd5a3e8057f768ac27e75d85decc32f83fa7dff3786cd75eb7e3a6fd84dd2edff261359c4df93991b44d9aa21d251b1999a3983ada1bcf05434ee4a6540ceddf897bcc663df9320b7e9f25c35efcc9f0f1b79b8ae01328b05c176f8053f13c2ecdad0021a3b3193d940b9e2a8738ec0117bf84eae7b2064cb6591d3719dab3906389357c7a0946dcb7afe3323ca8ea7c27521d93f5a51014584cbc2a1467335f)
    (br 91
    (br 158
    (pk 7 20 0x5b958333b56ced5f371791ae50e6d5b3b0db18543ce9ae972f7cfc5ccf837aa6786d28d70389d6e976322f3504079b0eb3bd533b9f0aa5f670d52d133dc4fdffb692e2bc71e60c2e6712879ff270fe6b)
    (pk 9 29 0x1ff1aabf5e15492ffa7acb415b9451e662f669054672c58289ef67fd299e8e13bcfbf8b78f1980f164757c14a84508a8f4896e9e17c156744075c9b546a855f5ffcce57997a36861308a3b655f6aa5f8e754f917bf3209a5e3c8e3222929ace235798987f7fc3382ce41a7c3306e882f524e33d689bd52109f9f7dc13eabbcacdfb20ae0c9abe13f920dd84ebb7919458360e67372ec663cd5419aa2fa0aab31c08b0b1493c57fb82ea33ca0d48369b213549a3f19424f7fccf07412a7a32ec17a2836d5e62941bfbd8676fc35273254bd93f7615b2149f7fc0e15f3c862a75ddeea017fe6d05aa354a1a5e9bf594ec9e346e73057ac22b7e54072dd3b7ae971bcc96684cfd506e084e973dc67ae43b6722eb67c67e383b1e6b772c9ec947b9f3cefc27766888704a12285f7a305437a4ba7d9aa7dd64b93c909fd43aa08a4b42277c45ebee0a548b06b96d5bcc86010ec792b3b0777f446664bb156fdabc709c643fa3d426b288f76464358259e22a2b670bd7a4edc4bd3dc7abd6e835f0f))
    (br 190
    (br 165
    (pk 8 22 0x4d87efa99d66d9d52ee4d510e6fbc260587b4a5e154fb7fff578562caf414db1a13518ed9b1d8a41be1751163bd57fd76af478ce27fdedfb563733b97e6cdf845c2430066c4c3f8bddea303b131b8bd9ea6ff96ca293a512bff3e3677bfe2979aecccd54d8ddbe5b7130f5108cc5e2f8b61326d7febfbd688f6e27d2bc83dab6fb7e03953a93138956c2bde06f0abe6e3927b13dd89f92d79ff61393c428aef24bef3de61ff854dd5e1526d586fbf4f897546ae17bcd)
    (pk 8 31 0x4fde1a2b3675cd0f3f0d9b8f0ebb6357399ae8c02e2e5234f73a9acb6c64f93f9ae76317addc4021e0dbb836b931bbdd4e8c9f6fc6ae27b0f728509c1a7b4d82b9cb93b8bc027bb1d483bf52762f7142c1107d68e34341eff8cc02c6560399c3ae4e677abdee27b8d6573199fa8055ab7335ec54b64c26f1b3bab3b2fe541edf96dce35f90dec69b06ef82b844d9af4e6571c85adc75bf19622d5370edb1ca111a7be7f57bf74bf847bf1c0d07cf895dc1528c6d1e212e485ba83de41b9f1b83694155c7fddcbc8fb70c21e0fe97a89c746eaa85f59bfe7b27673f1787f8779a068dc7d3b6f21db356e378a6b7de079587461f26ec61feed2ba09056f03d8caf3eff8665bc9c9dd8effdc14b9568a4f75f))
    (br 73
    (br 226
    (pk 6 16 0x167f74b8433e57413686894cc0a8e0a99f780eca63cd146cc58bc640aad598abc95fc52233955e3c59faad0d02a2cb6f252822f668f8946aed36bcc669f5977)
    (pk 9 26 0x3560a4d8cb6013384c151e293f7c609f76756868e6fa81a56f306c533f726117ac7abf049b8f2dead2bb3b00abe27dd5202d669122c6c2df7cc56478c99d5f82c73a82a3427323d4fa8ac67c62663f367646f6819fdc286cbcea5b13bbc3254cc192a0761068a63f906669101d07045309f1ff81ee20d5491a83196a8fa1fcd5ee66b962b7e99d5f48bcb8acde66d5495e1419618fa20551579981a82f73347f20dc43fff02bfe8d0997cba4588f4fc1aaf25c6faab4569b2b4cc4ffccfff94885609165e2167b293eef7fd2ed54102abd1a530c9159db3f911358ef647c9117d39aa0751966be0cb3fe8e3c5af48bd557a45ff1f23c1fd0b5933f5c575991a052f56b543fc1ffbe9b00928d7d393de48d139ca138fc1b88dc2163e27148ddff2a56ba3029f4159b19eb5dc4dfeea35b814bc72cd8942879cbcd01d9eca1539e6c0f32e686cda8526d9e86669f63fa86a073363d9f5520c64ac4d953d43c73b7d2ed493d2e9f56a6c34eb9a07a3906eff319a45d501b9e3fcb306837d55aca755540448c587f7fcbe89fb9453c3fc512781c9dc7f52d5eb0169154847d55c43cee2a4a3243e1fe7ee1a360d979cf5a19f3837f))
    (br 64
    (br 126
    (pk 5 18 0x8b3cca47e527677248048d738db1acc03e7934899e424336adc3b)
    (br 111
    (pk 5 17 0x5654f632a2cecb97291f5aa925249dc02350ed6643)
    (br 226
    (pk 6 23 0x10486c91a9b33b195c924c3ebd5784413071b07e4406804ac583e6475cde506db44b8daed5e43799b4d4cd293abb81aca3a8fa5)
    (br 208
    (pk 8 25 0x1d4ae7abf36da856f22ab302bd5873d058d6d4f2caa3639c6c9cce7b3cd206ea9f9367bbf72b8592afd499b9f772ad1a8a45b087c64929259e25af63334acee46b7ca423cae6771e2c679bea27ad532dce45e691a2b07d699fc8fc2cd7acaf4a776f8eb683e2edb63d9f2226faa195276d8c8d0e6915549fb9c0ee57ee4f47f515bc89d7607eac8fef6a93f555cb36af048feeefcf9b4a7ee9be383a2b7925532b9e3ca433e8a2eb48d27efdd8d76af03b9c94530614c10a3369e075a373873b31254611fded5bacda1869063a1b2b93f28dc504e7cd1b63fcc2b72aaa0d1d58d9b01)
    (pk 8 22 0x2cc75d45b48f5152b55daac2b31b248633abf53fcdabc2ab3611b20caf3c06a7948cc1cca3c44faf0faab1a86c1b0720bdc84336793e568ae799e490dfdd5598d279030fecf76a8aaacc69924fab86627ead78d4f2361d7b8070d768d6444d8368b0b8866870499853f245055f2e866d506b685e87f510a064d933d8a8040f3713d5b645220e22015e958c24c95442577e81f36ad26cc985ed6a77a5c9b4fdbf09d9228f726c4ceb6882561d97dc7594f93b289357b0cba15309bb1b28f7146ce32b9860ceb363dcf8ca9c7916577ee8279af22c9bc31e2d948078b32d98415ba207f309a6c21eaafdfcd)))))
    (pk 8 28 0x1fa5d8294bd516e227f4429e9d4474ef233fe869d5449536fdad0a93e091679a93249b6d32a3c0dddb7d36e202cac0a62f18c92bfe533dd9f74da5f7382e8df5676156a2e22385368779a1abff1b28d048e459ab19b5c4f6b71f4927ec7d5473949679aa26d4ec3a75bbfe14c5b8c88140a7d43015dc3e6536bab188d1b2f0a904346b7ac1ba26b91c9d9dc8b51abdb50a52a0cda02d5a07d28ebcb7eb2afa858c32cd722dec8b2a1cc0da2771effeaf0a052bf1995363e87f4115bfe9e41cd0a95a9d86c56aa9b48ee31e25517138c796a87fb83ab3fd35dcb02c889fd111a5e2b71192832e8eb06ad26c7c1f0a0feb907fd79bf8b0567d0f1b4c21beb1e715987f7fca964ea4ab2cec62a1f13bc9e9eecad2b0dcf))))))
    (br 129
    (br 122
    (pk 8 29 0xfd4793c4cbf0cb4d63b967ae8b88d5eae71eb4f2688a9ac730c78a35b16f3718e2f9cb66bb1b4da5d6323c1b25e1c6e5bdbebb5fee5a8a3d3deb5f89e8f59aedec4fbd27d1e91556aa8a5cebb6376a6d3b18e4f02ebc3ab1d22df223463d66a95eb891ca9762775ec6674780b588393ee2b247d7a6cf6b1598a56591e8e4209ebb4f8bfdf3de14d8c91d8d0ee24ee3ff740bcc6d5086c9b50b0e3cf30ddda5dd47afe6279f10b4f8cbcaed1c336658a6cb7bc8e89d7a471509f573bd79fc8f1cc79d15f85f86f8f0d9864e97673a3548738884a4d8db54f7e62af58370eeaaf5e97e0e3d92bcb557a3cf28d8a93b0ec89be7b810a4d19e7b55f42ecbff)
    (br 102
    (pk 9 25 0x744e3361b7cfd975069714cc91c6786cfaaa438da445206958d7237997e11a79d1bd067bbf45ccfa84337e83a0413e9438e5e4873a88cd9079d8f5f8f76973ec8ec3298e993cc64acfd1b0e8369b9f1386f4ddd8337afe9cd75308ca9dabf4bff2b4f64713c26f62bdf4ba7c6436c709c71c344e265ff561a0cf723b3b6fbd3a5c5623372c86e7ed341fd403d106fac184d449c0df5568adbe233a27722338d59d83ca6196ffa454d50bedafc50ef8df0c179b23836641b27a8bcb0c9ddd86b3e59137449804daf7844fba9ffc3b26d4b8c22766ec1e134a29fc742e5961a5de5d4cabfbf71d803be0ede6659b2fe0ece94de41e7b37056cba8adfa3a170ecf6320ee6c63ef86856527fcff9ff1dd1369291e37137c7ddfc6e8769791c9ecf35326c30785d2e3a233f717c56613b8ebabfe235f856947563ac98d67f4ca2b128953b2feeccfff88c4327736f23633af)
    (br 94
    (br 116
    (pk 8 21 0x41a5dce9f0fe7249f41e13513fd73d7fdcb2cec6e584de90dab5b51d6088ac2faac6c3cfe6b83f8dd7b11289be138761cf4e75b3f83653a4d7d537d865aae4d5a130ef51128b38bd83e5aeffe13937025dcf8a4d2666d7b3cba9d72355a271d41aca448326df4ba7c48c1e32aad2871b0727c87ea47392639ecc95a9b15a9a830fea135c4c8ec617618cdfa54276115309b9669e06b074754c2f6c349)
    (pk 9 26 0x436d4f661f993b33f8d97e214892221791729d9c788af55a4d36dd6570b9fa83259112f238c97bd31e19abbe4f93ba967088d9451614f13ccc2ebb3087bd93e5370acb0e84e3922699ffd771dc2e748d7cb0bf5d576371967d64f60e7513d22a2a1267b5f93e48a53d7e39afe75e016d226c69b6fa9a3535c36550200b20c6f540e433387a7d526397aee35666a83d1355b417e59e61be9d721b3fa0b7ad86b930ef4bf39e04a27948c0af5e9c4e4ec465ca2267639b27eecf309fd7a6b89d29a472540b96b664f555766d40dec40bf44ef1b2af42e4a9b2197fd4d21cc7bae5ab61a22815081c6f0ee765713a5dcb2fc4b76bd1577176eba4cffc619f246ed1c6569595d89d9d07ba8cbe4059063620d941e7ee3a2f306ceba4c7e7fe41bfe9281568f66926bf15f7feae1668e14dbccdc5f994a8c86a33e17fd29769f50a3855dc7f))
    (pk 9 31 0x67a2518b22b454d238736f9ae7a75abae915ffbb927eed56f89c64d7a91d613c384f26bb7ad86df3da49e9eaa291d645e9ce3d14387326d3cf4fcbd26ba227ebce87554d288eb671fbcd937a4c306799a60c993f869d92eced07667fef451598eb71ff714950753fa4c8bde59e68b175550edce61c442e8727cc926ec6c6fb2acaecf6562d42e4ba8585eb196d45492366a30eede6471d62a356d31a89066d71a5189d9aaecce2a4c2a8cb1c6b8ea37853e799aa2172d76375e913d888b0c86277395c549b4ffcd54fbaa53fe8e775f8f632177ad846afd24805d7a5cf359a1c5492292fc6584da02c6a4776ea84d296eb4a24a2aff9184f591b2cf99aeafa7748af4f7c49b1548b0d7648cb8366a0dfe836caa17ac9b9f27657190b3afb36f351276671527ffc4f7b21924db0217ff55d8dc65c55ed52bc9dcf8cb0e02e1bd45bd250e8889dcef357b55c50c4eec96c6c5fb1d5a23250713cd534cb8ea1cae4761a0d76672c9b89c997bd5ce28cfbb45c67a125d2467f58a8a4972b2d8ceda32510733))))
    (br 119
    (br 100
    (br 158
    (pk 7 18 0xac7e7b9565dfc74fb75131fe31d1f2f8559f7f9ff0ed8ddfe8a3899a27f2b1155471234f08db4cd75130be210ecda63911cef182e47935113d9c6a1f7fcedab5fae25355572d9e45d699c0e2f10f523ccf3759bfed52312b1b0db4444438c967fb4d50729e6e75671372ddeff86f44cd1a88528d5e2da7d85fc6511309c791866e34f6ac1df166ce82cf7b)
    (br 165
    (pk 8 20 0xe3553ae7b132d81e2cbb30a378b39cd54fcf1ee0b117d5ce7b639aa422f0af79aa7597c6f618a8d82bc48b176709e46cd8f0aa3c4e1b0de0f5159db0d05ad965b3b6affa446e7b4a28d65c67c3529863f542d4d3a93b7cffcfb3506dfb3b618dc1e7b3259255fe5b6a92c93384ab7d46d3e139aa46dab0cc9db522f52e699af7041d828845eed2d9d4ea1e172da5076641947af7aaffbe1bfbc9e54939b46e3df913bb)
    (pk 9 29 0x3dab4f77967c89a7f1b2017ae216fc46fd0e67959835081db54889f6584fbdffbd03d9cbf916b3351cb8bf70bb7e1cc82a16d59cebde51ff84c8d05a5f039508cea41750da7b6ee4a61e211c84f8a789f42076fddfaa5db57ce4442a677927860573b7d44862307b0d9da51e77d06ef14b9c46a10ba0b3d76f6a684d9a6d35c6a17f261939b761ab6f17d5688fa8736766333bbcb74d2b4b6e53dc4c1ebf9d0cf4ddf87bcd0cf7fea752615c303fbc2a399b41baa86e82463d976ce32caa89976361567445862308c5b1b13838c61e321b20de545b3d9a836399e43c67df97fe716f197a562337e9b065da9a0117d3388c2a1bdea9a6713114c646511315976367dd36ff642dc1a131ffc9c16e9bd59e355089c5d39b7b3dfb9eea1ea26b64957fceb5ada8ad2273919b52c78cd19c6cea6e7bb7ec36fa0c1e75ad8f08c6aa69283b011b93b3b039b4560ae2d53209ff8d0486eacecce210da7835267b192186dff3b48dd463f98f13d17aa079f)))
    (br 163
    (pk 8 24 0x231962f195a271e016fd62630aa1ed318b866d12889cdd97bc66e35bc328abce0b86eaf95df0e85e0c1b31c789288d927637c10344627e4412a1bf68f8744600d119e0d05295f31b383de5073e1078add5e5bd1e1bf9b217114f3ce5191c6f509287eecee506e75db1ad8c8b78ca794f45a5d21b3c1b443e3b76bc4eda9369df7633eec2e5616eec3fa7d5ec6a280b5fe4f057eef5b8e691e24931187f1580b17b8c17b)
    (br 190
    (br 152
    (pk 6 28 0xdf8dc7d1cafe3796f7907b56a13f7577c5ba2469459d04c71584dc536a39a8184fec0f2f11e0b365bc5683ce23719073e4182918877601)
    (pk 9 28 0x3edc446071f41005dee8ff7679de112a21ef9de024d8797b5aaf3373f897feaf9ee8316ccead10acb72b7c4a86cf0ff260ef183b2d93b2905f778501dde471eb32cd9e5a95be4cd6714e6c14bba92c789075f1ee270df766e234711dbfaa3f72a2e5ffbb07ab4f719cc757af5ff3dd8badf8eb832ec9c5985df26ccecf3a3234f75689aec849baa8ce4585290d0981eefb24227a39ed83bbb0ab3d52bfab41b4dadf4047c97fbd54ac7ece2141b1ff366fa16830553ff7f671f6a68054c75d0b3a303d772fa0dff4a06bcbfee201270aefc3de6d6c1507218d4af2954ab4462603e782928177dc507547fa8ce3deec5dbde45444706939ebd8a220682ba326c3c03b38443e03e6f541f07aaa8b6ac103fabc44a6ad9da8b8f2ffe2ee6c1fe55f9f0463a8b0df9d3ec6a6a0cd847d5b51df9ead6311a7c9837ca5bc79fabead10adf060369455ce3ae21f4fb1f347ff3d9a66a7ceb1a9a01ed06ce5bf9d73c45d710fbf75ea7d8daa0d10948531def6341b3dfa77d34e71f1199fd49b26cabb58e09d1853ff8f65))
    (br 73
    (br 157
    (pk 6 20 0xb2638b51b10c780b21acc116fa0c8d79631e4de6c4f31c651b0164357d36469cbe403c79c8bd6647a6f3efe6f836ad670d0342f512a6c73de678358d7a5b1979e59fa820aedd5)
    (pk 9 25 0xcf3e9b57c7279f91552b13d7271c5ed06270f13ced2357c6a0f0e48b64414ff545982057b54b34432e93eb3e479df2346ed511a0dee6aa2c5e97436ef59885ebb287bdf0d0dd8dde974350f1efe422fae9f6f95f3208caf9bc7b1ab59c9f5e868cf37d49f13c36e232e5a6d5f388522d1bd4f64df38640ffd59dda7b47a3807e28367632a30982a6c348f107d59c46912389b55527b676ed4dfe9d55a33c1aa5de2f36b94fdc6c56679191e1eced3e0d4db2abc37fbbbc56230ab1f402dabed5500ee51b2dd06f4e866b91c6a2b11b3f89e2ae3cfdc4feb167eecd912aa4df59744ec0e1b3243247459782f47135fe1b75556cc67651060e07f11a92a239e0389d36ced3e51b1aa5ab33f7c36889e4fa526cc767f5e93fdab20e69ccbddf284c84ebd6769f23c45553341e3e0dfc2a4d93b191e46370a44253235be7b98d9fb48f10b29d56c673296c5e23130529f7842fabd1a840edd6fd6ad22bd1b842027b6fb3b324da22324fb3995be7bb3fbf51c9f5916f378863c7835658ebe3b))
    (br 64
    (pk 9 29 0x683ec99ced2dab45ef6656a98cc8b79a6ab199e6c3e3ddcac651a6c67ad0ca9a67f5c322dcd899d2b5ca5366d68ce8d7237f375257a6cce8b4e6194706536451f2341b09cdd948f4d86f9ad5149379e66d487f53ecaa09d71780b23442b757d340f1147c4e3741aff32acb54d59f0e6913978cdaef159ec872e809a5578de68547c8d19d3c7972b346bd53eaf8764474e4f93368acf6659b0d49505a8adaabed5a8a7cf6915b9b4745e64ebda490684735e7dc4921fc566c1e471ab8afb89cce0da51d72645c194d4919fc8faaff515ac9ecbd6d0bccfebb1b54fe8356a84566d1d0719dc5941ab8abe9eef3ee447d1586dce33ab536fb6a89d94e20e0da5a24fa6d064b5f9e15e4d3ccab2c261a010ec4a8b008762f1b1928d6f8ccf1d098360c02e734bae2af81b44cf0f33ebd05658aadca3431d5dad5933bd6f535e42674e7835d81b3e7eef601244327f71d837550546e6f6fdde9157d45ab1d13bcaec1740d96bd47633bd977ce06d2cfcd90641dd8778c3f72a4f9b13adca30ed556300991764cac5ed69ed552906c292a0755734a28373e4a7b00995dedb1f7f)
    (pk 8 23 0xb26331a3cc99fa89d4573acb2902fe8e9df6da80b489b486cddf244864c3ea9a6713b7c54b59b1cb32672322ccec2f103674e2345ba9957fd122c5969e8b1ac7c10476656511a9251f552ccbc4a0d8a8b50a1bccbcabea23dc6493d9fa8654754bb7dbd854f765048f45e68a33fe95eb0cb14b8eb348a849daf5059a7b2f1abd5049205af22f3789be9b65fdc0a0514af49d8c864531e3242ad67d4b3b2c605d5554265e137b28b2f68974a31e6a7b93c19138660e8d7c671ef06ffdd88356f56768f3d9944f42418c84e836548f13d384ef4e4f6ff7aacb54ed364a447cc6324a25656a89e9a31c1b57c82771e0d0525ea0f21675d2259ff95cf))))))
    chunk_4)))
  exact ⟨chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5⟩

private theorem chunk_0 : ClosedState (140 - 7) 279 (0x60001102000010000000000000000000000000, 0x10000002413494046080410000000000000000000000000000) := chunks0.1
private theorem chunk_1 : ClosedState (140 - 7) 279 (0x60001102000000010000000000000000000000, 0x2413494046080410010400000000000000000000000) := chunks0.2.1
private theorem chunk_2 : ClosedState (140 - 7) 279 (0x60001102000000000000000000000000000000, 0x2413494046080410010000000000000000000000000) := chunks0.2.2.1
private theorem chunk_3 : ClosedState (140 - 7) 279 (0x60001102000000000000000000000000000000, 0x2413494046080410000000000000000000000000000) := chunks0.2.2.2.1
private theorem chunk_4 : ClosedState (140 - 7) 279 (0x10040001102000000000000000000000000000000, 0x5014b4046280c10000000000000000000000000000) := chunks0.2.2.2.2.1
private theorem chunk_5 : ClosedState (140 - 7) 279 (0x10040001102000000000000000000000000000000, 0x4014b4046080410000000000000000000000000000) := chunks0.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks1 :
    (ClosedState (140 - 7) 279 (0x2040001102000000000000000000000000000000, 0x1000004004114b4046080510000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x2040001102000000000000000000000000000000, 0x4114b4046080410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x2000040001102000010000000000000000000000000, 0x4134b4046080410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x2000040001102000000000000000000000000000000, 0x4134b4046080410010000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40001102000000000000000000000000000000, 0x4014b4046080410000000000000000000000000000)) := by
  have chunk_6 : ClosedState (140 - 7) 279 (0x2040001102000000000000000000000000000000, 0x1000004004114b4046080510000000000000000000000000000) :=
    (br 100
    (br 158
    (pk 8 29 0xfd35c8b5cf3d6b5792c4fe592a044eb76e848561f71e8724ef8d5debfcee8b258ea0d8d0212ed675ba5dbf821b76f0b836ad5ac0e533f77e3bd41f4aaaacda1b2b55d371384baee325f2ba148dd49b58e2797f92eba1b8236d53730b82aaba174222fdca6292e443d5c695d7f1b8e85fb4763f7aed17ed060eb12c727f4a61fca8977a175cfed5e354186f34cf66a7e13e0cac3bba25354672b8256f5419ab159b857daa90ec4e15dcceb5d63dfc233)
    (br 123
    (pk 8 30 0x383eefba784e2b038931eba8f10955f38208f05a485bcda4db28c956dab1b235dbeba0a008ddd414928123442edfaaa903637ea3f06f0d5fba138e619bf86e74dddf2a40f9e0ce6ef3415b0f91abf8eb0d117df906e5760a18859e0a4a2b3d61b15885b56782ee88abf80fbe3b766187e3eebac310abd52bfb3c3f4fc604e76ecb7afe75c0237b4837d43f0eef9b4155aaeaddaa6bd9096ec5cd557964ccd615d5d769eefb4685c4529812aeddf53ad48ea95e77c3f410095dd53749cdfd23a0d676c8df2dadeedba3f73)
    (br 129
    (pk 5 19 0xb2ae8b3fc2b9439cabd76dfa5d7dd0e4b092357fdcd7af596774ea943f8cc1fd1dcb)
    (br 161
    (pk 6 15 0x1778c5f5f61b15678561c666bc79bfba13984decf199ee8b03b75eb67184c75d8f41ad6336ebaea8df61e30fe3741219d1accdb5adbbe8cbbede5b)
    (br 180
    (pk 5 13 0x1845f5cb4b91dba0a2a1bb99d6ed86322ed1a6ee1876eb5d)
    (br 165
    (pk 8 29 0x211fadad6d22a1d9bf76b76fdab10b7d83fbec1fff4df89cdb3394d7f4fc26abec3fed44fcf336ec3ae948ead67b7c9f52490de2280892c6c1b01bf9529eed16f3cd706f54cd32333577cfdad2a02fbf7632d55b85ea6fc6a89d731503f5cddd0055a82d4535442f7eceda44e7b9d5b63df7583fbd6aec337506046e7d88ac35d38a990deb56fecde72adf42c93b24cab62e9db0443fdc6b4ad6ced455686f86ce022a1c1612ccd4926bbd624ab83f2a638454113e682866056fb44ad56eb6fc6eba7515da41325c95cf7676d23b22237798c838cfb995306ea4ea0a2a2dc10ed52b589f7c5361eac41dd35c3255ab2981d1e6616de455062db394d9db566dc1ede6f8b6f2412a5336c660a3fb99be06cdd3f3b6a95545e97dab6e8b7d4cf775d)
    (pk 8 29 0x66cff5610fec6d7f0aadbef540df53730f78d1b0da4bb9730f90aefc1f9390524273a618133b0fecfc4a6675af30eac2b0e33e7985ab1d6fdcd6e33bc2ef1b8eb4b0d2e7515dd8b7becd37c859e91aa9ab0a995798e97d5ac36a83fefc41324ea91d69778aeddef8ae39f9843d6f5548286efe199339dd8384ad5691533a046eaf6f8d58266bbba720b62fe3776490fc03d5ab03ab4e4241f9582b7ec317)))))))
    (br 184
    (br 88
    (pk 8 29 0x19c664aed5b8ab35eb77924d58f20f969055ceba2fe250e2747dd973af1dadd69b2deaa8db4bdcde5bf254da5d05dccceaf796eb7e8c8442ad758d0609bb6926cc6dfc07f5d82bb5fc9cc6338677aff9a46ee897417ae877e8c81de6ba576ed86df2182867eddc1bd75aa6da047506df25904a9d186dde332341566adb2354ad36ddcf2bc4bb2cd6a9ac77eea0b2358ba3ab233258285df63b9ad5a15efb346586a29084bbb6bbba3ac2cee12e5050b92d9ebb2f)
    (br 94
    (pk 8 27 0x729145d86f33d46fc6e4a4b0b9ceabca8a1c88bf7362730d684fbe0fdbe41a5c4557c2abdf622b6cce6ee9ea5fe8a3ab6d7f3e8ce9b1d83f4dbbd2e070fe81616763782c56902ad8b03b757357f52b47e6da5f7e02ab7aa6c9cbf81f8d9283f1fc7dea1dabea28b8b995efea2dd9d4399b39f9ee3707f1fbec4536c4e75176fd2edff204ee998f857bb338660d456fc9bef696f89d85a9864bd9b6e92c7233634b937def2bb0b9d2358640c66af63b20fc4fb2567db485764dfead507e3e752babc158c6e3ad2279b37db640e19aab35a0d997730aec1ffbdbf694bb18eacb7cb9d683e662bfbc77b24a56070551eadb99dc725cd4c45d56d)
    (br 83
    (pk 6 25 0x5743f4b93fde4eedfa226b8521b352be850cb249070c63f1c39aff5cc0e3e7aeea0740924157a71d5d1b6455cddce3bd74b09d1a531d61ee80ff58b61a1c969e1db205b71aceb5f)
    (br 123
    (pk 7 19 0x323316a2d4ae2fa095dd501d76495923a856e83d4d52ba66da2491a3a975ddcc4a2705f06fa91baa32c35dadcbb0759cfb83b5cc84536a88466ea1774b24a6b20c44bfc1c4232b3ba0da8c8ead5b9ae4a2d427fb9b8e358d511178fe0de554764927339fb3b0febd108adda0bba75fb17acd118b)
    (pk 9 28 0x22233a6ce48a7de1fb3b3957cdb1b857bbf277efc535d939ee3ad2c65d9bf2297f2162299d765371c6fd40a673ad2c66488c19ab2e6175b726c5e83bf2cecf3dc8dce424c1408eb7795fb6ba2d428ca0d76415316a22958f3055fcfb92e337f1ddd374e533c1c304fedd045cec7594d7a375fc75864abb0aa72661efba5321fbd8d0667676e62de224b30c78d5cb19a0929114909ff649cfb87f10b2f70f68529b76ee86f5a814c26f2be85f787237adc6df574eef257699cae27050ab7630fa30cc54d561ea6f07bea8fcdb59bec3ff69d4070fe6b89fdc7f2676c2d51b8aa7e86f03f78440fe67a4dd37a51a9ae1fdc712ee9d36ede05ed06fc81c0de3f4df54359bed6a1bbb935de70c36ca49411416c2df9f7866fc7f13b940ecec6e6447c12582845cd778cdaa612a071d80ab844e4ecce3ac0e1b30c5f561c44611dae9dba496767bddd7413f807c222927a9848454c216b44abb2ec762e5fc821fe10cca9de1437ba9d641ed0ec57bb106fe0a2a6a5746efb6fdcb058c20a2b5d7dbabb5ca21b4624b08e5aa8b691a86d057f2bbca4ec42858b5ad2dc75c459b731f30866cec63a8361aecd66eb7e4443bc24b050ee35bd9)))))
    (br 170
    (pk 0 0 0x0)
    (br 104
    (pk 0 0 0x0)
    (br 94
    (br 202
    (pk 6 24 0x5cee7def5ab5956b4199cb7a2c558445b0b2c0fd90f644aeed5df5fc4e6faff8cbfdd8cc643f)
    (br 98
    (pk 3 2 0x770ff58b)
    (br 158
    (pk 7 26 0x1de9b2b5bfbe3a532357adf89dda971849667eadb61a1e2caf3595cdaef039285d8caf1ba0b6967f318752dfb5f22e3deb22ca8d65cd2b55bf1383fb386c57ee784358bcd84580bb2074161f06bc6da9b4555cde69b1b43a8aaf9de2e0be1a5d12ad6a45a5e6a7ecea1f79235a5de9703b183ec6979b1254827eed633)
    (pk 9 29 0x6f9dc3f8b36abd6b25190baec3b29fd871c2a27f1deb0adfc7d8da4b9df0ab68bdaf7707c7f0efbe6d4a239afecfb12b5b966dbf039646c660e43edfb1a1da58587e093247b389e42611705d23fd94cad76c8fbb2cd9fdab40d5a2aadf4ce22a3c1f0d91e726719c6d8fc7e83298dedfa5ccf1eafc59fbc161ad78960e67f1ffec2e45cdc8f790389e550ee359fceda0bbb06a37caa854c1f3267fb7ac3fb7e8e0e4aa5d0b21c4f63a0cd73b36278c8379d5cd05a5c450fc9db8d56853f23787e82c7e6c93fa7e07f85db3ef6a56d90ceff291a1b63f33b7ed23ccd87edf172ec763255466beda8ccc35e356afcd89e278c7c23337164be3b3390c4f154c2949b4ec674b26ddb07776da8258c7598e1b0718eadaf19c7dfc1b0bfb3b7e6f298f972b981d5e278fe331d7171c83e1ff79aa534723f6a0f85eec1fbb682c976beb247efd482edf4ba6d87e2e7375ad5197726ca914e11987f3b6da89f5a4ec4f2123bd66bea1f7d49e0658e4b2a794e8cf75cfec73164691e0e3607fec8f5ab59b55e334db7c9c212bc7336fd7ac540e811999c65aa8ff3))))
    (pk 5 20 0x1fbfbcdb5646a065769178ad9b731384b7e1accb8c3f038ccced5))))))
  have chunk_7 : ClosedState (140 - 7) 279 (0x2040001102000000000000000000000000000000, 0x4114b4046080410000000000000000000000000000) :=
    (br 116
    (pk 8 31 0x54d547b1ad60fd289c9db7e1d91637e2c3aeb7547cee5c8e4daa5b1a7a5ddebb0aa54a4876b581c5bc5c56a3f08960fe7ef5f12c1c07c2642bdec636f19d521d859d2e54ddfd89675d24d5df9b1161b0fefdd7f92d5f635d81c3b06f8b33a5f1c8d7ee4a6e5ab5760d83b1cd8cfec9b490ccbf28eb853f70fe9746bef98d194bd586037361db0dbeadc24b6501d1eda6f8e56b779b4cabb03876c7640cf5bd43b5d9b58c2e53fb4d9d52442c33293b25ad66b1fbbe79b9b185cc3bf3ec9c665ceecfb9b0fcaf3d5d)
    (br 178
    (br 158
    (pk 8 27 0x2bc555d415ef525adc94ae9776f20e30e95813d55d6acb9798ad032b8bd8fb4f327dd396c4edfb6a9ab049aa9e4a08c120bb4e93b05d05f89ea9641324bf97f3926bb0deb555fbc1016088d916edb37db12f3ce515c378fb56bd5adaa574dfaa0c673a1bd5f860bbfa3ae79af08cfe58955dbfabf92de6d2b5489d6be03f9e55e6754596a257a374cb7dadd662f25b57c85b8909c7d2ebfc19b17ec236917f6af79f8d6c2b125412989c6e75aab5ef8ef378d6e389cfdafbcd2e917917047b391c9d8adcab12595dd33)
    (br 161
    (pk 8 21 0xfb3a79c17db0fe5d8b704aee182e3aedbe173057e35d6a7ed563c8f359fb9f8cfd2f137d4cb2d5e61fdeb438bc37052c2deef1f2c35875ccefd2e5761dbb5f70f1e1fccc33b33758506ef6971c6bd50ced2e387d3adf445f6d5c66b8f38f3cda19f74cd6643771dc5b3a1fec25c92d66f317b96b7371859ca646ad6ef43b487f578dd6e0de3ace3badadd84bfdd72c13766ab0d891eb959f5)
    (br 174
    (pk 0 0 0x0)
    (br 176
    (br 165
    (pk 9 29 0x67791a34f6c85b56ef258f5feb54b92381c3d6546e09df7a0fd055d4b6acc24b67b548ed5f95b9aebf068efe793cdfd6c25d51a87f790977f826bb39bac36b186099d6e61fd79fad60a3b19d7633ff2c724ecbfc2d58ab8efd078194dcaad58ad6fb1aa6c546782c3f97271c85f91cb56b708891e41fc112b5bec431d95cfb357cafe5ccf16fbebe61154babdb52192fed8af89754f384bdbb12b5039d55b0bf588bd377f82b757ceb0dd27f8904a9c11d6f3f5b82ac5e5ab192cf2b9aefb6089380ec497e27f93ce7f7789f0b5427671ab5fb3d7f4bb0b6d5362735daa45850771cefaf8e4951d7660fed504e256b0554a571c6dea9cf039aeafacccc17e949ffaba40d737b0b39b52793a3e08bc5f8533fad5f6c5ad9833afc3f53e58bf76ab8ce4ae3fe827fb58ad6099b6ade7e575c89424c3bad59c94587fcf14c4e2a34651b8e09c4ac56b1a36acbf82c451c8241c8275accafaa1c9057f2e71dcb3f4ccb925d213b8e4ab7610881ff4d7cc815765177c9e7e4b2a33ea83f08b569717)
    (pk 9 32 0x167e92d6b791b9bc61151ba1c94dee3bb913a5c86b7308ce4fbbed81f995b81c67c2769db1c9df94cdfad85d52bf791d8227eeabe3c190fe3daaf5b6a335a88217e6a19ff61c64a85f6c666f016b72d5161cc94378735db4b9cc6602dfb83992097fe457f5b8eee4440e4b11e0d7cb11533a5deb03b0b74bcb13b81d5f61578512488811821bf82657e33ddac4aeaf8f23e1c1203ad997935d6e8724a6e0abd1616d7f1e21c92154d7124aaf9742fd0ff7177ba6487379fb8eee5ac4f5fa58bc8f0afb60456eafacb7ac14965c91ac5d27ad4121df540e2a0abfd65b9774b5d891a0888e962fd3c9d99b4d7476e104741121feeb0ad81cc264bed91eb517828d199fbc14cbbc26f6fc2e970feaf69fd13ceee50feaf2e5766647bf7c9aa8e6a857acfdafe7841258903995dbbc3629e799d879630bd75e87f57bd60af39e6b01542ee21fac6b1561b3))
    (br 181
    (pk 1 0 0x6b)
    (br 129
    (pk 5 15 0x2f9dd7aa1dd71dfb9ae437d87f04853359abdeb)
    (pk 9 31 0x259aa661145bc864761f63b0ff43bf506819721f85f1227e38f0831eaa9c971c3f5ac3fadd161f33fb86d25a1c8e2512e3ccc1038d5eb72d843733990c9411308ec83dcaa482b90cfe867ab1bbbcaedd35c7c399841233fb1b85f2595dbf54bd6dd0d9503fe1f2bf0727dc783bc2241f4f192e35ca8b393362582aa22198edc6aa5da5732091b23f0d88077ba1b6d4587fea84f82edfb7712fba5e14d46fd2e5048e2a23dfef332ac66973ec859ee33f227278bc2ba9bc9ba3b20b2ac76f0b50a3cdd973c9986f5c8a64a97275f98f577607666d51795ffac21433a0c4ee38364f1aa2c39b8faa13d7dca64ae4bf783b0ac20ed87c9ba5e7584f1997e2af727f88a07e09399dbf72aa439b7435c4a1cceed0e627d5bd60fe130f786f771bf325e6fcdde4ae2585c301b7a78dab71e0fa5a0d2eb2d7e4312ec55517e43f372896a9df83fde04a5c58327eddc128fbb8210b0460b56ef1bb94aedfb0fcb8e5d89e3e9735c110fe4a81aaa4979add5eb1728aae18f57c33bf23d5dc70bffa298bfd5729721b61bc8bfdfa5cd527a3dbff33b91eae17f74826ee1ac55f35c3b0e68b71d84bc14a4027c2b2dcad589bb0550bbdbf6ab8e3b17b0cc2bfb3)))))))
    (br 200
    (br 158
    (pk 0 0 0x0)
    (br 58
    (pk 2 2 0xb70acd)
    (br 174
    (pk 5 13 0x10b356cf35d2d49e57c2abc5fee6c63a5cdd973dd13b56329b)
    (br 184
    (br 163
    (pk 6 22 0x537419c15336dbf79fee905aef5ac8d7c2fc905ae8db85b34576107e0f90ace890490824d661b3138670617)
    (br 183
    (pk 6 19 0x2ecdb69b235f9b09eb8ede5bf1982ab41df523409bb77055039906eef418f5555e1fdc6b945635a0ceebb9b3cecd9a17)
    (pk 9 32 0x7c36d6e4a66f5d0e2972ad7432ee574efeb19dbf798847587f543b895bce5832ba676761fc206448dd32c5f5d728ad36fb026ba1fcdfc15a9d7d62aaf04b954aecefbcef338df08ef5772abcf7768443306a67d9ba6dbeccdc6bb5847e3b4a61f89d23b9799ae8782336fc3b691b94cef641ee241161ae876d3e453270bb189b4be34a175a479b9ddfa2b4cf291f67a83fe4f38cdd7799b3b799de3f39545efe2feef26c23ab9b6d22b3dc4fc775d2bb2f93637bfbd6ed72ee9baed6d0a68ead217d96ec2872b928ab4c78a7e6248f013b91ef3b26ee3b986741b3b7696f179d4a73697d05b9405b9884924b5bb3f8bceeae25d1467f2152281c662b0aec8a67a357ae857ec2296a577d18acc8902f7f271737972bd77f13bccae2b575f6b30f765cc4a8b5b93fa80b7f5bbbc562f7dabb765337fe6b2333babecc4a01695fd65bf19f0b1a0c2e32b375579ac334211ddcd36bb1242c68741b959d9ee37b9ee9d717464937555155f20cc9d5fbaa73f2e7a4320275b317a39d7c865e46ed56300b49cfd36832707ae17addb558ddc6b5687ec2b28d)))
    (pk 0 0 0x0)))))
    chunk_6)))
  have chunk_8 : ClosedState (140 - 7) 279 (0x2000040001102000010000000000000000000000000, 0x4134b4046080410000000000000000000000000000) :=
    (br 184
    (br 155
    (pk 7 17 0xea191d8842bb8deaebc817095e778f15da5426eb325629ba9c8d2a79a5ff3b3c99d95c33a5e5dd9a8d2c9859dfc92abad24c49ffa86ea5ea02f5c23e63cd50b8a8acec17535911a10934be77f20edec1f66990f0efe46a26fb97)
    (br 152
    (pk 8 29 0x4683c9e9962556694c6f2de4689c4b85a5ffb11b657f1f423df0c90be4b5779c22a6fa97fb4592b96ff81d849eaa92d37dcd091b4266581fc69db23d5e537903e9319191e23b3ca138b861b3f2ad6d2078109de5648427f1b9e03c7614213ec9d9eb5a2d9d90b0b8fa1bd5c1eef5fc7cc21f3b65bdce47575ded2b36603b9da4ce3465613849bac071dc10a93c84fb79973feb214946b77)
    (br 161
    (pk 8 25 0x147846b844f155dbd4561987ca75bf8463b08ecb0f08b8f0fb73aa34230a28da4ac335d2fe4b37e3dd1985d70671d88c3fcc4f3963cdc5bccfc6ffa2bc1b0f03f3415ba2fe5039d06179b33f574671ecf0cc495db2ca31d0503fa30a3c2a12fe741dbf918660e4680ffa2de6e617e6676906c6fe4228ead6ceddb5d33b0399cf47e5a586aee326478476e33e1e717dca8a3377d18a9ceea3fa2d1143bfe64159975d2417389dd511ae898ce6e09b77977)
    (pk 8 32 0xfb0ffa9fd867f453475b8fb32b3054a373ba5f416723b978d59d96b3ddbaccecec9c07411aa849697d446e37eac67c21bc375b34766ffb3efb49feb58f84e2be1bd6af238d59d90b3ec7c47ca08b864c821bc4b09cdd17862bd96a239c27ea394c37f30a9796eee97f2509e4e56f14c4ce84bff0fe90675fd9a4fdadf418d186dab19d5c3ebdc85b49d1815ce1beba4a33f68145c1dfd95d571e476ed80a949fb5c69255efd12fd8ce7d25b9cae42de7e4ff0fe0ab6e9717f12ab8d48599cde2a1bc19cc15c7085482afe48c21056e93cae13b0b56ed7909235b87f0f0c95c228ab752a5c3fe68f91a0db355d09530f467d92ceee43fb7c3ed2642a8d216b74b92e4a97dab217ff0b9ee0f08d5deb25fcbb8f2bf9eeae9bd0499840e6e5bfa8a63bb4e1e3))))
    (br 196
    (br 123
    (pk 8 27 0x1a89823ad28739e099eeb15d4da6bac33ff731da648c4a4cff8ba18954597c1b516fe3fe3764a2e33ff05b7c82c704c88648483e459326ef582382f5bd843bd056655d096310f1131ba1c92af258f39c7ebd88475ee6db1bb0c941f2b8dc2e2379ea79bee027f124f6da3ccc0e073750cb17b8b6ffe69b2478cc3f8fa82a2e9ec13fa791e244273ae636352e71134d913dc43cc9ff413a54279c4cb9ffe1727ea4bef1e6d43875f6a94c64c6e31d732a120d848ac968a75591fc8b219093f2275330989c9565b5368dd45d0dbfeeb5f9e191b81c423308529ff7b090fe6b)
    (br 102
    (br 167
    (pk 7 19 0x6aa1259478642959a3599ecde53354de4ffa597f25a7e333c3c1743289da4f7c26df3e894e2960fea4589b7d458c72bee41b2e27eb0c45e48c73f6a8ae5323ff44233272e10d64dbe63a28a6875d111ae89e46af07b3decae90ca63a7b0788c0f3a77540a5f0ec2e216789)
    (pk 9 31 0xaba9630938d22213b38df0d4515387da8187dc6bb5f25f92a90c89f7198aa74634e1c1651437529abeba0a6a65f108823e6799e71d3c878ed22d9f9ff1730f7c6d2ba9f9ff6105d1a34bebff68cf33859859f4ea77c15163a912ff6855e70797ff2df232ba4f6fa5c960de1e6867f51f2ba962bab90f884c8e8c35dc661ba33c9c8dc1fab08c228dc7d616cebf94d2fa0da4d352af07bbc235783f196f08c5c0f27fce54e7885ec7e9b6368edcfff1bd16af06f0849113b4cbbd4fbbc83d8c6dcf578f26b84a91acde5fd0c248c99fdb9de671092abd75159ee212e573a582a4b61b3e699a3783c47be7ae61c329b9c36dd75d0bfe11b579b8631548dcaf627ecf15b0b39ce732a7dca60f1f48dcaae848ce967bb3f1b6af33b2067bfb6c6d59c3613841f64bf998cfbacdf3a8757add2e613719d287cc7ab1f9386ae4c6db6ac2cf25e5f923e884866d25576a8a4f668ac37ae9d4c2f0bbdb6959416121d8ac1baeb8a8add4c661149b7cf773))
    (br 176
    (pk 7 17 0x3341b976119ffbc8af5d132c6cde1981178842ac232cf0d9285c4224e5b0e697330d757f06f6ad5a0a8c7c41c2df11d904f67ffcff8369e330966b0950876a6ff931749faa6ba3e4689fc6f9bc1c59cd9f)
    (br 165
    (pk 6 17 0xcd0bd5d8ba8271a8636913341c070d8cfcc07e7301c65853728dd499bcb3359c21f69191608cde396fb57056e1fc33daaf40a7d742642cf)
    (br 186
    (pk 8 24 0x6710c46d7425b0f1d12bbc410b75b9e8a3a63ffe930fccf95d61af58d5c17a1838c3aee11e68345847d0de8764dae18233768d6af43bfea92b90c4aa36444857a3e8ad3c28eba0de3039509f54a7e31993f5f9e07d5495f3c556e4a2f3c90b94682f34aa461ca4f861f6fe9f99a28d2c729bd9e1d92a88d85cf83f90aba4fc1ffbd7bbe575ce430bbb59edf252def33715d512a7898546f31af18dc6f1515c8a1bd91086b85845cec9f270781fe4aeef8fb73)
    (pk 8 26 0xc253c2f257a90ec72b73191a5c95863254bd99c4754cf8faa2b9c336c87fa457fae612738761e63aba2a92fb192cf24e7cd2ba5eb99ec4221bcfc495d4fa2804c12b8aa7bc2d221fef2e75745e4619c6f5d195cc42272471a7e3dbfe4fcd7e65499de64689c3fd457398eba6332b59e64657ed30b1599dce265f3a5f4f8dd7f195cd8593ff34088c3b1f77c574516ba3b4be468a4f628d74495dc5d14fe76ccfc2a8fa721d5b9ed33fa90f3e7393389cb95954a7e4fef98c36177d193e4fc646f5147d255ccf6e7cf09427cc21d752c13c592375cc177377d845412655201c6eb3f4be72f6cf7462de5758c75a4e44e31d90ba574765741ef6798ea98ce35a91ec39561b83cc7653f15d339ec0ecf614bed58ead672ae2bb8ddedb08bd9e0baa99f1f7941b17))))))
    (br 178
    (br 152
    (pk 7 23 0x40f963deb0973bc91a4fce3668b13eff1dd16167d844504d75e5ce4fc4f8f10c1c4382aea23b8a6ae27738cab6327e670b9f481d98afdbc5f13eae95472c792a93f3c4783c76cf27ef881abbcba43339d1dc5cb514b11e7def1b4141e4fd5599ddee71591a17510be9964f5addbfcc12358ff)
    (br 176
    (pk 8 21 0x9d7b633fe4a5d7a4a7b85c1fcce973dc3fdc492275ebb88f2f95d09516a24767ed0392effa353e36c078b5ea9b0895ffdd6611bc452355c2736f499e22b4bdc97b5990deb2f24f055e8a93308f7251562ba7984299547e9865f36ca84f9561582c7b9bce550547972f2e5ae985049e475bfe48f272cf3322cf5f0f114ced27b3dee6dabab70bb8bc938f5b3cbdfd458a83705293c4b85e5115ba5dc7fe3b623e0ffc97cde0ab0a8b1ef843eab816d602ef6a98de35115ee216ae05dd71a2bf2a222f0d972d5d75a405aeb6cc9ca49fc55b9ce51552c7c9f2593c16bc974fb0abc1f4b59790f)
    (pk 8 24 0x15223db7c8e91e566d9ee54ab9ca7127c79ee61786322b0ff0c9fb65dc17c7740fb4db55ae944676fd90967a591a2baee4b2f0db6414b29e4b36c8d3e8f245caeb94a6822aed6f86345ec36fcf8ca0af4c7e45457d5bbb08cecdd321fd5e35a0adcc625dec824819972a78df9f2bd985e976b065caa6d27ac50e9676af713dce5163547b7e7c326f1875d2747b5b899de4db3b612321dbb79d92e34664685c53ed4be4a769f5ce570f0ef798d05b0a3c1eba757b7da4614a270cb5ba0a3c9f2f6f90e2259c311f9e960e71de96b12632a3a4cd59ff19676c11f)))
    (br 186
    (pk 7 26 0x6a5d3e331a394b99efe25d24b07cfaf4c6c20ff2752a5ff7ddab58b985baa0b271d4bdb57aa496ed6eb171bd05bc914517499f0cea6e796d7382bce42c9ef24b1f46d2231eaf59785caa29b6dfb23d1dcc7c755d)
    (pk 9 30 0xbf95d19d5d092540c8e5bcf67242ed63ea3c372f14c3261aa4a68b3edc13906cfa5bc6f615b85e6a4ce79dd92397fd26160ebf4a6b7b240a5b0a0faefb67710ae71e616f60c9eec964e4ce4a6d9a32e7de19d8d19ee42c725333addb467fc93b96eb78ed938bd7b99bacde712f0f4be304fb9e3185bf7f03bb5de7bd969114e8c8d72abac3f2234f6b58e4741eae0cfa91ac2bcfc86eec31bd057f27c6c9f98f3412cd6f86fccdfed1459f8183dde1f1f44e01d84298e7fc5cea71e7973359d9237a89ff8f12fcf6c1566a1da8e731fd16d236f46672e5fb96fa97789dff36c229bc35c6692fa3b60e544a1d77fcdb2a3e9fcd0fa9f2e616f0a10bb6a14128c4eb9886ffb34aa597cc35225378ec1f3ddc4ae0f82955147892fe1f07d4d2eb3578cef40fffd2c2b8ff91bf534958b85734bddac6e3e8a91f0efa99b1e2ba7e27ec776f27f0c64dab2df6e8375efb36fe4fd4529c7837ba771791c1481abba9ef185e8fae87fe3caf8d66f467460a1f75ede7)))))
  have chunk_9 : ClosedState (140 - 7) 279 (0x2000040001102000000000000000000000000000000, 0x4134b4046080410010000000000000000000000000) :=
    (br 178
    (br 82
    (br 152
    (pk 7 26 0x25a5711a89da5c7276fd248aadcfb0be6b7b420ae54b02949b57f5964ecafb2225c0c6b05f2a41e271a2338f16296975658cc398d65b599b57afd71c54937f88fb74f0aa0bb904ee0e2850c0ef5a445415559b46b71c9fe63d782f30c83a8454ee3f8510fc21fc173c590f0ab3381c77e3b4a3d5d8b)
    (br 161
    (pk 8 22 0x21c47f117eabba4e63b0ff45bed9e5553c5e47a5856534fadc6f5ad62a1c307f6ee91ba3b0ff4593c678182b3c1e2fed3b4f2b64f19078d2f4ccaeb6c27d40a728f250c144e3d7f962955b5132ec44c6b7db77cc0bdacf073a2e36e1fdbaed3b246c954fef4ecf753b62732ab345a783b2d49cdb5255598bc3f8364c6bb2c12c9d88ff375d4723377bf91e8733b039ebeef991eeb96ea32dfabf463473c73ccc71f7a2f63d110766b84ddd2173d62c0f6ea2c7f14d9d93c3f89c66676eb817748b10735bb99)
    (br 186
    (pk 6 14 0xb175636d67c6b2db8b1a3dfa0ad20e2ac307f577525db83fd3c9fc2da40e0ff065b7d98db62be472cfac4557f27)
    (br 89
    (pk 6 26 0x1f68f330d90775e59e8b6d4b7e27d8b8145f07ed6870fee391787a9f78647b69c6cc5e208ffe83fa41f3b83866ddf300b7107d130b6a07ef)
    (br 167
    (pk 8 27 0x1be0896b53751c05f9f8eb3b1bc4e8235a8b09ee357ac1b07793d750b081de44460c1aab5bbd69625b6d88f362610a5e20a5a846b3dc2a8bda4330def2c67b8cc11adebb10cc5b084e0eedfb67845ab84bb1cec28bdf6f21e051eb8df9a2d66fb17b3c9ffa613cc15ba1ca10e7fa05071d42e9222871ab4f296fc4e344f2dd3325c0ef5f3c0a1f1e3ec35c2cf8f6979a2c5f222dd5da46a793dc1c148f32277d9d41529bb162f1e7773ccf9177)
    (pk 8 27 0x7af1e1f5b635ad7dd6225b76ff3d7fb30d9a5c53336943d742ff5d3bb47d1e8893b19d75a566354710c9b36d6eae92f0b757ff23c82aee8734bb8eb2c66b7ea3503b3fd67926cf2bfeba4ff825317d3cfe86beb19b3cb6b37aed27edfd3c7ec7d0984378e55cce1bfc972f5b4e186d825ca5c66a24ff0bed2f3e63a8b587607ea5b5fc5e3ed5a8bbf09d53d86b2c66a1798501f835d71c6b63051d516cec3e4a6dadc6a2f7db8e3b5fc05b3ccbb84ff1bf0bed6ee38789e1b7ad447d99ea4684a3eb60f736c76648d3930850ff0b9e6fe0fcd8978de60f588bda49c3225887d469aeee85c7c25ad7cc1ff58b545bbb3cc2dd71750a36c3f6a0387ad2fab759e17c7d8647e17983e5ed2ef07c1613f08fbc2c6aed27791))))))
    (br 94
    (br 152
    (pk 7 28 0x4b0ebd56259b7a594db635695783c67f6a28b8f5accffedee50ab2769757f2d939acc69ff9f66d2796a1fedb1b696218524bd60fe0e3507faf09d2f99a5f6ef833c82e1e8e36c1e48bee3c6da3bedb96479993987f45d4fe07f03cf89ce4a0d0e8f27d29b62e52384668bf4e711995)
    (pk 9 30 0x137e7cffc66da8973e0a2750bd646f533b1fe753e93fdae713f55327e89ca905bccbe615726f199df986427feb6a36e7d2219a13b93feb23ffe36f183e5eef725e77f23c7249c181fcfdff8de77255ce1826419738dca0a39173ce557d67c9bf5c0be9c3e1395d207ff3fb7de5ddb62605f4e2e43e7d868315348fdac9f7909c192a0b0708f3e6d63c9d89fe4ea0e775e8ac3829e12a7767dd555b066724aa89faeecfbaab3b4cfbbb93e7af1f0e64322e5deaa6f8a9df0c6ffd87ff3054de46b75a7c56e38ebcb0b676eded2f30de2bf64c0cd3caaab53eee77992d6c4e6f37fd1edd2bde68f6e9867d0ff28a584e1d3c2a8b0a2abc35ae333fa7caf6d87d907de3f27fefeeb3e0cfddb0b5ffde84789cfa5bd383936544b870afe70dda1de7ed62ff3e6d9dbda842d2e531f24ad60f76f76bcd07ce3aa0ffe7fc7d29ff33b754acfb851e67dd921315ea5d536e707af58454de4d9f66f2717))
    (br 88
    (pk 9 28 0x28bd69e9b574aeab98595c071ab8f2a9643d2e277e4333641272ab7f57eebbc12abed1b0b27e655cf93163657a9b32ad0676483c9fbbcaeaef393e4f5969fb3ed64c351ad8d3ff7283c5cc3130bee70aa578ff77a189f1edf437d5f7d344a2741c887873eb286470be6d7154fe911b61f7d2fd5f730c4f1112c9a5ffe0f30c43ffbb93e7be39ffb7077ffab992bd42674a1ae1c542513e93394de417ec93f421fe19fee850cadd5e13f134beb2c2dcf3eae93cef655a584e54c35b3330da4c30a3e218143221a5e99f488641c9f824dc0ce52661953393f44d23eef10dca81abd2fd92df183e4aba8b1e184f656c7dd90ca7f196d36870bef829ace1ffc159dbc8d439a5c0e16f0e08d69f39749ebaf52c95c738f552c9378ebd7f2dcd355b698c32ae96d2188697be7ec3bd962f2bf828993f52619531e1619bd67dc0ec1f8d5f0e19e731cdeec78860730ccfbcf83dde5bdd12a7edd7f3ce91052dfac765221efba14872a05172f)
    (pk 8 22 0x3e4f828571575223eef6938ffdc927dff251feab58d6430396eaa052795c9f4a32910f02b8e76d7af2170c9addc1f2a4882a7c6b692b9dc5464322d52ffe69075b8cfc1769038c8d62a0f7b27c870e239a43ea11ac2836549f7777e1812e9710b62e528c6a2af581c47eb441fc9fc28b0fb0cee2a5e21ddc36c32487f1bd849daf45496a257b6dc6c8c33235a440ef58a91633f5e9ff1f511d5c92b865af49d85f083f5543fe86ab70fe2f0bc9f12fa87c2affbf9653b04a167cb6aebd02952633))))
    (br 184
    (br 82
    (br 155
    (pk 9 35 0x588152a0b516c544e7ecf3ba1c74e8d574874f0ae85f68ef4fb8efe8d64f7a4266f0f6d043791a5ba0b264d8b8eee7f9d8a3a63c0a334587f2788fba534150bd63784d32cf79da3f941ccb153fd23c8fc4531bcb18b7da3c4fe482ca68f3c9aa6737792a0a221a88db1dd784588ed1ecf21d1e6a799bd111987b6ba74132799708595fc92d036ac531fc37c147a0b3d1f7ba855390f99d83db0b877363784c53d29e13dd66d4f4d2f61ef49d3bb585a223bf937482c99c84e08ef03055ea07fdd615d277350f72b89f52737398afe8cb182d3d3a8b945272cded2fbc8fdfc134dba7f6371d6b1b8adb8276e63fbf21b1053d1e1541337aca06e55fc9f9d88fc4ae51e133b374debd0d87f1a8e67d82876ef13753b8aa528a93f9db417291a5bc4e514994c263b75391f681e7666d932014e4557b364a077628589b0a6f0de64e3eacd593937f64d9b5ea4c2a367df91f0f)
    (br 161
    (pk 7 23 0x5103addde1b3b61dbf48d15b103f7503179eb8501ba23b6ee6f993f08abf9623769576dcc3f25bcb7e3ba9307f0509c1c217833372765a2c69613a1dc3114bfdb8649c2730c456e5bd0bcfd9e134ec66dde50999fa842eb1615885d5caa6615b879ee3c210ad4c665bc144eea46ad92bee1ac13a89d0345bed74e45914b79eeb76763561b4d742a4c6ef2197b77)
    (br 152
    (pk 8 26 0x3915535108a3f924ee4a8b22c7c1f1548590419825e078e55c2f0703eff3bac407b34bcd81d8788b858790f19c8b841dd112d29ab192558bb43f8391e4bf3e5438e543bd69649516162f79884970c4f01d5efe077040f29e143a5fbc458cc13ba341cc1616183cee2a8f26e2c8f5317096b1793b9e68c171c9250e13be2c2e25ab93cac4787de9e6d064ec439e01d5dce617d42f33b885de8f0a4ba3c43ef050b8d6cf71508a939de41e22492d9aa27ae3f843f91a2b3c8502bb8d5e76e5bbf43fe9)
    (br 123
    (pk 6 25 0x1e7d6471a86c6b58b8e97251dbee4ffae96a76c32dfa88b3c320e5edfc8d0785a95eba8171c946ab7678a8ad7f07b3b530ca5c744deba296f)
    (pk 9 31 0x11e676683780722a08d709e65df6610f19690aa2ba55bcd90b6d49bcd1f187c8523c3927f83d85ab1bc7c9c9b53104de8d1eeef6adc49233416970feb77ac941e0df9fe0932de1b8de928b6e93b2ba5f5b905f7030de8eed338f987562b6763ce1b5642d8c6e4ff4da8a722bf52083bc20e2ba996fc74b8537a35bc123f0b0cc8ae2a824fdbc94d44ceb59158d362b676d59384a6ee1c341625a7f9868a376319754db3b0388f631bde7f64e53e512df61bc998655110edaba162b19d4d9d81c5b99896ccc83bea676228aaba70c3070fd762615089d6f08a27055993fc8eea2641f30e298de742ba6ba1309b183d8785b52fe0e613704d9be586c2d364ff5728cb7f3136187d1cd99c96bf917c8ac27871e07b091ffa2a164a6730aac307efe43ed60b1d250228ec2c94ce6cec3e416073aef5fa3729168d11e0fd40fab8aa0abd59ca1fbf83f2fb0c518a9dc24f798ccb79bc410f0ba3c8d2709b1f1596f199bfbce57122c951ed58a47c45fae0e9701f8e3a332de142de3c4ff57c24f158734396f79986085513d74750f3391a2b2bbcdfaae8e81ddea73d)))))
    (br 88
    (br 163
    (pk 7 25 0x252719b3cae17d062af589ffe4aa6c2c4273f6eabc858452ba4f6e40c4f040dfd8f80add668f9bc577fe358c8cdba210bb3c179cb719defc84baebc9788257de5bcf4824cd27467115ce272986ce7e1ba5a22bd3dbcbcfcee2637d9)
    (pk 9 24 0x1cab9b355cce81bbc530f170a8513d17f207eac5efb10b4f4a6e5b2c2cef2dc5decb98250397bd92d03bf9c82a262e82dd5917beddc5cc67e070d95526efb1574e22523454b78f7edcc4247d907ff267bb98ce8ed4ab24f17abbba5792ddaffac8abc88a3aae9338e268f0716f50b3c422af273a4d2b7593b85c1e836686cef9ef386f792e62e3e5cd646f03bfefb03f9c3e0aae80a422f7381c36fb1999c722295ec4c85fedd8eff93c15f62de3c8fb9bfe0383f734a4d9376e2fa45185c94363325885f7046e0ba7e5b85e7a19f82f2e0facd749c322ad28f03e843214ee4a13f69bbfa7903ccd9287fe4f608b99bc336e4a4b417e9a86f13b38679cb20e2f3ec6a0f4136a5d02b2d6e42ceebd15a3c96af7b2c99af68183cee7fe3c0f3786ff2799e8b1b9ab965fa4ccd1497dfd5d09c6f135fd6282394b8bd859667a4a372ba6c9fef245014368125a0bcfec4273d676d2335792bfe174d9d87))
    (pk 8 26 0x4d9373d1cb1e07cddcc9ef3ac9ca566931cb2517495857b9cd92f3d2e6ea2e0aecc3bb80e66fc8da5c6e3282c6f278e507ae7d4067fd4927719569e547bdcd4513cd973d23cf52f2bdfc32858f89b3bdcdce270e35db2bb20f8b8a60fdcc656417f798573690789fa9deda57591dcaefe59872be9c2a3b95e190e03ee6d2b257bf97f4fdc6b0c2ef63ab0f547bd6a12dea28bdff038d90b39fb4a1c4eded2f3607fa326c5d86d58e99e0c2722ddca6c20f9c8e833f0f0c28f16a24a23d79dc2fe27aeb9a1dfc754a17333a87d0f0fee8e4d922c66dd4f11cee330e154f70c29731faea3aa7f8fb845e3e97676a143dfcced1a671140ef22e62e777fc45278acf467786c82e724f407bf9d1ff2a2bf9c30eddcf493)))
    (br 170
    (pk 0 0 0x0)
    (br 94
    (br 196
    (br 186
    (pk 7 27 0xd24881ebd643af7f6379fbd7694ae33e31d5696638331abbd64441cb599ae44b3712cfa0bf9d647f1724bbd71a3b834ce5479a0da719ce95c68affc19d2b0b9c6ec337ef964b387e427b6a93569a2a4feda8858598ec83d1ef2cec451f6e65ccb9a8b7f03aa474ae271b7cf365cd3e24ef1f)
    (pk 9 23 0x13e0bcd8765cf0b1913a1d64a9469361e34dccac4de9035b6870387646bd85a8e8967ccecc93f0e1983a9236fe798341e8314c9f6384563172fe740d3e8721f361b6c2d11768bc646b360f2353f1c92e5dc1c94ab7fb241985878e88a351780d47cf8d865c393e271143b17bbc72b246e90b97b2995f38558c457929868ed524f799522e746ed06f94870f0cb109eed6479361e3a29cfafe1b1204b84cb923920d1caf40e571166c9f06b1c03bd636211541c383bf2298b91a2d7e43c1bf942e8f0df3647f686f3927ee37301de4493e7fd3ed373790cb10bd39b6120715770a933fff93d0e0dcf9730d10b9de40e9b82c2e53cb30d0356a469529f078cd5eee390efff5783555ed44abce2176d9ea0657f253960b31c246dce4160e21790766fea0ee2e53549077f61682fa82e4247879e449d74907733a838fb3620b191bc1bd49e4e47b697f756936c9b378fa275cd6b1963e11117616971defe0ff1cce0718e834f4165fe7cb9e913f7f36f9c8f8714da4c87274ea321e1936d0ed2077386cd9a6cef86e50952839f7e487fb9f18de3e86f22bc952a6196216f8b92b0da56f61fc3))
    (br 152
    (pk 6 15 0x371a9ef89c8d1f40d9f02c0c76630ba1ca7e9e9521e4b47839ed14f1b8d1f57f39e06092f13b7e6c9b2b)
    (pk 9 29 0x3f4eeede7fc3f9ee4a5befe530d51d4531741ebf8fbe56b1ee1acec8f4d82ad626cffd212e317f88a06a9bf87663acfabb83793fdc88a2c4827531e57e7f98c757c9514f74aa62cc99781bea1a5fc4ed60354f9cbfa580d537940c0d8336cf71cb3b1f66cd22f479d01a7ba517a4516af7147a8af2cecee1f3e03b40ca9222f2e3d787f36dbac424c5f3e0f0354c54b9cde3f31ce9b9f11a4fb45fc8fd5e58c0b66a28dc7ffade9d4a81434a9f331e913e0feb8ba69eddf017aa5f1b86c2536e72704b488a2779f9d182b3b769d7ef074694f212dd64572d983d1eaf5cc94660a71ac74bcd8171749ba913868efe2ce5f3e815d92549077f27d46eed1f34899588f2def29f3dc9b9c2607a3a5894281e5e28a4c6eee17a98f71783e6c13c23e7389a6c3472d5c7d31dcffe7fc9c75de4ae14cf925e8fad6362b93e3463c4475cb9ffecc0d7fc28265468c8ba3dcdc63f108aff8de8f4ec47cd891ee1e094b1ef8cb9a7c6f4bec78ba06bfe8d1db1c93467461246dffa8571bee62b0e6f309dcfde7e07cb90b1d3a7f6d973cec37b381cc3e9fbe7a0ee2e49834f79f1cbb4db092df8c5c9f5ce1bfcfc25b6c15a7c8a8425673a98a7de4f49c3edfc3)))
    (pk 9 30 0xc694b1266939d5234a9cdb351e81e334b37b4cddf11ad2b5ac47c93a0f260cfccdc7067c250289a58a7373e3326e3d02cd572ff73a76222ede77d99a4ccdb986d0c9b3710d55bd06b2140af44a13c71ec737c6f40c6efb2725cc6632344527ce74acb13973df48adc9f853494a0437e8e9cd3341e5666d5425f9e6c8dfb3358ef603e89a79cbc7fc2a5de4ae13b9b347c0ab731e69d713b9c96ff8dee392819fef931d2a0537f341e46839cf84e4b7b01cd6132f2fe21cf88a2b40da79c7c903a849d89d62b5898dc399ad22141138bd1e57a98547c8d2760f069a46c677624fbc07fb9e34112738b7e30abf94cae811093f4798fb67c6f1398eb12a7ec5eef3893091143e4ff94115b3413b15ad2fbb58f7c570c8f11a1ae7c0eff8560847f38671c8a4ddc8c752490561d11ff9f673365c0f9b27de54c26130388a2b3dc54deff94ccc4be700b3eb9a0ab98e3ddc263e06d2cf779f84cd69727f8e5339e6c342e6e636fc87cdc4683586a6c9b8f07849ffcd1357513a03d4c836ee3ae675c0e71c9f792f8b72633cf81cdeffad6bf97f0d36c0d9707cdcf6e24f3d)))))
  have chunk_10 : ClosedState (140 - 7) 279 (0x40001102000000000000000000000000000000, 0x4014b4046080410000000000000000000000000000) :=
    (br 160
    chunk_5
    (br 157
    chunk_7
    (br 169
    (br 100
    chunk_8
    chunk_9)
    (br 100
    (br 152
    (pk 8 29 0x320b987ca7c8f068154994b91989761f2ef82390b7c45ab7388f88bd78f419e45dceb95ad658cb5dc2f584fe772b6ef0b9ee43c71a28e51f3289c98499c5e4d71cbbce3fff4616c4c1f44672e05f0bec66f5b7ef725c27fb9d037a38895c9edfbcfd9e649cfb32cfb39ab3ce129f72330c128dce5c867c38c67651860bcc1fe9c4f2cf0aab9e57cf8e466a1b2190cffd6748dfa7ccd85023913f494651f31087f5787307965878a84d60d60f091099b196d3e82f2ee20b393d06320acf1989cee171f)
    (br 161
    (pk 9 28 0x37df6b5bec1f520dc1779c62cfb2dad6df939ee0d8fe71a24eece6691433e1d5896666fb94eef5abdde153937c3ccbe4df9f3889f442b873c0e938cd9a9f1c9dd9cd6073359c77f49dc847846b3dc3ff6838d176bd18effd17be7b89c3f83d5eb73b89965863a7b883d65b3abc1563cf72de27a8cb784d58b79fa4e271a224ff87f7ac72af690e66bc61df7cc64101e74a8b6424328933df7c4fed3bb3842c4471ae5c59c112debfd556fca33df09113d1b88e5a55f44d66f8e914821fc39adc4904cfd388b0fe75ff578c735adcf3fd18f7e042684a20e6556eaf40836c7c4c6ca33793bee91e0f3b8967731a6ddf1c8d6ef096335ef4f227c47bec26ba594677144ee8143f98f11e0ff2392e5da9f72cc73bb3d0239911af12ccdba35b1bd39bc271ac0fe8f67c2d2dd38a8cdd39066ceca7737)
    (br 158
    (pk 8 27 0x3b9e46330a647da9171aa283fefec5d10896df848c97b38748a3380847ce977786467c7a53e2b8b8658c454ba7cdb5bc82008de9fb5ef98c3c82171f05cf68ef14fad626ef2a719b64a372de08c9cdf01132de679539a0f768489e320d7482614127a8ba9710f68e874aef6ffc9763a28479e0f323ff84973e444dd9c272de9f171bc338c8e88d5e56fb2eef7ac4a759388a3e95d9f1bca61707ab88bed5142e391f41edf8844c6ee50befdb5de2e74b86f10ef9cedfe784617530ceac7c9fd3f62b46ff6996216eb1786d5d130ba7c4e12571bfc9058c450f82e6f792fe4e9f83)
    (pk 9 30 0x20c47e313199be2ece33f39be4631d440a39a0432dc749be67f208f0890486b4aee79dd124e23ee3494a36eb6acb78dce8c453881fed1592cf3f0f9cb9d030445111ff824a8cb02ad7859aa125ddac2c8254d71d7330cc8ac31e11e4e231783f110d87e1de09bd87ed9ae51bf1a610f96f2ba8466971146fd59901f8977b958c1402cd818bf74192b1b5dce9f6816eacb2de4707e3cee2bf22792d8c99f67d8cd79fa0666092dff29928dd3e79f3b3abdeb08f0bcbbc3727441ff6788b3542af8f5aca30e6771dcce453586b478987c96f2ef6fc6eafd26906f1ff61f6e8c8e82ef836771bf3dc11416a171aee5e8c4e7996df623ca6433dd23d5ddef590498dd9c83be379044f08ae09dd139d1a85ceaf1bd7a776ff93f436f5ffe1fc9fe5befdc4331961985444d732b37ac4127c209f77c9ba4c5e71cd09d9a326b8cd2c33ab3377c37804966baccc7134cfc5e8f7fd9a13c2df72dfa0a946119ab49cdc7c017a32bb0b745e773a50b89ac1502effb574efd57b9f4add7433ef82bb5ba7da5690f))))
    (br 94
    (br 165
    (pk 5 22 0xe35bbeaf2554849ed85ded2837389fd86c7b738b87e0cb0ad5b74665b)
    (br 178
    (pk 8 26 0x81933496c1b1af0d109f687d509d19fc993814d24b419b7455f9f15f2d84f4d1138aa85169e51e709de12d91c8f7b7386bf345f1099a52998ed33ffc664715097b55af5a84db2bcfabef272099b92cfd71095ec79e6133e27e12523ee8e2395ad66dd369c49d928f2c2bfa171449c1928a7a48e37df0cff6533eefe2b2be3aa16d86b67a237a457aaf094cb6fb562b6b2c99c6ddfd164519c7d5afb49454fdbd85c6dec24e3fe8be29709ebc6f255705c953e2771d231a5ceee83fb744d66bd57a5c6f13bb7a2c2e7b1bf93755f4799b280a942b64278cb24eff86fc5dc1968bb4f7ff87f15256ebf4ed8f7ce0a378e4a63493b95bf056ed7c7bd58cc5e76ab943061f99)
    (pk 9 26 0x4f457f241bdbd39e4a932de0a64f564b0ee3c2bed409035a57f7e3303d067a367ef076b47e633927b2e5989ef9062b271ef9c63b2ee16f0938a9a8a0c6e3eb396b2731b8cb86b4b89d06719eabc293d1ac8a1f827e3bf20c0f9e99ebe09e12f0265fc8a69ea0c4e775b37e6fe7a370ffce19c5b13279ef784f7c5c26050f7ca81ffb7ee29127884249d8a924264e2b35acb7c261fee8dc67495f0e6489be4faf86b48dcc6df6ac3f67478d61e2741a846ec6d235d7a598efd264f8ec08814b6d31ab8edb247932a738deaf98d6f29b7e972bbc837a5ad6ed6351506774bfbe1f958ae37bbc07fa93dc56276745e30fc5bf9c6e19d452ebe45f1791b15f1337eb46f643617bd3fe28a6b173a542df9f5687e2b7388a941eee33eb2c24b248a8de27319b67ff4d1579a47e76f3bc87def4b933694605ec6126611b56ad61fbcb4929dcef6367121ef4998f24cdb408e4a3ca25ef96f50a5f6fc3f1386c8f1d9dd5ae75b0b794c6f6ad941a5b0fcae3319c3d061232cb99fb)))
    (br 178
    (br 120
    (pk 7 22 0x1621da29fe9c4fade6964777a89e637d8826cb4d74326495d4e617c513733932c8ce4a3202e08aebfbb64f37504f34ba2911f5ffaa843a3ce0fca411f778bec947d73abdff359a494973e0727772994893b7feba9f7ad523384aba7fcc856163eac453fbacc12f665)
    (br 174
    (pk 6 18 0x2ca58caffb2952790d3e1fc6b578ba7b297e632a55e8dcdf990fb0882ca9f5fe5a87e37554949fba8b)
    (pk 9 23 0xae93cca14ce889ecb6175b92a2c268e39596d23344aef688e5e57d46791f06c143ffa05579ac7b59797718e88dc25671b86f7389dbf32631fe40d7b643a326b16c6b27ba05b88abf44955e36d20fc7d421af8865a58390f8dda546bae576a44ddb25e13b8f2ba5e4b7ac335f16774dc6b27a18508effc3e64956e444d61412ecadf9014644aab744da9114a85eb797b0c8299482a2b233b2af4aef1dd16ded6647a586ddd35946ff0fe4f2a3fef6378b8ffa3ddbca4a1fc8fdd27e6e9a36eb36d4288bd73fe63762d1e458c9655f71dd374297a4e745b3778997c85aee87c8e0a8f07d1f5d4b3b4c3bb6e45acbec7e23bd929e4652c60c4ef2329b8f2cac61faba17cc26f677461b225b2db96e6ff74c8f22b6e0ac2f6614a10b654899d1f174437bc8ea0c2fbedbf178a1ae89d9d1e1bc6df95fdbad8c68d065ca84cf84f24c23fcd17b374258f588e56c9e17c5e26bff68aea59ed1fc47b04d6c271e8bb21faf881d75dc1f5acdd67651943e3688e971e2987e37ac468d7fdd2bb5f19dec656fc5f12e0c5e6608f263ed44709bb5f7ad226badd05168730c79dc95e60fffb3e19f09ec3f2f6c152f8b89)))
    (br 165
    (pk 7 31 0xbc72ad74b50d9927fc1377c95d0a211bbc433073436bc428d1c721b5e8a9eb3b937ee84e943f9260904c296d720933efbcfb2064ef24ff1377f1a3ceea766e85207e57f9ae4a26067331a0ba4ec1177ab8e52f8020a65f6f5a2fb4e21ccc307341d894dfab0cd7eba2513c1885a52e241bc6e6bbbc14ef2a88bede625eb7fccc1385250db563e885bf66175b)
    (br 181
    (pk 7 28 0x5fe3b4b72ddfb5df32ba3f9ae359c735f67994a5cae8ad74d77d92d2f8adf93e62157bfe7413f80e31984e9426ae5747e2bf97385d6cc60a266566b88367c3badd98f5ffe1fc96af097262f0910f992f5e4a0f16c7f2489dd7cc7328b71e24c593e1b448b8101a2eaf291ff3ed6d2fe6ce337b094b26ff34eabe175b7973ef9c4c86b37)
    (br 129
    (pk 6 17 0x59836ebfe1fa046ff8feb3abc97ccb2e3be6537c4f9c332e0fe8f7aeba33e11f7443fa05c55e4a133e28f987f57b8d982a2e1213f15933)
    (br 184
    (pk 9 25 0x1bafb4715092969e8f1b95c4bef35dbf2be2bed250b8db2bfde1bd2fbc95e7a663d83d62ef4be571bdbadf97aefb3044915b949c8219cf4c8e4ed1b50cc7f474592c794de5bacae290fe3907f251935c668f0449b2c4eceb649b5b2374527b596ce27e213cdc4f7a5951837b2e7e25daeba592c86f1f5f7923eba595195c8f6716f4a41991c9d2ba13b2139e99d6b2be74ae3913daf9ec3c9e8b81e9e89924a37a57f748f3a17e38c591bee9285c4233b1c107bb82777194f4454189cb9442e571d2de37b9c3f92b7ef6b22744ad421d85d2fb9dbf2b8dfcb7c574706f64af5d0abb904bc138311545bee70adfc977422878e5dec62baf5dc4f2df1ff749671f58edc6121f92d128ad41e0af18895d272cf7a0c2f137fe5cdff38dc72f17b2fe37330b882c61726b2df96f79fbb97a31d0abba5c4f3d670fb72b8d4392b56888d70fe72cb8a8ce0d7488d107f3ae74f59dbe83078de644f71aba19f195fcab10de0d026321dd3755d2a1713b4f5ecb71572d5eff85c29fa5e27a6e665bac483641cc3c82755e8f4b15db16ad0664aef38ed637ac6dffc33c6b9c42171d6ade59ce463b20bbf5ff3)
    (pk 6 21 0x15f6fc4eb5b94a6e7509952ccd75de7e06ffcb97e9eedf8afc4a2679f3bc995fdf0559f1cf40d83)))))))))))
  exact ⟨chunk_6, chunk_7, chunk_8, chunk_9, chunk_10⟩

private theorem chunk_6 : ClosedState (140 - 7) 279 (0x2040001102000000000000000000000000000000, 0x1000004004114b4046080510000000000000000000000000000) := chunks1.1
private theorem chunk_7 : ClosedState (140 - 7) 279 (0x2040001102000000000000000000000000000000, 0x4114b4046080410000000000000000000000000000) := chunks1.2.1
private theorem chunk_8 : ClosedState (140 - 7) 279 (0x2000040001102000010000000000000000000000000, 0x4134b4046080410000000000000000000000000000) := chunks1.2.2.1
private theorem chunk_9 : ClosedState (140 - 7) 279 (0x2000040001102000000000000000000000000000000, 0x4134b4046080410010000000000000000000000000) := chunks1.2.2.2.1
private theorem chunk_10 : ClosedState (140 - 7) 279 (0x40001102000000000000000000000000000000, 0x4014b4046080410000000000000000000000000000) := chunks1.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks2 :
    (ClosedState (140 - 7) 279 (0x2040001100080000000000000000000000000000, 0x401e94042882410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x10048001100080000000000000000000000000000, 0x403e94042882410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40001100080000000000000000000000000000, 0x403e94042882410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x10060001900000000000000000000000000000000, 0x401494042086490000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x10060001108000000000000000000000000000000, 0x40149404a882490000000000000000000000000000)) := by
  have chunk_11 : ClosedState (140 - 7) 279 (0x2040001100080000000000000000000000000000, 0x401e94042882410000000000000000000000000000) :=
    (br 147
    (br 116
    (pk 9 30 0xef1d9b2de1db950e07a56038ef59651eabceb56c283bec312ae0cdf971efdabb195887de79ada405d07324b61063c5bc92992992422ee1039e5d71ac8b117849d90ebfa5d76396132113ae33c105d07a826b11c1d2ac3591c3a57794ab418659c1e53d3360d98e832517ad1aa5a4041b07ee879e974d79b26ecf0ad195e6b1798e2e151afb44b255787af4eafbbd52c2aa80b41dfea1585ccb6b3a8646c45d5d98475cf7f282dfa0d2e171d70df53aacf3997f3dc2f76014ab2bd9e6380b259ad878c2a4d97f6971ccaeea5be4724a0abc9dadc961ac7a5ffc867ef9592ddab1697533dae12acacd6436fd8567642baf91786b5a78812a2150a2243249b4946a6bb7c649ed2e55ae6cedac8d7d52ec3158fc06d0e6ccba6690bfb2fd8bcaedfbb5a49e1f8cc5ff0b6a3157dfb81c966fb9225a5ea1de7a1d6b4b89563091c3f5ff3d5f5ad066cc89562e2559ada75a459486b1f6dabf95a1d6b6fc2e82d35887e57149046c4bcddd93c10d7d93ecbc67cd5d)
    (br 158
    (br 111
    (pk 4 11 0x4ab591ed981d5f6ad556196f698a4bf)
    (br 129
    (pk 7 23 0x319bf670be3eb7fba537912c7b6b2d7d463d9836c3af19c77b41eef8ea3d30cefdd937d8c84624906ebe5cf3383deb642312491c81eb191e196f18e94b9a5675d4d9dadfe99a5284ac296c357d045c338e8f4242e0f3dd06af94e9b1ca5d846249254ab)
    (pk 9 29 0xc73bd673c8636f9a2cd4966783bb95691ccf495792987164dab75615f6fdb34cf6680e155343afbfdafe4b2396f635ada6bf00fdeb24b0eda6a72c92ae0874045f8b23d698bfcd14d687643eadddf1fbe6aab7693da62976f40d743612df8860aafdabdf0d9beeaed257140df68e1db34d9ee01c94eaba9b1494ef32c89d2df8cc6dedd754b69803f9df40dab7da0b2483d06378577e319d039c775bf0ea59bebfeeb01cd1b4ec8926233cf01e83593b5f230af86fb2c6b59d4ba0cb7e794e31408cda6827df5037a7a6dda57f79f75f23b4d6b13e0a058d62248398ddf21fa8cca86ddbdbf0921179de3a459190cbf7da5d08fd712fdc53b693d86bf92cbc663563afb0eec92da6c646e7a04425bc596717b4c34cdfdab172b7efb57c0f4a1bcedabd0425a6afdfc8d8fa8638bc8ea44b2fe33c8fec95765862108cbc02360957da072593fea830fb7586d372e69656b37fa6566e837fdb1964bc1157afd06a2b0c67e51596f19b4eba2558e99a30d3d426b9b7f5021bf6876094e66a569b1ad6235f9f75ddf07ccf2594e83ef9bc2124548296afef6d402095f8cd9a3a92acdefb5149fec6cee512ad6f17)))
    (br 161
    (br 123
    (pk 7 24 0x421594f948d31d156c13624eeecbd0169377aaa43f569762fae81dbbdd2301c7a754ab22c5fb3df64ab11e3df1baf74de1b9d5fac6011583d86df1087ae3eeb492ad9eb78e3dba094d0b0d4922d8390b239ee75d9c12cf50adcbf36f3778e356b9ba237515a220dc1255beccf213aa08f437d9aec6ba9c6aaf17e6b8d59eafa84a76e9537f8bf1e93b3a6b)
    (pk 9 30 0x610d59d424943afcd714cc2b62584d9b491ab552f308de6c23517abc3d2defb59f287585de5bda43bdf9178c3b0fc02a95add46a6bafeb35fb3f8bd5a2329f68b7659f67579acc3b5b6915bbc5ea35b878e3adc3ceacd2c46b950bee2aa918b7e67576dfcbf41890f44204ada0ddcb56568e03b794387eb771a5bf5615bddae99a7d99b7f6340b4cc656bf2b4a4ddb154876e55740f23df0465ff7c6f57d42e21ea1cd71791d6ee57994c369e5bd62b90de210f43b011b7d3410d94cf4674199d756fdfd520d6ddf603b1246df7dafb92caa04232f1f57f1086d9aa92987847841ae154925ba518bd428706b84c740f1c8e50b76dca6bfbb16c23f316c12cfe795b4b1099ddb05768116ebadf7504a9c6a1d38f5c759abd84d62386f1d6710bcd76a2afb87efb6fc092fecc3f116bf4b57dc5ba4972b0d7f17e100bad0e94ebb6eb0baef985d4a6df91dbf539e69185be56b10094dd4ce20bc21e91f3461ea36dfb4ab43c6758a19bec2b6832c48c6b4ab))
    (br 170
    (pk 9 30 0xdf0d4392bb1aa48d072387a19a79726eb0f9917aec29f5771dc5f0ff619fb5de4f578c5bff36e9bfa421c49255f0223ee35dacd09eae2b177a09b79daa33bc55aab198247d0e0e06eb7468e0e623300a67e82c75784916b5f41eaefba0cce498fd55ef2edc21bc3122993341f13663b83b1bc4dd8643157e1cc74bafdc5566c2af0cc7d02df5da78640ffabbcae491561b4dc6a5abceedf5dacca469df41f3094641cef82357559b8e2a1f58b4abec25eb67d836a3bcdc77516eab30c92dd6be5f8d56c92152f0f5be83579a7776e0bc7c875b9dabf6187c67e66fc4824075b8c8f8dc5edff521c1edba7883bf7992b0c6e7ba0cae350f826bed3310c8bd864957a85c718b4d5f770b72ffa98abc577741826ecaf1f7992f7479d887cb979ef2c4f23e8314eec191272533ffddb506d7facd765209fd03e253c5fefcc71783b5185f8784347a48c1e8eebf3580ec1d0e0887e35b0827f1f79abe25bf49f707f11375da8b59b7ec6dfd2af0dd1e55f299ae8eb64680b598c8b6667e480b4b2cf08ce0715448d7d5e6c61af4918095bb7c33746f598d6afa223de5)
    (br 176
    (br 160
    (pk 7 22 0x1886b6e62072fe022c61c0f04bffee45ba325325f88f9e15fd2ff765da8cbb531242adf92a39c842c76087807afd164a37abc47de72838a745e7f28f08626b0c8c46b09af80e1e905a510bbfb569741b4b7e5b16c3cdfb730d7cae5fcc8bfabe5b25072ff3cdf61ad3345f9903ea4bc2a463e1adfacfe17d7d7619cf77)
    (br 178
    (pk 8 26 0xd479c2bb691504b765b1b071f1bb4c4b1e9a76e871e709784b2a07c25b6ad2e491f6943a0b234773c03a9d961e66c1c956282468dda6d28b17a1fb4f3bf1bc49af9a634d041e2197924664b1287bb34d7e2eca8fb3cb1df96e2a5324a083d0f5f3bc7e8e0ae72826b928223e28ba156ec8591aa603cba1da46e3a37b7fca3ae23aed4da5ab1b9e7bc83058ea5c92876fc6f670536769837841c1e350360f049e038f4522a1cc3acd6e62145dd3298dea127bb4075b71c85f957da4d71d189e47c6e4a1facca2ec3bb872f5c5b25b7ecfe6d53c7609a7c5a46a088a3b159843efcc40e54290f40eed67d7c76c3d0fcd337db8039bc96dfa1b3c54bc0f60abeb769c1615bb02608ae11723e64678f55e8263aec6987afcee6b)
    (br 100
    (pk 7 17 0x1be5fc6255a6df81f76a1b3d5ad35db7d2c62cf2357f59a84923556a782e5f840d95f4c47c746f320b8057f67bb8626b6e8960f06e1dde1f8439e315b83f7969b7576ef0789178c95235ebafe378543fbe975d89edf6ffcb8e1990f040e19473ae0f9a8a4c41ffd03143f21f93ddc07ddcd374df6791a9fb55b)
    (pk 9 24 0x747ba4a00c1248a89e5e88e0eef729de3fba1983374f9257fbc4283c21dcc9790e072bdd823bd7179c9241d857a83447f4ef438c81c8d07cc47e109ba1f0727959b1c731dbf0720cc41ec21f10d85de771deee0886c37a67f4f209dc63fa589dd9fe6d470e6f2ad85cb41aedca0e1f0aabd4bee847070aafd59a5d0603dd886df34af99a32960d87c1ca710ed45da591dc75b9ddba6621c768324adc54e7e1fc58d3b13b81c3f5a14c2e57c546424796eb08975f534160e1acbb4ad736299db417523e871bc5df90fc65ba35a1ddcafb09852a2c2e359880e6118a1dbf3609773b6971aeb412d5a131635855248c70a1d3c07e2c0eaf1be1631bc3f56bb46208b4a1c8e0f994b8d7bf0d7a6235ca87152551ba0228eaf3907150788e96211787333f1ac0fbb1e47c72af07a2ce49f6962fc33603ed5be2be8efd7ae4187e6c92af1ad0edf6d6b431c27081fa6312bf75b54f5bcf))))
    (pk 8 26 0x3dbfdf8cf3feff30edab1bcb7a5c0e8186d859e2edd1917aec395706bd2ee69edead01eb32f375765a8cfcc625f8a71f8fac2cbb1e85f9e799acb74f6fb0807c2cfef2dd76ee4609b124776af8de4f1896f6e8cb7c3f6102eaebfb586b6f808333573647bf1de25e56e769ba42f279c101dd19631634994b2b959043c4b5b83cb1120e818a7743a6a337141abd0453aff342e23a6cd64d8bf817ea2c42e266f98e85ecc03a3d686269f3078846ccd2c4ac53a65f78560235877be669623931c201c97de3ea6d048c259c85c2b1def3bc6c33ad0cc8d85e799e476f8d65bd7ddd7669158de6ff3cdfd69dc2e237e96e76f998e6baf4b77aea158b35dd858ee1c954a258b22d3c7d6197e5d87855255c57c210dda4ac23a64bf279242e0241ef2f5b))))))
    (br 160
    (pk 0 0 0x0)
    (br 111
    (pk 0 0 0x0)
    (br 96
    (pk 0 0 0x0)
    (br 86
    (pk 0 0 0x0)
    (br 122
    (pk 0 0 0x0)
    (br 170
    (pk 0 0 0x0)
    (br 119
    (pk 6 26 0x5d64edca53afeafea755d7f65b412761fb4d8dcab13288ec85f0b9acdafd1349516ef03824bc66dd)
    (br 134
    (br 116
    (pk 5 18 0x860ee235bbac5b575796fc9e00de43d15a7d861b1adbf2779eb282af1344a2edf15)
    (br 129
    (pk 6 22 0x472b4090c36129e3aacc6d6cca4b87adf9683d169355e193e6aad9249296774b22fa6c0f6cb68ae2a2d6f87aea829b2492fe836dd16ad6a7)
    (pk 9 31 0x14d6ccac36e8957aed5229c5715f146e3de7c673c5d8395d3e17934923169751a89003075b0f7127bf232a85de5267f133e2c8c1eaa5de9e077de9f0fd52af328d85f7f06ceb763a8060fde295085fe5fbb0cf62e5dbbcdd9f2d59e4f0fc37e616b6507192db0c620c9195fbcacef7511b76086feec2332830ff532aa49e9b159d7148245b230da6d043dc8cca0e013ae4f517bc8753bccfb0641d42bf9ae75d6246830ed52b33da6c361ebbcbb0f8aa1dd542268a41f1f585bbdb4182e9ec3b29c36cff62a5dcf35d5af323ad93c1f49411764653cf994bc43f7855a5d15afe01dd45d7c0f4bf17a2d664329d867b153b9d14d5d8a9f793a9956030799cf7619ec26b28a86a0e5380e7b0f5d405cb89ad0d7774b8bf8d17fdbc5ff98bf011dc1e81c1dcef56288a0f3380b3dc9dd691ab59ef3d8653a0dbaf3e500e1962b87a5aa062915ecde6af1b93ddd8a4ecafc58047b5fa0ada0cac2b06c579e4757b17562c50ff40c02fb6961a7d077f15d3f33ea4c5dfd917e779193d8a2fec85f7c5f80fd436f557c8ddeaf25156290c3f00357c6282f22b0368777bf46eee49b21cb3a2d6d2e8c921805556fd7f1e803f32d)))
    (pk 0 0 0x0))))))))))
  have chunk_12 : ClosedState (140 - 7) 279 (0x10048001100080000000000000000000000000000, 0x403e94042882410000000000000000000000000000) :=
    (br 129
    (br 116
    (br 110
    (pk 7 21 0x13efdc7499ae3f72c8c7fdce4e79464c6a3e885e9a2511d8db1d2b2c9506e7ef8dceb23eb7e8b569f90b1f4d7151a91c861cde4ae63e7a7a6daf906c3492ec6afdffe509673e36da66cd2f67ee2f9654659d549f6515249526261cf46cb369591ac089f6389fa24f9aabe1da7e6b864a8dbf231d5cbf98836cfd24da48ce57ff9538ba3ef5)
    (pk 9 25 0x1d50e2799554e49036435e761854ac2e41fee56cf90d7a1311ae720cca9f4b93bd09897adeae731e1b490b3a9f4ca9d964ac634469837fde46e8728bc8cc85d96f8731111f67d42877fe6c561cec76943d10e6355558d2b8c4da2af66357da55abd192ffa499f42a3e5557999e50f91d6f3555ecae4720c2779fa53d8894e6ac3c106db1da342f3824faca8c0f28e79a8dc9b43b0cc944c43569196188b2e1897a5dacd141b0d3d15bd8a9a4cd983aff72e45617392c31150e6deb1555665d966bb9b7b4f46e354bd796669cf5e8d502518eb438a8c41e22b0bcd04730d4bbffa48dae30aa13f307a6c157089d989d568ca70b8c67c2a3b26eaab3671b105e6df15abe2ab38c6e57bd93f6651b3c0cab835926bb27e6c6a419537cacd2df1f44fb7c98bb0d762bcf7b06f9cce35cdc9bc24fcf45937ea9730d0628eca5d3f8cf28315a5d76b2c35546a67150dc1a205d3d7b150e6571d687311921))
    (pk 9 29 0xcf18eb315ebc66196c2539eb9e4dab39304e2285afc3babf3ff4085e79329d7a1267b3cfe75af8d42b3095bee6799cfa3b8de1b50c38bff311f88ef6d663d115a5e584741e951b5b31edbcc6653fdc8d56488a3246a59df7284acb65f86593b7b6367f596751b08aa3a20ad1c9f5f9b7b89fbe6af820adf71ad883aea53a096d8d658cc9ffc1ec0d92be620f0c4792cf487a5abf5dbd9fdc45fb1af50595cc31d43f1114879e0dc1349a7c93f423729d10d75f944dc3d1159c146123d43d1af904241ee7acb7994e6a4ec83c8438bab1e784bf46dc394e810e8b310a0c75b63d792cf56d253a1d8c75d1349a9fbf98fba2089ee67569f43a0dfea05659a54e3ade7ff09bb53eea7b99cdaf340bfefdccc0f7f71d608b88c73557bcca783641e314b924959431419b))
    (br 125
    (br 110
    (pk 8 24 0xfb65339033d2b95a7c9fe387c4fb243e9116814f4afb49ea0562016c69bac76e5ea27e9e93c2102c542f9320c9f6611f3d0e8671204ac4d68c3b33b0dff03b4ad4073498e9f73869921e08cf1d9e83c3b099aa049e95a2d0492d224fb30c9a1cc74d87627f28270e4fd7f06a0893d47d2de6c273e2cc98ee7a4c5e07235f65373b56a94dba96fdef222bb903d6f28c54e427a409c19bcce13f3cc7df4da7c77cd8ec8b31c575207e96509d881a668864eeef1d4132bc89ac85ece1f079250ecf23)
    (br 164
    (pk 8 23 0x1726db0166381a56ad093286a6cca1f76b7dce3aea4197aaf5b1675ff88ee2ff9ae170f8eb09fd2c81a56bf8fa4fc2e577fd361d8ebef22d36df61bbc56265426621c688340d2398ee28117ab4dbd3f3cae2a31870bc122b4d85f3d0e9217c1005bdbfe5bc92179464724f12681458a8c95cc75fcef9b0b9163f9e2795d481713a36e024be88f61a3e8732badd0e82860c73ccf653b93e2e5fc7c2fb275c75838170fdbd59a21a2b9e17d050eb7f3)
    (pk 9 28 0x6134838ac07bad12101d942891b1a0f088f5a42cb9b20447c1f2a4dffcae2387cc9d5dcdfc3e7a0adcf2676367b08215b75695fcc2ad36c3ec9647cae7532619f084c421e711d641f024dbb9deca613d9dd7dd7f1a93d8c3e5688c5c7b8211990ad495dff3a9888e925f162ca1c72571523b89dc1e4398e7b6827c8f48ac9e4977ac83cca67cff30ce77a7f3c75b9e6c1473fa8c66c0ec341a7ccac869667ee02de5ce67038f6a15b692483437238be7a1cc3d46db3ca84fc26d750bc4b4a1f19861fff99ec35907b7ee38eb0f9aed26e5cfeee7154f873633684a1c84b2f5d5a07f304fd6c62870fbc99c2e2df54fb8e7b9dff1553807c33657415b9313c676315438ceee03a48c49e6b91c1a0f21c1149d940bc8870ba65bdb18dc1a1e1be199d5a32acbac19648c668e78a3b709c1043d49f8cb9cca6388cf60d8bdf)))
    (br 161
    (br 119
    (pk 8 24 0x2fdc4ab3d9a216197f5e0f978eb1959c5c8937f67a8a381fbf8e8eb6197fe467884def4a9fc48de20dd5e43ac759c65129e9b8ed79371f114bfdd8cfab0777d1ee76eac3e346e55d972f23788ac336c1f7dd04b31941c1fcd09cf95e1e59ae407f28b19608ca0f2490c66a203e7a2ccd3251dec679f4cf22c6de689de7992fdcc3210c93d916bc47bd1784bbeafb8de829e10a88573c07cd11e2c825e6786cd7459722aaf6519d242ff5383abc920391c92efb9e8be38c2f3d8475f621d499ca433393b4fbf649d60e725ff6fb0cdb01c7d8c3ea783f5e8b2bc8434b306e4c348b1f0877f6f96d3c27f7fc65db6abccf0707c841b53a0b34111d47b4f4163bee59de8bd7e5983e0ebb514ce68b10892fe8e4931f7d35)
    (br 164
    (pk 8 22 0xceb6fa1557a3ef913bdbd270e4fc2a9ff0881a3b38eb528c87f331f7d1f4d43515bb83e9a8f9e61f688371752330f2ea5466e29f5a19e4d02519aab4ce577ee1548b511b07bc5e633121d10d2409352484e887c7aff87b63a231dae577fc36084207b8eb70f9a9fb8f4a36eb2e4ef9a5d835121256dbaddf422430221a0478e669586e758af7667261333bb9bf1f0718e1d716770ab347ccda202c86074baf35e94213eccaa8bf4ea3e07cf33ccc7e9bb1b887c6627e68572f81ef635038eb21af)
    (br 165
    (pk 5 8 0x3c7a859b79e3e89fbc886b42182811ef35ab)
    (br 169
    (pk 8 20 0x6a7ae823d1dc3dafedd3e0e2857e9e09b104c1c340dd227f116c3dff8bfaf29c8207331bc48bc42e2038f6d3db0d80e873a0cb6d84e7c75c4f439a81c355194c361ae68a3fd238f4073ebbe962c6630f821a86f22accb6710f1b9249f07bd16d8ebc4707a7cdf0d7ba23391cfdc7a1b4ebbd78704d725f83c5e4728f196a37249a98fccee2fc1eb8bfe35699f1f50e4fa3bcc1c3b91a5340b8e0e3bc39b64977d122fc0f2b7b1467b36d7a072dbff5f9e132bceac427f7103848eb1bccd5793c24f3876e57e90dba11ab9203c386a67822381ce29ef35bfe96236cd7be85caddd3fb3f81c986f4f6903f967eb39e62427df524c63a4683c9e5c86c4d62e3b9dd41ede933a0b3fbb95)
    (pk 9 35 0x4c53cf3ce68fa0f73b9401038d516e517bb96ac747dc681753cc2ac7d58e497fc0eb70a98e07e399fe650fea2cb540a0dfdc41a538bf03f1d162eb562101ebf33c0ebee42d0403e7f29301ecd62770699e6a1af1ceada164967558f47287ad80f5519edafdd0c0799cabcb7e42d86828b6929d44b6d5da301ed83a0abf75ad19dde653834763b80e4ca213b12fece5faccdae3b56238380e37a2c866d27e27c11b4d5944359cbe41771e84fcc71c84038cc633c08531e99d3de65c86b66af410d2b0279a078f68b3c3a561fb838368ab485a0876a96adf24039350b561156d622786f78871d745623ea0f108a829f99b8c36fbcfdc6da1273d4e1d716f7be2986a03d114cf64907e796c7b3e83fe2ca763df411985f40dd45e4627ec6b11ec8c6c8321d05e6f6d269c30bec52fbbeba890bc02ef10842af2657f1668b7adc8d2dd3f0711c07f31f60b01dd1917626e57)))))
    (br 165
    (br 101
    (pk 8 23 0x1d7364ddd8a7ad37e5432b64b932ff525ff7fa8dc54dd92e333679df0bf33bf25ddf04dfadab4ef269f7b37f9a26c369fea394f6cea1141872df67568490b76f1bb7e26a64bb4baad1b7e82cd2565779f1b6fbbcae53579ceea839edb17568ce7ede4184a537cbff567ab50b0cc119811cd3561e8990b578ce6e830dca8cd9aca7381bd439f2a941a089dd8865306c34eb1d43d7fc3736cd972dcf4cf23011cf6fb3442e7418bd767fdc5bf216320179ea33c9937761a6f92b949282ea835d89edf5bfcf42edd48be48e6777b7eb611cfe1)
    (pk 9 39 0x6df6605dd4341bfbb0ccaeaed0e64f6ac866ba5c3dd28ab564f639465b29e0aaa799989ea0d7c590976bf27aed2fdd5ab41a5cb67b3395d7fdfa043d034c5c41b79928c4ce47350822b3d7e928687a472fc1966c846ebf8049e7b2ff082eb67ef5a8149054bf6fe0b0937d502799a99c3d66b896fc88c9e8904e0ba8d49eb30db9eba85dce4f4b895256686372dbcd1627a536d93c6ae2616530a16e7044530f4596de637598e4abc81ea4efc46155f81e952fcc5c72f30c0d50baab432dfa1293a286c9e8b0f44a5524a62379cf1ec24b3d8785ab4b8eb0d1277e1d73d4087a5b6688ca6f2068ac1ff842bd716687bbfe51a5d4093c3d094311b897f067c27a2d879ee2355689f048bfdd7f2fc823d05c9fff3be041ee6b9c47be0688c5585ff32137ff493290b29b8e5b194f8874849df6688c2576329fb7))
    (br 111
    (pk 6 19 0x14fe63ac49b47b21752341c531e8cd165f875993343d4597e6a334abb83c1eacc429e869a6fb8f4eb96dc42b8127ff704d960f04f998d4ba518cca710a18429e49)
    (br 94
    (pk 7 20 0x1a119b7796c171eb192cf932ffce4fffcfd7ff484ca894ee5607a116d13e73e4057fe7b98e749f8ac3494eb91dec3967b0d9f8736a775f838548e77298acf68712693c835ff36cbf262a3ebbe89f078701cacf663424926a4f0340d06ffec207b61ada47712dcd84884228358ba12838f6c3988dbfa1d2e6d95c22e9ee4a9767cee82dff26308341d249fd4ef0f)
    (br 169
    (br 113
    (pk 8 21 0x984cb69eb192a848f4502321c4a2a39f4baef263d29c668b10d7e157919614f93e9e670f3f4f6ef4454b6af248851f72ba2d3616c1e4a3337a38cfde2183b8815674745b8fe857a793588470fcd13f8a2c638ecb64dcb8cf92840ee2c28b4dbf546038a8dbe1d7e2fffe77ea1246dff33abd9fc3981b05c1f9cc45d7fccedff331ce73c63dd3d4a5193d2e94e8b18e88c95cb9338eb28d167b924434ae73d86c847ee2ba3024da7a1b0ab28d02132f1a8c950d)
    (pk 9 27 0x298f584b64f4719a0f9fc266a58d9653863a390a5d0941c6487fb86b441e77c38c29b71d06752a613a30bc1b0f4220dba343e7327a1722e8a65615539ce73766971d6832e4f23d6d41b2f253a37b09acf9cfd922b1176041c425e97b853cfdda65d0d14c1a6627bbc8ed3164fafccd6acaea1192d8a8d5be4ff38adde9b4f417d121af5de2a4cef693307842327b8361736c1ebd3dc967d022a1a4ff31623d4594e191fb8dbdb6a26c66d94e0d95408eb71c94aa8f52eb7c344fbccf62b075f98427e6339a25c6d3ffe0683d8697f846d44668b07bcc42874087a12920b79a573f70d144367a1e8112d9eefd713ae8e155f8646f15f327cc2539d186bd838a20e5c924735d3838cf83d1778361a212e493a44f839a90c1e4f5183dcce1156d8c3db6eb2e5cedf5175452b835a4a8ac9b719f06e5ceb838c93c330e03bdb8e4977))
    (pk 7 21 0x3357f675e85e273d28cfb28c5f6a928dcaad11bd88bc6269e7787b0740a06ff93dceb7e63c8d8de66e328cb6adea4329c6603d6d7e06e7a10e7af6bf8c5c4458701f7cef5721c312f3dbbc251abca673173866d99dbf3d7d936d42752b12fc463d0c4b64f0c7a9d6b5e62b119901c7b1ef952e333d5888aaa9299dbe170d))))))))
  have chunk_13 : ClosedState (140 - 7) 279 (0x40001100080000000000000000000000000000, 0x403e94042882410000000000000000000000000000) :=
    (br 147
    (br 160
    chunk_12
    (br 100
    (pk 9 27 0xcf4dff5fc46611ac2b2106c3de7e10fa31257215fd669bfdcbcfee493b77e9f35d52114ebcccdac90faca67df737d7dd02bb4f99de61eefb422487a7b79870d64914d6dfabb50afbbbee92a42b1ddf09adbb96983291d14099ece11a9da435cff68b6e3a7fc84235e10d65b33889c7084ebf5a53ef2495db75dec84f5991ca3a4378e9acaf6d875725d83f3b06bcfdf285247923bcda53e4c13c6573d90946bacdaa8b6a91f4541ecd6707a1ae22ee33e119de596cfd8ca2e0ab92fd3d8d6bb3f41e35e9943853e320dfa6947eb08ea0dcb2b090dbb7985fa3ae5574aee73da0d6cdf9f34d28b66b19889a67269bb9465e088e3ee7f4bbc6765698dbf21ac5cf2b63285c379a2d8ff96d3c3764948e35a5e08ca5821c2a29743988daad9852d767b1f2880f1f2d82b1f9043e13c2ffa055d66ad88c314ba62dbd94748ef78e723abad34fa59deecef971dccb9e1ffafbb61b30af74649f3589fbb871cc61b26169ddbed2e310e6172f165fa86df94de53e174087a889943e3119b7)
    (br 178
    (br 126
    (pk 6 16 0x599653f5f2629d06cb85659ce497141b9477ccd332991474ca1b39e32a0c5b49842e3e0d3f3397289acb0a2e0dd8863d2c96f8e77)
    (br 111
    (pk 4 12 0x9dd41b3b0fb495d523314226ec642eaf)
    (br 165
    (pk 4 7 0x6617417987ae232bb)
    (br 186
    (br 82
    (pk 6 17 0x176e5b29f6fc3f3899876be172cf969977a4d36eb1b39fb9bb0eb5ac576f318f68d341b2af8eaeccee2cf2cefcc2fc8e305ec4b315b0975f3b4d6672d8ccee31b34b839a5)
    (pk 9 23 0x6b33832d992f3dc4ee0d8f6c99f763314237ba34ece12cd76f377a1ca83db2c9f1ac71fc87affacce39b77631b441b8731f7db2258b99e5b511aca8a7334707a30d98731579e7a1cb679a9ca3bab2cef5f3bcc416d2ecc1374a133b715d82f5f694755625ffcede6725b2e786b1e96bed588e92cb765e42e1af4897ff3cf7447bb087cfb24b0f5665565eeb2ec75dccf4a5925c14bed4df1bfc41ed995f421dbb79b21ac1bf33287e4ba4b2f228d9656d84951b2ce28d95b047cfb25350e133de5da0f51de65baf8f6df57d2ed25b5dbcc946b53966cb1eccc53bba0fee3ceedde3a3ceec6c67d7f9615962587e1cda69777ee8f666af33b499f7f93b3da222b33f8b8d06fcaa50eaf87aefaffd94718929bb05b4d303dbb2bc3de23fe7bb372de4b615af79d0896660d79ebb5099c86df2492d4e35cf4f85bf30c453e871d06d0fe4cfe229ccddf68d913eb2d3769acca67d23107ef363779248617d68dc696d555f75fe1eee83d3387e2aef54a0d68da659c2e34b463669f23133ffee2dd2dd7c4b82974f))
    (pk 8 28 0x5881d8d87a818cbbf6761ac76fedd4b8cc24e56fb3dde9efb3955cd3e468da6c241ad8b6db19e12f2d3dfb39a77696771ad956963729b7e81b4da542493be7ac4285955f06db61ad9d16573b6606ecf0856cff33756c65330a835bec964fe8b2ac41e994486d1ca21acdb0fc573de61b538556497fc35fa71bb2946b585061f8a8cf3ea5e4259ba25d7d426745b089287ed6cb90f4dbdbe6582699f6566dbc86b5b21d9d9f761adf79ed2376fdba8315048be5ad3b1d3688e961d1b05d28d4bfef2caf304adaec66b2f8d91e66b4391dba772d8f2fbb2e550a7d8cf65b77d0b95c3986b637dbb5cfa43fcf2cc10f3b14185f1bbbaf0dfd3144a8cc68d5e32df7969aec242fe94b013a6f29704ee720ce975f31)))))
    (br 111
    (pk 6 25 0x2bedf099653d4192a7a4d065953a5fa2b2cee3139fbb9374aced326e8f8904a59b413dd2bacc975d04a7adf418b9a77650d7862663ead87acd)
    (br 94
    (br 196
    (pk 9 30 0xf3591b6d6847d10bc86a5dde591aebcb52d8f663359cb7c0d5485c1bef36d94bb120d7655eee0fd33868ec1e53bd725358850eaf4187edf9f0498952e71f00ddfafb1a85a43995c59212d46e37b3facb8e1a57db6419061fcfd0d12ce139d24d657c699f17ff96c4f8f5de1cde586ec1ccaf9d19b686b1279f113f7659696f8cd8483e2bb24b3b31b3d127fc8dbef1b6c2671f9b4368e4a11d436511256327f4996bc35bb9ff31074d659c234d9bb38d7cee312a738f9304dec3af2ca41947186b3af213df28999beee1363bbb24f84d8cd6472b8c8cc4b3ddd877fe812def28b150d194267b3ea49bec7bf17a6b796fc621cc968b12130264baf57c85076502b63d9b6671906a5dbe3f098fa79643f03dbf9a52f7d2e310fd682b5b1b63267c21f5d84d3e6d1586cce4abb472f)
    (pk 8 25 0x632744f5d0209cf8b7c18e5e3671b94fbe9a041b570fc34d62a8b779cb7fcb7a2e7a4f6b4940ddf0984c27a75ae772b4bbe8b21e830b93d59298dbed33b4b4c83f24c3e9329b95029e87e279cb9e89478a58d34f8b3cdba1cdc7ff5f3bc4cc46ed7ddc4f7ae478703c94eedd2a299ba1bb26b5b0e807eb28f456d3d2e53e1eb7476be77151905cd677b288e62247b6fb9c4b5b6e8f826775b29bcaa53e39098687d3d438beec1b1ad761f76b7de9d066dab4ff9a64bef37ca17123bf4a76319876ec4be5a0b1afa49d934c7cb3ceb62d9bf793da7ae70fdcb270e9f3beaa099d77af0424f2bbbe94e333b8a735d90f9b62efcc1a04391f873ce056c83fde53d7976ee3334e04762ec98e5021f92e1c24ed772efa390f8ed69ba94622f6d))
    (br 110
    (pk 0 0 0x0)
    (br 116
    (pk 7 20 0x4f9ac3ceeb127631144ac82a1fdc8e1dff8c46c0de9cb8dbcd3a3024163837c701f776e987930fc864ed522b5e9b75e3d735e903ee497688f3daf9a7be1a7ff9ebb5bf6619d6a943e69b8eb1276541f2f)
    (br 88
    (pk 9 29 0x1aec8b1a29f4b85ef2e35dba6b616cbeec171d5767a971cc0e79a544f7bf3f85f0e699981d4b19aecaecf64d335c1599a62f3d85f647599a542ad2e154759927d382f4b32869f7bee0b7c9db75a7a27686ed1d1156c669f71c622a944b592393c36358c54493c435a1ffe02e42ffac82e1b568adfa63b7c0595c1eed2766dcfef4e870e64f35e91a62d95414baf5080b8b79fe0a1da68bf45462b3710bca365255effa85c76fa9cd35d88e132ed5d8e088437af249b784727c42656cb349774cd5d9ecca2f1f1b78d6108eda5875dad371d8c9a5f7287c3b060e9b6e3d9ad27a2ee731b4c3f5d20f91a6876fc5f45674967fe036e396a1f759cc5296635424edff1d68769248ab8884c56c0bd1df1456ecc12215381898e09245442df5b4b7ffeebe1db5f4195da43ea12f6699)
    (pk 9 34 0x4920b758c7583c923297c9d95cd709b3bc8979ae2339984eed167e84ebe6bb8aed422f24e9ad921d630ec1bbe96f772cd2b9ae335da2dcfcaea2ce4491f14dbba53c942ba26fc929b1bbec41f647241e348b35d449d94f64726db1a042f9ee0ad9243ed208b9067a25d982e3e3760a0d1145a8ac788c8ced30f8e6ec258964e0a1d8c2ebb71c56b6486cbc3da5aba94ed493bc2e835dabae7e107b5afbce90a2ce4907decacd0e835d9287371690f99a385ee99ed3d822b00f2f831649b2c05f43ed60898435f2a312be138237498d8820f10a224da4b3ba171599e0cf3ca976309b4caf9bdbf444629715cf409c1008ad5ba6699a4c6be334b8ecafd7464f2532df7617a09b6723daba323e4169a52c87c649dabad319e6906cb15b58bb1982172bb0e1cdc771599ecb5954b87c66cd18b492bb82134d2d8d06d2beefdc5566a14394e0cf051f3f86d76e39b63b6447889a672b2c941e6b)))))))))
    (br 125
    (pk 0 0 0x0)
    (br 171
    (pk 0 0 0x0)
    (br 129
    (pk 8 33 0x1968759aec75064c7b41afc5fab87a27aba5bb7a1b2f369276656fc1a49252bbba2daed2e6729c728359b7e1f695b925ba4bfa230c79eb31bfd87bcf63b21cc9d80b1ed0d8a19f67ec1ed74084624471b29c95e6dd9f28487cf6e88ca81a2ebac2fd75e11758435d61719cf0e6c50f87a336e928a4b65fb4ffc27d7e12035758d87572cec33f5089ae364da336e94eaf7e87c1e97250bc16992ac424bc3)
    (br 165
    (pk 0 0 0x0)
    (br 113
    (pk 0 0 0x0)
    (br 135
    (br 160
    (pk 8 29 0x570b86a062d0ec75aef4d842fb560104eeef4f7e0dc584a1d6e5f94c54674b8559b7bf77128d68dceb12793d0d5e92aefa84d75fb037c696b1c57a63dd981b5a10f7e030360663d59d4040958e0f29c374d5c2fd7a1cbf096bedca379937f632122acf692133dc7c51776e92094357ad37608976cffb24ab4a606cbb086c0e4c2eebedf342a2ecabab9d3e4ceed2f20dd10475126ffddadc1edf7995e15bb445ff239fbade6e30a9a59e4e7a1a835c79e6fe6de90c47086bf4cffa2cffa2f4d0eb721d88863523927081e497ea057a12d26f8b32b766aa15f88177132d49da7dd5841ca179a2ca69f27631d12134d16ae3cc6ebcaf26bfd6e070d055d442f2a70db888c2451c5e2d9)
    (pk 8 26 0x2399fa64f12da65d650d9bd6215e8afbb2a34d6d765ecd096d3cf2eb10ee95e2b161e80ff2bfb2679e77639152e423a18730a7a2e6980c3d8d8840334e7a1a511cc2a5f892476e0f446a12eb26965ba5f83c6ecfe9eb0b8dda0ce296cd10a5d24232f772018731685cced312376c866dbd96e9db5a572190b4b8e50601ad99dce2f33c84bb230689f3e176994f481e84ee884964097e1cd5ee7047bfda3907e42a9338079e139e8c96e4d3ec5ccf5d62dc5))
    (pk 0 0 0x0))))))))
  have chunk_14 : ClosedState (140 - 7) 279 (0x10060001900000000000000000000000000000000, 0x401494042086490000000000000000000000000000) :=
    (br 126
    (br 162
    (pk 9 33 0x50fb492544db2cc0e49511b9b6bfda49e746a59db9679fec63976e1d6da0c250fe628abd0e3557d67fa2c2accc44f293a82bcc3557a6966534db196364b3b713cdcb57d03ef4dbfc6d9d659e7f846f24e5fa7039fa055975f572ad666553c906b4d59ed41355148a94d18b4d453c0316536abbd049bd535c5d51614ea14d35a6e226f34fb467172d66017513e9aafada31de8c5e6e7715ff0211b4a8a26e7798160ba1dab555d33a340c3fd858fa7b676f23705c06056debf87d86516d193f1493c7446b113719114dc6177511868e3baa0de6b3131c73fe0b12910699fe0e397c5232eb9d6263aab554528604afe532d930b681e194dc475078d4d5990da6171195800d1c75925066dabc1a59f1c28148cda4f0c60555a5d554522602c23916373ac45663a8c4e61b79d07dca327e0ff1534320225020d59ad1aab10615c41a97566aaabd44e441893148b198c491a8c47544b90ff40aa40613b106b4cac2180f9c63d31d8db0c55c92354ba3a02c141a463d)
    (br 98
    (br 99
    (pk 7 22 0x2f48d3a7b8eb196b20f67ad92817a31971cea8e41a192e22b8eea123ac970f59ad10d8ce623b96c53506307e669a281e23865f2d452196dce6b36e0558eb23a0c62e2cf59127713dfa81238cfd8a596469cc83238ddd4f92231f50ee23540e3)
    (pk 9 29 0x1da53532d2e248d5a307946218b94de508da6b3fc1ee39b24134fd5a171b91e3ee0d50b889cce847a42af97d42ff4e8a2396c69bfc12b3f48f15f9954e29e02d5f4659cb50a9be65fe1c8175b1f2abea9715e9a8748f10167a34f13ebe8cfc6d2448de697188c90c9f9e0b95590c6a31e2cf4894d52b23a833db9c76c06e39c455ad4470255aa68cb3fd2eb890c8e27cb67f5f215d86c2ea314b9ee325566bc56e4fc669d9813a5d3dc1232d9fee74fdc48e3a701eee02f3ca1195fd0e0d0be02c8d0ab4ba4369b47d48b2fea5221d80fd3691b74d71dce0780c5f83e0c2ad9e2e3b52ee3afdcac5d4385f488342af19a5ceed0ee7a5eccea9f0225c1223556bf57855ad192e8cb0540b17edb9e09cff63ea1ef9e1f6185593ddbea566f315cc336c061a9b84597514ea1d226194de5abd9e1f17265b6acff28dc70959a450e43e205ce848c94c5bd30f88c371cbcdda02ed1accc35919f872c369a44dbc7564060bf2c6dc533d468702e8f4d38b3c0323f6f77fd))
    (br 100
    (pk 8 23 0x1ee4b98fd423922cadbc48c97433488727f0f5c56ce2fd4fd453ae161c595a67bf683d30be2b6a2a06561552b1e87594035143b85e325cb62b012be8b7d7ec1eb1a0a44e655b58e99fbf568c3d6d4e36646a293f21ab5f752755179cea564b8abb9c431e9d4e9c4701905b0c1e51f2de6792d291548c931c989111ba92ee37dc2674e4b80c8e11d98954d1206124fd457facdf70208db4230acc89634b9e5eea941d34750ae9ae53d925b28d66a2e21dc4b88abd60748abd455501e053998e09bfc74caaa9738b83a8121d4a849f92aa06a299f96c2ed2fb755689b0b0955691cf)
    (br 190
    (pk 6 24 0x1a469130cdb26319a9d0d73fd8a5ed11c86c956fa86b5153f4526241ab6ab0f7a9b308cf64803e7cf206fb2449a7a1f2f475dcbdcff578ed94b1af32d9e4805022b)
    (br 78
    (pk 6 18 0x76aa54d2d4174864fd6246b3de5d46784f55346e67f1690791a91ad22eaa29599cbe603f38563b)
    (br 88
    (pk 6 33 0x2fb88e592832349550ed275cb2389fcaa2fb51486616b6389d5c836ccfcefdbe9cb2254db99e524fc3b0087758b8e4fd3d2e5b238e9c86e726548be72bcd5611b29e489f7fb6aed09)
    (br 116
    (pk 7 24 0x523a75887663446aa8ac5348d22971908c7c01ac53d5598d15aab9e11ac42aca30aad34cb71633290595a8a9eb96da9d33eff0939e8616bcaa2a466552843eed243cf554f24cada804b14f18a8a9eb8ee5abd22da08c6b44caee43b71c86e22b00beecc263d)
    (br 84
    (pk 7 22 0xa9a1fd2498e075ab8ee5b3eeed00b9cca97568d550ec1d28d62e38cbc4ee32d1129128b3ff3c5afe8c7b467e9d78add868e091d930a23d1227cb8afa6792a97eb9cac67891aae558c7cff1571dcb0eccaedaac0733f8baa45b56629)
    (br 85
    (pk 7 17 0xe8c6748d86ea013c946b32e471c874c8124c46059220ea9189fa57489b54d095aabc05d93d85a91a84652e31f24b958da541502c32debbd6312d4244cf28ea29cc555e4560b016155452fab5629169a79cf55e7acb)
    (br 110
    (pk 7 27 0x1311ba891136388cd562775e9d75534e5a8c725f76d84755acc8e31f8e25e8b4cdb3691a235891d675f4919e8c89063893a75c3e0e51099dc65237db71c3a654d12af36cba135a966158c77c92e4db12517728a38755cb3af04838c76d190e8dbd5870fda31035133ac702ce7a9)
    (pk 9 28 0x76ef4cfecff00cad9fed2fb9109baefb65ee33a5ed3ee57d9f9eb1de4454d4ad470aa1594bd717f2a265f43a47b14f0240e76de43addd8eb513d3f16cc7b3738eae759ad47d2301756ccf694ba1c986ad32491af5b3c54643e4f485db83f553b891b78dce197f5ce462d5b507048b7a6a4a5d3f46e2350a0c2376dcf9e0f13dc925f9601906298704d962db975e1c8a8dce4acb7aec2b771d2e1aa492f0e4ce5d566d41fa89723133ec8aa2b4d55b1b9c563b8b02aafea9e15a737db794bac6077ae75b118e46755a8a56612da33c98b5230a7a99d8cda308fc98d19e743d6585a9d491dbd3de56e477ad68ebc1d2a26017d96a497973eeb15ac7a684f96119679562e5bed452b71c6d0709f6d4916e3bd6356928c1e2bd7a5ab18a4b6cff15ecd6e42c6a9eb0dcb33e47f44e0f69039d0beb2c24c45babe4553f91d2e897b3f59240fbada8555823910393f23a1e0c4ff5c625691c47b72460cb6aadeb9a97f93d6390b03b1b9d2eaab2d9c9189d38019d23b4b1b4dd552e70d4748c5a83a85558c73c4ba0e44ee03af41e74b6a1578c7960cb024984dd44637ad22aa46247630abb2c2fd1)))))))))))
    (br 110
    (pk 8 24 0x598c46d977d8875ee5a1d228101af1e88c4484db46de705658899b813ad48a32e8736d224636fafc53ed281a36f97d9915eda2674a68b3a23a02c9709696f94d8c77964672c5528f1c869103857131cdb53433f3690e673ca292519c95086a6d50cbab30f9f68e510a28f9615a18db59d7b8e72e053ceaa2f5c4e1a68ea23528fb413d528a6768221422f5321b7c6bca3ce513ecde270df96e700c4674811d2ce8d937cdfb20111a8a0894dce1b80dc736ddca7ad32b2bd64b223bee35092d403251bc4a75874c8951f3ddc3a4a120761ceb8cb8e4da181c06d32bc2a8b0c518f947196d4c353102c092423832cf1477e72d)
    (br 98
    (br 123
    (pk 9 23 0x47e2598e74e997b03152447c17e04c7f6694d804aefb3b7be37ecc0661d34721bf5a5e9c94eb803263914da69b1f54561df37fec7e8a807035b95ca67b83d023eefa469bf8c5c53846279108c06870a40b62a9a00b0b5b728a711efa05b43beab9db0bf386a4c39272be6c46d273873a4ede98061f47ce8d26f80c4ee711d99f2502818984769b9cf92c5dfcf79d137c539d3dc2fb3c1e8198b45a54d0ee3009dbf60e9b8f8747d6fb0b00b9d65b683b87dc8737b64a90f66e5bb37391a171d0de6cc31f0d39b76f25236cdce023493896338931b4b61193090bb9fccb4489cb78dced85c57a69ee1f691b6e5844e591f095ac33db1d30a9a01878019383fecb71b8e41dbdcbd3b64b35345fdb90f85c466d1801b48dff4a3598a7322d40b8ad184fe28f8e710f5b953ec3750f11680b4aa228c6ad2252db7c6a6e2d72c4b446de1129daf348b75eee7bef5)
    (br 94
    (pk 6 27 0x4761569efca53489224dbe12a767fb191a3a57c59d4d4170d188058edebbeb4831bd5957d111d5c8c8623fd83519230b81b7a3aefaaf48a85e64351e281)
    (br 117
    (pk 9 26 0x165948496a91233ed8c5df417c5fe43f2ecb5b57d29063cb9b165b95422314b6bcb5f97f967e265c018ca5c6ead7685f068ab08c12273e5ad95f36fb6da9cb02e5d3b56ac7d4290a19708a0cae0f2ff7bb4c5a1d6a15b234395f449d45597ffd8354e00d4e9b5eb3fc8e46b2fb39602c48b7dc93f7685a97b6fa1d60be5b460141b9cb46b50ec69fca6cc82c2307dfe2eb2ecbe5846a70168348ace6f306abe9483ee06a8c9741a2ac2317023eab6c2c7d34feb2830ff00bed7f54d9897ea2d56bec2abed85e6c9b2dafcb50a45b451cb36835f6521779a44be85b67ecaa1ca4682c74e874ba725df46272c645f56e1f2a397ca0f34fe155a6116ff29117ca0f06acb0ccdacfc5f44d7a6a537ed8538ced5af5aac11d340f155063919796186e14babedcfcb53b3b29aea0f41b9cbea5f7c03c07f618b4c227932188f81f8607b7e5dce2d811cb12da80b1d396f1ba5d25ecd64c66a17c3782d028357b3b6fd1)
    (br 119
    (pk 7 23 0x171c71f07cdd6ddbc941e9740c7c4c248d7d85c92bd633f6dd2f221bfdb11ce45fef73e4ae9ced73f2bcd1bb9632cce424b343e23214e2f060ba45167448948464cb43a22a0c64a329e1c83a68bf5e9c6cc1c4703cbf1f4baf4c3af5ba0c9138e52e50a5be2e26cfb8558490d4e09633a4198c5fa8463775a694d02cf4e470170e534913b16118a437ea5bcb)
    (br 116
    (pk 8 29 0x755fc758c29e24636f1c17fec2ad02336e274181fe39468eb2c6a71ef407f1fbea8d9b8ea1534a7691a8a89d2ef11d375d79c6c9658c8c71234a11cbef98cda22ea0d85846d991acbafa3a919d78eafa171f938cfb172dc22e275af2937d4ce3653f132f4e5a3e62bde673f82cd3756f919cbad08db4b34f2bc4eee4765cebca18c0cd90207f5368224f08fd4465327d346aaf11e8bb786a4aaf5163e224cb82fe65f41729a045f7cb82c3b76f2dd28a6a32f62d2e269b578ea8dfe15a9b139d18fa6df2a9a376187da60107797ad9aff0b9296902474594d5383ee51bb792a5ce3f105f93f8d55ea22d1d57da29c4bff8f67e1f7d51c8d08ebeaab1d0f65239efa3545a9ab3f4da88b4551c723d988ee38e8e46e830f5342aa5c924a5194eb3f43)
    (br 178
    (pk 8 23 0xf2019d54a6dce1fe291f5df54d40c2ffb5cea972a0cb5148ed997f8b854d9f685572929035b59fb9cb45316bfa6c9febfc46d346555fabc7bbae7a73ae7d2385ad996b9ddf4e51701fcb39655df496ab2064c01a5cbdb4d95d5a0f24acaff7e8b4949fbbe91c4f514e7ba6c9e755fa44539ee2d207ca9b5c84f4d0b65d5fdce2fecfddf5b45397f96a6d4d396b35083d4d234529e23b2a85c2defbe639622b18787d832392d13c8c916a751df)
    (pk 8 24 0xbf12fd4a5523a477da2d22171df446a9ecc8ec7f663474eaad7facb4babd54b1c0c022b803975343ad37e8c5df5c90a9923f503df7f6c97c30a475ecc8edb0580cbb382c626d16705ef98c8ecaa07a7a44fbefa0cbbfe046eb1753522298b786030a5465a094bba931c903d66a77adfa430b97fa484f752cf7d7ec6e729a392e4c475a89322bd34d8c643e53738255cb421c0b6852974af1ce588ba635fe397031cc16bf4ba634da23d967eb4fe71e0453797f6ce3ad45fa182f22489d77d17c724e599d83d1d1d66c6e5a224e66d8171cbfd2567e5ffbe17cb3f590d55afcb2c5596a392519d44de902132253424a36945967225a0e3f462da3a46b9df6260f5fe1db8eb2c2f90d5584bbe8862e2fc1fcc3961e037ac86816760903b7da52e85571d55b3b9118ac92bbed1)))))))
    (br 94
    (br 101
    (pk 4 7 0x6d264331fde112b0f5513a807ce97)
    (br 123
    (pk 8 21 0x15ec6e703aa7b31abd74502435eaf4e8dc724bb5e32b464a15a254db2a11936f09650dcfd4390e55eee7a9d4495a23f72536921afce49f2502da6994fdf423292cdbec676d422391309f6ea25cea9173ec242aefadae7e2459059d38e12197ec6bd509b5ce7391fb93a8eb1af53fc4f1d639bfdf45937a20bbae29d5df45142ebcfcb6fb219d610b9c930e89917865cb19bff61d8131f12cd169a7aee4ac2fc649400c98c97af769d68edf427cfd432b23eefa29007220ff1158c6d17dc0c51b23ac0329c8e5ef53af3bbe8a4b2dab5)
    (br 99
    (pk 7 23 0xc84fb21bc38eb9ee74641113bbeb896a6a4631a40c8bb2e48dec91648cfd837d8c54217bd2c6aa0e8d9246ced6421ec4e8cbbeb89aa7a175ffc696604b19b3d390f06b2419d5feefae221e0c8ba9b2c566060b2ccbe6929a18697e5912af)
    (pk 9 27 0x13ee8b71bd878b48a8452724621fe469d45914e27aa0e5f15a41f5ea986a95c4439d324b8578735fd77d230cc08245c40e28a74ffb1d5fa468e59f9b50cf21708d4eaadf7ce1aac9b793f0f91646efaea53a8a1750825cee352eb22b2c4fba14bacf9c526d0eaa035faa17d97fd522635c48653738ac2313f24be2564be857d6d2736d475af7ca7b6917721759f8bea8555d7829137e472321237a790fa97e910de9fa0cb91e48fb8e6cf51077a3a352fd3d22e73acdb6a63d689e560753fecf6996aac27baac7ecdf5ccd9c59527f25e8a1db276db57393faa827fda9db521af532cc77396a5eb155e5ab7d363521aabeb666fb1a08ce98fb92b5e7a95a7211cdb6ada1d3a88eca8a11f9416dad49c58cdbc314d48c67a94df64322c23eae243aa85ec59b53c47fa1a3f5655e078f8c86b07d497e44af82c565f43dd6464c5a6b9d06f3d5dca445682cea1f97cc6c0c537f41aeafb218ad362e0fd83371ef8dbe97352447d167ec7dc9f8c908a3bd58a21a9c6d8a706c34709117237db174862faeae248a7a5ebc9e1))))
    (pk 9 25 0x1c72722f5afbbbe87524c30e29ca57a0708e775b875e44524f538053989cc1d020e932b2f4ee8114adc9e3bfac0e49aab6f07c2b21ceac4979b4f5849a0452d3008ab14e3afd452edee73239b78acb2c29159fbd6bd7db5569ed550e6a0edba5d8abd150b75391de45277b2a16de07610e8d43aef0e569d392e4bfd804778715679efab62737500cae017ac8e2a874a56492fcb18d492f7a9291cef44f2011dc9281cf7c21f61b3b00c9b495cb44bac8dc0316f53a88cae7ba1fc8aa469a0ec3a8965448f6ebd287ca7a0076e47e58356381c3eb75fe5a93c8e91c224e2a043bdf456bb96d9964465b57db738f2e76b1a57d351d77d538be88e2f965ce647197168875cd81c8b6299dd113c46a703b6b4228ca71d45aff1d39a7f3b8d5df48e520dadbc75df452a75125fb608ecf10adb7711589a0fec3ed34ba1875e458a232dba9dc86ac92b94614f8a0353586e24b9d149868fcb25c4329d4d9b593bc090656f50f8b81db726e25b9c91d86d37925e6c522dce586975350c8b2de891a04431777d5325c9724e2928d51629d074d71c2bf)))))
  have chunk_15 : ClosedState (140 - 7) 279 (0x10060001108000000000000000000000000000000, 0x40149404a882490000000000000000000000000000) :=
    (br 126
    (br 110
    (br 101
    (pk 7 16 0xb396879a2316a7aa1016d7393d486393a62b959a43d3d3235ce49bca9fd0e7db72566aa1f34c33d522821d2d5d8747d3d518c7396577acc9d7d39eeb29eaecdc87c4fe2d9d2354898e59a5a8b5448e6b8d702efb8c766bb7aecf5d7abb7a712a2155a8d4d7b9d4f43ee733b4b67c715f87c6f5d9ee51a7dd724464dacd054f41302a9738ab)
    (pk 9 26 0x51caa41f2d118ac0aa359510b5eb369b65cb34dc7d00d4d11966887da6692d28ec94d626dbec5ad3676565f76d2fbc444e24e86a1de3f11c70184ff864f57636803431f4462b5345a32522f5f1d7dc4ed30f84d98db711a375c515e8c6a0456c3e389219b443888e5661aa38ebc70a75ceadb3786a134883c86bb0eca68512811b57aa11d31c75bd681536cc0fcd11cf70f8eb1b9cb67c5e9b8245b6c735e3acd05c472553eaed24fc54ed93d52b173a459a692d016aa98ec6fb750fa08acc944562d23887dbd22b36b945a61f11a04da378a336aec13021b8e56ca2d35a6740cbbb6d976eb8866d6b8c72d805449f89aab0e85ea0d180d862b00ae9d3e1f1d2d0dd8671dd4e48cb157acc30fbf1074ac07dc56f5d5ddc8e73fc33f2e58cea8ecd511687ccafc018a60182a9a3eac552e759a8586d2744608ceb9cb413d4ea69753a7254d378518d44a19025344946cdce6769694d3dbe9b5d5029e11a1cf8ede68dd71226ad787033f36d998d5f74ba3c9e585a3ab32a1d3857db3d7443e159a80b75af))
    (br 108
    (br 183
    (pk 8 25 0x33443dd932ed6c9ea92c74ab4e5cf99f3d15f4dce07f50498ee28167afc4f56ad40f13918a2892dabe66fe9ec55a65aa053d278e7d730c239f75154f4c6b9e095586e2b73806294449eac9cf5da09ed9a2b64a2ba968afe35db8bd734e98cd13963e12fd04ddd35115fe262a65516e1dbac46f6f4f8134d0f0994de50194d4f04b89d385aedb37381dabcf402c9e4f8938951969e79d43fd52ed231452789910a1596a02d0e0ae9a371187d3e2481e7303efa672b48dc56812d17ee4a7a0e151589b9c525fa444600bac90ad300d3e752d0032af6678b4f5f15969a6a8852bd87af)
    (pk 8 24 0x5f8912035f735c1355a1cb56d49e9f15c6e09324f02f135c0354b1d353d21eaa2869ac717f68c0940d7c05b9c9e67f8527d5fe5815ee07abe0302b96bf2b4bd5721646d92f59fe573fa8170c69cf8f9225ed7ccff5be68253ec31b91127f979e3d84d99cfa61bf113f7a913d89dc5a6e776f5983cdb346142bb6c725401b963f765e9eb017396caacbf265140342192a2d8f93c2601b48c82405c53e2dd99d47c2968d39f17a9e75c522348a1cc68576a6ebee23acc52d2c65a598abd97bcbaf0b400c49efd41ee7636938e98aedbc36f01b5c63dba7a1f04cf85593e0559444dcf62a3936f760e1ec9d113e0ef5d554bac2e39b63202c521588d9a199f73898b511055bd922816de9ec3bd61f1527b8c1))
    (br 98
    (br 94
    (pk 8 26 0x39ff4deecb60ba6580dbad7f594f446e2276913ffba637843bfda55f43ecff72d42273697ed3ea2a5ce346ad6988cddd709cb698488c6f0dd5c1eb274b3439b688bccb6e21251a84bf2a4fb0c4e0188d5a3966e4da42bc432da65d8fa8a996eb89ea93ccbfe5a6588f193e4ff5c52f400ff5d5b67511d7eb2e79f2847c99fe32b4e80b1557cc69e27f1813f576003bd37265de29b4cfeeb98ae49fb33f3b61db259232cea413a4afbd475c26daf84f1ad4afb15a6e3442bf7aae2b9394c02d1a752b8447527ee566f30f8bf2a79f109d5275222b87b199)
    (br 100
    (pk 7 23 0x39632717295925b66c52454679239f8a7d453905da6ea2df403397558488c48c0e90f0e7f4d24fc0bcfabacb889ff53a9907d57592308ea4edc50e5a4b69a0af451738f2898b457e769bb0afa657018ebb5f60f3dd03ea1f5db9c2b9cf2902e58ce28726e76e32ffb461c93002721f131d864b42ef0c5c0880c134d16b1e92ff792235b)
    (br 82
    (pk 8 30 0x5336f5da7c3aa302e5bdc77ebec17264f5bbd416396b6375fc9e518ab2061cbb0fa0327a7c4c47661f42e8730ff788e96c6e1ff6593f00c7d3b6bfab5da5145c024f2cb0656e0fbd964fbd7e887d3fbd395bc40f76d0fd4bb715971dfb058bb5bb33185fec5971f723a682e6db0d3efb078988df6cb2f96e3bb5fa07a1d08755df2bedacb13d3439812d44c0b03e438116fd34fa9a4ffd93c0591a2623dd629a329feaad11bb4a6171309d9805d14b65a19d211b769f631f4022d6911f6f0ed12b4758dbac3e262376f0c96acc9e2cceba85d6cea5743f10ed10aeb66e5663a0f590f9c7bb5ba04a30b8de2a8607e188643d961f53cdebe18d4f065abf7fb6a97474eb3f0b7d76282da68167ea188d65a8f98277669b26e5ebbeca682ff61b243d42a251f2cb3fae22391)
    (pk 8 23 0x17672a7af6011f5a457d3488afce3af8d8a13508dd6779c11408867d1c6ede55805a44e50fe9c8a6a30dcabcf49ee2976d2019b8b83b39f899349c74d7659b4f6f09a8cb30f176e7b38739cc9ce03aac3ccf72d6f6edbada40fd37db21c87fa324e6bfd8e7cf31da74ed8fa011ee032ffc65b17196959a69ca9eaed037dd98045c3b27bdbc21d9d355f49e4e6c679966408bbd98d628c8dd424e6b6690acf46c979939b19d386ed3f94d2dfdb09e90f961be96a3769b491eed116327319974b7d17f809e674e3aa298cf3171be9739a56cb4afae728d3ecfbaab4bac569b19ce2eb291534433e918b357acacb69a45edc5a44732232732b7158d7fd175))))
    (br 84
    (pk 7 24 0x309b90789d65a40305dd44654e23b1fa55227437156b8b57efacd3a1142b571a912235fd6519ba84d2bf26698a9a8a11302093f4add837757da22815d8b6564a9bd576246dcf0dc5d7e757240bdea7d22018c9b56a0e00b9db5f343a08071344f64f)
    (pk 9 39 0x5d9aaa53ed30089a8ae74cb192aac74e6383a4fdc69b6b1bb0dc5ee1f46e59d75487b61f37016f343abd5f15c9f8c544e36c065fcedd9331c08374fdcec514d5618d3ef7885bbb6d0ad6a88b664bbd3cf026ae8171138ac55a613d276cafa4448ad49e2a01abea24da50376139f458a7b4806a28179e79939fdb6a650089000ea73dbac4ec53d8aa1d455f7aee2e515933c9738055e66ad8b94d28a79b7b898e33da2f53cdbc3ec37131c64f62b04319aa7acfcc72d06e3a173b6c675d522b0166d246880632092aaade79e36fae13da8b4d75b8c767c08645f5960e34f88eaece3b53c931cc68638a9d3cd6776e2d33b407343ab46cae7334cd3a1773d482522aae88b7020dc4e3dc23f68be980898b3273e5b7396857bb48a0552013b45c5b262d32b9caca9cf5f876f37bd27b18ccf42a0f04ac8062aafe785f5966d5562d4f55516d85a9a65e50b6d197a2da91c6b4ed8c8069e1c6b4edb4c640340a7817d416a7ac55a54352e2af57faacd45220f95232e700deb73981c57cfc2af72d9dcf1687b8b54d0ba889b18ca73e5410af69d5e4863f571650db5279263a88984f982a5a31e9afd5931bb523)))))
    (br 161
    (br 167
    (pk 9 32 0x3955c3a9fbb50329df9276d8abb0f7d9d56f0ff3d811a29358a5f03eb4b1c36765330c061b8e748ea53a2c9fa894d5a9961f43fdad21efd413aebf8aef6c5230e81e464fc0e0dc8da51a019d73de9a08d1a3b03dea31d42cec72b12373c037e94c0f3a11c9aef48c5cf8115e9a14f3eb43b1497a238f54d4cb29c8c1ebdd48742e6c463c3aa4da5bcae0a17c9b48cf7ad5e4cd7412ee888d3516a1463fd8f4a9236b43af60f59e1f5371419dd88c6e577db4a3f6f17a472bbf73f9ced7290e259d9dbf48a4dbc260329a9b9a2b863d361d522945bccbf2a73c2332413d467ae59a01b497e5bc7253267d94d7b86b9e8e4394529b5263bab9c5f9a8a6a38f5eed275c4732c43938fc61d19b4bec240e289d2cc068f03b9c1ee926814162b1eeb07be3a695a1e6d148f6462a71e690f7a07c794df4607e18f6ead3660907806d266e7b7)
    (br 163
    (pk 7 20 0xa23ac1e4ff05ee345a7fc387f89a7a0bf8fd3ba7f57cdc37d2cc68ebcb36d3a438df09d72886f851c4ff3183c7d3a45cf6dcf6e61c516e7724e74b31e97e5112373facecc613dbde8be9b48ed739cbb2c4065700a3c999f020f577be3df18a333ecdbec5538259eceddc9ee679ee3dc4ddaa59a8f009598c4ff470f390577c7b1b9337d6dce8f3301ed129d1ebd6bc1)
    (pk 9 25 0x1c8cfc3d4a66e4074699a4e67acf480f1e18f86b4cf3aab70998affd2989d5c328c33db261df56b8d7a688d216b64f46f27aeaaf8cea75c246118f87ba340557c6725be142f757cd3d7233add382fae9e881e3e2ef355a6b90c08f18bef315b34769e84646f53a8799a7ba7a2302c46a7b6f4e65586e46dd393174f165dabba300b0b9bb57f188dd4868f4f14c4ff0f1a350ae9e899a27e7d7c385d88df78c5f04f514deab2c6f1494d550fc58980a3b7bb717e2318e9a7ae51abd1755a53159ee6f1ee0e564d0892ddd67b608e9af62ae70acb62335d3fc4d116eb4f43fdc9769e88dea0f2de918e9ae776f69134f454121e8887a37679c8579eac45f743e7f5334fa1d1ddf383d56adb759ce99ccac5b23456538c95fecda69a43ddf08d5b6fb9c3fc4dec8b1f0dc5a8b77a0a634f62773c580b0f48c3dc887aafa366535a429eff2ff1e8ad3d7e9c81c976f46e5b6d3a056010932a078c3bd69a2a5703f155a265991b3b02b8f41639db9a75b30f5523c93318f4d03e88c73a09eded71b904cd19bcdcc6b3628dcdc9c8a69538ce86e2bb1486350f4de396be78461cef8df4829eccf72bb159ed771d6e3e03)))
    (br 111
    (br 122
    (pk 8 28 0x27d770ebfcb55093d031643948298b3242f9b4e2913dbf6cc48c38068e6139038d429e1fcc34e46ed16d3ce251d3ae1d0193ff6c6c3af1867da70303252fd89bf472071a98ebcd3cec25a8e8b8174fda64f9ecaed32db7ce426278197786b2cd316598abb93d92b4c2eaf369d631d711ecc5f122eb8a7cc28e761579345c782695a659b4c2eaad785f35d7aa11a8dec27b093318f0c0440a9c4d9340a5d5fe152f9ecb38b555a634cd8084f19685a3ac6475699)
    (br 98
    (pk 9 24 0x1fe1db3618afce598b67c76d1a16b0c058c09e5b0c497ea711d462707a2207de976b32a23abc460f138ea50bf4b7f97f91d6a299293e7e8444a34c21ee7c22530b92b9cb40888e46da2ff193319ec957fa3c2d08e967c9f538f7c3006b629c0ea363d24d8084d02bfc5e06167dbd02b467b69dd8a4bf6eb008115b17cb313abcdac629d2d34a68ae24bf5d391d9fdbe5347709c913811af3dcba7018122d4b5a03c8d4ac768c0f2a5344a74ae2773adf514e468e5e9dd95c249f471d7a1632ec3c019296a9a1680f982dea468aff57adfa01d35bac9545613af39d4e9d67ca61bc3c3efae641d2a598254efd9b36f5fca35485d4d001cf89e5b7ce7c3098b6036187dec4708b13cb298a456ed437a2ee9a48fee327d8d364d9d27f502455d734fefb6df14804b62707b19d4eb0d28a711c25eb97fd5fa8199064b7d6dfb)
    (pk 8 28 0x14e5b6985f2bfb55a17549ee337d87ddc936175d4287118259f2993818879f617de300633bfc11c7948255ac3d4fb7532134687bc25a7d824989f13d41274e7b8ac9129d114baf59c95960310e24eb91dfab2c0eb3aa88c1680c3efd2da85a69eaa56588c658d30dfe755a9428f4f27d7e7d94c59d5f6ad5991af32ba1ca6a841e3c95390e951eb2c12467ead47bbfc8f4f2457f166d1481fa42d2a613317e86af3a09e3c037e95d5eb315238c24cb55fe4f13aec525dfd97f16f33690c6617ff673861b49f38538f5ebd74881de66d7d88666352fc56a92d5ce4f81)))
    (br 163
    (pk 0 0 0x0)
    (br 105
    (pk 4 10 0x327bd61eb8b9c745a010dd68c228b)
    (br 70
    (pk 0 0 0x0)
    (br 101
    (br 176
    (pk 8 23 0xcb65b3d550de866d9b33db79023b610be06e7f66de9c4e8b6329c4afc43330a8f401a1c43ad75c37d090fb52b4b4cf56d493ec24c09c2465a89b0094eda263a76d853e5af38a6e929a031059900ceb96f1bcdc3e119386e39c21bdd8030880315c669b3e5da7dbe27695fcae2343b1b4ccfc2f709cad577d9d07cae29ceda89d40b9c543c320881119cf5347a2d867ed3d234eda9a5bc115d8985c1e7b83d5eb4c6516c33f68c63570b8de5bce70f6786f73a7d9ec26e6fdd94e01a50a556a26163b6a4307aaa1e8cd9ee78f)
    (pk 8 29 0x611ef3e614b760111b7c03159dcf39779d83ee727b73e01570e4031e80311bd8e33e4ff588adcefd7a33ae010eef9ef5a5d8bb3b847f89f57c62d9bc0e4487eeb0500eed1e3339275c022d2de6793624e48cc3d16bdd5a5b7388d3d5d39b9772df0f8a89cd767637844df00cd709fd1bf42402089eea617a2ae3fa33bb2b8251a6dec6230ebda7c1febb470221e4162d5339c0422872ae030e5b9370869b5345894dbbe1c8df3e093dce8748c645acd03c9f45ab804da09928a84a8a01473900c57378a3ee4e2dc952642d73806f70dea68064e1b9773e110a0f49f2b8d701bf796376f86e54944e322b9eedfe73730e2e9f8849b900a6d548cf138e6cf87b454164fbaef465b03eb4667b8777c4a6e192a01bb926cde0113fde9))
    (pk 8 20 0x56de87a0f151b529669eb461717a3b5a4d8f41e27cf006460f5c95960cb5a24944ebb0790d44dbeb99fce596a7007084d6876a933e6dce75d03636f85f5964329c376e446a35f0e5cf87ae9ddc9f6642727f873f27a6b4a7c6ea2740b93ef9a6b42a7f47f5cb2c0589e25c6f4b2d4e4a7ee289cf187a63afab8577a34dcfa04f771c54db0f5be5b57c03bb2b585a41e7bb721184603534e491a17d2707b08da359f03b9f6f9d72f4cb093f7627e586edc84428b64d83c9f123a2d83f092ad1850f5ce45d56aa96808b72c20462c953e05a6917760f0224ea2e78f))))))))
  exact ⟨chunk_11, chunk_12, chunk_13, chunk_14, chunk_15⟩

private theorem chunk_11 : ClosedState (140 - 7) 279 (0x2040001100080000000000000000000000000000, 0x401e94042882410000000000000000000000000000) := chunks2.1
private theorem chunk_12 : ClosedState (140 - 7) 279 (0x10048001100080000000000000000000000000000, 0x403e94042882410000000000000000000000000000) := chunks2.2.1
private theorem chunk_13 : ClosedState (140 - 7) 279 (0x40001100080000000000000000000000000000, 0x403e94042882410000000000000000000000000000) := chunks2.2.2.1
private theorem chunk_14 : ClosedState (140 - 7) 279 (0x10060001900000000000000000000000000000000, 0x401494042086490000000000000000000000000000) := chunks2.2.2.2.1
private theorem chunk_15 : ClosedState (140 - 7) 279 (0x10060001108000000000000000000000000000000, 0x40149404a882490000000000000000000000000000) := chunks2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks3 :
    (ClosedState (140 - 7) 279 (0x10060001100000000000000000000000000000000, 0x40149404a88a490000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400000060001100000000000000000000000000000000, 0x411494042082490000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x60001100000000000000000000000000000000, 0x400411494042082490000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40001100000000000000000000000000000000, 0x4014b4042082490000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40001100000000000000000000000000000000, 0x401494042082410000000000000000000000000000)) := by
  have chunk_16 : ClosedState (140 - 7) 279 (0x10060001100000000000000000000000000000000, 0x40149404a88a490000000000000000000000000000) :=
    (br 119
    (br 161
    (br 152
    (pk 7 22 0x2df69b9b93ccf88621c398f66889a31928f028be7edb81c1a589796a1a374605e2cd14e6b9c4c712870b762e3fe8460a5391a63a3d8d3d3510f9e1a27922144cfdcd47d79b99e1f47dcbf03bd68b27f8e51e7adb90f3a73b7d3d330d19b97db9d9d83dfadf1187c66471790cbf47c10b706919b94f8578cea08cc1e4762e183e9b91acecdb58bcb1446cf5ceee48edfbb)
    (pk 9 29 0x66c3882f88bf5bdd9daca42c970f38f72a9676f706fb7f827a8f73904fe86a8e1daf3cc1a220faedd44646bf5f6ca3038d73c1ff26b88ddacd2fc860aa68c947bedbf40e71a7461f092e55aa9fc1acd28d1ef55e5db1a3cf7753944435831dede79eb2bff4bdd5c75db182b347acbf88a6de828bdd72f52311248fd27a2debbd64682de8570648cf5113509e1f2f4f4f24dbd65b34920afd5187211a7d9e5ed70cb7a1f7a35d839171e0493dcf8b20d1ab2d5f04a189f1e6d8718e5ee7869d3706fa077a74180b6fa3cd7678346e1f59906c68eaf5384fc65bedbd619e8e9e27c7b36f4471f3301b2e4bf56e41d6e56e436f8cde562af11e1812c704a446df9e5fb8eb2c0b5ea70292225058c926133320d3e19e18be946bdcd19e31cd4a7192f77eb7c2667767e8496acd0697e28352f1a367623b72df2494e5fc1))
    (br 126
    (br 206
    (pk 7 19 0x1cfa62d33cb1a905854f5e4260a3e16c185fcbfd437f59b62fdee0ff1ce3cb82609d505b8e273dc83718b38e1a5f279b4870e3a9916a086e32cd74392edc86ef6c64bdb83906c60716886c70d3b5d4265ae7b1)
    (pk 9 30 0xc373dba7cb7bc9cf2e6b96ebd712613838f7819868e392ee0d5e1d02f760d4f8fab52e0391ef41e5b1f2de5e81cb78ebdc759258c995fe731a31c5eebd872ec92b9024eb5c738f9c8ca2757c2f0605af370255f763ac9213c64891a9a6e43b067963119965ff42798e43069b9682761dba7c1acf40c8eaf08e861d1b64709a0b73f068fe797227e0e2196825ae7d9c84e0cafed37bfc4f88e4950a5d628741946e3936197e05b702fe90f9b762302a44b42d4fae7143a1d262b66a2dda0d4b99468c8707cdfc8767a72e7ce71316f974be9ea7d8f0c5209a7d2fb9f3c0ecd63824153e5af61309cfb0c6304e754bb5160d0fa7cb541388527ab4cb4c320d458b509cc96d05ee678cf912e4f18654dfd0669a0f118b44ce85ae2a2ee994d410442e395db4d8c4c1e6d89f2e6f08c6a12069962abc5a7e93c0f16f59592e3a1cf25658c55e14dc03853f4dcfd2d4fb967963a857e190c9ba1d110cfa3aff539c2d474dc3fd451bde55214bb67bd953062dc58167c9e54e307c24f617cd2449f8690621dece85d3e4c1bcf8e9684c9712c382d353))
    (br 176
    (pk 9 27 0x8b1194e4927c39bcad1bb15661f35c6a569064f3cbff23321cdcc789f1ba6c668ff28e17e021ee089ae6f24aecec9119b8388fbc790c8e47a2cb52180b29dc41cfd3925598c525798721d3fc8c432f4b7b3072cc8ca721ca487e24a37207cfac91dbf58462e628d4598ba1df6edc131e43a501ce4667c3dc6e6e43eaf9b08e3ee218b928e65d0dc37e588b37071aabe9a5baf46e21e5c648d3e3925346072866e9f7ad7e21c4b94471aabff5c5664bc70a3dd5e1a34fa224a29ce81f6ebb4127e0ccf6e61c8fd3074d4bbc516a0cdc1b997875346e673f98d7dcb331e1c0ac768d2e6446d362a224a14ad44f5998e234be7d7ee7f86a63b1d9f887cffa68145c192341b958c958a313246621cca9c8705d0e634f3723b9e4c171493ca7b2d7f8bd0a51a19c47bbd3aab31465e792a9b1628c8e3e828d7a6adc4db45a1a2dd8e1c37324b5f)
    (br 206
    (pk 5 9 0x16add8cdca9a19c1813e41a3347cb8260845f1b732d3)
    (br 102
    (pk 5 12 0x6797a2486474b9ee6c4e830bb1b723731129c3a5dde9ec75ff41386470bdb8c73325)
    (br 94
    (pk 8 31 0x38a39fa868fb8e9ec058f64885de9c9499fabb26f233629ba6cdc9ee1a9b25e9c4e489d09c447dbd13eab18a4d465ec7dda6972f4660e3dc7ba0d8a2709d4d8c5da6970a3dbc8dc2edf3dc5ae287da653c320cf762a5c748c344f618e990835d9a8ede81d3547dc1114acd76df40c68d2e86bdb0cad321953916dc9e5ae4a02c861762c3828c666dab4df7b89fd88c6486b0d0eda7ec941a6fa25eb)
    (br 74
    (pk 6 16 0x16e4763273d91c48c87cc73e88864170c9b334131b361c0bbe2450e537ad864353a1df6c74eaadfaa90a0d19db99ac7192824c326ed3)
    (br 70
    (pk 5 14 0x18d22af987e5ce66b1c660d0bdb9c7df14dec948637)
    (br 101
    (pk 7 20 0x2da98512da92b4cf6370160242a0a46f4d736a18470aa714e5fe68cc1ec4829329c1232c64c588b6326c70696f031ec2348e6e2729930b63e9475976178322d6e7b8183a6e5380b253dc1b2e3336b4ecc0978b8341bd13a6d553dd8cda4ca7872f4867b43a063323b4d8db90499)
    (pk 9 26 0x5c2dbdb7c9f62bd66559b0de27c358d98ac8b638f79ada96f8c9f4a06851732a8cd9a9726cdc9ed8c870e57d38852d59aa701629d8bb5192118a71261bdac4bd3a43cfa221d5c91e4414f222429c4c3b1c534a824c9f321321c8e2e6e22c493e4ddd853e2e194c1a14664db1c958c6e82c681c67c0f3a4c6624648354db74ba3257d218e5bdb1522230a06f1c8bcd1992b4c6563660138722bee331920d5a3b74ba32f58ad6a133709ed5cfc09c4924624a3721a1cbf26655118431b9aacaaedc467316fa3a71184d9966a70485e4487a69b597426bf0a3b19a13edafa5aacdce634caaaacfd9eb7c7ed573659f91824cd5e45a380b11a86099746e63d5421f9471e1c98a7910a97d622b1180b554c781841891c67f1817141aa966db928dcb463cd4d84c2816062d04b1c864ad3193eccc6eda1eb6305cd14e3af22b32abc4daa68b4d712af1890c7b99966e2fd02cba9a63afca6ace060db76992824c8deff))))))))))
    (br 101
    (pk 0 0 0x0)
    (br 117
    (br 111
    (br 126
    (pk 8 20 0x2870d2ea2fd5567e8b497a2815096cc3f5cf3231211a8c2d1e4848dbac935d22623c97680e9a9172987f6c642814e43971d460cb4fbf4a3a11e4bf65ca128e8afc5418f2d02fb66d872c8a96de7eb13273d9f194baff3693fce00968a456232beaff1c9b67ba5d6d5571de6b1b33b57fa045a174bee3ac5ce9e892a2b6f5f34cd16cb56624c08d5ebba9ce462a2624892d5eb638f34f5eb850d)
    (pk 9 28 0xd4bf251496c0231750fd5fd953a9a29cbf233acd863e679998a72cf51196d3d4dd685f0c5eba114e25595f9234344fb5099128b82bd5550a6c8c9d3ffdc399fde5eee74d83c4de8c967de6913b49ff2127388eff6997fc7dc01afdbea71eff6c0184d9f80f9f171fb3e5f45e865bedb9da6a69195f960115f400faf6cfa6de5be5bfb0f77afaa8c76a9df6314f8a7973cf3b4c022fb8600c00c9bed9ebc6637dd342e00d2945c369a7ae74dcfdd92eac936f2ecbdea6d1494edf0d56ca33acbf2cea9b556df23873969728dd5640200d2e6f918e5a6c3008a7b24f60eccbb73980506b3e681a211c8de53e29bcb2a8300b0d220f320067b9772fd522b232c32db7c14f56f96d86911b6cf680432abddf675871b55d8691e59d45ceb45e60d154280197f91898515e7d86e72d03ca35ebf4660784acc06632d9a881bcf2b9de600d0350a1d8de5b79ee3571c7bcb803dd643d563d72e248783fb3cd8905853b5e453f2a7ab14dcf9862e14f8687052ee7cdbc1e51804b60896594f647bcb9c91b5e66619de9318e5a7d891f329d42155eb805a6279709a53cd6ca319d119cd))
    (pk 9 31 0x188aea25e262d0b5b615e49312f2333ec4a27216e9b9cce7e5d82a50992e66c38e8e22831684c3c2d2cc7bd472538ce8d1a30ead1c87c2ec69b11a0ceb96f57bf42d57149b4342f5ca9a43945fa159a2d4a1be9cf82fcbf96b1250130c51121cfcc4b65abb2f5344f93009b545d971982afa8a45516538bfcd2cff4978e1b92f6988c3ee395eae393ae3373a5ddc9cfd76a31f7144a25aa698e97757e8d4bfd615eae5e53a5ce7ee737ebaa1dc70352b35ae133d60acd11ab4b15de183e7c02ee5066e5be1a335044b764b243cb8dbf7c3e2ec2f439ab968311b4d9db7588a590f1d744ac972d363ac5a1acff2c9987cdbd4d9f368812f5c8f5cbd3eae30e8b5dee06a85cef5a380a915b4e720b11b9c5af5854fa0d9a52c31b4bcfb910a7ea8b06a7a9b15bcecb0ae88021f0e21d2fd41a1796da651bd66e51125c2db730ea6b4deb8160fa8565b2d6d12f0e4e355131027ea177c0adf4a0dd5afbeae39aec307bf4a717a39d5eb1f1999))
    (br 159
    (pk 8 30 0xac862d95ca6f3678ddc475bd6a2313ec9c5bf2e0c5babcf986dc8dc8dcd1089cb910a67b0dc4c50c8318e928c23fd28d08dcde8dcc58dcfadce6e39168369488b705bb928d68ddbc11b70e7d73f4eb35c056194e8a394609fae5806e2b769412394d9dab83767adbb794deb676d254134d02aa7ccb16788ccf832b2f33cccfb30df6573afaca33e6e59ee2141345034648ad4d2b9b4dbdc45475a0844436b9d718a9c3ee0e8b3cd71b82234622af4a6cecdb2e475b0c2f277acdc8a95c7a5f72bbb9223e52242c114d94e4769298b43701928478682330f79c3a73f58f)
    (br 163
    (pk 8 31 0x5d39fac88d5a43712f1994e0a8f2c9641e72ad157d88a3131850284f2cc69105799798e7c72e3d4609e5f44398f18b1c0a522c97806e719bcc16cedc0a8f1495b46bc1793691144eb1797d82ae051e6f02824626d5691caf0a5edf02fd1f30794e2719a3c54dcc61263052f0096c538f23ecb8c382f11b96df06afb8748b473cb73d86e5e3e09817cd66098b19836dc6ecf01448fa50dd762f6e42d05fb326c65bc33d2e2493aecede56225a2b9ceb7cda8f1d7439a334809448a15fd84089a202d8c9e6de2d1cb8806f449519a4a87cdc9724736d9e3d)
    (br 82
    (pk 8 33 0x2ec262375633af3e07f1d4d0aa17ac01a510e1c8763917f6dfa25e245b5c468bc950fe65feafa63bd64336a850ea700616a9b97442aaa33d89dcb53bed865bf57ae26bbd62a676e17a7c06277ac5446a17111472e5ab4b6cecfba6db99f6642cdb4f49f534b79b24f51769f01fa313ff6ea9407d16b801fd87626a26d86fab268dfa12ddac89b3cb6a69b6a6439295dcbd25d8f9d03c14c3e7c0a5abfa89ed1f6e02fda50bc8c8364198b42ea36ed2ea75d9e5b2dd28ab96a6d6bd62b832c91d7ae59b96e2f678dcd719989b9)
    (pk 8 28 0xd22316c9a05f6ad0678e937b73b192a6d0269678f483ea8fa206ab87cc6a6846a22695f6257b19a2ede7c97cac38a0cae3d5149e9b7285c6653cf9685e694a570f91cafeab72ddb5160f53ccf0f5ae17f9bd64929c56cca23cc06519b7a85036e06dfe49712de7c4ea136a3cae02c5a95c502e39261c54dc9451cb715e58bce5a7dc5a7197a06a5cf0a3a4345eaf535228f0f8f4bd579b97beb0a1ec7e9ef3d3db3a678528cb744ae2b369e679cfa2ca70f46ecfc6058883b59ee53a4fa2ea538cd5b3e2b3695eccdc87debb217a89473cc414e031ba1c059b94591dc502e5ac85159ec5ecf29)))))))
  have chunk_17 : ClosedState (140 - 7) 279 (0x400000060001100000000000000000000000000000000, 0x411494042082490000000000000000000000000000) :=
    (br 131
    (br 162
    (pk 7 22 0xee47ea14c771c0a5e1787edd7571b702a5610bc97644b7ca377988ac32e506d329b885c030a3bf902f784feb945d5bbdc56a5bcca6b11f8907e79c2190a14b8db814bcf30d6eb682f01bbd8635298ad2b93a85dec2d5a0cf763337a1bbd1d9)
    (br 110
    (pk 5 21 0x3babac5a46e9b5ac5708b14b7925e564e485ff7f1c1e2bb284531ea7b8c74a83)
    (pk 9 29 0x184054ac56f86ae384f713af405c531171da2ec2e52dbc9df86dfb72c5c77465160cf10d0e3da1424e3f65b41a1de7cc5b97835b42ff8b1c316177b15a6339e05194f1ee62845493e4ad60883f83235de27179712eef617a707ab6dc6a2729a1cda32473ba2e3c2fb2698977a34c72da65bb56425dbc597eb2cda8701669b0c030f704756d3138063af665c31573b5ab8720cc9dbdf8ac62b244a38edc3e7e593ecc82709b5dcb3e346af092bbd17521ee25de47f245b4cb961b7cbf632dfbc69d980b20fbd6b6345b923b9ef9e5ba0e5d0e139db848fbbd72e1524b9213d49abcf1e4997dbc5267eda2d96e256b63e5596e214b33dc6d69cb95cd327097aee23159602c47aa98b9e69ee8d7ccad5ae064ba2dda9159602d6e4b1abc869a68192ceefb632d591d171ea7042f14ee59b7ef1886fbd39f894ee68d5a35690789dab5acef019df2ee20d403068bdda873b9381bc4edbd61f814a740c0e8b6e8359e8f7acad5731da5361fc162b98ad669011f461d6a727392775ac82cc4de5994feb80193afdde13e98547d938500d1c37ae9e5c2bfa34bbec8a17eaccf5)))
    (br 123
    (br 126
    (pk 9 28 0xa362e793eeb90cf79b632eedc7d216c215e7e5b13815f674bd376ac5d6fdc33282fa662f7b4814b51e83d15e6def58d40eb1329dbd5bf109d3e64f4f04f32d0e83d9f1b83dc3712eb6983dd27d8eb0db53f788afa6d2974283def0167d86e39aeef1bf14645abf014e87af30b71506c86e2769bf4bac1437b262dd9376b11a032f4eabc276ac6e65792c80c74bdf5975b895925abb695f8b969b8d7921bd6f4e22886158a018865eb5dc58a5d63b69742bd6bf5977f98bde15ef5c5a65d6ef02cfb31da532f6a10ef48e325eb5db88f443195db15eb0bf1fa816b7b9ffad3508b5eba0a44cf876e81ccf2cbb30a59b2875ed5fed62c2ab63964b62cf5d87f42e28eecd30cb71d2e9ee915916aed0e3d07a9b0be51994b5597ed09eb98feb17ebb6985c5a48bd77931afb139d7acd7615b9a9a6518b93b6974c7555592b513e79861ef126cf5a454617d6e650f6be67a7dc5eb5d62beaec2e17f956602d3645ad97e4338add3e7bbcbbd649fbb27dd761b18b6cb2abb59f6fb4bb3acfaeb3afd850f2435cd5601bd6fd4891d6b0beafac977e9c6a18e3d7dafe32c3ad8204eb79b0a3afb7d3b6c350ac85c5a63817f5058c6ab148f989)
    (br 161
    (pk 8 27 0x5989f3f8a69fdf6c5a4721b8e4fdfe7e8ede876659676ea117f8da45716ceabe5ad4e02c53baacedc53f28fb6150c238517cd717e6a1d2d3b7cc5b6d1230e28ea3eeaad592b76350b485f324432dba8decceb94e2d76825db14bcc2aaa6d62b1a066b93d6a0fdeaae43ddb144a07ba094396fd5e71e6295c1db5c6ab348b19c9578a4f6fb79a065fb1c31e7d8a62a3b49ae2fd4e62f727a718f66740891d8ab5cf0cf5b4ba08848753e6ac7049685a151e21afcd71e83523892bfdc94e292fd1e72608858bf0f51e02d22cf5eb19d15a7485b49ba7cee5d707)
    (pk 9 30 0x9c8ef46d2177135d5f3288af2bb008de99ff681a2d5c457a311c7ad2c59f0ceac714fab9d13eaef46170b6be6e2e3a1fbd1bb9139ae471a36adeb5f71bc3d628066396dc71b8b43c63a2e0903279779f5e2b8ea84da121e91c64badc714c9e14d70eb7cbae2cbbc541ef07a04abf792ee9760ac6af8f03cae7d9913995be5b3dc5c9eef5f4c2bcfb7c22349d2d0143dfb393de693bd3f558e8caf54c3a9fbb073bcbf005838cb14242fa7dc70abd47a06aff3057aff78f5c48a57ae2c674bd5f95fd5977e47596f0eb375786e4e0f02abec6c54887e4f5794c6a818a4b5be77e98837a57488a58d03478eb57d766d62abe7d87840cfdb19f7a41125276fa7da64fa346a45969f637d239b486dd77b9cc123aefbb0bb4684474b67b6ac4ed36f9d4cb0cf7488a5fa6eb2e4b3affd813f78cda2bfd4b47248eaff7850edb951e157debcef8187ddd8dbfa7edeb4cfb996c67d8be12151e81a1c5add71f3b7)))
    (br 113
    (pk 7 25 0x30d0feb2f4d9d192de1fb4d0312c67a8241cfb530b37a314b9460712539f0bf0c0e97e26f45feac8d698c87edfef29cb21aaf44c7e179b48ef075f68677e156de83da4ef5f946960747dd29759f63d3dc1a47)
    (br 125
    (br 94
    (pk 7 27 0x22c3bde1f9c928cd715d936b187b6f21729d68d9fcd737078eb21d4c2eb1be98e53b9cc544b3f56a3731a0ba275aebde7ead0504528baf49de1a3920d711d6fb651f2ce9fd5e596bb8aa4a341978fb75e8585feb00c1d62747b4822018a92fa992f55e6257928ce1865ee47)
    (pk 9 36 0x16494f761b18b41e018ab8ef5864bca727a1da48e1dff623cf977644b17c01da30ae327eb45ac30b5de2f0fd3eea642bf453fdb0ebf774c37eaff23c5b88170db985ae5bacb0e3c35c5e0ede97a83ef2f684b78bd3e1779139df763afc41ee383b65ae96490750e6bf79b5dca2d6b8fc2c300de6d25391cf5885d945af4dbd6bb2e2346f20f138af844572d06e399562ad59d6181fa457089a5ee044064fcd9841132554ca0f36af42ef33bc8b779d71c0361a591cd7150dbd2de6fb70eedfb1cbcb439eec36150bd6b132bf5c4d77997db9d5de53610a990a60183ef5c46e5bc3b0c4e966b8d73ad28909630c9f96ef29c55ba08a7c4bcc759ae8b2498837d35d7584a72c539d2d5436e148e5b96bedbf516dd2cc7917eb35c8f872cf0c6225aebaf11e47121db0afd56adabcc48062a4a7b40d529bb727becb7af599758bd8e006c37794ca32a634a5bb1dfa6b8c5857dc34068535bef4a3d))
    (br 181
    (pk 0 0 0x0)
    (br 110
    (pk 2 1 0x1975)
    (br 119
    (br 94
    (pk 8 29 0x1fa7ede9435e494b6ea1cf4ec712df25eb0fda63afbdca53897c48fb98ec61fbd66a5d95d5e5be7cefc515c3a2fcdd2f643a55697de43a5699ab1ff51ebde8cb420af2f596f35c7594ec55318e877ad7b255275ca681a45ab0df462a172c2e3adeb928c5b35f867ae779c9af4fad6579d5ec96184a1c75925ce663b958a439a94e451fa2eee4a71a3055914e746ae5833a976ad3a1e750452536feaae82cf6911d683320eb969ebb418d7b3369c91afc431b0e6a369d677d0942943562c89166b9890c343ae579d5ad72518fd5ab5d5a3502f285ff7bed9469f122be98efbbc515cdc1bf2c3c77a5c198a9b698eb1cf27acef13170c6b82868f4675bd570799022e226fa99a92f27c1ff50af7a87173fa1edbd1994622b9def0bf8907f6ce586ac90fdc94e4907)
    (br 116
    (pk 4 11 0xa753948eb0c9cd0e4318a44c7715f7)
    (br 64
    (pk 7 23 0x52ef35debafc6f6ea0cddc521b94925ed319250cc78c45beeb9cc92b2357ad1e9b7e92b1462438709c650efb910dd6e75ef4fb4c945f9932838256e4e6b34da9c5777a0d8c5aa96d41e818fc5bfadde531bb1995033691f0e9e7b)
    (br 82
    (pk 8 27 0x2d25c5a7ad4f063bde69b152472fd78704485b4deb1b96f6ade5726b94e355ba5fa8eb2fe8c37e53967582e49bd597e6f7a30e8528cb797168b9fb43bedbd77ac5728be8d4b79fbb3abd7e20dfcabb619396e7d98d7697e15eac0e76ca718f7a0b138b5c5949f09ff3f6eee58ca62d418c8797a970fa2b4d4d7ede8f29c57b70a58d0d92bf35732c877afc8de49139d2ee445f453e2ba97a9729de4846f6f3ae792eac5357773e0965a6abd755dfae0edebed8eb317d607ac92dd86878fb83b559dceeb1d683efb230d8a5bded9139246a8721fd6a116b2225cd9fa07379e486355b98ab787bb3968756946833a9962b0c5ae3eb97f06fd6ab59f90d66afa5b7d852f)
    (pk 8 28 0xf62f7eb9615c542e39c4d5eb924d718ccfd7dd226d255fe29fd553298a1497814078541add0c62e38d42fe259d999f89cbb63522aa8a7f32976c518ac8d4e37a324adabf4387118ac852d8a5bebfecc7b2d94c5ec31976d0eaa8b4ca960bcf5b2afdbe9b02e280b1aeda6fc5a47f70af4b3d6ef31abf5cbed9dfcb4f3a93e37469c95ba0dda712f29b0dbe5b1385f2209fa995f7253cbdaffe533fa2dda1754a6c4bfdec43af66873bd6e96419ef94a68b1a9de64861be8b9bfcb3075390648b8e174b635934fe8183ca71398d258f)))))
    (pk 8 25 0x5d8b848ae7f93c4b9e4389fc8763f790fab037962b96ad63556af5eb71cd716f0d49c1e05575e97eafea579fb0ebb2797f3e1395d5f865697ac801bf43f4dcba7ddeb22cfad6b39fab56f078160cb20508ab96273f2d0aac9c2a0cc92ef715c47f316ac869ab0939665eabd3973efd00776035769f13851725c97bceac7fb003006f743dd8b9ef1b6c4b50065a320242b8e295fbd7d41a5e7dac8bf0edc0d61aeb))))))))
  have chunk_18 : ClosedState (140 - 7) 279 (0x60001100000000000000000000000000000000, 0x400411494042082490000000000000000000000000000) :=
    (br 100
    (br 131
    (pk 9 29 0x2ab2ee7b4c92f3768fbea0a7bf967d9cacfc0e77f1ceaee417067bad613cc2b7d401aacee11ddf8bb4edaa77cf6f31d403fb1498b02773b6f35966dc61d1efeac28523929556377eeb3f71d221ebc90d9e0722f09ee7708ab5c0853f79b36d6817b799e40e12b3096fc71bb89c5ddab8f0043b798ed2b0ef8bf702a488fab3ad49d6b4c68a4bc5e845793b901cdbd19db0eda431372f74c4e77cbac85f437e3845fbad13c45aac11fbfed241e2bf1ea75b5bb7bccf62b12636f897fbed65014ca7244e4ac2ef9a3b56d6681a3d84ee1f9b552eac6df024156ccaa93ef1bbca4750a0ecf11eb6657791d06df03acf3412810565b1214e6b1fd90264afbacb40d1fc716c76e32b6afb7a9c20dab2bb48ddee974fbea5b314975b2b9efa67de337d522dd6e1892c6c371cb6fb3b978ae53b0adcc292b2d0677ef0ed3245e4dadfef988e3934cbf8851263c6d8db79924948fdeb5ab4a6273aa9cad37619dc9778a5cf67b8923cc514fdee225946117892b1be6fe2bbff4c597c1e072571d862b88fdeee6fb14d4b3d31dda63ba3f1cd17)
    (br 95
    (pk 6 16 0x1de0ec31d6249385fa7d85f56327bb0d0614a7168acef20428938632939f6651695e1b70f4ef825d6d2cf)
    (br 123
    (br 126
    (pk 8 24 0x337abec4ed20894d7f1d1bcdaa40232b2c3002564327e5d6dab743d71a1de99376b4ba2ec5dbab2e22769a455f4798b8d56b9b1d7cf3ef75976ed82f7f17a2e0b80d3eed1d19ea5d614cd0d5bbfafdda4d767a04a4018de19bee2700b68aac8b5a1e656af01b4dc6aedde4fcb4590186fde71fa9d4aed2b35a2161d57f7bacd9e6ef1701fd789debac5725de2ea5d7a610b3dc4f78225ccd83dba82cb7a064d8eb40cb7947f61e8dc5a4df50aec89cefb715f4c17f25d776b62edf6f46af716e89d8a63975b4bc9db1d6378fabf95dde56d36365)
    (pk 8 25 0x4d9037adb2df36d669b252f7cd8a799911f0cb2f7f62f41fb78557d6cb28b436d911d673536cf40c5a1dbaab566b6798b8976cbb940d8ac61727b0da62d2de114df66f86a56370ad949e03e691ec8ae94079f169a63dfbc5c9fe26ddd99e0af32db0975a3c2daaebc431a93d1ebd1179bbe0a5566488eda056fa06c5096361bb0fc13d4472de399a0aad1d31bd8bade505763d9d69635156d8447650fd3e2d291cbfb751d6ab77852a72398eecbb76cbd093ed5a29b33191c4e949cd659ec5c2976eac764c6ca0455b1e3f79b31db5278485f1490d65afba0676d02b3e6e9fc2e158673f515030087e2959b7c866317c47d28102e137eb564c6994db523bc5d64b463fb1debd12bbb28192ab4ca176fb4c5a25af2bb7))
    (br 181
    (pk 0 0 0x0)
    (br 113
    (pk 5 17 0xef1681d2ef475b8946e345642ca761bd6e39251e35)
    (br 122
    (pk 6 19 0x5dd91cb4d367b168c54181f0e36fb561fdea5fd0deeb8b576e5b0d425385f5e2af3ef18715467b95ec316a0fd6619f00c573247)
    (br 81
    (pk 5 20 0x5eb2035e9556d9773e1d71a98ef7fb25b712fbdd46e38f76bb0ca637392322af5c96af)
    (br 119
    (pk 9 29 0x2d9de83045e7aad6579b3bef5520a02a4bf73684db9c75198a8594d86f58d5db94807ef1ded94ef4ef371ab14156ef5ad946d5ad7762d8db6ef5b0c9e42f183cadb26518a531b8cef80ac5006c9c814bb4f9b13f59250fea1294c2acf79d40a072ecde6c94f645d696fbe81b14adb20553619779ee8c30edc2937df8c5b8562acd492236fb7aa89bb713ad6df54b0d6594751267f3d9760e95c0e6b8e7bc6a4a6dfd13adc1e81de80f22e3365b24cb647112a31971b0d2fec075b8b7efbd01f3c1e656fa3c125edbb18dc97d677992998ccadf25698cbbf0cacef71c2b19077aceb6e5312d034d85eed865a4d81c9b1059b8c8a56ff56522ed3c961676db516ef7bc92af28deb298d55ae2b22705ce80f062df6a7cfd32141af53bc5b1b845171a329ba308a65c52336ad13a7fec323a1e4dab6d60784b72fbdc48583cefb2e6da6bf9dbc603eb4e8f0c710a76d427de329bd62941acb0ea4eaca06e24c2d6ce924c6b8d048b6a776a930ddfe4138a2d8b9fbfb977ab2b029bd59631b715ab2b6d5eb5fe650bbab1c5b75792ab6522012c804adab2d2f)
    (pk 6 18 0xbcbc0483ef35cbbe393c122f37f572e5dab80bde2448cb3696c5a033577f36fa9c7b200cf4e154e635dcf85a0a53e192235757eedadf7b7258dc2732af)))))))))
    (br 184
    (br 113
    (pk 7 27 0x1d708fbef66ad64f0090cbe1d64662a494794e7db5d9241cc386f312d2019ee4731a6fab0c02b27b876969bbcda47038d3ba8666efad67dd6826be71c7a09e20f576724f637b4c8e29196fb7585fa6a333355a0757d035953a3ddc621f78487eab22ef0f7bcc487a8f2eb039248e966100c4bfb31d862915ab5a47dd7cc95b1e074bb8e5d6cd23a5)
    (br 88
    (pk 8 30 0x2d7680d9a4a396fb0b3d96f793ec7ebf88a9b192c80db8033a316994c6e57691762dc540cb729a58ac25bd2394edf597ae534be68031e5b9996fc7678a733de0653d9b6e629992c2e6298928ae5b8661aeb0382dcacef7b3c7ddbde8751e0a5bc4e4727eedc33bc1ced81b4dc4cd13f0a2e04d9039999f5e778aea608cd815758cffb6699b646f765b96f032d34c617877a7796b143a812f6dd7ddde07bb395ec2d7e892ed64db13b480637792eca417c31687bf5c640fde3d82f1cd0ad7597bb85e16e0336bde5e124687e5a8f6782fef0a09c078677808c30acbff7b46de98a6c334ccf105e5be4c3778d4640ef23ac4f2e036ca5b5c4b606374b4bc259e8f25bd7618046f794bd926d66e2a7389e737ec67fe92c5ae23531d5)
    (br 82
    (br 131
    (pk 8 23 0x1b9b60b8a2f61324191413991d9cb97442fbce3807360f2b527a94d9a2b184dc8ee38064a3904fd4c9eed27710bef02b8eb22f5ebbc936e5911d247a5a0765b8602bbc67aa6dfabd668ac03d31de20fbdbae6d5a2349da46e56d90defbf50794d867bad7f67d85a52373dca6c3f2190bca41e1be9ad67bacf10c867aac9c7ef055e20741cb9a67ef78d4b531cefe553b9de5ae25717)
    (br 123
    (pk 8 28 0x781555fbc87116765d00cf7234566115cef79df9a1d2db21dac92cb0f51e350077a77ab8b42eac919f1dc4473bd5c1e6432e3bbf9630ece938e75874593b86e21713a6de45a35c60dc28b411ecb50bf42a6deb99ff667c3f530dae45b0f496b00f1803cd1642f792e8f418f67a9a978dd1d7ec2e9b77852c96929ae8faf8ccc3e36e05bd5cb37309efde0e0ed914e3b6ef2e25d617568b45e521d2c9f42f53044451733674561de3a7b6b70b4fa0888b7a5bc2b0bf9fad9243f781b97a98a7665bdcfc633b6b791396e7df1c060065eef42c5cbd72b9c8a73ac71fb471ebaf4e89c031c8eb2387a3dfbc1cafa50069b19b889fadd83bc5dc96f36f1bc4e4736d863201822ad00b8eefd3)
    (pk 9 27 0xef569de62778b4273277bdcef41fd9eb97b721d5deb9d47a59c31ca95862e14f64cce58c979758cd3a5d85a6f0622976e5cb906023920cc85759371c9b6bb4b82732468e52ebbf47d41bfdb072cad9231234ebb18bdae75d334c670c290a70c0e3318af57658b0feedc2572eed643ac62f5bf4d714a1c96b2833712cccbd4181cb914bd6370f6cb7b0d8a3af67d71b7dc862074930debb14450fc662997ef2cf7a2ef5658b4eb94e35248a5cafd62966dca37725ec383deb3170c071d772befeb87598f1c3562ddddd8b8e8f0bb14db6eb6aed668287eee4a735fbc665d90b791b9683c4ec315f4c052f25f94054f0b488369b70edfab35d95ccff372df0c16d8a6fbc925e9df6e190cffea97de5d73671fd677e916fde46bb5ca0f1d9eec31988dad14ec257f63bfec6ed70b414654cbb38f84f5c14bac858eb15ef35c56c30f4925e1ef6e5dadfbd066e95248be1c30f1a0ddeb147b76dd1c8321ca7ef2b4067a775e3b3cf59b9ae7a70a492ebb35f)))
    (pk 9 39 0x1037784d71536c3f139760e7b91c6a186f6ec8e3572a0706df69806971fbf7f72416d5b2310ef129c57c0ee5c208f53ad6837c241f791c0e642bc33a89e57e433a44db55badaaf25561abe756abec3bde77d7c3b865edda7978871637ac65ed37559a789e32a159cd85f7f94e4d85f76d3636f85787c432949bd2ef1e78ea90eb2a136d86f2d2efaf7730ed4775691daa6ab96e26b90c77b3f6d2e071892c7a172eb01df64b33396614f29daab3f5543b5d965aa563693ddcbac2f8a038a1af57cd74f19975b48c52457fec5e807de2ab5dd91c62325df901f9d79772d4afa9d06d34b97b6462778bd32dfba07844b8a565969df2cd69a564cc92d50b975b1a2b86f625385e75a4b35f2bf86971662fc23256197717aef764bb7c3ff2333685e1d2b62bbcedba8c50fcb0ecbaca46abb8ca5ce2bbc2539cb3ba1cbb4729fed929cbf5c627529184bc5247438c4d523abc5502531df787a1dfa95dde39618c4952fb5714f5daa92614394f5f0ef0ed5d2286f586c97629ddc1cbb779d6b57585))))
    (br 113
    (pk 2 1 0x298977)
    (br 94
    (br 202
    (pk 7 27 0x18adf5ebba5d863a8b29f196ab32381c1a5d61ea6c9437830cc7483c7de171b4a986ef310c776976aca639778aacc8e07138064bf6f615fbcc83bfdf7b4c1ab29735c63a46ae6cdf1266fc994fbc55147d5fcedb0b3d87a29c35662f54865fbb5ea8207ef09f7de4769253eddda6c33b65a87b8c77fd8aa17dad7f6a8d5c2afd985e9263b2243f)
    (br 190
    (pk 8 29 0x39c29714cca7daed5e4b088dfd5971d0114b5f3ef084bc6f9229dae4fbdcd8bb4190fa9d70b4d48ea01bd67bac4ae0f1d4b94d7f9b156a87712e3452fb7ad8a93fb75225d61dad4f66349bd359bcd525e471787e0f629c86ed56d8a5eb89cead5378efeb29b56870dd06ae3b9bfaa0894d1f715e7f08d5eb2e6abdcd541a51dc97493f5f05ff674b33acfd785ed5698aa0d2e8a48e49798e8daa976fe288f5f57f79f69f697b0a238d4b5b7f54346f854f83566534b929ec0a755a4b579ae6ab2e1877bd7150a29f54938af37eb481d5f1d199aeaf31)
    (br 163
    (pk 5 20 0x3a6aa7b16b47460305d29876375ada77cd586aa487c6ef092a4bcb2667b2eb)
    (br 176
    (pk 8 24 0x352c424ca0b0a4a73a2298a544fe29d61624e651cfb64f3111ca774fe22bb8774761974b26ba5cbee743d71148c41aca259debcd50962a6588a6ace81d05c1808b8bb8cd7c47418eb154b5a1bc326a5ed7c1e3a2de3ac548e01f2cc33e07b5cee41bae3b844876a8f4afa1c5487beed511e0f889770d78455793cc4c26d07eee32ee55f8a0692c8e0721b5477b096a01d7d7c47774a979b1846f9b26e7d5e1177d8a652344eb5a5c03bb10e7e9a85f50643bd77e11541697c037ac9fb21eabc8e37cbe85f6f754476aa52f41cbac252777bb4fb7d2e3ad58658a5eb36abdaa5391c0e8359188a87a0de20cbb9c6f48387068c45496be1457987140e8323af4dcc51d7de0196b594166535c765caffdd5f49)
    (pk 8 26 0x3483b85dcef7823761d42da58a5c8069715418c83e6c3a8d1dec985971ab4efd56ac663546b855e83152387a77b566b8c506419a8681c27ea9eec60aee14fbd28940e15d5d23335453bbb1d9066aaead67e2fa97d3e5335c94ee43f2c53b1de558d425d4f5b643b25e28c6e366cb95915bbdf0c785aec7d40cd7178ccf64689c776b2eb27c4fb09b5e607c77a1e92b8d15569ae6d8c5a464c277253dc1162f7b5506d59758cc3fa9)))))
    (pk 8 33 0x1db27e8ae22d1d6d77456d372a968dcaef2ef4385f549abb51d0129c498f7ee5aaff094d877d505a8e3adde38bb97b6e8316f2deb97851fa152f194c6d86db95422430a49728dd866b8cc753e8180e83971f816d612cbc36c725fba917aee236cdcbbe394e332b9ae3ac31892d898aca05e5aefc6638cca72d456daa3c552e17c625d665af0b5da9b05b316e5e53af8bb9b14f55a55f59b56f6629df7c771bf3eef008076e2e51a2553711d1dd7fa5decef00ddc92536af1a94d06374b8e8fcb7125541c9bd2b31de04fdcbced00abca759e190e6279d505f6535c6fe2a58bb4ddb9ecc761996be33028cb37525d7f62a5de27ff663a6c8697b7314c463b7d52eed6b118a15ec563535cca810d)))))
  have chunk_19 : ClosedState (140 - 7) 279 (0x40001100000000000000000000000000000000, 0x4014b4042082490000000000000000000000000000) :=
    (br 160
    (br 126
    (pk 0 0 0x0)
    (br 161
    (pk 0 0 0x0)
    (br 157
    (pk 0 0 0x0)
    (br 129
    (pk 0 0 0x0)
    (br 110
    (pk 0 0 0x0)
    (br 122
    (pk 0 0 0x0)
    (br 165
    (pk 0 0 0x0)
    (br 177
    (pk 0 0 0x0)
    (br 185
    (pk 0 0 0x0)
    (br 113
    (pk 0 0 0x0)
    (br 135
    (br 98
    (br 125
    (pk 8 21 0x4094fd4778904dd88edcb51422796b3370ff1a67a2aceb88c5adf0751007376916fcf518a7dbfa616a8b7cda87bf857cc87e227b6e0196ae21f796d371cce75074a16377d4b79f509b93bb0efb9d4dc9d447cff045da4f0b88c3c2d8713e6e4464f3ae24a3dd6273ede1d11e980fc4bb4a6d9b0e9c122fbabb7a3c07e2df27f4c132e929b718b62ce6243b75b73aa52736f9b49ff33edf1bfc8126d441f3cf2d2cecc99e03ee865de19f24a39e958593ceabb7788d36292b990dd47cc321133d471864af3e197109d1f2252d1d0d)
    (br 153
    (pk 6 18 0xd28d0eb3e716a1d36c2570796c5542644cea25ff15dce0dc48ae1ead514b8ae4c1c111690edaee43b0b18dc1a9b3e90e32c621681cd2cee3bb42e777b)
    (pk 9 28 0xb8b1ea5081e1badd89625bea079d3a8885a8d8c126d156deecdbc50db9ec62534f70dbaca23704eefb7b19ed3d77b75abe7c13c711936ce3b79e61f8a1a6af10574d972534f9c93a31a9d729d0e1a1d7aba55a437ea88e8ae780dbb753dcf6006c3cff26df25c54474ec2cf6edb126f8eaf56976ce1f7bc5a231894daa945d8ab8a0bea9f29a7a7b00d445a3aa17716da4639e9b00806ef15d2897a95274e711d84a53df293acba5df9869ddaadd615d1e5f805466c3c0fad30f69d4a88c5a3acc877d51ce626ecdaa22d7997eb311bcabe5c0e6f8e7ea2a2b0de6018226db7338fa07e103c57140799fa8658b53fde095bceafdaf26c32da4f77fd86975730cc3ef5da8bfee2973bd09a5e662cf15c7ba8c7d75579d4dcbfce864b457bb074c2f751ae407f516a6c04fb7e61ccfa8468c5dd0b9c5a50d7e189f8b585a7bc79ad4b8ebad10d3881a1e61f996c6d4a07f50eb57adc6a6de975be1f71d6bc8eee0792b1a0bba890e8442386e78742de761b7eccad16c042e0b96bbc6346b5e56ef82fa475d587bacc3970e3878d59e1afd8bd5d3)))
    (pk 9 30 0x3bc6d1b92615c4c3abd2e373c46a21916dc9255e740da2ed01d3e6d772849b153d74357b6849deec77d7cc64a1a2ec9b7277bb95e79de5dd0f500f36ea5356db83486bb1bcd8ac2facdde1dbb42ec2a201753badc078b0354eafd30743585de495785f1543bb57faddd40d634da460ae875d946ad611ec9bbc34249b2b9e50a1e7d5e3728156b4d5e8e310090d6eea9e068748dc40dfb29c0d8b0ec02b775290cfafa1a84524923acc0d53aec0257c98daee17c555e875bf99d40f7540b889b494ef2e7af84fbb14bcc5f4d323555876e9710ea3360103f08224f15fef673080d5a232996f869769892ec4fafcf8560969fb615a9a629fbdecaf94f9e279d6ed421bea5da4daee4b8ab7275320be136873e3201003c7aa853d19f4c499eda04f57e94eed79953bedc2d70a84ac3b2e0f1e7383c92fd7523a5d855eed33bbf145a137767dd5502d23ad3e2db729abd5a970ddb973b3d5256adc8c62c55f8a72bfb58af21d0f219e43552b77d898b4a687d5))
    (pk 0 0 0x0))))))))))))
    (br 131
    (pk 0 0 0x0)
    (br 111
    (pk 0 0 0x0)
    (br 159
    (pk 0 0 0x0)
    (br 134
    (br 161
    (pk 7 30 0xeff6c543ac5043bcaafbb79ed86bf9ec042b9cc6e1e96aea23ee17c14bda6b55e09350aff74594eee290dd2cc25a473965c92f5d84d715abe27120129c277b4191c0a6abfc5497662d52e6b19eef0e09ddf0ccf7dd09d715056c5b1dc4b6aa45f8ad947d8567aff62b4bf741778b7cc2fdf64777df)
    (br 116
    (pk 0 0 0x0)
    (br 129
    (pk 2 2 0x25d8677)
    (br 113
    (pk 2 2 0xbf17bf7)
    (br 163
    (pk 6 35 0x1fac2e55797a34bbb979fb8f6b56671d2dbec8cc5277785d4561601771f4a62fd94f61e8adeb2f151892dbe2d)
    (br 153
    (pk 7 24 0xf5ca0e9f1492d5f285849bef4b71c8d13ad617af87dca2ddd9867c485e4b6d0bfcd7f549de563bfee4fa38240e4b2398d2d53e6d57de6ca3296c962aa91d4dc382bc23f0bf141bc1f48535f8a456f5a7cda8731)
    (br 123
    (pk 8 36 0x12fafd465778380feb0ebd25bdc7248bb9f779ed5aa1afabc750abf1de46138461974f9383b946892d5ab9af2e3bd74d7f3bc5ff517081ef0f43f1383958ae5209c8fcc2fc9b0ba61d96abb7ac0b3e6340adafdd22dd0ebcf8fb7531cbf08cdbc849ebbdc4ed581dc4b6bf80ed7e2957b3d22f34fcb8d5ab5fd0311af7d3588dca157f49a601627bc8c089daf733bb79376b615fd62f23737b6ef03b8b57522daedc71e81576f63bdec465600f2efdd6b4faed0e29244d5deaf6291ba80b4096a6d652f3ccbf69df09cea0ec2655fda60395804b45f8f73dcbdd55eae725faf2f59ae2bd7d9feb10fceb8f7b595f76e2352336cf5f143d338aeb5e917eef653d847be77bab566be995f2715afe172d8b5c747)
    (pk 8 34 0xfd3757bd68703b7cfb83798ac027b85323392fdcc72f73c14c7fb31a94bd2912d0b1b867a5dedd9460dbe0ef46edf6558c225d712c7b6048c37acf5d391b7d2cdb0f4c7b46615387c540580f02f345896d7096cf120ad30492ceb4183c55226d0161d62ad740978a14a6d4ba011694e8f0fcebfac1d4b31025e7a3d22c2466387a53aa4174c6828b52d787af7af3fb168283c3f2f70a04eb87b66b942a62a6de3157c3875da63740c68d361f82f13855e462b98b7e7c2d0bb9f9f745ef19e2f7e98e010ffbcdb71dd45a5bd247))))))))
    (pk 0 0 0x0))))))
  have chunk_20 : ClosedState (140 - 7) 279 (0x40001100000000000000000000000000000000, 0x401494042082410000000000000000000000000000) :=
    (br 115
    (br 153
    (pk 8 38 0xfa9b757d89bd6872b836fdded8c6e1affc29d17ffcc6d321a19d506e044f58d0e321a370cfcda21ffcebabca72db55c7e2207fe8e5f965a654d510a490e69e14f536e2bb1979917aa018905f30afd3d408841c4326a8aff98d278866cb66de196476a93f29d8c362b25dd75913248aabc27c552578b87401b55d7512cb6f06d0c63d78eb89619e8ff83788d4bf578a8c91c1eb1871b49e2d44934bd5fe4ecd3e3779e1241c6daec34c24dc5aa2696f7d1df7ae68cc3d17bbd2ad4d)
    (br 131
    (pk 8 38 0xa1af286c89bcccf5bc527d42c72defb4772c24399bbc7003c536f0e6874ab287f4463ac79d95792d0e9f67942956fb4fd788dff28c2e6714b8eb759ef83497895fab37ce8c7352bd0c5bae8c5df6e8eb7e9b3daba5406ac89a5596c559d99dcb40aa5ab41cf42c52ae0626e3a7c4613172e53d1d00aba3ac4ab124d03fa8af832d20626bec5bd2acc8ae1b73c3d26abad58e9bf65e5d4b2645be287853937960b9c6ceea0f49ba0552acbf11ef8ddcf69e29ed913f566fac4e89aeaae8b5369233c4d5963223750909be7a62d43898a83f7d77ae6823587d4d)
    (br 155
    (br 125
    (pk 7 27 0xe203fdf37ba0bef98e821e8743dd2293ad6826c856ccdd35aa4b13285cacb2cff33bd75d344b79a1c6affa89287afb00acc76ba0bef31084336254521ab4a7192017eefb25258d5443d5994d6edcb3762eb2f01eefba90dfba1c52ed415bacfed84346fd355a1fa6ccaeabb25bfeda2d13)
    (br 117
    (pk 4 10 0x2be1ad99e2ebad0e2ebb7750d92cbf)
    (br 105
    (pk 7 23 0x1f25ab4ca9e1b239df7615e799fa57e67bbd4627c381d0f66ad99775bf589dc67ef9ae9749f756aba1b17d5df983370aa46f2166bafdbaf356b7e1edf38eef64872fcd6155d6c3a689b1a929dd66432736d5fa6556b3486dc4c1a2f)
    (br 157
    (pk 9 33 0x1250d9836cb74d656f356b48b492315d68b6992995de1fa6c2ec2aeb1ba92d6e2f4102595df29c62a137c24362b328b9de8bc27d9ab8843a465876fc0fb39e75329adbaaea0861764ddf331d032c61c7d008966259fb7295a2c3e6d7a85615d9cf22ecc8702feef9b3b7d8046b5ade66c823a37634583de6f2b3728042e9759df9d5052e174db7f5a2d736e53b8d436b300acab7482989614b5986b3133b799c9d1b9437bb867e638630f5d14387356c07b7fba10e97287d65b512ea017dabacfe492d5fb93d66158b7125b7d5acd11d0cee355b0f6dc3ae18b574bc5bbb8bdc7779e6b7591795a223516fba1e1554e78c431f795aa5beae8bf08b61f813fddd75badf1f077952b0ad742fa9fb5bb75945b6132b7ed2875b87ea2bb5be4316cac5cb20d87a391525bcc62df909ac07ace15091dfaddcd5f81acc7694187d2e3d7794c621d9957631cad8c2ec2154ab7fb5750435a7)
    (pk 7 28 0x5bfb3293b5d3b7594c02dd56d094cee889b62a0183c6e4edba3b65e46dafec8dc4d76394fa5c624ec3d4592b382742e23985d843ebac3ecbf5d62eb5b249ac5d639bca877e37575b3f8dd8c943985c3e0df3142bacb6ad0e68783416969884962f)))))
    (br 157
    chunk_11
    chunk_13))))
    (br 149
    (br 160
    (br 131
    (br 122
    (br 100
    (pk 9 33 0xcb9b5c4f6e72b9551b8c8a71f6909e88df91f3e764da9b691c92f37cd44531a273a0e93995695ee58f839aa939727e1bab8a725f960f0cb5f77db1b80c6119216f46e58773b5ff7c116951ed07797a61961591cb4cbe9a607ef91c145c7da9e9b058fb1300dfb5eb232c52385caedb2509b2d9941edf7daf5ee272eb328c954d25c5e64ae47738a7d334c5c35e223b6f1cdf38f1d46a4170fbd395de55afb9466d29d6595e0194e81b4b9fc8be8caa4c227e3e12f329c1e324949fca373855e5b170c1b85c24521d83da43e747dd5708725f4e2db0e9953495c702ffa6d83f841e324ae3b170c171d51e7073f6d2c661c0c8ed30ed44954f2f83a1f63df5485de612b2dcb1a9ee0882a9a57e97722940cdb1781fe275dc77aebd1dd31d75142f3b8672e2c018a7d3470e8db36dfe71c753806e72384bccdbcb7643a4b440a3a65dc1d076bc3b2e47196de3f797661c91f7c6dfa305f4955a2512fa1da903fed86b4d82d27f1b83ee4b061efa6172990b41822a68dd2e01b8e73996907)
    (br 110
    (pk 7 26 0x470997ae7327a6ae38c896323b7e89b66d253d60eb316b9ceb84af566ed2582c2aac4db73b8e771961b7cae4726cb42d51076325f14a26b0e71a9003038487d3d36b1d8d622d59c08910ecbc16155622d5981d8d02c523b8e3549)
    (br 99
    (pk 8 25 0x24525060f4091dc507220192e1e749eadc5584fe1d5b3a30bb9c038ab87f320dc4d1ab47941924eb96cb3eba1d3c8e6a48d0923be0c797910ec2e4e6e750a9c29dbe2d23c8dfe2ff8b27d7834ec52fa4b963adeb8b7cc8e79fad4217710390fb55ff7a16e0c3a71a2855508b65e055937176855ba703cb90664273d0be4712458494e974a1ee139d7903f1b9e5d645a832392916b6af6f85)
    (br 108
    (pk 8 25 0x5097b0e2f72c3e8772ceff6b2d2a2936a29d769c8b190332c2bb12047f8bd870734c767d96ca429350c65b8782c6a1cd9972ff4a7408eaea281cbd5eb69961fed30164ae748a6cb4b381814f9599dd62f58ab1bd703c0aff278d4b602255fc99022d0a2c82a6da69e87c0e573b906814dc38c9d534948e351213922c714b1b9c2aa5f2aaee73d8a060e948227776a732ce7be556cb30caaefa5d4df5c0e00cc954b4c5aa7)
    (br 98
    (pk 8 20 0x3cbb45bcad31de67ee75962d8a8c8eb091c32d4e635221d85604da0bad481e2b2dddfa711daac3b75f4a6cc17738aa26769c45c4a3e29d6c82e5d060b94acfc48da2beb68a696a5e0565bf555d98172d418cbf567e976373acb5fe5e148aa396e25b6fb4c162f9fb5e265f416b0ebe96dfa53aff5564bf113096f871b32d2db7d55b189def1c295999553617fcc408b5be5b633685f13bd07)
    (pk 9 29 0x244e3eb98e59e395c75b9deb1543a84728321d65dc648cb148e7690e83078e8225b73f9697d86b2e3aec2e71d36da52e83b271a90a9f722d34b9c42723642a964066de36d492eb2fb73b8eb181db9625578a440b11c241afd9db03b3389d4380b4f631653c9755465ce47596eb98d43b17cd4e3968e2f634912506e598ee38c8e4649fb6ec523de9e629e5d06bfcc74f568c3b7173b7c2604836316d8feeaae71cf553aa927e154ee63ed5961d1a81673d9a9c6d2fa73a5308b7ce91b15e91c53bb61c633a92769637fc08933d06aa71259b9f8e5203e6e6db0cfb3a14d8b49c8cb8ad32cc7f83e3b4b813ee774f67f822d3768a52e1df7216fb52044b6d31d39c7697077a49e3b8ff3a707cef0307cf32e832baa4547411e592e27ef876d341b9d62818995875db8ebc17adb9c2ff81ad9db5ec5d27af5b474e63aad32c3fc3b3193c0401bcd624dc44a1309adbcdcb53804747c5578e445680407367996723a663812d3cc29cf6bf855abdc58eb32973b8e0b43b132bacd5e1f63d558da67694eb62d9dbb3f2056ab14d90241b4d4e2435aac879e86bb56f8b9e6870b8bc72cebf9c0af4538dd1d5f40307))))))
    chunk_14)
    (br 135
    (pk 9 31 0x56bd724aec2f94e47130ef4e6dabc6a433dc05f0a078dc115db4ad8d4481775ad182ff6f7727d46614f1926d28d7c564a34c481fd4c691c963cea2d91da4a3121b7857390dee4fd103d28a331c0675010e82b092b9e2c016115d35793f7634891cb4c034f9485453122b03c085b0be25c5368881498c93d9b495622b6ffddb9844c078b36ca35feaf8248fd36e3129c6ded4b74716856da4f14d543a53145ec5a265b879b613374f4dc96e0f36c5a74768dc4657a8556e01dd8234fdbd7ceb84b7d310ec3d4c96e94280f2e132b37ca6cc5b9b41e491ee1c6433664a155f3ed76bee32d33b8dca97742af02b6d0297f301e17147713e4c9464d6a04da2aced2f9e30a8887e2538754600c6fa1d6fd134db9b614dfad09958148dec5703c2990078a02efa511c1aa8bdb173de662d993fc45762cf48688a1c5702793cfaf2e27b1f71d712528db42b85d30995c4a14d38dc6ec3271fc80872137b2d12acc1e07514bf50d032dfa075d855139e3c6e6eb09676088e8eb1583cd77767abd852ebf)
    (br 123
    chunk_15
    chunk_16)))
    (br 178
    chunk_17
    chunk_18))
    chunk_19))
  exact ⟨chunk_16, chunk_17, chunk_18, chunk_19, chunk_20⟩

private theorem chunk_16 : ClosedState (140 - 7) 279 (0x10060001100000000000000000000000000000000, 0x40149404a88a490000000000000000000000000000) := chunks3.1
private theorem chunk_17 : ClosedState (140 - 7) 279 (0x400000060001100000000000000000000000000000000, 0x411494042082490000000000000000000000000000) := chunks3.2.1
private theorem chunk_18 : ClosedState (140 - 7) 279 (0x60001100000000000000000000000000000000, 0x400411494042082490000000000000000000000000000) := chunks3.2.2.1
private theorem chunk_19 : ClosedState (140 - 7) 279 (0x40001100000000000000000000000000000000, 0x4014b4042082490000000000000000000000000000) := chunks3.2.2.2.1
private theorem chunk_20 : ClosedState (140 - 7) 279 (0x40001100000000000000000000000000000000, 0x401494042082410000000000000000000000000000) := chunks3.2.2.2.2

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) chunk_3
  · exact close_prescribed hq (not_goal hs ha) chunk_10
  · exact close_prescribed hq (not_goal hs ha) chunk_20

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2.result
