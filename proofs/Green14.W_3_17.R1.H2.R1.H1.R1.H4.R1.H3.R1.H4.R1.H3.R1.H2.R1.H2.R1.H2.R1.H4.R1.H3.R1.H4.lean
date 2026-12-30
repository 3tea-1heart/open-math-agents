import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4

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

private def cellTable : Nat := 0x4002d600131000e58007840003200014799e53cef21e878cf4bc5000e03c2f01ea77e0013c779dd8003ec002acedbb4771d9800254002ba001a7000de8007f4003d8e9ba4751d13aae81d673cebb9d000c280021c0036a001a30002c392e41ca71ce5b8c731c539ae21d870e000f700054382e04000920003d00006800821bc6ee001e26e9b980010c00044dbb6c6e1b537ada1be6ce001486c9b18005f1b06be0015e6b9ad37ed6400276000d26a9a98001c40021a0020d000f834ad2400050d1b44699a134ed04000ee001b90003c33ace19e66ccfb350004d332cc1a865cd5b2c709958005ec002820019464991326c8400366000686398d8002818c62e001746298931ec44002d20014e6198580025c003ca001ba609818006c1805fe0008a5f97d306be1845ecc3af5000b88005b1785de001af001088000f9745ce00021000042e2b84003ecb7adc5c96d8001596c5acbaad5000462d2b44001b4b3acc5d9658004bc0033a000dc589618001716057e000d65795d2c6ae16456cbcab4651598005dc0019a001cc559552aeaa400184a9aa50006780039c001a0a7a9c5414d2a2a6400302001a0529498005b94851e000b5000ed8007fc0003e0021700109282a01424fe000070000127a9e4004549da744f9392869c4004489ba6d0001d26a9a1444ce001f44c93128a9840033c97a5d0007f25a961464aca5a55000b38006a40014893a4d0009b24a9212848e00201000178008112047c90a3d0002d23a8e4000888da35000c42328c400132001c44591522e8a40028489a244891125288400216001a44390d80037c0010085a1443109800534001dc83a0c421058003ac0024c81a05000278006f9003fe000bc3f8fd80066c00256000463e8f91f67c0fc3de000fd000a21ea7a0f63cc809e4410f180052c002a4779dd000bc80075c003f0759d5000d51d2744000c60001b0010c1ca724003d4719c500013800010e037c709bd000191ba6e0e636c739b5000411b26c0ec35e000e3000cb8001f8d434c6a9a4358d11da680f033c8799c560cd8002c40039200060328c9800270c831c6598d000b18002e8c430c62985000b0800568c02fc6097d000378000b4004285d975000ee1725c0bc2de001902d8b58002a8b42ce000650003d162584000d60005f0002980071c00406001fb00005800880a829c5494c2a8a58007b8a428e000e8288a1156500ac27c5693c2b89d15e4e0b226e0013f000428001b40030c4b92c260951324a09a24c5e925000878005c89023e0007d000338001008c22e001e9000e91124408a21c4690d000b210a4208e20e001830001a800134000383f8fc2007d8003c87c1ec408f5000630f23c0821de0009f000570ea3a4000e6000f01c871800298701bc398dd000488007540036c358d41b0698002386819e000ad000c50ca3206618c368c41d861122304000ea000881785d8006b4003a200050168598007605815c2d8ac170558002885414e000c90007a80079c000542789d0000009a2640006c25895000180922405011e00054118450a22240020c218841484180032c001641f87d000c980024c00386000240e8398000e0380dc1d86c0f0358004c8340cc1e8641003180040c001801785d000cc8003140009600013001148008382809c1484d0010e8008282408c12845000e70421040045a000100781d8007781c06c0f8340a8190560c02c05e0018d0006c02a0a01604e0018f000bf0220801203c1681d000a38005540017005814030098002dc0017c0380c0200501a0203000c2f80433001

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
    (ClosedState (140 - 7) 279 (0x40000000050001100080000400000000000000000000000, 0x400001404040005414044040000000400000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001140080000400000000000000000000000, 0x4000000440408001404044005414044040000000004000404040000)) ∧
    (ClosedState (140 - 7) 279 (0x50001140080000400000000000000000000000, 0x4000000440408001404044005414044040000000004000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x40408001404040045414044040000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x40400001404040005414044000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x400001404040005414044000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400000050001100200000400000000000000000000000, 0x1404040005494064000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40000000050001100200000400000000000000000000000, 0x400001404040005494044000000000400000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100200000400000000000000000000000, 0x40400001404040005494044000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100800000400000000000000000000000, 0x40408001404040005696044000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100800000400000000000000000000000, 0x400001404040005694044000000000000000000000000)) := by
  have chunk_0 : ClosedState (140 - 7) 279 (0x40000000050001100080000400000000000000000000000, 0x400001404040005414044040000000400000000000000) :=
    (br 74
    (br 126
    (pk 8 33 0x27fcced32daae8bbdbe8bcdb27d19f3f57bb24730ccc9adeb84f30e6bd02b5a4da453e6276f3bb60b5334e3b1922198b127ce09a616f72d81e9e8e520b3212560b09636b04fbbbdec323a4717db8199916460f05c4fef69a0af58ca6f9dd1fb12f76305d9215f9bbcf6bf470894eee6118eccbf5b8ebd699ad484bf338a7699178fcd63b4cddc343f98c92f99dd11ced7e8b7cd3fae317477cd19f31afa65b4b63bbd7e65694661e4e59b58ac085763c0f14c5b5a063a5ed61922ed016ac64461219e31d3dbb73b67c33ba2ea36bd28d78fa619a7d84249c52873e3147ce199194c9e3d05d224f91891975bd46264bd8201096acad745a89f123253e558f07)
    (br 210
    (pk 9 33 0xe28eafa7dfb0bcc93b4a97cf926c220757ef4be91dc5891dc996c54d31dbfb9c723b74c26608f786ce211533ddabb30273b1dde4f3f9eea78c1bf99d38bc320a418ebd61123f9ef66d329af43a5ec6ef097389f74360929839225de31c0f2a5657d9227739fc247149b089cb4ca52f9da7f7395c15dd7af729be77ec32ee6791d811eddee3113debf640cabb66597a623a7b8ec5efd8731e99208745f85f3ab1ab277e8f68fb67927bf602f8edda2d84b1bbca6ba1b19b1f304ac69d2cd382659eca4e4643cedc8ec24e5b097eca665af724bd3b40d29bf629a2e2f76c22dbe7032f75fe9f3849da728291e8b0c3ca1f14c1efe6c876393c367ba996c2c9539e0b8a12092f1c9ddc22e53baeb365b63155f85a84c8998676640c8e7a62968ac037edca33325a184549996ef178fee4dab11fdf09ef6676c48e4f19ab59ad8fdfb9d0bfa3c458c22d1ec795f40ca61161bddf3f5)
    (br 196
    (pk 8 40 0x27fbc3f84b68d6b5ce5ed51e068a0662e3d42b5643abe617f69466d2f9b69f7297b663f9784f99c7460ce3952387bbc127e6b1b69b18524541e2d602bd8fc36712d8fddb36f1866f5a6712cd3d1b6a31090701e0e337117c72b104ac1e233f89c36d55ddee13e177c77e9678d7b7e3fa9ac78e24f0d94dfc2f3feb9c40ad7663f9b4551b031ca6ac545aa45df4783f9cc21b13dda15e513f5b5a7b21cc614bcb5dca5eeb744f6492e71cd66643a741f744db6387ff661323f5dcfe53235eb9ce7d5fb83cb5b5c66c7e622f75ddbc3eef632310bf7a5b1991d98bcb3ed8c487d580ad31f8bdaefe4eb1e2c2453ebee22a9f471c6cd365fbdd1ced09d6edd7a5358fc3)
    (br 42
    (br 131
    (pk 8 20 0x3da63d5dc032d8fdce03f4c47d3e2f51f8765cb63d2709dc6be0b6496dc557d847e3a66268f12474c764197c5e9385978e3a7ca0f5a62c66b322b8a0b893dc7a39337b0f4e28b07e73bae2f6addb1e87a43eb0f6ea7c5f5fdc48a4169eebba1c24c067ad7c7116561f68b2769c109c3b1d69b65c51f3dff4fe532d1c9b716d5f51e3d39e2884453995a9fd5a0934f8bcbea5cb6afb7d1f6ed84b57662ee265f4f)
    (br 151
    (pk 7 32 0x2c552db2211605129482e45e2e72dbb6c96b54780b0a0bcae7d63c9f0db8bacfe1a70563ce47a2da512a5f3f82f5815de52459705c0c6cf1121e9d3df181e03cfb0cdeace2fe5b20950d8b4fb58f4971e929382efc45429ca5dec2725ca8fd8c24368f9365d0504df90af6662b5a61d2f35c66c569147c4a03f4d220a2cd38b4b6331d8523d16bf531494bd307)
    (pk 9 30 0x560d8cc687c5ea5385525639815faed9cba297461d12247d99b697d70ae8f4f3d82b1d0db66cca9f315115f8e49c13f56f52fa6ddfa7b6c8ac66f7b32cf5f59da08a09abd7ce21fd69fbb81c3a3b022072b6084f07f988cac6de3364edd2be33039ec4e46e8b9dadde1b767ee1d9db84b303fdc5eba1de9ac781b414f13b4d7e2b78bf8666adcafc5e717a3dae0db0f5f95a3d1b7c536ea5924957ec28adef07ad910a443762af40a81bb7667cc94e2f98cdc98e47b9252debe34d68b49c5d3942eca062536e5f5fae2a93e62b17bbd7e1bd31c89cad450aca61b42bd80345a12270d8554c5253f5e4694b9214e4732d13ab41e567acd6ef29d1e1e8157a27d706f4d3cd31e83885e2e529afc97ef0af4c762b496c28ad521b148792f7e59eac0f818a747993f30385e3d03e5f4cd93e70a0f19ac7c68ed6ac9c13f8eb8ee08db1791b5522fd89e7abf139ec542ba6198dbf8b30886c1bd3722b6147a07d68b)))
    (br 28
    (br 238
    (pk 8 22 0xbd2f5b6edc3b6c8b47139c81e9682c7ca7b8b0a0b3d0e6fe41bf0a890105bd8a67e27b938a8a414bc68732707da1c0a3d73eceb995ded28aca34da917c84b18941722b644e5f47a3e63c5fe328fe2af61b41f6ca3439332710e1b19b4a8fbd53c27a58f7338213c5a5bca3953c36d93d01494c30762c7f2b7e2154c367ec435e38bc9ce304562aa58bb05db6d905f27b25a9e52c947eaf876711ea3403620273bdeff4c6d88b5b645a531d5e8fbc245a730a8d9afb20edfc581b8b424fdea25e15c47f8d0157c7cdd2fa1dc1fd84a3d329c8e8bc870bf5cfdc3e0ecfb72891d702988fb76dca11c2af848e14f7ec5eafa3bf9c4fdaf45958438b4be3ec6dbfecbd416126622b03e5a1dabfa61cec93c49eeaf9f99)
    (br 266
    (pk 9 24 0x1995bdc74c6c4477ee73d966d6d92cf0c730a78fcf71b0e9958f7b1393b9588b784ed3a1d498e669bb4e3f8bfcbb7923077de1dbf01b5f589f2cd30f39df23109f3ceb4a4f8a478d79e6cc591adaa2d6b51cad4bebb4e9f191590f57e826557dc4f6199390a55a6c4db82f32d359a5a426159be7b60deaa5b6b4b8457e2c1b627cabed6a478e2770a7cd5abf662786f19ee2ef12296c5a306c4f327e0d99e4362cbc278b47d7e3e4abdfec6ac5b64042200ce989da3551774f94f97d3569e13f3036f7e707b8ac7a5f4fb5476bf918fe5e7c9ce7e1515b589daa2f58f7b91af287d86e2a4f082e478fec35f7cce2d6d540d5157d7943e9f7bd9de8c463f37a9f37c803fb231d3b448763974044f8dd32e8788dd3b9e7c82164f6b3e58debdfb7f09c2c16f9327389ef9c24693e4782d63f8a1fd7fb7)
    (pk 8 28 0xd287b16879cb4ad5950d8db12bdb30f6e9ecd6b32718c68412be3a620a341f3dd7c230931b3699ca78d72b19bf80a5eeb3f9911cce5c74e5eb61fdad1b9c22c327abfdb95f8188fd496b56e8bb741f710280895036aa45cefd845b242a7fcc5b7ccfc3df5656bd17a5d7e0fccf59fdfb7cf185619e35fa9906c798d74336717edb63bd1af6cc43ab7146ae5d6c6993d67ab0edf235bebc4e4697469f6f115558a6ad0e91ec4d913c55b3ab531e8110bd8f13db18fd1c3631270aa28554db3168a6fd9a7c436fe2d85fc4c83d13b8c5bae4b801fafe2f989d1a72324f0aa967a1eec80fe3a6152daf40f27e29fb235306687630419955f9fc3b19279c7dcf6273f7de1b3f6e7c66313fcf58b)))
    (br 252
    (pk 8 23 0x1a60b8b5ac548c174b0f63acd7e62e2566665c45bed63234f2e9884950ce983bbf35f781d8b8f227119470f10a9e1d98a98bb9cdec158b67afe22ca6db1594731d5815a7c8845b576ed3015f949ec4f32170c47e5ed17a7876ef10f1da67b7f7a8a5bd644f66d3b5a95a9a2d6b9d79249b718faf244caebc1ce2717c8265d1aef5d2fc2e3e5deda46efa3f1780ea6520fc8df29e18f159a34730f9e2122bae9f191f93dc505ca7dc5b0189497d30cda6bf6d54b193110e0ebaf3d82279ee2cf7d66b2a297f059929b4c6c8e71165b7a82f567f1222cc82d8d2e5b278f443999ecc72f8b518e383f4a36da66aecfbca5a3a5f2f25f0b0f62d5fc01fb82c3c1735f793dea778cc64a48fee968667a3f4bf07b7177ba9b27)
    (pk 9 26 0xa5949a9683e91163eca6c600daef5e4bbd7bf63c94c565fc768fbc35d790bf5176d79311da0cc17caf2baf679e76fa6b87623a9153e57aed8bc27ecad2fa44f70a2f1391eeb184e87d86960ed0a323aeda478ad8487620cbe4c79c5d624c78aa2ff6fae89da438d8fd32d6a1d94d1c54ad7f72c43ef5e42e1b9c3c8b5d52cbac4fef51596d8534615f9bdc3e62d0d999f3726098e312703ca70464fca5a1586730c8327df38255110918fc6586ed9db74e9d92e73e638f9b11cd8676ba3a66b5196102b9c9e3f5451ced0f23e7a263c35f84f62196500dadc43c94b0f09e38b34db718fefaf059957ed31daeef5d680a72647d305e8e2c9c163613eb03c4e6653729b48fde48fcc6b82d029e8d38e33317cd492d851481072777ddac321b82edbb738de94cfdaf523ae3a1af5c586c0a53c209c619ddc7964891bbcdb17fbbf80a9b07633a66b3f0cdee1e526164d83c9697e1a79041e17a784ff30b863af7ef58d)))))))
    (br 99
    (pk 0 0 0x0)
    (br 66
    (br 101
    (pk 8 40 0x27c1988fcbcf94bd0d04ccde8dca1e55fee9c075b0d033e4b61673b6cd62f47bb976fc493e223f08e8c2dee818144b66c222f079363fd70fcd6c6c46c77919e65224b6f71e8fd8cde627c8cff663bb238ef8e8ecc5d40c59369731736d861d99c5ebb918fc1626f46c897b84eb39a26cc5a3f0782e47db6bd7ece8d91b22d182e0b5a9f8ec35f9b6fdaee6586f4c0ef4cde7c86ce4dac477e4f2399988797ecdb637f57c7f319aaf3a399ccc6dddc19fb98d3d77d90fd961d9f05d862f13f8cdbaf9ceafde883e2d2e8b4874faebc03369bcf93177a380b8d18622c6c47041bbf5319c5dbb9c999c49b6a4cd7b3359f83d05ab6aabe76e22fd86ca6c3206742fe6b1e6b76e4f0799dd108b0d5f7b9fc5e279d3169993e63a2ff5)
    (br 135
    (pk 6 24 0xfdf991a5c7a628265b4c464e053970ceb37ae5ed4be7cac79dae733967773f7de2b7dddb90a3b)
    (br 109
    (pk 9 31 0x166471d05aa65a457727af4b35b03f4c46ce599791f897e36ef7cc45325d598bf0c71f719ba23dd9d5f73ba73a1d5246bf0d84b4aefc2310947cbba506786ee65011da9f5f8491b7abe473a191e979c4748c3b6aeccbd2397c6f1b0ed6948f0b8a7874fc138dde5998fcf591cde1e4db314be9f0c9878aeabebf36cc7dc748c665b239f95f1b77b1bf92d23bb522d716d1947b5784e2e4c65d60b2ed528ee41e0547c7ee28948a322f2dafc9e62651ed42f8db798ec6d9cce23f1db1c91d661325dd235fece0bd22e4daca43662fe06e17d7ed6c95e5d16581d9c8675a7f32bb4c4cc22d8fb54ba5abf34c49949145e33738ed050799608e4ce392d5b58679d479fced3b9c76bceaa710e4ddb2216a83e32f5bb6d599d7987c3643bd30061e02d9988f639149ec634e3b28258e53ac3266246f5acca0f63598d97b7e193f09f7193ac76e8d763b8b9fbc58d78e2f6196c363f5fd8f)
    (br 134
    (pk 5 23 0x167f48b9cb6d50299f8919b5a6bd7141d959962f0152cde398f4363f)
    (br 105
    (pk 8 24 0xc99c3205332d1b7882e3f87b95d3b4a02e9b55631fe141237786df314a99de6138991d5243e2452171c708e676a7cfef43d6531ac152f9dac93f8c8d87f04ac32d6334886788658be61d5302e242b82391d1fb3e18bb3261cb5f33194cd383c325321df372a3ed283cfc4dbe6535dcce2bc92162d3e48fb13586dfc850bba72ed482567de828a0ccc6a5890e7c8861d884cebb83c8539192925a3a33192aa31e9dfb118290b7721cce7e7129bf98dee72bbe488df329b8c10afbee86439393f5fce467afe2e282d75c32ef21dc4b6d68aae49c4e6649db22d32e8cce2e4cc5fab3631d1f91af7dc4632f268f8addefd8b445a6624728f91f9172bbcc2ca48de91eb06485ca526dd16886d3079ae14c46c39f7699b608b)
    (br 103
    (pk 6 25 0x1acde4a0fb3f9ba71e9f3521ff6ed32cefdf68e679bf6ef32cce7f61158327dc7637f4e1ed6531c8e01e25e0eb7990e638f4db4896c641e3f159991df353)
    (pk 9 28 0x1612df72da961b16a5f3179146b676ba3b895ad3019f37147c3c0f9f215bc73ca0b159cba6f99bc748a3f65388108cbea902b8ec31780dd0b2114ed4d33f00f7b948a85329be0905fc8207c73d35b8b11cbc48551e8b53ee76d57a62453783c5e03ee97c7e7f1e991483c527a7f33bac976f1d9dbe975e6e512808678fde62648903e2d1f2172f60993ad3e5b34f18bc665330875041e47d71ce1169f23bf02ce74c1e0b856b46653e730b4cb6c6018bc531641336b7f3580fc22dfb7e90e14ebe9a0a3e63416482f74837a328597905184a5905a3807de12810cf05ad3ed506620b644bf748f6aa5d9d92127bebc26a958152feb80ad3460b2ec7191594c50cd6171b78cc6913934fb54176179b91344a51f2d8b31014be7c8e60b83c5e653bc40f11f4f19f8ec3895bf836f8815ca523b3fe11f8f4cb37aeec6394ffcebe0f459aa85f4b30bc485124510a2dad035242848cd3eef1ee187b9ab1681c2fa1f6b19955394f90ed91d85616e56c9b4030d8f425fac4179650a75f30f5bccbb3)))))))
    (br 109
    (br 76
    (pk 7 23 0x4ba2995849b7b9c8fc17662dfcc6639694ed71339fdf32101330da8f47c8a568082e673faa183df3d21d09713281df3013e64374a3c36f9a786516f993e5a2ce3f79a7d40b9c98e98bd070b7ce267a9e9741e0235899f27d5a470b7172599096697653f8cbf32558f)
    (pk 9 28 0x5deae5a552868991343878e74866da1ce5a7bafa3d8ca2d2782e86867ee56a5baa90de21e4d3de07b28433553556361cfae8ce93a70b0f4d111518f76bd22bc3dc9a58698c328a230f30e1bbccb1300f7f1e7f5bc120f5d44cdb610b0ccedf8e5faf1e9fa0b86deac27f471a732b88033685994b47aa3d1f7af2b41c5f4d28a1fc2c066866945abe9ee8c45c906ff45f6fdbdea4bfaf17ede1725dec22a5f6f6dd2d47c7a0388adeca22c3589f319617af47c0843472736975a70f4d151e46ba64c4c0ed55ebcc74c5e8b4f96c5eaf8fd8d84729f973557f237795f21afe1b7781ad25b0793fdd011981c25acbbcf8bc7e47c69a24ba36f328399977be6120723d31771abe46b1eda9fccac2177e51febc9400dbc5688f7a1f8b324374deae4ca4240c61d6c330db62bfb676cfb03b78f76f618b7af358c8fb0b7a887fa22eaecc0199497fd108c71c8fc5660580e457e4d966af8c9995ef572633285c22bd47e1246654ba7ce69e3b))
    (br 107
    (pk 9 24 0xd257fe67ce5c667f0ed88c83dca24563a09b3338f597198f809fc531971738062c1261d3fd0cd8df6bf4ffa4aef6ee1622fe8bc1729b1809fcc6d2e1799fa7f6365309669f3b62644f4e39f6b245e7b3691417f9591f3c6711644c491f3d244ac917f1fd9c69bfe1049fd9443fda7b25d863923c79a2ffac5f261189983df356a7e96412b12265dccb08629ef99f98f49845a3be53e02be896a79ed1c89cb83c04e74ffe82e19b28c74c89eb505f10febe18a2b8abed305feb36b54ba688ecb32380a5da7842d13325f4ad8685fc4dadceafbe425d5ef9d27f2b5c4f6e5128659404591597e909b50f758d9773f91f1b095118c7160191c9e7e0f2c7ae9fc2df68c46c8f489e8e57cf4f6e26d0795824f9fe88e3d982da49efd325f810cd1d63c56b335a38b3db491ccc4dbc1f85fcc2447f694cf62f52866bc26514d3eba6509698e578b331129f4883cf6869853cc6d2a665333e6128e3340d3ece636991f0fbc22f88087efe6b18e37cc171b38b486c67f9d7c8f63c47eb4b)
    (br 105
    (pk 9 22 0x1fb1a26a5b485c3b6aad29710d4b37d98e518cdd3a3ee7093f8e4565999ae988fd2e7cf498448c5fc05f084993d4251f21839eaa3bd618f5523e66e70eccae5193feb318933683df21c9cda51f52d843b1fdf247d0ae2d2865fd0e3e6cc3272de599f2fdf78c473a51f5303df3299c4ceed14d2428cb9fd4a6c67f0915fe8fe22e491b194c731e9c429a1dfe2d15bf69cfab0eeb0cc48ed8fb4ce3de32788788f48668fa96398860f1a734f48d8b39d1f6988f8b3305f157dde9f05a3e8c7da2c36d582f74120b8eb08e6f9b578cb3579de12535db4cfd322bc84c2ed1145a86cac0edda74f9cdebc39f1c33566552c73694291885fa57bf9c4a599a5dfad21b5dbe63e4c9de7c8ec89b4914e7ac45118b618e6210c8a1b599c1ccce26598ec57b11eef62b7e8e615f7a6888c3cca126d58586cb41dd8f)
    (pk 9 24 0xb0adf6a5dea01995cac64496bd84845128b72bd4170936a8fc4bdc62f77e112ee517a60671f1abc2baf87385ee612f0908bbbd1c4991155356dbb33082c4a2f8eb32bff477c705e99cc160b530921dca7e04bb75eeb2ff18bdea633931618bd4cd7de2cd5ed6bbc71c8e63b1b6f9b395fd358f1bd16a3b5ac78b1b6bf7f08f8b6231d6d37a9afe6361ccbbf33ed16b305d8dded35fa3ac79fd1e90bf3a6bf9877a5a6e2ef33b09fc56b1e6543408b6e2ba915ebd4170f784ca0beb059795e71af82cfc7216ed9962cbd4af05ecd13079bc7a27f5ddc367f327137b7c7d67f32e12fcacce1987967de5fb6da65ec4c5d19b25ad1cace5db99dc518b32b9a27119b19cc69c73f58f31e908d17795af64474f754dea35ddc8feac72041e6bbaed91fc6d332bb72cf0c037e5333fccf732b2577359d4b4579e99bb)))))))
  have chunk_1 : ClosedState (140 - 7) 279 (0x50001140080000400000000000000000000000, 0x4000000440408001404044005414044040000000004000404040000) :=
    (br 166
    (br 180
    (pk 0 0 0x0)
    (br 14
    (pk 8 32 0x7d99b8afd0920736e2b8cf7c1e4e6d8ad74fd3a6fc88df47276d1be59b2537c088cad5220e6fa962b2072fa69c2cd9fa4e85ac42b51aa5b5a75d27313e8d7bffb3f6ecde18f17f22123225a3922a4842316c9c07d6ba2fa7d0fa43be6f0c7c10ebf42c90e90bea9d901dadb704e17f8cbd61d3eb0c0f84e1d8ef73e0b3ac9f2b23ea5a6216f5e5463f92e8fb54471465ef9c5ba324e6dcde21086ecdf6dcf84e0e42dd216463c5d0bfc4e07c03fb209f7dac570c576b3e584e295f422bffcb08ad4973420cf93f7d1a18f01cccfc847bed69e06a38081d7a3dfb58576d23e5896f9)
    (br 2
    (pk 8 25 0x43aec1e650c9a507df1534ac4db139e6d69c4f69b5ab4a657a827fcb14b55a9762a07cfb61a138a9f4a73dcd64737efc649dfb0cbd53da576869ad7ed2433e1d25977f3c50035e4cb472118f057dec62f20892f68c8fb7a98a1a026d9f32709f8cdb13a1b6282864b29e688279f7b07dde5628ff76d5101ff5e3176f08cafc8bef8ff695d8a91b35ad388b8c797b5c5cf6c3435ebd776137fb661d449a4bfd105f6b083a3466bb12c55b7123be237cc25ebd1c05f9829a18f1193f8c05341cd5e15db4896f9007d2d72023d138494b5b4a332782e651f5ca45717d9)
    (br 234
    (pk 7 28 0x13e5e9667c24460d4b5770b1d2b36e2ec33d082af3f2efb5a50573f8c2f48fb9aea261b6c2b34ef197cc0f74f6470767fdc9e659b6a89ee5ed54d77ae87ad77a6bf99fa64f7164ec3be6f1f2c4b)
    (br 159
    (pk 6 16 0x2f24ebd7e809b7035aafd8cc557536c36331eb09d77e602fb84775b2bf332e97866562b8cadcf84ff90548d6cdfba4fde8f967a1eb5d86d27d209f7db6cb1be4dcfbe44b61)
    (pk 9 33 0x5d3135afc22bac31584e7cb23f14a5bcce4c2118f0d38081f246ec3a4b7a80d4736c108749b6197cda5bc15a3093249f6469469c1700c9c5ebb2290d10c7b482593feaeb3cbf69a2fb4db833ac84f56d8d243040f01f7ef64b2c36331764a1691422028f9b74b6396dfb17bbca4ed9597e541375f320997a9f33e77ee29ea277ed48081c67589b194323a5b6c01d5e38e8adea6d9ea9b155d63be193eeba4ef6279b612f9be4d6f9bb60b4eaff271592b536e2fc35d0b37a7a1fecedfbaf6cfbf23dcff6ad0418a24d5c14682645f682b1f59bc13b21137ff66f884c8dbf59f13c05135109e2197d4884a377c31e86b64db9bf0cf7fc9ab166fa09c4b581f7cdf74cc52cf9b4c67d0c662f314b57e97aef196b7a1b1826fdf31965777848cc5eba81693865938c8faba9715901f04f1442631f3e6f935fecdb9a4defd1995a8668e32d6ef35fcc9cd917a38ac8482f90d3b4dd394afeec7cc9c452131999afed369b71f3d70496be53c5ea393bd5971a23eb5d7b3b62dabb54973efcb099b))))))
    (br 160
    (pk 5 17 0x1ee32f9bf6ef013d94dcf74540e157c84517fa96fd0e9f2658792b99b)
    (br 176
    (br 250
    (pk 8 27 0x39c9c24c9c8da572bd0dde523e8ac8b26dcf915988abe65304838736d9a6bf09e69b66bcf3e46d99ed5bf35a334abbb4e6313ecdd7869f7c56631f2ae9e19bb3d0cdb197cc560432f9869fbd7ed2028a36ddba999e465fcd39f1809d26918a78c054c681b494e62b07809493d0a72871ad90e6be8bf6f1e427cf31714f90bcf9ce2c4f1995c543c80f9b7779f2e2fe4739397e01e6992d8bca633d7e5a7ef09c088b8cbdf463c276a919ac494d7e9b00b6454a646f9d7f9be666f8abe67cef6fafdf38513cace7fcc145f1ac0ac6192c9b696be62b2281ca61595df0b13e4db185ef80b5bd79b70c788563445942fa166bf2cded93e4a72b368bebc99ec5)
    (br 159
    (pk 8 23 0x35dda45629892d32c5ee761cc0b57e714cc3a91520cefb2cbf4882e2f259f3e632c403fa434e336f27188bff22a0ed32569b7078595dca2b69ef839f3d917b463c5d7cf81c84f90bf8d9f17b4a6b3337b8b99d628137e1435b98d2d81cb25ea983a01a5a256b15a1635766d0b3e4c40ed358ad2fcbe62fc63497ecb41f05d22bb0897b459293e4572d380a144dec8ac26f4aff58acf9aec50bef)
    (br 182
    (pk 2 1 0x25a89)
    (br 86
    (pk 5 11 0x2b7cf7c66d246b5ac53b42ff246ec04c4f66bd915)
    (br 14
    (pk 7 23 0x522fd193c74d269271d33d49ec0e77b6c49acac3b7a01fd93589cc88e45f33bd4c567c97198e62cef7cc2253159f3f917e0f1096ca62b09f594844d77609bf298d34a997d36e9115ac5278b2667b0483cf988e50ff211a27cc59394c8d7e108380faeda517e17c3cc9dc517ac57da0f45f08b4aed2d164debda7cf646bdf237ce33585f4667c9d22f994c532b51)
    (pk 9 28 0x571bfdebb57f9ec66524bef895049da4c40e2c94895e84fa677ec821df699937d6d817998c8655c9ce9dea6f9cf8aff927c66d31d08c9ed3297ef7c4af465b2f9afcfb488a824a3ccbe668653109f22c4f97e3ad35dc6ab844d664a691188b07b449194ccdc9de23df6b7e40e165637c494c085e348c5028bcb65739805d7220e6245a745a0b8947d618afed0797604d2bf02948e8082e4e7b03cf9ee29298eddf03849808ad761081b7e5fc8cf9986613efaf687d35fcc8a3336c17d91777e0b9140ad6de4f97d6216c9df3679f677fe47cf58bca67265726c74099f48afccda6bcb4aecded945fb140719be719d3996077389e469382e2b084675b9c1399822a715d3afc0e8c2a273e8f9ef8abe4277b9f0cc58ae69a33d8a859f63e7f26f84e915f8c99b10cd76327c9b665b7806abb1a441767aebc24dc5c8a331d16764943))))))
    (br 161
    (pk 5 14 0xc2f9b17477e8cd9d17845791ee4f030fb4bfaa72c2d18e1bbced)
    (br 163
    (pk 2 1 0x189d)
    (br 198
    (pk 5 22 0x15cff42f94cbda743745c5d628796fa2ba478796fb793174d4647cf3db3c91708b0cdb9f)
    (br 194
    (pk 9 31 0x46d604f375549873469105f9e665d959d01279fa13879da2197a4a5b3d764464223d202535709c8ccb6483c47a5a6bb198bc097cf5cd40ca6cf476baf4d24f47698679e46769f32725f69aff37d7943127407b4b4e6aedd3b949e524533ce7cabba26db9d032da8f096bb58ccc97e885a5756a73d2359399024668d14272384abb2c3a798e2ead66de9a51c944634cd56a5e290fb3403778862537d45097f45e31e32d04843a2fc9c2703eae452902231d717394312c5e97c96baebd13666cf984909b7b22fd5c1ef9948c8ed7f8fd6c897ccdba3c29f2236994c74a5ea32f9916ecf9888a53d9cc6d731af6e18a5db89f8c1e7cafc0e530123b1190bd0be4bed2db248094c0eae2a32518c94be64f01f196d9e5fb91244ac8e9a64f38ae69f3cbe2799049cf9e537b34c09cec6c4d739c9c1cd72a742a39889cef4376e43a47b3cb8a2b4bebd269dc3066bf1973b54a75cbf2b27bd4a6f98524f9e96ac309821d4d5eb0db7be178ef12bf7cc740d6baf43a5e7cc047d8b4ee9c0ebf15198bc479cae295337cac34f38bf3cc97e39c9c577d0abb35ec854ae39b28e6493bdd7a62ed73e5a652114bebb27be6326db3875ed87db)
    (pk 4 10 0x238fb178c84a06c33b59e8221))))))))
  have chunk_2 : ClosedState (140 - 7) 279 (0x50001140080000400000000000000000000000, 0x4000000440408001404044005414044040000000004000000000000) :=
    (br 26
    (br 250
    (pk 9 36 0x15cd977be6bfba6aeb8c9c98ae05751b7c629d0c64bb92a8ac525a9360518a8b8bdfb32c6fdd7cd7afd99617e789f62f6e91e2b9fe365f346c918a91e322fed98c099ee4c7412ced5eb08fb665ca5a7740e3a02321266f691646f6711fcc9c1cc9db212c6078e5f98fe66d81aef6ac04a6f57ec332f25f32316cab98c045fdb471b6cee5866df01e088d5cdfef4b52b00b5a3959f7e5770b1f32747416cb3c0bbd0c7cf19968fbfac3d0f4b7e7ce89f27a89fb29bb93ed604bb991bfadfb32d2f8aafc662f1929a39b696acf8533f3b0a2f8d91c5ba6bdf192736e7c9b2f99098ff622e117c91ef02d1796d19b2f9f6cde37c9dac65be9bdfb36ef56587d369bddb7da6ddcb3e6e4c21953d98dea6c89333d0c6696a573efcb5d86cc007e66db4cda5d199b5ceb3055f976824a696ac740549be8a7bd2f95dab3691748f71614d3aedf8d1cf76cb9f45f545629f32a62077e58401fd0ee95d662f2fc432eef9f385a8eb36cb8a6bd25f9d17eaed2666b3237897a75f2c57070c4b4e671d5236e6f033e5e8bc5938f9ddbbcd)
    (br 258
    (pk 8 36 0x1923e51e12cd2704f79b710867d2ae77c29ad67765d99275da59a78afae1d2be79f2bd7ecb65348f398ba0f8149ebf3e523ce7659b6e2e573b7192f85fce5f84f79b6c7be4113be66dc276f2ceec5ed7298110ee7627a8388ca6541797ece37f3b5c0e51ec57ad37793aec5639beb5dcebcec99ef9afda4db0ede95cc455ae670388824d2fd914e9a73d76d90104d984fa60729321928ca696acf1dd77da5e764258dab36cac5e6ccc45efd8ad76c6851bf657a63e715c30db6ff1723de50adf45ed59da5f5fb73b3c8718f7dd91583eeceb867e2b5dce6f038ac88ceda6bb172c27699da62f7017158632f73e19fc867084e2d77)
    (br 266
    (pk 8 27 0x76938f9618845efdb7d5457a9bbe626f19d1a5fe4fbd89ad6fc8abd7ef9f2df5797ef56f7b34bfc66626f76e4676d8a398334f634d013d8d531ef864bc6bdf461cef67dab45f7e58f76619b7939f32a1ceeccf745449eee3a700a937dd4748fd93b78412e39c6a68ccdb8a81cc7594c6cc681eecf93e6422efaaffd297cdadf8d3799d1da66dcc4540e2c9d0ad8a15fc9ecc63340d9e320cf7c6f9ccd39a4c9b76305d861d7b9f2bfcf6c6cf61de95ff17c53b2769875126b39bc9cd580bf747f9da53038845aee0e93b18440e2177e11be66079c4d634177a394d7a6dd9edfe72b8ad9e4f6c385)
    (br 34
    (pk 8 29 0x38a3313e16f984a68bbfd0c9719bf24fafad0c8ee9b7272789ef976c27d7086577c27369b715bbb9c03dfb8a8d12e7d275db4c7ca78f5a4dbfda36b387dd9004cc8abb6f003dd7149f524ed326cf9278aef9b71be4bd993b5dceda13b799c03b213e9aff026e9f32ff36463c271a5d97af2b50677d344ad3aa216d69c31efcbd7aeeb32b533939f4a7369b7968ba9f277b38b84fb4de27f14f66d1585)
    (br 18
    (pk 9 36 0x110b913a477d693693cb66dcf961b5c5d722fa4b5216bafc040fbe6faeb3d17cf336c8a9af92ea6b6975347fb3cdb0f2bb2b20e793b4edf7432451bdb017273595e701c544edf59e5ce7213abb6e4dc33dafc56732790e86974fa5f5da767976c17013db481cdb9d0cf961e3085f31e89c17296919ecde473cb5690f2769bee793a73d44e732d9e7d98f16448998bcb909c9e09f4a6607df2e9f43991a4e0703e26c25da4b51777d18e9087385237b6438275ddf6dc0b879410121d0abb15039bedbb6c210e6aece6f9b791e15cf2390081f2936c660c79f7641cee95c54b27b9f36534da3afcb42a479b6f5e4394e6dccf87c5c5f45269cf6e747d3448a3e8aa14a762198b7e58429e307352d706774d3572982fbe07013db48aaec4b5273a869bedb8aeceed85207df36a4799df213884c8af86149a76242d19678eaebf667c27fc93e6b93884a74699db246c2cd0c77db31c913b4543c8b610bb6ca9229b74d319f618ff3b40e1f4093f512062c8d8500a33299973e8ed75e8a8bcdabf544f632070b216133f3c2f847d16a6da51995a9b5be079f01c55b74bfd98f32d84f68be2cd997f77)
    (br 166
    (pk 8 25 0xe2b567b278ff76c54db804ccc2f902764462f7baf5b29e6d5f9f6928089b4b9bc664e129c502bb658ded9637b8cbed413e5c561af4df407a4462710b64729772866d6793a8e4e0fc54b4db6791592fa19704db4f1757bc52d93c07aff4601cafc59aed9c5279f3d69b09e3efd80e524f10c8807d05f236c5e5441076dc57158eb59cbbddb469b73e4540922f50936ccf7c6dbdcfbf2d7)
    (br 160
    (pk 5 16 0x35abe6398c93afca6fd9ec27d584eae4d8445523c7fb0d1)
    (br 184
    (pk 9 34 0x118a3fe78d9e798ccfbf26ac64b1a2fa2e8e7b58b3e27f1cbe819d09dda3e78f596d1c59769c0bee9c0e82914b5179b679cf9dabf6ba0618f4a3867b2471a8181cf6cc79d157e444dfc30eb382368f4b5489da6f1d58bad7e32627b03cfb0c48f345f58af5e826dd7909db252d37af58b8cce539ec086f9b705f4b5d6622a2f19bbccb4be8ebf58a7b618cb3ced851f308fe6d957f936798bd9e338d29917cc9ec053a10aecb23593bb57e07319f7e456eb09478cced36c54581ebbe1690da3c5e15df035db47d6d73119436f0b633bad2bb7e58aa5aa2fb7d37b65e62ff7cfcb16781cded28be74c67f875da08d7cf19ed1f59be7455d3cf81cbeb0c276223be62542d7ed8fe4ed27c85b2ad47b81cdebb6c84bcda4c9be03327ba8285a03e2bbe8eef17bcced6951ebb00fec8db17d0d29cdb9a5be688c39ecb382c6709f36f94aeda686bd79b7471d31b78a976c529436f993394e7b610246b64659e76c2c2f93e4164894305d8689380a15ae23d751)
    (pk 8 33 0xbf4d09ce6bd7b844cb10b252d43ee784723cb25345f31d73cd5cd73a4dd584e6b3d04e7d326f4755ccf2118a9a1eb129a2e17e188fafb22991f24b6d53394934e8bd86f993e4431457768eb64488c91df33f6c52070c5bf4b51d67b64ac46db6799f0b6358a1865b9abd77be64e4d2a5d8a78c9b31ab8eafcf99298d3408777cc4320e1e86d892ba7a09c94d34057e66192f59f349ed3237bc3253226797867643a8c62a3c8abd369cafcef52d93791a4a076989247e64e35891d299b77b15cacf8ef4f6faed226bf994c561436f657e46eb21cd96b2c9b5049f194f4b531d8a6223a881c54ac7b93b3c5dd3dd9e13997cca62bf961)))))))))
    (br 34
    (br 100
    (pk 6 17 0x18d1c040f99405d711a90d3994a75b4a72a2859b07e197912456403edea590e7783d1c31e520209aff378491596717d33)
    (br 199
    (pk 7 20 0x9f0cc33b3276b93e9e5dbbef8276f845345603f3f4b0fa04332a2599c520f09c0ebf29a5b5cb27db7646c2a7c8a2719699f6a90b39dda3cd8efaee6712c77b7d7942b9ca3cacf83c0f43a1a62ad485bb01fd0fa2718f059cfef84de11caddf5d0122cf887077e431ebb12ccec2f9)
    (pk 9 35 0xecf85dd537c6fddc9461bd5a85c22f1464a73c32c5fb3e164e2f27235d78acbd7af25f562a1a6d8f3622b0b6367cb4d63e68d9e164efd21daa6df6c9ffd865ecfd18f235f236c6a9be8ccf13b780fcf94ccf742d1fed176d29abd5d9f3798ac5151bfed0b3df39745ee89f3f904f93dd61a2524f7eef92861c53cc9c2c9efd52f7c1e64fbeb16f2c3449ace3e44e7cb0c780f95531bf7089684fbf3ec218f33e182f3e4a48ca774f6eda38442c56c303d448d1de66ced61b7dce2f3d8a98a96db8539d8d4b11938bc471d9e2b5d2c805c69c9d1a1576fb4db3a1b56e717b1bd59e2b25813a3df0097a47896869f285169cf6335d2fa21d880fb9c57ae5d1795d86ee38b75fb08bb67b1fe073ed238a4b7beef7cc13345e52e5a0f4e99a1a4746afa119796c8e7589c5ba15e3990b2f64e3e7ab09c677d7a7cd36717ed43523cc4be9edfb619b71febbac336f0da74b8063d1927229480a5ad207151fe2bf6cde6ddfb12ce4df681f077f49e9682ebb7da3fd23d86d5ae8ccdb9b631e0fad2bdd3635f681a2f7ec54220712d1cae337c88cac4dfacfbf2c2d7b3)))
    (br 18
    (br 182
    (pk 6 18 0x9d7e913b48777bf665a962f348730f03e021dd67eb6e09c0b5439e948b4d5c39a091484bb3482ed68b47a4e91e6d8846de0bd519ad3c82f9)
    (br 166
    (pk 8 38 0x2f213e7a4e4f15311597af1fe34a3a164ed6beef90e868fa538cbfc8cf28c07d0be3fdad1adb93e3abd48b5a3576d2bb90ef913e124ad45901f36fbea5af55fe8be1e5fb4d6b1f6bda166da53e58aea8e181732f088becb5c03c148b4aecf993b64cb164ad6e80b2cbdf9f0b3224384f85aebb69fd0c79ebc2b5d6143a5a68aebc24863dda723e07d9e49d0d3937da3fd23cdba097d3120be5db3d0d6c5efd91c27641232f9dd2e959bfea1d7b9f7e5aec266c46936ebf53e6fb2de646d6a89eca721d0d16403c067df20761769c5932d767b316dcfb5840fb5cd7868be18f1f2db24a1813afabafdaf49b08b5c7fb0c057ef56b369c03fa6d867f936e7c8fd7c951f20fbe4fbd87de121c36cfb5d32cb218f6c80f8f9655418f17bd45b3364b)
    (br 226
    (pk 6 16 0xbb67bb73a33647c9a4eae9101d715ab6e2bf6c24bb2b04e1d8e02e722ebbdc9a87d91db4b1dabda73b48084979938cf9)
    (br 160
    (pk 2 1 0xe72af9)
    (br 214
    (pk 9 29 0x5d159acf3d8ff19e8d7a1a38e7ac62ed388d7aaba75e13d7fbb6139e8ae661eba194cca3175c9a24464f2b1911be5864d2789eaebb691981d8cdb247ed1399199499534522b93879b4914569298beddafc54173984d8559520710ef81f6f69f433602359cf7db70e66d2782e69829136c4ee543865f3093e78ca5220b8cf64336374c6f73e15192bfe40aaed228d8c04e7d33d81c4ec39f2e897e4bc7388c0ebd04f380a6992ba5b19279f08c1fb61115f0ca62e93e315ca9ef7db2a59f6278a9749c586615df2cf4d489962761b9c79438d213dbd7efbf25d162efe589cfb24a199e2781cc75d2ff1999d78ae3c9960500e3263cd72102d79d226d8ca5f0f2ad49a56110df56bad7b4e715efca40a5ed633ec7cbb42f1618a5a65afa3943fc90e6dc52394327328aaeda4171f517cdb39afc2c6acfbe42789f7fbc3e44be62b67858f2d9ba0c6eb18457a6d395a2afd31fe51dac7cb15efa35b2d70bc335bd97463c3981f2aa77e1)
    (br 250
    (pk 8 25 0x73938c673410e64df99962f679384e0482f914b9d37f49ae7bb2ebd49ecf32cf96d97e57312f5f3baf5779ea0e5314df3c6637b1195df3f6ba57178b2322ba9f6cd20b8bd346646a915cc85eedce9a40989741c271d2b964f6246b630939b3ddb41312083958572939b750d5eb5cf5462b2ee300cbe1f4cddfb2fd274beb02d4b56f6a3e527b1d1cd9ebb6cb55ce2a0499d9a12c71e7ccf7edaa658143c95d07ff22ef38b6145f)
    (br 14
    (pk 8 30 0xa4777de767948f37d25f3b3e3137d27baa88bcdf518442717ce2734329bcc98f42faa25710bedcf225b3e574b536ea59ce738297f99e4797e5865acaecb6bba257fc8f61df0c784fd77c9be6f938c98cad7ebd6ca96c2088b1f2ddb0ba4fbe74bfd5010f2d76d8f6c24f857270f5db482e731f43ec4e596c93ffafc8c7d7875f2fcb21c31e7f92d4df79c05caedba207cd639f594988cefc28465dd6fcbd785ef8fa43bb67b768cf291e213dafac26d9947d39ff20f3b5fa6ddae8521c07db3863d0c07dfbce858be6f95)
    (pk 9 37 0x73831917e7ce658b232dfeb247bcc71c5e1d5737d7fae2349dc991aa6326cb595865edeb3e5dfc9745b7cc47de73c7298bc645919632df5737db67b9f37cadf9cf1510367bbd8d759e4ede71623b9c523b4e890a9644f32537acf80813dddf473b7184f17c65a1c6bab84c10a78dae6ba391073df45f412b1ce7316635dc30fbb26615c8ee8473efde493fc5ccb2e919796c9f9105e185b57d7013d8a94ea2011781e02216c9d0b3b403cc95c2dac9d7e025f442d909e2fdd16f5c3cc9cb6c6bf46b5c37c9f9d8696aa3ced2b9f2cd60517c42d93307cb3a31e27d86db679e2e0b4fcf3eef4715845aabd0b7e5bf60276bf45e3ecae96af345f545d161b8b885b297fa47af684e591e6f90c67c1c5ed52dca0b996d633bb1f305cf97ec6c280090834473ba3afd0c7a145e2d3b95be82e7ca479b7a44fdd7381c597e50a2abb539a7bbbd8c045f843ed0b26dc9e7d75e539b612433f97af5d1081c7af63044ffeb8b9b612575f510a8cdae07f7c4fa0efbe433438c709062fb64943))))))))
    chunk_1)))
  have chunk_3 : ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x40408001404040045414044040000000000000000000000) :=
    (br 194
    (br 58
    (br 131
    (pk 8 38 0x2463996bb95ce5abe8b50ab30ea5c436f83c7d00c7f80bae6774ed64eaf81f09323a295f8535a5c748b6613a935c0c8eff7a17b3416b22e424da5774b475e58e75a8bc379385c676d0bd01e9296226948ede979c3317399f4cbd2f74d774b55f072f56cf6394df50d99ba6ca09d5dfa2132bdca52d47d75ce7f4f2be562bb3ccc67b55fb2db5d7ba407cd6de5723c12085c8a6907329b5a65ddecbb975ca78ac6f27d98ba9ee57b806b3df13ff4488725f3e9bc1736e97135cb556b9170ee9994de97d9715fa01fdf0be5a57d145f6ccc37ed7a457e928430a62525e8396624666b311d7e95919cb3d7ee3ddae5ed55aabbaf475348ba14c5fc093277b1ff948e563fa7f1)
    (br 151
    (pk 9 30 0x2cb96995a9fd8cae3169838e905c55a699792f50c34b7e3ac4ad18ec998e4430a6516607465b5ddce9a3a67635d37996cf19afca43c464bf1018668a10ec30f6995c171d2a716d118366639bd822232b1d6b6aaa3cfe1ee1ea3c0f80cbce3379c6145e5709228ce34a609b720eb96abb6d295ccef725ce7c989330782e01a09db18bacfed720f78828d75ae2f07806d95b5ebd457235dcfe62bd2a02afc54ffa6029fc7437ec99b5af57f34edbbc331a72b52977b4f19db3edae5b7aaf43ecaa6fa192e825799d7e7f4d5319f35ac546f484b7ec312cf714552d51e21b5cbfdf228c41c5e0f11a97a862aecf868c96bbf5d5681fa669019a77a3df5f11c6ea452d291bcb6477e822f9a67a68bd2279af79c5981fc4257a2b5c84998b7cf7523107bb8c0f0fba40be1e550c5586d722eb317806f53a338c5e6314b6aff3d9bccb1897b8bf87224a5a5179b71cdc532c1e7bb5a3678031bcad4731089449ec43291bca4da7683dbfc5268df8dc8af91ba1d3b4cb0e8491b5dd17849f39bed601da4de258b566d07886ae7f3327)
    (br 158
    (pk 0 0 0x0)
    (br 166
    (pk 8 23 0x6338ec86cf6e29b4e2d901caf12fb5c538a63125b1b5ea7856115e9bcda5427c2ab83a57332706c6609cd0d8af442266836df0f6990a27bf09dde1107fa98fe67cdc44a525e6fcbf04957cee822566f34dc76410cb6d93793da625eaf98adc50e4d1795c1c6faeb56e3aa7cfc9a16f44615f995f58ad7793c1ed92969abe116b04998adf336f2d820927633e5e866d4d51e2127999bdac852ad308bd57eef07be71f1bc4f8518faafdf3fd38848eb54056b1286c2d5fb41ef5e9a7ea6bbf3666827e67a83cdef9fe8bf9af50eeb312be123ad6667aec9740ad6de5f8de4a17277226f79c8bcde56a4f2695e179d526d5af5fb77e306f5b4dfa0f089a7ea4d7ab584eadf9e9)
    (pk 8 35 0x63bf231d229ecda0f2b4ed18b5bb65b6197d1d0926f62bf46914da6f8d886018e62510862245e9aca726631e25f87938331d2305cf37ed7ad71241e2398841e9e917cc63628f9ca989b0cbc6468995341e572b4a62f3cdae0ef73b425b9164ac6fe31c894a759afe6456b89cad403d913c4f737715a7c9493fbc12c34b94cc535f31d2a1ac8b77ce86c53c1e211cdded91d338b2bf35c7c52ed5de141d639a6b5f8f3fdb0ca40ee5312d8bf6f272fcd3a3e74ed609d8df9a18848fbe534cc0cc9dfb1651fbf3a2447c7defd707822d69a0731428eaf58612603136fc74665415c499b582eef2783dc8639ebf291b1493c9b618cc0e9ae76fa0181ccecbb901424dbcc4331b15530447377f9e9)))))
    (br 66
    (br 131
    (pk 8 28 0x56703e5b7ba06fd8bcf50bccf34868500d7cc49a3b00f80c6990c270155dc9b4d5d2fd2f4063d54343e8512612f05d381f61d98cc331eaf5efac628a6b13a2fbdcc5dd101f76dae3347ced7399d2fae9eb929e9691daa5637b5534d366d333b9c6d9d2ebf6e71dc334e489e566b453689067ac9efe20dd57d484fd60cd3c1ed3d9290cdb609911795cf51e938d69f0a13a6d99eb5fbb8b36bb25fb57c741497dac1ec30b503c0a6734d7455e85627f7358f4da8b41722a44d93a24f7520ed8935da57dfc454f72f13ddeb7676c7181d7c223fca4c4b08fb8acfe619e6654d5ddaed35709c093e20f69333a40def7a25f10f1034dad37b844d77f5eb957657692f3884ede6d0ecc466125732aed14bbbf6d5a062b3f82e5dafa9cf)
    (br 151
    (pk 9 29 0xe4f71e810899cfe570f09305ce50d1d09d91cc82675eb8ad73f91aee3aa4cf5322bd42b99bdcf91596dc4a5358d664659bcefc23bf1e8e66ca9ef2ee799751a067f1aefd66655d575e8e8065338e37ac89346c64879fd9ec65773acc630af89d3a33387bd59e3f8088cae0802112d3bdc5f376491bf0de9819cb8faa5b7e095aa3e3d694554e224875e6868aea642f14331b7a88701b4d890ade6d32c658c9375ae8c4325d4c220bc15fd7a34c14765d69a9077866ca099846a865221c119df8bf336f03db2bd007a6744ba2d2912b32da3ebd2ce6eb215a56229b3c1ee75ea69bc435982ed372f52fce7cf2bb18de9066d335f1d912c8a6bbf067dba91194a9bd6ec7e9d73a5d6683e3d316bb5621bbc6f67a300c47a67797807d9f7a17f9f745fc4c63aa4d31d4b57e53920b4e62de3a2fd6f52ee297de62aee703d7ed28b22196dc6ccb3d6a3c04a5ead34d0bcae970eda4a6f60805052e0f2ee30fae4d20f45abe97e826d01078155c4a12a935dee7a1e9151680afced6926c42050d83d07c13a5299688ce4498169c14de72bf46450141f5dca486297f3327)
    (br 158
    (pk 0 0 0x0)
    (br 166
    (pk 8 27 0xf36dfb917231dbb6fd8aa8490bf4c5920dd779966f1e9de334f2e939aef4699393c6cd513ab89e1b5f89fbe9b41b52bd011e9172bbf6141d9c9d38afc1e4f6cdd85ed52307e900a13b555cb774ba56e29112d8219a29780a362da918cccae726d3279d057ba4e3cc777e3bf65c49e1dfec27bd126ac7436fa91e4be7ca2facbaf33579244f121db4c37f33e6d59f38195cf9af4bd729e5e80ca4c30f13ccc2ffd9f382eff5)
    (pk 8 34 0x651a74162126853309d5a6d5e84f863a0b8844abf079484fc522f98c6c54c1b2b15c1d126737af5c4435fb19a0dafdda13f7809345e46c63abf2be9844524893b93bd35f33e605fb237ab22f34c24e7884e628cca611bb879810922937e62b165924f2314ea89cbbeb1074d5c525558c744162317999905bcf9c28120422f98e95d9f6409277babea86a4ce86d62cb54739e4bb3dae527ca9348a6df90514673107a32080c2bc14f6997ff319cef9acf00d4c0b29f0614758c765f923aeec9a1989d8cbe8b2d947d2e5f8678d880f94892fcf41e1e9bc0622d2680c82f9120ba3e2b74aa8641d52be9ec60952bb07f78124fae5dc22020b94afdc8bf9a41cfd302ed31a7311b118030de32b8eba7415f80b5d4cd56bf9e9)))))
    (br 131
    (pk 8 27 0x1ccf52e5b40c07621297a1687a037a93994074b97b5f42d76e83ec9739fc3bd3159aa7274d93320cb4da4532497cfe5e5b35d98c5c5f7a96a44bad76c8b525f3a05d2fddcccbc065b6aacce4fe111d35f4ef434b4cb36cf35ea46680b938784eed05a83967ca5d2be2388f7dc04cf5f5c53298b9cfe0baee070662c9fc9ddaa4d719b880facb3f71583dd9525ef38e893d45619e7bd9744bfaceb5592bd1794acda66bf557c4ee27f4f)
    (br 151
    (pk 8 26 0x1a7863abae717a5abb73fb880b3ddebf3d97e3b42bd43c8a7a914a84ebf9134dce365d07311892e573fae801a5a31759e843db2fde61265fe318a29383dd7b2311ef114b5fb553d0910809b5c54b9150a3ec5a7c8244e7f1d159013d9f25f43cd7d6272a40fa25358b6436a583848896ceb2a660d8af22a6714ef2710af42703848080321d342967c46989a58660cf5cf35eb56532dcb9ccd969887e2ef9a1e625c5f25d6ca934f9c1f3c416ee2903958edf64ae6ccb995ded3159f39e2fa10e4e543d322994a6ae2a72a3ca5c58824462b07bf066c5de571ad1df9e62fb2d09f9c2f6d2989b5b1d9ac2baebd69bfc1)
    (pk 9 32 0x15c5eef39fd9f3d36195a2bb5b3caa8592462d7b919f2bd29b4df39a0549facb3770d6c33312ef29be72e0495745003fb20752cb23e8089cf95277b4d7ae26aad90209074b844e7f98aea6012b7992ecf0acd0399fa6bd158546c2b4f33d4d966782709d0e34302bed5f5ac49c8ea44cc094381347c5a652295b0454d619a783be232c1c554778a06c43a7892f90bcd66611231d410181bc6077989fa62b80f8d9ea6c42d9d1297d159962f630bfbcae0933649489ef98d8ad27fda38b22657da971d8da01810abd82ca7ec9b2f9fa9ea7aeb4d0915b8b657e090249c7f88ee9f2f431593dc465c8b6724e4dab11758872a01bd4cd885ef983db2f511359ad37e6ef0148845fb2b9ec4f2b1afe6911995a3b0ad7fc51237ee2c42785c4bd44fd97374424501f36e0f369f2117ec565d65716c9c4bc12e2541236524f00da672af81246afde57fd5f33e665bd534c5ef4d923086664f77a5aa061b5e89c722a21f98565e57d63e5ded30daf57ef98183666b04fc5de1d94c0ec3279794d527cb4cf7af934ac2f278aca6ae911d0ccb29a314ef4658cbe2c608e88fe7ae7f)))))
    (br 131
    (pk 9 28 0x5b7bba287dab08848fb874bee1ed9f2e51171985b3d5ced039b2225b7edf96e88bc97c797f09b7b5f658177b511ef1dfabcb255140c139fe27be40e9a744d3afdcbe315b11427165e0be51f39e27959ab65abe768479c3fc488b875881a122b2da35f96c947728445efd807afb2c3c857d13b551e21d08917544ed2b85ddc334d698b9bee452db8a02fb89e9882d54bb64e0fbc40a5c977b3281b2736d49bf6d3738bd3c6227b7d26ce600c84ac84ef769988ec9a3b79c041ce29b772ee243de44f6fd8bf88449b73abe1db3d35f235552dc7dc24c73714cf21e48a113e87d1d8cd9eef62facb03b9d2e714ac994521d87a4e3303b10762427bb83b7176ef98e36459c5e3ca05c886ca4acc90b1d03abefd93cb611095703d71f77e52e3315b26455f03424f6bb89fce658cdbb60ed89fc161d67a3de934fecf2b9da8e1e4c4cb26c7ada9ed5ff776d77272f5c7f6e6e84ef7613555c9ef4a5b2cf7e28bebd9a6a77e8081cd912650ecbd4f356275b2ec0c4f7c84e026632d74adca6a9783bfd8440165f36dfb3170edabee742d93887db7ab5f3dc7bc7239c9364f75fb159f2fd6adca3a15eaf1b3)
    (br 151
    (pk 9 29 0x3ee3abf1e9486d9e22e4e0bbdf7156240c17c8199b1591f629e95deb1fce310567f63ee97ddeb1ec3ed80beed744e7a883a3b39e967397a35db8e61b7c8769982c16a4ec41e4d6d0ebd82cbdde13b3cf109235045e48b1157107e98e79a1139c1acf02a5ffcb0580f2219957c97af73182a063b47265b9176e2f76d9e0f166311244aef23d0d03160526f6eeda0b4ddeb1e66c3da332d8e81d7919b3d84e3a1b77936069233466cf7d3b4d9e117f0cd9eb1e16aef293118f13e48a07078ada749dd0baf797c05a6bf079daef2758f151fcbcbdc917a9bcf868993859634c76e8cda5c5ed57459212b1eae3bf552e8b713e4fe5715bb8110289c369122a060d836d3f7078b039a6ae48bdce8e05bef770eb8844040e127ca5c8a7b26d6eeb0b247901e91165e66bdc9b010ec5b2b2440a7ca5f3d8a8760111017ccced9782e9319430f2c5d59360ecacd307ba05ade109cf75b74e1117bf50fb2c338180bf774f757e53b25aa110ec5e07570cd2fafdeac95265b6a9db3)
    (br 161
    (pk 9 29 0x9e5367bf2d843caf43d279395dfb7e974d9fdf788bff9d962e9e89debdfa7cbf7511924ee366712bacdfa9ab1e3ed515b09c27b35fbf65394d942227bd97973838ef2cbd789ca8a62dd9eaba25d3561eef02bb727bed5ddaa117ecaecf2e8a184253f115b0bb419bbc2a36a8bdf5607f140cae87c9ad56e8f9769b7db0f5c49ebf3d8b2d561679ab4d5267a69d38ddcae2f7f196575d38affdce227fbbf8365bd51fcbc1789d17018f7330cdfca866e3c51ced571343088b517935fd76a20aeae478661b2b6238e9b0876f7156a95dfa2fc31171f36d8ac24ca7b52ca49f74c47e535a61377ed0fbed9c4a7b229889fb1e44fb32699611598493ef4d9ef3f2336a9fc6c19af71845034befd83bd5268d8aba2e21e4edc3354fe13843b9e4883a5e928cee9fdab359eef270cc22e2b3bb8972769b5422fd8f57e7f57725987d8295132c8beac12ae73c0d0f9fcd9bd3b413f1bb89aaef986ca67f5e84a33fd85bd9e219b3ff6c277ceccf773bbc7671077def909d9e123d69a8f0da7854aee975ce2f715665b7ec9e0e6a92ebde25d337ecbbce31791e2b17b115c2717cd097649ab67162bd61745aa76e1c1)
    (pk 8 26 0x5d0ad75cbf6d5a479172e99d9dd7cdea531fe91e45d05845589858cc2752f845b21b29f6cf74884a06bd395da8bf497c2fba4e5f9660e0565ba214fcf9c53047e6e229b2f0c83de7680a0f913876f7298177be704277cd89c4edd5f974acd0f7c6662b0f27c9edd3bf6210784e0402ed1d77e79663e7b205858d7e7b711381c76ee19aa287dab5d7ecb3bd2fcc5dbba70394c750668c60f934d5f7d3014c73c1bc65ebb4bf19abe76b194e44139994e2b038762f27915dbabea4ca63ac6bdc32eddcbf117455c57b1e2083b18eb4ced938a84ee5fb58f3df65de1b7f)))))
  have chunk_4 : ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x40400001404040005414044000000000000000000000000) :=
    (br 90
    (br 218
    (br 176
    (pk 9 26 0x53817a5c76acd2a629cd134a9611827b136115db6cbb4f045779e0389012afa40e48c7bf1fc536f86281f4b03aef4cf71c9e126f64f4e0d852379e77df801e5dfb5772dfb64497f1cc4cf5fe33bd4b649fc0d4895c7e72628f77ac1ccb94d1809fcc9d65f93c034f97ea66282718ec6b09bf6993c2d77039ec36ca05e96b29b55058db7ca9db04a39b7494817a608241cbf699a7678a427dc07c934aff197f133297e8f76411d869d7ea734d33e40e4d8e64fb935897b76d940cce2b8ec566f91a04e4ce0f3f177bd7f14ef647d3d220f504c4f7ac9e2cc91c73064cf1f643b3583b557e1111c5a38e46e5089da659bcf64f03b54fe1d914ac8e9fc605ecb1b111b19dad59892c3216db118db16a60885a97de0ec542a122cd31e845fb090761afe091c086334b1c5863c53bb995f933ecafcc63b72359929038aca66247f757853df81c64242e6f1)
    (br 165
    (pk 5 19 0x1a1fec8d928d7453e160702fbdc4b3147714d58f0ec56c3)
    (br 158
    (pk 7 27 0x14e66ef89b5040e05034362aef2b80e9e47d34d196a66adf9c59c3ddeb3da632d9c2baed9165faf4ced52bc55be94c0b07e222e3b6cb10366f7794c595fa41b778c8acaf7e5b7d29fec678b1e4d73e6b35ef551bb848c75e9bfb632fa76cb3dee5ffecdb158795dc8ba335d63d35a60b67233f)
    (pk 9 26 0xbd05c7619962ad202290b12d5a7f7d5db4d85aac311ec9949e4f957b808cbfb34c59b6ae296ae0222b1e32f8869feb2d2d5da71f3c5866db56479f29153f7dcd7c5d887605eb29784f7695dc77e8941ed30123e3b12cc8095f8b7cd1c65e781b57618d0ef582cac1e479f059525f0253239a61e95bb720ec9a7d932c54036a94ddeeac9968d1ed615fc73170c5e394a98b0fb6707662b9576017bc9b6d9dbeb23bbe1a33afc4a3088e4bb3118959971c65cf80f1053ac1e25849a656cf194362c0bcbe11e9a5a6ae899ae7c04c8cbb1fae30ccbbd6b94c62d729b4d92a5ab9c4ac3c9c4961beb2f5e904cbe0f39e2a45cc9114f9dab1eaf058898cfa6f40d649ae2df30345d1d60b46230f152f3ab1f377ba206eb027682d5c4632229fbb8ce36ab8171ca8adadbebbb562b81239903d694a60f4fdec74ba5a9a2c32bbf6899bd1f7e80afdc41c3b34c6283be2465364e19a1586d86329acf2eff323fb9f36ad9e670ed85fb488a91bdd1cc56fa6b7cd5e0b7cc1e9ade235358f3f))))
    (br 194
    (br 131
    (pk 7 18 0x9469bc567f6abdd9e2519d9e9a01fbd76e7fd6cb33f9c5d137704c0c8fbf627a48272da2f2930f051d47dadbe0be683c1cda456b49a0788242fcf36b8b117b9f763dcaf0474b63b23aeea42edbdc5bfac1ef63437aae863dad5d9cb4dee0f159fc3b4f)
    (br 151
    (pk 8 28 0x2261d9b47a12d294aa1e9a08941631cc3b543663d869a019bca72e7f01311183cfe53631d37826277e05a72cddcf34d7f761d179aebac6c923a5b0e6a6bb29739fd18ff34c749aeba2e9bdce5b462b839cc13fb1b0c072b6580b770a63b6c9b32fc445717a95024bc74a62a65a26bb95d5e3548d7672e37e9a2f00d777da2a52d97aeb11b657afb4ef29b5e7b9c0e1132b3f99d195f4cbf0ec4a4447c401f079a68f6f89403ef9739a73c561d8aea68c1df161b5a4609a6ee6195aff1964652df0394cc5c41e898abd85ecd26cf612d915ba571b)
    (pk 8 29 0xbf9a15bbdbea59afac0e8c19bd64f12136ce526d88b18bf1889679940faccb778099c1efd156b8bf9c39bd9f3091599d5e63c32376ecb57f9366d6a9a5c8a63b2689156f93d04d283ac83a60266e901aaec3169dbe4ba687665153e45a707c12913d861d80e3ef17f8c554b6a80b4ced6fabfdaca6444f01efcac29e97b0db61b1e90ec5a757f9ed7a112903a4457f69f6887bf6202f2ebd48bf606b5d92670793d04564162d3298aabc399361dec8cb636a809ec9e5709038bc546ee88ca6d50100829157e9694a5d5fe579ec2bc7c4623788dacd59a64cb40e5a789975c718a6d6f540df317bdc8dc444040ef1b54728c9a05c439eb01f1347d8f65366fabfff598f31bd9d12ee9d374b89041d7652aff3d8eb4eee7f)))
    (pk 9 30 0xe2ed51d9356c7b4df75eea5a268eed821ca4d222e39ec9b0fb127b9fdd0ff54baed6fb2d4cb7447f9ad02489b76b576a19d6a9669efba472f1775a04492c5ae3fccb44f9c6acd0b32c7f91a38887d9dfb5572e9878abc622bc7d877cffa7138b5e3862e831f4c75ab64a26fd08e948b0a1a69a798895f305a923dd9db544c5b512b56b150bee7d91136ccb806da9f2823e6ea3e5d4520a26c54b7ab560e8c47467e5d990a8102c25cfa47e02815d949a41cd21269f6e8fb894bed0da3576c31c8e82659b6d5b10263a5f48858bdc422d53202a3b8b095d7ee4d276e3eccd1b6ef4bfd2e4d246fda4a4647d27b4aed6fa1214c589717045e5725ba48e6457df43fcedc937d398db8f906478e7571a192b9c51da652d54bfee8fdf302196a918c52db7d2bd44af23b7d6200ff476ce5d268b7167b08fcaf63ce38cba1ca088c3c658394b9c2b7cb65c43bba32ccbf432e862fc2639c9dacf7eb195e8d616f208067239bf4af090455df33794da58dab3fcba5dd94bfc1117b9ced0d87ff79cb3d9275cba5585ab34b2c530714ff4d38c97fc88bdaa2779)))
    (br 171
    (pk 0 0 0x0)
    (br 126
    (br 218
    (pk 9 36 0x8cf99f3df09313dafc23df39035867c99825efa4f9dd994c7de072eb3d7e57ac13fb1b366df113e7aef537d4cbf0af5e3805ea567cd693aecc51cf33794c558d86cf769d9e5fb03cf83d0a76896edcdb488e6fc867b0c9ddba457669f99a54e7df931159bebb15a91537e0f8a60f766833b3327bbd46184f7e2c8864f191abac4b4cf0da609e16df890cc8cf81ca774398732b0129b675c096fdd30de6d363fd9dff957177dc22d576c5404938caeda4ded6ba4f572efcc57edcf9889b67cfd459fcf19791afe774c507c64226d1b74a381e684203fb264eb97ec632562fcf4a88d4c1291477efb73e1ae689c0d47191fefd2ecadb33f9e7ed1cbaaf877ab1e15efc4b76cf339348f7a188f581a3142297d498cbd504b551f3698ba9303465a6531dee057a94c9bf36b91ef5ab36d9c27bb8324eb1ee881daa117ed862d84af)
    (br 190
    (pk 0 0 0x0)
    (br 50
    (br 160
    (pk 1 0 0xb3)
    (br 182
    (pk 6 17 0x4bcd7baa32cbb5746edaebf635eacb510b379c5d9adb0249dda7c8ae04272f09fbcbd5f80c700449b6e75d42884f917e4f36442bdd4f)
    (br 226
    (pk 4 12 0x59a5b24e95d226f2297b4562f1ccf9)
    (br 109
    (pk 8 30 0x1775b9ce865fbe78cf37b873bd58d1472976671746439743eae9ceb01cc8aef334c0f89b75b71ce96bacdba5efcfb085ba21e7ce7f9742dda08df3e79f3e59cebbf91b46b33df2f17a25ce7777ced379f604eb67839efdd15dbd8465f9a3857622c04ed1ae7e965d32e8ad8ed2efb9ed2fc65f33e68d1d2317d63c0f1940873452968e9f7176b23d9b7d4b90e1cd5c335d124fbdcf964fb6e3cddbbe471cff20ce7c79f3b564fbb405a4de7d9bfa652cf6a5fe73a462f967f3744e97e27ef57e52cbcb64ff39c99b7df67ac7b59da04cfdd37a1a48c5f35f79afe7db0f6d77ef5e03e3da8bea8af45e46f3859b77e5a6f98ce187cd34ed77b3c64d607bb3e5df7610cb0b18bcaebd16198f2c31acccc9bf4bb1b0bbdf3190b5db3296dbefa2f9bec5)
    (pk 8 29 0xc6fb59edf4709158bcae438f68fb58aa8989220edb69663c7fa478f966dc8b9f26f76d2ff34999965fc897b47da2faa2b14c419c883d98d66bd233779ac4b546ac6afcd275b65d5db2d22392b2ed5e7d1d63c3cf49fe91ee88f68fb58aa89cc2ccf58f598d766043d607fb715967aa825f315ace5a5d6d8e51f3680fb941e5732b4aedacd4b314503cf85eb377ac7d44b1e2d3c1939bd8914f69434a71f4de6d85aa27b3103e19aa76b0ff21d73b4c3caf47361a698e1)))))
    (br 134
    (pk 0 0 0x0)
    chunk_2))))
    chunk_3)))
  have chunk_5 : ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x400001404040005414044000000000000000000000000) :=
    (br 186
    (br 58
    (br 107
    (br 131
    (pk 6 26 0xfee6d057959b25cebb85eb7eb4c1e83e1261796c9b5dd2d59815ae44488b47c37ca6d139777684e7e69d7d2f8b7a53ef51ec2c5e6d07887d37ac7)
    (pk 9 30 0xe523b7dd6b9188d9d2d3d8f92962eaf9ce1af0dbeee31f2671f31f566f8a67e01bf8fe8a5e85a9edaef9806e27f17bd494d69ade513b5dc47cb57d960b563025d0eeabe01bd67c237f97cbf048b7ccc33b6605fe848eb19fc171f9b620f0481b332aa6bf9bd4a636dbcf9d7cfd579967f0ce39b573612c64f0c7887643362d959a5a8f8922bd7895fa2151e7f6b849aa186c1e5980df37a93e90deb33f94863cad2494f9c54fd2229096413b785bd798d8b0accad0793e8b94cf9a6cfef571798de3f29859e6378d9fbad465a9278c55a9a231c2d93683c592b0a4ad5f9bdfa8e2762019b5f32783d9472f1092bdb2bd1789d2eafb18fc5907806f57cc471f4c59938defe56a384ba63c98b716510d2d2fd5f10da5697121c42274514e8f18b8aa4b3328fc36c97cc2443ca7cdc4ca1e3e53c4b4da70c7be4dabff362b4cb15a2762716fc422b5b47985c7ce98137ed3a3cd30f6cefc10ce52657dd39b41616b3b79c47fb2959893188a45ab25cde09338e290f6cb5cc6bf530568f4d63deb13))
    (br 109
    (br 92
    (pk 8 22 0x3dd1af4590e615eeb9e69f5d1791f1aebc1624abe7ccfcde1859cfee2afa3af2b5cb7cf33a0670b549b41eba56e904f96c2dd546711b4797ac22f58f73bed0f488b1f8e494ad0f2df57c0f9f6aba67b9a6f9cfb6a8f8d73ee4bf02b5ccb48a0b0cfb357aa91c7275aeed99617bf6600cf54773ad2f4babd093178b6b26c2f7126ddb019a7c557c57cfed737defdc7f76bb66b4db8a367dd9f084f43ad95f3f38cbed259fa99)
    (br 74
    (pk 7 17 0xf99d41f798b3d0e2d4b49f45389dacb2b4799878a643246c69fbaf1ee64fffa637cddb77b5a32122f3e6b6d2c4c722bf2e9f320b9282c643313d6714fe3fcbe1648bb5666651efd0d99466d683cff7e339f7bb08ac8fc338e898667cd975ae28ff74a4d6df2c21dcbb6972dabf479f344ff43332c497392969575e0b8abbdacef25d9)
    (pk 9 27 0x41105fc65f344d492fa4199cd1f69928e47691beeef52bf691de4b8da9179b46747873218f325217d6dc5ce2c3db493c55a547c86de470fccc7f7b995e433ce6be9128d2d54cd9fc6939b8af76b18a62e81eb9c5b651ec46642f99160b1248b4bdd0f9fdadc523b8be67f464ddd1af08cda5eb5fda81987f8a2348f562dc474e29f66d199bcca37929c4de3ad2abe1e714de7b8dfac75a5da81fc617ce2b10cfed99ac0f392ce382caa866ab24765ed45dbd8b44f38bdc8da4b62f1fb0dadc5617cf6a6b8dd583a1e0a7fc63245815c57efd1fd8f174c7ee33e29bc4a399c98db2d20b391c8cb6ff3e025bde5892248cad5edf82e1b22a3e39be6f5778c863f4b084b959da95a9f0e86459cc3c3f99faf1bd947f07a7d857e65188b0c78e7fa44cffa602ee919fddef57cc1fa49e0796f3943eb1ea3d1e263f996132afa3fb6e1be7c7332b0984c85865b6d37af25074fb4faf50343e6961eb0ce8f235f894b145b5767ad)))
    (br 105
    (pk 9 27 0x1b857cc566f1f33a96a1f3d67c5e0517a5264aca6bb5f2bf1f779ee3b8cf98ee906c4b5c32ce5dbb83275fcd2a4c9bf7694f94896d7ae573785de0b1216d0a257b77027085c167e326cf198e7dea57c596ad74b3523f14e3339bfe6648eaf4bbf31fbbc275c1d109905da5dec6fe0c7df195eb16661159d7ad7d132c5161e09693e69b7bbbc56c209e9da63a21856a60f3bd222c17f69de5ef53fa330886be4b63e50e01b9b4be64db86432b665fd1f3aa8a6090ade7afd93957d1be2dade4c0f454b4de4205ebf785b16a60bdfd85cd82f4ac40bf66c5bf519857a42f8b2bcc5dab234f8f3d922a0be63a5f6cc6297dca46f9c7c23f717b9b2d8871f1184e9d167090ea32bc4766af82eea44dfd9049cfa6ee6b0b09f71c5d236f50495f7257d0e8fb59194db21b2b3acd877dc33cec20bb32bdd12cebe2f4faee463e7d5b46199017d43cdf2b51a53151b58a5a0b86f10fc2d85b2d2a441e611df705e957d3e191f95985182dda1b7f0e859b229b6d5fe40ce95f741e69af857667ec7b621fd982ce94c280b1330a3325669fd631297f058bed9f1c6660fe0d8f)
    (br 131
    (pk 7 21 0x1075ddc6fbba5c5226c894f932915cae28bdea0b8ffdd5f2b018b09357c8a52c27cb8a89b9b034b6f51f878c77c65217d9c42afb48aaa7dad3d7ef9882ee536ee29f225d334bf9adedfa6d)
    (br 99
    (pk 9 26 0x3159a448a46df1582d1f2b4cadf76ccc74e6c73a44906ebc3e615a4c4ad159ca98d2a61b7ab7e5c77891d29af4feb39f0d93a2da548b0d3ef70f57c24dca6f059582ccd1f4be9a27b4f9abb377c28d6c474cb5980656ef9d3ace39ca2beccf94f878533ad69f15b7d037eabeba39e18e4b30f821d21e20b984e221d1ccdbe2caf0d867041e0de910a2c49875f4fb6ac78f938c17eb0c97105a7da06f92f6cd1699ce28fb4a53338e9ceacb330c348459ab899fb096822ee91339c5866f91f66f1b5c2ce4619c125fafaeb109132c8d1fe22c332b7f2be1e1e7ab3383ca6bb9fe7c7f6bd2358b1bbf0f925996bd51e8182ebb9b47eb3314b9cb35966cb6a8c51d11d7577e2ce33f44e2593b453ed384a082e71e7850e225d8a2c25bf905b522b1e71bf598fc3c171339f48573e3171d5f8ad07c62faced4fbbc17097ab4a3d73480befadbd4a6bd35a6c81d99aebe6b9f0ffdc4512e3f30e5d2230f169f7bafd5f6185987eff130d8fd3)
    (pk 9 28 0x293e6ca7b874c62fe6c251e24d5d98753628f163ec1eb31b7220fb96f0b7f3899f397dcda3e14891094d47bdfbc15a8d1088ca41a2d5b1ae8be24551e0b8ec711bee0f3358f3f80b44ccec97bb9575db5ddc8f9ad8906f18bda505cfdb5c4272525b08abebf1facfbc17075a3bd45ee3533f812168b5d39bfe6ba4776e17deb31d7b9d38d916b60bbf4e47326c5e9f531df77182efcbf7f36d182442a9728e399f0fd2f936bb8e5b6af847ed05fec39b25fb61eb25efcad1ad5ec56629476a8bd5f236b7f1bc251f44c8a8b46f8d4b5ee0f10ec82608b316671938ee9fc1e2f14c5a36f533d202e14032db6a8b45e59310e60f6f0d8a4cc6f53149d0ce265602e387b9b0dbbc25aaa7da47e28f6f9dbd22ced4f9b41ee6d2f93606bf62b6aadf17ec9d0912b957e8c0ffd05eb4463665f4a7d84f312b1bdd7e2b717f36e7af14160f097c8037b7cd133158fd3))))))
    (br 90
    (br 158
    (pk 8 32 0x2f0e9e58b7be132cb679683e2b236257f1076737e934758f4defda7da627f78c23ad51646fd9362b7295ebd6fa4f72027b06dc88947aef3947cded5bf6d62cca4d8e9ecaf1580dfaec7e5faec83d3aee051f8e9b53ed6a4146167b077a63d03c72094b0f47012a47d914cb6d657bbd853e463fc64129883dbe98aac7b5a726d595e6db5b1e901e0e578e6620b9b4f61ecb68f839d03507c4ff76a81e563f4f894051db2d369322958f1b)
    (br 160
    (pk 7 31 0x1ceea06a3d0d714defd3e4a4ed4699c8a059917a797417c696419f03fbdee7b6339089b3132e9faec7bbbc5950c9168f5a0599339b5842ba6f740d3e12d68447ec6078e23d2113465b32b174b9c996f70b5e84db5fe703263cf62f0345fb3b4f9b3ae8a48b74f7b0bd41653c481c34f58e48a391f4a26f51fb08bc2cceb00ff347192981)
    (br 161
    (br 134
    (pk 4 6 0x5982158e39a35a5ad)
    (pk 9 29 0x3241deb024f18e1c994c62e143e8ece6b9da87c50c19d970a38fd8ee933e57943ed20ff72fdf3d59a4a80e0f52da62d3d8cecb6a9da774473ab6b5f9abf99abb1516a300f850f9ec9ed91507a9665a8f6a8bcd5a362e16e8f7cc6cd91c43f7cb68d52cde4f1cda5ab77897e24f1cda467438cef911d9d47b952d6a8fd5a17eb092d547704c958ac33b4cb57fb09c9b58bd7b222d80ea63f2bff59192282c6f7526d63a726d34f6a904a8488fbda4829122a8f12b497891230bd02d827271c710f6c752cd3acd553f5e626b39a266f36a6f1cd0fa96cfb2237b0ddd1de316d788e4e38ec72399863aee4a2d1554684b659bcdf6b6968988b4e6f9a3997a4537b348d88da424365291077adc53cda87db6a47d4b72836e50b41debf172961e0fb7384b2625d3da6f44f647ce5c9e7cc3b0f69894cb378f90769014371c27b0faf32ce51ac6081e65b651c52f7cb26f69778e686bf4af383b6996c2f9a20ee93017b71d039b5db378fd4f34d7a5b3297417c673a34c9febf0803f436b1d9bf880e7a03bf43c4f1ebde8f0d85997e28b5498fdac75ee6534cc522a8f093278654f8d3564e20344c2483ddb2d852724f00c8a8b65ad0c7a6fd923473c40e89b13d99))
    (pk 8 29 0x5d8e8fe6e77b996e517995768fadab61a06113e67405221d9237eb1e5de2f508d8a986caf226534b9ecb6edd032e88808bc533d83afcaf1ecafd66bfd8a6bf3a1b35607f991c5fc4d2cbc677b886df32980a06bf08b0cceb1e726578af3ad3ae025a643a5b75de1f27a39b88a63b8e6734cfda42f4797460304648e2b190c9d23e99a646a78eca66bc633918bc74e9c76659ec9ebf0c8bc9e526fd66b3383b56a59894f897ee9da65fc4c0f699938b693e08057e543a7e0eec7e1))))
    chunk_0))
    chunk_4)
  have chunk_6 : ClosedState (140 - 7) 279 (0x400000050001100200000400000000000000000000000, 0x1404040005494064000000000000000000000000) :=
    (br 109
    (br 131
    (br 161
    (br 129
    (pk 6 19 0x5e42da2a977fd7cb67bf5923a7246996a8b7d4b3cb726fb42d47a6b8b279b8a672ac4272911d803824d07885f6a45041c5583e5a25)
    (br 184
    (pk 8 23 0x6fa5cea3147a3b71d3491750c54f7ba07e86109da4bb933c68732f1f92e245aacba061b3cb0b531f437930e67e19a792f90f244718ace2ac731ced1093cc57403df23f6c7510cd1792e1b1e806720b55ec77da6ff6d35b2bef02d1e63a8bcdabc9da4f74f922abd0ccc540c032f475ee2a7b51e6d8e46bb633159bad44731198f5b216a9a675e7546a17f7f5c3cc5ece0933a2ca199d7931fe863185f3aaf216a76b5d032ac6e1b8bc7e4344db8e665863c555fa76fae2591745f01f3ec3f0ff2517ee82f84b07a51e3d47d34be998bf7c0e248ce426ac8333ef5c1ccba68bcbeef8edd727964621fc5c03d947c54177af36e1d98a5aa3d4b0fcea2f41977e91a437e4333983c0f36a5c9739afa0dce7562ac32cb5c976a88601a697b1c721e16aa5bf59645a2503996525585f9e7bb5)
    (pk 9 27 0x3b6c9577fcc9edce474540fd100aed8f43de9d93ee7966bcb817c650d5d510dbeee4df2f8e00dde4267c0d7a3682d5eeef40fb6a8996f2607cbe1d12adc5482d723d6b92f98a46ba85f56e0bbf2769368d10bbffe29391e8861dac52ac1e822a295b8eeacd1e6ed8c92f18aedf442f97c573d3dfa7155ea0707c9a40fdcea0797bf2f2647972b8a43b07b103821137db7bcd40c62b3c0a1e8c54bbb71c8f924d576d25d6e36c1fbc819ea8dd866705c740fd139078aaf49b02a06d9b7b9f85e0866863cf2d7a3f4745b1af26d6ba73a8a934f4d972c94b857df3a8256fcb8dcdf3ff4345a4bc1017e6895a5221097b68f84b4b28f2910f1497d6988f43973a949b5c547c4ab70e9b4ea528ebdaa56aee251fb93325d346e4690aa24d721dbd25cfc549be4fed910bea5baa9a256a3e672910951d6b223f1b6bfc6d33610cf68fb105bcb94c8f6ccc6d34ebd1540d05faef00d2fbfe296be9fc7e212f4f)))
    (pk 8 30 0x7b8cd7549936a8a7dce6703d7a670576cbc2faf9c9ec0f19b9ce87467865dcf6e9dc5035d7b81a2d522d523bdffe7533ccf1306664b95ebd0ce81a5e978d0fa77fc3667d6e74e5e799ca35b5cf18a9606b54cebc5a77173946ba7af97a758267572922df5affb0cce216fbb75d3f8430f07094b77fc7469d5f390bcceba1b0f0b50e8e5d4cc7f5d1dedc2f03f0f8816a7575bed73f9d408d90f070f41e54e9dc608743a3357cceea7f76eda7ec4e691c753383d137e4b75816cd524f9b443328616a027b035c4cb00b1cbd040e1b526d57fcbd0345e6d6ba9361b55ff571af86ea3aa957ecc29cf0d8bce455ff5e96e070299c1e573f0cb0ff52ccf5574f))
    (br 135
    (pk 4 6 0x1d33571d0f66b127bddf3)
    (br 133
    (pk 3 3 0x1196e3f4d)
    (br 173
    (pk 8 40 0x13e460bd362625e97ad6fbf20ea8664abaee9a769e6edb8a375b83df942d61b5a876216f849a34a5a9237a725fed330862de5ac5924bb2920f969c7e079988718ceda1b43d9452ccc06234cc0e04a4a260ff725fe6fab809514bd84bf663f3310886bd294169ed924da65731c3ec07838abdf5652e06e2ba05f6b989139a6510a5a8d0ecfe3f39164d8f82352df2dd7a6d8e16bb6a9cbfe7510988869a8f80e793c0d)
    (pk 9 40 0xae2ba3739b4435ebdd345a45ff1b8a3fbd667e1d95f0f0b5324a9374e914b9b43b4f83dad5ff234152778661b237b9b45ba9cf762a0fc3c078b521f998ab10ae2cc718140e136062c552e72cfe259ae834041713118e9c0d10c23ed9786c2d43c7a32f1864aa22f9f0342d4c9c79e4ed6ac218435256f7a04387ce59941f7b45baf557131762ad587ed40290c060db39e6ae2467ced6bbd0ccb39c92344d0c6e06b5a80d16aded63463147e6490cf331764976ee9cce667b0ce2fbd0201d1a931ddc81cd148658fc6299b6505773fb248f699c15ff0b53641cf325b34f6632180dd12e8d345eda82e8199d079c6c9196e66c95efb833f72f407ab8cf180a098ba062f76e5283ef79f599edce9a67c310440cfd4b190e3d0b552cae1d9998809ed7a72415ba279e2f4bd67c419b933194918676662eff9e5f787f29079cbfe9af7ef798866212eb7efedbf57a4b838edf7c75e40c5ab885baba0b5a9c8a3e0efbf4c54b25e347374f7524b8ecf4968e5136fbb60552c6619ab9562f05c0ebbde3ecc4ce7f07ec92e366520994177e5c41e219525cd6a317bc7a3317886e2651501852971999c1f04da70ec433103b68b8e0dd8f)))))
    (br 103
    (pk 9 30 0xea68a876e2f7199198ba7ecc9aae23b1e18b8d8f43e9f6d51f5dc0eb306c0d03e30cdcbe774ba332b9f83bea6e1b9551ebff5d7cd9c4f417cf9b3d44a9a56a2ae2e72351eba3367ba72bafc42b1e670ec0e592fd63c6eed36abf0df789a331fdd0d8e6cab637e5bbf81de9f6439850efcf92fc758c0f30f64177fcafba3cdf201821bf63970cc1e92f5334d6b9967695effaeecf08aa1b1b0cad3faddcd833d2d1a9ce9ca85fbf82f7f8fa3599e6c3826181c1e4683ce4d6790c7f1dbd3259e4346280e5e3da53a968cce67b173ccc92191b8d86bd570135a4d2f7dcbf18a8ccb1a1e77e0f2370ccae6e926c8e6e5524ad32b9b2bcf4e6c1c761cd4961bfe021d806f61091f0840d7bbf6ff9eeedf8afc330c062bc416e75ad3373aee826730d5cfe9ae2e638219a4dfdba711be4cac308bf51f10cce3a3f179c8dc1e20a3574ebc55462b551b9945e5f98c460f499711a9c33cce92f92fc4457672fc86e7393daf5ee9a4d29dad10d7a82ff95f871c54678edfd8f26f366ad1c7e33778112be713)
    (br 133
    (pk 5 20 0x163f070896ef74f814ea4f05d9a35776a99ce5ea364599d3eba76cd0144d5f)
    (br 159
    (pk 9 36 0x82426f9d6cdcd9942264c44b7b8fdffd53fe3b67af48c436940b32a5c55f038c4e9c4e6c79b8957b5368a8733d0e63d52468ec582d0d1137c24b137d6e713cc425b948650308ef9f6151ccca74aff078e6f862b3df321d83c4b0f2ba14e785a87a368bcc508885a51631558c56e56a070e879f92a0686d4161ef97d7ec0d67a06112b50ca92ed240e0f799be17c43b8e65333d4410f40c210f54bdc5ea4b883ee8663d3a19834432f2b73f62183c73d5d4d504269c34e8d8ee22c39ffd5f25f1114ba9b510c0e559e66961880f74cd057926cdfafaf5ee7559b8bff3e4680e33623d36bfefd87675236782c6f18641effae8f6b9507d0337c5aa181a3a6fb681d8c837a6510c8d5c3143a962c8c6358679b39bed5bf2328f218a877362b53d1558a0b8fc152903638966d7fdae9f62230718d7cba33317e55f137ff08a7c3151994ba4207137cd81b0452ea3a1add8dfc17c68ccca5d32570cbf99c0e5b8a81d90160167ed82f8873164fe9692ffedc102d78ba807bc411d45b977cc47f5f44337cc7f241020bef03ca70156a0d39f6f7c30796533bcf64038c4a3f2975f19b90af3e79aec4ccb)
    (br 135
    (pk 4 14 0x1ed3c4a073b5fa026599dcebd58f7b83c3b)
    (br 99
    (pk 8 31 0x362de26ff8f764ed6aa7cea03f13fbdd046f8d88237c7a07ba21a0f8b20adccefcecc740c977f3e41b751b23d163aa4ced3b7aa069d55ccc1aa2c4bf6d19d3834177ac33d0f8c70b3ff058dec879133f128bd25cab33239e8066aa5effbf6bd7bb94b7df10a060f6381fafc459767cce7f23a92e2740fb23f327102fd1fb08b549b7fd037b9fcea6f99162507808ffbcf636833ed8665f9dff234f58f15efd5f)
    (br 169
    (pk 8 32 0x5e757b8c53940c3b163f104169b3faf45a5c7a726ffa459246e055248199e4bacdb66c317f5229314172f82dc851e2cf4fe01b9b05d0341f524e4a7bc0160aba446ef718a1e8b50680b2f538fb1b8b2d9b74e3d3b60d394be2cd4f79cecf7444e5ce8fc15e972efcb24ba73fb9b0ce343a5abaea09fcc497e9c7ec93a50725af71ebbc5f8c5ed0cca40affc1633903a26dbb23bcef8d163a570b574ec63f039b4771d5f03339634b63ecb3c0fc57e25)
    (br 134
    (pk 1 0 0x1)
    (br 174
    (pk 5 24 0x5731e9c369f71739cf7fcea0f17b0f64cb3d93c740ae2bf088dd6607)
    (br 119
    (br 91
    (pk 7 30 0x2ba3897332d543039487b0b48def30f9cd57512d739a1993747c10c6afa46fe497d29b59ba3c377f0e4e3acd86c921b42d3ab9fdf64591c082cfccf6533b8a0bec6bdcf9128b3f9b5888e2f88053f66d1defdef99f9c8d4bb5aa168f4cafd99e45c4581a0f03ec85f3e679f8ed8b6a9da3f034055ee9cafcab)
    (pk 9 36 0xc4321492f493a3f7b81a21b887408bca4ab810a947c50f183aa48dda814d5812dc2c18aa40d0795cc91b492cf8ea82c8d0bd543c70cab4ea6f89b1ed3a85a2ca575662afdd7737d5c22672dc8d1db3bab7bac52bcb73164fed0310c01f18e712ac88601bc99e8081a51f8cea19715dcea68606a06a4b1809fc627a5eef6d3288b948c4d51176d1e994bf1d03237bc058c0cfbb24ae7f164db1807bee8fc8fbbdc4ad58d94f75be7ec98d2d1972778d3995c4f95251f036fc32911d635fa787e27a373d7e673d9c8971fa3a16a921d92c6d6a1f8be592ea4da652df54377685efe644d8ff247f7b0cbab1f1ce367a78ca69c3947ce4cd0cb7648fd2e9f2f8b5243f8181a251b097d54583243a5f0895c0d47ced3b3eba7502f64773c16ce4fb96e29f243e67022dd8887e3894f9678efe5ad395fc4c31845e864b9d343234854783c5e1d0272ab811713d5d56a921d3f33c73293cebb215aa97787fbe4d884058c8727b5b9ebfa5974473a2d4931de48e6e4b7bc03329d4fe6d07))
    (pk 8 36 0x25dde0efda94e8f9cec8f6679eefb5a2d66653e670783b43e65995eeff83bfdaf586b3034c53e113b5fa67104b31c8b0ed07dee818bac9524f37b8f4bdaaffb3db4c82d9cbb3fb20b118e0b3a75e23bf65fc38fbaeea8bb7759e0416654b9f8ba3da1f6d53e2c8eccb44e3e30ca786494bb833be56ae6d2de2653923cb9bfcfb240c44cf3d34325f54ed7e8b2ee0416ea7be3339fcf73a25239f82d8fbcd96265a264f525b882a48c97d2f4b5ff43e6777a7d773f8fd8c1c33dc8eefcae1b)))))))))))
  have chunk_7 : ClosedState (140 - 7) 279 (0x40000000050001100200000400000000000000000000000, 0x400001404040005494044000000000400000000000000) :=
    (br 74
    (br 109
    (pk 8 25 0x66c2c666c33567ebd7fcca022a071197c70ef132c6586d43e3978fc0faf8cd8c8dfcea30cea568fccccb1223b56e7745eeedae9d3df1a4585ae09753b62619a78fe13de23bf8d9dbb08f667d5f33091af2e727b0ceaf984acd5f824887a3cb6b92f920f76c8df771467b9d197865d798552e61e26d03bb77a416af48d0305d86c932556ed96effc89ee4bf7d99faefc71c7b89315778cd7594333f17bce29972dc4ae8a44ea337e92374fe36199ce6436bd48b8978b)
    (br 126
    (pk 4 8 0x694cdf358f5f8447a8e2b)
    (br 133
    (pk 4 10 0x2f3a83a5cf6c302abe7202f5)
    (br 91
    (pk 8 27 0xb36113faee6cb20cd1cbe029ed51e02ba56ef728648d6d4cc3372c938c69905c33462385a492e89640ee6cd5a06d57da9686c3c0f3a31bdb2e83d66bd7fc39a30cab4b700cf42103b9b090d87a2c99d1e2c00cad84ad750665de70ccbc59c8440a5b81c053e7559bfec34bef325d1cfc74465ee8bfc7ae6c5bfec88d3c4603814ca33088a8bc8d77f64f5f9f2e5778febe2aa659b758f)
    (pk 9 34 0x241db10e8971db9b291e995ff16315b8fcaf8782ca87e2417308b77b469b4a4dbbf424a78059664628c6cb1c63bc525687c5e3f3303fa7357861eebb9574e4c79bfc68f35696ee6c56b11fc082e59b9ca866646d1decaa188d52ef30b6b9b2dc971ea44ed715cd82e641e99955430c91878547ac4ca2ccb8e12ef63d631982e3b2be2b4f2dca41eb1ee4524ac9e6512808aa977e52ca5918b1e6664f3157c1c0548cb26d169f2962c8286616242f3da36e16300610f2a9046545ab4d7c32e8382e3fe2c1710bcc0416ea394cb09d0aebe23bcc8763b272b90c80afcc4322c4a07164767f32f88c4f5e27f28d39dac3333a9b77e8c5ec2b7217abf84c71c4f0b87e19ba7263d5facca8e5322a16fe1fadd63c6c73ea1ad05be464cc3b4f4bb883c876b546996d703955)))))
    (br 50
    (pk 9 38 0xcc8d52c52456b71f656d9ae9fc22675dd86fd8cccca15adf81d74ce8fb12bdff736027b90e38577a72a5cce3b3480d86750f4ca211cc0a6d00c4a02231623ec476c37b0cd76bd0cc760b0182f0c1e8d7230bfb0c740e2507858af88477e169e3dae803959db763e6ea31fba219e13911a789404eabbb0c0a67691cc2cb78992ee2641961959fc0332d75b546bf5771283c8d8c0e158ec3307df99dcaa5977c5a6be0293c2f46240ecac3b713bf3b4cb462f2dddb9d49b5eaee3f33b0e4563c3db95dc1eb1e6719fa8c266a5aeccac618bdf897922253e1d6b9fcf7164fde93ef2c6ac5f2f81aef6bd98cf225e9e599d75d3b0c2d2217ddd85deed991eebb9da178b6132c6b369577c63864427f3919d7c1d17c73146ba75dabebbb199676bdcce6d4892e5b83c5af4fec27527b8895198d869118aaf9f82ec78c5ff33bdc647a2f5dfd49c0227728498c0645840f197abbdcaa580886be2fcc6be12323dc9c5b96cc16678e637f05e958f1b1d5743662057b80a26af93debf3)
    (br 104
    (pk 8 27 0x1ec41d9719c081c324177390c33bf1e7491ce3404677207bb11a43631c2accca44291317b8f5fa8182e0f3281c583323dfdd81c57c42adce9f8e52b1e21129d48d7a07123105b97b1c885b5cd8331f9c9fdff015de91de8d8dee3fe14348d2f2370daa91a19b56798f59c0f7f368b03c711a33329b5493fc70925657866baf1650d5582f8d4345767b2d272fd3cc22754891bc47276635fd7dd05caf356424ed4554006331e7efebd16a93b212fd58a17e482ece9f159b416714f93aacf6199e8bd2936f86be57dbe9f990f757f0acd3e640e2b3e4dae55f9ed3c27f5)
    (br 90
    (pk 7 34 0x41193b50f069c3fd7ed4433a8e8ad0e1a70708aa19ca7d0d2ad76a58e6c67f3101fb22b03c3f8922c8f699dca659570550e39dea5193e2b5d69898825697525f203f14464afd012fc563f30aefc586b703387c70a1a2d05d47886c303e3e89bbf654b1cd7e7c80b496e54f6235da786c17f3)
    (br 107
    (pk 0 0 0x0)
    (br 97
    (pk 5 17 0x363ae9db333e0b8668d7e6dd84567c86662722105c03bb09ca88c5b8be6f5)
    (br 66
    (br 109
    (pk 8 22 0xc67e065f2f5e522650cc15db9c32663fc219ba98c5f7416ac202f119ddcd5d98d901aa57b1c9b5dd22c6b31faf24f128bd18ea3f12b1f78ce36f998647e9c36c225121985232da5ebf9e5c71788c67de8b401a5c6c465221cf5fee77dddf3230493345a63b51d18b59c97d547bb2188785cd919fda085b4663f17bbd2d8219837ee469e08756738d90c122f0d9b4cae24a2c1763cb3611d1f8cdf3f5)
    (br 134
    (pk 2 2 0xbb610b)
    (br 135
    (pk 1 0 0x1f3)
    (br 125
    (pk 5 20 0xc43c8eeacdff1f2ff1d7771013390308b0f09d4a49d0db4dd9769efd3909208b)
    (pk 9 35 0x1ebda5ab0aebe3f916999e6915e45eaf81d23a317f45c9a45ee1b23b286afb38726c2cfc47f0fd904266afe18f73212e5230a4528f6586915d7edff5e88f8b1aee10979971e7c59947ae83cccbb9919c8c58db2fd9177648d8c0aaf8adc5fc32169f927123a336e1719dd148a06ef162b015dc5ec35ebfe75190c8054774566d12470280cfd8d8ce337f064aebe292422ef3eafacd0f8ac0f864054f1d9714db8619580d7d3e0bf4d21655455b10ac25a51c4f16fd56a3085ebd1fb0ddd66179588d8577f723e11dd193cccf1d222985ae891f818b3bdd4a3f184682d78ec2670d82ec62b02bf855bf84b0d8d77615d15a442ccae25d1599d228fc1238d88c2e1fb216704f3779478ce95ddafb21990cbaa4554cbbc8c2efd963af9c9b2c4dbb8afdda894f97ccc313e67d5a8f39305d05ff5e9b28c62fe717c986e2717f3e52d4f81f0cc0c77ceec176ec16421b32c72b525e3e7689406c5eaf49b73e4e5fbb534d7cbb6cb1238cdaebd1fabe7ff193e8cda958f6996622aa76a9023d95dee8acb2afb0a17cc4bae86659da0a1efb58e8f9cbbca5b482041b4fe7)))))
    (pk 8 33 0x21bf06ccfa3630b53b42fe72ee06ba652b01138acca81bdecdd173b1bf65252c9dca022a763866ea138d8c4fd770b744e3afc4afd9d4562a1b1f988916f85f31def71591e938b00b4bead931c7ec2751d275f80aedc847bf779d425f3470415b1cfa96f90592ddc577aee6689a08a8fcea17a45b850d05ff0be209f3ab7411cdc53948af5ff296105c2ecd7497dc5ee4ee8b9c7e7c991b2c33a84cfa2662d73e4bf0131ba1138e633e824e6591eee5d1b711f8b39f32c2f9977a4d22f550c817adc9c748c277b8e67987a3f1ce20466522defd8c2519958663610b93e4bfd21998ecbf8f7d584932cc21380f119afc7ec6fef9a263fe948abc27f5))))))))
  have chunk_8 : ClosedState (140 - 7) 279 (0x50001100200000400000000000000000000000, 0x40400001404040005494044000000000000000000000000) :=
    (br 194
    (br 66
    (br 133
    (pk 2 1 0x360f)
    (br 127
    (pk 6 18 0x1233d20f33bfed59054996339a4dbf15d3dea199595fc64d0aebf9e31af4179c8e67997f0c8439a5e18bf6fd2d73bbc4e727f41bb)
    (br 109
    (pk 8 34 0x208099dde6594b3e69fd76463300b75d3c12917a923d649da83f7abb6b5329aeba652fbbdce6717a666aee01e27fe0646293315f18af9e2097a5abd76d9e3314a37f2cc050f89c70c99d660f014bec932c8d8dc4a4feea2eab8bcad4be81b191c0f9d5cefd5e91aeeff99c48f7178f404fe479733abe4b4ccc9fbc4cabb93cc9bb0351f630923293a3385f772bbbccbf5)
    (pk 9 29 0xecbabc9982e81f6f1cc4ea898563b342bffa44cf03ee6cbb048eaeaf9ae0ce8dfb7bc76a867a59374e4477a6a8bccef7321744cd6ac09755fe21ffc4112eaaf832bc81f1991ddc33a6bdd5f05c8c677788dae564a5c8e6674fd8aeef19c77398958d31c648e02098266e211c9b022b524da7263d5439ac92320e910c0f91c77aa88d2d19aeb8e30cf9aa4d762f48bfeb32b949af22459ba2ceeea97afd95974578c63331171173359a2f936f3749bcf1c7ecadd4d542b39df3b868eba72666a3c04cae511d1c13b7d511f25f903547e791fdc473aa3f0c4146e51d61b558ddb67ffc477a01424cf5c3b57c2b33ccf888f74d0ce4257affabeef23c151e1d91fec12ea23cd6726af5aad757cab6ac3b19b259ee7339d4c82d6eea4cf3391b480b1dff6432b3f5024a41e2be9ef1d3f95f32f54f1359e1da9663757a756babebb99c89811d417a974f7467437fcffc133aeed78e078cc86119593ff486bfe21a0bf9ee9aca693ff1bf))))
    (br 58
    (pk 8 30 0x25a655433b6661ca08e81c46671c9dc436c6c30bc779c1bafaee76c3a7f1c80fb221afd5c66c363010a1ce9c94b3d87b3cebbc77110ee71b45c3161ec95066f7d94107d2dca437b2c67557dc5eac4cb5f888bf32e38adec6599dfae538c764a5dfb088ab0c8219f2596ae4122eeae709ccc32d5c66af9175e94b9f3c622f3a123fbd83f99949d55f63b27395aee643f997a8c46d3c0933312f8e4f5dcdb8255afd0bf54337a72fd9d5ff5f84fea1b7eb5f15e6b8b94a3c277fdca5265de755f93fdc199d12bbc65ece53644ee58f8c9a365e91845fb694d71636587fd3ebe2f1d715e4548c46c5fa25078662f0358e381cac272305e075715c15cad2fdb0e3bbdff295fabee306cdf3)
    (br 82
    (br 133
    (pk 0 0 0x0)
    (br 99
    (pk 6 17 0x26a2662e9c89eb9d42586e718bf96704f6598e9f27b3f9d5a544c4b76e20c87b76ff9fefd84bbd86769ed4b2b37ee8ffa42bbf)
    (pk 9 30 0xd252efe3ba746f577b188602c34d2084733677a1232f5dce4109ba4121014866954b1919d4749c210cadf642772236b4e40193b558da5884e361d8bda2bfc9c9b3a9da13b2dcef321d8c2f3a5d958af7f6b8534bbb8bb2f461382609c8861b159df8d7e2fbea75736d39216e5fa395ddbbc64af7a9e85e8239b0dcef515afc427addcb8c5eaef691d8624fc43c34895fdd209396e1d844ea3a72e2f5364ac15dd61dd9deed08c9c5e7ca9610d894a3efd8ba0ac3d935c7f9ce49ae2213a0639c93a6b8b252e75d61a1a0256693121c7621a8d492cf0d4b5ddcee37635eed0566bbbf6ba2dfbcda52025dd2568fa72c36fdfc72e986c93ae73916e24cf5267f132477f330ba7225778c8ec05579967695aa587c9dd2d71db77091968cd2b72fdd4a45b9398dfdea66ffbd80f4ac82e18f42d8eb70ef46b742d10d860b829cb0d0cf3c64ca03e6c918499bddaabd35e8f36eb73cb36864868f9943a0447de40f18679e2574e75271e73413a432c3e71370c4f74ef1957f9d433d9520cc70144bdafc5dbf2fe3b64432fd5e63cf11d1eb975da77f4e10a08bcea85bce7c9749404e44f7713)))
    (br 74
    (br 133
    (pk 3 5 0x20b64548cea1b)
    (br 109
    (pk 8 33 0x1375c4c436051d3fa3316add3b4aa4a930b541f5d6c8154b393cd3443012900e0f57390d8aa0b4c5dd3a0fb0ca536f46ad1fb804e5354bcf0bdfc47cee2396496ef777e301c07a59d8e09753bcc3716947aedb1b9cc474f71d67ff278adf501c5e71164432ddab34ed7781e2f3f9af92d55726a93bebee701e5e74ea5999bd42b8bf5d7457afb9f3cb373b8b3ca7f45bbd93cc82a078e32d57fd7acf6b9da47f7035de4b80e1d322f6b9b75b8091f0daa4f35fbd3443ee7aeb1ab91c460e2532808cdcec363e9c1ccea915dd4e75d9b13)
    (pk 8 29 0x39b5d05d2ef742d57debca583d8e660181f5f51e590cba1b0c45d79d7394c6e229e78e5babe2223d2bb652cf632dd2ee31cea03e39b0d5f3fc7a8ffe577843f287aa3c172c8671f40ca3e5e392e730a59663bd41772d2443b687f8671c6ecc31152b8e533b3a5bb6e2973ab0d5f3888b6ec7092979e4785a62e732f32cc32b70bd8c1c8e07a5b3d86ad01dff6417991fff6cf36efd237ba3d4303dded53f86dce7536efd7ec8ffe190db932cf60cc72726ffa3e2f7ec64acc675fb66197f6bae8a86448c51b9d9e9e2fecdff6791a062f4b522d6a438b23200c1c1e3b0af1d92e9c22f7ba5d465207119591c57fb390f78f76f41ec776dc75c398106625dbef0e7ff08eef39fbaf8665d572b4563243e787ac4ffbf6ea03bfec97d32cafb6f043313)))
    (pk 7 33 0x7352d1815eee748aee3ac71ce550c8386cf25cacd2c5ea038cb13bf3bd35487a64bf219749407e241021b2095096a38ebf6b9c9da8fbbc04552e234d3a95abb9f431e7f32dfae29887a1a08c1ca41fb2bb4f1c6ec2b9fe0aeed2ffd8c74651307adc474d89eb40f1d9a5edf3)))))
    (br 158
    (pk 9 38 0x1712bb09c7fe05292dc3be6c32ca746876f7292dcca05e6e38a7725f905b22a1dc763712b558ba49e018bc7377458cce6ca7278cd62b9603f9b1b0d22515b1dd3965236d6e05435fa0f0be6cb2d69cdfe423bbbe697b1913abe31bc85b4aa4c9bee753e4c4073364b18ac179eb1f74afbf6cf0defa14e36329e6c82f936a2e2d50ec4732afb54ae752733c274bf357e138b278ab1b94aeb1ecb0c9fe91e7ec2736dab1526c22fd8ad9e4f6365bb4ba29729944a2a1db17b0c89affec8763327b3c56b1f75c9498667b8e1b4bb18449e8b877a2138c5b2367562c0592c6cf4123448e9bb55d8a8ad7e97ba96a3fd63cc7c4f74d1dba2ab0cb64ae2b77844af5f917470dba27685fe48ecf7eb88cd8bb351aff9d7649e1b3e462f6236e989b73da09f25baacdf3146b2c47df7af4695ebb6abad0f78fb223b127637ecea2b7799609d8f10dba3f9ed974338d19746ee03734738e3247d94b96e3fc559eb1ee8963d5ee2bbe933bcc87)
    (br 134
    (pk 5 17 0x15ae85876116926dd889f3f6c89abee89c9e5bb8abaf7af2bd7929dcb05e6bd237e5ae67)
    (br 210
    (br 182
    (pk 0 0 0x0)
    (br 74
    (br 166
    (pk 8 33 0x7576dda70ec560bef03457fd845caf9cd2699a0fbfe5e4ea4d2f7cd628acae1b06ff639313ffc9a2b85e0f92fbbc752772999ecef0880b889cab26e9ca74ede0995ca62ec9637ed47a9312dd779346cd9ff8bcf980bdd8e4e4b5ed8487dd4c6c2323aedb6d23c6116cb23808bc75deffab8ac65adc557fee6ac5effaf32d4337cc4e3a9e0173a13de876ef1b657eeff9fe5e8bc043b05f6d85eabf0963526ef0cdd4dbbf66cffc16c6fdf17e9965d2eaf2a4cb71fe2f1763d45db197868fbb56d51f6fd31f7bfe4e7b85a7974ac13fb9d1745bf4cb5fbbc4e54330703eff61bba571564aa212ef2a25ed52797476ffb8afd32f96446ae135668bd8cbbff08805740e5601fd977e62bb2cfd9deeaf9eadfb5f)
    (br 174
    (pk 6 21 0xcf13dd315e80ecb694f93d93df30cfbb242214e64cb5717b08c4e8cbd52095bf49af9e3)
    (br 176
    (pk 8 28 0xcc4e052be30cce827e9c77dc73c49e02b8997cc8d291219c1066e43b5ccb885de47cf39677b6e4f0923f117831323b52c9ef609c72278e65042133179df8c2764526cb89b4cb7ece4cc4a6d9f2573281c249e768854e0cf8b9dde038edff32da1be64777894f66d9f2621782f94e82686362c7b1ed1c7ac62c1e250141297103a44ac02f8b0391d7a779e98bf7ce10f1014d1088aca897fb0c5817ca4e42277a5f72990f4763b1c1e7b879027ec2db60177a6c8fb5d91deff8be38cda93129b3fb0500f86d5619838731f19a53645953e4f5e5f4d0ce43b19b13880ba996899da09778766dc6aa738e20893300d2cdb0cc4c2c21b91cb11d467b20cc8656cb49c11f9cd)
    (pk 8 25 0x1eb85797780bb63ec258d4b3b5fb6ad9e18b270a5f27153a299a4bf7aef729ed07d7e52c49fbcf188aa6b0a26227c86c3bff3b63996820aa0abff5612de97acb01e26477c86c65ffc8f033e6ea0771ff61ef7a332732d9ebf0917bff846accccb278950436fdea8ffbaa06072b5ab610a72fd6a16a52c3c3b39ef3f68d32dda2cc21f64e02c7f93f793602f72f04ec54b4ba5f7fc049b3e4259e74a5bb42732d133e4241c2264473abd5e4222f7e80bbced414d468a996072b))))
    (pk 8 26 0x135f31aaf17d93e79e7b41239cdd81f7765ded66efa2a7173cb48894ed7cdadda82f55ed38ed21ac50767d9b5df46d3302f07c57814b938647cc76cbe7b56aa12e942e9701159345a8ed05f5d9ad2ec2f7e36450d48a8ad399976f77cca73c7681575e7d9b5578169bb5830bf747f8017b7344922fa6662df4f7d68663b153fcdb0ffb1447f71e4627df177ecea7b8efe5bfe1355a70c8eddfc5c07d929141292b363ec3551cf8bb7d1657603da758a334925db8ba089ba46efc0bc1fba4d65d980bd066ed47b56295e3ec67c5f0c3b6ad38ac7dd99aaa493b789ade885dcd1b5ea4ec672bf7ed2e2b1cc4225153e4270f98d3b45639a5dbec71d83b01f128847305bdc9ccb52cf915320b178ae9042a584b4a524f0414f4ebf7abf274e42ccb1599ed513e7)))
    (pk 9 42 0xd72e8d7d9a8b3ccb5433d80f761da271c47aa041bcdddaa31527bf53513576ac4782ed2f20160afcf652070edce4fbbdec2083ae9120d4455a58459da81ccb8e899c9f276b8a5ba96fd3f7e67b161076639dabb6b4f6f9b564fd545d5dbddafb506c593df344dfb17c747cc76df5db30f15784fd6810e896ec8a9d4735f81e6bf2d499963f44dc53e44a52569dbe9da5baec6ccd5700f8e82d5a1cd2e4d92fcb71292493e4cb3b44ae296e2cbbc202fd3d82c8d1a9e23458edf36702cc456fdb3c8d1cb45910c737e47aa3c5b557175c5da3d2d69f25bc73b4cb12bd48fde0bc3058395e6cb388c2d848b95e76997777e808732f60cd1b28d857733894b73e5033a9dad532dfa02d29a5439d2525bb7c56c274e1e367b7cce54f083a4560f19e9612055f9f203de96f1d3436ae09717aecf0295e5dbb8a844ea6732ced7e80a6f1692795cc8efbabb03d9cc5f31d8a40ed20f4d6ad222bea9dadf5bebb8c9767cb8a623374af0161c4c01d73dbbd867bbe63b26ea88eee579fc3e2bc2b4d29ce4dada84a383cd9e22f0b6fb9cd2367bba3b8f9b)))))
  have chunk_9 : ClosedState (140 - 7) 279 (0x50001100800000400000000000000000000000, 0x40408001404040005696044000000000000000000000000) :=
    (br 161
    (pk 7 27 0x35aef67dd09fb3ce6ce344cae27d9974a8c7b7244f76481a62eb33ae8b8e11b6c67f76dda3d839870c61078e395587b041d4f08b54ae973b465d1355e72ad06ee2ea7b2ced9dbbacf4d473db0c33ee0e7779c6f7c143d2f312c8dadae67)
    (br 126
    (pk 8 28 0x779d9ebbbef745f5e55159a1459236b697b01c131a1136bf6092b7a94c46aebf4d25f29cf39014715419f39c9657b5c57671493d9ceb49acf29b64a58674b367b5cab25cc985b77bd1d4b6188f67ac43293bcd71cf4755784775ad88ea46b62a59aebd3c9a048e0fb462a659b73e40557af7e11a3eb035493ab5c05862937f3454e79c9a2b67b594b649e2f15393a477b3488c059e8e3d15bed31bdaad4e7c6b6feee476727ca4cdd873efaee399bcb745f5995e85236b33896d2f7f9)
    (br 50
    (pk 9 32 0x5fb54aca65b4d01c48bdae673fb5a144b67b4803bb637ba7b7cf933b9dae46299bf7ec4ea7f5dc5e3a1d85d9e8fb39bf7da3e814c5231c76e1b36d16936f5e02ef1f55139bf74e059a5bbd4b3123dd3dde250ed511f40308b1a7a97c05a40a125be79752e4f10cea3ac6d263c4d29d4e5aa537a96e12e2225792e39bf33d8fbc5ef734876432fc8ade393d18adc7d389c80c0af50955994bf2389071fb2ef294d3cca7699cfe1118c7fc807c6bf6d9f27c37d3c248af7028443b463a098ee366531b79e2acad405c5ced578246c7177989147246068763d2daa3acd51b4341dc713fd44bb37383bcf13dac480fae5616ef529cfb3f4855c757dacf9076076b717ec7455c762a58b377afdc6eabefdcd1239cc8e364f9563985586e7ddb7da8f662ad1c7d84bf2ccb58afd8e7ce0dd7c1d4f579580e4b1bf4e30755f0ef7cb61112d0a46e89da57b5b5dcf84cebb985fc5fb139bb7b0395bd9a389657ba2e73b5ae675dcfed6f603625e86117edca6d2bd9aee7f6b29a6a3b8cf88f3f765de90f3bbcf2937167876970929d84db1a03e1dda99)
    (br 97
    (br 166
    (br 103
    (pk 3 4 0x11caf1886fcb61)
    (br 101
    (pk 2 1 0x8509)
    (br 226
    (pk 4 11 0xb72b733e454771752d0ad70ec04f3)
    (br 163
    (pk 4 12 0x7ba7abe02ef088768e57b0dae856b)
    (pk 9 26 0xd83bd5123976d8efc9b9f3a9af88bf9f76c0e741b121cd6cdfaf804bcf77e4cb5cadea157bef51f4c40e8c5f9188687d75ae6f2dfb76b8e429cb5bd51f472a37f8a14032327e3a1f7af164defc93c7a2a1b092ddebf686da14729efc8cb5c3a54acdf120737c0e3642fad24625593c36852361b58642ad0a527c96fbe6fb143463f9378b23256159537fd67c0e27c04b7694de46d7db8abed718e190f373be4552c47ea8e5581c4f1ba4b5ec527debd0d7e447ea278e891ea2bdf45f76ccb5feaafd839ef9553782b4f54422ba5b7ec25e60703bbf8e2be9e36214adea8fa38fa6f087f2591fb13c6dde567bc745fc613fd4627245acb76dae562acc82b2f0da1f6b84448736b8e27ce6559652497e3af77ec65c5f68486d1ca8df09228458c0ef347fcb13f7dcc793ebf76d5f2daa2d77136c547261b123df7cd6ab3793e9e712784cbe5d2aa27d2c6d951c8a993591f787439f852b7a9ea6a9922a151dacb20e78cbaa8b0dac8c3205f10bacd91bbd1e7cac360ed5161b4aafb1dfbd4d54712d7b16c0b432f5090d8db3b70dcf84af26a97bbd1cf7a88ab5b3b71ffacac558253eeb5e5a91f477bbbc56b0aa58ad5c80b8b876af)))))
    (pk 8 30 0x2ec767cb7c245e5b42bbeebd4432dc7a6555bd78fe5b9933abe39bb93f0f86c54129e4ffe4297bf1c1c55e109eba521bdf2ad7e1216e6f9f7e5849e8c55e37af3381f248e69390ec54ce6d0067c362a07d56eb5a77af1771cceafb484aee6f1561c2b0888e58bdbeaf8abc22eaaf194b2c22bfbf210cdf4fe3b3e5ea5bcf95a8a8499d0f91c1d5f278db1f09f740fbe6fe11e63e5fcc9f9d213c13be79675697eca757c7d2d8bf18c96ed7338db1))
    (br 194
    (br 131
    (pk 7 28 0xef395de2afa475a0fb24593decc7f62599e95c561e976cf4d6b99d5fe2e55dcfe2bd90e33577599fcafb2219c8e8930799ea4da2a2ba799e8fbe4767b65351455acd6e235be4f1da0aa1acd792972aee0a71fc86c1af4af23b3386f64566ddca65974e4ea3b66fc96e52bb89)
    (br 82
    (pk 7 25 0x978e86ae91ee9fc24c22fb4b75dc7550f8a1d51f3f8e9e6e2fc50ad865be36247a497ede1f61e35dff888ec61a292471d8d77249079ae470d6fae27f6b73f78637f661eae9bc063bcfe3ad3c55277b89514cd247d668c1e3b1c362b737672b7d12df)
    (br 127
    (pk 6 19 0x5f98dee63545aaaeba26cd49a78ab494d8b5b0c5e5722ef7544a4073d04e5d714ccfc675396bdd9ae389edf0396da4eafd8bf9c8ece0904a3bab3e682bc712227f)
    (br 191
    (pk 6 25 0xd936cd982916ab945dc7cf091f49725328fb6fd9ee29111764f400f4a131f3fc697e120422f172537a8a96e15ac7cde820f328a9fdea0e03ef847ef67dd9c98995495e6d)
    (br 158
    (pk 5 20 0xf4869726dae33f79bce5b231404a6e26b2f2edfb22ecf1d906ee912bc540edf)
    (pk 9 33 0x4d02917650d7144a526d5fa5df6c7298a4b3f490d290bf4b8dd9b7bc14f7dd6dbd5be3663b7d2481cc3cb8eb3bf6bf6ec96fa9710db267b6dbf1a49243c29948ed2e410c759b249250a022455f914916bd41e6510a3f6609cf6baec04e4cb4f0d239a49aca404426de3b88aab644327dd84c68bba5b67c8150a2a452de96149b5adea47e366e28fa6552d9e093d393ccce2abf32e44364bb22dfc71ad52dc5413f92ef94da8e1d9cb105da49c53d6cdd9b634bb6d8fa69726cb111f3cde4767158d3a68b1bb4872177d77152cdea53348935e79da59e3013957dae6732d3c27aeeccdacf5f8fa3d2eb171454cb39911c8e6dbeaa045d9bb8ef522ef5eb33e4dbb8a5d810f38e7d00b2c11b1ddd2d536e3eb6cb736696913ed620f6eda5ca4558ad54b742996873687aa424ca2a4f7e5cb17ed93d5251f10a141db8a25079491efd5f1f425aebbbd7bc7b9ed99c56f34b92dc2ee36cd9e9e2a59ef8ef5da7a3c8964a4dfb5e55e04bc710b7d92bbf94d079cb16549526a5a1a2dd48904bf9524b7396bbbbd4be2e536aef641cef14b8e2f37a5ab33118ec9c521ddb54d31f29369c5025d95897bbd76f81df97a9c8ac1))))))
    (pk 6 24 0x62158d8a845de7680856e51d040ecf6d4daddafc450386c549e72bb8936ba57e9ad26539bad50b51fe2ad908b8b08bcaefcabe071927bfbcd0a67))))))
  have chunk_10 : ClosedState (140 - 7) 279 (0x50001100800000400000000000000000000000, 0x400001404040005694044000000000000000000000000) :=
    (br 186
    (br 109
    (br 131
    (pk 7 27 0x5e5b8866d488e81a2c91f725ecd9dad05a0f0b541f4fb56edc9b40caf489879c3b6677dd468bd3c6596cfd5f3dc0bf77b7f244ef02bb7844f2f47034167e77d9abe5ba4c8f8b7db93616b771774d9d167619aee95a5de381507cede457616a4bd9a7d5f751ac6f2f1d12f5b6485a8e8fdee8e1b16af8b63d778fd5f4fd9a1ca4e5f69)
    (pk 9 36 0xd66b899e662e3eca4043691410be70781a819d5867b097e7c4d9967ab02807a440d11f6f43526d9279c89518763f413a8086c4a06d50352fb393f7757c1cfdbbb6a88589e7649c9957918ad5815db63343bf6cb0ca47ed7d657a06d525f5b5d8e83749825ed5f48dd048fd055f1d5dc8fdc6b29ba6757f996d72bcdb74e0f40dee756ab0d4985acd23de35cce3a077acc5b5359372f81a211281c1e826b5ba311b2cd6f6025d74ed6ddc627e692272faeeef7bd9896acbc02ba8db64acc4e102f1f87bad19ac5996314f3927eee64d988e096604480d1dbf3bf0815ab8d35623ba16a5d97c6295e6581a76a45d13b7ce6ffb80d7b8b05c10592891179196f8d5fe51f67de0358c24c775d4129177a5f32f0cf73251b4a8d0780a069173a7c12775cef14a444996ce0599dee5f772cdaf84917384919f8247b09461b028e9eed5cf99d0310d775f8240b0eb8e208fd922d8f7594bbd47b9d776ba31d0ed0361814cef73b5a7d44648f788fdddb5d3a7bb6911b91faee6d6b809237eaf87f85aa652d93d8cdb1d7f))
    (br 103
    (pk 9 24 0x10c97292cd6ec361149854c0b64c3dae34b8ab9d132b2bd868188f5845ae9111fec973a5b26d776101bf1e6c223b31ebf6e730ddc04b66bc647531de23d8f6a6a4a0948d9ee4b709905264a3527488dc6934be32a62f61acd7e46feef61bf6f5ed6722361cb9b3e86bb809c54cf73a3f348e9d5c71c71c8ca798e44d5accb33907a78fca78408e3fbbcb7da8f808eb2e7ba6ca477a3e29c96c7f0434e3618df9fb29b0ce4d8549b24e325e38cbb6571a7b8fd9ad7decc01d1bfc7d773df0977672ebcc747e47ceb8e3a44247ddab612ddf958d60f5aecdab2b489ed0a6f617399d772ddfb4aec4c21719596e7b205a82d76e4d99cfe398fc89f79ca78913f95fad036b9ad22fddd318b535ba99c6b4f3a630731c70135d6e27e10ef13191a3a46eea62dd7e7f598fc6cc2714f08638ebc3ee5305addc7e2b33ad)
    (br 104
    (br 169
    (pk 6 19 0xc4f7471fe16bacdb28d7791d9c859747d3c7a0f45a7f636aab30923da7c98e92fd566bc111bdedf27b09df1f3d81c8ad6afd0d2c8854f1e9b5a5ebf8a3136b7cab72f5)
    (pk 9 31 0xbf5ebf01759dbd999c7e8b5ac5bd0cceafaea3e30ef9566405de3d696376e7f1f91f2ac3fdf197daef0153fd8656612e29d40e7f5faeb4abdeaf66f91f30bb7df03b0d75a53e61af80bd5c4ead77b0adfc3ffef199db409f857d17e8f9c8b627eecc2bc6258c55ef697189e88bc533b6ad25f96427940cf1c23f35895d1e9fda4c37f2f8df2ad3e01f39d49b39c4b65c514dfc7be23f6b9ad2aa3ceccbfef2fc7ace2adc51903964df978e0172b4a5ce53d8d1b4d98e2595f3cf08f372d257de4e227faf45aaf82eccca578e3aca616196713d5e0b2b73aebdbd415e1123bc5e90eae856a77e7129bf9851da4fc5369090b46a3aee3a4c5587586c631ba1fb84b8a5b2febe3f9556b82cfc176673ae82824c86dfb5dc51d3fb25cb1e68f985cb69598e5bfcb4c2ce5fabcd68864f12965ec8f1a02f7cf959abef63f072c5ee5ad709029bfc56190e6701f6d45946f2bd75412ef612353c7f2213c63be968cbd9bf2e8d010f638f61e4715665b43d3953cf919714c74bd4bc8f9777d660f159b55f34bfb08fd16c1))
    (br 82
    (pk 0 0 0x0)
    (br 42
    (pk 8 27 0x6e97661e62c2960f37eb40342bdb7ecc85a0196636e496b7f5d3c86a5e39a57a8edd3c7b95bd6cc5677c8fc34a590cbebf213f7cab8a6f475694d3dca01b8aba97d1d79be7ef7078f4db091cadc078b5131be3a688e67452d3f8856856ef2ddee8f8930794c246f6fcb436457b1edbe7a1eddc2b2f21cc966a5c68363256e94104858fd5f10aeee23ac6468239a90006addf14c5a86a5cb7851e99d3e120f29264332d3f3a4e51b39456a8cd34b5450d8fa791a856f296548589a08de89c7d9)
    (br 100
    (pk 8 21 0x9e348395ac2f73283cc448a617c6b0bf62a6577a26858f9bed6ef4285e3024ef9a7bd8c968ee13489e20207bf824a14de292dff907a2602525672b7cf421e5f7b94c7ad2ef3237c58853f8f53cce03fb09193a8d8fd91f8d23779dfc4b76311b0a56228cb135c66ee631b4f0172b7cb3898f5b4df82ba3a6862b3f8588436c972a932ea595aa8b5d13434a62a7e71c7)
    (br 91
    (pk 2 1 0x1f89)
    (br 199
    (pk 6 16 0x13fca630afdd8a9331549abed663fb3ab5c5e530bc5a856e5123f62cc9672fa78ed7b8d39547)
    (br 129
    (pk 5 16 0x235fbed6b6310bd0cacd53a9943274da01b1e1339fc05744f5318893947)
    (br 163
    (pk 7 22 0x192ed9e66701034a6f73ad62a1d7a8096ddb1937d99ef1314e388f99599940d013fa3bd5de2a5b17b6a348ddef736a1abb99cfe329ec31ed8b9e68d35d98659201bb6068fcea38f97391a2d2b51aef7ba987be715814ceb36b3faee468fa34e62c32bf7baee8e8d230f1cafc7ee891aeee73b4fe89a3e30659cad59b5c48169e8eafb59195a3a48fc6bf3977a9)
    (pk 9 24 0x578d030881a5d5b38aa4ca599eabe42d2631dd1259eb9ca04d5726704859798d4d1cc6164bdd2ddad1dae673f05bf8afb19598d0a5fcbb5cd76667293f8b47fd827ef9ca3feca8feb33209024f639fc428f87a7cadc0d9eef806632fe3a98b7ef0f5b4531d52cad296bbf6c92dabea50cbe806218f54937f14fb51d4b092af51196633be8f9fc138d7e19160b598fc8b3f96e64f586b6cb319579be167f1b17e856dd2c1f8db17f9450ac4617de159d0ebb4a62fa24cfc8db95c86599d71ee25d99f932d73961957c4c00600dca0f5f5c5df1b1d234344b3386f72848db5b93f2f931abc57bf9d66e3ec429a33e58c59d244825ea8fcea261fb110a89b593749bf0ad5e1b62d5ad133b52facc3f57bdff644c731f98fa8fd8b1782ecdac24ed1b7deedcc8c69f6263ba22eb33856e4a697d1d79ca3d1239d705993b4fe37ad4f7b)))))))))))
    (br 171
    (pk 0 0 0x0)
    (br 109
    (br 194
    (br 66
    (pk 9 34 0x18df8d37e3d12bbd773be08063bf3fddceb30cb4512ec48d36fdb252bb88f9c4dd5fa69e7747a2193c24d8d05a4116a83e48f3fcbfe9d7757c0af773948bdab26b3a455a316a8bc26cbe9159dd2ff3c0d6300d762522a05a01e76ac2d47a0efbcbbeca92218253c128c37ac31278bc9756b554b59dd48b56bb895def7a4c12ea23f508c137ecf7bb5d8deac5773a7a96734b3125fab82719b70db905ed6f7293a8ee788d9d866b0b4eae02edb3cdec319ea4efe6956293673a6b5de708f7dd9122fee8ab0148896ac74bf9b8cbf04eb15c0815db035eec319e479245ec6219cb566b5667a93ade4ba5d4645631d17b0cded96bb308dc51f6e84bf16e897552fdc55726ef9d41275db0cadfbf1db31766b5d2609c33bf9cde23d934e67ebc4cfe19eea7334c8d9417af39759b7140bec9465711cb809ee57bf25b1333eee76cc88c0d5feb8cfce2bba967865d2367bbceac9c6524a452e4e8eabbb3c8f597505b2cf64b5c7fb9d660370cea1572ed6eb293fb496bcb1de5fcbb1abace446bcfc926b5fddc59df83b558f41e96884ded93a35ae786d8c6fd2922aeb36b8134b4a02a44c7)
    (br 58
    (pk 8 30 0x25a231561b72ec37b969d223aa4c9756a83eae52c4caef27875c896325cb625ee82df36b1134d3f797f865fa0ab4bf3a9103412d25e7b84d2612ec44b6e316518ec8864f26b9ba35ba456cd59905b7228865b93c1bd1b1778255ad201b0cb4e0972916ad498e99f59a40d7b1b71b19c0a1d0f18496195cced939caf52624251b7bfdc724223ed8c48e44622ae5c42c32fba33e48ceef5b92e0972212dc97ecccee89ce4bb12dc4334973ebdce8c9970e9b3744895ad46fb7566c6e404c5a6dd365c5be94436b5412cdc9edeec477dd631fee9ddade32c97ceba85e33a3745db2bd86e2bdc6591b9d22a4c0b7475b3d608774d624de826b5739efdc52bcc7867b2dc56aa4ea26cb9d64e7c726acccf475f2fdac4677d43a91f3e69919e76d1c77f)
    (br 182
    (pk 0 0 0x0)
    (br 74
    (pk 9 30 0x6867589ab81a4dbb6a5b0deed522b8ae7bf0d3dd2788abfc62f11afdad45b4536ec9202912ee19757ecf36ee72901824d366eafd2221d625f5b67ba9864fd7125265f89721928f9c61c4eeacd8dee742dc4aebd9675f0af6777032f24d3b11b3f8ed4be293074be21489dc95444a46726e89da9a259e820ede79a4657d60906b8a76c244e586ae7fb3ced76f25c51553a18b2313ea27ae175e34e46c474a4ed6c9e626e89791715ab17bb6413140ebad93cd354b73914a7bc97bb8cb5ddac745efe6947d715acd2919deff923abbfb99ea4d05a0501b66659ee4b406c8acc4869d239ed58b4e034150b4740eae17ddc97ef01ada5990c3b34ef4de700d9752ce747743112459d91491bf9e89bceb361aee05237bb3c0d33fbc4a573ae38e3917d63ea135aecb739f6f78531dd475bb8ee78539efe7b035664d724f2d99)
    (pk 9 25 0x1df9e6aeb4c6e8b72f296c8ad02753d8e85f49aee5d4922bbb44806868bf59cd723141228e2eaa043b29526b36c934865beb0d3b49c9b71b0e4e8cb7e315bfa8e29dacbd72fcd69238d6645d62e8967bd0d223d6361ab8bfe7751cfaaad9b45eef086d2052b8637e915981a2f0a1935d4ed11f97d64d21eb4a5b28c3147ae1962474925ee579da726c371535de1d3d5b8bf326ecd035225d578286128c5ec6d7a4c12f7130cbcf1ae6dd3d96d6664fe4dc922bb6a5989bd07cf62194896fc0d59975aee29c948febad9eda36b17494feed9bcc4e5b2b3715479e8d748806df5db3a9eca41e8deeb71acd0cc5773d5e67aee188d9fce2b8f6ee1e9ad34eb410ed49dd2bc620edadba0f1cd66ae6b6ee5f908a8b7d00daced3cdc5575b948d606bb6914d6f17811ad1b0c9be7045dbea1ced5775120bc7322f715e0d0d3bbc14ef1263dba52253ae326a260784f39375936ee6bfb8c92ee4cfa3c327a0957206d61dd99fd8cec7)))))
    (pk 9 27 0x1f96f52a37732dd13b58618efa1676997cfb53da26ba526097395e0520fa696e058e33be93754bbdb16dd3b2c8fd123fb98c75ec39baed08b9d2bd6672d515e0af7bbb9d665b4be56a4507c0374584af1785a8ff239ddf48fd39b5321d7b17b56eea3b4f6bb9eecb7396e62b3163afaeb43247192fe6b186eeb083b2f2bbf8ae52734164f2ecb9491382c225aa4b96fdb2ee65974aec6ef9a7b6ac0a3b6619625aa9102a09edde3aabb912e02cf74e4f3d9379c4b1a0fb558475d15fe18ab4b8fa3d678d38d836571d2b58975fd5f2bfea2b5ce1a73dc5842ad3bd360f31ba7b9d3bebe38a2dec738b097569ec59b6eb92e82f9d77744fe8195d5f3aa7992e974e8b73219ef02fdc76cc3bd10c6e82d42dc9db9781c0aed9df9ea5b64b7019a0270ce63a5d6291ed0ce70b3b5513fcc784b30f45ab92e3a768c81a052b96f771ca5f39f0acc4a82796a899606b8aefbf0e8bd22ff1f7ccef3))
    chunk_9)))
  exact ⟨chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5, chunk_6, chunk_7, chunk_8, chunk_9, chunk_10⟩

private theorem chunk_0 : ClosedState (140 - 7) 279 (0x40000000050001100080000400000000000000000000000, 0x400001404040005414044040000000400000000000000) := chunks0.1
private theorem chunk_1 : ClosedState (140 - 7) 279 (0x50001140080000400000000000000000000000, 0x4000000440408001404044005414044040000000004000404040000) := chunks0.2.1
private theorem chunk_2 : ClosedState (140 - 7) 279 (0x50001140080000400000000000000000000000, 0x4000000440408001404044005414044040000000004000000000000) := chunks0.2.2.1
private theorem chunk_3 : ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x40408001404040045414044040000000000000000000000) := chunks0.2.2.2.1
private theorem chunk_4 : ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x40400001404040005414044000000000000000000000000) := chunks0.2.2.2.2.1
private theorem chunk_5 : ClosedState (140 - 7) 279 (0x50001100080000400000000000000000000000, 0x400001404040005414044000000000000000000000000) := chunks0.2.2.2.2.2.1
private theorem chunk_6 : ClosedState (140 - 7) 279 (0x400000050001100200000400000000000000000000000, 0x1404040005494064000000000000000000000000) := chunks0.2.2.2.2.2.2.1
private theorem chunk_7 : ClosedState (140 - 7) 279 (0x40000000050001100200000400000000000000000000000, 0x400001404040005494044000000000400000000000000) := chunks0.2.2.2.2.2.2.2.1
private theorem chunk_8 : ClosedState (140 - 7) 279 (0x50001100200000400000000000000000000000, 0x40400001404040005494044000000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.1
private theorem chunk_9 : ClosedState (140 - 7) 279 (0x50001100800000400000000000000000000000, 0x40408001404040005696044000000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.2.1
private theorem chunk_10 : ClosedState (140 - 7) 279 (0x50001100800000400000000000000000000000, 0x400001404040005694044000000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks1 :
    (ClosedState (140 - 7) 279 (0x50001100002000400000000000000000000000, 0x1404040005e94044004000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000000400000000000000000000000, 0x1404040005494044000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001102000100040000000000000000000000, 0x1404046005414044400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000100040000000000000000000000, 0x1404046007414044400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001102000100000400000000000000000000, 0x1404046005414044440000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000100000400000000000000000000, 0x1404046007414044440000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x41404044007414044440400000000040000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x41404044005414044440400000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x1404040005414044400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001140800010000000000000000000000000, 0x41404044005414144400000000000000000000000)) := by
  have chunk_11 : ClosedState (140 - 7) 279 (0x50001100002000400000000000000000000000, 0x1404040005e94044004000000000000000000000) :=
    (br 125
    (br 178
    (br 135
    (pk 6 27 0x325a462a93b323396ae8f8f6936bb9da0533a0fba291035ce2beb2cc3cd5799bc74d334826ef7)
    (br 105
    (pk 5 16 0x147eb627f1b57c8cad635d4faec9f6b98c4c823b1d2901)
    (br 133
    (pk 5 8 0x34b71369393164af48ff6f748cce5baf40dbb)
    (br 151
    (br 42
    (pk 7 25 0x1d11bd13971a76b501a217716adbe85a7f9a55876a3d0401dd66b9dae6731761a35ff41f20f9bfdfbc594ac7aed3e11b3d0dc93785acc0b9731a248b946ab976679bcce52bb9a82a3c3b2beb2ece85b96caf133cccb6946876e212b9237b94ac7e3)
    (pk 9 25 0x3bc970f3f9898d346c74046fd62515cde1de3b5f5ac2d54788652e6088c74c317ae396520d8f11b180b3ccabb98cea685c4c656bacc05c97dc7f620945c4cb344c898bd6013a576943a17478823b2951e379290c234fcb975bcc718ca2989f781b16a4b87a08766577b98d0380fb30e659878b69194845e4fe21bf5cbccdb8e56e0bcf1c8bccd42d3f8dccb7505bcb1eae6bb8a314b11d1bd341c25038b1ee4caef0fc603cce62722d66528233b2956cf631d58f21f5789fe5c53479b78dc6f7f10c62bb69f206f75b2efff1e583dd6484303c9aca4a3149125de5b7988b386839dfff163f216071be1a0f1e5e4cd618f2eed9c1293645bd66f5e8c65918c7dd67aeb1e0599cfe0be212a36f22ef5fac72f73a390b571bcf721b037ab282d2ad2f9280d4bd4348ac78de748683bbc62e32c785a34c4431d6316e6f1be5a1da49b469df932838ca9b7616e0fc69a1639a35d49a4b9dd6af70cf356ce4c60d6b35a17d76b1e9f339aecc94329d2b98caede0627ad0ca12b90ec8dac207eef2ce44b0472431cf78ca629de0e2cab223571ddf))
    (br 91
    (pk 5 18 0x35ccad69f44dff0349fa8659f110ce55f7ba44a4c57a0207)
    (br 182
    (pk 8 20 0x15cd68c45bdca8dd12809aa954682cd60e2b4b118ae91caf97ff37b74b796d2f9b701a733152ca43b1a1529fd11cb92f0fbf276b78879f3f2db99662399cb52ca51afd9100eb898ba2ccabb4341657625237340355116ca8c46d2e819a503ee2d65244e342ad2e4ff8aa5ce7bc57f8b5e996e32fcd269138dbbd430b7134b8b67fd96f744c871d155161db8a34ff8d9481f7659)
    (br 107
    (pk 8 26 0xae0cb62a5b79a42c8b2a45d661be7dc5cb634e8f8a8ea76c3e2cc4c21328d3a3ead06f5e680b995a75affacc051f10c3b109fdfad72deec44c4a657e808766d0daeb6b34fc9e5a9602bb9fc6e2ade4de27e75a9965593cb61af4043b3fae9cb6d424dfa2b34caad0b62dde0691346054502d135dc373547876fd2ca5f973b722efd7e4ed1f6d392570103575b57157ddb3ab5cfeffcd3a599131ad89b78762c9db355f58f05bf8e863369644c1af30172389995c718978985b48cd2268c37f92ec3489eb54be3137a26afa286f9b4b1b8c7fe31b33257a656baa1accc5eec89834d6877495d5f02bfe47ac1e5b2d9234e215dace686c6eff8765926e3818626b457626f898aaaeb6a7f9a2a1b2bc56fe43c2505b1df)
    (pk 9 24 0x18c7337e90785f786cda23d76f8aee45bbd7b95a058db125ca9492f227bd98e8b3319707297fcb78c5ff3433791455cb43d5f7e950ff2fad25e3406cd39c9876df475e968b8f86ff38d936cf69250a4cdb9e58b25f5a8dfa522cf72f261d9491f79be2fa2d1a968e98a5e9607b2976ecd6a7dd4aeedce7172e22953115f551d18beb52dfa0582ee2ec36b357adef5b83a56f47ecb8a90ca45d75290b2eb6af49458b92d6a16a21af4742dad8dc8ab6b59627348982a8d92a4b4af73297589481e818d99275be7f9aef1b8346ba7ce55f29cf155ebdd22b30a4cfb5a21af4a62625ce7bc365b46a1688486b78e4946b76ae2fce1d8b38be99a25c5a06cf44caf8c899d0979a1e523ad3765d8346e5902c7572d73f99669ec6f079155f23edd22d56302af5eecf05ad8a8e81a63c42aedc3b7ae2df6781))))))))
    (br 186
    (pk 8 25 0x121f77ddae56894ed710350473dec6462d81a12f7c90481def660b59106d945ac781785fc74046fbb319e5a4448b7b39eea47bb7b132c015e5a303abfcf382c311fab21fd18f26bc20db9318b09bc2d697caf73aee9176ee29967f029228deac94eb9ae9132dbeffb28462cff9276cb6d6d280a5f3cd034fbdc0b667bb09c9d8e59987dced5d91aeca51f61bb6579b676b542c0d6b3b8c8f776905d8f6baf49e2a58f59f7aec4df30178259e1f5)
    (br 194
    (br 133
    (pk 4 10 0xd6055e99c8cdbabe9173b7c9b)
    (br 158
    (pk 6 26 0x11bdc5645775db8b7d03462bb679a06626b9171be9664dddad46281a63ff291294b5b4d11b39c58d25d0596391f586336be039d0ade9a46cf7c64f)
    (br 126
    (pk 9 33 0x4d0a7bcad3985abd3aa94376c81b68d68f9c9aca4d068949715dd4095e32f0c9ad55884b8866335aa4f39badb80f578259ae9511865ffd5d9c7564cffa155b8ef738aeb233936a9ad6cd78683ea4894dbbb683be236b2dc1e578959e06bb6676abf4ea9163010ab42d2bdad8675ef035ad526fd4be5b98b7d5cdbaf4b6244b96cc4cafb6cd04ed4beeda44beb1838b71d4081caf6b6aabfd9ec6b33a7b15cb63389034d60e6b57bfecf63738639748efa06e729526ff91b592e25d176c9b2bc59cb91aad9e207be033517cd55da6701d5deebb3a41722577c737f4a8d2daed1f2addb9493606af97de21a8f26879af1914b74136e7b26b38aec6e74d8e51e4a4b8391fb657857d78664de82bbe4f397e99d1a7469973935f7b0c0e4fd68773cb24d08c85fcf76fbdee1f56cc443571fb92e4ce67a69c919d3bd3c752abdd7)
    (pk 9 32 0x7fc1e66845a232b65e091535a552ca80bf406b932b249a820e8d5dbbd861b6b7fcde4dbbabe32d9d8d5c573a18ab8c922ba474052234ebba97346fcf0adef11dd88ca9b747c4307894caab34b90c5976603db71b036253c3cb0a8781a36aec855c43129894876afb8809b703c13ddd189ff196ef8282d18a81b599d5deed72eede068eb9cd337d4ef1962dc698aedceffa4547949ce312aa2e8bb6c915e0d097edb89881a537518b76641f3d84aee72681936d5bb6e231592635b1e5a329f716c1c46ce2c88ca8e7eb2eeb9d4ef00fba0d48892372473ff015d88609035d4f7b33dc62cb015d887ae77a3318392fad5c6b8e6e8c5ef3ccce56a1688ecdce62b74b994de2ad89181c054b5d197dc9103bcb6797ab262e32de676f667be1b9d77156bae75df3c482babdce252206acc8f58debbad9dea4437a9667e5aebb0eeef1821de8cc92b640d8c94eddc984ae4628ce0d31b8d8aff8cbd66b09597dcc646a46f07ba2c9d668f7038954bc901dff034438209d6525b3b6d68dc4f373a6b1ef8ba0ec352c8abb0139434ab7abdcec7))))
    (pk 8 34 0x3da40f3cb397de8fa4577131df1339c683e1bd6dd6ac3c8ff611a51f9ce81eed0576a0f64994591d5a70543d24913e89c5d5e5d821bf6a622ac2bd1d36a6fbb976098693208ff579ed13f715e76f6c76c5f1618cf3db1dd475d8ed8f1b71345b4b2c367b3ffc4914d715ff41f7459e57b0c72f6ee473afe1cb08aa5c778b8fb6b4bbbe9eccbb30afcc470381a97ddec21dc363e7544cb1033ab561d9b6cfe739cebdd7761778b714695c47573dc2ce9cf7ac3ed9cf043d9fee2e4552d49996021daeed287902a26d5af4f72d8b67d9cb549e828e3fd5c9bff1db37cf7cb37ad7ccef3))))
    (br 96
    (pk 7 26 0x13e9761df1b8fc6a378ab26efcbb3db2d776cb62a72ccef70f279b4877177bb3daed58abf2bc8fcb66a67b2cf31ab249353932cdb3cdbeaf26f9a35a6a6e2aa3ec97df615b9903eec25d9e6668dc2c0ec7a47159e37079976d1da51e81c748d66c69f526509)
    (br 123
    (br 135
    (pk 1 0 0x41)
    (br 178
    (br 159
    (pk 9 33 0x69d6c3024c5f62d9776c286d72da0b48f523dad53445832e455ad22c33f9282d1c75d23647d2826dd5dbd2697c5e912db5505becfe21a1996bb247ee2897df42d45a25728e46b3b4a69cf1d8d915378b7e8df9e42649498f45a099dceedcffee690c68a08762d1dad71ff83fab89732e52fa3ee716e362da542d30f8a2822cb8b1500cd0cae0bc91fbfe91077b237c4c36d28382d499ae2d368be82d76ddb99d50c365b435136959e7259ab91416b797488fc89ea8fd16eb3682d3432295ce39e21525223f320b0d8385b8b7d739317164d1cf468854bd682fdc31a3ff2932a1e3f8286e44ba2ea89a776dae3dad6393f71f8109a7d5eabfe2dc03c9255a9116a3cb96e55947d3e7f416b4a238765234e568b6b41d136795d19a5c44a1b649292dcc931c4217a337bdf1862ec925225ba2a726f6b9fc8cb703a26576d)
    (br 151
    (pk 8 24 0x6b88c31494c506a311e90c6897ab96c7ef7055d8ae6447ff34f4e7b0cba8fea58669226af8c825289eb503d5bb1c4da43b618fd773d9fdbe3252a86ba0eedb24ca1b3dcee9cc9d73cc72d732328662a0fb0e5dff22dc92c63cb632adab1d727dc4214b699731746df153cb6310bfe0e0ae75461d854c9651ac6393d3281dd12cdbcd5627b2367ddae2f41f4bbf8b37d8cae62ebb8fd22b1e7f7b81affacc32da1e33cc8bd041e9135c9bc335d18848ad25d9f0c98a014bd92da69bb6325c1e1c8b32d87ad53e18a64ca3d48bdcf655b66cd63f888c64f2df6aeb5a2f714f9b4ae71758f61bfee9c0d7baef763f67)
    (pk 8 27 0xbc1eab4344225392796c6b8287982aad86b1e389d4afae2c574f05bf80fc9ff8ae648b868978985b901563c1a5d0072faf3cd737006ad00a8c9ee9dae720f20add992ea5838fce65738a5ea8bd0c3ef5c8af73935aa2f7cf1c8844b23c33f396e1e390185f3e2b834735f15d2fb553ebb9e6e72d81a41afa6cd63dff86feb4f4ba3ef436b9e6ed8beccd730c9b2fa61eb9afb23145bed2eed0dee756abfe25f4f5b599cabe06f115c0197b68cfe73f3203deee716ca91055eb16071b149919945a90d63f7b843c6b7b5a5be941078b74f1e81e673dc5665207bb)))
    (br 186
    (pk 9 33 0x6bb5a96ceb1ec973a26052ac76ee9af0b54ca462c7b5b2e4512cb996677fc542f4fe2f2676e38a6e5fed118291cf44bfe594e2abd72ead9131765d84cbfe46b1ed7e719c0ee712ae9948cb6db161f98ed6f5648d16497bb2442fd157175f486b4d9ae5e83effa06d536d47815ee462d22b1eedb565b5ba7cd70edf88b3a99d63d4b7b866397994679f05e79806edcca7dee754f015197644fcb5f65fc01da4f2d1a26c374e8183ceaba331cca6da449e9f6b520b7327f69e37601d1b5db42ddce677b918b39f08da96f1c9e4620f996b996e77bbfe4662e82d61338b34b3ca448dafac4fbb36f1294fddc4ba6ebe6cb59f99247bbc60b157acc9d74faec6c321365be20ed18aa87546076a9b6c36beb446421ca3613cdaaffbb7478a53d030798645f728f65163f05e31ec6d22afa7cdb666b0ca2cced71562af5f481cbd2233ba8d73e9b09b64e9460b1b0ebaf847e33b253ea4f76bd989)
    (br 161
    (pk 7 25 0x24665d3551108e5136784cbaa28bfce3fb3d6cae4dac78ab06885c6ebddaaff8ffdb0cb2ad9e83e7b2b5478cdd7eb88ff10ba2f77ff0c4d756a96c0d18ad6bf50fa8f10bddffb3065b9eebddaaffbb6a58877d8548baf59efaf2c31f4df10c6ac791bb538bac7afa477f2eaa1fe456b89cb0ed3cde6ab13d92dccef3)
    (br 194
    (pk 9 30 0x15d2ed64d13cebb9755daeafaa1807d133dabef701a16e92ec11087601f22848786ce941bb86696cba88d6e16e47affe072d1307aaeee78ff349d7fe5ba1afd6d097c317abd98fd9707aee756b96e6d5d670b3976cdd339d4b741f03c159e55f11b46ce2457f11b1a9014378bd07e065b0bf888a8d50daa9759cf696897e304cf2593a9ae4155adf4883f745e114b76b82b25199c2516a69a863f3ae24d2451bc4f4e3ae3085db48996c9637fcb76b9931b86a3ca480ac376f74fe67ba85b8936eb8b76731ffc3c11acf2f226f7fdee2f5db3c9e6b316fb22deee0c5b3c31578cb2ae1f455cb8bdebcfea5bf43b3392f1a5beb46720dd522ac4b13186bab318aedbdd8c8cad51ee9dfa217fc82b75752c5bc4cbad2a2b9db3bf1c34cb95b1c0352c56c4dacfcec92fad07226b3294f1965d1a76b2ad0f936c357c14e232ee81a83e17ab8b7bb85f5f0bf5bf73c07b2d5f33f595a8ee7526d97267bf4b6a4dcea49aeefaa57cedd5d92a4cad6aa6fb95f7b30cbb9787679bdc0eafba80a6ccdb325cdad57b9d5499ed5f5ddfa076735cda579edcf13292799)
    (pk 6 21 0x899872e7f2cda4ed2bcd3241507dbf743965a399348cbf9ed5667adc41735f1bf87ce3fa396e7b73d8f2798d48ae0e1795ec64b81c4375b26f27b9d86b1ed3c4cef3))))))
    (br 153
    (pk 1 0 0x6b)
    (br 165
    (pk 2 1 0x5ddda9)
    (br 169
    (pk 3 4 0x6f7474ea6a9f)
    (br 173
    (pk 8 30 0x6ed6354fde8fb77d6c2f67def1d74cee75dcab6ca3e8d0933d16d3ef72f05cb856ec0d2ec7b9e29301dd592df49b37cfa352e06b54b6ae039f97ba45b99e2d725dbb59d40f160573cbb5a81fbe2deee2fa6280a0e3ccfa3d0c3dfad540ad63147d670e6f406369cb6b47d02aeefdd24f81cb7df45b9515672d2bbb7b5cbd5dcced616b734798b7ee9e01cdc07e7c22f66936d56bb097d279ec4f355d8fc0be65265)
    (pk 9 40 0x1a6406aaec903b66c628bcb3b3d69a80d456495262bf4e6b978a81c35a4addb212676a3ebb3d9eb496cde6404da4f299fbd05e85bde8abdd7685a83e727a6f5701296ab7d3da5ccbfe7696e7ccad75586a4b012bdcf47d397e5768dbd07c73781dd17fdaac92da5c9ec37987acebb879def3866e8568077cf439f15e5cd3f3ba4fadcdf073382bcb81af72dbfe64cec3379940e6abb007e6575d8e6f4975b0ce4b4a7cd9ee73e804a99435257fc0facbd59c70c95f5e680a8e6b776dcebb33c72ec1cda024f40d877a2f6907bfeba9f3733c35bf33437fcca5701129aeb12c7d9d5be6b3703a39f82796e6e79deacdff6b8fa8be3f4b8f357c2b1e245ce6d00dbe971c9ebed2fa192e56e0199c356d06b7a437fd2f1c72ae2f1f9925582faf397469b4dee45bef8fa2a316696cfd094732afdcff1cb66c62bfecf5ebb68e3fc9e3d2d9beab3da926896cb8ff1500daa1a9ebfeb7137db2deb1347d37fa18be9b839902fb361f378f5db2acb63ecdfe712c35669cdc56b76d7a3d279da5b6c81d9cc8ab3fd63c17c1eeb77459ea4bf2edbf403469b5b2e733c72907936069940c7d0d4a93c7ec2072ba6ac796cabd7328b))))))))
  have chunk_12 : ClosedState (140 - 7) 279 (0x50001100000000400000000000000000000000, 0x1404040005494044000000000000000000000000) :=
    (br 117
    (br 178
    (br 101
    (br 127
    (pk 7 30 0xcb1fb1e90ca4c060b2f317b8ea65057f347eafbd400e6abb24fd95cfe0577e331a79ec8f9e1facfb7069c063975756ba2d8dc5012bcae110796e726686a4a3f1ca40a823d40c839e2ee33f05e4abe20afce4583cebce4732663fd8f)
    (pk 9 32 0x3fd5777ecf6bacf00c9a629e6a88dcd0c0e6714cd335e996ff9343c7e0559bde399fde4f1b275664f5ebfef557d5c5563c0b507c70281dfc179dbd902ba718a7b1f8ac757dcd93d1963dd4a49b51c9d3f74903af4baa4ba0a2ac7ef6292060e05ef2bc727ac79d5ff3fe317a46b3d66523f8280beae8db3679c70127975d5922aafac7c114b58f1ca578ebb876cca5e4809fd5f269e99905d590dea188cd389a67ee7b5edd903c63d90c4d336723ffc9e057adf84fe194b6abf54332c19dd412aeec46ce0f8e75128aac78e81f89de251a7154102bf67b038dc7e2f8985e011573f347a32b53147a2188dfcf32dc3b8e670f43d9247e271c647727b04b443143475ed29fb019fb72df9295d33ec81cb78e6aa47da9d43b339fc0e9bde624f3e5c5393325efc1a78ebaf475edacd8f4b76b51b8ffde818b20f3dafd5617a5f5a251f8a8b1ef7483e748fff23abaf2af9d47e6a94af5eeaf9d73cd54ab0225f8e520557c7e572dc9b492ac69dca4219bf99ee47f3711f3dec33d68a99))
    chunk_6)
    (br 186
    (br 58
    (br 134
    (pk 3 3 0x38a34fe07)
    (br 109
    (pk 8 29 0x59b9e3a353e7f7b8862a069d27a45de039787f33c67be1866ad0ede39d48b398d66c37fd7ad932886e44a3bcc2e5136b5867999566f75ea4454728d0f8e621cf3e3178fc58bd7bb18bc58d825eeeaafbe603f10e98fa881a0ff13381c0ac344c9e1b3562fe719ebe33baa7c7f0b76d3e06abe7417661d3dbb67f332ccffde23c6bb6914fbb48d3f3f7d4c8f776dce9f8e250c9168ccc9e779fd669f619780f40c59b7310923128bf88ff2fb4a71070cd7c7ef9c1)
    (pk 8 35 0xbf160d99b1a7c59bf6be7ed89b72b6baee5ddd4af805322bd97f3bc5907065cb3a6c884297f51e5b8840ac316749b5de917b874ac7f83b231c2e2874a94788719667e3fba1aeebf39336bc71be667f2aa6586133728957715295f89feb5f3bdeac2e5128ac574a57dcaef094712e30a9be72662cbdc5fce57e5cd2037b37cdfe7898d9bd1d744b73d9b22cf912afcf70bd2f50e892441c0399cfbf59c005edb7d745fc3341150b0f0cfdc8262a27b234bbc58fd2f9dae6c1e9f2ddca44c1c0d15a3dad3e6393d5f630e76b81d5f2b5d92cb5a62659f22aa8995afcea8c11c710fb53cc172d4be750c9c9cd979d55f6700fe6cb7331f0c9992f83ec90487df01f180f17a4329a73d9d7eb95ad3e4ffc417f3)))
    chunk_7)
    chunk_8))
    (br 119
    (br 178
    (br 109
    (br 135
    (pk 5 21 0xedd9682d45f3cc3fd5b4a4f3295f73666acbcb3aff6bbdcb3bf4102a061d99c4dcd)
    (br 151
    (br 123
    (pk 7 23 0xd17a32fecd2ff035d3e4b0cf35dc01e373b5a8c53da68fdee5210fc4dc574e7503b5aaa3922df24b19af345bfb8c902cba6c0316e55915bc422b91885a48a1da0a0fbdcf67977e2c0738a2d7e715bc7efe7158ca4e28b2492acbd7b5ab3435db64925efc3df733c067b1fdd1051afd134699c646294b681792f73cc177e2bfefdd40d1fb9)
    (pk 9 28 0xc91c95c1e7b67809b4a4ea1f4fae919e664ba7297bae835db0f6ee755f872b374e750b508793031e8eb2f3ed959af2d6a7b2901518069174e0d2ec16834e079f05a83507d17c03f5648998ac925d95cfc1fb964900cae16a314ea3d3d9d01c2d45da5dc95774947274e7fce29129c947837df1992ce64918f5db3cc04ea069b57efe0da65ac45ad697fdf647b91e7a82d76e1b2b81c898965c58af03dd3cd8627c87ab1cfab2e71a73930436376598fc0ee77b895927c688e61689f722d592911caec4a07d6b8c9789b5c3f3a314f6a48c8c4599d366b231e67bdfb13f85acd9f817c6280f8c9b6ba261e8fcd6c0c9f62e76192f9e64cbed776c9b7b87a65ace9ac7e839240ebacb9fd8d925ee82649fb5b78658c7f25411f9196e5feb7225c79a901e9d863a7beb339fd924628fc06036e7584a648c5e623158c1b9741039db9e864e8740f130ec5cd))
    (br 81
    (pk 7 25 0x1acd6f70a1e49a184bee4bf6f2f8b7096fc6ca4b69ef92412b248dbaaec31bf5261b81a088f95c5f79935f0ea775669acc915bacca78d64bb242d4ca7c881b9a7a0dbd97e178cb3050efc1a0db19ecfc9b7723)
    (br 131
    (pk 8 25 0x62b27d0cfe021e9d7b8867b10accb64f3dcbe9ac97914dbc99e62fa5f2e796f26d6a525b80655886d7c539ea20f2fbdfcf456850cf62f12a09fd2e3d5b39cbbad8dc775c87c5b2dd7d898d75747c9b32626a8bdc36219a2c3d0687ac925c7aedc59e610bddce9e3ce6899fae2b9d2d81aea4d358f4018f668155135f9c9a628b1af34753e671bbdc5e45cf3752bccf818d79a7f5717d7bc896c0d627789e3d44c7be723fdb86d9e3a0f6263adab5a876df2ad044a7f546444ff738a4225d6c062ce8b3cce57a7d229700c8a3b7710d91b30368f25ce714abfd3d9e457789ef627d244a2c3fe4cd00c4f3a7ebb0bc75adaa3f0f6169de0a06bdc52c4ad3d96c9e756864be753f81a5b7b806a48432b9e9ed771bacc9f5f)
    (pk 8 27 0x654b81c4a6b46b3255e263ceee43e2c167d91365ef2ee169edab7c5762af8fc4bb5cfc6cd6a73c35749ae262510cf665cf22606e4913035aefd22aff2b4a7182d7e9f7f1d5990da4c43899774a521b226d0c16f2d7757c5ec64346975292dcefd71361bdf3c420bd718ae8869744c061d58f243621379363101d999faa05989ce572d99ca4ea06c4c89e36bbdefc0312abe8cfe136c331c91da6f3f81ba564976dad55f3cd8dee74128b2b83cd2b5e5ca58c62be8ea0e2eb17960b7f6a876216c80b2975be068e9491886026503f14291b3f9a16e2ac5aed34a73cad1d3d055936eb5a7d13227a55da16aefde62f70110ca47f9f044f37)))))
    (br 103
    (br 42
    (pk 9 30 0xc774973591fbf52e263a3dcf5dc55bf9a4bc899fa44299eb0cb7035132d8fced3a8f7de64cf6f2e8c8d8a8d38c365bb91b39fc461e786cfe2a72edca7226edefdc4b79a4d233fcbe7115112fc13fa6ee783ca73f99db50896fde3bf3d86e9c0e5b86d7e7a3f291539821193ce7186cb76ba0afdc577371133aa0cd1fa449b390d8a9ec9e371db32fcaf14f8cbf76dfc97b338ec862a5ddbd63fe498d5c7e715329276fdca3ae262e68616a252adee76edee9c7e03a9b5a0f29d8d1ad68c67941bf1563a8a4bc69d5de1db492fc53dde65f87b6497c3cf34a26f64b80cb710ca43acd299a18bc6e6b4667c4cbab35450e3feb97eed2b8cfa8a27de5d15c078c9a1df7c91e59fcae0d2a19ef055642af3caf524d68cab2a860696e83c50865b8ca5a2b5452adec06ba776e22a9876bf61b5cf7c4f45dc31a1eb2efb9a4e8964b96ec31295c5a8c84353a0a92e421b64ac7)
    (br 50
    (pk 8 27 0xf2f3dceafbd7bed1944de657057a4bcefcc47e5fe306ef2ce672d6378f333d4ca4f12967a1e90c8680c8e5e37578af328d14dcb1716e77e7cd23a261bdfa317e5ff1710c052e7f72d56434218983c436b631af8b12fd19c40663722bdec978d8f8bf7503b138e3201ef25b8d987f71579c8dd663f778ca781e10ede37bcb00d1a396c4c66ec5c3d973bc2be26420f012294e8d3dc7cc6d2e4e9c3d697f397997e372aca4e7adcd27967e0a6e75913bf1e596e58a3d10e3b3d8b91f9a3f3cce60c78eb11f8f7ef5e5b98ce8fcd6f67af39ef17f1d5cbf3ed0f8decc2196e646b77e7a5f7ecb71fa1a768dc5ee2329fdb94923c4cf63a0696c031fbed316318ba9b88392d693947cfe0713efc2232671b0e71b88bc0eb31d91)
    (pk 8 27 0x3decf8b78ec710dae47e2905883c46e4e37723ab8e5496c2977e46d29c76462c735e0b4bf573d3a711f1530e949239a2f2db64e4a7133b723f1299fd9289aff1804fc723634f797402de3a11d61ea989fd6d71d12d87c4ef226315befc82bf62299f87ebf1bf676a691b14d4e791c29f6fc4a47fef21a3b7e52504e592fddd1f9c6ee1b3714d5f525773aaccae723a642937f131d1f9da2f1b86dc4ce7f194f38b18bd05663b226aa2ba2647d61ccc6fc8ebf6f6b8df0d9f36a6e67a915c06311b808d8a94b724f924a5f32cc3574346e233f087754c3dc7ade768f68eb4eb6329f10e8767cc8431e72e2a62ba72397a4e264cf5334e31fa45b2fe1ccf923312fa868fb22884a43b5f96ef6ab)))
    (br 91
    (pk 5 20 0x67a2e3707bcb7af35f887b749b07bbe7999ca732d45663b36bd47e899bc54c4a5f9d9)
    (br 82
    (pk 5 18 0x7b36994a6bda9a5b59872537b798f7c4c653bf6b8fc7b868e4b2977a90e8d)
    (br 104
    (pk 6 17 0x2b794da33cf48fb7d95c532bf2cc5691cc8fda505a9abfdb8a6e38dea8b5ca3e7b2e9aefd922924b55525ad1e766779939714da7ce931)
    (pk 9 32 0x5ffad99fc74c4ae9a1cb4fc616e646f8c43722ef726ccb6afc22b103eb21f39325d3eb718597beb845d633661b76d2aa31674f0ce65fc1939356ccd0cae2f1f96d3d17dd39fd1f6b951b76e3d7791a68b0362ca63f3687b8e3836991b1fbbdea8e5683d5f6376e02bba68f4748d4803accdefd89f8c7e5323e54fed77445a7c6f6347c5669a51ec726964168fabeb3474d5231f7011b234bbd4647748450b2957ced6b8d9fc7efda26ef01cf23e0fcdd69c67f4f530177844643a54cebb98e2667abbd41b298aa931d5e31726d8cb66866f150b5028e66572b5aa348168e4db7355c8e4e931cb380379685a3b7aa670b515f70cd24a4ab834fab7e9e36a947160680c88cf7ed4ccf89a5adf08d44cced56d0ca97bbbdced6a58790ea314c773da53c2f1647db9c54cbae2c2fb314dbf8d35ea0b722e8b5ccacc0af707b19bc7a9a360aa7c53df4b513338caccfe9e18f2b56d535eac4c71c07647ec4a52da99cc45b3c627b236b5666f039f3ac8a0bd27699ea4bf8082f188e69ca3f1))))))
    chunk_10)
    (br 86
    (pk 0 0 0x0)
    (br 109
    chunk_11
    (pk 9 28 0x27c4f18c9e58353acd14d7105bcb2261bb9b294f8d4cab7fe2b46514ff89f4944ce54d472d22644cd4e6f8b09142e2e8a4cb85b897fe417cd86aa4fe33a426fe47366a9f2c96669c978f87f8c533ee944ca76fc711b9b543434a45de5c0bcd2912b30de261baddbeda0fdc57368c1b80b949919b132dcdb2b457c2fb51b58df497af7da578b2c2d6e28f4ca0f6b589baabe1ad99131be903ba4a9c52575ae278efc715cda32f292c315aeca98c9cd85e39bbbb4ffc8d4c8a1ad7c56e138b8cd3666b54fc46bf36560cf36a6ec1ad166af52780d2534417e34725f88fc7fbf59bd4b36323471209710f0a4c7462f482d8cf317b599cdb59abefde11482ecf7c2985c3e0add62cbbc4dc17f1798df568ec5d07f19f15ae366358b7fcd44faf9c749904936ca5ae670b0bccbd42957acc48656e7ad24171c42dd784f52ab1ebf89bd80beb58f4d21df91a8c935598fa6f6b47e8ed72bb9c16357e99cb759bfea8679a93341ebb26cfe904ac7b6934f55f1b)))))
  have chunk_13 : ClosedState (140 - 7) 279 (0x50001102000100040000000000000000000000, 0x1404046005414044400000000000000000000000) :=
    (br 129
    (br 161
    (pk 9 25 0x71f3b23298b69ec6623a71ea439cd0efa5fb1abbc6d292791dbe4bb26c8385bc6ef3658e6877f261be119dbda8a76eac1d297ed34646a291293f640e2a0ff5f2203917fe22b8ac6d377a3b48faa868708fbd56a48cea713c869e5d7a778290e127ecdc6936cd8f81c45c22b04676694d4b83ff425910da1ef79aa1585fb4ecc9f6af2c60885913bc6e536cb9d22559481d0ab677b6c912b3f5ff22e115ac4ef7ea36987afa89a8268d3bceed695a71eb66715786a4a4419f27fa3fdea14c669de377ea6a45ff233ed8694849cedb616988825558d48afd6d4a4e687a64d96bdd5241a996d07b4c53863942efc61711713b8fae2f37a65d1117f70281a22ffc35463a2b4892d5b545843ec6bce3fc286a12c7621a92c7fba61a114d3c5dd726c973d00dff2ad04f76132a1efcf)
    (br 147
    (pk 7 24 0xa13a73214f22567feec473b338077557fa0fa0662ee9c1ecf5265d2b9a00dde9bfb1146a6ccecdc6eeb75ab3934bec91d55664d2631645b2ff9b6e7678ac65fb23bd6a8a4526638ff83bf6751d51b3c531f09921be1fd1d5ff3f91e9)
    (pk 9 27 0xff839dec73f974331d0421c8e381f8b974a77fc1302d501ca8dd7f23ec88d3bfac39a0250ea49495e72eef79df42090c9d5d11bf9bb3863429a6f4b8cbf5494ec55769d9cbf406e3ca46753b7c0d6a83cde91089d4711e4832bcaed2e9db0c2f0453e9894674723393faf5b708a700c374501235d2b015873d8cab0339e1342bd1c9d3bc6f2b1d7fd18378384ef398354ee0810491286a6f8c9a461e50b18dc125cb55843aaf5a0ad0ed207611cd3b7f0d4052b11bffe93445ca1e9dde7f2bcb6539e1e42b02b3d18578cc624e7c21985284e8f2d8a9c465d196f6bb0f149a2bd52e86515363874828d843525b653b14c7118926f7824158621dab42477ecc274dcd723fd6701e56ff90fb09bb3cffe36a99e04c3fa19ef4f818d308e35098c1ed3c236ffe508906e4f4109a86f48fa4a1694650fecfd079fc9ed56374e051aaebf6d2218081a74a130c1309d2854ed57fdde8e750136750deae8d437f78442acda77fc6b4205b5290e77a50e18b2c21e4c50afd47cf2799f7)))
    (br 159
    (br 147
    (br 163
    (pk 1 0 0x117)
    (br 202
    (pk 5 12 0x1befd3bd9d7ae4c438e62c34fb2422727f11ffc470f243862bf989bc21e199c58fb35)
    (pk 9 29 0x47d37598f6aa528d3aa5d5621cab7e9da4ff4e8e0bc62bec9b54b507948452fac0b7bd1d869f79348f4ed6907488e665ce6e9ad869b298f1b548a2d5e9182ec60f434437fca593c79da43a7f54d4297eaacac9f6c9cb58a492971ccdb19b29d9c7173276e61a1c0e91ef1f648c7247643ef19e4e1a21e7c9b1e4ba86845ebdbda5d0f291ed77eb552bb5685f434d4bb3e4fbb47ef1eea4fc68e77291f793ffa6baeeb42c969749f350c839b5e74d8dad465fe5d39f1700fde167d82d3e7be791b2639fa8eff8ff4fb5f550e5449f394616c952656738b6cc719b275e7269db947fafdae06b25ff6a9b28d2e1afe86a4ebd3b36b548d5c21efdc976d94107292e9ccfd0b6ace53240b4e51f8f672587432fd0ea4c56572fdc92c6586bd6329e1403cfba7339d0c9d7aa28536dfc0db7f0cf4f7467d71b786a72e95b5ad53feba7f4fb5576e7699cdb577af159b2a3751ced5ec28af98f0435b6cf19bad5b0c8cbbbefd5390bde7b43511f14db6ac9e53e4c7b5a3c8336a7ded2e95c6a4b0037fc3dbbeaebf29478d0d445c8674edb4fe387cc33fed5353f867d53fc3e394bfc96618b30d3e87d7aa4d0592577fccb1)))
    (pk 9 23 0x8e0161cf11d0ed58a737b564da0eebfece2d9bc3c3dc9308bf64f1ecffa1d4080536ae15df00c10119dae88662ce37838068202e421ee91729793207863fdff1ea37bc61888eed70178e0282524739b38de18aed76e5b64a0bbc13538efc97171f82602c216ae4bbbe5719cc3d3bd794e1e7f46f3f55c67c2df010967e1edbd2ac1d673b987bd49877fe7f99032ae3ace558de324b30c3c8bea8bace2ea9f25b24383c8eb636cf47777956fe08777184b13609b544d89574f9563bb9c6a6245c752da1f12ee86f325b3a23ad8adf8e5322b8e9d4771a8fdfb31675d0ce67bd764eefc1e198f925fb25fc5d086fe3a86a9c8e033790aed521a8a721e3f70ab6f2b0ad1dfa31417f9c981721bbd1ca5caa49e59361700ccb4a76070171d5205ca9895677e902e0e3d9729205c7a650d3931cda6559b5a53bf2614f1e43956018f432a78d0a70bb4b95a6ff95643b7dfa6d6957e0714336a293df1f7ec8a07079b50a3aa6da5693fa5e08ce12ff5755177890650e410c9f8e9dc82130878e6ade428647a073149782249259b67ec868695605d0e61e9424c6c50d4ffa45b36694d7f53b15f543ba3236fc077f833bf18b))
    (br 169
    (br 147
    (pk 9 23 0x3bcefc6d76c94f75ff0c69b4745c918e0d8bf60f61174c49e826dbf6dac88a8c74b0ba9927f8ffe16c83984a102e7963d46f4e12c0dff3dcfd1f095ffd38ca1ef01f8a2ae394307eec05e52d8d77289f8e6f41bf4d392ffddeb4ef115a6396c0d6f81e0e478d251140aef03f1446fea79af0a3083b10d7555c8e1d65aef47c64882bfe3aec81d84b6d572a91dec653dd8ff0381542d51148b557ca820fd57fa72a0fa19763fd92e86ffb77b31e97f86f0a3f6a9d47701f5c3705910f2ee9b3ce055093ffe003fd29e4407e57fdb3be6b9d50abc989566492b8ae9daabd572b0e5fa8e538d4c55d3efd8eece1aaaddeaff6ac1610d47db2868502ecfd902ee9c8bbe67a05a74e0d11568d17e580e40f4b549ee9d05c984b1c990cff9b9b6b605ff221aa0ab92e7270d0df5614efd9b77936b4bfe55b3d89de578335c2547d950b94d93ec6a62cf1fa0d48b)
    (pk 9 29 0x6f3dd062b1fe3f02977a4a41622d704fbc1ebd07cc6f7a157474c53cf715c59e9777e18cbae8f4a81ca10bc21593daa3d7b8ae94354f8fd761115bf9deb60deefba3f7fdfb1f67f6add17b96c6a05818ff6103e3339a19562b2b8f681c4b156983dde3f0357a87ee8e63bb08ff04c29cf75c7453bf84b14e7a3fcbbf2cf915ff49fe3c019cc7702f847f5b15c75bcc9f5e03b1670145b5d1178d6d9a70d0a1bd78d435f494f7ae8d5ca912acda6299ede219ebc1c74c4545c7069ef401b9303052f5f240d892f3b2f417c0ebf18ecd9ff2ac246a79de7a42fb84b1a98a77ad99e0855b2868d54317ace4db4dc981cb6f707b257e3a4689bc05c7bceba915083c9e8d1fa0b7d37bf637a6cacfde958cdcd94b8e6c2d3631e844436915e0c6f2d95096c2620e5dbc80e1e614f7fc073f123036b95974ae4b9598a146e43c10a8e5fb055637906574b5a4db128ab4c135599c9e8529dfb6bf789))
    (br 184
    (br 161
    (pk 8 22 0x7ec6311531d5f8d729f28e521d4d8c44c627d7bf46c87e562214ff644432e8937d88d553fb6080e36f19deab35dda29ea9be75fa1de5832443f68517c7cf788b0cdea6bd3f514638c2445d30b8628a61ba3efde56aad5a68c891a272c198baf21ff7806648f8bcf7854c5dff5f9b8170198b570aeb94746a3bdb4e3b7f612e35a4a474c4b4ee53721cdb6a94b5debdf68e887626bf784b3fc831ac34286b74fb4c477575fe7ef1ad85b5d509d48ac3de85cf033ee076945f2da99b27a06a14071bb6c3ef5c0be17ec1dcc9b5a46a8d435ae3707817075d0cb109556fdde8171e892e84aab3103951de17c661af4373ec4b338d0ee98b1e99a4541ee529038f4ec7)
    (br 162
    (pk 6 28 0x1790053cab72c6994177a2fb3cce4b1cbe3c7b53e3bd0b0ca77ed0a8e0e6afbd0ce4b3f0c562bf22e3563)
    (br 182
    (pk 4 9 0x18a5dde7e4b29a8708f53e355d)
    (br 155
    (pk 8 28 0x58dca3d4193652d59b62d3a7d3bc65b7fc9e7fc9646bb4bceaa99035fb9454e863aff169daaa63b9da050c9d318889f033fc29e38531af2257daa4cb6558ef2e29de80bffdcacf2769e729d636987fb4d5a579fa38bda77bb72ef199e0a5b011fe67c0c75aa1342d555541edc6125b6fa62ef437fd036a8eec50aa895ea71dee553095e8e80a15dbaf2a4d1c3c019f03ba83f097fe85515e4049e8e57a34772e9d3f6ff8e9b87f7a394ddfbc67fd43fa42fe5877756f06e050b3ffa10def276faa1f8ccec91fdaf50a75823be34033feb6375d8447e9bb789ffb1be5cedf1a3e1)
    (pk 9 31 0xc96f08b5c1e5594e628bebc832023994c0db21aa9c327b481a3441e27ced797ee79033244aed7e195b67a3e10745b32bba11fb4d7a0f0ed339e8fee01cea5d86614f31447c2ea7ec64a49e8f81caf2d91729c45c6e11613ff0652073ae4b5d2e3150aedd1fbc7be79e809bbee029b84f3750a3e974f9d03e30275f93060545ced08a4b6ef1dd31e186b3e5d63edc4b3194df93b3a7bbc25d8dd1f41f40c0ae507895a57ec411d527db627f4afe397ec6631c99b9b6c31dc6a22bb6ad1dabfb2d906efd7017c6ef1dd3af692918b76d5545ab3b5be914f98dfad5311f9f66d8d3afc0a8e2aea1fb76c2315db9b4a443c66d976fdd9246936b83d7eaaa5b0700b42c3ff2eb8f08b4bfe3d12ca5793147321bc28a7bd531ee3bdfa9b011231ff9ae7e5594e7ba2e75276a676e4de330df93b0fc4c5fa11bed097b5ff3b4ee85017e38df7a7f8f262eff53b745d66c0bed9b1fe81b7d1a772f7849bcc93d279856c4f190264849d55fe4fba779f8aff538358d1fc8bb4d73dccea8658821e4449b8872b42855ec1)))))
    (br 147
    (pk 8 25 0x14e868b8795e988c4fdff3f4c5244dc7433b903fd9b6856aa38358e76ebb489d0cbc8f6b6cd3ffc64faf2577fdda63df06bd3bd0cdc6d55ca755fbba43e5db54969f6cb391774ec37af3bf8f2f374fd576976f426d2db8abd1f84b6742a398987aa52373236b7caee51d473394063737cdf377eb3d3664da9f255555c7394ae55a38450d4ec1a5e589438c33b6b1d498cef330a2c2beb8ff61b56daaed9287c25b24e8633fec72c58c77a10aeed3aaf59e51c7fb56c30521f338ddb7847ef6e10efde9eec4a116ee393e3550a2dd723de41e6d5b4726d1dd3e00ff5ebc73473f4f2cab371f5f20fadb9277b08ab371a9de595e437c936a911dd3b5d1733f1e434731150ee3e142ba3c5a0f1fb8bbe36b42672ac771b94b17f)
    (br 131
    (pk 8 24 0x369c6a7e8f494ab33a76d74fc69fade26cd4968522e62ba509e4cc54faa229b9df767789662bb9e1eb3cb615ba37abb0c71848512de3f69a2d1bf3c9ee4ef16c7b1d491c439647a18f1cc2c7d0b239a9cdac294f282dc73d1da856a8dcc4579d1be3890cf1d07bc0998aee99a54f026d53fc91756c74ea50e797548fc3b84086f1ec735fbcb6757fcdf3a5585710cda4f8b4ab3a85fe9846fa530ea91dab350d4fc4fabe799e378dfdeae53b547e5b696e9de3d520ceadc204c5)
    (pk 8 25 0x2e893929c137e9173fab85748891dc8b81b428d0b62cd57a3a18892ad22350bc669a84fc57bb1db82606a84432931cfff98c445b75142b657a5f029d4ce160b314fe3f379175d94b4d7e3b84450de75aa4162fdb95de0f12756984b22e75c2112aca47ebbc900618ad6aef3d2ee31c53a04eecf97eb7bd78ea25365bf3c128a8fc733add04dae7f558db1d428b87c7ef5e43bf6bd74474fe769363bb5d3e09b099cafd318cdf0b920eb3a7d9e3f5eb19de2c6ac38d0d57474bb8c2cbb6b80ce861fe358c872bcab5e5b60b02b0b24af861a92d3e8b8a70b63623bc8ab6c94ecde6d097287a043e3992019bd74bf3bcf4628b30a7a0b4a61a137)))))))
  have chunk_14 : ClosedState (140 - 7) 279 (0x50001100000100040000000000000000000000, 0x1404046007414044400000000000000000000000) :=
    (br 115
    (br 100
    (br 131
    (pk 8 26 0x73b6b07585bf789e59c5bdead52da6825350aa47fee18ae2a1329c45e780e679bdc96c160afda4ccf0c365e3ef1cdf55c23f1f729396fac92da5cf70515d9cdf392da5cdcf7fdbd38c7cc229a11f849ae0e0629a4872de574d164aec6729cde9adf03986ec4b5de20bd5472d9d1c5ee851095c7e3a4572b4b06c96cd895768fa3bd4b65e524b6823f293289456897eb25c47bef8950b2d285a52b1bdca78f76fc6b8a386ece573f49e4b83b7d1d7b94ca796569489e729159e2d1caf2de3c8e73a38b2bdd15f4a9f38cd34a5fa609509bee7bdcde727bad93c6e3ee9)
    (pk 9 29 0x25a5216f77dba46e33d4c56f70ee75cad6d3069f34ab4ca67524a6e9fc1ed55ebf4ba69c53c92b47f1dd3e09918881c75ac7e2b03af12ca7092c31abc981dded605f720bc6659a2bdaec973885065265123bda548ea79ae9a028ad32a926eba1094c286a1e8f9ac1f22391a8fadaa5c1e8fe492e6b523ec24de4d6b629cbd342b4d42e30b7ae2fcf19ff4f72d919e5a45fa2f648159e9b0459340fe4c77e7c5bc4d234e36784989667612ba453456077153bb08da5e4c7f4f778fafd02ec776a61f85e7a0906ad33f59747e16f712299f450bcaec2112915987895e5383f4dea03d2e917b8ab24cad534d24a47b9b81cfe2598eeb92366e98234d64a34578f32895492f391239630184672df039947d0932294e76e1e64e1d30e51bebdee2454c7350a2cdab796dea697395d8c2c0d48b5592a6d61c9a8950a675eae8e51b1a2d05caf19f59a60bd72da2d2bd0f8aca71fe42deb3d8c57dd23f730e7c0f19cd668e5bc5e0b531535ddf103da52d2282e0ba49c9348b2e9f3281c260c7))
    (br 88
    (br 186
    (pk 8 27 0x1de0d3e3cdfee657ea4bbc58df5c80cb6474669a284a830f20cfcd3192f0e8e522c316a63dc584b95ea5b694a6c6469e078660c9e970921c650bc11f26d3bed0b1650f826c635af93981332bbd23fabcdadb063a2c8447721c033782edaa92648c3376c6bf12d015f895c9e983ce3c1c6d695a60f3e4130a18eb5a87ca6e75ea4bdd8c2d2e837af451b57e0f0912b558c8c8705ca67f0cb386abc8ad62b554923d35d9767f3ae49105e1158bc87d148e8d9e4ed35c66920b3b9219578ce0b8c9ab2efd849fc5e465790f07888763049942f8267f9f1f271e03c7e0bc10accb4d553099b5247312c05ffc7ed4353a7db5a72ce2fad1a46d088c17ae3da3ac604cbdee9142fa35dbb5b8ba847c9af443ec6a746861a7af579799fe7)
    (br 36
    (pk 8 23 0x822799178aa9cb1d7169b3cc8bd4212613969715586aa18968e4b59ce2b6c6530ef7f1a20c681d854225a1c39718e8fb4a3ac6a4a1a1e1051b5565c736143542ded21c555e3c7fb0f10cee3dc97f046750e992c25e0f1ea49047fc68f2698c9555bda3bf1098b04b7c91721d764699451048b5f31ad3237247d2356ca4bab212c4aec45cc91bf688be3d217aaab9dad33bf6bb279ad32af)
    (pk 9 21 0x19106647f0496d24329b1b4f3e42dd202e6d325713cdf92a49064f4d1799f08441e524274ca61798638269f038ef11afc794dea7af3a338f7441e9a354115df874524c94e0d1cfc3a7cbbcbf9a1d324d1d17f123eda1ccd5323ea1c73a63e45653191ccdad34520b8c716234660876921558f82d4c7dd24b0942fc7a9d7a4a9e6d14f492340646bdf5a9937b5145934e5c8337d3cda07365edf3cfea1778b3885a1c178c8dbf388780bf1532fdad128fc831c7c19d47079b465bf285f21fce6a104dcb9e50a1c599e32ded6b45921ca705f4c7937ae49854d3c5363474bb4c1721a87a4b914cf9194f85b9df681ffa621cffb76d6341e9ba43fa7e0f8f05c9f55465bf1949245e07228cc745a468c7b7d4239859dab4b7b45648e87828b87f8e3df553e4fa6dad8cd612e31c3587cfe39e3bf2c7ece19cc82ff1eaf)))
    (br 64
    (br 176
    (pk 9 26 0x6dfb90bce639aa1162854c537be33395fe2c46fe17893bf4c21c9735eba41b6a63725b8f5e67c17ac0d44b72d736d794fa9bbdeb22678a4dd2ea11af13d57ee2af0aa9a6572d9a99d9e1abf8b6979f43eded0db116dfcfa1f6aa5c96df3faf46ec65fb1c88cacf16a60bf8f2db19ebc5de4e3cceaf8e0133deebcb8b25b6d60534cbd0647124f238b50a9c2f37de8625b551f25c45f8c8a5fe2c9b05a9cc936d0f99c5e7ed65782f3cd6cf8e1b7255c7e5b3bde68ad7ba5cae8be6712d3e9a0b94af42f8e3ad2b671e7153887672bc09912d35426ba32bb9c6ad6028f9ea48dceac9c4af0bf55228e0519b73ab4160be27a685c9725ae4fe9ada76e4d53d246a695e87cdb6946d374b9c44997f6df45e4969a329a80b4b0d7a374bad817eff119b4b40bfcddea41f795e9a279a9bee9c919f06c322e2d9b4599e5e099682e7beb33e39beab80b3439cf0247d2645e75dce29db64395e329adf8a6676fa5b5eaf257afcf94b8a624cfc1)
    (br 216
    (pk 9 32 0x6314b2814db21f8914758c1121cdb376aaf266b915e8fcd58fb3fb0c6e1ff0d8538e9430f177c28fda58ebce253be437d3729aed36b63356c3508b26ee5179586500d22255eb4a7fe2e28b30420f8f51e53c51f5f9cb1dd1ad31f65cc957163907f65e3d0a4350a6e4280cbf46a1547a5a9182e52b8b21ca12ba320c5a1bdda9a7c508e9f91b4c135f95c08a98b6b2bf48f71629bdc7da1f04f5435bf26c04537f0965ecf6985fa58d3f35ea1ab0cbf37c5813149a9c0a3a9f5fb3f5dfe35a58c6e692c82dd0c699fd4e3fc7c452f115944b45ed4c33e8afd29f117cd3a5a2c994f946c1e3c2f272c585ea7e3c5969415da7dbda248e3c59c635763a9f6fac60b4343553df8dc0673b6a87ca761b1874d4522cbf7f1fc5fc4e3da4dd4e389e1161fd6052084d1f4d096d374458133f2f27db5643f866b3a04e7cae5789e357adad169a3da2c95d3e6a4b9c5ca3f4215ed7c5869f2f0619b53ec5f1e87f893d1a3dadf4e30a9f508d5b5f0a847e3b9585e593701aeaed45b5a87caf4f91cbc16596914e9e7141b4c121f6d63e2bcd677851cd0e49c7a350fa08fd85a4099)
    (br 226
    (pk 8 25 0x5e79c9b2d8bd0af72316401f123e38aa1b900dca3518a2a97092d8bc5824fc053ed2f5371c85814aec2cf4291bd5ee9e0eb7b5cafd9e8b46a972ba6af24da1f5da7d42d2a606fc4c918096c7e534b93d7e9f42b4c11791a8dc37a121cdb6ac52a6419a1ff1a73e98b43e0ff1ac69fa7fbcbf05e8702b3d17c6a02a44dc04372b2bc16131c79f635bcf11f8af3a5705b3a0a1df968529738dc5685f396e3d17c136f6ba2bc8d634524d5b9f0a6f25e4a4db1f5ebcfb33cb8e3d879c2fe291e57af23704c7ee8efa20b39051b7d4d87c6719cea0fa453ebb1791b3c7ebca1f2ba9c7)
    (pk 9 26 0x7738bd7991f877e3c678bfc8d3969e12472f5510ea671e1319f7d45f3f82f8673b99b635453e0bfc208e90e2fe264d7c915b7e8329278fd5e6b76e2b4bdc3c4e88782e52da8f38fec08eb92a4486be44b54d79521f3c456d290e528f84a786556b1f7801a9e9169f31dd885531a54f9cdb33b09cb21dac24fc2b69d32bdea1a918da71f740ca667d75d976874f8e947914a5ced3a63b7178c3ec87121aaf25e57c7057c435a7df17b826326f342019b6d58b69234b6d59b620d2f7945a051642ff011dda60856af0bda6e74895e87c2283354f896c1690b29d634cee352bd4212d29f3a2b4da6ac7c5937f4c1769308ace8495e729e391c8778e2c2505a49e1ed2f42f80984db09a7d9c9136d0fb0a8586d2578bccef73f326e26924b3c74778ed76fb8f19d0e04dcb0c09e3026fe3f1fe34a6a7))))
    (br 46
    (br 163
    (pk 7 27 0x3a1bebbf078c60c6f4629a789619e3bebb5ba764bf6bd56a922fe236c62bf170462a1a5782e81a2d488486ea65715f58eeb81c628cdf1d76473395fa65f8e8163188ee18c71d699bbf61bdd9c55efe5db195a0f2bdae8e12d33f0650d059e3b5cd19c2f03907048f77c407d30dd6c695ca14b605678595d063a077ab4db46b9b4ddf962599caf1f98a782668099)
    (br 207
    (pk 8 25 0x82677ecc57a3ad3093f08d9f9a1a7355eaf2bf6d78f5265b649b6a4a34352878a9cce41121794e6904e3fb7d6c48a12c7d5e4678dd2696f2093789fc751f699643125a69dadf6b3f8de143757934fee8e3e7d9e96af433f8ebb715ac55084914db2174a1b8c2ba6b191a9b4cbf3df4c3cb612525bcd3fb4c647c4a491b8b18d40e727037a91fcf31abc1285a2b61a694dc40e5e314d831c231a84b572f3423ba7dadfb1bc15d9074b4caf1b78d0d1f8897405ac9ae47bf1cf1b4dce2678e41e90a183ee2439cf098187306d33f3dc569e12d1c6a5384b4f368bda6ae06e5722b66b5799)
    (br 229
    (pk 8 26 0x30b9425353bd78ab8f078e79471eba6e3b81e4b697149bde093f38998501122258dd770b1dab742e578e7f16f5afd7a77b5af4af0a45c32a13738a6bc2cf82c996d39363af2146ffb20d3c934fc0b83916a315a1e41a998c120a146ed6859e3d4901369c63cda9ca3eb96fb4afc83c7e941ed85474dc68d0c55242fe29a6488337b7164d4164b20ad9c67c524faa661e933cfc5fc18e094d0c8766b945e2dde5d8e50e34f9047f6ab177bd46d418e2799188ca09b8c734b26aced61bbdd1674f9a934251d5cf73f912fdc4259e1ae341f5e5d11dce3ae3a329f1c469cd4659ed34284cd3892da78f0a7419a5b1fb8f29b3c7dd29c55e091918a72adb1eb20aed8c3eb5afc2e928e12f8f472d)
    (pk 8 23 0x2380bbd0656a1ad32923963c48fac16d56b7791cda8b72d39a31a135e94679352ed0845fc8e7ecf05bbc48c48e1653911fad9a619c2daf8c8b4a12259c53d9e6d8066476ea60189617a4e2af1c417d25ace2c88b4f9b82ccaecb6cf2ba688cce75ae6232574193c7e47f9576ef91238fd765f9d1b988c8679a57d7a491c37e25b2797b3c5d575792c3b716917ed3e0b6227959b8fd35fca703c375314d49713899e29c73cd71bc5fe712118eb4e338c7b8f26b79fc67579dc161ed236bbab1598f45f4d15f7e538ff1c28ad0ee3f8e32579deae4dfd87ea702cefbe464fbf916faf0794c1645b351c07d9e12851971f2d0c9bc1))))
    (br 176
    (pk 8 21 0x1fc4f72279adaa7fe2c3015fc131b9613e5a97e3c533905f169bdc96d258c7e634f369fed0c9646b16624d176f1cf26d294f7c6ff1471f92d4f1cdf85f34f264f314060853df5fa490093dad7e7edcb69c796df2c875eeaf33c99c45cbc0a8befee51c7ea107b54ae71cf27a3e02397aa6c05317f38e9862abd8fed351bf042fe2d3126d85367bd5c4247e9a33fdf583d1c33b123bf2fc0c10d382491d3ca6b137869cfc07dbe4f142a70412e49a66920d3a0db6a16b379c4c93cae7bcd07b1fdb0f9b504c731468278f85)
    (pk 9 23 0x7140a3145e73e3851aa841e50afe0782c7933a15cb7c34e57178fe7e4ba6c716bc169c88bf29b8bd0d177e5a2d69a47bcc33440bec7c7a3e1c51735c3c0e8f817d8f8f3bca4ad856b3e47ef569fda05c11267abce3e1a024292257a1f7b93c07ed35b3a840283338493cda858220bdc4a3f4b8599ced27901f37b9c243e1b78b9ab9d43aa07f986841345cfb4d42b23cf1e6d96c424f26f3b40549df3235c45befc57ec30c9a97e2c13179555ac5e42cf1155e8b94971ec22571108be141c7ab7882ea49f2729ac3165174b60b7b438f859a253339b625ca6bfe3e0817d496d1fcfb1d7f063b8b58b1595d0d0937ce4b6917ab4a1309b35c66d391e14d657631594e1f02d7908b5eba1a09b7d21f338e845beb56bda051ee1645dc63f3b1e15086dc3e67084ee6bd0aa2fe524a4a8459791c2fc67f230b4121f4f4d6b093f1b71f0482ed5b9c5687c3fcf6b4117b8936a10238b1fb91f9c5e4f578c282e3aa9a2a49c46b1cf7bd00f1c2e1aada34fb63e0b2f1bfc4e8a4e42f4c47e2cf02524e53ccb1))))))
    (br 101
    (pk 8 37 0x20817fe8dd0bb276a7f18d387ee5c5524ce820fcd5fc4b31b6eecd96b9aa629a6889755daa3fffc1bff73d34c85367feb2b4c41f12acda653f83d5a2b58ce45bf68f873c7abfc8dee3f43e97165491e8cc705a08e96c7e87ce542d6851b95c6448653c54041a79e75658c0b8ab8321dfa252f64a688d399f8f05bfec912c12d9cede4d6999710954c34e2b65c0667914a67350d77b24162e31b4c4a739ee212e29568e0f29e79291f471fce9ac69f198f8e3e3b5c17ce09a7cce3d3fbf542c9192daa1b5b883cde53413734d3c832b4033173e5c507a3e4f1e9bdfb7e8354d83093393cbf6fd0c78e71a528e3e90f4918f3e17bdeabf)
    (br 100
    (br 135
    (pk 0 0 0x0)
    (br 147
    (pk 7 34 0x10f788a1791cd17669a8452287c4b2ed099cf428fd9a0722a85790f820b42c34aaaab355486575fa6729a482f245585ca49d0dfef0790e4daf2117bb26091bfaa4cab428e82eae41a8602cae6bbe67526a12291a159e72da46b5dd82c6d466e7e8eaec5e0b9acadee57059b9f82c74ab4d77e12f21b8b2ac777f2171c1a3effbf6e547)
    (br 117
    (pk 8 27 0x38f3a2b0f6848ebd2e9763a9cc66e1be9459f700e5f349750a69067ad292c2953a308e5e376a99e21793f1d92098dd86a161670ab29dc72459679a52b4da3acf7fc5e25b0d4277c699d74ebc78ad293a9562a59e70ddebd062cb3c7de2714d8e54ba3f1e35164e75ea4542a7a5717ea91c7b34c86efe46e31617b3c56a4994a4ae73f788b98cbe3a69f8ca4ba28e38542bd4d2b95e6421e785e7e191e4459f2352449494f0673c0be9ae22b3ed47c8ef705debc87e3c07119b4e5741f05dee3fef2ca6b4a03f1368b27b198c9ecabb7232d4305985951f69549292e31a8329279b5ca2a3d0f)
    (pk 9 28 0x710cc7d8d766782d9f74220986a2c27bc17791bb4a0f82d5134bcace33e4d0733ccf9a37096fac903f286eda527fd56679afc48a574dc23a1789613ff5ea34a5040304a7947951bfbcd5720b5269396bed714b84de3f68deae51e8a0737c064d971bce82cf7c23aa4c7e354d1295c0a5e46a5c0317bbc0fcaad0bc822de585e0beeb9c4afd6f7dac3296b8d4fd35d34794f2ce5a58218b34359a979bd2d15a849ae789ee852baeea8ae739b56fef41237f5a5284bca522e22f3cfd0b0d4dc0327b699e3782c6e8d37a8424a1fdaef86ed5bc9cb499a534a8a3a4b46e6d3f2a5ff472ef90935b467f2af20193cae458b4162f08b9ab8a444b3963ba7d4a1a1681aa12bdce2b8be2dcf1bbb7ef3d3219ef7648adc267039b4aee454cdd810a0f7957ae8b4825584de12111fa7c0503c7a254fa1456c2cf36a5bc66948e985de0e67a7d15768c3f297f638347))))
    (pk 8 31 0x25a7133af2cf7a3a6e1e45922e7395fe87e25a9806679a9ad5cc8568d3455bfe7c8d3b1119faa6fe33f595a3a3733bfe21d9e3f6b19b2ac6e5257af2fea4cae312b3977432470a27d0a3553c61cb7f2b4e0c7af50c60dfa3e028e6126804751b1c4dbf488bd5c2fcf18e1a5f4ce3ac23f935d17a696dac07dcacbfa13788719fc99b6a625053cfbabf61b0c11fda641a44de6704d8547b5a89504aee8d24a4f5809cf9e465685602d6d28060999d42628a9a7e5218e994c1c36cfc56da844ad0fe0bfe7ba374ca5c853ba3f9f84453730af50c30a626d64895c8e59c5e1e595a6d311fb917a2e37dd00cbd572442e22fff214acca9c3fe9ae9bdebca4a68541ef))))
  have chunk_15 : ClosedState (140 - 7) 279 (0x50001102000100000400000000000000000000, 0x1404046005414044440000000000000000000000) :=
    (br 147
    (br 65
    (pk 9 26 0xff0de86ecdee55f8fae3daae4e5214cb0a2d22a907fcba4e3e3edf35ada38fe2e46f66f9cb5d1c96e9332347e161e5742482ee1d2e73af371651f5d7b7d0b0432e3ce50bc51cf103efea3aeb876c915e4dcb7dad5d7a1a85199b5b5543697150e14b91fa08496cb49b472667b7f128da7c3bb53b8b8daafda9234b1f6d02f50cbb7f30c94376f2ebe5d7e16df05991fe092d63e523ee50ff19bf4850aee3969ab7e05fbbfa5c8dec5ded44a8336ca50dfc25d525af30acdcbbbe59bc65caa8641806370b129b609edb7015a5ae258fdb5231911ab9aa6d162be18ec4c911dd815b5419065b714d5d8165cf7522148bc541b4a6f416faeddc5cea16d4afa4cf41b90497930f1a78a172eda5050e325878f38f52e290e7def0cd1f23fb2d72b8e8e38e167f4d2efbc46e47f0ff6b042b0b5373)
    (br 131
    (pk 7 21 0x1a5744b3cc973505c7d42988a8776d5e82f547ee85c9355c1ed4fde2a853108b54b69a29ee91d34d453abb4fb8cf979f1745ba1e72b18935caa2ef1dc172e36cfbfe2b42976870c7252057fc7d156c98b4859f942679ee5db2d29f12dabfa73b887e156d169f7b98949c7396937)
    (br 54
    (pk 8 26 0xc32f3ec6467b7e8142c4a42f794855b5355cc438bec2ec8db9ec6abffb47f8fa6d4551c2d2d3dbf41e52de5fbf40acf7fd7ac621fdd346a3fdfc358d1fcaab753e0bd715a15c3f1e0acfab8bb3bd48cc7373128fbb20f05cd92abf1bfeda1056e52e03e576d41722bed3f49577ad2841cd0c6a93db5a6f39d7ae774efdf18a3b4791b24a8736d4e14f426d8dc4a2792ac4b986d38958a140ae27963eae7498c65a8a4d8df80f82e451c7d0859ff65b538f529736b747960b956d)
    (pk 9 31 0x142159ad7ee85cb49b3499a78a72c52d97e59dadf3ce38e5dedf2854ed5d70cc8cfc5d9f7fc2a5ff4fad96894e4564bf14b6f37fd17c9a4b25f3dab74871e74997fc38f3a892f1adb6b8ee6be10acfc3f14fdec9a11ca85a4f6ef3bc597638c535f6519ae53a934d27d1b555dd5915d2239715d1c646a4da5de76f2e12f6422ff942467e4147778b3512f1ad92152eb98fdd594f90ebffd2398d8522d94bbed2b8062941bf6ba9f69ef05014fc8a7965d7b5dae62a337f17abf6b79daa353faecc32e15f130fb80f2b633b519ded925057b20a6be197e2b525fb1e90acc925b769fc663f7ba508a8ad3ee205efc8dd47be30568cf66de844b95ba351d63857499385aeda2fd88b26f6c94bbc58972b18828697e9ca52d0b6f8a9b3de167ed464bbbdecc643b24d4977f293bf39d2ebb5ffec18626f16d57dab9b8a8fbbce4457b08cadae753f9edfba13c9fe894467e0b5fb8a723f3f8970c137))))
    (br 119
    (br 129
    (pk 8 35 0x39f3d925d38cdb482ecf2a8a7d862851a2f7fdbed6bb2443035661040c5ac9034af05d6cda56b6aa4c8c6e10cf66f9dc220b681a57943669f6193605014ba937250ba83b7f64d814040d59b3da4234297c6239a6d472825b475ed28a99e06846e695ecdaacf7c5f52d6aa80692013b4a1376b80cdacbe6d5f2561b8578c2b6d10d14fd9a8c93a756b821a9f099e57e33088a68d5fcd70aa2b6ad232968d6391d84172da8474a7229dae28fa6f239da051db99a71a08177f678b)
    (br 131
    (pk 7 27 0x2e56028b5c996c4a9a20ba1403be82d95263db115baa24131f0fcb7a4da526d335fb1a8bb72ae15a13169f4369bcad6c887352e4e4d0eb1611b8d5fb04c56578e1b588260c7e5b164bb4afd8acf60b935cb4848063950e4c489c575d8e3fcf)
    (br 151
    (pk 8 24 0x13e09abba2d773bdd84da611f93f17ce8d555d768be07cb9aec75c3b64db92d26361ba2768272e75354acfe091d83e450c4c77301a5def6baaf709301f2372572ff5c13691cafc819d1201b765a64813573676a2b3f2e87448fc775cdae09f0e3969451ec1267e1d6fa7d8afdd44d97ec435c9617ee68bfb9bf8a184b89579d48dee549a2a6d3dbdda4593e255db483d2fa0fba2753d8fc3fe72284a2c911ba7dce130ffdd843ce073462bafe5cc7e751648ad93d9ceb91f2a173a70fc2e3d87f2d3cd1f42b6a2736b918cd18cb9fb1fbfae8e8df8c5b5aed946809594a181f0069430e4eae8ff0c13649180764fe851b76b732063f13891b5162d1364bb1b1187af731280f98e5a5d0ae5cfc62fe31da8e645175bfdc5d81892e6130bcf)
    (pk 9 26 0x36b1b7c976fb106a55c93459ec0d61416a8dcb986d9aae457f16e9422f18db74457cfbfb8ba85c931ee9cea259e63ab32283ea896dbe9a7ec07662cd0dd50b1fe84a9499ecfc10f7ce4748a1fd0b9cee4faea8410eeb78fa3ccabb44db8a3b4577cfe6f9fae6629924dacc5be9dae1dba4fae6a88ad09d1c318a396e707cea357ce2cc7225cdae771c8e6e68c7b2344fcbf3a9ed2f2f9b9581bc13e43aa17b37c065b118867ee28e5abae63f265631976ca0c4aa4bdda52d051d117ffbb9e79fbb327cd4286068abdc637ed677e7f9a69524560a63e51f9426e39827b0223f3423648ef9ee704d2214350b871b814eb2fa930b7bb54ad39035849c911bc02e4ceb3c2d8acad033e22d26378ff241715d9fb22295c2c7ecf20f67a3f045d53b8a5b47d7e7b678eb6518f68207b98305b657e4e13a0e911cd12a1496918c94fab8ed0a5c025656b08fc5093cbe1195b4a02f73709c4315bddca5ba4c37637b4d623d89d7ea4d0a6237014afc7eb8e761a12bc828ce7cf241b320e19077d394dc822d0ad91bf4985ec4a1320d04173db4afca89))))
    (br 161
    (br 157
    (pk 7 21 0x5cc3eecb94f60afd8967f0ffae6ac37ffbcde323aba19a125d880d7796f08f6d929389f4e24ed282fee1aab89737f78ea718e8d85ff291d315d2e9938d095c865ccfb56c62b7d3f9b28c9b0895d2262973f3f46d9efbcde62ba8695826d149c4323a9691431a7f25045ec8f7427d54ef4398e981e82e5bf)
    (br 113
    (pk 6 14 0x194d3bf944aae2b7e84953f5ced7374104a69386ada26deec4152b1fa544df8916f4d460dc74bd86a695dcc9b8c977f)
    (br 69
    (pk 8 24 0x11f53a5fbc4a0f74429ef8d25c9c0f577290e39dfbdfa437f15aa25088fca609ef0a4bc89c3a16e67b84b1d73696212ae6d36d11f551aa1a6243bddfaef3fae6a86544bf38496d7337ec9843fd6c566d00d7307a0eb9733f4adf88d4bb4a62ae65b13989b5ca1de559726f7318e4a3f0b2541e3159b0ba2baa88b62c9b91bee3fd58555c8f7e828c971661e8f8a74dcad6b4afb487ef34ae57e8d4fe463f8285310cb6ae6215fb2e01ae6542a2be95cf658cb32f6933691aeb195856fe69c526bf60a141e970c5b992fad2b4b99298646d7c2d269ec8d9527e87b491f825cf4a41fb409f271a2b65c21eb7bc018db04a5a6b9a2f1)
    (pk 8 23 0x2914997114e4313b7a45852d5e827ef9707989aa12da7161437efb8bf4ac7f04971398c723ed29886bdec60f139b5ad71d3215a5c4a4fefd1394e20a9c43ef2504fde7d0a7bc9a6d128ac9a4e96a141ed5617295c7f04f68ce28d291f7647f087de53b547ee50531d8450db29747c9b34bc4fdf792e82d9d9b23c89f2a895104e69de7fab7edcc7b08a9134cccb89425499c7e92aab65e71deed297b84975ecd1f95c50d732deadfaef3f9505609fade576926dc51f4fe272363474d0acb91d8dfb73bf))))
    (br 189
    (pk 9 33 0xef16c086410c8d074785941a2806fd88b760fef2e886a4fde53114a85fac2bb397b0c2ae7557b19b36121ab9295eaee846e05bc03e1264a20cc94b0a85922523636d698277799598dcda46756496f88d2641e7ebcb5d8d57a460b9766ba738a0182e314af9e3da91fa21a84596f0c9edc8d70c729ae291af5d457013f062e7fda1936b3588db9b424f7c6084532e219c900f28c56ac8ec4b6318b58c6f00c4b4ce99e71027982ed3236391db43eecb4a77cd637f3887502bf9b609813d7739be38afb36d48b70d06215de258eae04c487e3bf4d760566523a8315c04efd71342015bd427fba018d38fc2bd6f9be847cb58a61439d47374576170fc5c578bea895e3151c3c83cdbee95ec3b33082e579dcef5b02ed33f17536c2756988babaf4e75d70fc5c77f3bfebd034eab15515d70f865d0257a38c5cf39d75513b5df341e51cd50a39017eb873f74213209fbcf5267b6f87959aa2855ebf4af6a8d4eae2a3f13209713a833420474fb5bb30e3419fd8a9c9a120f3787316a7c6e7fc6c94182e82a1bf048df7e022bc73f807895)
    (br 203
    (br 178
    (pk 7 21 0x8ec30f25245cea20b5b36e91ecc8e1e3ec4a2b9f973051515c1fdea19f738797fcb6fd9174d2908afc9a4bc700f78b25225babd6989b1fba38cbd3a50bae79defe77991b859233aa3b18ef1)
    (pk 9 31 0x46e6e6569baa64a6bf934c8e4f35ff14778927048ad7eb9fe8a1e9f3c70e9f5e96dfb3a8db57a47b8a74ed61b187a1fed49cd472bdff02b18759e49ab6117fd7ad9b045c99369326b8bfb299f4bfdaa75ba6373d8a2bd7afd77a47aa276b0cee32474777eb875dbf7ce64e7ae62abd59b19d6844d474dab8aea1c23b42b117d37aa270a899f1dcbae2f79740a5257098e15a6a3b8a6dcbfceac28dbccf5cc944698b7b0b876cd96c016fef5ce8477890f30a95eb55b53aa9323e7471bcac0ac657599fc7f9a7e33c96d53a81585b367994e0f2d91f3afc06895904a9cf730fc6456752df795c5b9f00bbd17a13fa158c4735fb47e884e1d9a8e39cea8473cf6b8ef311d7ec0a8fce560eb7d984f8d2ff1066ba88e758d6784b9ab8246f2dae73e8c2b7f0acff0b223ab22769091904812d91411ef0cb09fa76bbf3d86509594992caf715bc077cf6fe73fcd387c68547e204d9d1fb870b5316adfbc20916575e1b705d36edd7edefdd094349f39ce15c102b0d49a3f130c29d427c67f37))
    (pk 7 23 0x3fea13b41374e2fe4d95cff90cda56c2e8948fb1518a4ebd7ac5c11371e5f78a1628d7edfaba9f1bbbc552e641936dc5275ee884a9c4a374b85c122b7b04878573ffff94fdd2508289a64dae24e15cc9a86129dfa02e1dff02af756851a757146a09accfe57bf))))))
  have chunk_16 : ClosedState (140 - 7) 279 (0x50001100000100000400000000000000000000, 0x1404046007414044440000000000000000000000) :=
    (br 109
    (br 119
    (br 135
    (pk 4 10 0x150cf68f915ee5bd6919a6e65cd74eb7e6d)
    (br 131
    (pk 7 22 0x3136d4549b9e79e6f71f4de1a84cad1baccc9472295a25d335794d5c26138b34c5ef499a6f62b8af9e18bacdeb990c21988ded6f6b30340474da01a5c3b49d086fef832d83f729b5aa06947e4bdd89bc355f5492d8c63bbc4a23b978a8fc10dac74ce52e7ad2102e21569def62c168e15c0bde8fc169ae6213db9)
    (br 151
    (pk 9 24 0x30b1b0c757f02eae618b5ac1a73fcf2e610c2672029fb3cd7c55dbc997d826b2528f12908773a64d24778fdbdae5f5730ff18ee935810576f63018add3123190c17397b00858245e06859d43fef6b5434a4dd8093f8c177304966c7995f0b7985b46f7b0b2125c7806e6cf77e999ea4a8f25d930b2575e0f2b4f634e6f327bd9e3a763ac635cfbf48ad823278f41e89c5699a10b6e65cc2d8dceb5a57677bd83c6fa491504847790ce4ea398fa2118b784c68de3ab102412bb6df97639b905e0634e3f9879e72430d39cba82fac5c9d1cd4315da59f2d358b1bd556d42337d276a45ac4b04c2cc369570ebcc48c46213188961acdaea3ced3e897c8c7e21e9d938f397169274416c5b448b8f04c8a3eb0cc71a6d5b73cc2d89b575e031286f12c610ea1b5d49021190ce4da34ea8616a487e09ec8950406e60905848de09660d15c26c915dfc821e5dcf15eece3f5d8db2018fa25ef149b9a7cda75543095d9ca361a01d397)
    (pk 8 34 0x4105845d495d78f6b1a3d26e313ea443c68cbed9b4766489751b93a8de592cd05e651e6f162acb29ce27f96eb6e250d69cb826688cca578ee9a099f89446c14ba3e6a00ee6c2211ae50ddd5678ee4fabcc33735718264417de0fa62f5675b5dee9107a34b61682415da1a8d0dd8cb9a4840315c1a454616e5cd464a31d3a9cd9992ba43086cb8b2359bbe68ef41cf04d2f924b549786b875995a219c8dee6094d59e1bf0cf17dd599074a35e51d34e31fec23f4be01995733aa6a920422fdec66b12f614250b575a307b3c1325d6cea022151e8f9e86ca571ec58904eb8940d1188c49f88eccb99a826680686b4d8764354d616d048b6e2588ddad492fdcb188cfc4218a2d3cd42dacb91794da2be135b76d20936fded9129ee93))))
    (br 161
    (br 111
    (pk 8 21 0x691432cfbcdb803d697b088dc817d920fe88c6afd24595b28fb87d641f263552ca08de6d2090dfad3d1293bdce83e4c0bb0eb5ae38fe970b3ad6aa716d5092b547e3fd6e9de4c736aad6ba2a15e9cb32497d7fa251adfde26dc2cdb8b1050d48c5ceda6436789aa842d9ab5d18c3dfced5450f7dd1fbc7eb4da35bfa8ad25262287f5adad3cb10989cfca6d29323f98a383da5b25b77b55516b4da13cf1ac3af6aa6f0e6ca1fb1cdaba65e3c73acfda104c6fad0b36b671b333c59e9cc4d69135e78b2635111baec272d6398b29100d7a62c9826b77ea91daaaf7e3935dfa389773d16bbc9877f44de6ddfa39c69b42498894265fb8f31d6b547e2bff8f59826e1cc9c7e9cd)
    (br 123
    (br 125
    (pk 7 21 0x1af8886d6a5b0a1f1e328cb2e7eb69e09af3d07d1f06f1d18ae656d9ee1e2111ba77b08f8a34251f6f2391a359fca2db5ccf6bc7e7098f7274f04062b5a6686a57692fa6f5d36cbb34736315cde657ecba35662145)
    (br 66
    (pk 8 21 0x34986bb1dd12cf892faa9ef4220d0a39c4bc7eff84374a1c9324b95ccb0650aea5c62e797bde0a5e686fb59b25f3c3f2bbfe28615c86973158c9a6f678931cc4bed41369917678eeea439554f69425935325ee9783e10d5fe1f4e68547824e5378712b4884a4db6aa8f8eaca364bdaaffae8fc240d634d3f5d48ba7ce36b3585ca1c5d5aeb3cede2f1daa3f129b652d34641b4817e4a0db5fde3c79cd05ccf2cb5523001b981c136b1d3c89a2571368a254b47357fa3f05b241cf33e0c4252f2ccf04d662292fb28978ae9666ed54ea1276f3409abeb03fc9822547c7d10b64db35b28e6796521be17f)
    (pk 9 28 0x71e28151d2d41709316550d49b6a8683dfa01b95a4ae2116dc79f51f29698c9e70bccb549b59b9534d6166c4307c19a271fa673a28669347cae6535daaf13251c1769b5cf34d20f1078e40f8207cd4b57d10de3c1e572db4cfed74d2c914e3a4d4599bb551f3b542e754575ae9aa3d06d686b4c7d463da3929c7915051c17fd971c5e3ce212d5161b540d61f564b6d63e87d3bb49c7f0e09cbe79c7b89fa643334e58fa8f83c426538f0de5f49a448e8f1ebad232126aa13ce64eb4178e4d1521e775b671394705c72376d47f8850d7eb5a3e433f4061366de396972b4dc52846a2f2794b555442e57eb6a8bfdc7c14388ae523949d4aee4e71ecc94a5a2f6d4ad050e3b891f4b792f75e17d431e59a65c97e2e547d944517b4886796d35d78e57d438f66f3e99e3f5b2a18ad721710d97291fa3e255d79bc721704d423e9642b5c948948e8a4d3f1c85c07b2693485d34fed6aff41e3)))
    (pk 9 30 0x29348a6d20c0317b12fa3e9bc4ba2d2664d3c24d1aab9957e5b10b56da6f2673c69bc8a3a32cb46b047d5995a72454b40d17f12910d7cb524f7c20f309649732bd077bf76e5b12c0d3cc1326c0abd164a41e2182e33342695fa225dfbf44232e9c1e52314bba73ab596cde4301c70e5042860baf443198e837b16d35182878c3f5140317b6a3ecba6bdc42525b3f0d33d9947cf2daea3dad4176b69e737a68fa8237a6b541e8fb3d86fc9bbda5b21cd3292acbc9a3af3cb1f41702a3e25f4f3c1ed65b3790d8c8f941979da6575e9362f20c8bfe6be18e3f5267b5089074e534ef71f4c8e53750bfef7c2745e68f9141e018bc91836b1cb79a6ad0038fc497d5632d83f32d6cf57230aab068690edf5d63726f64b5a8fcfed704d1f9ad2120bec88d21a5cf65b6352646d6d969094725)))
    (br 111
    (pk 8 26 0xef71e7585a551e252910cda02c30e9795cfe6104c726e79645d516bacdab7f0311e06f317e9f81808fdceb35d0e63eb4dff8219917de85f425fd4311dbf1825972347691cc59015eb0826839e4346b233712fae3aa2de7fe08948e7f0237d98773c4d85ede6d393220e1a1e26795f4ce1d6641bf1fffe3f5d50b3c3c5e864a4f0f10d6381fdee538a32f392915efc8220f4ef26727f41f51e5fffd168e4ec76988cbce264e24a779f9c43ca57b030185303f5)
    (br 175
    (pk 8 32 0x69867e99d415982ea3c423e8266467813171bacc3b1dac063f20d0aec4d32de37e938de82bc0e9bf91c055c8cb6011be30fc3ccf2523b288ea1e3d040332d70c5e2e796c8d18a4a12d6d5ee219941cf6bb5e491f87086876a83dad4ad3b733e383dced9d26ba8788cf8e7bd334cdfff1a4d4a132753f3cce1d42d335a84cbfe131fabb2e43eb46e3f7883c7e23571ba86cc11797d38fbce228413715a7de41018fc3fe50125d5cb6bd0074d760bb5826019d323da298737084be9598269a9f34bcb11bd0f8a4fa69e5eb44aa3ca1656bf78fa4510b4c04747ec262244b9930acf884b4b68f66d694123f5)
    (br 117
    (pk 3 3 0x5d95ddef5)
    (br 135
    (pk 4 7 0x105c91b0826323f1d)
    (br 125
    (pk 8 22 0xbae271e824d34f7931e3e96d19340ba272e1d49bf426c67d344b2bcf370e6b23bae71a8c93748f5a6cd8278cba743512ce73bb5cffc79de7f6b541e9e386f0991fbcdc1bc163a85ae36dce130c37b1e9c3c12d2e20f63311beac0c9f23b31df356677890c4b6a4d3d1e4526cf7c51195c86744ff0932798297d349afd3104ccbad3595f08e875efc71c744afdebaf04e92791d311f46f6523f4e1266d6b58d343af319ff9ae204125043c77e1d5f7)
    (pk 8 31 0x7fd7a053d809993aaf48dc4e21971ef823759856c122b8a46068ff08de83230b8def61fe0b13ff4994897dc7d38cb9943f4c9acdba3f3fc11b757489a56c97bb1f44a3790af4a4cb9e621426b9ee3f886693067f4ca4784bd377fd670308b058646fb9d4823997d2653da8f4b475524bbcb20f12e993cc4affc70596110b8af542913a9151f00d766264f67421e30d223b320fc76af7c0cf6a3c7e623a25120fa2bb4cb9bc9a7367de62523a1e25c673c757a1fe30fd1b5a977c49baa56a8f47c8e779971019ec0b2660dbeda9be80dae7f04cae796d25b236347e51188b9ee2213db942e693e8a5941c9d3d8d4b67f328268ebd6f631f5e64b48a69831fa8474a5ca244bb236e32e3d663aba1257236d01))))))))
    (br 103
    (br 119
    (pk 9 30 0x1b2c3370167a992498643728d3afc7bd33876b2f3bd5f4a44f347c1361075c6e72b9b522a64ba37931fd565ad43f018fef6298169826c2c4221ab59ada6c50ad934e18947e839a1fc467e45793625674eefb32fca88cf663c318c7c55220261b6b0a684566d3723ac12931ba8504e4c69cf635233b405d1714a6cf3f8978811a8bdda5ce31c27eda426e53d9851f1ab91bacc8f94e0ccf6c9f91f2b2b8a9908d3a7bd3189ce36b5b51151a092ed323d212d1b9e686d24dac7a7b234e63232ebda090c03e1fed48dd47bd6526678eb498aeb23e8d2d03422f733d8bb4c75798b397c36c9b58f885413323aab9d11ca2b3c8dadb5152b319ee7fd62b2b83c7b1263acf69a920431466d25e92715ec1bd25bcd335ac74f8c861d65c5d97cf4d3f8eb5c28da71615ac17e888e084369c688c8d21b59a702647d1a14c58679b1acf8dfc7)
    (pk 9 40 0x6432d22191a6a920f2f368c2771ae95cc37e544aca4bf093044a531f8a705a973cf71432e47e2a65d679b49da33e846ab33118ac9128bdff5399691532ae8efb9ee0333d5c53f28cfe3040e78a9ccae601984fcc2aebab3218a72b0acdc29353e1c614f85fc71727f6d1fb7300c6a96cb9ec67dcd18feb986e5679df98cde822f9a10e248786a38a6a377444a34e6db5ae76cb1a5cab237bcb2be936e3ba4437b988ab9a9c4b4de143512d73a4cd67f82c2390af59776a454d6106f7369396b71857d123e4a528ce7526e9c53a5e3e3736d2fb245e679b637f71da8cea231d69347d0a5657610438df9d89b67f7bb0949d7186ec314e6bb21ff5bd9f97a42989acc5054ed26d6ca5f72373d95cc8a71ccbb89bdf6886d229d2e9f1782e6f5cd35c7c9994343a115378498bdf68963714e5665adfd5383105fa522b1d07c0c4a2f7935e9cb3ca6d31c3ab13dc2f31c33d92e2bd4e8a22f0e9ae26d6e71cc342251751d42ff95d882efd64a35d1328dc54577e29dfad6a6d1b994033aa0d42e42fd3a669fa9c4b317b8aa180fafe3bd5a408231f8463a86067b886567285179074808cb594839e9533a9edc5ef))
    (br 97
    (br 119
    (br 166
    (pk 8 23 0x1aaba63beef428fa45691d1b95eb617e31f8a13cc495f84dffd87702bf6d28b35707c4539300c25847e257785c7143ee355d3dd6cc90a326272f262f7ec4a3f47d663474615a96b907b18274b4c550a6239453652d1ac718c11abacd6563a0523630a1994569ccbad4b51c044bbf03af20ff1723f93092285c12c17a16d2bcc22b21a7b4737da2fa04f35553e417412155e2beebc79ec9b66fc4434e216a72bcdb7217d4753b11c9f435c69f2db4a69d938b29426a9c5c9ae395829d7dd53a6ae36948efcef2185e098ea7c171c728cb677f1120e5d09ed3cd3e6d9be48722a35d500c6d9b987c43729c050d5682f1ab88efbfe582f47e2fac72823afda0fa0c2d85aca146e26d6cef89647233f6f)
    (br 96
    (pk 8 21 0x543319e6a76b8e5b37f18fcaaa2c4b15b090c8ee54c69719b950c8d1228dd2da3cba33062a1cf1d4e47a663650ce9021fba9b18e8ab4ce48c29d4db6fe35c7e21d6382e7f391515b096da5526d2e24b5c4cb69b3639d56171549a0b3c53d71cd098f7c8efe47d65b04ccf21a7201a85c56153412b455a647c62cc68c96a3e931a5bc6fc618926b53b8f7130e319166c7d1878ba93412bc8dbeb969471223f5)
    (br 56
    (pk 9 34 0x39812bd948d05fb0a1e908c4b7b550af69e9f264f2093d695a01bed0099ed36b23baedc0304cba6efb58c5595308f7a1a04eb856f94e2a6904dc99e25df8a6da09e2f50866d5f8095824d37ef529d147173cbea1a2b00dad1bbf6f431d0a1b7c25b93bfc984a0d04d73909539aff68aaa12437a1b5a01b7c74e50d6f1534e98e5b45855512de4524915929c03435c5a7b20dc03ef3905951f4de798265787efe41a101716369e134cd71a87f753e5f84cbf7f3181230fc49b5c947e91a6fc2592de6b533594e218944b6c95a6b45167ec56256f94f3c35bad168beb684b98503f2cd9b88612458229958e61717edce098bcaf1a821e7b0b89054e5bef0fd4c45cefa161d68530955409b8243af4738984a6ca6f3a010932b0436bef0faa71d369dfa62c5429e85a4c2246a3f4715a03acde64a9b902d430d6c850c9e5ad1584bed6b16c0b5529f7c5438ed621a299)
    (pk 8 29 0xaf722b509cb6b5a6252b40806c90b41857ed3682e19457a82c73aa568bd5fe31507cb67ef551656023ce395e1cb54af182d8cf78fa486b54963f62c64fa15a305eb1a8159e6e5de2a2182ed31c667c1f4ce78317026d793e75e9685824b294ea16fb3c8ac012295997aa1a018a804fae5804a76b1cef9b549bf6cf2bf0c72ff745f45429264a6c67f4736bd5bc548ad3d54033294fb200986de2e8161799141715279d54a77a99443821b94c245f4c804c5918ad06257da57f1425c45ec610dfc4b1bae9873e2d875e29df6b2422bac77fde1fb2317de0984a7cb6e229e380c1b714329c641710cac13d686e325ae83de9f69093bd9ea604cc90cbeb28e5fa8be8c62c64adb4e5166da5d9364a6e2bf7a9c9585))))
    (pk 9 32 0x339f2e2c2ccaedd840a09e4bfecf3275cef3f1d2f599de5645429aac4637a25c5952cd9f8cda1531b2df9fc67dd0ebad8ba2768dc9b41f22af4d6ef2f188bdfdfa32e9136d6a16c85e335cbf37850df0a98822502b5c137da455e97994a1cf617fccf3f1d04458c424adca33fbc64a87bc17539914cc50a7f6d0cec99e3abd2b50ac6120bbbc4a45fd05952eb1a2d77b95a500c3bffd677fee33d95eee5291586b45f78acefcf2bc178ec22a53b4a77d9894c453871f2e2fef5eaebced42d2b455fa45165786e174b4e471e2abd05d9e579c784d8549978e053dd5f42392fb5fa21a39a52ff7039e55f54ed68a894ca377da21b159991a5160302e39a594c4af61696ff4cb6114ad84c48ea7e21f5663f2b4977b84757a2f125e84bcca019c566e42f67e3021bec62b72b4dfaefcf428e82706b333c48ef299e6fb57a2ad383089c8267f09d56c8096dfb71473499ec505ae120997afeff9df66779aaa9b184225bc54057c78f73826d55d8e3741b4a627ef1b499e33de228905f4c7f188ce9b69783c0f29dfcf8852984bfe3f15b0acc83cb064520b11f4532a6d3be39df7e72e25b46f5))
    (br 119
    (pk 9 23 0x190cb69de5266f7bb4daa990cb6e78df84b9fec17087b9c71f45cc2c286a4d06f73a91b7ddfa65403f1a0d6f72b8ef28ac19959858905d123a75d58ddbe7f70ec657e9a84de8b5ad49023f6a4f3caf1aa2d5cdad8cfe2f05c72e9d259441dcd42df3f91f187906369c6795be8fa1a77c69caad07bf68e658502d9eca4bc1b4c741ea11a8efda99e2c568e78d1d55a60b2a1b9db9942042b497e3e07c723810ae684411cf318a8bb9bdc6a07c2855a34e8f731a942818fa9f15c7ceaf76d0545ef82ffda9275598dc356d0af5457950bd6ccf3a9a73890ddbf842a8b63854add6643299eda8369874a84992396f1238de8e1f9a71f550d5645e325352445e3c2c1723d9b7a3437da8b39f726a171121f63e04d251f1fbdcfecf179086f05da56b5508844a1c1a1cbb8b1b5aaa221bed46887bdee128fc282cda0e5c65ad4fe2142a3e53e51c7b8c71f94c97ef119ffae10a138f8491abdc25ca9242c9184971e0121c4350858074b9e372bd928323a342e7f7147f4c778fda542b1826d7cf091a715afeb31bb894d946511e06136d7ae9)
    (br 135
    (pk 1 0 0x19)
    (br 117
    (pk 8 26 0x201473246a49b454ca23878fd8302996fb181efe5732986048f99266844199450c9f9862465ef2f1b5d4065a5cf472f71e3f49ca63b9859b6fafd4710949b48a6946b9b8e7a6950ca707b08ac2bb9b7ca4da7ea5adfe21720ca8b0c8ef291fb94274b9634be8d574ae9a72e79fbc7b4a4db5515b1c876f99194ac33c48e542acf3f78dcc586408da732b69730f1430bce72b1a8773c13093df18cae3a48eae7f77abc7bc18cadfcf5982cada573369fc971b725736fc74f8171e6842fd32914daf260185cb9e31aea16315aca2c8c7789deaf388107b9)
    (br 77
    (pk 6 23 0xa91a9a9229e787e2a722d53e0dc5c723c5f14f4a41b68da24d74ae29bf749fee614e0c562b352d21515ee521202e5)
    (pk 9 28 0x3f653378cb5f78e5af9e164bc92453796bd1d6305b182f3fed54314204f26431659e53894254610cde325380b923e25524561425c21791c0ea84affb540a9f0880804ebcc543478fe9e226c69d50d8dac64a67e1bf48cab5ca3905eba917ff5f3c72a8601a0b5dba2d0295c72d23a052bd2477978958d7424b54db088ee799eadb9af497719a5210c96b1856adef5e95d9e4517826d2de525e63cb388b05cb5748a5705dca9a54462f3f192c65661e225f705e0295c0316451faa1f7b3ccfd22439d352235163cfddc9031dc6ec2b31de59b4b4ada12e82e84f781b7cfc6a7b95abaf32493df246fb9a68f29732515ba426f2a84f2c06751d15badaa5764af5a4cf86bf47e2b617bb89786a0be50bdbce4a9914e1cb3c4979317f790d2539c34f0a232112abfc4784e742a1c5e5096534ff73216a18e549cb11f3f9d392a214fc6e4299179492a9712973c243fe8e50a3717867bc54a48c2fed53830a706e4fd9911e104cae719a018bc4a29e314f3ce5dcc7d329a63bc98aa5adf3f9c408055af729096d))))))))
  have chunk_17 : ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x41404044007414044440400000000040000000000) :=
    (br 115
    (br 18
    (pk 9 34 0x2e73e4f71155779cc9fd905dace5bf1ac65ed57d0562b55663dad27ecc5dc70bed9976399ad94563aa2af9c79fdd17c33ca474be6259a475c7c17a41f6357656a714ca213d9b5cb2d51eb357ce1dbe45d17c7db0d67aad6a07afa23a5f8d72eb9365345fe1c4b0f2b32fa0f3dfda33efa1cdbe213fcc5c8d7726736cb672d737688b822b327b54742c7fb7cbef0ec338aedd5445cc56667d69663f11aa72b298599fbcaf86bf127ae63368fb7d8d694bece6e2be539a2b5ecf88be6daa272cff618cf61b9f5f0e25bbda53eb980b97d3fecc6fb214e6dd7ce58dcc5fcee6ac833cf853ce46670f29f41695cdde7f3bc7f659a7707765b36d635be2a29693e9078a29396259b7dad868733e1d6fa3af5a4d5cf5982d6cee678f08e65be77598dc1efc6cced3de6a388babe3f39845c73d7cf2ce7ce1d9cee279b8495ff9eb12f9dc6eb329cd5e514f78c55f1bbbc5382ebfb3f70fc6ea676958a7c61b811af98b7ceefe570deec3e1ddc7b49b6e55da1c3bc9ee5b6a21416fc6b0d98f5555d7abe0b9cb5a148a53d1f0b715f843771a7b07b7c8d8277434fb4df278b0fa5e82f994f66599521ff413f7db529c55735db3329cb71449)
    (br 194
    (pk 9 25 0x21cb98673b90e3761b9d222f8e08ec887122b3a11e34224f31393a2b3fa0b31ed6867159fc878e3ec3c9173b823ad183292e3ab877afb181bfb844e5ab2b0add9ef4b4aed231857c77d5f0895c8ca4d6ef8d696f5e9ef7e6ac8ff17ed65b1791b185ab94225fabef9ab23fcbf8d331afdc5e46093ab095ec7094dbfcce2f9fe846563dcac22bd6ac4be21f7e7c783199af5fb451215df9483cd96f696a9efac43fccf9f1e570afc7fe8bf43b8ae3c1e52fd8e76cc123435ef11988523b28e7b64a5a9e87c4e2cb523169b28f032fa4b589afe6973e666d1a25afcce521b78d05d9282d6c6dfdf48d7686edf39dd3dd054948bb71cc24b8f61b31e3368ed72b88771269d331bc4bf4cf21cbc9e1d096ad04b61117b4b54e224d2d2ba6b59aef4578f660ef1ace64af)
    (br 167
    (pk 0 0 0x0)
    (br 158
    (pk 8 33 0xe86dbf71c98a5b37c57643f115b7d02919bc3962ce9b60ba0b4ae6527b46f721f2d897ee215a3c6989dcdc3107cb62d7729ed1fbbd2e6f628466eb9aeb54c43b92e1f7ec38c69ba1f1f836e34dc3caec7ed71c5e8befdaeb5f31e388ee43b6ad25ed6b35647337d542b0bc61dccdb3c6ffba5f393691990efdac53905d0598f2fcee8be1dd8977550dc7b505735d3187c66d4c4d8fe6877a883f8d1fe9ae21112c66daebb5f0f71e635aaafc0a76aa272c2dc3a9caf)
    (br 190
    (pk 4 6 0x1c793c36f7edee2fda5ccee8defdb3)
    (br 202
    (br 166
    (pk 8 23 0xf7324d9caf475a43726ef9cabebd0dce8ff41bf037f71b45ef8a73a1dd6af4d7af9aa8c173417b257cff05c7f89bff31aea72ff8f1d6ad1f692337c5949abe7f9bff33787243309ba2d7ecca3256a1bc8b49c7670c6fca757305d7e2b8517da4ad5228243815347e4657fe67ce3f2d1c458947e9a836c92d6fc8da52281f7eb35cc921fdc8d29f89ee0b5b6f1efac743d721c98f0f287ca76adcb0def47e196fce97e6be27f92f033568c375237e98e37c547d987ae2d7a463f4708abe478191a562792e2d1da44b07a0674167dfd)
    (br 174
    (pk 6 11 0x3873733df30dcac22333f0fdf3c93dd9c3f19cd0752d05e35a59fee0dd59b32fa2f8e7486faa986f4cf3f48eb1599)
    (br 161
    (br 34
    (pk 7 18 0xede3e37d6d98d610dfce45ca7df19dfbbea444b37db67ccff3ddaefd22ee294eed23588ed3798be6e8ac56b5516ac7fb8722e2a3fd515a6252975cda456388cd9d71faa23ffbcd77bb7cf6d691fc92d26aca8de876c923faa89be9a97efc3)
    (pk 9 31 0x19370fbd76cb494dac63aabf48b8ad1beade2521dbaea633a44d738d14bb957336990c99b35fbcf737cc988cdbbca639ce7fe10c75f54e3dac66bd7b806911fe97df34d47cf72ab6327dd9e4b12e6e4199b7d5cd7a112d8cbc47f9ceed3554e438b611fd489aae79a73eaa396be49af9e1fbae6267c26ba9d1f21c8dd976ed2f9eb349b70af94364b3dfa5243c73a1bd4422f9b683ceed21d2f8c9e7f7015ac6667a45ca97ce86e56d5593066b87b499fde199af9b54fc8d0a5dae2efd73bcedc921b26ece7b36ee2e66dad1aecec4fd8dced1da431f422d921c732fadf19f568be6f5ed06ec5b297fdc5437a886faa8ed6b51737d17daae8aa26d9fe1ccfb463386dfba47c696d73d74bb4b952fbe7da719b45f2f58959b1fe02fd8a58bce1b952fe6bf69135f871bfafaa5ee490ce6ecf297fa2f8ff4d73817ced36e6cd8a5cd0e1beaa1bbdff52246f0e566c37c921f2ca9d5443719ccf8d7cdc86754cf7ba6fe9f8f7d74defc3))
    (pk 8 22 0x6911852d662579eef4d35c3c31e7f7087f33f2fda46e7b7152522331c8e4776fcef999c6ee22363fb9be8739d037b8acc8cf3248c710edb6a845ad1bbe66733e5ae591c6de78794891764b64b988a33a715f8ac0a5f9993d9e53088fc38b9714de648d7e53088fc37e7474d3a33fe83eb5ebb9c74dee4f53147f994d2db3c37b92b39d894c8d7e6b9940303ccc0a1112c177a8a8fca67af3a1e5348e3fb8d5713b4a4c90e05338563a69ab05d7b7ecf419187437e25b648a8cd8ff4d15bd40a46e735e3b3f58df3923478896e1d92053df9c8d7e537a89311fdc445a856a945a0f6fadf1599c9b231cc190ed69b52d1b86f7fca07f7e1))))
    (br 64
    (pk 6 18 0x11a658ece2aa5f4177151f157792c24aa2d54e58d98f6f8ad05c6bbd5f4105c5573545ad394bed227994e719ed)
    (br 26
    (pk 6 19 0xc6afb8aebd0d52482d71a3373862dbeb5b233612dbe28fbbd8dfb5ed994c8c2d7e12eeb9dc3b79ab2d2617686f893662aa8d5ed)
    (br 250
    (pk 6 14 0x41fb330f3bf6b3d741f73ef8fb411af8fd59b6716e9c792cfd4bece0c9676d9178d6add11f68d5f)
    (br 10
    (pk 9 36 0x2db894c5ee8a45ce821262ceff5abefd5cc4b6cced32473f087c2ce21ee843dd5997f1dcf8ca4a3e7b5d235da06831abb3bf411fae65b2edda2cefe34824b7e93cc32f2fd4c2f322932fed419dfd9292b03d1a59b9411638b5fbafd73092daf70c7e4f2376e2f299c7ebb6efd263c2d9e47d9da3b496df443b386dfdb7476f38126cc32b3df73a2e6361e1cb3d9b8d13d79666fc129897eee7745c3ae99ced38f438a6e31692ffad5986b35f858f7f697b8dfb0659b0e8564da3af44bb36acd704b87dab631d36ece5f338fcc6a6093b9949413294acc59effa1b75db64e1f7dfbee3f36991ad6dd1a82c6fd76ecd9c57e165d22e872ce0b8738fd5887d76b4e7ee34ed7eba2677387ed24a52e6f5dfdaf286e58e5ec9c51a3296f7cce0b10f0472dec74d5df91c73dff5ce332cd8566b17d9b199e5f16a1c998cbd4a6670b166cc424a0e90f702aec8dab2b5fa09ee2ecdceedca66710eb3fd8db4112d48e4a7ae1ed36b66e72cf593ca65feb8fccf2f9768dfdef)
    (pk 9 26 0x2f5b364723efb6d0e97fb592b9eb843fda8b887768c75a77b5f5a7c20b2f1b643dd1b737d0f511b2cf07c6b47d8b7db2d25f5730f286b5dc9938cd72fa6f64ccf7829738adae6bd38bdf19be6ddcb3df95a47b9d7ed7a5b12ef19014b15b652c687dfb5eb784debaa287dacdb5ec886635788c958055efb9c4cdae8a529e1227da39b6d740d36bd6acbcd6917ed7ad2f71766619b6d58e9f91a916f8ad04f73953c325e7ec5d9fe8366fde359c3ca1f159176ada47eef5d4be330ca1c33357c6cc966110e6fa3e30ebbbf8ecdb489617feb8abf3da6b566c6672d6aa2cc7b552f8fd8fa21ade29b6cb4afdfb5e8fb12dab17ebd59b1bd5c75a872cff6be5d36d8592365c98adde30eba1a6db48dbd6b67ed6b4ea88bc6dee9ed4bed5f3862c91dbad2636dba2316163278aaa236d0eef358f25dc35eadb9c5a6be970eef91f64baa448f6761418976752a8aec56afb7dea0b8a9cb31ffa42fba2e717372ff4e3f64177ab31fae8217b5621ccc2cdb37d9a3)))))))))))
    (br 133
    (pk 3 2 0x77d6fddf)
    (br 218
    (br 166
    (pk 7 29 0x63bb77c692ddf3d95c8c6d4ac4ae9777e9a5d9b28d1cda3d3966fa7ded7e57db723608538657637d55ab4f9951f30a0aee68a3fb936d59d5932814df0b87ae51f126d26ce36d788fdca2082b951f6ba3b4a313efc3bb6e9bacd9ba093573311d3e664f5e9b264e595d35757f73)
    (pk 9 27 0x1acde19678d0c25d9fa9aedfa647ed50891fb9face39768a6f6770acdce3360c832e6653c37ba571c59e82299de0c9efdb94da7b7f0df186e2429e363bd40d784ae9f4d378aa0b3dceedbe5cd4e5327df95f11cee115fabecfd7091fdb74d5cd3e57dbe9a9f32c63dcd7cf32129a46c69f5cc1ed2309d71bc7d6077c31a7f6c9b424f69f67019e3dd9dced8d2595c1f9bdd3311a3be90969da7fbb3bae9ec7b63371d3dded4bb7f065cd3c376c8d946eb0eef64dbff712db533077bf5d3d8fdbf371a6e61dbae33df9fcee337adb597c61096337989b8ca68fc66d055f20d7333afc8b9ecee29e2f8e58ef867682bb9b499c40e35b2627b198f7be53c25db7ebe419da373f0f6890ef347b9bbfeb81b78f9bb7d1abe3f4d67bfecc793c66d06e8930df73570bfc716799f775f61b5c3f7b0ac7e6e12199f3fecf0d9af94dfa4f32ffae6a899cafdd9da45d86773ff7e6112d25dbfeb0fe68e5e306e672794e3f72c66d055f1ecbbb99dc8dff86e3be9465735a1fc6ddef0fd76af))
    (br 88
    (pk 7 26 0x1a59e7727b942d2e2b12b6b1a4525aa41e823d368d92a3d4d3912c253e2b2bb95ad02cbc2246cd292295db5ef5d837bbd231ec85a6a7dde5715b3dca6d2ee094dcd7372aa199dff6912c5eef2b439599dd86ec9e71f2e6ccfc69b5044fdf05c547a7b3306f5067694344372bbe36ec54a6723e93efcaf)
    (br 194
    (pk 8 23 0x743159cedf4723b38cf3336e475f159b4d77b6c94d73089da46bbcf6199d360cee438dce2d9197a8cd757e6d6f9edc9b2248d570afdd9dced6b9766ecc7b8f0923366d21cf6fe21d3d8c1b999d505aa0cdb24624cbb452b31cd2ba5a13f658c7fb4a68e65772eb0dfd9391e95da4d9d6bb332936f1c3fefecc066cccf7d1ab99bc4f19046adb3df2cc274856b32588d2b370ff8e04b3ce5c51cfec7c7bd872dd61c6b19ec7fb967ba9d9356438d9966259e0f29b1bd47abfdf0add94f73b4a39cb3f896bb12409d9192b9ed9fbcaf)
    (br 202
    (br 34
    (pk 8 24 0x8ee25b7fd7a46df52d2bd513b4ceb9967760db67bb067cec33b5eae2bfdf2e6b37b8cdeb1a6e71e8e713d973d6acc8cdc67768cf7fae11f5ced73a3e66975cd76f5714af33a9c162cf4bbe3675d6697475dafc5f5b7196347a5dc895e665fa3b3846c7c73bbb98dbb7c4f599b746aecccd2dcc8316b4930dd8fd661634ebf10c24b8f8fa3b649ee28d7c2d94d1eae6674bb8a8faeccdeaa7067663f4d31294694e67a78f5eaffafccebb2bfdc39e911fb993ca62af5e5d65dafd1f438b99b8a8cd93c8baa26d2bcf6fe6b1ef3c547a29cc9d98329b4a5c3f8d5cca5766fcd2cd777e7fc2d9c59e15da6b3cce534741f11b6d705b387959a304776db7fef)
    (br 26
    (pk 8 19 0x59efa3bd47e46d275359e8237d7f866f0f256739c39baf586bf1fb4b5ab98b166f69e2bfbe8d20d4ebf722ece40b1ab30cd516acb9e110f9ee88f753d7cc86e834f477a9ced5df95e468ff15aefb9d9e537a93f0f58467b70e3f2ccb6645abe2b6b4a57657922331fe18c2193fe72787fd455f06f5fe8934790c9629bb3f0cafd7de30d4edf769b2aaaf5e5f4d595f9b75cced46eb9b2bf48f092168e45ced544da578ad7b7f)
    (br 18
    (pk 8 25 0x368660936ca3b899df5cdea47539b29e9a3570b123bb436424bd94e8e2b23087c5377c7d0fb1a29db37338ac4329ef5d65267ddfb8af59daf5eb31bb8f33f94cf06330ceb4f619c71ec58653cdf6d35a24bd5c867b9b48593dc79c9da125c531419b5aa37bf0dccefe6f8f5a46ee2af91aec1ef3f7cd98d72bd49fad7e6c93cd916d6c191a839a33c7abf330794d349e562bfb22b41472b53b5adb9976fe5267ef38a87)
    (br 10
    (pk 8 30 0x6b437094319df2bd16fb90e3677f888ef79e21e3e6cafd77046c8b7f1ad59ddb643237ec8864f365b504df47ee6fcbe5ddfc18bf23789b59e0f15abe9ab33fb6506eee619e2f7c9e8e0ccddeed593dbe9abd557cac376737dda46c18b35fa6989dabb331b90eff8f67a523da78e6d936ee296d92629a7bdda2d47c64cab98f4cc7eff9bf9e5fc17acbe46b3e0f591a8323598593db2f796976b38be2ed7a6b337aafd9f1a1bef9be2c7b4f20db4877220cc505ee3f1cc2dc793e3466fe24cd95fe93642cce7f29695dae6258738d33c2c9e46ec9f9af1c5d8e66e529a8c4f5250e3db5d7ea70ede1e2f9ad5cdae8b8d59b83d8ad865b56a6888506823d32a3e8e0f468ad8b4cd2fbe6fa1cdf9a3dcb4a573b3ef)
    (br 2
    (pk 9 26 0x184f6d907a75492348bfebd20f3d5f611f994c77c45475fa9c3677d666652e5235cd3c8f347b5d8d9df697fccabe52bf530c99c8736858dfd95f9b93f888f6704370f6731ca9dc514fad1d049b6ebb2fdda5f8a8146e125ad8e37c59f95e46a1a2f266fa1ccc1fefc10de0c8d1edb5b23ddf9bd049e8a39525fd7cac3d8dcccd71b9957333a0b485817880c57b1b99efa794cd99a29d89be872fd48751c05dca0e1728fca6ff9b2bb83690fdbed9cf33c7ad2b30b4127a92ed0e9a67586e4f369ecbfaf90e57bf9bfea0df0a6b3ccf5fbfa38712356b3c8d8eb99988e065dcd049c19494cac2ff5cdf4f3b4fe6729569afad4772ae62cd937c7a2d222cd9155f5d86fc4d98d1268e112359c3d7505cd9d2c3332350d1729b253c19b2e5679ec3af2932f5ef)
    (br 79
    (pk 6 19 0xcccf73bf6c88db9a32e72e3dad8a97f35a4bf19e79b25cefd2d129ed4e1bb7d4c6f4397371ea4bf4f065ee0bd446faf298a849378e6373d91b04835f4873653c7d29ef35abb6d)
    (br 123
    (pk 8 21 0x419bfaef5295fb899ca6970fc2daa91292b2ed9f34a73205089d4d7a4ca522974d57ca60be26b9595f1e43f7f5fe11ec7f1c1b6671a1bdfa0dae7b35f7cd6a782d4a31767e7f079df1b3bfae48ae7fb03c8d9df5d8fbae66117fd2d29366e6bfc246b5d761e5195f8bfac25ad9e2e0493994e725f4db8f5ad126454bef9486f1a02b33399b7dfbf0deec4537c1733078f5a5495fa3a1cbbb9832c2ffefcdb3)
    (br 81
    (pk 7 19 0x1ecca2fbfe299ee0fc22b0be20599c720f3dea6fdf88d5685af49e6ddff2360c370f1ecf59f2f976da57c3bbfbf07c708a4e0cfcfe465cc58f69e1accc18ddff2e62d4ce3d1abb5cce3cdcac7b8ef537efcbb124335cdb7ca18ad3d9b71e8bb4d6aa9e0ce28c29db3779e9736bd57fa5177b2f5092bf199b4f7a419ae66e87)
    (pk 9 30 0x5dc1a931cc548333237f2b47ad53d9b4e3ecd1c8eb9eb43b75d22e7338dd34a52d419fc59ad43bd4538b347df333394ae6bb3223bd94d5f4d3fa5ca5ea46bf5dae6d2c137d1ca6b30dccc2f886ca0f7cdcb3d54ba0a352d295cd3c7f19f059e0b94e624da5f4d234ba38b1e857c57e76efa348757d7619673f998168e9a2b33aecccfe3fc1079b4a4bbff8f43fcf21cdf4f37ebebdf265dc188d7f968930738dd21a57b1b254bf6dcb35382cf4ed4899a69b24a41cb98866cbbe32cb4a4318dbb1177f1afc50632330bb999ebf4399e6fe10357a46438aa68aca6971fa3afda5295cc8f77048dd2f5061e2f632e2b5d9e3f29a5cc5a4cdeab9a7eb173bb078dc5669d967854597f2e5da9c7a1ef7c7abf532e7043343949be37eca5c8719d4e6c98995733337efcd9193dc1830dcb9df8f4a5a5b245c55512bcf6fef514edb1f)))))))))
    (pk 9 28 0x20e34db9fc566ac8aa8496117367090b35647302949bc2490dea4190f7e092da77bd91a9694bd5857e6d36fc79b29e4b63411be0befe3c2b19e55d9ab272c554d97b0ea7bdf6b44f0bbdd23f64167b76eda478d126434465da9ab221d15aa864aa9adbb08becb563ece5761255fc246a5e0847ab72cda9d0c96717a1b5a443cac548f12d9e577510aab6ccc7b6dc8db985dc18fb0290edf1b2db278cd815628fb33544337bc32e79e4e5896debfb320d7e6d2790e3b57b55e122251a66afb4b5a39b2bf2ed4cfe5cff68ee597e870e5a3ae7b2624627b6e41b682b0b36ce5931e8312696d99768d47452ec965201edbe1279b574258c5616536905eff8966c23d9993d2e599c7c1ecb4986e68d2ee3997a82bb283695ebfe96948967f235faed7382048c9cc67d91edc8a9bc6fc1b6e5ddf9738e6282f5e52ec7bd905602ab70c17dbabe46fdd99068a6dcd685687bf07dec9b75cd76533659dad4732f51b31a12af8f57ed691a0e5cd921d1a6dc9fca6ca905b5919daba673f89707bc2b579ed)))))))
  have chunk_18 : ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x41404044005414044440400000000000000000000) :=
    (br 42
    (br 218
    (pk 8 31 0x11adf46ecf3b46ceabdd5f5ccac057bf5f1b6ce77091da4bef4f853b38acdba45a47ab9bfe129f67c707477d6af65c4549b6aa9f15bffbf5f473b84948f7e5b87544db8dc8b9dac31c825cf08a393c277c6e3d5fb4ebeb01b72abfe118d70edb4fb594d7e91ea89da45cf6124e5a39dc6efe4711c7453ce4fced4f9b73b93fded6bdc1de38f2377fccfae1257308d2b3bd7c4b163440d769d3edf7448bb0a39cb3b8dc249eced7f6946c66bab83c8628973e12cddb56329d863fc8f2b9173b467eb2093df6bdd0656673fb0906395f5c05f3ec20ddedf3be1691eae6cf4f94c7e650dfd0de4b2bb19fd9e86b25fb6ba6be67b1550424a5ab5acc78cd8fe7b6e976af)
    (br 190
    (pk 4 7 0x7ef1a3e018c93daefd)
    (br 202
    (br 121
    (pk 8 21 0x8d19cc9d5a4877ebe6d69f6c79a050fe679e3706e8fbc7f531f33a417f6b9f817195253f74b9c3e959e1ddf0ef4e1905234770c57dff550ccb4f73fba87f57e37bc3747bf12d77c6ec9ae87c23f8671d355f6a903ef7e8fe9a22c0c9ed5779af8624c57f3c874d5ea99afb23f14d49591f3f40d7b9ee6446542b344df129d706fbeb9a45ee7e1beaa3df7dae5f5a4e1db77ef39faa701741d72b366f43936f43a376ad9ed31c61d75cd863f20a1c3fedd07cd6f126b5f646be78f7f61f87f87dcd91fa930fffde1bbf8b)
    (br 115
    (pk 8 23 0x19b365924da7ddebf29b91b78e1bfe82d875cb57452fa0b951f1f858fa03356f11617d7b1f52e8265ca8b77d3e719a388bef15abdbf1b22ca53e8c30f1fd5d9cb0afbc3ebd8ac73f74eb93e4bef8fda4a77f056de83c0a3baecf4d778fc8ca68b53e3e9bd0ea893fad07e9a47c2f9a4758c2ed7bb948df34737efce9de6791f1475f959c4efdf6b51d7a7b2936b8a93da5de6caf756ad23e6ddb2a4ce6bbf4de7b5ccbe8fad694e72ed0b66e53a3e398ed6cf4d4bae6e5322f9c3fb6c532315845c536e3c9abd68ddce43b5cce1eee5adae673267dccfe1ff7aff08667c198d3f94c673477ec90e7fd35f)
    (pk 9 25 0x168266d2529f338671ab9aed5f366682ce73c7205994fabf06f596904370cc71e662f7f65ad0cdb72933eecce3ff1b3758671cb9df973d973abea50c9fe3dad3cb02914a72b58d36e7b3677d1dea1bdffe85ce0dd8cda42c9e125fc193337ebe199a6737e0af5ea6785dcc67a6c6e914d9e7e1ba0c660bdf69461ec5948655f832b2edfc829ad37e2b63fda14f067b364f6d7397c5fa294f3d7c1157a976d729bd46cdcd0333ccc56a782e648d6bc11266bdf91b1c6c9ec4300c173219973f918ac2194e6bd971788f71dea1beeefc54569ed3c53c1f28639ce4730664a61996a08a9b33472a445fd2938ef55ffb9be46b7e0c9ef515e5c26937f3cd6d57edee91419075f339fd35a44f828e527e73abffa6fbf67c6fec9b772b5cf67ecdcd98312fb29e6bfe91b3e528c3220c17df27a5c720193f3dffd90cb6e0f5d8a71beb4171cdffd3659f7322949777f87bc19a7a1df3)))
    (pk 8 27 0x279b26dcaa6bc18bc8736748cc7fb984bbae58497ccf682c363663c14d1b9d84246c95f7906643d8e20d3b6ddb3c4464ef0ae7927dbead590e4699b96c6827b663cba1b24de11557bae6f29aef177ed06c67f234ba37f65eadb9dafce52a875fcd9fd3a23c8d917c3aea5ced47cbe855e5159b3fbbee28f4977f37d1eb92e7b079bccc0f1eb950e1e9beedcb006fd6c879b9a1a7b4dd5f29dad))))
    (br 121
    (br 18
    (pk 8 28 0x12e695c9ffa0bb3b8f6c8aa85a091fc272df8d1f97d5eb1b0d5f5d6aa12598f6b4df3f8865322e57dae72d05ad1b63c93cce62a71c53aed09211ae66996c91a67ef1b80938d97ca5be6f86732bb41a86d51f457dc3393d1f39b65be8d118b5dcedf0923ee5a9aeed1499fbf0824ca5049b3b4743377786f5f14bf88a9e1cefcac20ceb7d6126c33aa9a8e735e919c3b7d4e62297f163dc3ace2357d4e35be0f279a54d47c8c1e2ff4ee1dcc38ec61dbf7a783db52945f2b396088ed526c66e2d5a5a8c77c6eb99dd0d631604e197b4664da3afd5c127749f2b9ff1b8eed7411906edfc31687fdc37af8fd1734c3538aeef6941ed746bf5c7b88736c9fb169170c4da9c339ada9493459590775d0df3b31842d9d7687)
    (br 218
    (pk 7 24 0x2be3fc3cafd23e35c3867affec4b02b87294fbdc228efedb15544ee3707719c537f52dac68ce66c66a8b7cfc8b86770e45df96cf093173aa3b7e346f86768051bbb72b70ef761a6bfe1b59c8f0a7c3bd7c3fcf0f6bb4371125a5276afc8dd4377fd7633dc4b29ee88cce6f71eae354456af295c9b45f117bc333da37a93bf6a56f713c2b3337fdcc9ded5ba2b962dd8ef9d99eeaf)
    (br 190
    (pk 2 1 0xf6dd6f)
    (br 26
    (pk 8 28 0x163ddb2717d5c2fb873965f4a7124573fd2d695f3b338b8b1cb2abbee8b5dce0e66fad6fa769fce8b8702c24d9ba2c2e7310f24636e399fe5d7a9f7ce1d1ce9c805f02849e77680bfbe86fd9b87717745ab7433b48db26e1b8490f2e2e27f7d7ce71ff3e14edb7f0ffd69dc2766ee2edf4ae727f4fc68495d2582bc54169517faedb239aebdf329c7d312fa2aa0afaf6ef892751cce5b4a1c5d1f8bbe52663ae53ba1b9c79775e76a2ff1fe1febe9fce2cf8fa776d44b439ab20e9dc373dced118e95651c5a7cc330cfc9b4fa0afd510b0295b4a5c797b24eca9ddb5e75d2b88f8f77d49050c9db5b066ef993cd94685cc9259bef62ef25cb37e0a5c6fe1b5aa7b36f)
    (br 194
    (pk 8 25 0x3b35defdb9dff378c93d05f329b3c24b0d98f5eabedf0961bc73672fccd86fd07cd0295f3fe78ffde4d8277a7be6533b846917fd9e2acc7b0dbe74483ad6ba712c8babefd029fceed7292b07b737e93daa62f771e6f7790eaebac63b78eba9a32e3c471b8c8eef992e5069a07f782609bffa47e3c8eea22e3f711f7d8d063723cd7e8260b8f19818573305d05fac95cc57ef3ab8a78ef4f40cef37a2a5a9bf7e7ec12b04cb4a5f3b3)
    (br 167
    (pk 0 0 0x0)
    (br 202
    (br 125
    (pk 6 13 0x35d5f23137340a0bcf1b620ba31b5f1522ea89cb1bbf9ab666f8178d6ac7a6f2cf247fcf29c719a5f7d1a8f8b71d17c47a525dda40ebe9a236befe532b)
    (br 155
    (pk 7 26 0x3bc166e8d6adb6623bc58f47d8f82c9619b45c0aa888a3f3172189fa937cfb37cc5cb14f17dfa3a6f2f936e52294e8beef355df35ad31c31b7c5c0a46e712c8b931ee3c3c948a41e54e1facebd2ff22e97dda74b557fb5a539ed16edd71dfda758a1e4e58fc740b778ff7d07dff2f6a0677f69d9e70c168d17cd596a5366149bd7c1ed457f)
    (pk 9 24 0x63a297ebbce5894f69736e14127b5a3388d0f23474c9bf09ef7a2569e233b0c148c2961b5ca70fdee7634de19d6c73dccc527699d4df31eeff9e33dfc9a322afd8155f1b86efe74fd8326e193ddef994cd7469cf137949b41e8e4f3a714646ad8773c7f9a82b994c7f331ffbc5708ce228a1d4d136f63b3c7fff8b6b9a5d7b84778f573d70eaac9be66c5e8ec69ef1d9cbd7ba92e7ebcd72aa898a5e99e7455ff05d5183e17383745dfae7f72c3a37910cd9de3275475cd7bae52a88e4d05dfee46bf9fb9a33c89afffe25ccdf333f0dc71373f91b1dee2a3f7ed9d512355a6bef8e88bfe37566adcb35e0c76e79ae8ba335d861fe359c249cb20d1723ead898717c58d2f78e8302b3da5234ddbe9693df3152e63d368a94e47df6c9cb22ea8876ebbdc7d078a95bfa3f19b1b769589ecdf1e8a8cda2f9ff6245d518f83cbdf5b4691fa708b891e692f17c54cefff78b1ab3723a6824bb4378326d86743bff45f0ee7bf4c90bef06e2d1c2aaed71fae4daf99e70464daf5ee45c75ffdf163eca47ed70f2c23bf7f8702b1d068a1d1bcdc5549bf6fd610dfbce5bb706eb722822dbbd3c8faa7bc188d33ff163fc357df3b3)))
    (pk 8 28 0x83e22e76e758c7e76f6281551f715b57863ec258df72bdd3c2489f50c39d8ae283c6663ebc6b59d6612cad74c3ab8b429c2b35d29aa275c930b7870edf31619ed16b36ad74cf06e584184b25daa89bdce45dd1092bb2922e12f748f092c6fd545da39aeb7c3c9ed31598cdb960bb566d9bf0519fa36caebe13c494729a2d1e8e6fd2926941e8b507ca6dd75ee28e659b69491553d7eef8b3126bf0b22eba0824dd883bb31411885dbc31369f2e1a0dfda7d68fcacdb876add12cebee7298c4966432ba3116e237dd94d9d0e0966de35060bb8baeaa2e1d62b7d22e235060bb24f6c8f679159c3b1410f26acb31e6d8cdbf8193becd2d0b43a5d1a72f7da4b3d2b5c67336fd2fa7b1cca5b512cd59d9))))))))
    chunk_17))
  have chunk_19 : ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x1404040005414044400000000000000000000000) :=
    (br 134
    (br 186
    (pk 7 34 0x4b09e099d8af4e5c5691f948f5a639625cd99404de832f28f3b30a3f79c6edea03cde7539525ca872b179e8b0dc799ff4746f2416243a792e97972ccd8162b72a1c05fe34af0aab9c29ece6cdfb219b2c9fae3cee35)
    (br 86
    (pk 4 11 0x7368255364bc7b5fa164f4194eafa1f)
    (br 66
    (pk 8 36 0xa4b794a45ae0f139c81504ead5715eabe7f6791937defd8d8456120aeec26847ef52694bdcfe2b616784b94223f419cf789b1daabd57cfea115b88a73cdb6113a0c7f3b079310109fbcbc7a9794b873933e984e1fb57339a8ec741fe9de00e7621dbcc421c1936e6d309f8f2761e1fc3e4f247753cd2fa422ffb12dcafd091d31698b01fa62b88646d3710b612ed08fc9df6840cf357093fbf6116b15c10b09e85a77e69a9c2ff537aac16bbe6c670c59ceb9b41230f2e1c0fd73fb8abec21204bf786843b71342d718a052b0828bd0b5c4b1655)
    (pk 9 30 0x538bc27648b7ad0865d3d718b78c6be670aaf51f9bdde798963c9c78abd4d422fde3ac66f1585f360ab67f3667b9b2b7e9ae9fe2954de6757c6af50aa53dfaebe0829cde56f733bd5c588fddf7635deebb4133b17abbc14e5577b5fba2e2f8e1e69713a3b55092f56994884af7b91ded5653aed8cb2165cd8a93cb5a6dcae2589dde9e19d06846a0e285052e253386b35884995a42c7e0715139ec4b77c18ce278562cce550f26d8bc0be2129410aa350ab1c3f38f46166fdad2f0426e06bbd712faed62d57731a445dc78f41736f5a10f28eafb5ccf3b3dcb9939fc0be54459ad6772bf4e3cfae6c18d0a69e6557abbd75ee281d06678271f3b57c5943fb51170bf5e29c7dd9477982bdc4ada85848f4165504aa572095c9dac769f8ed671793c55e9b88abe6c358303a8457f50a535eabf473562c17a62f35f49c78ab73736ab57fbc31bccfee2cf3960216e3d4e7ad08fb28486a4b5a165b720a1cca2712e760aaf555af2538879d951d93fb56af99cfa09cb997aacc6555da76bc8abe6c27633a0abee0741ae69d8b4f344dbdcd4a11578dec57bcc559369b055f3393e7eeb87))))
    (br 90
    (br 133
    (pk 6 25 0xc687c0e6dba2a895e3bb64e5ae823adf4ea677e8960e4d48ad332896fd9db181c72735e4ea4d8bc7a2d7e039345ffd3e39a126e90c758901)
    (br 121
    chunk_13
    chunk_14))
    (br 82
    (br 133
    (pk 5 24 0x4d6fa4d9dad2856ab7c17298abf48c42a9e30fce9d4851706a11f4e463a60212f5)
    (br 121
    chunk_15
    chunk_16))
    (br 162
    (br 121
    (br 161
    (pk 9 24 0x1de8e1277e78cbf5ae0ed0bb54711f6dbcf7e8ededc17c7f9fcee61b963f917f0d1770e473bcfc749ae21232cf53bf4d572d0d566c46c629ffed7396e88cf511f67f0effa067fea89b6b147731539fd173366b9fc4b93cfedb6770ec686ec87e619dccec67f4364439bfefd918e98afd1cdc367bfdd22468e3719ae66c9522e830f5733175e919366d199be54ef198e3ed0736ccdb738ddd13ac706e8dcfde3f0ffb741b3cefa495c75aa1dc36e395c9b67bd0cc518fc74124dccd99ccf72ce7913b58f566b9b646b563fce5d999d06769b71b79e3a3f107de8e1dff59e3a6472dfc967288edb88fbd489439e9199de64590927b0e69e3be5daa7f47198fcae12b3d91eca537fe59a3e77a93d9d1544b68be0b8fb3b7f61a7be30eec7d78e28d7e4d12bd2b8ff967fa9773b97bc6ecf36991fc1)
    (br 157
    (pk 5 23 0xe2740d72894a4c47affaf57347233ab18fd0535dea8b9d866f19)
    (pk 9 26 0xe2619d98d5c0d5fb909728bbc99a22929767a4ecfa1d4ff7024e955ccd714efda3e747ea8b7dce9f59b0c0a1f8eb1ab91f64570edf96d1dce451212caed2e7028fcea57b1848933308a53c5a5ca06b65fb2d9846e6dcb6fdb652d7f7e8147eedcbf4b639dc46ffa7c1e5b4d3fb9d2d4b94823c7bc778e466f43239e98be19369f12d5c6e3dc6172ed4d3a64c773a7d1f14fde8a96949906153a68ee74b6bd234fbb413aa2f586af8e12b642e093715d3cc252d92d9184a69b74b78b9dbc9a3b462b09fdaa371dcde52e3ef048e3dd4efd70e5945f1855e76eba7c05fe77fc6dc3e7bf7864fc0ee1578fccd8657b42ca3075183a5977a2f96fdd5c2b965c39dee4fe8e8bf3457b11b8af41fbba702e127a08cc8c24b7d096ac61373aff9ab57021a324fb16447f46ed6acd757b963ea2fbfe8ad914f39b64b1dae8b5cd7cc79b6825ef390f919b6720ad57791d5c2ce18e5b55de8e37336da8afb22b36cc7a2f8ff43ee890fb6dfe340ca9d866d9ac219b15ce6cc797b5a63b873566e0fa4b663cc33362cb9c9ffa9240db331c3992d5e7bf79872d4f84be7234d1b657e63cfd4743e0a3736fad15e7ecbb8eae3a122ae1c6ee7165ff41bf67)))
    (br 115
    (br 70
    (pk 8 29 0x10e393c21998d3af47e57bb08b7d36b9c66674b89fbe6257028a63a0a3e3f358b1ce799388c85978248c98a38eb632367894ced5088fdfa977151f093475b08f88cc752e62f767cd042ed03c2c499b41268d8cc6e63f8bb8f731c8b02ef7e27bbb5059f7e14993ff2bd44f1cd3442d16948a692e28fbf447522fac5c56645bfa8f991ceca08923967c5ce412939162be338c5a5fe79ecb3bb178a4172e4d8c547cf6cf45b062959b5dc54f1ff7852f263ff13d5ee39191d5c746b3175eabd7e8d4d1dbce4f63388b3f8a6e646d9720ef87be1d6327a0cfc19723fb248b30e447ee1ea211ce4b2190bb6d6297b4566f8714b123b963363936efd9cc3319d230cebb31cf2859b2feecd983108d3906af1f6f)
    (br 166
    (pk 8 26 0x371961198b67fb1b58bc4b71ee1f88fde30f8dba89ad5e3ff7234f866c257890662795a46d9b536fafbc12177e1b7ded7347af6b163305fae6da7da58fdcbf0f6177c705683c5b6e835eb242b77daaf15cc1737db4efbf249698272873c6ecf672dbe828f8ad30c58936f3f57e3defe3bbc4fb9abb5605e904f782e0f1d20d8c75a5512316dfb5ea5a896d7263dc78b090ecfa6fb9ae0657d9)
    (br 202
    (pk 8 24 0x3dd5b078a38673c4a5cefcc46f27c191e5f72b4bbcedfd759851f9cbd9a460cc15cc0ad52336caf1d738883c112371e62fd8ea6bf9846f32ef315fb3c19f78e9a1ba311f6f1172db25fbbc35fbf3f5a44fe8e6b71e3ae297d73a44e61cc56de91896916a9fe681ecf1dfd0e63fdc51644b416cb95a59e46e3d48db622e7ae02fe198896396d8db12ddba93093370169241f29b4c8b13ccf48b5b2534c5a4591b0b641e827f473f1da0c9abe39e0ca67ca19d18b8282e1ddf5ca1cf4834f1efcc7582cc519fce3cdcd68e82d93f33)
    (pk 8 25 0x17301e47de2dab11bbd84aed22bc5af58e1daaf7e3b73ce8859d066ff6a2473f239dece45fffa9135f64c50f8793733ced2b8e8fda46df285e57ef8f87262f236dc731b7bf27b48fc6df3c0ffd7f2f63b393c677211049e1b95a4c5aab9afd9e391e50f8feae675b267b94746fd2b9bd4b9df9ae33c517c5cefd9e02a789e170b275ca36f0432661169768661f4cafcc4de73efac69295deb5faf5ee717d7314b5046dda4e99f731edb29faa99fde1dc627a0c2cdfbbda5b2fd2d8458d735719c75ac668e7e08984de2d99b3d032f59e5e67115fa4b3262bf0ff558dde0902ee3f8afd8cc6389efd7bafcc466e3cdf5a710d77e7f896df52ee89db1dfb35fe8eb1a0c9ee52b988fda5fd5edf))))
    (br 125
    (pk 7 24 0x4762523bf0c6f29c54cb1f1d295e857bf91f5b3ffcd6735e850c713abdf26768ee110afff70ed5f7b3d8ee6021eb2bdc38960fb98effcea46d32d23fbdd9ab61091b67b638eb9d9896a0c8e6776da11fbb8e10ee6c9028ae22654b5be52ff84a0e08c6662c6dacd3c47bb37)
    (br 135
    (pk 0 0 0x0)
    (br 119
    (pk 9 32 0x2ccce914d612347d8d2ef2d86cf2e3d1f09341b0bf67bb107abb3213de469a9748b1acf5812c6f6743dda83c8efe6b1a72b54d4b9fae6a7062e64e43d916794d4ba9c4b630af7b611d546cc53bfb0c6eb985f103729d6cde620b9b716e3ec6637f7b6d4d62f96679905cfec62d3e1435d864b396a47acc5edb533d5e834d093d079c84756eb67a5c327a3747f886bf7123d0b39714683d9c865706449b8a672ba6b8a389682da9ce907a2cb32b991d416d3bc3224d7d50c8df89891b19fc7ecf4f318e83c9e3de795cfe56843d29777b6a166d48a0f28df29c5bc9b481bf5e9978e65010ab63eb1cc27ab4597d3385f65d4fc43a4b24913e34d712dcb0cf56bbe773dc3be78fd8c8e72c9e8337f3ccf5382f6af5e5b6397338ce4b3d95e32e14f9ac4917bcd68e695862132966f62d3e47c48b267678d7d6df55f0d238add23ba0c7e41e79ace83ccb3447411c63e972997583cda4f418fc8a77e7c5a38eb47bb05de96fac97ec54a78fb537c5ab8dac77fd9)
    (pk 8 28 0x411ee2f83089d473411dcf078a9730bc1c9dcffef7bb4130ab5be4137d676973ef0a7a4cc882a76ce78bbc3fb135c9bf9859e8c40eef199e17a0f7bf6393a0f4bef729633966517c453ab8538b45f633f8ee97dca578e05eaf1ddee6fd9543329fc734115292b415fb2233bacdfb73297b83fbcae32e5d2193d02d8566bb53b94ca2a46d97dac6f63f8fed23a57b9b686dd5e315395d6624d2f13922b25fb63693aa7dee67079fca49d3dec9b5ca5698949947e571509194f))))))
    chunk_18))))
  have chunk_20 : ClosedState (140 - 7) 279 (0x50001140800010000000000000000000000000, 0x41404044005414144400000000000000000000000) :=
    (br 194
    (br 64
    (pk 8 29 0xe8ced53a12d9f4d3b034eb1c7733f5994b6b999fa43a557a84b0ee4e245669aa1a929a2a848ad0a05570d4d357ef0d71af233b1a1457748f664723a5b730933b4b5aec659d85b992716fde37a92cc4374217f25ad3139aeb710eaa08f855680fd3694ec4e69848ca4eb9b1966de524ca29d4238eef1a70c9384adc6d8510b3b23d6525aeefc998ccacf12cb711d98d4da856b9fc551933bd53e344a37)
    (br 14
    (pk 7 21 0xe8a66b3c8ed75e4edbfbd518cf460f3290c35c63f917cacaa63158bf0cd63b93cdb6fa5b8144b7ab390a526ef3b93d2f9d5d396ec6c32777915890d46b5ed5bb0ddb6aa47378cde5be865fcd6ce12ae7a80ad54490e3a6742b3ee8a434e4f16a96e9c4b76dbdca65238dfe4f8f23e564590ac87863c9715908f07909beadc159aaa8721a6f126ce34af)
    (br 66
    (br 184
    (pk 6 20 0x85aab42af31dd386a65ea6aa763b8e89087cf2f1cb011390ee5631a884968e275d924b4c5e69de54799c8c43aa8963966a0f0c7823eaaa14875692d634f)
    (br 34
    (pk 7 19 0x13ae71c240b4c13d39357909321947573b61dd77f1e4c3bafab1692da3c1247ae569a2d29328ee8a6fa65159c3bfa78ab524f534e977af1f49e6d69ab47f35c027722e4f355d08faaa15848eae97718ef86013f847abc7b1ae84bd43cdf41d4f7f8519ed34d17b49e4c9f5c31e5693c357f6faef09632b92c3b8be92d9c3a87)
    (pk 9 32 0x3bcd47f21e3a3e17f4e6a75d3012ef5a7614c77793b48172a8da9e178a61a659a435d38ff0ac8ca1d9c353bbd4d646561dc4821e39ae30cef5e2f12d8cacb6c8e67df476c7f8acae1e523ce8685f74f0d028ee87c8ec643f170eeb1f2c2b6b05f3ccd55beb6ecd0a3f8c95ad521c67bfc709024ee43b38ac6dd992d57167beadc27c60938f8e5511c2b782107b3daa845fb192ce395cea5642fdf50a022752c394aca5cca85e3d4bd68b97627b19acedf173bcee87eccaca1b8607424552bb5b79aba766379dcb3258dfc79a6fecf15c9d0a23c159d2b9182290e2195946113fb55866705e56323d3a7441a5ce687a554ecea3e89cb9cbc714eb1ddebae065564ebb2ce1a4922af4c8717d09328082ed64231d9cec43a799c6a85ba0a51c341e3d2dda53b35c77a9046877422468e756b1237bd4d4fd8acaa76d1dfdaf79)))
    (pk 9 28 0x2f47cac9b47d329fd75cea4b49bc8b9e472a8b78698c0864b733f557432ad0978c6e0c9db333f66c972a9863bb5893191a3b5ddfd38750d2b919bd8cdb7f08fc79a9733295c3a047d2937c346e13d10775a38cf3938564ef47c035bb5561a69e4d14845f52e3e88685a1dd202396af5d79892d43863c5925a5d25f5dd7cf2bacc143d58499386678cb1848bdb365265609bafdba73aabf8f3bc3a15e79da7356311f6d866dc70974eb752caea3c5ebac310ecc5ba2846b7295d2b88631e0bb3d0b423dd38b702353fc34df41d52020f09233550521a223c87228770d4b049ba986ade70b7453bc6b0d618dd4b2bc454398e68b74347d52f3c97126b96574ad3b9c520f11e423a7e3c96812ee790d2121685cd77f1240682376f8f2b31c35321252d61a68fa12a5f474c270aa2af7369ed6ed55347a52e77a849287f8e32292b1d2ba6863dd152c470dbb19fa586c62ab550aa8a52125bc2aac9e67))))
    (br 82
    (br 86
    (pk 5 15 0x69633747717079fca402556796e8fa5a8ff08f09)
    (br 158
    (pk 7 22 0x5da4592d9bed84fee1e4ea3edbeaa26b3712c3f6da6b8700fa9315a69dc8c9a2a013d0b1e80cbe4be64cf750dea2576100d35239a3ccfa65271c780b7bd87ea6191be919e8a6cd8b6907a2da4dc8e5505cd23a3b99c39495f44cf21a4354a34f3018e67ba8faa88ee2933a60cbcdc388f5dd1e4c554351dab36cea691aa257631faee259fe21)
    (pk 9 35 0x29d9eed8179c66c079ff17c425bc7693ae517aa2fd8fc8d0d0f2bb830aeecf4b4e9db2779b947ea886e6427378be76ba1a6bf79f62b6b2b987661acdd2fa5fe5ed7e5de5745f85f1f6c354566e8a5aeaf6a0257aeac51dcba473704782c171c176b2709cf4a429078847e0508b588fcf2ee31a1baf38759e32531bcf4577603c0586752d8963baef39543bf3c679c1e13b3ce8086ecfc62a924e90e874dc047bc21b979b378605dd4cfc619679cb49205cfc77d309a13e7aa25b1547eef633562c47b5f3aecb50641e6e2ee45e7be8213dc79864339e4e18b8c7fce23ce8ac75d6df55176cff3599e2f5cc9868d30e85a966f8e6e1fb5eee9a01f2b67897d1e1c3a21f62daf6ac6bb9d5ae4c787901618ac96e2b43575629ba1c6bed43a2969ba1eeec2f8aa2b61b6a9a112efad85a6ed96c8fafc38ee25a5a8ff59f17124b48e5ddb9c8d9ed33570d4b535)))
    (br 210
    (pk 8 36 0x186d5b0aee11e9167a686f1fb16cf269d5cd05ab313569c7298cd8caf2c6c2fe5789e370967dd0e9dc6f87ce9d3c8b034ea19ef1fcaa1e4a61dcf5dfa211632f374c7db19b22e6ad5814e8e19d187dc38ffc5cba3a6748f22ed5a1f36dc3b66dc5e45bebf2c23e34da8fb09c6b1bce5e4daf380b9534a72343caaab6a56ac3440ad5b0ceacf1d19b312f26e6ae2ee1dcb5990be01f7f378e95a8159eae5e4134d507d31e85f6fa91ee2ec26736dfc3cb3d2f84b18bdab8d3577759a1f1f6e1d512be5a9a63a8b6ab18e8e66719b5998a47b5645c0ac32ddcf6287477d769c3ca2f94eb33a11e26f9d865ed72bbd793fcedacdce7d)
    (br 34
    (pk 8 37 0x6f868eeb1a205f2797f35c5386b5c531e59e59e3da4dd58ee6ae1dfd555f9643847c6b7d22e6d9886bce37e180e6fba017795ab7d47632bb5643a1a1e4d77f1ed5d3e588dce7d358d4db6b80bf2cad5bea1a1e575793363566a624b07e02911544ed50f3c391b0d773fc591ff0d11fe15512bc3242ceed6535d48f61b87477abf2ce7d5866e5fe08f566ce72aa3f8c78de8701f8d165db6d4ad50ac3455112caf6b98a17d0d671fca7b1412c8f8d8577236aa5d6748f3f8ee12c771ff563548f6797395e45d74c6c51b63f1e46f2bfcb0d7921dc39b8bcaee3a1b3a68db22ebb8972d48faf1a1aa792f30be621fe7f12ccdb5633f0ebadaaa2578dd62f17)
    (br 204
    (br 180
    (pk 7 29 0x22f9d41f350ce182d5c0a3fccee1c56d71a30c3e461e59e3aa8a2f9b63da4c78ff5551f6e1cceb719b7e595a90f80aae3b1c5e914d3fbbc043df703bd403eb72d9a807d0e3fd511f66708b87e2e5787f4716eae0515c690fc2fb7b4af21cad4223edc392c673eb9c6e85)
    (pk 9 31 0x59932069d3ab545529a9319d1b3c56ed38fe6e19b3ec3c8bdc3a2f8f68753afd91848dfb62373de429bfa9d0d58a0771e4302d2f6a17c5ed30902b5687d9eed8fffcaf28be9ae1c963f9b69a323b775448dc32bcae76e678aa67c6aec8c875302bd44f67bed41029d4c80b9197dee051fe6f1705ea89aa417de050eeb5440e2ab9ceae2e73ed7567e4cd8fd94c38d17be78aa46073a81afe5b8f277e180d0e347bd926d039a68cf5968cd91700ff1787c52590a47b1a1d0b0294a681f544eae705563473164ea1601f2f99d0fb5c68e69a9e5044a5bed43fa912aecae757283cda3d21f12fbfeaa058d6adce5be79f92a46b78d3399bc4b7336a8d6accd9b543e43ff93f8f200dfb549b4a3cdf35737295c4a33697ceabb868a4da25379d41c17bf947e98f5c5c65ee38d59fe396e7bddc8fdebb1937033664da9a2c17acae670381a369d324a3739bc6e2a91ad6293b7a69afe573a8de3aa9ef00ede170cd9e8df731bdec524a0f223d556e193fa6b0cf6752ba498e5cd1aa5894f65927353582584eaf257473b6fee1c4b29a1f1581))
    (br 218
    (pk 8 28 0x1feedb1aec6b7a17c3bb5c591cbefd809db4bed77f19b1fed9b11c595dd457f2629dd0d53d777a8ad841943459bf58437567f0c866381a0f769c328eef57ed9d0cd4db2bd77fc9920b5c6891c7c612a8de430d66bb8d5bd0bf1a5641ccff3fc28b230f1a5f59a47aee5e7563f678d7f956a6722ee2e476280d48ecef23f68c4ede0ffc846051f9f2cacdb5958de564b15fc0f4921bff2ba85a56a566c4b2493152cfe022186b871be15ae6737)
    (br 26
    (pk 8 36 0x3b90d63bc9d0d23dda721ceacf2bb87922e1956b4bf8496b89c35d3249278fd5547cb0f2bb8a6e84fc391736c42c308f7e5b7d0ee7302474ff10b4df96bac376cbda4f28be85f678d164d7138233baf31bde6bc34b4858fa2fb551d8c3b810cfbe847992b57e590e85f5de70df49dad9d3b190135fec1637c2ddcd603c38ce56523c11e8b823d2484fae353b81399014bfd23d2d40d77b5d9f7b4156154f1a57769c3ca1a85f76d748efe56abc99b59aa2579ce353707486996795cad46f8be4c7b5cd52d476e340efe336bbb7d21a8ba14db29cfc9cd5170e3ff6a35c7fb66c9e3361e59e555523dbec6aee6d81437977df592771f5868bdc9e4c517dae85f6722e1cf876d46fc330eccbcdd544872bc6fc5cbac31a915c7a2f96eaaa021e4fe45c6708bb9ff26e9abb699cd66a8af23fc42e1ca71f5c5ec5)
    (br 242
    (pk 5 12 0xde3999e3466dab2db7d619fe492bcaa2d73b95e85f1bac5)
    (pk 9 41 0x8ef21103ac7f9ed8646fc33a18aa8c3c62b51c5f22f817c79278ef79351bcf687585f3e5b7d36bae09f5c77870ee8b9b66bddc3539b563873a467f8770136cc5868a17c85fd5f399e32d5dd3a76a95a931e323af55ddae45d2d6cd512bc73c681e75dfd512bc9600f396eb33e9ce017f9c8d2ff2b363e5804ff77bf2c23d1dac6f7f1be478399dc63d98f035eee1c4b05feda9ab8be2101f76e348d5ed42f92d58b5caf671f60a7ce23c9e45fdf5db6baebc3cc2847fc897db17b4d31391a17fbfaeed75d1ab7e44225034eaff3453bd9193c0f7922e57c3435605a5f15549b3c8f7d1bcdbef35c5fe7215173bdaeee359ffaa1bf9c090a9246a772b8de69b3bf245cacb190bae1e5db5d42fa1b1a29bf8fb59b6a56a25aa257af266c11b5877ef8d26dae25ae9edabce739094e252dd0a8ec6fcb2b4e56a4923ed0d357b52c82179c6a5f577ab48fda8db32212dc9e425b796786bbb5cb31e4bc95894343574ce2b239f6a351286212dc05740faaa9fdc39b8258d419e76b15a9ab1eaa06c9035b3683ed34d7ec772fa917f0aaf69f56738c793cb8f311592dc4a186d8acb5b9cddc7b7b3c80fa47acc8b95e1e5864ecde270c7aaaa681dadab45f598aa80fb0ee9ab3eff22129c14f0dd5de47fb871f6c5)))))))))
  exact ⟨chunk_11, chunk_12, chunk_13, chunk_14, chunk_15, chunk_16, chunk_17, chunk_18, chunk_19, chunk_20⟩

private theorem chunk_11 : ClosedState (140 - 7) 279 (0x50001100002000400000000000000000000000, 0x1404040005e94044004000000000000000000000) := chunks1.1
private theorem chunk_12 : ClosedState (140 - 7) 279 (0x50001100000000400000000000000000000000, 0x1404040005494044000000000000000000000000) := chunks1.2.1
private theorem chunk_13 : ClosedState (140 - 7) 279 (0x50001102000100040000000000000000000000, 0x1404046005414044400000000000000000000000) := chunks1.2.2.1
private theorem chunk_14 : ClosedState (140 - 7) 279 (0x50001100000100040000000000000000000000, 0x1404046007414044400000000000000000000000) := chunks1.2.2.2.1
private theorem chunk_15 : ClosedState (140 - 7) 279 (0x50001102000100000400000000000000000000, 0x1404046005414044440000000000000000000000) := chunks1.2.2.2.2.1
private theorem chunk_16 : ClosedState (140 - 7) 279 (0x50001100000100000400000000000000000000, 0x1404046007414044440000000000000000000000) := chunks1.2.2.2.2.2.1
private theorem chunk_17 : ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x41404044007414044440400000000040000000000) := chunks1.2.2.2.2.2.2.1
private theorem chunk_18 : ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x41404044005414044440400000000000000000000) := chunks1.2.2.2.2.2.2.2.1
private theorem chunk_19 : ClosedState (140 - 7) 279 (0x50001100000100000000000000000000000000, 0x1404040005414044400000000000000000000000) := chunks1.2.2.2.2.2.2.2.2.1
private theorem chunk_20 : ClosedState (140 - 7) 279 (0x50001140800010000000000000000000000000, 0x41404044005414144400000000000000000000000) := chunks1.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks2 :
    (ClosedState (140 - 7) 279 (0x50001140000010000000000000000000000000, 0x1404044005414144400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000010040000000000000000000000, 0x1404044245414144400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000010000400000000000000000000, 0x140404404561c144440000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000010000400000000000000000000, 0x1404044045414144440000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000010000000000000000000000000, 0x1404044045414144440400000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000010000000000000000000000000, 0x1404040005414144400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001140000001000000000000000000000000, 0x1000000000001404044005414154400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100002001000400000000000000000000, 0x401000000000001404046045414154440000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000001000000000000000000000000, 0x401000000000001404044045414154440000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000001000000000000000000000000, 0x1000000000001404040005414154400000000000000000000000)) := by
  have chunk_21 : ClosedState (140 - 7) 279 (0x50001140000010000000000000000000000000, 0x1404044005414144400000000000000000000000) :=
    (br 119
    (br 162
    (br 135
    (pk 1 0 0x23)
    (br 151
    (pk 9 24 0x9056b3cc0e2a93f8c6e63c358a7500758aeef09619ea688f4d8cc49c571f6539b61551b788f9cdab5b1ba722dd87ea4da7b2684e7824aee5695fb17b5ceaef1f8a9560f36b1c290bc388c466a9f04abcf72a896ce1eb3c06e9ba770e9a026d61b1dcc0b53541f3a23ac1fe9c8cde6d88b3e67f0e155926f371b61ce1a6f19b396d54fb5d9c7473f599ed6e1ee65e4de538386ad370ed9b4d19b2b81a6703af237d5bf9de570f4a5de626dacc9c274edbc0949dd668a9cf8c369f6e9deed536dfb6b2bb8bb5ce5de4568afd158a676aba736dfb3187c1b525276333aba6dcc1e8e6d513f44426291e85f4b5618aee8eaca74cd71d68fe1c08bf7d13a3aa0f758fb4dc905a9b936cf2df4f337d7534e0f85e55bf2d9e507deed5e1c35b152272cd57b8dd62eac8cd76d835e8b39acfd9ab876f7f2e65211e55c28b)
    (pk 8 35 0x5b09d8ce93b2af58dc22d39f0bf6a7535bd839a1acc78f69ec6fae1f3a23366db394ebb85e15a4e52e53deb2dd6603ee89bd7736ca71f64ef6b7919dacaeaf0fb07d012ae7cf6c34ef583cd6cfce32b59ec4a62578f4d6ce538b737634f1bd1afc8de69d71f327194e4f13d5cd6e5bbcab850fffb6a81a22598b9172dd22051f6d5aedc3957dfd13960abef3aeb029496f3e4fc0cd6b60ba3d8ce1d5e9ae71f82acfdf0f3fac7ee721a2cda530a6b3a6f648441e2ae78fe2bcceb312097b154da3abce1)))
    chunk_20)
    (br 109
    (br 133
    (pk 7 21 0x26b240d1acd699e606dd23136b62acfcf61d0f14a6964559b96e6bfc9ac940f83e4edac14469d65269503c8d0b66aa3d9dc39a665393daa2d0350d1f50fcedac5803acca56aa3df91b91858e978ab75)
    (br 131
    (br 78
    (pk 6 20 0x3ac3ac1e695581f1c8eaf00de4cf257af2b56d40e5b91dfa55403a616f1a25163ffe401f9f2c87ee923ebb4c2e34670f5d2bcf621b6a253997b0d)
    (br 58
    (pk 7 27 0x1bf9cd5acdce6e37e795e37d8a6b3b9ef0f872df1a57268b7868e871bab1dc1eb36b9173173873da80f879355c3038b5d2ac61cd3a3fb9cfc07feab936aabfe73e79a8fe2970d39e2f98b49a8dc16376f14a68ff3917bfe3bad846f072bb38c46f3faacfb)
    (br 26
    (pk 8 28 0x1fd3e3a69bd3aa3ec35d559491a50147ceaad7a29d31b406e65ede456686f55d98a496aad146f7793c45d3aaa5e83bc3aad0fe12f455a66e67ab935a687d666f2acf62afbc592ed3695e4c69d768b573278f5ee731bcb32366a91b8ab16c27b724f8552e23c94d2c40e01f05c774ebd6a95a559ab7b40b35755449e47727f0caf599ecf453555491297d37b6a375b86935128d3aeeab610b156166e1bc3e6715519d3f1a7b03964696f33e7d3b471bd150b51d79c93c2c4315515931555338e6872f374feffbddac74aecf5d9cb9cd4354f153795a73dbf2cad423dbe90e5798ac5038dc4b0d)
    (br 194
    (pk 8 27 0x3dd5bb645d86bd7fc8a0e6b776d8603e4f1e9d353aaddbda87d49b5522d63ba69b45fae72cde793e734ace35cd020f73c776192e74ce4f5ea92219cb2c8063e2d89b9a1e1a55ef6f236dd356c34d2f75d9966a40937280f9343dce4569bfe5e813503e9300fd7f99e9a2f8e5d86857cf2520f9cb0cded35d7fdaa5769b3290d48d0143ae6ded150436870d6fafd12adccf2ddec35179da776cde0f7fd7a6d2936f3d35fd5625fd5bb612eccdb372b5)
    (pk 9 33 0x8d617b81cf725fe6a916103e61da9b60ec6c5f3d896fee1d51059bb0caf0d75c0ec767aac7baac59d4ae259b60bfcaf61aeeb36f11b5fe972ba440a069b6722d9e4d9d5777fc35d7e8aa26d6eaf47face68026a72dff30b79b625aa2d75995e0bfc973726ceac36ad750e2eb79f65d0f34b4479731e9bd479499fa4d2742b77b51e6565ab18babcdaeb1d5caacad477e700f95500a3bbf9e691e4f2336756fa45cdb42fb56b35d1fee73983a3f3bb0b6a7570e6d877e721c04e77458657ed89e43c99b1cd0bebab3aaa26b492f8d45e4b08095dace7bd42f877d58ff12d9c7f738d599c58feb71d409349455f38fe732b5155002c32493af457b6aa9a91dbc0e3fe1a14b58fe6bfbb5af6915a404773559b0b8719bbc807ce53477b1405eb36bfed20275079ab4c7e6db083ffdf5d86e1d74ce7eed4f387c33b0f44a5bf423c66ce52d4564b71ccce1bc3486c3eb3351fe558fb2378758a59)))))
    (br 115
    (pk 7 28 0x163f4fed550d5e455ab3db0f4ccaa3c6503c057f97e8cbfdced722e57879618f5ab3d80936774cd42916ef0986aae2b994749b9f1941cc403ab848ebf2e70b3e88dbc7bbf92c71fd3e179e4f9dd74da94784c6ab31beb)
    (br 123
    (pk 9 30 0x1adaaaac4a87c55c6a1696e2af6a51ece2dcaa95a8e5e869a686466daccf32b84c977e4db74ed359a69add4ee6b8de8695eab129e69a2335738466b352dc1d7e9278f64ae71effe64fecf8d33e8d368fa7538779b6a1aa343f74869b50bcf6ab0bd5d9e6f962aa6bab54d48887d5ff50b4149bca0d4030347755a1f1fc2604cfc79abb4c5e79ac13c22ac097a25784c6a79acc454b8b200f84aac94731557fe7c33a32b211eb8fcaf5556d47343eff99cff3966f5727c0aa4466e6acdb679bcb6bb992a54981a69f4ec6c2ff8bd030fe75e8eb8ab6b928d35bae6c69742fa5aba73ccdeae12d98ff162b833e7f5d5c95ff23911fcd7054fa4551618b334a3c9acfcf1c014262d6691611b8c569a44132dbed632293606b08bc059a0d54c0c8b8a75c7fb9d67f941f4673965861fe6accfa3ba7c46c69aae4feb5d07)
    (pk 9 29 0x2ee572e6b3635ea0b462b0d85ee46b28fc8a068132a0a8143631eaf67c955612fe4e58e6daaf26f4698784e89f8f495d11ed5e466c25e2e08d573e4b5552bdb57e47585771f99d0f9feae32a347a126f1b525b331634b8b7b98b114329572ebb5dd66bd7b8781ac209cd0266d459c8ff378e95cbc9f53e251641c36aab194d40d1b81c3c5904c8a2ad544bce1950f9a875d46e2c858953e558f42506a90767d841d3afb98d673eab116a34cf3ee8af2ae25e7e1f0267d1ab0993e75628acb9fd78aeaf39cdc7f07024f807dc39ef858d07c0d1591cd77338780f462b2c21edcc58fc3e9f91674557628461e5d9955d62c0c2367c07c3cff1888c55845de439bdc55951fb1918acb948dbb0a8b450e69f0b42d1a76b545a9688603ef705308fe686d9776d8cae620e01cd47d81e1370ed54ab3df385ba32bd864bf3a7cab035eea43f83bdc134f8caae2c8a88c35071f7b60ecfa5d8459394d73886ab0b3cac6611ce6b2e371fe9ac62c9fb9aee1a154ab028e8fc351f9ed2ece4bc0cc3ce156693503523f838b3739ee7d344874dc0e9c75d6b)))))
    (br 159
    (br 115
    (pk 9 35 0x637eb5aefcc00ddf9cf8e6cd48474f9e781c323e6c71685c5a9f235d63e700c07c8b6e61cce9ca5dcdc695a8cf6f0f0cc7c4263daac50eef3599ca29979aa5a4294ce58c425922dbaf25a0e63a454e6c7f8d014342a4207d31eba4ad57464e6c4877853fac56791a3efe7f90a84c570acb8fb03c0f3e3b8ade345c3877853f8e4c5863c734b459010595c1e132a81e7e54b0558d7f29637bf8b3b51d17f7433519e7c12d7f356b81ddfd170e3fdced6c6bbacd86ba9f296bbb5378481f13e1e5646534cfc955fd8dded6ba56a625547d94b3fb55108fee8c6a7dad66ba0795931d583537c729c340f19575ac7e2a536301b2e696f31f0e5a729c9f070c597f8ee4f8557f328ee12d6742ac34c6f966b1d598628a74692ffa5eac8ecea881a67dd4f9a875de06a7c8b91bc5cc962e3edc3accee7cda654fc8398d1e0d45a5fe120d6353e632d25f6a0ff5e79923810ce1af45c3acd86d78e07f3a7c05925b378eb4b3dea1313e2b11e51f8c0e624bfe3e4fea8fb14d8c7db55c87638649608f0f7e58771a94cdeffcd97705a3159ea2a9d434e5a39ac767c2aaf40813ef1f3779dd1dbe8267e1dca4c26fec6bb0aa409e1)
    (pk 9 32 0x6aef229fc5e5bc7f098dff9352dd03738b2547d074f80b1bfe3b82c56ab5d7b95da4aa0a4d4df1c5e82c246e76b2ba8f1df9b01c6702c1d86d5aeb9c1e5398e2f97462a6c07572acd46fd25514983a5c8bb9d555b51661ac285530ae4b3cc7704dac485500c78d1deae2112bf57a0f3f80b58ad3ef71d3cc078e03b48ee2b10a342a341336dd87456733595f3c53ca471bdaa57cf32f57cc2dc8efe72c05ceba571081ca47fb4a0982ff6aafc8ffbf8840eb361956470b338e8eeb315b0cab315246a6c7f95d765feb14c51506b1a1d0ecb57aa47facd515d34f39f952ce5951f4e7155586b8cb3634dbcc195d8d2b83ce4ab152c832573ff2cf85296c6aed05a4540fcd83f8caee131acf1f8e88673017930ab0d6d496f362b0591aba67678fd4abfc420f7932fad2071fd5c578685e1301e53f4a8f3558abc6318263aa45656a571f5cd83ce5760743454b21cc8d32a5aa497a5523678e8ad48a99f8cfd05cab7362a593bf48f30772c3149fbcba219b3516417fb55736b15f94d969c320f30ce8448ad2ba7f2bb3c550115dcc27cab1ddcdbf2ffefd919fd4826cf5dba83bf28ee1d3))
    (br 99
    (pk 9 37 0x7e4add300f570ebf8ac7fb0c0696e2862c563a059cb73a385aa49ec431fee1d860fd1a90ddab0d970a5fc57168257f6c35f705b1717a3517ab2ec1ffaba3de60b2b9563a03e72caf159ee99bceb1c47e6db51f5fa7f6ba982b54daf3b45a0b96e55c289404698ae1657b566d14b96868096f2e3e82679bfe23f2623bd1f949b99d6396cde53073f20d41daeb37e9bc131ebdc732295c4bbf827a71c7d3f30a7e4ee3cbe6c58b1c850ba0cecb981c9df36560dc4be99150b1dfca6b1575561be14b739bd3039fe1d3a8aba3c1369bbf9c2352b9dd89404aa0562943fdb34cf4b984e39d45e5b0f7bc52f62e617071577658b1691e76737050a8e7c2ef7a4d9d4222f1d10957a6b9b875d429c8fca6029f5d9910a7360e56736ae79a761609a7817997fca44a07473a8fa9f73609bdd848dedde6d4f759dfea0594de4cca0f52724f2dc4a754f95603f3)
    (br 84
    (pk 8 29 0xae27f62d4cae0f1a82ceb0cec3be76a639a589fb6d0dd6e4ec761a2e8901716a6450e99c771ae495caa292b9151c6b0447ca7be7c52fda5a0f36a7cc62d1ce6b9f0aa779b31cf2b437b3728d79ec23a6dbb358442c9b2b8772ab0a2d10c1e3ab38d13b2aa14b72b5d13f9588f2e72dac8a074fa2d0ab76c2477b077bb53b99ce0f558675253093a96e7a01d5c264b93f1695a83c77e6f5)
    (pk 9 34 0x1d63f78fc1e85311d7b8852b23bb67512f1dff4cad01dedfb0acff9b598d39f1dc22ef7ecea3d8d338ce017bfa22cba75e8fc73035ae45cea6a03adb9d757713b0d358aff3b6742c70340f075dc772b47efd96c58238dac2a80f679d9c9a45776b5d15a987f1fe34f616bb95aba3f7ed0ad7dee6ca60327cefe743e538ee06aeeb37ec7e5b428ad74497522477f55816338fdffbdad0a2b29f282b8e3503a44eaef5dcce7b72ae94cb6e73142b584c101c7256558edd8059a923cdcc406e481136ca7d339bf92fde16a96a6db940de89f645dff6bb9cc5d7a850900735e89176bb9c1ebd5e40d2ac71fe447e5b4f9d576fdb18eb584c5def728aa1dbbd20fe3ad7034130b8f3b00d760f1fa15fb4896c8ea6c6bae52acead6d2139e057a722bb0b03a78057ef5fcceff5))))))
  have chunk_22 : ClosedState (140 - 7) 279 (0x50001100000010040000000000000000000000, 0x1404044245414144400000000000000000000000) :=
    (br 159
    (br 115
    (br 226
    (pk 7 21 0x3c8fc2c2d43da807e7c2200cfda50795c131d154643390a730d8fc746ba40f3d4fc747dbc9243a12ded90fb5674fbd78de1722e63fa4107a14a8230f6f03ceaa1a8f434ad05c31e96b4c3b060e3bcbb1d4b47dbc924d272f9b9c926152d03eaa3785a1718ce37b948b4ee730a03e975e4efda90b3e19c2c75c5d49858f8e43c9f1ae31f911ee2ebc8e72d1cfccef97fa9)
    (pk 9 33 0xb35eb07aa25361a17c7d864f4168c57cf6befa2e18ef80fba23983d7b46f9ad2cf98fb29c29a6f702806cf09ef0c70f185345cff0feee1785ca58c4eece1e96cc49b77bf4a8df4340d311d329c98657aa3fc3bf781d8d773382e572a80b7477c3e38777f30c1e88ba9bddf31072e5e67bdcc91b2ff2bfcf745cb3be0b35c1b1be6625346f283147db8b87dc745c64593f9b58d45f1dd5103e7b8aa8e173526c7f8f2418bd32ef428adca5e126708b181e557ce7da41a8770d65d1725e962c45fdc29ed54b5dcfe734f9aee70b47633fc294b67117c24b8e8ff6325d8f9cce9f0ce1435898cd2854feafcd480be1dcae3afd3216a88e8d2cd4837f616f7e58ae3482fa5abcbbda50f2fd4b8e98b4c7a2c123ec6a82cf17af23d4fb4e382f8e7459dab2dbdc75fc0b0f45c2604af42f8f792d85f8c5916dad3e2ab486746069362f8e19f71ce65a54b4723154a5939e22e74eddef8c0f2b84475eecf6372b0c2d3a95314a5c5255653501b2f078e8aa3ecca63167b992f31c167bf4ed26553047b3874a9a98dfc17f799c8e2cff2d029de8e8f994420f393f99dcad30284b4a6ec542dd))
    (br 117
    (pk 8 25 0x76c67ef1dfdb53ae8969f3498978b26fef8d4a733826726d3ac698aa1a8f1cc7e2b03b4c119c3c038c9c9bf2d2b3fb6d276d4b08b209c723950e65d52c3cef9cb1cef52c8a72a8642d2059cd49d16baeec345f544bcfbbb625aeac51fe7459e5fe0b158e9dc2f3ab4a3884a67cf41b27c6d63587948a3994e4f99c3cc906453699550d0d33aed89c8aa729fa386d7943c2e524a9e4c1da7f4174d6f23fdd14f8797fc5e644d99c7fac5614fc73a8e603f4a54ba671b7f11cbca48fded28367b08af1855bff3)
    (br 133
    (pk 4 12 0x362f5da083c9a83d77029199ca69f63)
    (br 135
    (pk 0 0 0x0)
    (br 93
    (pk 7 20 0x1ff357794c85fdfd6fd77e79b4a88b0d62f9bcd54ee72b383779324691687957f95c57bd7aa3cff8bc2f58165d3a2911664e4d57a21cee19fd016640ac336f7f243222ffa2f04d577e906c2669c607d8b352299cdb0c92c36a6736993539c97de12d2099541b154a5aa2a110937c9767af4de5e2a523ab383ccb1cf9ae1102b55ff36c8d62aa27b9cddb04cce9f7f)
    (br 113
    (br 165
    (pk 6 15 0x3bdd3a9b7e1a363a55179a80e8c36da59f76ee1567c0b12efb14286aba52fe34dd3f86eedca2b)
    (br 162
    (pk 5 15 0x315adff33a7c45ff43518ac50abb82ef2d26ba15fc6c6917de1115)
    (br 147
    (pk 7 31 0xab0d10c0a2f151cf5e4ea0b8459206dd5dd0a2e85535f748a140a5d3a81c75168c85cf1599fac35232f21a22c3de521b6cd89662e1126c0e6d4be06b247db0dfa6a3ba457933caa2542976ee2b3395c2ccfbd32154d664a84b0c8cfde6a855eaee570d70c22d6c22f39c1452c412c5af50abb8bc22559e3baa1ef74ea3b9a95c7302b4a15763a2f617f)
    (pk 9 27 0x6bb4b66c4253f79c94a14c5aa3fcf00a2f1b7ff5b24ba8529cc49b72ba2cebc8de8d7a6a80e56a5d048d76de2a5255043cf3b975fc74220839e6bac03428fb45f58a0ed979aeb58a6d42f29ee772918a0f1033bb795c6ab96712c19cbffe155046fcf17dd29c77612eeae85ef14ebd7fd8473378c5428eefe3fb54ae2fbc9be33c74be7c4b25cab6a0bc1cd2ed5dee8aaab0c358d0bc17dadf96bd670bdfff4c85405368e9bf54f7ef0f2314097a5d577ffcd512815ff6199cda52c4ef8525ee85e209afff59c92eedbf5ce4693af67695510d589ffba61936d75dbc8eab1579339cbdf5877851b35c1e417cf7bafe462cbc9ab3e76fbc3216ffb579c687a55d27f585ede7bbf9582ab6bfa2afcb6fb5c672ba35ae1de159e7bd8612c7929cd7770deedb252fcad2b142c5e46821b2ee5529dbf742476bdebbac56b1dda5bc9ad889))))
    (pk 8 30 0x5d1ff0d38b35611f91bf474532b131ee44b1a54d931c4b4d74a206ff8c755737d8fa2672a84836121314d2f478eb3e23b3e4bf6726fcb29b09186aafc7b0d7a1e47e40eebfe6902aaeb69db5c909632fdd2352ec76d1dd847fde473bc485cd38c561b4f75a5fa576115b18d855338dad2363b8cbf413165d86dfcbbd68b5bc6f820dba65c2cbc6f1be38037f58ad5a2d29b08de36310b9a5650aa8c34f478bdac1e546fe5)))))))
    (br 99
    (br 169
    (pk 8 23 0xe3d06aabb63e87bde38cea443a615c1a1437d5517a842cabef01a7a07bbd03178f5050b479a7492d82b50894aa3f2da7b5aec1149e6e2dca570aa570390617fd0786d9a1c1dd02e93d62b4553d36bfe8fa3a9bd4bbf988e7483154aea66fa787ffa7f4b5de1542cf441a962f2b9fc58fc8453a6293da0c9e1e238b08a7c5ee9cb66f7ea2d50bbca612fd98a160b5bd448b4a2de4d3ea126fe73b)
    (pk 9 32 0xf720c5b549b537a86c0acde0c9e1b2a82612298bdff1fa3e8be9684a7dfb617a86f5987bc32178b526bd27b08adea1b04d4b2ebbc7b12bd26ffed505954a6099e5c194b0bd43615677ce299a219257edbc14a9bd437be1e07b08aa29cee5cef154f2c2ca6a5a5cffab4ef0b8385e058af9c41e14da9ba2e532a4417ff136552b89132243589333ef53a0565514dde9b076d07e856b9dfcc02cdd4c550905b5fcd3e96cecaef519128641caabfaef05bfad82dac5efd96c5635c18bc754c1302ccabbd51f0d856f512bf7def9855a59e87f3a573142a45cabb826c2117fd3e05caa5b0da76f547cdaf9bbc7b761bf2e1bef6640e9681a9d8ac228f994dc5936f266702221168f82676cacbc3d51fde4f3106f0be7a67ecc455190171682d708bfe7b36a9b7bbb7a633c2b5879059fec313b698b7a9d34dde5648ba8a67e73e11bd3b0995c630f9fc091fe853436a936d71aaf5acea5be7155db76e2b3f95def3e37ddc7))
    (br 91
    (pk 5 17 0xfd9567d4795a968479c8958456d28456115a929736a99cdd8560e8f9fd1dea4f)
    (br 135
    (pk 0 0 0x0)
    (br 84
    (pk 8 31 0x40c09976dd2c67bef5dc9e0e7f3487bdcd25e154948f847e2916d603a38ea9a2d14cac5d47555ef1fac504d42c914f1b09fdac4af71d159b47b7656b3df372a350a0aa24fe08916b24f79f8e0aa8b3fad84a92b824c91674049d8e16451f9fce41dc91438682acb94fec53058a67639fcae1a7018a4ce2f9f25c53df1693fa52793e856945e27f24f9492e551d2da1f088a4acaefd34bfe78d3fbd62e95c571d16a8f77b0a14fea49c8c6a6ef50b3d47a34530a299dd269d64fbb05fce76559760555d1d447ed586ecc645526972df2478f2eb5c2a99773e3274ab82af78881faaf48aac22b74e2507890a7bd16ffc555530709b53163394ceb94d3f383)
    (pk 8 33 0x1a73b07f3165d920b06bc98fc0e5d14ece56a147ef27de62e33cf8f6ea1ebbd1f76ed29d50a9f4bb940e5616467973aa15db1f96e060bcf2e92818a223fddefe75691283d7e6765595a753d82e0f0345b24d32b3d7838756c9de787ff932a9771c777b24ad3681aa4cc5dca2573c77fd0a0de762bf75e8fcb6c6751d2ac770583826a1c233ddb5a0c618e0b03d923ba068b5ab05d9d779da8456d6bb1de0f8c8f9e2163b1d240783c88cebb9e8bb852ecaa0ab76e60c5d2a92b954c1b576a629f7c19ed3e3afdb5b09fc7a5de79de22d25b47019de0b07b93fb4da53cd28e24419fbfe12c7f3))))))
  have chunk_23 : ClosedState (140 - 7) 279 (0x50001100000010000400000000000000000000, 0x140404404561c144440000000000000000000000) :=
    (br 113
    (br 84
    (br 131
    (pk 8 27 0xa17eb09d4ad679088bd74c2fe1fabaf549acc615ee7bdd74fe2f1b95d66cf3ac3f1bddc721ff297a57bb9fc75da8fffa3dc9d2e72f38bcf7752a6d1600d779f3942cf4e52b00667ddd485512539ca520508b0af4aee8b0c4b2eb7e7c3a16773bf6ad5471e2bce9f6240f5415fe95c7262ca7b31d479f794845aad65761bb93eff342aa6a99d15dca3d5a111501ae4e5913fe24bba99ca2b9a4dd66b59b7d4e0bfd1b5cf61bbe2778d0d3eb3277bb594e12537b0f79e4ba7f4a2a07fb98a356607958ad00d768fb24a92d2970beee8d1da4cd2ab977c23bcfcaeed936f715bab229e48f617b69da4433d1df9f34bbb3f887a798ee97538360f156926c37bbbbc2af624e2cf5d1d2b8cf1dda65d667e616786c48033de533)
    (br 121
    (pk 7 31 0x2c1d668d95c3f3b8dcd542116111537f51f01a5497bb1d26958541b779aa99d575db54477291a95da547dd8e8448a9ab3057ded581b7d3e098a654a1124b82a5a158b2ef3d1856092a96810069726b95d809df42a73d8a11a8dc063a575241ed2d282e509faa25449c535685386ea94e07890d4080b890b38dec2b299e824261594daa54cdf3)
    (pk 9 30 0x59a81af76b61271b10ca715a3ea4d495d80b3c8ca6bd37f5886a4b6a6d9aa4c531e78d3e7504dff2be7b08dc74fe29811b6841b2b2fa1a952ea304e8fb6ac2336b36c6cda462a2d882c6d524ad9fde29cbea1a97058dbd83f461d59330937b7e80bc9ba2529a2a6d05f7890c755842dd10affdfa5300d76efe271008df283f0b1d759fd9e36bb2991b8ddc43a1ada8a94dc79e58df1abf44e9b67c4430104906d0e53988ad1689c0305c54439597172808a75f4868b914ddf4910ee217aa853de2f19b9406355a6b298dce5aa18d406c862f9a7e6d52634e22a30674784c39531b44cb8ef330b1d7e9fdaca61b7b2688d4eec3f3585cb95d2f9cecf0df7aed1693977c43189e5dc4cde4dfa7f1e9ca689a7e37ca31a6886a3dc79fd4daab35dcad0b3d84869c9dc5e59de533d89dc5ff14c6c0e9348632f342dcbf3)))
    (br 133
    (pk 4 10 0x2a54a6bb017fd2d422854fb4cd)
    (br 119
    (pk 9 32 0x18b8d4a75dd47a843537648557b1791813af3c62fae1384c040233a5aa0b7f095342f19bea609192ddaa02d6561f924ef84c7a5750aa2eda34034fb8bb5c11869e602373547c167fb08acdf538d84a53b4b58901b0065535df29d84dabb16f1f1fe02d23f530fce3f7ca1c6c2535d9b50d6a98caca1128273ca6da9e9bea737c038f9fd181380c9a7e571b9be2ca726e49a8fe273d47c24c8362ac89e45397dc780df6aa20923fd3e45bc7c377c1b5f45b9e89c131143df7166df681a8be29d9f2fb09424a1261fe90494b42e241265ed8847d9e4abb36b480b133da44423d8ca704c035ddca47ccf116edf07894dfe2e729da52e6fb9673818511402ff6aaaa98ba3aa6561d9a22b4bf7d3e0685f34bb438569d9714c3c10ab41e97158bc23d4946034562f4d0795db53d1885e6759347e2f612283e5a3431563e191ebb6d6970fc3cae2417770c63e0f1e8caed49e20254050279e0273e5dca852b8dd66678b469499617b9ed8d3452d13949710b9b4e36a2b491a7a3fef)
    (br 147
    (pk 8 23 0x43457308ade70b6211b10bba238f7be7372dc5ba345f2baef0a18ef8782ca32a8f6463bb6c3fc36eca831efb135017ea350ae1d773fcd03c73bf48c2495622c97d08f214c42e1b46b96154d5dcae2f67914da8d633546c4a1abfb58081f0fe74f62a8fd42575dc0a6d0fed734587db0dfb9e8d320fca1321602c7cee89db7f6b87f770aa33fc297211b917de0c95c4a4bbfbed2a9ca358dded6238f808bcd51546c16c4da08bd9eb484de73aa16f9b4ea250bcadae2abb91934222cd62b36eab080f1)
    (br 161
    (pk 9 27 0xd4c5edee8d2b5fa6d4d1358aee217eb939603e8fbbc9c6c0d0ff3c4a3d0e5399a75d28f4da8d1b8da1b97395ed84df4da84fe355db7fdefbe0fe5d34db5d7988d47b62e39ef7fc7bce1fee5939907a64df9a5625cc86d77851fbca72f787a13f298ba3ecf369cfde0189584c85444ef9a0b8d2a3f852efd0341e3536a69349d9ee42f1962c7c417f11f9c6695cff8f2c54e47a75179be5900c9dc4e59a573209fbc263ede29a5677928e403128deb07a562f1290a08e1316b525db8f4ef8fa695029ed9e3f2b915187527d20d52f345612c2450895c368d12e4e2ac43fd02d26834db1224f499ecef46539541a8dcf3ef6482797151e9b67f38f06990ee1ed8bad8c2a85c372b26895acf63616749ce730a15460ab08159e5929d8c97ef2141a461977a6b92142e0190adb38fd3c41977d08dcdb06c26356bc687a36cd6126c2ae48a6961ac6228be342a85c4d3d631fb5dac8c17228aac2cf26c94fd1b62fd10f2c6c359a72dbed29155fe2aa1473c4da2b1282e2a77a3633da9)
    (pk 8 30 0xdc3c39df327b0906d49842e13dd837ac1395942b5f440dd1e07dca2b176e50ad75e826bbb1b4acf893494e3de0dba2bba7d75a4efc66d3db9c551d509fc6e120ef34ac4e7a72bbc36257441704e1a5998810fd34a852e4c5a5762aa338984aa6bbc1fc43679a857ac635468ac9ed7701fb306ee8367a573ff9ee89c49c34350f2862efa15d7bbb67fcf09dee75926b00dd6ffaeee89e6035e8b761b875d029361ecf9d0ab8c34a8ea8543cc42bfa712b3fcd06a3a9bc59267bcc56a71ee4eae7be1324f935ff6224679959aeefb47eaf4ccd4282e53b951432c6c94d779f87b04b12738f2e91c457decf2294ebb1fa32f))))))
    (br 99
    (pk 7 30 0x5e9b47a4aba0b98464b6726d5fba69cb2bc4b8b25e38e91a695cfed55b84a24e89582733ce7ba91629a91bf7032a8bc03e7d0fc66c41542aadd7712ddaf407dbe7b096b9f7a89727096b4fbfef267b291e8bc6ce41907a51fad1f05f7cb2ba12d430a19c4e5c7c343257e88061262d3e0cad885be46e3dfc71a5f936948a3329ef1772315a96f23811b6140ba9be60f)
    (br 86
    (pk 3 2 0xd32e46f1)
    (br 109
    (br 133
    (pk 0 0 0x0)
    (br 119
    (br 135
    (pk 3 3 0x7e8d857cb)
    (br 153
    (pk 8 27 0xde379f9d46f1f8796e5dc8cded6525baaaa3c31ed72ee46d6c62357e3c43745914cd3a8bb2f9f623d54f62ed0f787ba13fd2284ff6a6937aea962c9f868a4b76aa25229ec1e028682c3b9fb0dbc7a9fe887b2851b7aee8685b6ad596f6625f2865d9e2f3a8d3b6abaf0b631e95df905c7b6f216eb28f5bb10ef34f316405dfbe5d2da16bdc2d22576331c0cca0b797a4c4a7e726027b83584aa6b01128fb00ddf7385826037580d1b024ef9ed39f08fd889604f6a155e86f30f4fa6b2aa8142d6b530dacae46be914d67ec25216de0fb47f7c7)
    (pk 9 28 0xab9ed60681e63754206a060f5267fa882d5dad9acdaeec62c9d5d39f82d2e2a98eb919772b574ae4679a84551ad2c1fb7dd8751bdecaf2b8d9e6098dd7723c23a6b9f35ecc2a8773f04c6f161ad9b594b7f1f47f651a71d239a51e627a39d3ed6ab23960352dbe2296e7b7387bbe3a3feb35ab412606c4010061f347445f72bb1b781734d0cf64d95d03154741ec6126a3c2e04c03311d2316524874ae9786b08aeba3a1898a3a2f02f81af7233574464f4e3afe1be31647f877873f16e4a4b8a6f96d70267a4bd1ed3de268fdbdb53fbbcfa0d41aef1f49f57269793efe3a4dc21f494925e71c1a8b1dedeed96c6a374d86924934e8aa1bf2ea13f95cd5ca8e9f623d2687a2c3dcf1bd5c6e37f7935a18576f4d80da11eede746f679f8427d0f42b9566858e937c9b1059bcad5b0187bab51fbc551d5df099)))
    (pk 9 28 0x3a8e190c9cc709f70def3ba37cf87f479efc47a0ee16509b7104d8c24cbef49a3e17d02723b8dd66a4dbebd613ab88c9b40f1b6a9cb9730985be845dc747d66d5633a9c94a1687267dcae6a51eb73f894350ca5ccabe8647fd1efd4d10efaed54d3c4655992824cb421fefe3116e677c035b4f4582dee8c0cc752c2df4b5acaea10879ee226ca5142be96d449ce64baaa25b6bf38d91459b236795c086367f52454b9bc2aa966f47d106f1b73ac2cdf114cd25c4dbf4f646e25b2be4a3e04d95afa4a3da6cc9700d50cde4539327e4f6e51bf19369751ecf7105cae4bdd7ef98d342445018c92e86d43711e82e4a25cc825df29392cd8e46c2b3a4dea596403e5f2dbd66869f4584b914fe37717fdcbdd2dd2759f036e5c5cb6e9cdf26b932c63eb6a61a137d5c173f90f7872f4859c4c885ae0982e3e8a1170d09406094cf330d0364a2c136b90db3047e906cb72c9a4fee59ad77e5c46de5ef5)))
    (pk 8 26 0x155866f1a78ec6e53fa7ca4360da287a31e022114adcda0339f48d71c2637bc99e4cacf11c46f320327c7427770eb1b3c23c45622136c34a11549452cf10c530125b1cfe552281334e693a0fbba8c02566918f0aa64425b9f86f1ec71900d0d35f1ef01564dcaaef728ea9234e46450aaa5acfe7e679936b8b7b5ca13d0aa9240f80fdd639c3aac948aa156847534a12b779e3458788a6aa88d0f5557294e573f80ccf22c35bcd700346068bdaa886ef8d0af1d3426a59e99e3d713201f00dded621a9632da826baf493d1)))))
  have chunk_24 : ClosedState (140 - 7) 279 (0x50001100000010000400000000000000000000, 0x1404044045414144440000000000000000000000) :=
    (br 117
    (br 133
    (pk 2 1 0x17668b)
    (br 119
    (br 184
    (br 44
    (pk 8 27 0x1de3523d2e9ee8ff42d2870c22539e051d6d44e1b1bb097440de63f77e783c0a46ae8861246052590e20674ddf904e381fc470f1caca11aba852f24859eef475f2ca4a73485cc5c7185baab6a5d218568ab98b12f9e056d4746e678903584c3c454564504c7e0c1ae48bcba3a35355ef52d7332b0e78ac7e43841a2e6f6ddefa133cee77a0c5e3f5dcdc77e78ac1e9ac2ba2f165ad5a513a5e3e778bdbe994da215d7875d10d8ff0c09b5fc8387cf531a6529d4b4b43ae4bb62f67f7975be8840bf2438ad55321eb3c17418086c7e43b184f2fbef5)
    (br 24
    (pk 8 21 0x3285abb9ec5ce8483168703c9cd20401a1126c31286284ca90593ea6393e21e351451fa404424547d54ef2e78c65762747d1c8afc82e2a31e1a943dea700fa101e3c4e018e4f2c40d8b1fa38158652f57e4541776c8a971677c173ec6372368419e2fdb23458afc9e3c527bfc9db3edbe18c3e842c050e50bd48e7f909c7bd57d0dcc48729cbebbc3b992bdeadfe1c8e166903c48e377e5ea591142df913b0dbf2e228847e54df049a14f355437c84ff029ab2c6450c77c491ed29c439a9c3c183c5f5bf554137e58593701baf)
    (pk 9 34 0x1d61320df32752f9e37028acd2e10e897136a74e055d4546218db7704e387a2a0ba5c59a10dc8ae3e0c5099750a164b7d2ea8bb79ee884995dd76c21cbbb1c136b8dc8e8fbc3a907f3dab7584131d6b918bbb0c785a6fed506a43ac20a195a0b45e47157e4174befaee09b49143c46a13da0c97df155dcca77aefa5c5362872464628c77cfc62a590efb550dad4437e5ca6da3c7a3dc2d2ebe0db36e88fcad2961d787aaaa01b8f159513763be35a99e7bbe17f9b4e5f51a0371a2b1fa84eadf64b9683151ea93285e376ad35ad4ef123f0de971166952e631f14b483f116f9b51f10ca75d86c0d1585dd0ff6a19eca3f4772c7abb36d1e32a287d6929d5e158fcda99fbea110d4bfb5c4fdcd37c1a6fba92dc28fb112e472b5084826286e245690f1151a355d95ebb94e1bf108f77b951f4bc18c7f38c695ecd2878b2f505c23d4936859482cf49c151fd252ee529d8c872b45d22a1d4b7295b47924847908dac740c653e36c1dccbb87299396ecb46aefcf074f6531d84f71d1dc6e64134be2fa6a3118fd58339fa4ea19a114f06df06c2428609bbc64af1f67e1fb3d8d42218f61798fddbcf0dc09c33bab25f836f89338fb981)))
    (br 194
    (br 54
    (pk 8 22 0x3abbc244e5279e9a21f1842135d91ae657d510c5685a021d5259ab5d3ba31c5232df5cdfc3a32524637bb850bfbbc6eb3093271e8d8ebb0ac90a16a297335022bbf1e4743aaa8148d76b310dd16e655cc01816fa5a355d81442534b19e61dd3235187c7f6d8ca3e9636598a9748a5710c56812e8d9344bca3e0c8347c7aec67c772b7caec6756abf8d54b6210fbe29215cc05062191431e28484ac9fe2ff2ee5cec55084bdf523c8d21d777efa25de96098fec48fdb3b611bac31aafa5d1940caf6b521d495d99405c4422a0197028ff1ac325a3a322f6bf8432b2aadd2371b8c72cce342465dc928718641459370140447897451959aec04c5c74234521028b211e752bd2c49)
    (br 78
    (pk 4 8 0x22e6684aab74fe4391b5c59)
    (br 28
    (pk 7 23 0x1bea15d781ebe850ef849b5aa1cbe808267b0c829fd864546bf2baf6222908b2108479fd74beb8f3110f1a2cb55718e007c78c7896c6b0c7b13a0cc332d528409678cdfe2c43242651c795e8b8fb45f36d17f8aa5d1b74df2cd5532e2f55992d37472bd92fc8b218f6186586c4f66510949ded3f82e4ba291fbd75e8fe9)
    (br 74
    (pk 6 15 0x356b752cb211e7f3104c3342c36b8d543a85ad5ae9708f192846f8f06d148ed7e9ce9dc781750b0c8d8cb2f5ba50a97d1)
    (pk 9 32 0x2343a8586356bae8b98161915a5475e96886a4b95a4d592493d8dca5ad41dc8601a96b98bcd2692cab5493d32942679ba91f5548e578f2e61d32edb7b54245d86df4ff17397191ddee757ec6a09a47b7d42fa920beaa0ffd562ff173e3d17f9557f6466bc71a9c5c66ee70ead0778750ac68d2c7f812eeed70f27a371a9b5748aa5a850f1a1ba962b6faedb5eebca10d8451b2dd06020f12c13e3cbbaa43845a3cb7156b513b951aad05caab4b119febaf621150e0bc66aa864d71af1a3a6d9e87904dc43b671d1f05c54d204231e589150eb72ccc67fa877d03fe3ba26da1d66d5908c2f4bbb6b3153fd86831a80a8422b71922dcc0f366c304cfdd09b88e7437d7234ad424732357430bd0b549293db8848dcaf76c0639d543ae2ba8445bda1b3176aa6b1b7d057c9942872286cf76623f66b9a384c8fa84c804a1327b15ef07a018dc556e8d6f68bea294ddf8f2b2191a54a3b252f82f96919fe11e7a282f1ac646dccdedfc9ae21a1cae353a88a31e11f468575e76daec5fc5d0ffbb8f3d542d2b5cb2ee6f69bdb77139e9ecda8f80665154b9bdb4b599437315bc995a41a34083debc7aebc47821c56c6b8a92b742d02ea423e399f4215a283715c708f32027f21)))))
    (br 34
    (pk 6 23 0x12756c64f2c52e05f164d5c79b628724f371e4f26a9e82e97ba1af6c62bbae7be18597105c3d7101f61a5c491f9158cdca14b511e1176b91d09ffbeb987fbfaee8d69)
    (br 151
    (pk 8 24 0x17da9360521cfe8c50f8f631ed02c35f68b2d54dcbeac56195550d4d544f329cd48d435171f4450b10d7f8d2dda48b8158613117570d697d10131a81f31598ae5aaef441ec22b71e2cacc7db870ddfd740be1a84c887ae8ecd80d3f87a6ebacf4658a137da7ec96a6ac27f04d862f1bbcc3dea297c065a83c56520570e7f61824dd1bb8fed8c718f3744fec73432b315f13dcffdf01103e3f8b7166eedf44da8ff5736bcebd666f6eaa2b3158aba4b)
    (pk 9 27 0xb738d8a711a8b229abe9c1bb11b0dd8c171ebb67980fa92e3ee8478b2e8a5f7c6ac5776bb7d2bc23c9b7932fac312c1342f808dd8cfc43e94687437bac2d72b4e2b203e25826bb8fd1a0bd3c38a58b0794e6f9a98ed40b3bb3c56572bc8d773fcb367859eadc386f7437799aac77cdf154d87ae89384f86e222f1f08f163fc25841537bb990326e2b13f446b731be99308524e049903ca2b679737b2e78c32a7e8803e8729c3c81a492b99ab5d74161ea5dc4d5cf3267d263d95864f624628a090231c7be3119fd8c4df123fd18ad0d401e7985d4c224c8fca4ecccf83e1b959ec8afdb191f7d084bea892fd0ba720fb67ed771591ff0efb5be3ef45f9313b67f95e64ead2ba46fe7ec7eb980ba23abb973d76376cfe7eee863ab012bb0d74bea1aeda35b5088fda5734b53f9acd)))))
    (br 161
    (pk 9 30 0x1de6d1b1506c572e61b952e65947d129c7f9d179b3e38d5adcac24430f4da64df0677c9c840befba37a27b2293b1b4aa41547c0f971e9b417df7da2cccadc190f51fcac616ee5849b99caca526ac54644377e22332e90c8249c9be726575ee12d3ca2b4ac356d0deeecf77914ae7f1fb54f61b83006e886d1ac6650f3dfaff76caffd70f6ea5a854eae8d5538bbf48729cbeb7f6a0cbb7d17f0ea726117b8eef32358abd1d1f896c36b9fe1ab0dc3b7cfe9b0d61b3447c3d730a8d8322867ec19c82a2871c03e17c26577aaa93bf21172bed32b6a72d063ab0b8741afac6d28f4560b91f88172aa45dce43dfa651551d5554b77cb9c3b6a419510c7a2f5cd2faa88d01a3ae6d55752d0068df69c794e30647972e6fc956d484321e6a4350f75108ee1dcac8b241eaa09bf33451ee55ccca21c064e72f1e13ed4e5b54c5752e8323cf22935c749be8fb61ae8a95a7633a8b2969cbbc3cc331a3fd8607c273bbf6ba2a5398d0a6bf731e05c4ef61517d2715bc45093914251d555b554413778c94e464221dc498f61a17c6ed5a3bb6a88fb354d869ca9725c6dfaef3d9c99c8560d8d925d793948f4bafcfdfe7)
    (pk 9 29 0x1d7fc3b856734df570ecf8f3cf3a8dc62b25426456fdaecfffa9cfde611d0115f115a1935a59923ba846e314fcba3aa12b915478fd9229f7df977b182e2be7a7caa192a04d2d2fa3fc01f2709cb2f30b33e3147ac6138e95cb767ba2df63159fd362eb9c3d840f0b96efc9d17f25fe4b04d3f34d7e31ce774542c209c34270b2548fde8c32c28ef64dd2054eb09d79d42ef33c15cd26e0c227f1ba84c95c3ae7816495ef51773a1a9fccadcb98ca69f8576604950b80ff8f339ee56a8141edf0dbf207ab8ae24fce4bbc1718fa8dcdccb5525f8d096b87fbacf9c7a6d76190f27ffe2381f1eda59ef424fd8a526448f346186b125daa1bdf30cfc323a9a1bb9adc17d333e9a5ceedaaa85ce1e90cb23a8f30f1eaedea1b5435ddcac6ef1fb249f4d67dcdaa2b893d9093974fe0272c705d4e06b3e85aedacdce114ab9c967f8e0784d9215376303e68fcdadd15c159e12539d5428346599662cd6e6e2de3b1cbee720f6ad531ddcc6f329c97c26479693e8e6508b0dbe09a0d8cea0a11c656e830289c048d8d775dd9fb80256cfa13a232cf4f95abbaec8c33340ac68fca679af104bc1f29d5d7ec171fbbcae7f50e92f))))
    (br 111
    (br 119
    (br 135
    (pk 2 1 0x11eb)
    (br 54
    (pk 8 23 0x7931a8dc23ccf0d5c7a935dc0a3721c37c3d1192e8f7a333cf63699158478b8333c6a370b2310b5c9cd70b8460256a4c4ecf2a9b5012dc5b91b0a026f1ce8cd0584a71f0a7b2dc063a47a6a0d423a1310e1aed7882badc42ef6a93b88b72b38d085905f060224c43adce2133b71120dff3c836f284fe2c95409fb7154f79e8b3e3a2a61159a386e132ecf8ac5327cad1c9f4db8a2e47154fd37199e165085b3d51e2efc30895d1a8559886068144b4d2db09862cc9425511a98ffdb2bc7b287582fbd660513eb88cd75ba92e2c71ce2465b08934c847ddcff)
    (br 84
    (pk 7 17 0x15453c69a8f8b36271eaac86e6b232b84e38f6643750a3f1319d07d4755916710b6d1565de2b15515de7f8e2797c467f8f76a11f4ee8d442cd8b20cfdacad5dc41a32186417451c76bf68f6040638e11b4aa3d0b3d95)
    (pk 9 31 0x46b0caf50aa2df5bdaef6aabb9ae3daab23e91c45559538e8ac554b2396413eba68e95aed95e8ebb9fe5dd42377983746d54099e86d09c69a44eca32d5536ad5907aab3bda2c8e8a90fc787ee264cf09e38dcaecf0344a8f89f5cf6fd91f5859c6578af772d8ae6a830276600ce91e699e22b70ad72caa47154a85b95b1b3c8d11f86055972c6e11ec34d3febc700acf088d587aed3c56671473a2acd4425569d75dec6396622a84c1e952ceaa238eadccfe2f30dc220aa375d2b716f6ba221018fa798261b9512d08563713a28a15dcf0ac9d034b6373d8bd22d56489d34ccf854e31f779c40b3c450ff83233f4d19f0774679fe90e80789546b8dd85c556455871c6b3f5d1ae7c7d80b751aef510864550b891f6a032393801fda2c8b369b8c72c67d0897c5349f853109835e17875d3cc6aa122b96251edaafde94d1e907c4da7784c6484e3e6b2ad58aa6904e389c5808fd27ee26d0fc08f4d6551f139911846561fd0b0844279a2cb0d5643ff19062c210b356534ab2d541e539884c11e620f013200c69d04a24c11154650e450b01aebc0b82e3e8e2a914a959e7))))
    (br 147
    (pk 7 20 0x1ec54744a0d6ed85bdce8c05de738eeb1fa55ec3bc3c1855ff9b5156d1ecf43f3de31ef3cbb77e90af29ceba359a0c5d768e1b50af4aeb7fc0ac6cf69155fc3df0e1e5865702b1919fd741e96a6d1fecf6985)
    (br 161
    (pk 8 37 0x23619555aea3c1e83649b814220696cd72f128fdaa25f0e9143403e8c7137a88ff6ad9e20f89ae1e539edfa85c32b86ddb10d466a3216289f87089c9baa225b3c36538ff6aeee356e59dcef0a8d84e647fbed0794efe1abcc6fa1338b9a86afea5bb643616682a5b83c324bc4a76a8ad8cfefd3be1a1b3dd0f44328eef1e9cae1cd581f1dca6e0944310cb83cd497c663a104b4265ef20c1fa43ec72b1887c3bbce1d0d135f489413107c3af3ece4dcbdc36aa538ee3fe17884272f63db958da5ad42366950b083cc3cada8d5fa51e0f8e07954bb0d0870f1fb8f31250c86bd93f392e5d394363f81a859fa47a7b38f271186dfcae2aa168a8ac64274d41b3c562aa11eb4887471645672951f472f4f13d9fc3c23397887bbf084e23c2ef69456f)
    (pk 8 25 0x711b8fc22c36d52fa8576ba538adca35e15086f8d663f5d15c1bf6717ecaa229c60d18674985fc6a235738918d575ca5704cfed55ada41247f2f1c632b47ef0dbd40067f351f990794e0b9bccfc21b1439f7ad54189fd63a5449c1ed53faf58ccf09cd20d18efcf8510d73acdae09885a4032337938eb1bbd0a8305c55ec6912b9cf603e4e6f8e231bbfebd1d47216686caccf61428083c6e6aaf6fd0de5f0af5cd61113b254984f84266794267f677949e9c4bb3308c9af3faa51e544cddc13d080f8b786b5cc21342886ef0ae8f378568fb3dff02c199f77e535864e9a89ffd20fbd771a82681a3e27460d4cace6813d20e84d9e59a6f1856539e63533c5b9bcad526bb10eb41f3ce7c591f62cf952d59e1e5de96d63f12f))))
    chunk_23))
  have chunk_25 : ClosedState (140 - 7) 279 (0x50001100000010000000000000000000000000, 0x1404044045414144440400000000000000000000) :=
    (br 162
    (br 119
    (br 166
    (pk 7 19 0x4edee02efd8a2c17a7c4e30886f84c3aa0bb98fcb146d2d42a814d7a8df1cc31d23c2fb5d5c633b76049cc17be5763ef11da78b564f40d063f232b86cdf6342fa3b5c23dde2cbbaee68bbc79f7aeb)
    (pk 9 44 0x238d6b3e4572bf6d2c3cf468d3886de4d81ad515231f5aeef1b994b60bb240bacd78c7708e3cd613133c6c5531ab99ff933f7c373a14e520fbcf97394eb1897895cfe2377c6c8d626516f505891de2c7ecf7ab8bd85e2316622aa6b546f02cf6118a69f9caae3489714f3f8e77bb551a0bb19ed345f78552b06388aac9638e46fd91ace5b359b986cf23b845be83cdb237ec5e5b6f3286e1274df1afc5067b0d8cdeb3f9199f1d8c588e55571bf94005edbc48dedf58e3bd748d60a4d04ebd2df729abf732b5c541e6bc62af383147d3deb0b4b82f18a918aa3a7e05b495cf652c60f22c76f8aa3a6b5713db5cfa1dc08d6de868eed70b9ac05946f7f23edf6baecfe8e6ef51198dfc877ed0667154742cfc3a57a215a12cfdf7934f8141704954df450783a2c55c6bb05a910fa585ea9f3b35b183caf025d71c3b8c221df27c4698e046ad863f7e4af8ec612b1cf05e6bc73171dd059e2cf66def0cf4d9772b1eb089b4f63b92fde624f1548b3e473798bf9491555deb73))
    (br 115
    (pk 9 33 0x4d20c628329d927212653d93d2e2c6cf70f26dcc1647e72a81457029a458557b27a0c776b460de7b18ebd44be37738496d226502a2f95bad85353e3388a0936d525e38ce175d90d33e38105755525d9ca35be4f1bebd715f776ad0312d863bb9cdb648149b23488ebf6c21117fb9846e8f8c9a4717a1d036a96c66c3cb1a7c4a528bec21e2db551c4394cd0891a27be34127bb72aa0cf72bd86b982f9ca584174fb1a68aabb01ef0a4259d1653b7c774105e7b0a6936d54f95e03cbc46bf1235e8bd064c78791f6371bc15ab2bcf7c305c0461d8a4696a747bf10e995ab1658b8cdfc2f50d9cb97585e3b3e418141ec67b9d0b389efae5a989accaa4df2145f7b025bd5c570dbd748463af7379496f7dfa654fb0c3672d257097aa79061303b3)
    (pk 8 33 0x1739a5b1ccc58592c6757ba7dbebb378e93c4726ffc83cf7e4ca250fb65e3e923a33ffde3b8dc54f6c7acea4f20682e1f59ca452fb948cca4dcd0965e2a379d23a0bf63ba5f6d86bb9cd0cdb9e5c4b4be5ccaa0eb92e9e1dc639f4a926bf2a8f3932b5a08a973ff8e617a79cf9ec6fdf78b11d5e9a258ee750127bbeec16ad18661b7bb701b98449b76751db33599c6b2f2eece82371cf2c1a3bbceb84d69ac69f37808e8a7c3be0b521d69f706f8e47e7b995a1120cd3aa7c0576d25255e27f1ffe75dd660f2efa4d73ebb27caa64fb8bc59ebc21bf49b40307a0653a0a5d3f1c739e39b7c62f64f631b0e54fb7e6b48d95ec2c66d27ab8ef2b86d6706d25239a7cded501633bca4f6c931d641a31d471223f5)))
    (br 186
    (br 58
    (br 115
    (pk 9 23 0x299eea453de0785ba7598bcf697ceff78e32a28a53c6fdf14d0e12d61b11fcc3378615a73ecd84fbbe64f2da7d2d3dfc99765f3facc4bea75f027e7acf9e1852de8e4505fbd732a61321087f2a84814b609b35de5f0ca24c8588d3bf6a5c2a8850e14c49c7c7b7ba968d4ba928c6fc6150f3ed522394d1ade7f57debc360f108c8e68fe9025773fb0ef94c8cf2d8c59b33a5c3a648b749941e52166c5a7852de11e16d2fda2d00d5f2790d5327e5c8e651f2c998c4a41e0bc67ec499bf08751af417ac5e6b95825eaf9c594faee1d739dcc35f366cc4cbb535abd2f87718a7bfdc250c911dd776347cf969f318db6f25bbdb52bd0e13612bbb79adc995b51cd7cd659358cd3c3327b5d04f72f05d2fa5d733907a0ccada8b525f25fc3472a6afbc3bb7c5d9977f9f1)
    (br 111
    (pk 7 20 0xb3a26710edeafa5f1369e6672630ea31785b9cacc7d3b0e5f73b58598c5a87936d778310d6fc90ae7c8fde0b5398336b8e2f0bb339f5c367fcef166486bbdae1d3272778b05a1c7b8b417771cb0ce1b1c0b124737ea2e0bc61cb8fa42b39f5d882d4976d7fc64af1)
    (pk 9 26 0x6b35993a22ca69716ff4df620f056672f866de1561e136d666f334f91b58bcb733994e9c65a0aa32665b806057f02d4cf18575c71c2535dd344ca0f15bed23523323338b2fb584178f8b5c0bdf3277adc46a43a2abf9bf77412bedf5dc8ca58cc514ca96bf7dc3f95467481e76c17de452d95e5bbda5a52657e890595f369c6567be97cc62a8d396e56d67f3386748b296bf5de367214c242d5d3b08bdf6a31d310be08c8642b55ff761b585aa9855120aebfde197792ead6f2e8e8745bcb2a15f532adf7fd8c2c25dee7d28464ffe9bd86675d299d116cc795e5e72250a188c11ef019fb8c4f97ddf8856531b388dfdfa497c7b7f04eb21cb71bc5864b368d1b65cd7c4750da782cdf4feb3fddcbb8172bf68ffa459348e71f149b48b714b9b7bc623a214b80a9f8c16a71167b028e9ac48560f8840f4f05f7824a2843b17ba5f531df1aa5199c1a3837f3)))
    (br 190
    (pk 0 0 0x0)
    (br 74
    (br 115
    (pk 8 23 0xe5f1f73f6533dca7aee88bc58f7e8e147d7394be74e225db378acdbb672ddefe7ed0d0964a5f3937e30158ca466ee19bdcc79cc671a8bed76d2f9fd554a70be22de31a00f6d892871b659af846eb91690e6fb15ce73c785fe7b4534be7f4b815fb9f9cfac7f7b9d366c3cccd66b335f14c37ca57fbc0bd75ebb4eaff13b8550921d8c24a7d751d0d0eec5c51864c61d4717af477088db9ff7049998778f85696f2f10d9ee553569f3910a5c6449c4668c46a4a357a8e9a2e53941a3e6f451ca66d68f033882be3ee1b6b471957d495f0bf8a395f81a5d07bc1d07b585a9abc65b76d7bc5c39e2924057ed7748f36d75ebd87d1a2ecc16438dee3d86af9ddc53ff3)
    (pk 9 26 0x8a154c225295df899a08fc8c5e00c3312f11672a985522aaabfee5ef184b2717b079b5ca5372c2b3d9a532465302e6d7fc7e47de0b2f12a1ae5412298d242bfa3be2d968018b2994a5a4539c621c1dcce92de0b66624d2d2286687469bdca528225f30cc2cb3f757dadaa94be66f4b5de3614d92ad76d0d12de3d8a34172ec63a697f53eaf9ff3ed332cabe9f3163f75250d46857f46f336398a4d5f5dce58ca62a29bcb09f752466f8f5257caf8df28ff8b013781998bf75d5f5ee13b95f2b6a9499d635d47d0789ae35c59dcd7120d97ae9ff3f05b7985ed8d3fde314b58d926f711d25b772aaf2a7d0e3d94996577294f887e272d8c5faa83319b3943562a17c7e6d8b74e08cb49b488bc8feb466b984ccbe06785c7d8aeda34369f2bee3dee3da560ccad18e5333d8086f187b2336f8ba35bcd61d78bcf71247b959184cb5771bc2a8232ef7ff89f979258ae5ed38def6c61b76dfabba345d9823c8b5ee97d34449728e6fd3d9cb544a514c7f383))
    (br 184
    (pk 7 21 0x24825b6837cd77471649be28e3967fde168f9efc51dbcd72f8052cdc35f32eddc33c637b90b2778efc4737cce51718d7f8725a02ef41b1bc9f45beb31e9f0661982b9616af92c470763f1ef992c595d616b08f47dde72cc7eacfd4727fbc72fe62a8e5999ca3)
    (pk 9 30 0x1c4560de568d0576ffa3ae6323795436f98a3c22bb2376e5bd99b67209706259e7881378674b7e2eeda1f6fa25964831586c5f767d7721f1614e17d23c55196bbf87f85f6701a29b3c847a3b89761f12c3c85bb962bfb7ddf376c24f74d9c9ed0465e330172ae6bb0da0bfe56f994d1ce422f3e566d3b398fc2d8424593fb5d7733eb1ddef7affa1a3369f089c3b3b5b94ea36cebf2c038625bb6babbb19de679d5aebb6bbb94e49ea61dd365dee63fb1e90fca68c9dfcc3b81f8cb9811cc23d1f39e230dab435fb2b72bb6bbd98e5fed7cc257eea47966db6faedb562cf56f9a3aee27cf85a479b6ed92caf99b1b6bbaf59e43c90dd5b58f686786ba247f3b8839f3faeb938f0e5a3451bb70dbe6bbaf51711eb8e53fb9f69c0c9d5ddff0d9a4590647733b8048dfa8f9c95453c62ee66251cbaf36dfa91e756adbe97d6aa05dcb17a5c04b9c72ed18db3330a3e8e2f2370e87c3cb78592b6357f883b9fd48af99be2d552e1cccfbc67230cdfdab0f398f4fa1a1ae8d5f3fbbdeee58cc97d1)))))
    (br 194
    (br 58
    (pk 9 25 0x19b5bdb4a0fdf12855cf2cd4b5dff06c552ad265411ed9e1297ef38fe8572d359911b937fd4d617a3e6b2b46bb8e866c46d7259bbf1866362cdcb89cb31099a6b0dfe8364d23e3aa2efacc48a52721b2ecd0488b19cb3dbf4773c3a529afd6a8acaa779ab6667738c668ad67a6b3cab89ade1377330619856330627e7b1bfa383a66c34117bfecf13638ef127857062dfbc2a363d9de56648e0d84b67195bb3c9ee45b8abf85b86d368e40dce33892e9b6b8038e22f66ff916b91d3e7990d8aeb003153fd15eb7326fccb335e68aa15a3179149ace112f48c5758e8b33bea7f0a4aa574b45ec682cf6188f58551d9b1c37a3b99eedf0aadeb992d124f320932923097ae905f9e1147599072d0448d2d25b9e560ee78ad1e2f92def390bbb7bbf58ad499e9e1947670bc874b5df34166d48bf199e5984af6defb41716d3cd7de27e322dba9a7245f77c7c3ace96eabc452afaeecf04824e9378c7047b399e9edf5a42b7f0ea1d2e6539ca63e7b80c128a0ac23ee7b9fe7fc657d5c018c824def9e8ea491a5cae831527b4875772ea3178acae249afe7b86f1eb03fd4cc6f5dce7e73b)
    (pk 9 27 0xcda38ff38f34b874d81e249e77e48b78ef5df43299bf907fa72ffc32bfa0cc5de4f7e991bef1338ce66ba9688bae45c7f9a4dfd7adcced9c393d36337cc67b8b54cfb846ffde1967619177a871efd4926733ae1d12191999cfe1551ddc6b84cd1c4fefd3799cf7bbbdea2b7cdff2791eb3b98d1d7a462aae88cac332b505aa4652394f0ad1717efae271e45d1dca525546f3949e9d998836f9af77102b0c49db39148922ef5eb99ef5f11e5cc9ffa77fa8df5361b76e8e728fbd424ca71f3b1bee6210aec69e72b9a3867c4de2a9fe2f7b84986d983df79491efbdcae73967f6b90e666256631b25e0866ef12159908fbc372d006a43bea14d7c9a20b97fe5474242b466be2399497366599668cfebbb195c253cb32327b55626789a65cb2d0ee3637c0d0e26aee7772c3bd18c9779a136657729cb3133056a4aa4d093974acf237e90d7b08f4583470742a84fd7c65f33d7715fbb948dde7713cad045e5dbd0282e3a4f23b5a347f88aa15c0c538c8a40cff23990d9dfea7b9144812de1787b8cd0aaf5190d84ab88e2a8933582fc42245233df1bd463f722bcb72a0c3d9a70d93d4824d5c521e67673b7cf7caf))
    (br 66
    (br 119
    (pk 8 21 0xc4e54ef7c6b093be1b67b54554f1bc475fdf4e89bc7fbbcd6efaf9f9ad3bbbebe7f7b0cd67e650905c7c1713fdc1e6d0cbbc093748628bfad5f111579c3f26cc59c37bbdaabbbf60f093f6b9b46502b33ed3e9aa5511e0aa7e4937626c2a8ff7d61b54d3ae7788f047cbdcc379fbf61611034d5ad9ad7b535aa751bdbe6d9d2308dcb2597327ddc1b6de3cf4472d9c452a8e6fe23f5)
    (pk 9 28 0x6f7440cfbbf8653cc5ca706fd7ed7710ccad20dedb45f7f4127b499d933b0afbc8c2ad9a902b53419b6c908acd49d7cdeb5f02c7f99fbdc38cf39f301516a0c33a559bfe626548f22e4ef9ddb7785a9d629dcc19d6f50c8db9f5d866900b662b06f9d770c8246daece3a1554cedbfcec4ecab5f7a9df766d06c56ff915763a025329dac72603276e57229fd4b9bed2b11ffef1272dcc5302a310839b90f831de9d84999da5c8653b6b0927636de8f88404dabb32a6cf74edff07a0aed775cf3c73f39a7286f29c7e762a82d662af7be614f2fb9cb0447e0cef45a52f98aae40631fd0e6ef05c848f878c5b4e54f355dedf4c475cad68f84ad80b5239333b317fc6fb3396ca05f7b5e920ceaffaf4c49e2a919aecda423eec3221328aaf994da5ff7796ed2810674d93cc9b62189b6f011cf795f1cc479bea085b284fe1c7facd17b9f1))
    (br 115
    (pk 8 27 0x1280a619d3785b3d3c221085c194ce227f2a0c173784ea865c864fc6b331b05b963e034425c465faf614dcbaa1e0b2a88a16323f7f1cb54c51f52548b6645257c4e57a110473c0a450dbd4a63f054fdfcd712463f94954e1cc47e1b744de2caf8feee3fcd5443fdac24d62d9ebd1f94dd1c326f3fb866193105f886cfe2953049a1c5522811ee81d9a0c2b46c5848851f29b3ccf7b954edbff780682fabff3)
    (pk 9 38 0x3d992963b7afb9fbc64740a2aaf94d5a8489307b0cc93994e2cd5f0952d4e8a4384935f1e2cccd6cde8277bde4433fcab401b5cb8baf1e5fcef1f92f66ff9de641e5fd36117bfd79adc4641ea4bd7b11c459fc8e5af57ccef722aa9899bf2f9839aaa99eaaaf9f9492a4877d5ebc2b96ea85b01fe9c5dfca6b1d05daa6973c7333e2d36a91fc17adebdde361d04f52fd729d42a95bf80a74bd9a0ebc52037df3dab5f0cf550aca68dc4243af6eccffbdc740baef98fed7bb87f2b715dc7f815d1a88f5eda75551d3a8fb02f382ad8ae7611dc33bdeeb315fbd679947c1d33d548c25db04f33a510f130dc5d66de3d7e9566463f72cb8796f5fa50cc7c4305c3669447a286be7e94172b592117384b0c567ba5f0910cfc2b84feb323624df9eb0235f6161a5c8a7bb13dc6c72735773943645618ff02a6d98fe8cef0d89155f3968cf1586df34de7231a1ea93669789ca1b71fd1ae65c6cc1b721989029aedb1d1a4ca4f59c519854c363df9cfc339fde1c8669fdecf27b7cdfa63492cdcf7718bf8b83))))))
  have chunk_26 : ClosedState (140 - 7) 279 (0x50001100000010000000000000000000000000, 0x1404040005414144400000000000000000000000) :=
    (br 134
    (br 90
    (pk 8 32 0x33d8cae7f5099c6daeb48b19ff65dd733d144eeecd1bd744935c517239ecae12e76150b5c6ca15386e2b2b86c0e0f820db3ce22ca5360c82d2bb4f04b9ad71bffc9aef3f2695c7e5b7fd842cd39ebb131d25dc50d6aa279da85b11341c08ffda7607d8dfa39895b58995e1d9f2b12c8ba961de75088983dd6f9760fd263094f13d880f4f5384d8e47033a94e3b91a291e6da26de44cff0ba0e8d423d715da76ce2777cbf727633d2d136943e7512c74c45942baed8edeea064b22ec2751d3f8582d84dc9d9eb1c19542b48e0cfe419cc4fbb4710a9653c2bd4ab)
    (br 82
    (pk 9 36 0xeaea247d152db54cdaefdb9dac22ff8fd7a46c29a2dc573d13d1e662cb54338e4e46d67b2525ea1948a5f780c1e998909d14ef65174ccfa56845ff194ff3ca737897ba3a571639c49dc09e3aec4cdf0b4098e048ee4435b5271f89679bf653b7daa7b614d0b1dd89afc4049d63b899b08ee4672ff85a6878ac19a071c7ec23baf456d6117fce4a7378dbd4698e139d29cde2a117ec360dcd77855d13f6bb0918582cee2b6f954c915c2c5563616b8e83cc49dfc2a804fdfb08aeb59c977bcae1546ca7159be841170ccae06027ba13cd1cde6db56ed98e7c3116fddd09456af0e9a86dea0cc17a6e8ee2b9a7390ed5476aaffbf66f08b595ed5e105645bf203e5f423caf1d4d4f808bca11246bae233cc6b1305918ad3ef5570cd135d0b17bfdcc9a0de35e84bf4b77bb5cae7f85)
    (br 86
    (pk 6 22 0x6d67b1fed061542b234f0896cca832a9b9f94ff17289f9e8ef53a0fe0c2d1d13155481e53eba7f57d17dbff92971758a578cc7feb91e698b48f694ebb)
    (br 103
    (pk 5 20 0xa1338bc66ef36cde651ec18aaa1284ee8be91e651eaf27f57dab36dae3cb8bf2c0be6289b87)
    (br 186
    (pk 7 23 0x870fe0dae976ad740e9d8cd4b899c5d0ff2e2e9f0aa4b0ac6c3bbf2de27b390333896629f015d8e32b6a1b7113ae6e51e90ebc8968369014f96e62e59e638eb8ebf679a7ce596443d095e35)
    (br 210
    (pk 8 25 0x3525c6f9a8ef509baef2c8e8ee8be6d83c8b3127641c14bbf60736dc38e947836159a3af535ba5709713a8ac71fe210f5fc83de6663092f134fe82573da842a9dd545e67d2dc523dbcf708707fe16147b1154d5ff36cfea1090b70e9eded0d483028bd8dc42aa79fb2d8b1d09bae8bb66db9dea1542e3bbd4e26b10b3befb489c0b6271fd93506e26aef7a9fb336e1d17cdbb9a269f)
    (br 218
    (pk 5 16 0x36dc3b56e8aa245ddb37b6a14c4cd41677e96bc8965799d3e33e27f9)
    (pk 9 36 0x3a0c55c404b616c273eb7aaa21555f15999bcfec5343c9cf4b07707b34e4c4cb04eaff8473c3f1b12995aa5b7fc0ae72bd797ec9f74aa46a5b89771855070798999c75ea0f2c657711f64d1edd8e1773fbdfcd405617c3bd58bfe9d8793dc552c99cee114744d750dd70362f48f1f6331f8eaf2e8cd2b81cfec603c7710abfb6b9899f6a01caa1645cfa276338973abe4dcf2b9fdaff97fdc39893d073e0aaaf99caf3e3a1216fd1096e4f418ee4b6907f0657631a80b08e54f0ee3686a2f9bc4a6732a9c597ec747b076d43f2b1f5d1397e53eef0c22a33df2792dc046abcb1329ce35869bccee8a7c439f4dfd54590a7dfba29f6a35eefe44b1ed84574b2a8c4bb066f1f4cefdbbc594b86dd152d3f0463a4d79dd0823622867cea3bb6ba31d744cfa7e4d49ee1c9cc6155ea742b6283285fb0147e28be1566a266d84c7b17395eeda2fba26dac51fe729a89eba7c4b70f7333c6aa599c156e844feedb5d851e6918eb185942245638783e2f50ee3541778a8f4868a2ff1cc9e55108f038c5bc597e513188b0ef4b35f870ab1ccc5385535472bcce89abe4920b5451cdf9a89dd6b8f5e7fc394b6dceccf2716e4b694fa9))))))))
    (br 126
    chunk_21
    (br 90
    (br 129
    (br 117
    (br 133
    (pk 0 0 0x0)
    (br 161
    (pk 8 36 0xf07307df974e727ce7db0cc5cddfa3d6aa3e94e01fdaa1f396ad15bcebca472eee0c8971d9c55521c5e12ff918e99dfad55b550a3fd14d80e6786812fce5e4b8e869fe1aaf4e647d0dd58321174e3d31756a16b9d79486babdf01c2f37c1c7a526e2abf6ea04c79a0487e31c9be721ecf475e9b03069c26386d48752c0be06878e8445ee712d347ff44caa181a5a6d7564772cdf33a9662969550e7d7488eea11d0f3962e3d30ba81f8d0d1242071e0e90addf630ca92f2ca15b1dcaa1263d8e769a258a7869c8a767038ce53ce473edd032ad6148f40d86531d8cca6f88f4691a7f8966d543056f17aaadf4d726f94ea5aa19cb1de4193767692137c626a87cda14385ff326d08710f7919b0bcd5bdbbe2b41dcf04e572673719eee62ec6cf6983)
    (pk 8 23 0x827daba371d095eaee651f7ebf6417e8ff76e2a958578d0f95e3fc437fdcad719618d59e2a43f8413f75de388e2a563a4206b763904c47310e16720a874986ec34c7677447fb09d50652d51d5daf2df15b1cd2840f4d7fd75059c560e2680f05672339cad761161c7091d6fb3ce567aec8d77095d15c1b082b47195dfa733aed3e6e19caf05c6ea5c7211763a9c1306e5e60f7da684fd34b09d544af52c6a0991a8574a1bc8ac1c2b58b4e32f)))
    (br 115
    (br 131
    (pk 9 27 0x117c3aa509d33a5f02859ee167e6840f178f6a179c17bda2b41e6f73a15cb19b0592c171f03d6c77285ee50f3b5674a12daedce6fbd03e7c3b9d143a85f912cb62f5ea7d1f672bcdc3a6aa5e5b3500a2eee0596cdc1d1742bba094e97dfa242d2e6f73a7c9eedc245e3a6ebb9ed7ac33380372c7cb6117eaed4b3d193423a2f0bcf057fb17903137ee2fd51084781cce48bf62f32a3e5b166a9dba1aace3bb3c4bfabc8ad84a422ba17341d1635131e672143ed54fb7ddb9ec5b8182c165b673db7fdd743a1d177733e0c0a527347b2f05bdcb6fd0c799608374f9d070e8ad721d6f0ca2fdd059f302d33c5b16c2a48dfa70a700f08bd9e81d083521297b89b2f9e3ba09bc6ea109339ec170f9e9ee3a3d47d3f587a3382de814d0c7d034f71ea96f6a3e41fedc686b60fb972f21f22d3d4b8bc2864221fbd12c7d85165797a2fd502cce7ae9defac0b3d3431ab557ad7346b33bdcc4d5aa57b1706e2d74af43f4982c487bef89606a145e3e8e62cde57e792d25a01f676b3172bfd4dde7c3d110e8c3e2dac5e67428fa211a73780a6eedd49b54db488495f861bb9c85259586e1bd9cca19db95bb6a5b9cc7df0c7)
    (br 121
    (pk 7 26 0x1ae47d4b198d94c45aece5347485a0e4db56eb08fb403471d40e1695bbd2d4d05d9e0515aa6bb470dce8a7ebd3ed505c0c652a0ebde4df35231b3c59297a3a130ad182c759c2b3ec2bf4ba23fafd764b3c13234fa85852272d523958876d52d23cbb574a4ba3a6cf5e748f8de032cd94b1d9a01dca85948e7d07d97fd0f)
    (br 107
    (pk 5 12 0x1ad8d75c9f90f4184ac43937d731828c63e07fe95fe25a5fe679a2df341)
    (pk 9 27 0x13ca6cf178a44bef92b093cca045aa9b8db7ed774ac69a8fb91550dee89bb3bbc6b675dccad54842b4ddad030d5ca116aac62aaa453de869bec536960ffe3f6a117d61d2f5eb6c8d775d028a75ce5b7ce730ec536cce7b5aa962998f029cbe7869bb3cd61b9d35f784c393acf2581f341d7ecdc871ed58a538ff12aee9b8c3b9bf758c28ca35f588b1a8f72a963ecd76362e47cacc70318c7b22cfba2e8a7591b1c2f79ae1f0f8c537f458cf4f9f1de12c6ae7dac186b86079b883ef6b488e5568bcbccbc5a5b07b4a721e816699458c22fd64da7c8cc5aa052b26fec125c39c2aea2d2ea3526d6f72e89305ddd840f0689763433894ad2e9ea9316428346682e1a0e9eeeb8b41f52c22420141361af5859ed62d8c6a07d2c17ee85a83e1143ec5c8512d74ac83030ad2ec62f07cf82c8286a7c9588317d7738961ed1e25393162de784a1333e060b95e14e130b40f58721e0bb3d4b53206c4e76bb3cac8512e68b6f76bbc981ad55e826d66a3b776eeb0cba6e3fc131ae31ac567b6f9f52206cfd60dfefae145e01b194eee3804efc1d7128e635738bdfb77a962147ca4de391aee54b0f69d19c96fdbbcfdc13716bb3f78c15c19fa1))))
    (br 151
    (pk 0 0 0x0)
    (br 193
    (pk 6 20 0x15b13bcc3ee35cd097425e179c98dd9c6a2166ddc2fba5d1d4d76e11cf30a79933cd15b0d0a3a3b949c874450f8dd854c9a208b14612e904d8e0cb665)
    (br 113
    (br 131
    (pk 9 27 0x1265ec37e5af59d3e3b894c3cf6119fbe419f37a1f2799f585f0a1d21f1aeb42896257219f0890d6f236a43e78479893ccec903af2134212cac7e824ef81ece3170875bc8376ff8142b6081503d6614f0ac06531a9b86e9f6fa3b98b8ea1f5d99f0a6bc26d093972af225dddffdf2bd0f84522bb1ba842fa4cd6cf5262abb43b499f2d397b8964f091283cdae51599c76e8ce9700d7a825e68575ce05f077ccee7352ac7e9781a9a6773aebd0d0b491294e37cbeee0e97eb1ae6b2f373150956709af3c9ac5c03f2a6b9160ab45b439e4d751bb5aee534283d2b4a11ae78b3a8ce597ebb719e6a9f42ac57399e69354e33e690d7736a0550a146e2b27b254c05d20b36aee425e035ad2224ff8899e45a5e9a976b33e09564a4daedc9ebbe115a7ffed07ef)
    (pk 8 25 0x1783fe4716b5cd694c5ee0f11958e684d624d776078374740482f795abb2931d0923d6c37fd43a42509a6a3ef2bd0faf5eeffa850a29dca935dd237453112095a5a5594976ec773c37c20386f84dadf04d776783d2e2529b9456effd14e6fc62b7fea4fbc563d0ee1e8d739efad0d029566f83855f2a0815ff5dc4ae4c272752208a908385cea4fda676261533fe35311dc8c56069e594a5c4a45a7abd078ea44a73401e0b975d923aef392aca61caad827337f4534d6d0bc35827205614356294d226255b9cde3b9e047bf4b18b))
    (pk 8 30 0x32c3464a6fdb08440f85a39fd0aa8bb8f4d23e07fe82eef3d85585a19c24bfda9b077f42af7ffc5e0af1fca1b9ca193a2cbe5a33a23b773a82605e68172b177bd4c2acf807c3d5a5d3900ca737a5ac940d3e4f3dd1e0ddbeef2a9349ea3c5e17bc8ba66960b1bb10c83e0be60e0e4ca77781a2d221105cb8ace48caa778904d9e27e12adca9a2db12505b85bde03993088bed3087af53e0b098644b3cfd959fb778f5eea49b4f6f984de42acd1ee8f0d3f28e98a3548ef4fae974ac75348cf6e5077cdee2f469ca8fc60b05c844f1b92e2f04c2a8b1d669568203a68e6f741179936f79de2fc673a49726a9667598c8b7be14a1017694b4ba8c1d42114fa0bdc422f4def4698826c605e8f429fa4a3acfbb))))))
    chunk_22)
    (br 82
    chunk_24
    chunk_25))))
  have chunk_27 : ClosedState (140 - 7) 279 (0x50001140000001000000000000000000000000, 0x1000000000001404044005414154400000000000000000000000) :=
    (br 109
    (br 133
    (pk 7 22 0x659ecabb31f5b56912c1ed6b1b9cc6f31d05d9a56bb52296ed6fe4d46bd68e7353fbb21f8680291695d9eca759566e1dc486eea4d670b73b6b40d0b431e8696e0f26c976b69cb4ea2cba558abbb2f)
    (br 131
    (br 74
    (pk 8 22 0x309dcfd3a74fce7ea79ee7e798d675226e1dd967153ee9e3821f9cee2f3964884cd73728ffd714373f16356eda44583fe9f9d3fca66c5f0ee75e3edca1251d9e9ad9b6aaa2729f9cb01fcf7943e659ab3f4b10ed55447cb58ae2b5ae517b580a130f5ad278f69172dbb6d77fc249b8fccb3a77ecf8d5edb5a3f61a58779afe5e8491c8b7fc55aa439c59f278e8fc7b406e9b362dcdd741eed974ebf48e05ce69f2b543ba69f8de1ff382675c21983c96ab716e7e6f525fa2d560b0f39d8ebfe6790c2dab7455f172dc65d8a4f7e8fcbb0f8267fc1319b1d158e21df9d757)
    (pk 8 27 0xfe9172bf4ea3b9fe3336b1c5e5704bfc9d6b544af32c12c66cdc7b617ddb006f4136b6958a9a1f78657aadbcd69eeda95a8ee13545fab148bcb5079aadbf3ccf0bba2bf5c6a14ed5acc96d1ebb6cf2db56a5a5ce9c4b6aabaab37d3ecd5370fb3b86f269bdfa57b09a537bcd2e43698f59c26017cf294b90d3409b78dcfc6d3db483dcafd1eaea5c742d9e5540b04d84759dd3b547e2da6c7db8f6fa1f6259b95e6b3b8e5bc2ab4b35b0d9d9ad0212c2f8727f3867618fc2635b870d00dd15a9551be5ab5cfa0cb21d344e5ab34137ea396e7f55b5c3fd9c04d555cb33b54ee4f39cde4b03b2f357a3f90dce5b0eadc7a6a178266e2ab3e14b7f3966f5df266d79c249746baa0d46ebb7a16cfe2b871dd3e3c984cfb79))
    (br 125
    (br 151
    (pk 8 26 0x1cf39abfe2595682cf6159b5ce71aa1f1dd86d9b1bb5e45c50ab3ab6d6197dd9cb30b62e0d7199d66046fb14c21e1947ffb8c54b8fa658ac9a18cd07d85fc8c00f38eac66665995ca46a8a1fdf04cf7b33f9ce6a3f92c3a027f6737c3c7f7b8ad7540dc574e2c6f9dcd1ceca5681335b0ba987c9cd26eaa67f4e3fa30d71de47b807d66b754c784c7ef9d12d3b39c4b6f0792e6a5f669fa3e9578cd63b0d41096caf263af4e679f0662c0b9bacf37b8136f3a73576c8692ccec2c60d0d50d0b735411d3facdadae46679f57268ea4ff14eb3c8d058496aedc8caf1b9942d84775813670dc965981f183cc959ab8d66fd389)
    (br 159
    (pk 9 28 0xb6d2e2e4dbdc0d70e8198b937cebcaccea65b0da7a7694087df3ba06d206bddc5ceb1a63ce5d659c3e3cd5d2d4feba6b40e559a9fbe4c96ace526658576b4abbacf2a5bf415c9b5efe617d9643b5b8baa291e6a739dd84bce18ad3e8a4ab53b7ebdcaee2fbe06afecb618ff4b5544db33c3ede37c873ae515a8cd75132cae87de4cfeba671ad8a1866adeba96a1ddaecdcb1561af392c87ccee76d5ad6fa5b6bb08fadf868876aa2f2b6ffb194b72957af7dfa6f36e1bf5a06b5c8b8a96e492fd3535ce8d6ab0eaf77f9c120b57543e466f1d26dae358686adf7f35b743525bc999e7c972d956c6ba3bb08df4beffbf366c261e2e87da52d5b519aedadd6f263a7f33f143a91cf9bcd7ce558d4e71bd3b569c5cd45746558abbb277ad46dbf93bc202379570ecfd9b12d2becdbccd725846ad1a9d18625b79af9d3ece16cdf971993679cf99f8a13)
    (pk 8 31 0x201cf91ad99f744b3cd22ae00ecfdf9f378c5f7da449481db542fb87e715f86915d45f04b7cb771eda80886a4cf672abd62ba7cab6525cb69dbfbfe64994d404f248d9c33d7748a7f2bcf33295cce0743507d22e77b8ee02ffa08dfa733db604f5c09d67f2bde9ee25abb7df6b586d2aebf45bbd3179f27e458c771bd99f9136133cdff1bb0dab41b5d74a4ecce49dfb9d4febd6311826aefd3d80b546a74a599ff937f9c1e7b36e34e3516f0d4f1966907aad049ebdbb04b9d7ac7846b4376bfc83c48fa4f30b3d0fef8c9d6133cc9d9a987dc671aab918b15)))
    (br 157
    (pk 7 25 0xe954871f4432adca71459ad2af58cdaf33e258ee09a3c3d7f1fcfc5b9a8b77992ed71f359fd493b85a0fe393d8d1f04c3c3572886f73ab193cb68f826e1c0a552762ccc35c73a9b4b76a96ccc565345573c16113ebcb7d6ed757114abbb0fb743abafd29368fcaedae9156099eca4b77e9b5f983)
    (br 161
    (pk 8 26 0x7b8ee3f0ff9ce4374ef5a060f2ba6867d59aa3db86b31dc6e27baa060f09866572ac0e9ba66d19d35ac434befb55715e4cce8697d76c6774ee29cfad3cff26dc6a6af1999fae580d6d0cca5b3931e6bd9b36ee2bf4e5cec3b82635293ab9e0635f7dff6376cce355716e0cd9d17c775253b0772b0cc3573694915036f13635bbf479b7229fc6a6d37aac9d92e0eca369562187c71bc07d32a07ead3966dc3737cee314f6d2edb8aa3d8c7a533b332adfa6d83)
    (br 151
    (pk 9 26 0x6f8fc04d5607573cc6a694469f5ba0f8b70f7f3f26977c6e7983ef274ec2099e6d9bc30ff674d087ce07b68aebd022f40b9637c437146ec32ac767cda3533bdc0d01739e86ae704cf78c6f9d32d8dce81a08fd4859cfb5a343426466f36d5132caf76dd38962425b39b587c33b59b656a13235e7f2049e9dc6723c204cfcf3049b8d445cda9ae3013979a19d2e8cde65b56ed9a67a576b6bbf9ad04ab576e9c0a67e714b31cbbb64bcf9fdae573ccf7be258d44bcbe6b9ac2093f3d9ca2fa5aab16e3fdb426cbf4eed9b47e527f45f2b8968695e35fc8126ed7357ce9f618fa3f369480cec35e289bf9673a6630ceee719a96d6aa2bca1f729ae3ed3aad9f3695e379a86952e3d56b5ae28ff7dfcd71d1bcd61a0ea1c9fd71ab6ae58058402ae6d3092e74cc337f30c6a7e6515558473e331a8fcdee70927f1b0d66bc9b8e735670ea972db1839cb7b9bc33c3739b42637df97f739b40d5255)
    (pk 8 24 0x278ff9ccddb035aceaf2578b3071dd22ff95ee712cad27b558ecdc3eb416f293c36ba3d572e3bef8ab3a47fed37f8a30f5cec03d5a874ec8a7d2760e2ae1a526aba71f4af4b1077daa071f4af4340d74eb72969e4b8770282db99cfa1f6d476f3e72cedcbdb507a32948accb3d59af0c1d46b63b999b4f75b994d7043f750cf4c6bc604dcd784fcb383933deb7bb8b95e4fd9b6afc9be6e67378f7864f8c33ad7be6fc199ce5a3c8a526ddc3b6b3b19cab4de70dc09add4757e50fa5f07fefa1f37ab949b6da8ddc3de4cc335e5cfa613)))))))
    (br 119
    (br 115
    (br 186
    (pk 8 28 0x50253e964bf1f6b923cfbed69c8309896356f68a54b12306e491e4a655f856bf4783f92454b72c41309504c651dbdce4f5453eda0153e524db56819154b3fefb0a1ad2f29cb0a02d4da527b1fe4bf278c98e0f0a7c6af672de56284bd47e4f1d05cca523e4f43b1f0ffb7df6f6b6a21c5527a5f1d4347a6572cfca448d794f8f4a417be8fb79adec81ae8ef388705afdb3446f89390347ef582379a8394bbb3f233a43ac6babc8d55e0d6df89eade5151d05ca4ca3d76e7b0f6087ac7efbeda8a5cb1a87db77f216a9fe7195db4a79)
    (pk 9 28 0x245ea3237c74b51f2492b51fc73fda7dbac3dfbd980eb6039fcfc7bb9e0e083a5bed9f9e72a20eccb14e8fd9e46658f96870f596aa773b940a463d5fb3d04547debef9dc41e7259ab43e024f5deb4fcabcbc8cb560247197f5556d61a0484384c8a3bd6cddba688560b3c96c1bb65e4779c82fe41336d73def89657a167c73ef95cfeba1db15bf6c3df599d17ae9b54daefdcce2587f3ae739cd59229a3e337d5cb62f179bb6667911fc550adfc12cdcf3e2fe09f9fb59e676929cfa57bccdb89fdf355bf3e77011f92f1cc93db861ddcb0ffe1cdf4145c4b09197df435e4d06036620bc9a45b547df94385b8738f53de4822b286b0b6cdf1dfb461ad8cb3c2cfe974fa0e945b6b47396edc4b6aafc8cfe117ec7e2f70ecfc67e59c6a35c3522c23acf71770e3221429a553a5d5e3b4e824dc3adf6a39c91dfda51b78cc2e58d4ce9e453b5caf268cf90b2e82db93ef31ae0b3d1d8daa4f729b4f63533a15f695e6dda5767a117579e64f22aa91e21715b529d846a48efeb4c97ab0a680b1dfb358b05ad8fcdb6791906bf69d530c75af18af353f2bf7f05de5bc8e12bc9ee64122d3ec7ce13))
    (br 121
    (pk 8 28 0x3cf9cdcce575d3d9fdc3af205292dc4fcf43e16fc97fbe6516cae2b5e58448132a1ba98fec62af5b346f34bbe770daaaeecaf350090fa4438952e72c0256722ac6e2b6f30d4c6a73d2cc643b5529c34f93ed158d53cbb2a6fadca47d9f0ad8cb612575d39d84f65d5999d1c1e7591696d5766e1dc6efe379a86ac6af11a44265d3fb5c75ce473b8cdbb76b4f609b555d8d67c8e7f9a0e37cac2b13041dfed1a9bce58126e7f3cc6a3fd563a29ab92d0d55d5e37c58eb192d7fc20987408f3cf41244df65a9321f4657a1a37b4aa4cdcac34e1b8f646cf968e99eb715c4aac1342979027f299f83)
    (pk 9 27 0x6e0983c53c1906b7729ca15a6634f7af3b69e417fe6f2e28fa1bdee6ed6c34cf7a849ae6b84d67ee2fae44b63473390be87d62b4cce6e41996ed99f5a2a3e91c1cfc9fd1e10cae826b35fa3a68bcc0b370ec712dc38f58cc5deacb0c0fad8c751c0b53207419b896d6a0fc2670db3712ccfad14ef5e187f68bf7f0b872d86f744b33bccfc9853cce9e4ba7de71bfce326fbccde86918fa1e5c5cce87cff4b1794709b9ccea5aeabc7263836dcbc9a9f6cf8ffa41e6321784adf7d746a08a430872de3dfcc67ba9b9c55a545fe3d37dcbfb429bfb6986ce0ce47d47558418947eba239dc7cec32f96fe915995c372b31a0e1aab43e21b348d8c26739e609e791f15786ba7f43e671be44d43fc1ebfe79ae39911cd6915ac4305db4e129175534dc85660cc70a41cb8dbf9335a0c0a3e01e8710e25c9714f67fbf0141a3f479ad23ee2b963b7c609f4e2f59897a5560f55664013a8acaea601d64ebd6643638c3558ac0566433e4734b1799e64ad55f3e0cebbcdd8e7d31567a2aa523eb7c67efc18147beb4f896ac1)))
    (br 105
    (pk 6 27 0xf27ea8cbeb952ee6caf612b8f47e8f9fda6162b9d8fe5519636784966c64db0d2d02bd5a7e617a5503826c91ea339016329daefcf9c18566edad)
    (br 159
    (br 82
    (pk 5 14 0xfd6b8d4fd5321adf7f0af18a62b3fdd92e24bbcf6990bf30fc3ffe613ac660cbb47e5)
    (br 115
    (pk 9 29 0x2ad547de665bfb795a72493962f1fc5f8c31e96a38dffa0232379ff94bca1d629ade6cd4d69fe3ea1403b4f366d3a0c9e4dba1f32d050afd1599f056a67e736b2e87c05c5cfeb15a4d47d42a7d4854873795500ea5762b0d0648317ce2159c6ac36f14eb717122defe20afa92472c97a4cf8fe61fe4431288405aca71ab5c97e54b5794352ff438de4fc8eb426191bcfe3f5e91a5ad5472dbf577eeb35e5aecf15436dbd0ee6dcad3c27cd7e536b86f329695ab3619e6f99237e6bab8d53aa67e959fa972b44a2e0cc2b615d4d665b20c26a58121638e779e327d8c64f31b643a9bf9f325ac6bd2ac95aa68b4ada994644a2f1d599e6c2439fe0c7f6f0ee48fe7e3f84e92065a9de6d761b9d3f06c6d6b8a3f6bba31cb4e55244a65a1c918faf42c7ca90931e992da5809b4e73e11ceb4107df)
    (pk 8 29 0x97e6c1334d4e2b7aa38bf7fba3a58afee28fcce258ee351c9a904c541ca4fda6f996353f948a81136c65314cd47e09fe949d547cba5705dff8201eccfed709bb39f435fa41a096cab5aa595b3cd2a0b081c48a609dd80fa4c7a637cfcb6fa483d22025b9f96fd2c35d6a14fcf36308d41305c1cde69bfb8ad553bf5f6c718d1ce6e7c2c1d0f9232e6fc343f83af3f937857470769739bc2d2ecf6a84c7f82857dbca551220109b7bf225477aa08c8ab68e6f59066bf3)))
    (pk 9 35 0x7bb9caf5241793eae8c6a7b8b473fb5aa73b0a617bf6d2d34518175395cb65507017525aa969fdee568ac8afd6f0516eab128f72ac10565505be5b894a79427cac52fe8ffe11c1d4a5cb76b4ab610f0052aa36d0ab83650fceac588dd447f9dc399437231653c1877672926a1beb4df559cf7437e559a7c52fe09bd83a37396ff838ac4855024b9edf6a925b914fe0896c254b082655a3e3047354609b7b9b70f764ec9d839e90409dde782ccbd4c62d8b59fcc2a73eafe9b733ae9eefe4395cca02c635678495b3b4737f94e7a5b5a1bd8c9dbf9b5357151a0b9b4195a53073d4a54e15ff95e03d242b4aaac46da186768309b1b9dfd07a7d74fe55cacf63477b16fe631a3bd57946fd01bb1fc0e8ec613bf2380e1571c9d9aa8d77e4caf41f6c65f32a5f49de48f58f4c46166ba982d955dcedcd96e96856fc437ec0aa58e6089404ab1794fe62ac6a2f7285bf9f3c65707fbfa5daf844ba9eb491cf2ecf41791a9bd93b29838268e7cc49bfea6abfe6758f9a33f21b8fd1654cb26c259fced6a7cdaa1d8c04fe15d62aa57cecbf7b14c550711e9e9)))))
  have chunk_28 : ClosedState (140 - 7) 279 (0x50001100002001000400000000000000000000, 0x401000000000001404046045414154440000000000000000000000) :=
    (br 84
    (br 125
    (pk 9 24 0x9a5705501b7dca820497830486e55148d3da1a26f9b726955261b7150283aaa36e8a01ded27c4bd75500e920c86872b06a4a3af25e2d2fa45bad4868b25eabaf05d1a210a18861e4be7fc20ab20972b580e5cae664bbcb0d71e5d2f8dc66ffb9408037f2380369977fc6e3363bb25c46bd018cee610cffee1fe097978410f58970d38f72f5d682dced60b09329caf474dc260b6672ec261b9bd4c27684df134080719be2433d9b5cc12541d79ccb881ba7e761e100fe86b079d7835cbb958449983dc4e5be796f5150577e09860ce3dad022e95416161b58dcfe3fcf5a1011dc526d68df9d4287049013cb32ae672f515419f194d6e90a8780a0dd7854e595cbea0a7d0be124962ea1c2cdb617ad8acb1e5803b9bd4044305ef6a1a61331f4855a05aba0af5ee2a37b5739f525c7b6a836f85827add38678dff1b9fdc4e7c23a2190b587d754a489a4206b8f435bef50940f5a4535ab1879ac8a131af5a068ade92e0416d7841acbc190619e32eeab4936f4eadf155ff0b027eefd6b571b)
    (br 135
    (pk 4 8 0x7b61b33315cfc65ff3cb01)
    (br 95
    (pk 7 21 0x3f0ab35967268d1e8a874e036fb2c484ddc3d28866cd9558cca41571ee55055e9fc4b8e098f833c3350cdccd7c4c68a1d3b2c5513062bb59b722d6b8e2a323626b1af4fed71d734184ab4968498422535c45584fe45e5)
    (br 153
    (pk 7 28 0x81aea7c9a74456deaa8fa4b50e662fbc388d5daa9d436e4667b503c5881a3df17d650add2912282616e1d87ae5c978fb0a0a168a9e5806f9db72bacc131b79f4d1b75d795a69e5c45d6f7694132a689d3a2d5ea37e9ec9b84560c2bc411417ad6d4db8266616a1df595e5d85ca6515413cb718e21)
    (br 85
    (pk 7 16 0x419bb2c6dc5b704d6607dcc421d195eb8c736ac272d6a3b8851f70e2c06c438332b2d7304f540b1b2b87a64ca8fa0a85c4aa1998616f715c1ad6a211b1d509a8a869c751542c563e904533718e16834619b4985c3b48d8af93)
    (pk 9 28 0x17d33f58d4544be646a4d8b32aed3ec70673dcce7598264520cd5344ca82bb3f8640656a935ce682cf2c678b949a3209e90aa31733cb328fa5504c369f4b4fed6822a1d32df2b9163822b9df907a3eda991ac1a7c83c6d2822295e848c56f17290776198ee4324d630b6d5b70876dcd4ad1a50f22a5a39171c0fcd5b37554ae168c6b2bb0c553fc71909b94df4e464131d58f5b5506a10b64e91961b5b23afb9994cce9cba7ec21eeb1d20ab88bca390f5cdc50b51f418e74d42d1dc5eb6ae3554d3ba765b5586baf435b51783ff445f71e8af49a0a3f06d21ebd9fa550cb9ab99c99b94df078b077e9e3990aae2577baebc7d45a5cc0679686b951f41cd11acfcb616d2c63d03ee6e57103cea16a84f2d1f5257a19aba0d190c9a0181f732b58c6605a39f809999a9f17a9a33179ed1cc8abb364d2595a07ea86e3550a7cfec2eae55db1994751773477269961831b26914a82c377303c2accd198067b1560c861cc76350b542d7ba65c9a4733f71ad0cc6e3b08c8d3bf4ad0c90dc7a3ebd229ec7a654152454f2f7c199fd7a2b2e3f5cd18933946a8fa34ad236367a38fa456fa0b6a72a5bf921))))))
    (br 184
    (br 135
    (pk 4 10 0x699593317a84131e96c7e1590accbf736901)
    (br 4
    (pk 9 24 0xd579b8afd730ab3a446358323b93d5912098f999c7a0c87413db2e228bf19d679ed47f91f74ebe5afc55a6b999e65c684d3c3b2c3385a38f330be919b68f9995a45fe65e3c831982bf97df1be67ee0be0c17d0b0a7c0ad656a3e3e91b199f4799907c4336adf90c10e398f7c363e909e4e1a077d704bf334b5aa93e870acd093e1337eebc7d238cdb738f18f0266afd10a1a040da97c1808db8849194304ac88475e4da51db4e3c28f975f8eb5b8f335f2dbda8285a2cd9e58ab4cbf21df1c5cc9ec25762a86c925bdabf5d793c97d1286210c8d48f9997e8c777e0c7e4cf4803869c7942ad0cc9697f29438c334101b552e6831c0942da2486de5c3dc192e8e336141bf2fcaef8242a37a4baf1b723971e97d475f2cdf85ad6affb4ab483e219716b56aa71f1fc981b83ded1f4b9855a51dbe39335cc7d970660d95997e0dad465d3af972effae6d3717bb4c5fe4185a8a2853c909be3300c7d36ee3da486868d583066f6d69a43918d5ca8ed6b7ee28f9be435cc2141dd5f2c1090cc82b32f8d48d737110cf2c8319af96b9df97d20e1a555d6a41ffc31ed54428a4b887a4490143336170ed6a8690e3ea3e2ad546dc44369236d1f8b)
    (br 54
    (pk 6 14 0x5e3932e20ab8df8b0bc09927e0b8e32c4f9d2f00d0955458077f4c00b2cc91a386ca88b3dafee60c815feb4190f2425730d905b7e1ee75e0b099e58beef942053e3a55)
    (br 74
    (pk 8 25 0x1b6c91d6bba76b5728848d1f6b034818743625062b6f961965f589e70a3e662ff8f2a74e2a97825d091d5081308a96d349b0cceaefb97e7bc7ff90b506c602431766936d50d9edfa0b2aff9d3de82ce93708431c97099918c25ae46bd4725ca8877e01a3601b0954099904ae99a92075e04c374e743c6bcb2297cea09b591b089bd69998ba3e9a16bd1501f2e5b6132e3cf2c330241a860907eeff9f9ca818d58c8d1c12473f559249059ec6c51e3682f7199ec3d21a6a68885ae5f48e0c1274bc508090c2d04beb8fd3)
    (br 125
    (pk 7 17 0x1bc936c13472331712755ccc39ebd2e9931c37acba0f9a04d0fbc1509ed037b87bba665b6cd9e5af586fd6a826c2f328f01e36d597034d7b98850483c392fe1308d47705dc5a4972aea63157b0ab5a7d835d5999af422cd55e86601d7d39d)
    (pk 9 32 0x36e50b5db71636bd10e69c54e3dec83d28d40a82e55cd7620ef4167ed56b5154ea09936e53246090b3a206cb1fe752372b8702826351d9a2280f3523dae788d742cf7a46fa37058ded422848a8bced5505998e02d1d8d76463a135548704f0eb99b89219078bdaa11f6d5a3826124d4247b562b495ea8869ceee1f0c160ffd0c99e8efd6f695ae52aa0d1f1eae6bd09361029188e64e97ad2f71619e36b8551984ca15eae704862f45a84b63f7290655ad5ff5dae646c60d8947796199d4cb71efcb3f4c048cae62a1acd6dd051c36f06c22ad6a2f6a0b69931e33baf09219d21fe748fe4c9731af60f5469d551db3669cdaa36d10bebbad50817dc3b0d1f42d26d7cb0587e66c264457962aa996d51e08a133aa71741ab437ac2186432f4e39195a33dab875084aaa90821c275507a0ae7422f2b5fa3a9a72bf4ab224c1d6b04eaac735ef69068a412e6668e2b75e0450dcd51013969b1848766a38aa74e10de58ad2af709390a99698845f1))))))
    (br 194
    (br 54
    (pk 8 19 0xe5cf8f81771698cb4d1964d815d849979c9d4c85e4d950fe0cadd661e09ae9c56d61e986ceb1c3a470da8f2f1228408c56481fca72bb6b52dae6c68f90c122de681a55086c963710926a81230947d647026ab76185efed6a132b32d8dce1caa4d726adccca47c651e8c5b9968e47d67224cc3fc2310ce573d612677e0f7ad34da219995d497fc64557e2b97a06f701f5)
    (br 74
    (pk 8 26 0xfed3835ea44f37eb8f72d0e7808e96ccafc32131c78b661eab43ad6243a84dfa30c9515f558c82550bc7f05e21153935833256acc55090c8781e831cc9bf9a25d5c13630347b2f196f696e3620abb5c2b8969b1ab534fe5b119ee129ab73923d5523df96d8ccbac59893f9b97fb365feaa3e3dd9742095f95aa123eae7f412a9ad196ad393233d98b9db2695e5c8d8c7a6d3c732dd394ae4d31735632b4f65d8eded6b1b3dc04e5e6915a632ddb10c6eba7f027269d096cc9982497d3cc1371e3df5)
    (pk 9 30 0x1a6643fce826d56b95d8dbeacc6e198e41892335c6788674bd469ab8dd6609b559e7b3a99e742a9a36368efb973a163091ee9a36330619e200daebd5d0acd1b9557dc13036fcbff50f35c5b8d826570066575e3e84bd75809cb85beb16e872bb0f49e347248ebfca188f555d7897f4bab26dc46832eeb6b826c66dd14d27d970cb977535a11e959cb9ec1fad481b4d1e71eb3069a5032a9754209accea0695a045f91b8bdd9a24f35cc4d023d3db482e6b5b83cf31ac48b76b9ac664ab8272e01b2e81ae9147d5f9964b8e4b8ae098e806b361915a67b8ec6d56fa8fa84ff0491c246a81d6873a709df4bb1f057bfbb4200ee62dd24b4c74309e79422f24969a069a15a06cb826d3577b937599e8ea3f198c5e6e364b81aa3d9eda0d56e0f1ae681176680c8a2de0c8e135ccf6373223f533)))
    (br 74
    (br 224
    (pk 8 24 0x1967b9df0942b605263c0497d35a572b19d3c7d6473ad5b32b8ede12db1809a6ae3ad579b3c7b0119b95fa64cf2099134660906391f333bb566d8edf115b1c046676f5a6dbcdfc309dc33439dc9b48f6af5d9b3cae39326da1ae9c74f3b142fd5a333ffd39dd2f8eaf58d9e573cdab8671d711bffea598bd97636b163641a8416972d993d8ccd31b25d058dc5b526bfb2542baf436fdae16f27d43ca120943af24b6c646d77a9f8547dccb1b566dbb69a19c7237ab0dae5e2b83f5e9d46ca3c6638b1d3f8c330e399eb0f69370e0b19a1166175115a3ce3e1b19edb50f23979ad36a1fae07b0ff40f6cea28c0340bae974c787ebf7b97d8213)
    (br 135
    (pk 3 5 0x5fc8cb56b2350b8f)
    (br 244
    (pk 8 26 0x97d6fee0f014b82e0c91330cf58f2efc71126cc8f8c6b4c9f610c3d3348f46228c9f82c48d5bcc6c331f65991b3dee2484ab8c5c4733ee068fb1e410c1bd612c6818ca5f0d4fced9d6d7567bab879e2e3dd1c7ae2068791935b14166b0d83d2245cae7f698eb3cd5ee7bbcc043c84c59bcdb61985eb8e2f3e1c8f9672e1b01ba35b8a6cd9acc8fc366bab27936c3beb9afc39677432b7743)
    (pk 9 28 0xd6067a7cab70787f045f5959ee1cf3c915bc421dca3ad61bc2574771e54e26950e6574bd1c78067ebd16d759826650cc7e2445691f1e666beb7ea1d7413126bc20e9995d74135e9946638d6919f8c994aa114ca3f10dc33c78d9e72e16d6cf10914be83d0be6a3a128e3dad30c916132ef7232b8e999c7f0e0defa1c78db59965c677e10ecb70fc4c3178fb7152c9e4b770ef3119e6e5ba0c8b0992faf34d28870df8f50a69c99b882d3c83d7413868d2999c525d5a01c183c3316712a9a525ccde64119f4e4dd5001d9a3e67ad435a64303da2535c7df81f8db5cea34ec206a6c881264c8a3e66e3ce75a5d2beb0134b4cf66d7a231aa6af585ad7f06826d397e2abcb9769887e26941faf584742dc72456c19747dcad300c3c8212a8601b288dc48343950a86d0574ae21a85e6388347e2f47c561a2483234e5bcb93450c8dfa8ef747c32437116fa610f5a8b72a90b794367a698f311c55315c78f4f36bcb8e3c372e79adc131e6a13266451345548b546ed79750bdd86fc43a0e09a683c4e25f45ee3dbe878cb8681))))
    (pk 8 23 0x175e1ef55f8cdb89e598630ff2dae6ded5c3865f0eb999fc4338be46c31f619e3a149231879ed356fd3ed068d6316e66d69b563447b5aa8bf866d996336e22c33f8b2ca1d74d476acdb7f19ef5659eff96b336d514d028eb564b11f196c657357892419b89d7f2dee474201d297db14649c48d1b15b735b8dbb69c75bf48c8b86601908aa6bd733c377f429a8e57a1c7aeb3d6a23a75631f6bd1d459af874be8be5bdf5db)))))
  have chunk_29 : ClosedState (140 - 7) 279 (0x50001100000001000000000000000000000000, 0x401000000000001404044045414154440000000000000000000000) :=
    (br 82
    (br 133
    (pk 6 21 0x1e1ffa6163a1b4284b184f04771abfe250d808ab1863dfa8512e6b5cbb371d29c18092df06df96a1f9c858a84e971)
    (br 109
    chunk_28
    (br 103
    (br 84
    (pk 8 25 0x173bf710e35138fb80706218f1ea2a15d1554b6129734f3713a7f7bfd691c818ddfbad098431f38b903ca9067e5fb8a3e3761178111f89cb3c55d241f9309b47dfa2a8d435ad7b942a73fa6c18f5a5f6b880a984b011f8aa1e5c1f4e65ea6b637b98e5afb5ea6d2f96e47ad2373d808d966722a931e53b5b480804a71bf4e12cc8bfc72e5fb3ec53a7a891b1f0dd9e2b5591ec7176bf7229369a6d3d80da5c4e6391d358c263db89c9b5be5a3bf8a63d23ee5c555453ed43d39d639971cb94f62ab0ce3d386cdc3715dfecd85641a98975337614d25dfd3441747296cf23317d215fda154c9ecfc83229533)
    (br 184
    (pk 8 19 0x20c5502fa1e9ca625b4a38946fc441a6f1821b173837e6991ca878f4067b3c9aac826d3714181e5552c09e90267e158dc087ebfc30dac38e159f70ea12f08734e6d8bc6e2a9edac6c3f33c2664d229f4c13150dc7c14f06e4a10215788c804bc2b3ccda9f5d1280c704cf600b962b0af1df83f218a104cfe0c0236bf71129b62fc33c9955408ad2224c2b4501d7d09ad2fbb51ca9c4a1b14f75e458f95933)
    (br 70
    (pk 4 9 0x397169afc5538a361bf573a1)
    (br 194
    (pk 9 24 0x477152ef534cbf2a2f9a8319394aa569cd7c419679a5969abb06f50d88caa028ec6a614e6a083d7e2a86de62b8cf32fe09a691813c6637262e15b19b9ec5ba298ecc02597a1c43636faaaa7f8c8063704d6e22f4ebb1c2a29994739598f4b32b3deb00ebf8b426d0c789483d5424c363fcd54d54ff5f4a11af17238ebf6357156e7b3ccdbe18438271daecf69af9647e221f66c2b9a7992488d1f8a1b15bf2cc53285ca690e4b408ab4d0a41eb2b31adc2df4ce57cb369efc638cb06ecc65c719c3143661b298c86645ad02e2196e56453fc239b8927b67b5cd7c46aa13f84a5548806e8adf9661ff1f7d01ae7eb48f8c69c17619d4778a34431f868cbcf372ab8a1ad30dc6b060981024f588315449b95d0dc4f70a00d0ab4e01df4021e59aea858c7567b2c8c2bc92b4e00f7d04cf77e418bd2488e63e281799141943eb4a6868cda34db924ba197d0ad96df4c60334df7c98a8f4f1e5a04d3c8871b88ee94c64972afda6320c6cf6115fb88ea645ff163b68871baccd5a6896e29d0c37531ae79769ddb36c64135b8238e2a9ecdb41936c766536b8c9fe71319594dac0465925734e84d38fa0c6bc5dcb33)
    (pk 6 21 0xf7218c9d4da4d8be851f00c8afda6b335c70268c7f9a66b9b7d7e9ad7efd472a6b1558d512359bfeb9f1)))))
    (br 111
    (pk 9 28 0x87610ac3b1c0666160ba681ef2c164db8b782cde7e4d5313ede1bed53417714296e8c7da66020142c74be9ae38c47331b8e91e69e61303f4c028eb31cbc24685418040219e3e73cb2b026159e73a6a826ae013f2385c339a4716924e2bffd042d20f8ec34b9145632f52ddc5ec3c996e6f2b23209a380aa29abf9f1f85bf819afdce16ba1271c59b2491f4aa9afd3c9b797e5b8fc7d4294e16fe3245e5064cdc50a5ba5deae5d642a8f7e81337815fbd4fd531a719078bdacf262abf9510e4fb5d1caf1fbf6350947fadd74a1df4cce5372fc87716f006879c8550fe9fbb53f466298ca3bfbd8558cfd1199b89fe42cd1a842de2ce2323310d063f6115b9ca65e2dc660bb9c562b219c77ab975c343df123b7a69fe097ed2ba7b196983cda05bf6fcaed3155aaba5ba7d866a0cd79e37a9c169b27f18d86f8540ccc74131f81f8574221b154d2a90a9aae45197ab3dfa027f2dce502b2b72ac70278cfe86bf4ded3228be7c6f018225fc61b7ea5c04fe2f61698ebfecf54465c60c9a7ad6d31f)
    (br 169
    (pk 7 33 0x6a8262f8f719ee842182826cf2ab4acc7e1114f08a6ae09d61ed4c58260998665e2cc29d0e32a928affa35608061272c7348abf37c550ad36fcae3347ce5aca8330b7b8dcaafe0bd4d7e170cf4e0dc51deae5)
    (br 113
    (br 129
    (pk 0 0 0x0)
    (br 99
    (pk 7 19 0x3c7e83e9f7bacc133fb09f95fb59954da6ff89b2e0df7efc9bfa55184554d104d66574d4b95bbe1594c1e914d739bcdb95a74cc01a5e926b299b76d5224386a33ce29fe95d3608114dbf720ccaa24978f89bfa353f81)
    (br 119
    (pk 9 28 0x6f4ff1e31b3d6e7f10cd56def9ade862f9685e25660fc4b19bc742cdc6afb92f9b8498275b1e1019a15b94e098ddc78d421e359ef8063dfb49f636d08665a9eabcc74a132a71ccd12d66e2b5c50b93b826399f43432b70973c53bf8a7639698ccae593ee71f9ce3acfa5aac576e9a62ed71fbdc6516cf4be7f53244b7579a89138aa74344ad283ea71f27c132dca153890a62cdca17b9eeae354b47f6f8b1d0918425cb7d2d0b2dc4a7ecf56850adcc6a704d6635df25afe05f08cb63126f36bd95421c4bdc65f38d53e15cd3f810d3026b707bdbed10d1ad2a5d342b72643d123d9b8da04ad47e09ee0772bf73a8dc5e0516d26bcf0dfed2bfca7079cc351f156403e70daf39bdcb687e04539f3541a5095c5ea4cd0dbeb48aa7a1ecd29ba7c7ee7df0fc082dce992e25c5ef9b4f7969a656ba3cd773ccf56cd19ecb0b702a0f8b5035ee8d76c04dec2099be9fb5d1f374b55d2b890df746e16fb4da6dc4b04cf7a134ce58aa120209b48fcdbe702de672e2cd143bef60adbd5c4b535508dcaf73eb1ec65b96b7387197862595e6dbb62f5d4b537cd535be8de1a391a89b1a91732e5dbe03409ec575b826370aecdac72f4cfe31b)
    (pk 7 21 0x2ccff8ff54a6c232c2b65c66ad8a259aa131965e36a7ced27296abf36a17c53c62f7fcd40def8270d1cf8e7c1aa1a9f1fe36324d82ebf29806c645570d433fa74d5d70536d158db4dc51ccbdd0c537ff4c96594d8ddb0b15077c647effa9cb15056e6a96a2c535bad73ffced3acd6c61dd7e569a73558cff04d74e2fe929aa352b8acc32d0231a98c8fd74137f))))
    (pk 6 16 0x1a5631ba382e6357525ca72162dcaa4d2e8b50ac51fecf05c4b7e4ff10feb77b00fe886f5)))))))
    (br 162
    (br 119
    (pk 9 24 0x6f0b1f61262fcaac7730f77337a358c2d35fc12f556855630b4d8f8f6a70db6f2aa67b58fc679c156e6546ac73f93f486e7f230aa3d8e47f19cf348ffdb7637849b46eb32ba68595ad563014f90e5cfed39cab0636cc225ea3d9ae0cc98e3e7a9547df05532469f631b4ab7ce51223837ac88a4f63d390ab3e39fcfcef8177a96cda8d1e9fdc57395e6dd9e9e090b2ba7d1f19eed53fb7df68ddae56919ed3e6d47c32b35723f17cdfe7830493788ffe461f1e45df92973cfabcbe91f8d3fa6918f748546f8fb94e4b34f10f8dad10ee5df04b1c197d30c6c344f20f7c7e32e51bf49ed763720da63e8e02f3e4cecb331cec7e672dc6b72de43a352e6dd3c4acf36b5c582cc89de38f9ae686f73cef48b7ac7ea899dae91178c521c5b0a695cb74b9b41ed20254c7762fdee87c9b6b6b99c4a6d17fb34b1c71b)
    (pk 8 26 0x6739c579ddf93b2457edeedce5ff1637c0cc3fadf8e2f278e97e25191f589e6491f5349bf9cf60b9ca5dbef70f7bf7e2dff197aa441655078bd845e8b12752fd5cd7769f1b1cad52b51f26ce5bed6190dfe8fddf8775a3cec588317ee4772a3eff808aafdd25fa0e0623b6c960d8ab94bc23b794e91547dfa030c343b9c5edf760ac70f9a472bbd4fed6fd07ab9b08cc186f73cef582e3b950339eec6f7f0c97cd0aa9ec63fbd95ea7))
    (br 186
    (br 58
    (br 115
    (pk 9 23 0x293a4f948c721dfa7217c1be6da93c6f7f21b0be71ee737b961793c7759b950bfbec21ca1bf922562aa4f339b62f1921c6fc20184926ebe378d80beaf08db66b8a7cf84362dbb60ba5dea8e3bac46e7fd06e5f0db473e6fa1c1b8f88f85b41bd2379fd5e2999daabd3936acd2fb4b587f53bfaf95f0b37fcca8cb3dc6c65e17390e36e5f46a5c1b8f9f2434259cd3c7836c6554435ed1f57857bd9f22a4391f830db783a1d97daddb91b0859c9e58aa9f27dafebf3debef630b589630b295f984aa3ddee0facd90fbe73824cf9739ac2e450ea9b24b657bd90e2d4156d27c88fe8f9157ec2726321e533fb70a7a0d22da8868d2b4da9747c5e3367babc7bcbf4908a55c97fca72dcce5339cae76d45540afd634d11f67f33bb7d9b1613c4902758bce4febfe3c9f5313ee630f38ee7f164358566bda3fb384bafbe4b17e66f8432a158fae6de5cd060bbd79c916957e98661d7c5574e42db4c38f821a4eb6d4af43f1)
    (pk 8 31 0x6611403c2165315a0c0b9922b0d66e384ad3695e1972c66fb8f7c94c21c194b4ae65b998f7c253bf066178e19fa804b1efa7a5f049ab4cd2d3699d1dfaf52dda5731b7b17ea6165b9ad0665c5ea12332b52e7202cdfb3c25b9be36568e55e9f7b45a6d36e96bfe9e8ed25429ae65cc596effbd84837a5ea3227f134a1b3cbdf38cb433a50c1b712afde512f9b5eda4173929714bb95eb1f1a4cdad0e2dc9e1b12bdcca9736b4906648709397ab7d7f4914c339fc24aa1a05634f09f7e8f9cb0ccc33ee152347dbc33da8f67c86d48978f8a6daa4c180af0dfae84815ec651c2b1b488671691d1a3ea4994a77c3261a9e906cdf7b5250667694736a3efd11dcc5955f3))
    (pk 9 27 0x167f014f871fca0bafc9e6fb14e527615ddb6adedf47c6f5de1d68d6f143455155d830e33b72d8b4911b6be61b43853e52ef8b48ca0c4f2a41c7c9dd24c6da1edf98def61baf98617c33cf91faf93c05f31f859fc371a1dce33e66cb9a7d1f5227abef989ef9955da742fb193b13c6c5507be685f19832496b5a5760ad7da7899cd692d73053e22f2599c54fedf9f0bfd08d5f17896919dae6c2122b474f9ff72e1b79875f6927674832f263cd69f66d0884f17aec22533b117d6d246dcddbbff3e37bd83c3bf335ba82ade7c8be215f5358d9f346856777e30f1097ba0c65a305788b7ccaa38ba7c9f3b6941e83d5d98db8e5d7d5e38e335a524a57e7b155f3ba3ed189da312df6110e2c3f233b8a81b2ae2b98bb7cf88af0e15b0919553e25fe9755fce0492add8063d692fae1c0a16de8305c4371e7cb8ada96e6d37c25ea0b8f4b7048141b8a6d35b925d97b6a8ee5837860dc341a487950621b7dc5d69b67659b7cdfafb8739368aada85b9d86869f26f8f9766737b31e57b0f5502e557324933))
    (br 194
    (br 103
    (pk 5 10 0x22ee2bddae6735b9409af89eb1d5f3899d67fa7f)
    (br 115
    (pk 9 23 0x3797ef546579b5fa10eaf7b9f96337d2467a7fda37c7545c5393f448fecfc48f80c37a3d2678d81b419fff225bf50d05c6fe25d157b717f497ec89a51f72d1cfcdcca4a99a0378d1cafea918a6449ee3f923b88443683fd38abd4c0975948e436f537e9fcb8b9fc3968304986fe4fe8e21dbdc52b7ed0a449b59142464e5c88c6da7f714e5a7809982514d3ff23bb3c25ea1b5f94845fa7f14954e264d54cc45e547df1f69fc651d2d6f9eb493d6e6636f94d34788cffbf909f6665a3b5c657333af46dec237b57c9e674d2b8878f89e7ab88aa74e5bf21adb222795d5e57ddb4715d4d2e6fb7b910e0472bf487fb48a47578bdc3bf817a75f66a4dceafae994af5ccced2edcae7f4dd629a3b6e26891b2ae5df1232832bb4918aa53475fbd4ccfcc8b8a31b971f369cb344fe26fb8fe803b9824c6a1bad)
    (pk 8 25 0x1351c2419a9a384c6b1accce74b751e0b8c95c33e561973b33f84921a25328529b0d2fd377314d24fd7967213f93f79da4aa14c6655f731a0c3c5e033e54d955ee127256b78729b72fcaad29fc43f9739bccca4e580b5a0d2d7ea929e055e5fc9f94f3fbf75a5f8db524367ecd2ab5a3e8fbe1bc66c3b994dff1970edf2969e211a991ccd7e36b94d7110994ad47c25062f37b9c0ad3caa46f50973a69bc1e2f4747c66fb77daca86bdcc032915574fb5736d9c9c7fe419acaca85514e0efdea6b12198aa8fbb7397eb594d1825eb6661874ab5deb1c125eba4831fd3deb4918cacb65b8bc2422bd7fc65ead74b4cefd695cc4f2a37f97b)))
    (br 111
    (pk 6 17 0x26954eb498b9cfae1f80d924642c8b855194d803d637fe4674726c561647f595fe33b1a537eb6ab248c8442d668f82f941722e4d8d906d2fef5)
    (pk 9 28 0xa759bf20aa9e7ec18cdf33f44f3f2999e6584dbbfe4efe7ac3f7eddd7c1b8e471d277066dc8c8e7da33f132fd4d0ddd837ff0e5d26538b6f3b162ee3ff30671caa418cebfce299efff4719728651ccdc5a5fc6a8cb3f8fe2f09672252c36b914cc1554d7dfd7e124d85b5cbf9a6aa361acc4ae3063dc7c16e53fbd535228f9520c2453caa57f4bf0205ea8d89fce0646c322423857a3f59bd47a5218a12653fdfa6b890e9123d61542d86b305c7c17acde123f299229e12609e512216d60ba1ca9db29717155ffd32c244aecc8dea9acf57ca616e3f5c6f29dec539f935df26b2b586b34f7b0f66510bd7a9c22fd2ccfdafbe60c19fb811c93c4216fd7af00c7e7e4abf89e8343822fe5ec4989fca0fff729b8b3709ad7a3fdbe9b602e508afc549b664b57e2c24b34d8d872e14d13e47594c05ee6d9fa55e79d8a7389c458cbf48a02d286404b3163657caa3f4593549accbf2ff06e5a487b1f80886d71d27c1b0c87090b29b9c7f9a46010d950af2bd7fe7e4d69a5383728093cea125ff09f9897decfe6586c177e94d49c7df))))))
  have chunk_30 : ClosedState (140 - 7) 279 (0x50001100000001000000000000000000000000, 0x1000000000001404040005414154400000000000000000000000) :=
    (br 134
    (br 121
    (br 155
    (pk 8 37 0x1278732ce4a49fd7c027f8fb0b096aaf5ae3a47be23a88772a1dc877f0c75f5eb876b8eaa291dfc314e9e4dba9686aec07a78e4dabb62e25412dca48d02a89bc05c303ccc02333ec117f1cb2b4221f6a32e263e8968509a4b3369af4f37e9ed131f4549f3e579ae9f6193f763aa8af58c3bbf875e62dcfd99d0804a801c168b35e261d85379d4bb7b6faacdf50c3e17b48d1364b7b49e4cb4353cf3119971a6f619ec66d766ddb52bcdc028eb0cb6754bb19ca7fb0bb73968e7b7170143ea49bc75fd3f5859632cdc3bbcf7c7999b16daf1327936e21e1a9f6d44b2bc1c0f06c1df684534fed744d1cb67e8116e0956970b155d96e8d38d2f9b)
    (pk 9 36 0x3f1bf7e4bc6bdc66658fc3bcdb3dff4139b12ef361936c6d596d7affa937edcaa8efdd0961b55cd06f9c0346ebe03866073afe2aca8746a40d180b1a3e2a0719b547e837369836af9fc8c75040d27268b05f11b82cab3a814740e1df7dcda6a0f0816333a9cd839c49c0a0283c2ba675f8fe84c62d9f4b60e05632b4436f96e6d1e89433020395610460af5aaff9bca77b8a70d8fd7aff8ad02df47a419f1503c18c306f742658a1c22c3316e874b3c8dfb0cd3e377fcb72bd9e46fd9eceb4c9f1dc5466fd96ce6c1d866890cdfb2dc0107aaee8499611008fcf91296e6de7bdd7a75055ba82ec96d4a4ad729b4db39c62dce93b5c55a343e2ac23b8744677162962cdc0b1a9e64296e75565225233dc4c639f3e87457a3584b76b85aeccc7742949d54e5cc358d13b381ac0cde5b4d971567ebd6b8ee372333858a897486e0e3aae8efbe44d879b8e0cffdef9999e36a1234f))
    (br 91
    (pk 8 35 0x2b8b0fb9bf77eded5f2c125e7cc704e780b58fd5f1f4fe2b6840b1ac719f11ddcdbf47b830ddcde144c8dd32bca74d15bd49e2e81acbb58969fba6d736d77ecd088255cba7d9fb426d9926f06f5158bc53733ff4b3da38fa366f950ba163f6d51315120bb991b097fc5a64ef50d9737f12b7d5608ee77ef50d8fc8ec2a115999a6e2713306624938fc36ab390dc369a658309e26e6debc9f761ef7c8707)
    (br 127
    (pk 8 29 0xbd6794f76b15ca2f5097fa4f6b98ac2454ba9ec23b88305ff1a6d17b95fb52c7710383a13d8d6cbb982fb99588dbbc26bd22bff09404a45ce0d4e2adab49ef5520d8cea124f332857ecf7baf45ec656bf5a573612713445e354306e552c55a44e25b6afd98ee687cfc9ad36d5fb6a894ea09ffaf4f6c6d22a04999969b7e15dcca1158d5ea53bf69a7e636f55974ab20ee70a15e85be96d7aafb3dfb32ca47ac67b09e7d7e69953794e113e9faa103cff9b0acfd4d09724db8319b9549088d34fba2a87d4b2af7c648932cde3b8df84ce35736f53706b99d755e5c7e6be1271e8ab72d5524a40f7b7fd0a6f29cc929cda68679b54e47ac6d62b15dbc9b11a258c1a5b3dbdc77bf692fe68dc557ae6dbf1c83635d37ccd7307)
    (br 90
    (pk 2 1 0x4d71)
    (br 186
    (pk 6 19 0xfc2d85fb278a9181cdab98d7c23361202d68a81e391bfa5e7d4563b9ecdf8995e1fcaf5d5ebdc66d1319dd8fdead212170a35)
    (br 113
    (pk 5 23 0x2529e6b4d7307c69733ba851336cafbb1503b185b08cc2465df2349d0a3f)
    (pk 9 41 0x5cdad1c5dc73350976a12b33a263f2b87a2d346f2acae913cdaa75391a76b557dc41a1e525cc951325ae7b484bac03ee6ab44cac9bee65268123c342b2a4d2b99b185977437e122370a68fcae2a07978cfd4351fa3c3eda8fa0b3b72ed0919fcae216910ccb7fc0573558ee25e3b0f1239538c344ba39dc05ab70e3ac332d8caf4357621b6a7e6701e0265949ec0ad51d7babe7f6139698f58ca15b8866d333e8670f98c7e19835ff5ebdcb76b9962a67233528f1f84b8e783c80371c71f8f4b67f5d691555c4c55b6ad5338582dc7c6b9a9252199d6b9ec8d5f3f99c73aac59ccb8fabd25f88ab122bd08adf8ffe98fc573bea4e850a4c06c69ecb71265840ccc2433e74bea48fb8c97d733ae63d2d855a5f3a895ccbc97655e92f949d8e5d8f93895adfb0cd7ab99cddbfe097ccc9ca4e5496b973d9bd7347ccb7baf5ff089b5ae6712e904e9973e233c25ae670a19d7c546aabd09fc0af7ea117aacf6bdbb6357cb98bcca118d1f4ac526fda7349beb3e5d06a65728963b93a7f5a0e5d85755b085a3455424e52257aa26851fb4fe82b7add89d3cd3df)))))))
    (br 126
    chunk_27
    (br 90
    (br 129
    (br 133
    (pk 0 0 0x0)
    (br 121
    (pk 8 28 0x91738ad497fdaaa6cf7e9cb047295cec743fc08578d3d76650882d1696e65c27b276054e34e7b7f6a96e3ae761bf53d769f00bf4ac22657284b3cc90bb54738f529a29f4c5e53e6e355d0eb85498dc0fedc0f81919a704dfff99cffa68ae7c58a6523a11fe0a57856c29efe196ba6ee59cafb4af1250ae9fb049fce26c15e49e049ac2538ace8873944a3ffe96c9fbe32b952e82a73f5cb1fff2e7161fb222f1838ffa983c9efb7481eab)
    (br 77
    (pk 0 0 0x0)
    (br 101
    (pk 1 0 0x4d)
    (br 181
    (pk 5 16 0x9f84259e8e9a822b253c18dd1d0ad6b54258c549fcee3ca616df)
    (br 151
    (pk 4 11 0x56a7e75f809490bc7896769f6f9565dc1)
    (br 115
    (pk 9 30 0x2daef25242bd5637144a2aa67369ee1a91af5754245bf678e90bfce6d63714ce2e0c1fe0d50ef277069e1bc8d5c5161d5333839ee3fb5c596c745e676d8837e97465a0fedbc942e71ac34919a261d68b14cfd83016a89692673735949839f01d497b0bc2ba49365e54c87c6b2d592d505eb0afb74fb3c7cb940f845bfd4f3f28314e92cf52c960d4f96a72b1612d58ebb7329af8443b2c5e8b76fac919bbe29d35c9229b0dcee2586ebae2e9a25b6c122bd51bee54d27935c18b6aa96e58e4099c4393c6acf9f0e585a9f9c29c34cfd67f61fcbf6c513c53e78a99d493fabc33de3477ce44b43e3a7df25cd50f9cbf22b2054d1706e535839874cda6f9bf067f4b814da726e6fa681cda455fcf9491b4fbe041737ca9ee0872bfb5ce61ac30935d94e7339dc2de1a113f188386a1c676d834efe4f33bf26d02c1179fe2bd36ec4f1bf85fa8f994e404e99ccb698354197cd2062f0511f4fd515e24e3ca4a7923ad791627a9653b95a7ee1fd3e7c0b9ee083fdfb06ba4d9f094139729edb43a7212fedd984febb129b5ca0b949c8da2c4b36d1f013de799)
    (pk 6 23 0xfea76789672c771a872a730fede4e75590d0282a870619ecb2b60e7c839a6b46c7761d3a814253483baa5a3ee5635434127838fec66ebf71edf0b))))))))
    (br 159
    (br 115
    (pk 8 25 0xb02d4d06547bb19547e8e328509a4a3e25390ab688516568a8c8fd1c6cfd0b298a9782f4c4b60d4843f6dadc794e937c1b6d3a5d0d61a591d7f76318b00effcc76f3c7f531f918aa12024bfcda66d694b60ba97047f2b8ea5acb0bbe32ff4da722c245e37cd6e8263205ccfd500c25f32fc492b65c53a3c21394d126c1715574fe6d01396564969485c3486c690fe3196649929bf58d850a96ad71fe36e299d7612fbecf7ce0c568fbf404fd1d4e3954d06163f19106868b1b058284948e83bb3e10c978a704095858fb6cb3959d3e2fd36907)
    (pk 9 34 0x5465edbf48a9f6196e2a8d8a9cee474ceba3cb7f290162a2f610f320782a92d32ed67eab48cfd6b17e78522a555d3fb58bcac04ff4481b2adf805fe94e6a36c225e325c4d8771abfa5dce687bec920a310fde4db5edd61391aad66a72cf028962b5d4fb4b5ccec2360a773b29548a21894db4fb3c222f2312d8718a4fd1b194fb559ec26712918bcd0c8a258ac354c8286fe4fd558a40c196dca412fd069f07a5c7e32a595dac6c8cfd051d6920e98364b02ae31b04c43bfb6c475f8d91f6e63a3c18c6c5a09542ac342e0e918860212bd3a9541b972d98b9fda5ad06ce25b7ea4ccb4bb9d744b39338d0d1a6895ac621a1a656929531783fe1afd1fd3ec304d777c53e70ca9178a6c9078bd771b5a3ffc3f9dbdf4bb184afc5661f739cb61b8bac504c4b178eb5e110efd4740c24747e56a3e1b52c96cb9ff0dad8a78405062f07b5950720db4538e52aa9a8f69bb1aca6c7be2bf3))
    (pk 9 28 0x29dfc74e4130558e2dac22018a656f701f19144a4f0abca6d67a9229e909026763bf314e47168327bfea4e9bd4f5bf0b6a1be5b0a7d0aa632bcbdcce125517bd4363e46e528512a928f97efd4b50b3b1609197a84c171c7e8b1cb0990fa42b0b9702436ba8fa145a931d524174f93c5e8e0de97a8ff580194e3b48aa73a7bf57e83f9215fbf316ef9dd9fc9f02c56bd04f9d3ed2ff8bc24ed8af0bb48267f3238af77e912b9c5bb27fe9c5007ce87017116fcae2f694fbed717f4879d9cea4813f7e7062ec74171546aa6d25dbf04caeff849ce2caab041ef9aac326f86d7e4da5a12f9824c7dff0147374fe982c1ed4dab1581a3f2d8b1b53dfb3b07a7c169d844da8f95cb705767eeb276fe6fdf8538341970aea7a40e11d4c1da6d27ec182636a5d1ca44303a0cda85fe9580e2b7f14e68856834fffc72a7df84aab13c1729bdcdad35e4b67f82551bf051c4bd48688517ce535ffcd195)))
    (br 214
    (pk 0 0 0x0)
    chunk_29))))
  exact ⟨chunk_21, chunk_22, chunk_23, chunk_24, chunk_25, chunk_26, chunk_27, chunk_28, chunk_29, chunk_30⟩

private theorem chunk_21 : ClosedState (140 - 7) 279 (0x50001140000010000000000000000000000000, 0x1404044005414144400000000000000000000000) := chunks2.1
private theorem chunk_22 : ClosedState (140 - 7) 279 (0x50001100000010040000000000000000000000, 0x1404044245414144400000000000000000000000) := chunks2.2.1
private theorem chunk_23 : ClosedState (140 - 7) 279 (0x50001100000010000400000000000000000000, 0x140404404561c144440000000000000000000000) := chunks2.2.2.1
private theorem chunk_24 : ClosedState (140 - 7) 279 (0x50001100000010000400000000000000000000, 0x1404044045414144440000000000000000000000) := chunks2.2.2.2.1
private theorem chunk_25 : ClosedState (140 - 7) 279 (0x50001100000010000000000000000000000000, 0x1404044045414144440400000000000000000000) := chunks2.2.2.2.2.1
private theorem chunk_26 : ClosedState (140 - 7) 279 (0x50001100000010000000000000000000000000, 0x1404040005414144400000000000000000000000) := chunks2.2.2.2.2.2.1
private theorem chunk_27 : ClosedState (140 - 7) 279 (0x50001140000001000000000000000000000000, 0x1000000000001404044005414154400000000000000000000000) := chunks2.2.2.2.2.2.2.1
private theorem chunk_28 : ClosedState (140 - 7) 279 (0x50001100002001000400000000000000000000, 0x401000000000001404046045414154440000000000000000000000) := chunks2.2.2.2.2.2.2.2.1
private theorem chunk_29 : ClosedState (140 - 7) 279 (0x50001100000001000000000000000000000000, 0x401000000000001404044045414154440000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.1
private theorem chunk_30 : ClosedState (140 - 7) 279 (0x50001100000001000000000000000000000000, 0x1000000000001404040005414154400000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks3 :
    (ClosedState (140 - 7) 279 (0x50001100000000000000000000000000000000, 0x1000000000001404042005414175400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x50001100000000000000000000000000000000, 0x1404040005414044400000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400040003100000000000400000000000000000000, 0x1414040004410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400040003100004000000000000000000000000000, 0x1414040044410000000400000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400040003100000000000000000000000000000000, 0x1414040044414000000400000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x10040003100000000000000000000000000000000, 0x401494040040410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40003100000010000000000000000000000000, 0x411414040000410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400000040003100000000000000000000000000000000, 0x411414040000410010000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40003100000000000000000000000000000000, 0x400411414040000410010000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40003100000000000000000000000000000000, 0x1414040000410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400040001100000000000000000000000000000000, 0x3494042282410100000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x400040001100000000000000000000000000000000, 0x1414042000410000000000000000000000000000)) ∧
    (ClosedState (140 - 7) 279 (0x40009180000000000000000000000000000000, 0x401414042000410000000000000000000000000000)) := by
  have chunk_31 : ClosedState (140 - 7) 279 (0x50001100000000000000000000000000000000, 0x1000000000001404042005414175400000000000000000000000) :=
    (br 115
    (br 88
    (pk 7 24 0x53838246d2b0dcf7e4f0af4d34a9a6f6279f934fae2ef896355cca75da35ce9a7729b1af2694ac8f4f6b9aec4b6f68d5b571423ca7468f54f34a3d2a1552593f73236ecce1aed47d23bd4267f461f47b4952149ea9e2fef23fc2336e2ef9c8fa851cd1abb0fb736f694e16496469a80985ee1a42abc46dfd8f)
    (br 99
    (pk 8 26 0xf51fbfdd34a5e141ac576e82ded43e6b3982f9cf32bc5b37847a1adaa0d0a4daf4af375d338d44bbf163cddee2c896672bdaae71aa6e98c297c223759df91839958b12caf524e8d316f60f4d71cf5dfb4c7e418e6716e68565b3312c6a9e4d69e1df505bd534d77e4fc29ea9e8309814a3d5bc8d4ad0147739fc5e3f0ddab418b1348783bd05a44839a3ff4301f0643d24353a5fbf69a3b841d16f65f92caf53)
    (br 134
    (pk 5 12 0x8f4923bb57158defc9e7f611fdecbf330b)
    (br 163
    (pk 7 21 0x580e12770cc96f7468e657992f5d567b4c3f99a6c18ff8c83b31f467b611e72bd3382657b0c33e726de6ef728df6b9cd8685f1654b59b95dee6cfe6704cdc3a6f41810de131910c6e2cb9b27932a96e56993eec7bb9865ea12cf10dcda6ae6e50c3119a137e73d2c0719a0c9e7b67b913dce439beb)
    (br 190
    (pk 5 24 0x6b41a447e53095d2495e5ae2cb9cce574ba7cca194f038ad66724f9f45dd54dd4b)
    (br 91
    (pk 6 21 0x41848fa7b1bb5afc1d9eb993c6af52996d1a5cf66f2b5737383d9e67096b6d57ea5ca6f8101ccc4f8d)
    (br 97
    (pk 4 11 0x20ca7061dcaabbc657e8e1430e74b7af6eb3)
    (br 95
    (pk 2 2 0x37dca33)
    (br 119
    (pk 9 29 0x58494b6abf29bd40e0580a24ce2575aefdb2456e4d56d0791813f54f6d423c4f7f2cf18d4a6070aefd1c8e5314c1316f54184bed3d35c7e11e8fa39bd7e470b2252c4b418bc65ce027aa919f22f1595d750d33896c67f4f0250e0eda89ed567858bd8cfeba1250d6d40e5733639ceef31aefdb547393fb549e27eeb5c5ee71941b54fe7ce785de44b67f5a18a4f17a9276b558691419fc2c0a652ecc9c81cd50bdb82c3d099f4179cc654903b54bf1612830136bbd51a570270fa15ad3cd49915d73bc9a5acf1a9fd3d4e6fbd5dba7ca68ec64facc49c5bf15a56427acd793294b5abf918698dee3ad6afc7bf6825bc4b39f6abb6f6979353702474776b9fdce79bb65b7da19a58e64606efb194d76039aa39be530b096a99c73bf37fd4a58253ca73fb6abb3564cf279a87e0d7a89ed58333f6e21c965f9f453853a78e6bf67ef9bfce3e896095e5aee78309a79)
    (pk 7 26 0x7f74077f3cd4d1f1dc1312dce651bb54e5adcaef1de5635b4bdb826218952e64f79220e728b5cb34bb2585637fb6fc8e7f63778ce797e0eb1dd9ccda58a4b9b7da3773c1a38b252d62c2307346bd52c6cf7a18968572df8dee6296a74c2445b492ef5a8f67a0d731c5527372b54f45d536b8eeb3369c7e32e752df6a3914ca4d72e51eb4c24a5ead7be15813f54f))))))))))
    (br 97
    (br 40
    (pk 7 22 0x7390604caefae9eaf32e66e353f8a647ee2af4c14e0d1a381cfe333e6727b5a1268347cc26516b94bcbb7298d3ba81f7c399a94bed4101caae66fc344b2bc39e8fb9b5541229ad4fae9ffbc9f11e96b7cea722a12f55fa92ab0a54e8ebca3ed6dd8fa66296995ec20f5fb3ca6f533c65860f9b)
    (br 88
    (pk 5 12 0x2b5567fb98a71c5a9aacad5554437a9527ac799c83850267d)
    (pk 9 29 0x1e6c6b9aecaf4f8dd47c1906048a39b58b26b77adccfbb5245d739fc1f735db7cf5eaab5f8ad00d554596b51229f8a63726fae6418b729ee6ab0939015fe987314f7c03e393ea6299d39b9acc822556451562deabf3beec5dc612717bcfed35fbd7b734d07ff61466727d47a92399e5a3e6f5faedc585176a79b0657d3e9cd94ae657894f3070d73f7329c5550ae5394bb8a671f5cdd2c070b5d9fc26c782bd1dea11e12bfedc579fc2c8e1f37e923fd84e4cc4b1ba7c533541998ff1f67f1be7cc5d2d3cc6fbb092e7a641d24b3bf0b3f26d729ee61ce9679a5a02b72f97be5f8dde5973bd61aacf5ff8a7851bcfa237fd846e9f1f41dcdeb4ef7a8678b73dd682c212453f3a5a673fdcd7629cfede11e723e9af18081cbbbf7a8c32af5b8a723e99c730b121f5ceb999f4c5cc0fac046eb3631a97d2373a7c2ef2418ca08fa72d3df330997a298bc4312c5bf6bb6158f2369a38fa737de47330394bbf7a9501c15a8cfebabcb8a8b46587be5f50d3395e5e4dc1ddfa59eb07c333e309ad39bcb0cadc8f876e6c6c331d984945abbaaa199fd6049dc66d8d16aecaf45fe737c11fa8cef95f6629ee6c33b7e737e7cb24f92ccc33b1eded2c79ab9b4f)))
    (br 107
    (pk 6 19 0xcc6b462b51e657fda64f3064d48c1bbc04ca8e578e9d79b6aa04ccd7a21c13370629590bdf935cd96461e158abcb7b5db86b222595e4f29a29f1b90f0d2958f)
    (br 90
    (pk 6 28 0x2b9ad47ee753c61b99443154d7150a87cca2188f6b99df6a99fcaf61d6d38352c051f26f78af8ef5359920db47a4f58f)
    (br 105
    (pk 6 33 0x56bca1b8d5176ced1f6e1d0f9e6f263b966599cc6ae1fbc35fb5aec333b9c8da4a5a57a1584d613190111a8a5232fe667395f63c33831b8f9f515)
    (br 194
    (pk 8 27 0x1e84358fd37fd86bad62533825e999ce867ad635ccea02bd418eafd69a92218577aba10d351a149e472eb42488ccc05faab034f37599c262310cde3a2b5ea921998a5209e311a55a0896e664d8f524ea1ea14e95ddb08aa1b0dfb73826d6c64f257ab51c533c6b4dae4f30d41338e778f404ed296988bd8f12c9b2223c6ed956093ce099cf0a35c69582bd24cdac058d1d7b4a2b714435e826b9eb6961344a76a16a3f0d155580a924d8d29234c58323ac7b286621a0d7a75156de522afd58f1d339f62ac2b37bf6677fda6820ba37382621af506522ab1ebcbf4defc6b70e0bbf52fb5a95ae2c18aa96e55cca4ca1be0dfa46d652b9c688602ef530a99)
    (pk 9 32 0x629948c5e6ab146e2180c18ac7704c7fbd465de669177b8aa48acae82e2edaa0d844312cf358a671fe851ded646527341bdd4b0983309f38873ec01fbca491b848b095dffe512c62a963746dcd5641b2df8a70e1d4f0d21a6a1a9cdad3cc771b8ac7d88fad559ad96fcfe1aa98af7396c08252458c917f2bd4d1f186a62342fed5566a3ec9123373cc775999e1312f7ed60409e1047b28ae0c5332f50b9dd33862c6994a7bfef6f134ce79a44af7ba92cf428accabd1dc6ee7bfb1e290d4350ad9b63d06256312d0ad6aeb9cd6aac6f732e6133aa921a70c5d554b4699de4cb3460696c4b11c1488dcccfdbd612c795b8b7e32f52c86d3c187e6a2ac260f52464fe15f7a3bd4a8d6098acae372adfb01337fdce911490ca9428a755a348e8cda66068879e2a793b1ebd7a9e9ce7986a799554abb157939cffb50fb3fc39c3506663f950577e4763c199aeb47f2bac7b6a2c79ab6a592bdff6187c2ccce384ce737d3)))))))
  have chunk_32 : ClosedState (140 - 7) 279 (0x50001100000000000000000000000000000000, 0x1404040005414044400000000000000000000000) :=
    (br 104
    chunk_19
    (br 100
    chunk_26
    (br 204
    (pk 0 0 0x0)
    (br 96
    chunk_30
    (br 101
    (pk 9 30 0x55829332288634efd558b2f57fee6d3148cc2e01a5c33ca6ab7abff734beb5e4554cfb1ee286e6d5580a34cdff4d1197886650e70a29965662bf947b3a97e8ca6835e99443cf3584c1cccc7ea43dfd26e991b63ccf32f5bb008ffe62c79aa88f7b45fe9a257a3ea4a096ee29f2daaaa95ab5a715501f4693c90e7d025a38335fcd1f2bd7e4f2b1fcd9b519838ca549e6d4668d6318c2ce63a09b3dca3314c53dbd24edd5c099546379f45782850e6af3f91f67998dfded310d86373382612726d5a0c77edd66379f455ca828504abc47f33f8ccf91a3f99904e6492376b419a98c848e48d8e92f5151b88d19520f1b8a8fa4396419c69ed33c8cefdb93c8e4a79b11c28b33357fb91a230ee25f33f8c80c120a496b43799abc6e2be142bcd9053c9ea37fccad39b8f99e668504991bdf35cd1fbb6190af637be704bca791f3351dd8c9e4cfe6cfe3282a4e6d5e0136f15439f7b736bcbac298d1bc73298de05de29a93fc172b5a02f365e53ca16683fc1cfb1f3b)
    (br 133
    (pk 7 32 0x9b2926ca687c4a57bb6bd1df5acd74da0f1f6de4dbf047afcdcca4f33b55fa41811e9c9d4749def859343724534df1bd9eb42b9cdfba679d9564dbb0b774ce3f1d3ecb3652694cbcfd4f3569a163982cd696549ba6127b)
    chunk_31))))))
  have chunk_33 : ClosedState (140 - 7) 279 (0x400040003100000000000400000000000000000000, 0x1414040004410000000000000000000000000000) :=
    (br 115
    (br 179
    (br 202
    (pk 9 24 0x3d1861dad88daf2bc0a27077c534b4b1f4ab880a4d8f481a36488e14e2af1f86dc92d42a96a544d2e6193c908f9058f353bfc7d41884e866fc4c9fc35e4a70840f8a71d944e2dfe3f26c4e53a5ca51b71db78bda4b40876015af91e46579ab2c371ebc89e562e790b61da798325d06e2e3d7153a263fc6be141d9d3811f4a512af506db8d7a2ec4621d885a4bcc8f44f5c61c046e520684d9f787428a21cdf808e5923d1b51e51e8531288b68a0289c430886dca61ca4060c0263077c4bef80a15a576a14f9bc84d5a153ed26f2b202fa0c4a18f42d3101f00f90c4c01627252bcf127d4acbfcb2945113a5fe819171af52d62e7944cded2212795e445e5a802d7a63c6bdf20367c2491b94b0a8189cdfe3fc4e1bdf109d0c9f899bd79214dff3e8189c0bc5c9f4f235ef991e35e3b13e3fe0b5a6bd16c14f90ec421b6f9bfe267995fab123cd7956946dc761b3e49e40bec3b5d9334a6f8b62caaec257cb8f1f51a451af3a15d320b78551f6ba5ba442b5e23c8502144de1685691e90861cf593c38dfc482a519314944bf61c273a0fd8be9388127fd42d0ae4ded1f62777)
    (br 180
    (pk 4 6 0x15ab71314196cd23b)
    (br 152
    (pk 8 26 0x105b3ec6c913915c50ae3d797147a7c85484af35e0867cf96fadefd06cb6c4798558740dca86918f32765869c4e8532dfb863266285529a510c4e162130ec93266bd7a1b619442a1bd8adaf29f290ab0e26fd4510b1292fb2609c86930862d31a95ff3d58b8b7a50b6bd566e3e035eac636356fd35ec5ea273e503579b8a4c38dc5b02a3cd3924f834217c992517a9a80293b09d3a6c04a9af8306cb69f2310b889506fd69a1)
    (br 177
    (pk 7 20 0xbf65a15a45e4dd8837632e32d1709e5935d6bc19385637609ee83403c46bff42365909ab4f8ff40c6f1310365a6c6bd62bf5c3afeee528553ebb3950a685a88627412882531ba3b19645f084dd44af4f9d)
    (br 170
    (pk 4 6 0x354cb06daf37b48e4a2fd)
    (br 176
    (pk 6 20 0xc94bb2415eed346a5ccb02f9c994ac39a4f817d135b16cc689a62a9a8be658341ddd949efa1af16a7a1966ae2e0693af15ed7c7dea13e3)
    (pk 9 28 0x618df137aa1695e45c8fd2c9f64dfa295293f04a70560d2f9195ec43727ca8d9ad41923d880b8aa2465b52cd491ee2e4657aa28b5bebf2d2ff22e96a4fd8a52a9653c29e64fa1474af0346a377ab7dbb88caf01a3ca83ed79ea03e6bdf21b8d7f10da689b9f32d0319631bca935456c0d1a8289b3fa50fcb639c96320c6da51ea8f2895105147e7c8c0a5795179a6da51d807cc9a5f6fa7da5636794b8f576288a86c05375dc6a465285e9896b10c4d69871093a6efb2c65eb4edf658dc7b55133cd8a461b612bcc5bc145188f86dbd3e26ca23b9e54989bbc96cd49f6a9be6e0a0d92d4b98c8f2bc51e2e18efa790de4e211c9b122f4b1366799f5d817c565f965781b2d43772c4d8c564917396df40d4b95e96ddc9f8518f10df3e2c94b71436a4c0ae86168197745c468abd0aa8b7d3116c366e2bdf21bd8ac228b2606f7cb6054f962d262dfe58eb54af71708f6faed39cb1fe1ab26f327c248ecd37a8fc9e40d14be46a586c3b4d07f9bbf2d7971758a45d07ea296a54755776bf564d10a200efb8b2d86859f0ec4db0c0bc5ccebc4dd449f72c1dabca5c35fa0ed4a10b11fa0ad7f0e428ff35e85f70eb148b9ab6fe1876a8c5f)))))))
    (pk 9 37 0x37f53177fcdca5692bd92834dafd033d4443a6a13834f53d61995aa2942cb243ecb84a41b15289b97daf2330d6c6be2f8d4fda626c48a5232db557f7a11fa96c0d397e98afca50941b0ef2138475ccb17a4e4683187377ed08d78e96c1f93af455a70341f03422d75e476295925b6bbb665847dc2705107796abd6e874289872957a63be8f46e8508815aa657a9ead7eff2e936dfe11ad9381abd12a871827830edfaf5161f98bb61aa36ff5d7a96d8c6bfddc381a528d8139dceb56d3093435f844420541f035921beba96ed85af2dfebd63508d4cb2de103c0f85076a576a16a894c3f11a5bfd8d796bb0996855b0eb116cc7dc3abd6bc35fef0615213dee86d16811be42e219742c335faa4b5931962c6fb2d894a6791d83ddf9705a87f40d9dc22831f4a2196bbaf5db014feaa848c0303575c4a5350140525a28ddf7526069d3b8ea8cb6aae8a29705d6c5f2c5aeb577d35e5f9f905a62e21dde9380a41a1c202b0ca58b850442c166abdc67fc0abd6bb5665918d4359f4dcd))
    (br 129
    (pk 6 28 0x1871af6100ea9c95e6f7e8bc02c43b14b862174e683bd75f63baccb1d87035863501f6d40abec6beeed58092bb64d845ff6b8bc75d49f52296d2314ad83d422deff69)
    (br 117
    (br 164
    (pk 8 30 0x1151aa5a5c7a82bb6f8b261c54c2ea0344c3b7d1ed71e2ca3b7c6c3fc058858368c1ddd18c18272571712d1d7683528e50bfa0b41988f694461d7aed85b7d924da27156115ea5029ebff06ca23a9f9768cdf8309f8f370f461cfafd76c3ba106c0b0e2570e6dc034b8478c99f464f94f528864f59e81ef5470b804c9ef9940bd6f605c368a1455e010d916ec020127620a232682ff83d7a9f61c8204c46cc50c3b26da36b5e17e9ad74c5fac25d275287d5d294da65508942c764d5d355a1a8f7baf404a8152561c5126caf08aed75fa6b021d83dd4528a28f86c059306f3)
    (pk 8 30 0x162a326c998700e198a1a0bb9464f7ccb1eaee363ebf442d7231933f22856b130e3eaeeba4652b549b2735d747628f2a1b160d94452c180b0164c6c1b21b95ae4d89c51525065facba1e23a108575db36a14c3fa821150211428a26d4191c6a65028eca50785bb7847b845a57e86c0d150ed062f7fc9b636a8ff1ab0bcc32c9c6abb097ec55e517de6350d7b702dd0d8c6c60ca3c0a5415251d8364de1eb25a4db192c1e8467c7d8ff316183c8a6d41b7c5461de6461d9dc3542b1b0dff7eb547726d87b6076068447ceeedc9b02977fa274776c1ea51443d139aee8772aa3c2a3b0d518c7fefd418a241d0b18b0f40a115d0a22ddb50ebcd))
    (br 120
    (br 127
    (pk 6 26 0x3f9f2dc52c98c9aec3f6ff35f1f5d02afb52bd6b52b41ea49adc93459561c376d2ed14131cca21631e9887363251cf282c08f390b2ac63d37eb7b)
    (pk 9 30 0x8330e1d88670ec441b16bdad4d77703efc0fbd46a9606be0e0bf74a38a2a17061d82883279a209d887af46bc3bbf20d2c76ba6d1eaf96dab5a7cbb60f1aca8b7e947cf905af4bb963f343f0b7e84806726e574e7b1e8a8dc9426c2e688f07f762b7db7f97d9d630ab587735a6d483bf7234b996e44d35e371d0ed8cfdc3bb1e815db5d57f9eceadfe162241aec222552cd7bf53e3b8dc27bf2939076758ceadfeca06f32a6c18d588e63b9932dcf96aaa3c7d906c3906a49a23d4b206e44a618ecaafb0bc21fa06af47e5bd63b89b370ec875f6652a64ce48c22c70a05cd469933aa8f30e1d98758e894c3fa466b9f05df6c67b9b854fcbc2730ea8936851b8148a6bc3ceebb6c31a84b18fc6e0ecee7c9ae14bbd2a3e13b29281daee6bd842a4e6d4530cd78dd0a8b57a7ec6655f6744feb3d09c4b0308882d0350a05d64dba4d32aa273dbb0849056c0eee8d7b60ed0a746bc5df8c383b1aaf6e92e3d30eedd762bac258516c5827545033bbb674deea1517a75749d07c0d631e97495342ade5d89537957d9964d138b0887c7))
    (br 113
    (pk 9 37 0x3286525ad2b08287fac1e4d8fafb4b76fa6dc4201c100f275d9be0c4cda0ef7e6a146bc6b83dbbb66f74e28b0bc9b0d05a4d8060f692b42c16ca6b3f2743422dd6b2df7dad12d0b3588d2eb5d6ff35e79a853eff8442e2518588a2d50d4ea3a02eb26879ee5c5bb290b767e9fbc99ac8251509953effb8f2280b27c26dd8b4936148de4d76fd1fad9a51d985bca8898b74d1170939f26fea9529714d65164a352d368767b05d0ad2c3976619fb76f702894f36ff5ddae28eb41f25daf32886466d76d92113702761c229391a2d079be5da5aa2d81b3450a61215d952ecb7fd648dd2d2ecfc3b2f0375dadaeb5c0d1a71f406b143593ac8dca1141f10c5ed26bc3b144f312995db8f840b5740505cc75845495095a8d144431f99668eb0b7fdf609614a5795d995aa214347d3d914de3735e26b5ef8fc6e8f9af36ec5a46cd608974c3b7bfeeddd994798b293d8763aa16ff61c63298a5a8525b131a736a8f26c5598264cb88a2a971aafb2de13a913dfe153a7beb26e33da3e1b5d81)
    (br 110
    (br 127
    (pk 8 33 0xd2948a5afd1cf974347d0ab6babd6b4f972a9243993d28a77cd204e40a2f2baddb052f3d2af5af2f5db8d0e42bad08f03edf0a813e41eba0bb78412ba547144c988683e4d9140a0baf40635e4b25f151bcfc0d2db4303f72d7a3892392829d6798d42443399f26f1bf5a150a82dd0176efb081952ebaeb10c0a2f76c226d129af16c6f51ca39af22a0fb5936d69f20f3cb6b523b785894240305d04d516cde251aeb35df65435e9f2a82d30a2fefb289a454b6d28a2251af166b35f7eedb2630c5afcd79366f649177c692aa4859b46dd6aedcc98488601a5a450a879af7ca469c2a4a0ac7340b6bf5dbfed6abd12b942ccbd29539d6ed9363e8bf5bbec720592f5637b)
    (pk 8 30 0x2397e8e35378540b494856ec5edfebb9935d63d6258763cc89afb22762af37e548e4b747d2e8d51f4a0b54d6040f76f7726c6b596777171967f8cbe1c5bc3358d4beee8b11ee92ca5f6e6891efcb02fb3c91709596bbb48bd76c664f59b84f4202b589efc0abcb7d7735afbd2112fe39bd058daa1cf0cbbbb76ad49aa049b9a5d89c559326979ac763aeda867c2a3d23dd6bc5b471ee3ac6e5695b8989534e4d79f9acb7ea1b9777e15f54604b36fc6ec60244cd7c76d))
    (pk 9 28 0x11464c151cd93416d4f2cc7588a144ae9129a43e6b4a83e2dba976253f3b647c302ae9d2ee658a2edb5cfa011dc24fbb67514574cb578046fbfc3f46611e734cac96316fd2061e9cb340adfd63e9b4742dbfc9f6bc6bdec4b96c7e62164f86e7a37ac2d8dcd7b4badbfef2548501a3a4a74bae9483c2c228e3adfe7b0adddf61d8bee68fc770ddaf650069a97c2696fa146be3876dfe35f85e625d0a3d2a32c70fc761537076a5cbaa079136ff1d5b2335e9f6909395d729ad76228b77cbbadf29073032adf2900c8a0572b0c2d23e2c82d2d8143e69aca68f0a856eb2889ddafb251af0c11ae68ec653596e6bf58657b0825af391f8cba51af28934840c59f3f5d729c9d0b8e4e152d91cd734fabb1cc421d81bf1a47ed37da8f545eec39a1ed2c62994f3648065b0b28aecd3ca110a385fa1d8951a450141a1)))))))
  have chunk_34 : ClosedState (140 - 7) 279 (0x400040003100004000000000000000000000000000, 0x1414040044410000000400000000000000000000) :=
    (br 42
    (br 109
    (pk 7 19 0x1930174d4243b0d775f63b942b74edc7847855bc64d4aed91c8a7302eb6b41e6b72becea2dc479bddb209778e46f56bc15529d1360c1804e5eb421ecee7c1d4758c2c7a81b4e3a950641a14ec8fbebf0ab937)
    (br 103
    (pk 7 20 0xa5cb79eba437726fd60f03dd4742fba27dc8a83c75366b6159313c040e3abf4edf9968dcde9a56a3bae8bca542b26e2be81cdc8eb260741e30546c4793ef91bcbf5d64e38365110e7e4732940e8e2a6dcdf8a136370c757776dbfd6e215c4a4b737ddd06fb1cafba1)
    (br 170
    (pk 5 21 0x29e6bd05dd0797dc696dc5128cb5bb0dbfd92360dc1934097d919b9147a6f6371)
    (br 74
    (pk 8 28 0xa914457fdea5b297b00f67601e7902fbd7aff8aa495632fa8e2fbac55eac90f2818dbcece5373cb5ab95e4d1a6b64a7e3817debc8a3687c2af54ef4a2506d6ed68048dd3092dd1f144a57e4f1f91b88bd3585ea5b152b47a7364c698e49e87c431a72d918033705ffe2d957935ddc78a576fb1b009e60b94886c92d91aef357e699e91423d0a3b88ed78d7897585b7f9964dadd3b821f53f066f)
    (pk 9 29 0x698dd2d08f1e8a26f16fa49e07390f6fd3b82d68088fb78aa5a02bf236e9a71c9dad8d338a5638e9493d8d4a39289beadd9320c1904e4157ab7bb7006351bac7e85affabec3371ce6f920bed93bd2923d510b6ff1dddbb7d37aebb6beb927c0652992510396ec98050b77104e63585886dfee5925b1ddca6f5d20a94511be15db2dd9307d8d031f3488f1adc8fa5b91a0c0f8c1cca81dc39b61132ceaed8596e026f1bdf60f34fc6b0d74cb5ddbfdc7b972afb23ea52dddb3f2773d4580d6f4ec6f11e85526b20669bd4575b26bd08f3f23c91b340374db32c2abf3ab8a45016b4df772357da98e364ec6f2dc7d61728ebec9ed207e217d3769472dd04cb1dcf91af1bddc4555914464f8a1bf1010adf63e94aaa8478f5db7b00839948acfc73e50a289bdc52dc64f1bf2c13d0b57776c75c44303afdcac9cfb19f23d4392484785a9223b4c08e85bd57e3d1bc1cf54647e21cca847a92289f26e193fc8e6f6296b535c4b737df6411ce0cd6a0cedb7)))))
    (br 94
    (br 74
    (br 152
    (pk 7 13 0x2a3ad2348f36c0be6dd0f9fe0f4a96c8c0ef552ebec3158539374688ef236f18d48a361cc362b23fc8a2a3bc10bee7922992f55431e914b7ad06bad1b128f3161b1abe230f31817187c49)
    (pk 9 29 0xc2551a8e9a9f0774f8aa83a6f3b07fd7daf263ca93d92c68d97cd63d1fa3df8d47a9b8bc3d2fcfdebce4eceee2c6751cc1242f4d18731fe0f6aceaffa343b1447e451aafe1f3581e02950ff3a163bced0f9b47327ad8c340c0a4c78b6afa5fe4deac7d9791b8b2bed78b616bdaa88a59d5797e58a35f313b892df5926ac1e027527abe136edd5fc3c9630a9cabe2184815ce0b9f33e6bc5b3b9fe57c7f9b72dc261f1b08c6275866ac77af9ab629fe3546b8b18d7cfa1f6d89a2f1cc9dcf84aff8d96cc71d0a390f32459d449291dba0111404f62f316149505c517d62364edcea4d54a282d00f6e3beb079d5eac28e474d1717a8f5a60e471b9d5cec227634ebcd51bbb7611ea0b5bd5ce2cafbd5843b711dc4ed56d82c4faf8149f6d806ea38f50402e48ae254ba16275f0a456d13af0551676b635e4ebd05aa4547093a9b63d0b2ddf80a311afd5abe36f51af158e358d9787687cb67f8d54d09545ce35edb145ab1b152ac87657c1bd73b05e4b8b18beada1f4d802ceca93b5b5d3af304ef3c9573a7cea025f5ad368e64f03a09ff77))
    (br 66
    (pk 8 24 0x51fa6721236f71f67512c8b9b6c37af1398ee8b7c41b5283713f3a32e96c7a6b529d67c296f27cb5e61aec367711fa8129fa943f1b7b91c0b096cdfe1e71073a8d2b68e74dfe8e24c68fb8aedc731793f1c021236d5dd1365d9a3d16f56f06c04170b034b6c637894171eafcb6c35f0be3b88e83655535b43d46d1cad630934303bff3e3ecda2066ec2f54d06f545ebf3d639849daf2d9ac9b161b9d17a66c75ac5e112dbdc3bcf74ba4ecdfb61ca19779ef2f526d2d523c39e7d59a8bbadea45ca526d5f5e8dd8523c3c9d7f2c376d9dbb24bdc261f022afbd5340d6b1b471d1a96ceef3)
    (br 58
    (pk 8 30 0x8514b1c03ce71f6b4eddb02f0a56ae52790e68ac603e568f50dc294a76074d16340d7ec462be9b86e8e62f931a787361ae9442ab77141b0ac776cad4beaed352d4ec25ea714a54fd2079171d1ebd4b3e25a1f6ac39bccda9ae20f969f40cffc31af6206cdc51460de33ff2d5bfcd29b57ebe85bcc52ba189e7f815922965a1d464fa1cad407dc4d5912c9248562e5e714a7708c3f8a07df3a5a8d86ea501f71577311debe73f6c28dd2ddc8721cf9c7252e191f881d3b1cb5e9b1a5a6ac753cad482510abe4bcb1124377991cf3396198a1f3e5170a2624f152940b7401d8f3a1ddb5dcb7351c91b4b8b18ee5696c9e82410fe06bc96c5ea86c20ba68ee39619ab7faea94b72976d3b247b127)
    (pk 9 29 0xd68ea8a7c1e69c903903d582e020dba9aceb7f95a5d72cedeade5f5ebc6d9b747d8d23d8bb61d86ff52815bcb16e98a1f76cbed2cf90fb058eaea3ac57a92c739cb7ae824ba8df3e4f24b7d79cebe8aaa3aa2bbbb7ab0ec295bce60dbe50faf685b3a1eac0a450f27291e3acf9367b610b36d5f43e6ac077f974ebd4175dd86eda491c9bce75c0f9cdb76d8685a37834db9d454524a805beebc6c0e379d06d15ebc7a2336a360f3a8a89d8873694142a6be389b0563a2b09ac94ea12a47ed4db76c0a0f03f7fa946bdb48e2d957a8f459a4c5f21cdea62edbd78226dda89c858e1cdcaee56a4f23103ea58d7b0c03369b61e93cda7273236d449d30244936e7431ea3e097cdf9b8c406a761bdddbc7f8e5b48fc28d7b6e52e3837be83fc1ee2bf8e8f86c24b7fa6a946ff6f0b35edb359af7ab563547debca536c24ba187252eb1b7e26d1b76bdebdbe97d2794dc329603b93ed847d6df3e1d8d7be4ee2765b3694a35b5e36166bd3308906f182b3b270e8346bdd47260e35f1c8f9273a7db62f7a9b839b9baf3))))
    (br 64
    (br 170
    (pk 7 29 0x290246db4a8442b76c6e2694f1d77f87602831e9bc5b7b06cbcbd3f7a97e4ec21a72a6969615051b3dd172fa686a897ecb468dc220446d18fcb76188f7fb24129ad79ac7ec94d41dd87606efef47a6f106549c4f02f52ff0c1)
    (br 178
    (pk 7 21 0x3a952ddc57174fb56bbb0ff3bef9232ff0da64d95ab5ae2eb2eca2025f8ec4dd7745b43ebb7d984d31ade5d8563bd405ab5d3a5fde80505ebbfc5b14bac75bfd757e460a1aab78203063d9bdac5136823e096e2f083acea16debabecbecaa36316f1c8246dd7e42e6854bed7f042a049e251cbdefaf4d67ab7eff0dee4469ebd7ab4d8cf6df451b)
    (br 101
    (pk 7 24 0x11f589a1feb5283cb62893d7d9d47b3e7e534a9ade64197808d79ad3f2deafeb36a38a2d79bafb648556cd6a45bb5806258d35b9646cd26b2cfcba8d88cc32db54057ac9544de37740ac7d7d9ef580a384a4e83090ec7ae29b0f836e53daf47a1daecedcadf87e2a741b1615dfef5)
    (br 186
    (pk 8 29 0x36df686a3dca453e5763a8795611d01088a2f5631d44885d67c83c042215163a2965f36b91e8a5eabb36b09f2bec4a9e6f10aeac909632dbd42a7204c69e3d9d056962c756d1e975fbe01bef5a47e2094a8251e9151c2ca84614e45171d301b4fd6c3176d79f8bdea3a8e163d8d055caf4d0d8422294d7c70b7fd1a5b091dbeb4f35f11d050dfad5f6dfe3d296f85bd4049c0b1485eb1449e36f514a4e6d3d4d7b4c1e166dfc8ea3036828fc28eb8a6d3d8a71837a63d8b178a227309583)
    (pk 8 27 0x1518bad92f76490884d54758dbd403857e1669c72fc9cc9ff8f5af17facdabc83c98f1f60d88b2c4dd70f827d6b635bd51bceea410aa14a66afb630769e28c18e8e5d3149ae68951e91c76e2392734e08553c8527c18edd2936bbee68dabe11ed322bd7b703ef4afe190a8cea6bc4e35e9a275fc70377e5b23dea948e9a76e1bd64f052966bd36c6428a94bfe455e44f064d698ff8d8126c1aa1847914511e90a9e51e57e0cb64f095e91c109b1b3f35a6a3916fc8e4e15757aef90a3b14abb419d3781bbb139af2eefc7d179d474bee3bd4af811497dcd1f894da02451d1382f06473430894a728da0c0d1fbd4ea9a2465be997e7a429cafc761cdd8378cda755d35e054709017a8f44edf1b3e150146b54175f54332c5ec6271ebd5c57deff)))))
    (br 104
    (pk 0 0 0x0)
    (br 76
    (br 74
    (pk 8 26 0x2fc164517ec5c794bea34bf72c63e496762151609d4e2824d8386b46c58c448d2f05607ea07b4a51114bf9a1172b09d5ea07521b739509d5ca9a2540e2f7a89409753cbf7b3548384de4f6d2e8a9bcb669a2c71d47ea3e7611e075f9d41eff9509179b6016b03b9cc4e4beafdea13bfc731a113d5ac59511bb9d3e8c4feb23ba7b9ada89b612460b7fd03469ecbd74a8f39ab3ef50ee7e048aeb47e7b29263c724db54516984abfde66b635ebc4fcf2f5376bc15d65b1beec7025d6166f299a2bb9af22a088b5f05a6c533e1528cd148b656849b921b8fdea12ba9a35ef55f8a9ea9ae4f547acd28ac728f155f809369baac9e5631b)
    (br 58
    (pk 8 26 0x6fbadbe906f4f6ed936853a84e745116d743605229b684c43ecabddab6ffe743e0a91f887b2aa4fce1e465c3e0deff25bab09dd50a6e6fa771be9a62b1e7dcb01d7ed30286c51237b904493589ca54687948f22ed58963dad6b9687c776ff11e3965dcec3603f8c72b91b9493e511501f714c49e4fa77c4e7d3351c89c821e527ca7cea3e50ad53ab563bdb396390d9b58d5a8554f38d1dbdf6e82bad2950f9d53e6a6ace53edf4df6ebb623c4fb903f5f1b407cbaa54ec8a1b2dce2272527d5a704f0684e72a853d8ee871a63d5c9bf6c1b124628a75a1437e2c90ad7c79c68798bcacf8371c391b6d0059f57d1a8579919f48f75af)
    (pk 8 25 0x145ea9deb35e4f35e99a63e938de2dc58c2723e04831c8fe91a8ddc51f24eee80b10098ad86f82a534a9e7af471393609af01bb01d1db5adc84797518fc72030345e5b1f472bd0b9d5ea011252859a66974cb8e47d30d67d6bc8d8b18dc689f2aedb4a12628e3729452e6fd0a09dbd343a1819f1b788f68de4eca9d52d47c254923139025da760b9d40f3ec6158e6955a856fc2979deda6236d35388de540ebf1f5a60b854093c3673bd91aad53e626d0ee07de606e7f7d2be9a3f617ab9d7646ba3dad7a14e20d86f81eb6bc5e07617a8eb4a168e01853d89c9dad84f7e139ed0ae2a50479f23ed0325fc257cfcb62f27776438d786cb6042ab3e8e1db251b03e06cbb73acd73b0a180b791c2da64e6bf52a6ff2be36da6fad)))
    (pk 6 24 0x10506d31ceb079bf046c0f8eba4501f2adfe3a4f214a56bdb50beca2751d129167cfa154d5b9ca0e0dcadd8b78d27c1d7245df2dcd457d6ec6a43deb1d03f10aa0cec5b8fbc5))))))
  have chunk_35 : ClosedState (140 - 7) 279 (0x400040003100000000000000000000000000000000, 0x1414040044414000000400000000000000000000) :=
    (br 170
    (pk 5 18 0x3f273271ecd3db0876a48444a028213c1a35760706d4ee24f)
    (br 94
    (br 115
    (br 178
    (br 210
    (pk 5 17 0x57c679d622c6d6b7ce45c2b0f94ae2f737cee1e4d60a0b6dbb63a37f9ee80b79)
    (br 42
    (pk 7 20 0x13c1e8fb1bf231bb642e401813f3c4820e250e4842f4c737652d74f4ba361089c029f2a3d01e0be45f8a56a2d918deff1186dbe4f5f452e0842e49ea3f4a1349c580a462700ca5ebc55c8e718e94421d2f500c0edf6985bb6bac68cb6e2694f1c8d87a554a19175a297ad4f97d7e5bf256a43b8aa50eb58a3cdd079d0faee8f9aee9ce2dc4820e39c65d816f)
    (pk 9 30 0xd6b489235a03a4428fb7b1845743df00a4daf79c746b056f43ee46f02e189f6f17b4de17ad1bdcb290edc53585d4a35b9156322e973e45136c288b038d81758ae70923ba17c5552d611bcdd0fb7cd68d9170f2d591ad1d6fed843ae0e53c73a6bb034272aa03ac53c57a156f8081ab6f5dfe08dc8caa51282e970390e2489f7269a3c876f6b51bc6e10a1f729f21dc40e96b7c124a2c61e07a28bcb7bd793c97d8d085be6d43f8a27be7f26fb7f80606bddc49b2308b5886052ebdf2d6a21b4af2643a968d37b3c81a3d125c40374312a5a289482483b485f5c576d866f1249c3b296df4d0213a96088181dbfdbe1f64a0b1d8e97e575af5ed7618df32eb46c093bfc55af0f94ac49a357beb60145169a934fe4a1f22fac0d35bdb3dc8bc6dd354771440a4d919a6c302b7f9ffbbac421460851311b1ad777ccabb617a86d1a0e03e68064d87e9acaf51bff26ff823b74b3b904849cd66b6fdd6ff0b0a58adb54d6a940f1b10c7c8d3902a7)))
    (br 186
    (br 50
    (pk 8 22 0xe442529bc8a5b08b1b88575f13a1e7edf9359b3916f951a4b91fbb213f2361d5297d4b4dec70a5f843ea5b273e43d0355f2300cd0d92d61b39308b1bd5a6722c3f08b95bfddb45a0f02914cac2f50d859283b4b0d9bc429e26dea8188c5839a61b1381c08fd72691e2bc547a970dd28639f5b7dbb90a1b4fcb4e7210e83992db0ee18743c10b93937aeac37b5e77356051635e3baf496b18f822043ac9ede9)
    (pk 8 23 0x8c5b3d4843c9c9a1f21f10ddca540d8c11c3d63b8fb1c54513842e4db31166debdea4fa94773a2df6ce71b0de1651769eb29407e3bfc6b9f6ff41d28f5af89c5836d6e572525114a31cab4751a0d89d8c7a2d0433c8d9ead895fa2154a789e850b36e81bf4ca8a10be4c672fd3e44a8d71025f803451ad6dea823d698b09e757ee20fc317f0a510a2a5b90a27cde445025402f53286c1c7c93c0ed2b1df206247f143d1a01ee76a1b47dbc6f9f06f1b7cdf10fb91cfaf0f03944d3fa1a68fd6038b28fbe5a0f8fb0781e415b7a93903da8edcfa37b90828885a4461ebb71720756a058cb7e55f243e2523e8ac42af532aedebc4f4513c84d5a347c52cb42113d8ef83a9f8caf9af73b258ca2109187db4a78a90e4bc7cdf126c6370bf9))
    (br 194
    (pk 8 28 0x1c80b910b5a9aa7a3a652303ca8fad2b0ca2015697ef90b77e3b0843b3fc4a69549ac378c3a4e329ca2865454f7a81c29d66bbf25dc9af011c8ee08590aa364b18843bfd09d34773175e49b6ac2c9f9ab094bb4df3abed28ee63bd7bae8143eab505be0286b364e5d0113e987643e1fe907d63596dbd75036943bc32f2c7db3485937b493d5f2deb09dfe13bf7d634dfe29691283ff422d30a9f407c1293b79ad6dc10e95f410e929487569a65a049fe94afc36f50882e4f4532877184e0e5d82085f227df2141bbf296947d13944d28fa1135ec3151442ad5bf278dfad358d8754a47dadd2d58359b12c84d696b75db73f9)
    (pk 9 30 0x1af1af038d7955dc4e35f2feb64901dad9e5b5b57ce6bce8223c874fb39c235f2a27beb6345f87cf75eb08282a286069b665090ad02e58c16b3453ad4724e015b2143c76e8d691fab293c6bc85abfe6bd511629c30f8a3cebe53b8b6c1db1144f92d8b6424630cab6e279d7df35c02361db561135ada15ad294af1f72d46b3fc427c8fb42b5a5295ab7d034b63a578dbe1c8f1af0781dbe93602d63a11544af43e21295ad2c9bc11b6f7c7d8ffdfe36fdb693555f6bd69cd586bf585b4a722aa622a026b071af2710ef836f33a19bcd5c0cb164791776c7dd2c42b568198b8449e0735a3694510b3afbe2291b787d1554481a31ffad1af3ecb1484a52beee0c5c437740d23c3b1555458610a9c51df1f6d262edde4ee37bb6c31fe6ddbfcd785b5a7c8a8a235f39af13ee8948a27e31363b9395eedbcd76071aa2189c87daf6ff03b5f7d750be85294deda8a304328e76bc4a3ec0e363eb1886ba276d4a50295eedbcc4f153296c430389de6bc9ae47b5c868ef8fac6dfeed94a57aecb52b4e87dad39b7625df490e2dfe897f9))))
    (br 117
    (br 178
    (pk 7 32 0x2c6798fb32af45e3f034b718a3d41f36daeeda68951c1e4140e1d8e43cce6d2b1c7034a5a092dd00b743c05c920bc1d925aeedbf2c482da0e40a7b2dd7712a5dad03eb52c4ee2bd1781dfe01312a5d8fc6e9a8c1da94ba1b7a80ba91d34eda3358d88ebe236d10fc1529ec29484b72a231d8b)
    (pk 9 27 0x27876210ff6def8420e5380e271646288d8a96e52918fad69ca711b6e45f595e077c5c2a4b5210bd1ef9afd71af108581c1e751571231795e7ad7d077f9bfcd69b43786d69c02dba5a95e39d719e77cdf96abb8e554dffdb14f7713c2c0e81aec4e2aa6daee468e2a52884e86edd2c1b09e8f7416366d01c846be080e7f89b6ac37ce312bbebb95eedbcc16dfe6bcf376c8725a17cd68ea0735e81a1f2306f0dafbe6b92cb70ee7fb7f9f6356738bdf6b50be87cd773b5ebbb7f89648f31413ae195eedfe430c3bdf3bbb6ff8f428cd3a98b5afc8fdea827b3d401d657bf26d0ec7ebbbb6774f231288eec4b158511cf7211eae8e75d544db1547d86d2a5d0f806a4a5ac69e36108ab9e691efaec4b7e4b209a2f7993828ff7a8fc02ea2ef0d757700c7d0297672052eff8f5ea236e95e5286d047b1c5d798ec18a05ebbfc7feb296f57b1ebad2efc8fd3c02544dd6f52881f547c6a096e6490b18fcaf7e456383cf8411b06ca205a5234945dfa8145121038df28bb71c076b16038595712385bd4af279c8f49cd68c13baa946d29443623d5a55252e56a97aca3c79649206220576ceae2626d1af0f2948c559250a8b1e842318e0fad37))
    (br 120
    (pk 9 28 0xb71efc05e3eb2935889add436c65fb9179924fc8d5d875e2349d8cebdb359a6ed36229faec54b764935f1d50cdb5d0f71f4bfe15eda96bf293a691d1a79f596f7d9924d77474a4ea0a358da78827e0f20f6e699a05128addcc30d69774e7541fc9fb88ae910afb01181dd928fd6bc4e6d9cb0efc0a7384ed783c2776e650fdaf633a9d196a18f4d37735df669bd1d41e81b0c9638d7a53c27ed976a4ed979b8e49ed6b1eff39d036b1602948a6078434b8bf9d6239967e341e3ec548e679d60f4dc36136ddb1e606cd69be96b3ab79ad5393ca47d714b76bc2ef76824f0d9b65bcfdf61d5f9d5a77f9dc7ff584574b62f6332a094c288fceba16baf76c9ec31f94e3b1360506fbb6b67eee349e71ee8bcdb02fdb1b96e02fac6f864d0f26a90d6cfaa28be45cdb76d778bbf2c6ebecf33a1d1b916a06bf12b4b24b78e7d8d3761d1ef5b88f6397feee28ed93952e92964529e05c375f82e25d6365d619366d82e3ae75eba90f8fbc24f836e5addfe0769b6122ec97155139630d8b35)
    (pk 8 28 0x357216df52e6937f5db2a5dafb25714af9f42ab63a2ee68e8fac4631a0b029d5bfc751aca373f2a3cea3ee111577040e4b87e1fad9d6b8d45bba76c5b597473ac2d847f36387584b6040f012903abe9a81aa235cf2a5b7d48f1afe736cea275ec9160db123bcc1734474e73e41ba5838430acd9f0ee3a2ce18075c47bff7c798542a04b265569ce6ba5afb138f47e9a52e395e9f5d0eca4047d36b96bb079cf83ceaba168fafb471b0a90844432d9f2525682ae57da38fa21a8f3e4da569494e2ccd615d8541ff26b1eb087673cd0b5d295d94e6fc73f27f0a51))))
    (br 78
    (pk 7 21 0x8352efc112bd42d0a026dc366b3946c2e0c239ce7eebb6d73d77fdf64f8773b20c1c3695d309b5f654048d34f6106764eefcf6e3ff21cc6e7da66bc3b13a39449a6ff2a7b6213a9cd34b)
    (br 74
    (pk 8 44 0xc537f452548ae2b252e8d094d1fc7c0ae22c8844a8b41ed33799483ba69fe4871e84a9e7eb6f3b1cd7dc282bfb3e4efd435ec46c7bbb9fada42aee77076e51c6aa589d93b3d7297d29d8da55f62127c284ecea3a6d4d5f7776bb0dbfefc432dc9ff93194f06151ea5a4f72b4a6d6bd1c9ba613b7affcc2a0d8c7a210147524d624ec76351cc2af651116ced1f6ff7aa38d46e7b0dbf2a598b4e080b39cd1d61728bdeabadfe4e3107)
    (br 108
    (pk 7 29 0x362a39da70aaaabc8a5dd61b7f95e7c8e817c424f039af639f1a8e67b41318a81c6a5b8e7065f93b8bf90bbcf8fb1aa3af203e27fc884ee047b5954d7af5d4127a0c42c73b0b72b3b855d51ea482f1f4d0b02adbdf6da39ddd8dc79ed05a6f2611ea5a38d5c513b960369d96e35fca39563012fb836989f55311ca9c3b)
    (pk 9 35 0x8c9dc16975ddcea164f9d17b098a942b4b27e6b894fe4da3d3d814b372a2508b8a3d27989be762f6146a9535c4da7bd682f4d7e056eff9836336e8e02bb25c8352c7ca5129eda57a1a96e52b452a7b4cda69b4a41a97f26ff35ed0cbb7527604838688cb2164edc951e83ee7625297886be761523f061100d924f3dbb75ea08f550c5ea5d22f6774793b47cf6d2bb1fdf93b522950f9b47ad335e255dbd4057f1a419cc8322d4f6935e75179ee7c3595bbcdfd0edf586cad417359b9b4f622a7b18ee8ff915946aec732123e02d308f395dc42a72766b41a773e528ec1793a1f6b94a7c172b5bfd857535ca1d8e6022a69162cb551fa391ac71ce127524da1fdd9f2538081cd6b10eefdc38c4239cca757d064e637ee718a3390114f0549279b5cae31a0e4b74b4435da5c4a4e53fa4f87bb635278593f063e6e87643ea76ff6152846a95482dae68aafc0e363878343e528ff32c6e41cf9dc0087764d817975cd9f013a9bcf2c54743f231dd7776e0501179b85b7fbb636e18341710ee16fb))))))
  have chunk_36 : ClosedState (140 - 7) 279 (0x10040003100000000000000000000000000000000, 0x401494040040410000000000000000000000000000) :=
    (br 161
    (br 135
    (pk 6 28 0x450a81b56675d028940f3b1f4d98d3788dda3510b9c3266e8199c6bcdaf26fc1229ec64f4936b446c8dcf93175d7373b6926cf6b45cafb08c1f59493)
    (br 127
    (pk 8 27 0x29736df329f840d0a6e2898ba2fb567e08eb3cc6ae6c42bccec175f67b36a4990ae536a9640c3979f5a73f2fee923dd1373b814db45f5450fa333b0e1bb935e7987f2e5daf85daff35e35f23d5640cd54a52d741dd5639b56e55a267bf6c94b50c61ffe14452e90dd4a8f7fc0a30e1e25f5b5586f168e7573b1873e524ce7258eaa53b4e7bad5aa19b423ef25429d943e798d4f64530e28abfd23cd7a5f36b4a49c192e0e4eca5fd36451d31ca49e4968e3)
    (br 165
    (pk 6 23 0x273912a2d416c887e8d14be068a255a0657dc9b9b038447a0515b297a6077363fe76726bc0711d6673da0cdae9c9b)
    (br 101
    (pk 5 17 0x6eafb9b6a96cfc30e0f5b7e9500dd67a3cb72a09391fc945a4bb5e0503afb39326ce765)
    (br 115
    (pk 9 24 0x53ca0d03b5d05a215aca5eca0f7c2a23830a2a63e1532b5c16b26fc687a835f8543d92c3a5a2adb3fab603886727a62d9d3b285bd6523ca6cb0e5f83ca939adfa274b905aca11b5ad949c9a0691850881d145d831452246c96ca688574abcb5c2b05a18e9d224e353a72a3a450833713955b39b11e329b3fb0a64b7f5e11ac1ad5545ff6b8e8d4d5ba72608d7c018784eca6ada1915c861c57589d16b24b7dae72019955140c8ad78d7277361170e4e68697c8d140c0d32c4b2db7d325b277088a276987e70c5d933566569aeecd7c3b9032ad788a2decdeb0a2721df555acd987702d0ddaf69a2fae85b3beb18787dacc2bf45b6a8dc221b944e4c28c1887ca9c9b56c931736443abbe13fe8512adaca4758d40f6b26582419bf9b215da72ba76bc4572994b6d56b29296f9088e54b288d7b9b7261440f2ad6d37ec2b261acb929e54889c1e69609adab067261161fb735a651f50645648d51f40d2fb5dce6b11073f)
    (pk 8 30 0x14b47a6e76494bebadf29326019bca5df821d365419063f2968cdad28a581a4e6cfe80b50cd0c0e0ea6f23a681875276981d03729f9fbf6968b2954b485077376b9af5593664d68b9b5fb5969aaa8a5a861581bf63e470a64d6888d871d35e146be62e30f791f42db0ede1b36b77e4ed73d59d6e6c08f5b52861d6db2e6c515556ba0606a6c3b4ead58156d688940ee534351e216ba0630e7ee6fed14acad677c13ada0cbfe52fe442bfa47dfa0585694bf686e6c5291eb12ad16b2654519313885adbebf2937c6904da64f27086b245466d10a0e98881ed5b90d92ac7e6fe09b44aa868199303e1392a41b289d928d6b211bedaa3d))))))
    (br 101
    (br 171
    (br 179
    (pk 8 23 0xed5a2d6a3793b9bca352930ef50db5facbf549eca6a3dad37845b4b6d5bc3b94aa4f6c382952c2abc578f6da22eb0e6ae420b5fca353930896c47dfa36d54b9acced054bd53cb44733bbf047838c3f361ed8714d7efb149bd560866bd1c18a452a6355eafdea071af1b289348a724f1ffe8a0639bf5f6bd10355f6e56974d423c6dcd88fb0f3b7e8a70607129572afa14252eda8849e00c9f72d593e775d2d8d67626e686e3da354d714c3c7c7feec9e854d1babe97ed11f442d72ab0979b0b61ba6d346b3b736b4401a9894ea54bb7b216091f071870394efdeabed931acde8853e10aacd660b46a40fb757c975b7283af084a51cb271f14497825dda2bec3e88aab5a2a3cea54450725e0cf6f527)
    (pk 8 23 0x528a532b596493855ea2bfa75f86dc8a526dbef0e2944413f38a28508856bec92dea97f7d84f067532c6e469a2914eb236756b44e7edcc395e4e2a6f42a5f32611b940c0ed9b1457ed65063264ebb11de9b88c360d9513a6993bec1bd7fba2ab0c5f565781a5584fdb9a8b6f5d5118de7ee84e13cec559cc9bf909c4781cca4f2eca2850d95fe5d791f6e0880cca11e412a751382201df8731938530ef5e70067c89cfccecc39d505bdc3861dc89ceae9c8af53290b6ed5607144ddcd97439a945328ad103a6eb24d8314deb548cdd5170e754fa96e3d7e2769b535a2328393b1cc4b2947d6f09b1d6add89cdb6bb8757d0b1a2946cab7364ed3cd662fa0ff5af))
    (br 176
    (br 122
    (pk 7 19 0xd6a4d0668e8afb5d3424b7f95214baf8828eb370b7ce23bb35e4b2680a513932938b475abc214ecc38a2b44853b30ee3d92576376d5c51bce12e2de4466aca776ab05153bec7b2965f044d7ea9b4bb07)
    (pk 9 31 0x1931aeec4b10995c8a814369ae1cd6737e15bec29824993d6e3d1757cb66f0939ca59b8becd46d1a1addeb464ef247c9621dda412066e12dda7b27d4c8abc94b35216ecc9837c5fc91bb2c381b61d7d8a5b0ea56c9bdcb249a6c197d8a62b06d688f08d61d24c9e831a8d8120cfca98ab5aaff3267d2349c1b076abd41f461c4b24b5deb1aded09cd52e4f0dca9e652884af15f2f42a0ad757f59b91aec37117fcd69a83c4bfc16681fab00b359c9abf5313c1c75931c91f61c3993cedcbd111d7223533a77c8e65ac98478a696326de07ec9acfa1bf5af50af5d5fcceca59489cd7afca5a6944469adabb27ce3ce6926e53b49f72c72de022735ea8eb0e4ecbf9a421cabb22bffacd790b5bc79814b6763a753d94cdac9aac25df9caacf66d2bc8a252979297469955f0afd2c6c4a124532a152e8dfc94be3ce521412bf24d7672a9452d4d2e25493328ea7934e49ec9852b0e4f5b187bec5286cea977e42bac74ca5b096f08c6f640ad2ca5aac4a823b7e23c61c1c05276abd6d1))
    (pk 9 34 0x17f5f2299524dca094a57ca8d9afb0e8300e6aa268681825a7c1a8d73615bed06686d65928c1b4f0d75f47d05a52cd0d919944461cd59d9e934a532a49dd8e9cd7b9f5b5c227532afb14448d64370f93ef430facf10277fa0671bd5b192133b06d8732b8af57d8381baf8966a3267427ff593f53588dadce8196cce2114537592ac11d73266b529e6bf1aaf54c2f587d6c916f596c81a29af97a4ef5a4997a3794bac02726b63901b0e0b77a55560ab0fcd854529cc9e7b36bf44b7d854c3df88f25063616d3602819032ddeb7fa3473920f2adcd9a1895ff03593193150716dbfc224ec6d7d9d45103a499e9ac296f4d0c0d4db5d5f972f4d6b652b941e30e367518792628a0eeccae264d0aa530e7500c4f1b7367ea31936861af1b35a96f411fd6c3c0d0e6b5e81a673acb4db1dad656cb4447994fd071acebaf9ac81187bec57cac19628a4d7b9f5eff11936072d80d4407bf388a9935feb91f1afbd40e766b294b6226b2e2d69f29464d1ffd4cd64931b418fb295ce6a35e00eb39bd270b73e72662e6bdbe8fb1af02e9c4feb5e8fb019af64bdd65c380a0d25c1c495ff537)))
    (br 171
    (br 86
    (br 164
    (pk 8 30 0x18cc394d2faea1f4fb66d9e505ad5b872dc7d14568bf5aa06d3d4a7b1512b4c634f0e6a86fca68f71f5d888a5fd1552de0ce1cd5e312c54e93be9c1dcddab326d312ba77514dacc5f5e88c9da9452f0ed51f461c6cf65bad11453443698a5d43a55361447b830eec3bf5a697c288d9aca953428953784ac9883534ecc3b1936c957dab0df5945f4920c3fe4c994a6e0688f214437e5d697a3bbdd23dced6592d545f6af7c61ca5e1c578eed509559ac94b1a6adacda243eedd0697daa2bf596486fcf7452a0ceeb)
    (br 122
    (pk 7 30 0x1aa0bb535f6fead4b2ad3ed5ba4d9d8bb763ba37e94caf9b968baaf49b69df69afd3910ae95eaff6f94eff9561281918774d2326c9e27d7fcf8cb1b95e7315e1de0cf690d41cb51494f552f9032bc6ed5e72761726d1e3af5394957ad3d67b)
    (pk 9 24 0x4f8fa2ee0d3b7e86ca52778daa6597df0e5db0e8d235d6be6aabf74833269da06e9d7e6e07b54889d57ee1c558dfa4d8ef0fad12adcd8e7327db94a5d9f2dd68afd7afd7364d8ee8c9f9a15d3193235f683145c3ad139b5794ad313b3b952073443e14a3c93af10849fe819edab419dd23f7c461275187819cfc3931e1e50f8e6fd658ea87c9ee2e7b5d91a0657b4d06ed0a8c3903526771b4be210a9d1290d29afb7ea688706094439da309149be368f9871cc42bec4a83299edfaa508fa99d96dad10a924ed8715128a27b29b264ecb6546c7329bf5ad3908894dfbecf608dd8a56f2fb8d2ed93bf06ed13d43641952364b1e99f93f251294147f28dfa0afe53626c4ad169abe7c2fd7d9875a2bb2a6954a41cd14c94bb7b0c3c0d0636d37acfaac9f5fa0eedfa7672d29ecdf53634b84b7dbf5cdb3c8842dcef65688a54a6944a9e30f5f11aeca2366cff2798bbddc382bcebb53831033fc00d4c8d2f86e0ca50ef5f276c984f6ed37a9beb)))
    (pk 9 34 0x29864c0896eea9edd7a3fd7e11ee1dee2a2add53ee6cdd17dab11b5972b54bb5f08f03993145ffbec2bea4a6bd115fb9119dcede6875d646a314b63fdd13966f6f975561ac5f32687c5f4dd06419d7b72f754ede6abe91e9f1dc9c9b7e9a5237221187bae282efc9bc252e3e93c9a8a27ada95eb7dca6b3db8a537b9b2ad7b3b1cfaca98a50d48a60b5dba76bd299f2c993b2d94ca829a952ba853529a0b9bdcd90cf630ed641c2bf0b4e761c00d877fe8f28f9a5dbe4f60752299db9b1b11f1cc0c6dff089935d128bec2f76af847a1689b2716e7607bf276274bb24f6bd29a68a8861b326512edff08956125d9a7c88f593975464c5a9d52e1b15d3045235b7bbfe81a5f1a72ad5038de21bb366be3e91fd6411f3437fd2690c61d349e0f588dfd1dcb7728fa7b1c8557e295faadca2ae0cdd871bd3cd679b14b3b2fca53b14a7b262bec3b590721f26c7d094bb95db9ec4da78220e2ad4c9ddf88bea4a8c3cd2d130e071b06ec3c1eb2fcbf2a837eb59438c9b253b039ce98157255a928865528ab9b4ec5141a9623c6b26d49764a9da7c1e07a8f3da777e00ca5fa6526c23dd46507187830ddbc9daf))
    (pk 9 32 0x4bfac24a527943facab3cc8ac9a5d031ae6f19d8f44be30e24516b3ac9e40dd32799461cab7e52d6f94a651eb8adad13da3e32600d4a28dd8f7d6bb69c1873c1cd26cbe64d6883ca87389057157d2e2ad64b681b4a0f04564c0de994ce6e02b6976e37da499d42b7e151790aa7dffd6054b4c945c0d9266b7b0891f39bf1d6a2450797e25871acd5cdbb76e0536bfe12bf08a5d48e2eb62e1876ceb9d855d2c2ada218c3dfa5cca3d0567f37d847b8a53885da49302014f015ca6b2a516989e28c18d881cd090c9cece4cb6a4c8169354a55aec9a5780eb283d603518a91b7e9267527024144e6867225648b4e97da662ebf45a2d88a063732ea864e9af6764ed3dad40d1eb894e0dfe51f5a26d32aed7d8383761cd797ec993c9d83aec5275d640251294119a4ef88372ac555175461460c52d52adbe051b8f4f6e52794a4194a5452f38c3a1f6bcc946216ed3407884ac98c3afbbf03eb5301c51f5))))
  have chunk_37 : ClosedState (140 - 7) 279 (0x40003100000010000000000000000000000000, 0x411414040000410000000000000000000000000000) :=
    (br 178
    (br 161
    (br 117
    (pk 8 28 0x44c4613b161d04219686e7e2f7a9b43cea4d8865b81c4b22e23295899d741b10c9b178f47ebbac074ec9c4ee16cb4c31364c272ac4782bbfcd86dba657fdfb2ddaa3f74e4d86f19db44c89ae96fac7db9b35c0cc3c71ad9335c77aa2645b4482329094a453131c4ce8f36412be3645b443f4ec863961c64c554265391fabe83e9daf2674898b91cbd758dff7a8443cc6d761bfe1157c9b07a77924150f47272f28e68e5be6d3f6078e7b1e82ef557c5476310abd7343b6383)
    (pk 9 29 0xd61fdf65f6032ac8e0c83451b8a264d1c6ce42dcdc62abe3f1969a8f7c837db94ab028bc731c8e9b509158752ca856260b6a15d128c576c171fc4ca938c98e63a9461d063b23a097d5a2bedcd8a26f52da54787697128fd0652bd84e7a4d2957d9d524d42afa0ad17361b6511d6d068226f7c83d6af8554a2d96e824dabecad2afb3433964e106f1836e6c221d91a968e650712e0886dc96da5131e87bf629d63583cc15e44b52f5689989879a1423268c421fce53956329c9cf1303d14a5a7b707fce2b84c475be416c5a0503bf661c7ad64e1507e1b0f13a0b40ae572bcbf6686d60dadc2d06c21296696ce78998731c6392da8f34308b191c0ceddfb07a4464ca85b64cc5ca4e416b34abeb0e05038d60772b5a83d937fd134520fbfe73c4d941440faff64d564d466b35e3151b06cb7ab740a9f9ab377d8d50c635f6913c1864dc9872322a0cde55abed6c25b6937ca8ee76f5))
    (br 152
    (pk 5 16 0x1a676835096c55a6b475b7d7d9b5ce2f6a89d5f)
    (br 159
    (pk 9 28 0x27652b113994da2151e1daecab078c38bd766d832761bd20dda37464d24cdac92bd57d4246289a60d6888b9b083df2be23c4a7239d3acedfa720c3cedc4483bed24cfc2975e9855b4dd5f62a5b08ad136811ab326d322fad0333abee6f18bb3b76c4185157c6d68847580b0e2709d4a18769ba0324d42d736adf1dcc986d68a7cd73b089c98774524daea16155b9b106fd89dea28ddbecd6832dd3ea15a2e6d5fd3bc87e677175eb08bd8c4ec9246258fb4f8769b052c189cfda422c92e2ebec1e02bd63178fb12cd7426d52cb667493d534a0f8d3754a0210bf6fc82e5ba0ad10347ec2d2995924a50d8ae9b9b13c7bb76f2a14b423c69d07c7340c515e94d05a509dfb09eeeb0a77507cca0f69bb09c7615d53584e56762907b24876656a8a2622215228549d7ad572016d35a6c76f74a78ce8908a71c22eb7449b611cd9e5924574c274713)
    (pk 8 33 0x30f134184674e078344d688096ee9cba38c3aa52effe754f84445ad2e37eca661c0a7b618b6542aea52ae91330e4ddd98ce84464ffe3263630e0e07e4f8e0f581dbb61c760e8aa94b6d5179b436ba153f09e7c517363d2903985878e238a8dc5eaaa61ca75d8d389c3b898f48aff98eb3aaf5689b408468e1074f83c2283dd41e98a3c0faf89a6838219431f99d062627eb48b8b7d7d8459324cc63a83e4611717165478147d8769f3aad149376ebe2760ef094f58cb751d08bfe6d2adbebcafb6a81c3683a169))))
    (br 184
    (br 161
    (br 122
    (pk 8 34 0x51e4e33e31bb2b55ff508e94a06686d70896c65d228b5b7d7d9871f9ab0611e0dd6ba85fa3a375f62f13f28ee6d09dec270717dcd294da2f39af8f48d84d31c9e95fecac66188483d52947736cb6ff80d856faa2d731a0f591cd2ea0ca5229bc6f5f09d0374e1157c6e8314e309d15ac374657c4eb67e14a5b65c20e6e4a76b69b9b3794aa4a448cb6fd6122aa1b48ee76926414df5)
    (br 170
    (pk 7 25 0xab78f52e45109a196cca1b24cad3348c4e151fb1b5c423b9aa277ec43748c743f81844bab73b02bf91782e4e7d93b2db4f08544f47825c0ff49db4dfadf29d793d9945ec23b06ed10ab1839349deb9bca50d229eda5131b9181f9b34cc3ba976fb1379b83)
    (br 98
    (pk 6 21 0x7aeb1b61197181cd345d3614b81cb6758e852306c0e6e6f944f625493729bc64c4af537b09a60ec394872c38df49a7fa7ac4c0727)
    (br 90
    (pk 7 32 0x41cba499a51ee0c0a6e6860695644a67c21dbf60f00c36072a1b81fb6c91a53f9af532823c3b326c9d334d24dea6508736349b2d0dda6e4852587faa1b9e85e0d9fdf6698dc5524c3b3a9ee264ed063731c61f61db5c7)
    (br 186
    (pk 8 23 0x32611ed65dc73b09d6c73045e23c20bb247a139871782e45d309cc38384f06d77eb439dad9d3c19a7d116e082ed5128d0cd6fda37fd5f418d93bc908b5c06b25c83baf18c99e9a622d451e5879876b69a073b144462b0641939f9a62764b18f5ca1583129786f6ba5b2506820fbe0387e72528d8f4cb7d864dffd337efb1440e0284587298e899ae20cab4c1b6993b0d88ba654f5f0ddf20ff44b74dc83651856d464c9c0e03df612cf376d871c89d9452b4e38698781fbec39bcc5fabeca532854368bfcc98a265316491ba70a07c7117fc2d1e1cd0b133ec6865b2393e3276d6217ec4e7b41afb0289dad89dfb108140d5f65e5872a072344c1b2f47ba0861451396995f1b6303afbdfff90bc365289dae8984eca035cb54c2d0da47ac946c93)
    (pk 8 23 0x1a6723170e45c9cca2dde5ae42df6f52684e540e31d37a8ee31dfe3fc726bba9261db0e327074cfc6c0a0ddd0ed924512947994ae5855f851a6770e4a96c8dd161c0a52aed442a799f636fe95f2dbfe3af5d509ae5c29c8ee18a7e4ef0bf49d9381ca57af0e0e6eb0e3fd0461cee2df0e13a95fad57ade43fe77326d5634931bbec2a0deb614edfad513b181e0f7c3570ba6c23ac65b1444e1b8e0b507a1496078f4c9bd5a713))))))
    (br 152
    (pk 5 22 0x5a26b33b47ac7d2da7d06bd1d6a8dcffd7c04d678a498aafb17b4c4ec2a1)
    (br 149
    (pk 7 30 0x4b9381a26564932c22afba2e6c5130e853696d7506f539b2a1ddebbe72391b0560efb358fd136b30422c4d76d757ce57a2a62d2ff8135e19a6b3704d9f9b995d13cd689876b2e2113a01d523)
    (br 159
    (br 179
    (pk 8 24 0x29329404a8ceda683144d33e34de997d3992a65e9e7db9925a70a7ac83464dac9383979aa30448a4d3e468efad599d799432980b8732da414530297975a4a54b144e40a16a9f4ed04bb51096affc4ee935f6546149dc5a30e77d38a2526c393bdf14957444d993dbc1ad111ac3a7628a8f418d9d3e99f95ec8f2fbd73f0c5697fc0a530db4c22bd2df366929bf602f6e30f498049da65d9d8256c22d5a1095db32c2267c6c208f138c385dfa76ee44251e047b942a910c9fd21cdcb3b70b85a764c779d8de64d3b0227627a10f6993bac65b3e8bbd2da25d62694a80ad20b8fbcd803422ad64a253318143b90e9c4c6f97b88b4e977441081d6584b602a95f929806ddbb37ca861eee9348d9a549a2fb5503544c386dd1338ab4cfc7fc0bac86d49ac945cdc7)
    (pk 8 26 0xca0abbc905d8e264efcd0af22311326e6dbe828541afb477fc1cd2e12d7d2dd64d64fc23c27df1647d29d6884304d20564cbb0d8060df61cdbcca28884c5a52975929c7d20e982e2a1b326bec2d38a2a403bf1cd31fa5ca6250edbefc9a6f30d94a2a1fc1a770a0724aa4c8cc5cb7ace905dee122adf1fafb6986d074209d3b0240eed4211428a94e2c843acb4df9899061b14b3bc77454840b243b05dc576e9dbe275f6edd099d5f7fda6c6830d94abd4298a3ea9aa9b))
    (pk 9 34 0xd316c4eeecde767e7b114fba72d877744283e06f75ada51440e25ad13f3d9d1897b8ba2028e1fbc93ac9e6375a264c5e256b18a2919387e7d01db40258ad60ed5d323abe1d8fc6ee896fff8c5418a317b8bba769dd3cdcd8ee9f40c54c3d6361b93bd705420340b90a0dd6da59dbf7acd68cd64a07c1fc67b32a094c5e1da066d7a8b71cd7a6327d115898d6676af89e03a8ad671c287b54b871388625ba79d9ed68b4d763b9fa5c29eb25150da0682a501d1c471331053a88dd304279e9b1c72907989d48a30e75cdb249ac61cacec271d529aca55f661c514ec0e4f57d0a5263ac8450aa9442c33a527546844ce1d8529dd6568b4c4a073f0eb68056c1bc9dee5b3dc25923f078f6994a6827d109b62601376fb9b5a213eb2110778d7daf2afb881ca68412ced7d8fb6ad9265ad1144a569a096cea5207227ea8f08ba026f415d9d4ce1b6297728ee9f69b9b0ec5542633958c226e34346a16b30939d53e1d9fc184da30103e9)))))
    (br 202
    (br 161
    (pk 8 25 0xa3d966d8c75d51145d173655b592344c65b0ed2ed832c6cd362ed5d7c8dc9ac838d7bfc076b1b0bf5c7e8988f593716cdf392debe193464f58fb1876b4630ccb730a7503b39adbe85736d64f665029b40eaf8ec72df7a9947e3d61b5c3b44e49865b7f884dae8956e6cdc370bf5ebb499e0c2a3d35c1b39669b5acba2c35f83bec1c87eab590ecea2f4193587be46c207a116e07e98b6c31fb08dc8a85a6161c888b037edae7652f94c25e34c3c1c30f3b56a109297db284246e51796c762ae4988cca339c90eb235d8afb8327)
    (pk 8 34 0x44c27359a1819f710db0cda81d0a0c2f4d91392638bc4ca571bd08f0791d9b6558899396d0617814b7af5cd764c02e2529936bffc6b89b88b2c9736d64b672de44ef3340748a853519ac8e14d762113e8a5f2d94a835e49b7fc8e6888a598918bc4e02859a52814db4933aef84e6b9af50f58a91362289b54b235877e4de1bc3bd6bcd081c22744554b32c1e7508a844e05315e5a571369181f4c927cda14a541b7f08a16b9b66f493233267f7d80ff0a5659f99d7b3cea9937450584b7ac1e1db566dcd2fba149308f011ffd7d644e1fa33ad7c37dc2edc7f8bd86e1c0dd6621b2953e44d181d06e292611ed54d42afb57c23db04f24c0446255f37124cddac0a6f5f6e2112357ddb3a6950eff))
    (br 159
    (pk 9 30 0x6b035d16337bd4ca529712afb15418b21c4b5d809ac57e08a8f316c62af58f32f12f4c5376bec62df8321c2bf931a9625aed7d81f1d4b7457c6ca5d257cfc510d31652d202831fdd27056e8448776cd572288fdfa0324cdf71d734d1daf9b1d38dfd109d24c0f9d1b16e896e6dab2f386fd15921c514347f8e7130d768e9a498ab49faa5096c386c3ff7b47346a0d7d90ece5d6b5db0af49b13bb65dc309e2646ffa47b55fa438fdae679d87ec0bad136acbe02979b57691ed5af48c16f5cbed5af9affe1fdf60bcfd362af1861da7ae382fdf4fceb76e317bac617ea9af9b7147670125f74db4136b1aec634505a46837a896314224dbfec376ed5a47b557b799f17405870066f4f896d50cdb6e5230edb1335ef8bb3b1607f3630e5a2d776f26aa766b61c6c6a8bc635dd0b13c1afb0a82d76769f29aec22bedac0506aba1)
    (pk 9 28 0x6341b5e3a5948a59c7fba27504fae7c50cef4975427b4c689fb9f9856187e2744dea5e7e60943ff079e3bbc42fd715002541e5b89a76c3227ee5281d0611296fb8e131b4b68756b3acb6c652a96719f8e13a3ea8d774116b3f028a9b542d2475f0336cf135e4dae6d689e6d64a592623dfe13b4bf5f0886d86dfe91fbed709dfe4ca4ef5471beb2e507b7f263bc90af369472f022cef5927119bc685e10eb2463e86ec3a1c06eeeb0bf7faac5f6579b1bed118ba962d1472d9bc22e5b8d11b86f5b0e1f0e46f91ef5464b3d5a6da06cfdeafd0347ac6528541c4e13b5956c391ebcb5d06a472822cb3b0dbd4ab737aa06cabf252a35cdb544b5a2c96b2d23d3289deb24c17a3290aeaafb691eb1d08b35919133137a68fe41bbcb7b4baab07e3747ca3143883c7fa227ac4edfee411c301039ffe213c711d0a08ab5cea9266be9bb)))))
  have chunk_38 : ClosedState (140 - 7) 279 (0x400000040003100000000000000000000000000000000, 0x411414040000410010000000000000000000000000) :=
    (br 94
    (br 161
    (br 117
    (pk 8 23 0x6af5950780e0f1cc22968153b7fc51af8371a15472701db4e48ea501d1c1ba961446dca11d6af8f7563ecafbff924da0841c0bec9287c736ff1f60f8d1ab15270da968f0fd3b33815fb6493289cd0c0317a3dd1075bfeafba9be15038628d862c729759366b9114a4e117ac0c3f35cecc2545e6d1441f84ba52f48923e4d852ebc9da1e9510a09b41c077fd3641a3c314252f2705113c1968373f33815924d0c9b7fddb6b61368f516895ca308c4a2181574ca4e47e78980e62ba46399d82e39f51d9cced5f46af2e50aeb26daa7c9ab1d83b62219b5ea10c6cf5b4461c4e12eac1076d74795f23288b446d74b745a819b719aaff8445efdb59945151e1dc70c589cd)
    (br 135
    (pk 3 3 0x30e6f0f0395)
    (br 115
    (pk 8 22 0xd5d599daddbb66d745f953559403469140f40c9c531330e7fdcba42782b611abe6e62ed0c2745ad299c0f8c41f6cd9956cf4bfe73131712a3e2165635d40c8dacc387fa516e4905747619442c24722d2051e8de55c81d8b7779c0351e3d40d168a5c7fb37cc48f9924edfd9894a465b76cd6ba57fee8d9b39fa7702d5264e83eff878e50b445c4e1e820335b4ad72376c169eea0b47eaff3c5a3b7ce52a0fb599d0f98ea87d9b6314a52d81dc7f5d1e6f989fbba0f237c8e456aedb8b877acd6bfe9cd59ac8d22a8a2776f24d1df3575cd707cba5d1d9f21f87a0f9fbdf76f6e3b7ba13adb7cc4a5c7341d83edda52995c83bd636c6e6545afd945030281c44911ccd316ff144b62532a5c8a3745a31af8afb9824d18c0dad40f5b1cc11ca1d169cf478065445c6071b)
    (pk 8 31 0x628e6557d24c07afc8fe96b885478f44eb6568a572146fb22ea58948a54b44a938c564abe5b3e5a5736139cc8a26f487ef49147ec94693a8f528a56239e51c877d6360db6825d2a40fc9c54bb0b54b046d15d52384ea53d0edbf1c9e94446a9482c6fb9a1cb0effa3bd84e3130e731c760c758de331865273f0708e566b7fb1855aa926c94d3258f5a352e651b5f65e2942aefdc5736d71f9f2e54935b14ae57d8b65122e8d0ed9207c211cc2b73ab4955d1282e720b77e45a01fa1994a9c948942bad207ae461da5a3166b24bea347a538864ec713))))
    (br 152
    (pk 5 14 0x2fb9f5a2e6dc49f85f29987144e75b7d7ed32da3)
    (br 181
    (pk 8 32 0xc54a1b69d60f40c510284524c0476d68902d9a5282e91636fbf2d7db24afc566c3e012d398d9c9ed31449dbb7130aa0afb2da45be3d34dd8a20281a264f4ed4c53070297f24dab744eee94c773396caf1540c0a92607e2bd22631c68c52b1a260ec1d7ed51b9b6bd028446303014d9ec76e9637029b6469275f1765e75bb6676aa478ee1dcfe6b8a2663d33d936818157a078e5f7ae751d)
    (br 159
    (pk 8 27 0x698edd891e5da6a5144546236416fb9ab1e49d8abdd478e61d915a7133f34c440443ee8c773e12262abec3c8a202d32f63d643e83fdb3698d6dae461f846499762947e1f93bf77ee23d2ed4cda129523879fb47cd592d8e2752b248760f5474976a4868bca45a725d4a363251d4a2782de272adc510bdcca3dda6fce6114b5760f231f87682e48e01b24bdc54db2c8637e2d939494421f62b44731fb0ed324c3cc2fb24d762ddf8a3b36c90ed05a252fd9c87cd5d7f91e92ed949c226d29c4c2513ef92e3110dd8f4da2a72289a608e69261bbec651143b5d884226d8981063ca586dfbd669529fb4f8a99262d2d6b7e5f9f9db87939130206f2404a229df063c4e2a65833b00916cedc719db0ab4a821b1451f5e9dd)
    (pk 8 31 0x14b1d68afb4895e06bf6c2f501144ea763098e3af52d5d8f5141e5225272db4d9227674af3696c9ebcafb30e7694a252931764828420e23b2439908953b315f62894e130bb402cb83a7c5b03b4c04424ebd68dd2262a8e5e0ddea1d81c9f84e98730a975852eb752768e22076899d14a9ddd30ed31cf13250ea26a6295945e73e113bba0e2064dddabfd9231407911457d9871299ca5ae3913e88ed5d5b39cab5c227e6981d3b1b2ea0652afb394f8a5885fba91ed599d896c899abba53e72ef6f1a7dd1d6056b9d4223a8c8e07151f96efc020769afe0875089b53e3d72994b6bb5e8145e67018e07e217e76ad9bafb0ec9ec908c93075898d4a469275f69)))))
    (br 76
    (br 126
    (pk 8 24 0xc38fdce65950ddea62f24daa0df094a1f288739555bb616e76b4c5925f51ac3e11e8946fb449c50956b020593c75d9ce0be8e98042d24db53e1bd479856cd0ca6cb22ec97fc2a2c2200d08bc4f760b6b611f8a273ada5a4d90f7e2db686f7453e4395720b30e3b4a88f09c13b17168c171c8dd39a7a93cf72d9ef7ed516deb24c0d1d1974211eff951876d3d5da53290b64ebf298e15d34f8288c9e273d96e020f368e895a78c5b9bac228d2ad046e1e8b3917814a6c24f369882e751d473dad149321)
    (br 110
    (pk 8 33 0x5b466862f088949b648f9a3c4aa5078bccea12bfc51ba6864ec44129569466d5a20a82fad1eee685b9d9b9ec0a751d03bd57a2eeb50a988e5592edabe5b3682e28b9b50844ea2d8b07ad1294d03e12787eba37028e80f9ac908b0936f516e6d6893cf61ceecda5d9f47727fc0f17bfcbad20423074d4fba22f2adff5a24f3d80a3aef1883748273c0c464ae884ec5c9ddd0a838a213da2415b90755325d5344d0c52888737255b9b169f097184e042af60a8b6d0a9dbc202a1dffa6155d03a766b9a26f49d447bfc0aa1e2926189fad1729d575ff12a7d9206bdca524c226b12b94e4169ddd64845ff36cd2ac72f602cea675b50e14fbfec9035ee8f8460936388f748d424d8add81d7a3aa49bffbfcffb5a993bd5bf)
    (pk 8 33 0x1ee55882cdf35ced5298baabd3728e72a4571139840aeba29f57c3f0a8b39cec69dd15718e0b69b4bda34a712ec2bd50a49a479d53eaf8eb540ac9228bcd33f0ac77a939a7040596da5cad62aaa3d048c5e72df2a1463cd648ddead57129dd3db7fda2174a2afb6a8d29cde47344dd3378ada23a9d8deecb4584c4d38eda3e43a2d295bf4ec04a76ff76cca4ed23b6ec63768368b0a85bed526c6e11028e9d4f6698b7136a5c4a656ff2980a1a4d0b9df39367c7321309dad50113aea7805d6a1695d0dfd331119e85f5f379edcdda2686d2806e508995ea6d144a53b160e232eb884e2c7361d3474f9bf184228fdf3aa1a0782c85c5ca89a2d84fb4fb1b7fa5cdf6512938427a316ffbb20a93ffc461217b16ee58e6a5)))
    (br 161
    (pk 9 30 0xc462d5139af4c73fcbf61109e3ebec3f1d9be6f08afb47f08c748b4647c4c4ef5644d350cbec1b52b4dc811d313b3bb5568afb3f09f0a441754336f9247cf413adc730978fc906413bad996544ad2a86723d64a3f24c5b0d844f6528d229a1a2625648f4a526d0672da1518c1b293bf5630eee89196d89132133af0fb5293bd6917508a98774647b8f0c3b96d475f6438c562ba2c320c3652b5645dd10a8a54f31f5444e3978bcb1e3c0334c631f05f2263b4496f25ea198652b6e79247b0cb2635f61b413a31c8b94452c689e5d147d705191e4b10d4ec4e9701f276de46c4c391702f36a6dad1882fe790d96c4b6d542248b2e88bce1ba225a1fb66998c44ca86cbf3cbff74722d9072ebec8d7e63d3017d4a0d9792f7451543625d8ed7165d1df1be1b1549309e0ec571e8d106c547a8455cdad142f9b4515f704276abb63bafb156f124d883f76ba28faa2ad31447b562cb531dd14a8e2a5e4ed1f4b2c06e3e1884512c5df508e6e977f641e96ba267335454ba3b5435f8ee36c189c5a2dff91be26dbcd)
    (br 152
    (pk 5 16 0x34a1a529f1cc4792910893cb54da2f7ba84cb49371)
    (br 170
    (pk 5 17 0x2ec36bec3f28b49ab3b2e88906dabf0ff4c1defcd2eb4f1e41a768c75c5ff63)
    (br 159
    (pk 9 30 0x6acd59da77035d398bbb75261967745c23b2e7dab3b7a215898e63dd965eedeb0bebfc6ab7d89d8bb4ebf02fa5ab5cfc8bb487f1abc8df035fb3173f9f7444b086264edc80c8f14ae8e16492daf48986d5fe2fc61f88918c57d94a61c4e6f41226b457d94a9d843d1970fd7db8a01a17c6fbf43586492438bd62b2c2f9f1c976831f1d80327917964679532880d6ad9e5790ec24fe58b630fdb85fc5ce47d8f53ec617a980876bed75e730fc83d652ef896847afb634f86c8997dd8fc8a69b914ea1913fcb6fb6e4357e1daa2d313994e504b444edf37994e44a8b57d98741029714454a48fe90dc734a27fbba1d165a7c2706887e55ad3e5db3903b52b1d6e9d07c531307808ed831f6116492daf58f548e41b0eb44b44087647d323a94832f5e936d563616d1762a7e3b7d774da1f987becbbbe178106dc97e61c443fffaf489e16ac93)
    (pk 7 27 0x1764ba312afdae92609e76533dc8f08147307e5f24cc2762611247ffc7d85deb5313b4d3b35a7edce4ca83e3adf7440437749b5d29bffacf31f646a883b523cff1eacc21eeedd8ae18157e1444a02c350cc3db6b9d4229263b0460924d131d3b8c3ee6bd59dabec362894afc7e96a39aeaee393b29a39133b3e0ec41c93c2da3ff07aa1bf169)))))))
  have chunk_39 : ClosedState (140 - 7) 279 (0x40003100000000000000000000000000000000, 0x400411414040000410010000000000000000000000000) :=
    (br 184
    (br 88
    (br 126
    (br 115
    (pk 8 25 0x3589e5f9372a129f630780b4aec3f27469f9ded37dbc59092deb1d319f5516190af358a0574404547d83fdf2d93f09be2cd6851d1fb398dbe42c988564d4e41b0b48b2057fcce463f9a0ae157842163cce92c011f85955db4896251aea193c8fa53b1c19bc1fcd9bfc793dfe17a4d64ed2831588ee318f364d82a58f4426ff4dbbd6420c4e0b9bca47d9bac8f4a7011b84f8c2c2445c2e6dbe2a4fa1)
    (pk 9 36 0xc62fc15ee722dde9ad7aea4beb99f08ea7c3a96ed14f9fbb67e684aa34c2a16b20f2bca4e4fa2db4f249a3b0ab5965114af64e32735909846ee6ce6016d1e9f9d22dbb64d99c5b3ad2756ff36dd8052750b4a7cea676ff51e72111f51f5d8860892675b45423a117369f6917b1b592fe6a300968957e5cdb4a11086147516a7cda46a3ca5a53c9ad61da14422dea532694cce2ecce3b3b4ca4d2599613eb213cbb4cf64f309576e84a41ed339ee84b6578e94c4b3f285ac3b4625c7d9ad3fc88d1d89c7d27976d336c1e65b0a5c9e7be6f1855d41949ea1aeca62a046f94c8f5aec7d99cca3f3a89d898427d66499be12f0e1176dca27178fb293b53ea16b2533709da4372affaef7f9bea1170616c0d698b77a68661d7178f4d64fa619a4ebb09f4a9f5f874fcd6422bf183be6cc96d8e0fa5781634be3d1fa09b46e4f312d948c6fdbfc9b6891b489))
    (br 151
    (pk 8 33 0x13e17b5b8740c7e67efcdd931f6a533b87bb38757b8f52c2d181a9588a5c9229414116d296bd7a297082764cc5dfbc629458a5539f21b8113ea5378a996e1c7bbe22839ad3446b580da2d798859b4a5d338f368e62a3b0dc3b0b03b18adf600764e7d8c75842ccb3170f1abf3e934044b089d4c69a2cc576011171674538395e72c3dfb87f938fda6721fe92947e58a3406ecbb9a71f4794e1385c3db4b0cd9cdaf3085df61949c87699af31df1af0968a6b210b7a8ec0283b544a6952b0885d105d7d81af55e8d7e36d18859b5354976721d84b2764907ba2c652bde21d5bd642bf4e142bc1c0fd841dadaf0b32d2e8ae8ad1469c894d382022bf18f47331dd9ec1daeca9bc1dcd1d71695f65b5ff361b)
    (br 161
    (pk 8 31 0x540bec9a928307af33b6b9eda66f39217958c5e4ec9c2252c1cca0396f2410b271a0b80e831b371ff0899417d3b443b4ce5668079dfa968a0e08a542a0b1906363d4dbec41371935a3ad92018bc4e077aa69947d5f7a4276d29505cf6c90dbd4c98574c64c3ce5a47a6f375a2750be4999d8d357df367a9c81c4eb450479e98ec387d55f7cdbf2539bc8b91949da658dc425f9381dbe4552c7541b44374213b9b5454789653806723d47d0a4671e3f26e935c14427e7248cb42ad89653cec650ebc13cdd339bc639693a73621915a21f918ecf61f8383b2db5c22e6cc709a44269c1814b69266e1398979a61707f04a541b0df60efd759)
    (br 171
    (pk 9 30 0xd326d2d45f578fb6b436bf3173b58c1cbf3a659ec6bd3cb6129bca5293d99332cb7ac5baf85b7c953599a0a68a9a2f0daedaf6329d5f1d13cac1903617530df6292760e245229d6068860f3d8560cb641e11f4c35f109ad18c9b398cd7eb263bec5224bb35eaf91cd0963b20dd452da26b150ab0c1e988d6bd2eaf9ed7d9d506c6290f4d1b26dfc28d3b44ea64c9c6f416a2f99ca75f8218308f416a2f99ce57eff8fa54c3cd8957a9f6b2655f618b7e0e69774b6b7ec4e1dbd649a840ee0d5f3d8844e3a84a75536aaec451da69daaf884750870d0ba213c9315e467b744cb52c4237d7ac8630654b61b0dd68df93c250a5a203eb237613a977422aafe99acdf62686d3b69b7c549ee1daf13ad15f612bf3aa96086200d4a1d84f68cd06ebe439070a64caf23075e3a531cbad514f93b11534be9262717eb29a1229595ea4f2763b0d8a84e1164c529931ff4da78ab54f6e3d4b13da2bf359e6cd64a625c18afe1cd5a16bc64d68b597689d94b59229bc9da06d6c98c9df88552da2295ec2a0e6b24ed78a5926659acd0abe6e5b2fca54181c377de9)
    (pk 8 29 0x2988552eb6b87da34930a6e59d93cea34d64c9f36652f6fc538313d031106da19acf1359b449d91838c993857d5aad78d7855ad0734dfe6da0b57d876686819d54c4da697936f4b620e6c932766bce9cddf936bef5359206f56bd3506df3ccb64198d5e47ac3635e465479b4b26bec6bcf546becb61bb445b29ad13daf45e9ebf1360cc983c5503034b64197afd7a46533da9464b5eeaaf935adeadf9264ecd79d6240dbe3d3dbb6c6c9628206a8f10afd689dad65a6a8eb2d89b46beca635fea2f37ff84653ac96d34423eafc4e4f32c3b7aad1a1027cdf49a5afd69b3b32d68a086c221be98bc52e30ec4ebeceaa15f8961)))))
    (br 186
    (br 161
    (pk 8 23 0x30e6113b585f74074607a94a87516a8ba0edf74e8551e2539687a654340d6c0a93ada2b481456cadf80e5b699f80f8c8fff150f4dff2d8b6c3dfb4ca546abefdb7cfd2d633d857b62522948541c5bd2651b06ca503df6473f775cd9196d7e7a2311ad8f59213b28fd8c435d737130a87ee44a3961c25c63d0fc8aca72c6873cab150516815923dd20707e635b0f03c8504452c84baa81dfb24759d3d1e61d0345a4e39698f4ca05187452940e2215391ce33a76b40c43312d944d31a47e2d35c11ce4885fca34c4c38974c6328b292e0e36152d8546cc5d8ce522521e9e607ad9af194a48d7e94317e5514e5c903d0330e5b113a70a236d6c25296d2f2d1186c1cbf12845740e45651940f5b5fa2d40c9f7e76054b7ebe76d3f5)
    (br 163
    (pk 7 23 0xd6b71310dcd8062f35e52987710e53f2a2f3a061d14a8844e6bc514b45e5b3f4f0ab284437f9535f7e08913227d3a2b95479d3e58cd704c3cec53250e94aa57dbd4639d839eba65fb5afb263cbf818e6f5e98a20f34e265b8e5fa769689f58ea0611525ca7285453b49ebec89e99af3e505cda340e399873681)
    (pk 9 36 0x4ac61bc116bc6e894a219db4d04d6bb255f67eb440a1fae8909c3c453f5457a83f74af5f6277edad488eba2057fc9b3d9b442120e0ea95ff3dafb1444a6db5568885a612ca01e0712b5e7ed32a30e1767e7b52c62bb6a4ca971e8157a257fc545112fbe0e12d7824db5ebf69f6a9ce318e9afb1b0fc071d6cdaec0d10ced07c0ae22ad6255f6ffa988d61c4e289f2c9298106f7f8c5c129a19ecd6c39fa0f8e54ca8fec7ad76a821ebbd35cb4ba0a6b26cd0ffe39422c9240b6764da7d689873693b2a74d63aff8f4226868c1e8dc118b9195ec926d1e844d0dff30ed5c9056f49e0402241b076bc4ef58e93afbd211848ececa51f8f6c40f288c3efafb1af2710bfe85bf0498d19b5033dad102afda4544e4dc4c0fcc48b8dd3a5f9d9b47a7b3286ca5648457d80b8bfe10e940c0a822a535fad8d7b4fa81bba5d3f2f01140eedee57a0b9b15144f376cca3d6493dbe025efedaf7aa2724c06deac3b25925db29aeda52f89d8daf2953ee89b47daeafc09ba5294ddb1f7fb3b4d62215d70a94ce87bd252074b5fb26c757d94cc937e40ffe1d2a40c49f8748513226b6e2bd17c701bba3f625296c040a82926d35f)))
    (br 98
    (pk 9 34 0x158e2191b973a52d09291b64b09ec8f766b1bf56c2c98f9ff56bd41761df929c7d2ed14d629748f5bfd2eaf9185b0c694bdf630a810e5bfd2e45bb32b0b4808ac118e3faf11c36052bcdac23eb89ec0455b7695f8e4ca2af5e03e3e8f52e02bcb4dd45cba824206ca8f41c2a4dba8ed2938a58d8853c3ad30a3584b72a5428faafa499ec7425848c2dea6d228f5c4bbc64f016f81c7652c58b517bdf82d6caf1cd7c53076baf45e3adfe1247c24756918e4fd3e398239c64f05939447520f94b9a2c04ad14bba6d328457750d794293c8523dd2063e885a54b8b26ca22385dd27c682c421080fdf6971cbadba15171e682d642a9640c845f172142cf44d638f3e28f42c71d81d8b108c56fa2726d1d8d3e1285eb3a9f91c0ba58d8864621155dbd49e3fff883acbb1440aff896bc95e6d10c723cf8760e6b0b52e992e0a2070a9661120acd3f7fc2acee5329d422f535a99863b5c6be1258de5e5f9d26a317a077f8971cb7b4ad71f99dff2a2c8d391d975b47a298e40bd88a8f8cba97d3115bfda6fc844750abfbb055aca2c64245ba49f13)
    (br 90
    (pk 7 20 0xd7ea82d87b74b288f47e97cdebb6bc74b71c8ad22be768d26c4c3634d8474e5a42d3b05f0ec30ebf6995396790ed8805e2e8b9ff69abc052d94416c3338d8519f17a371bac059fe0b6bc8b8af6712ec4ea7e9f3b9ff3a53011624f5da0a7ceeffaf23d299440b9de906716624f094f9dec50267713464edff0b0ed62b580976235b8986f1afb)
    (br 194
    (pk 9 26 0x35e6f94a4f0b34b2bcb6429af4607618d7ba8ff3f1876714b24c5a71466c12d94a7eaff6aa44a62f2fd24daf14a4ebec04d60e216fca6bd5447abec3b1501038c38dc710676bb0bc0e9d9193cb9eee852a14fd92edb5cb6299a9264b0e630f1cd6f95e95e5d217af179051afb2154a8b93b1f844b6a584e8c025e82d57a94c3b27a38f4f6758991c8fbe7403b3a0f3f0ba7fbea4caffced764ec08bdd3a0f99cd7a6a386c0f8c028984489eb144c67e46259d4a583e990a2953b9a4dba4d5337d3ba43f03b9f8969d602bec2974938a501f4c529faf57442525b716b5f71cd592613bd625afbc6746b30c4af25340c1e6b3b3b7aa499d51da6260fe76d717919af12d034930fd2e4e4934d8e46c9d8887302c64b89d763812c0c2e99749b00c932ecb6473b7a9b6265dbee6c6827776271475814eabf493691f4da2a578bdeb137e4d7afb03eff)
    (br 202
    (pk 9 25 0x52cd649744b605712791abe9d848a4daf4d02abee40e3adfe4ef080be2c0482e69878f83af1d6ff29a260207d7a47d8d661169730e0557f8b9d44939ba49b091d5d3b0daf189871f94ba60159d7713273d4473b14d4a231207699345ffcc2d25b1865b5e84e9528d780ad6eb619d4b64e195afbb30e491ca9038d79f621cb62c616742c4c3f29b5d7af52d9b4425267010385a14ec7135870b4936b013944ef261bec00f4b3f08436bf1da7e04c2a317eb05f17a5b8e7524dbfc0ae942b2e41f3d0775f23ad9ee151abc81c4e2c1d4d05f35e057d9ff3fe9bad5f3ff925b093e584529f8510f35eac7d88c03028abd49cffba852eb4d7fdaecf2bd114ec701ea514a743f1b1af5215af9af25bfc1b161af3f0b53d49d19bfc756d7b48e5b0291c6c16ed01d2fe135a9d9394e14eb1d5282c4db5cb7ac4e8c17c52df6c405c9d05ac168a3d05b6a141f8947a769845df950549d18272a464c7844ea76885364dff8bda2427dfe36e985485d607b4ad64ed59140fbc84e9b1c9087d02633b0843a04a43b49336bfecf29f13df)
    (pk 8 31 0x580bed7bdf56edd849e2881c52cecedc6c1baf95fc9215f8be2e5f29936325afff9ff35e69e1bd2144562ff9d358900be2da63e9b4a404743b06ffe27076438dd10598e19b61b35e81bf65b145ad54b7baa33b275ebecd36b582bd094a9add42792669810bc36fd838ede766bc04ea0708a08bd7ad32943c0763034d0cf697ca4ead6fd96c5436a8c714b1a49a782ce9fb5e89249ffc071d4753ba04eb784ed2762a6860f4931780abfdee12289d4f611ba5451ce94dff09d845effa3de82c1de12117ac28e97c9f18422a9e13eeb0e99a6db13)))))))
    (br 190
    (br 88
    (br 164
    (br 151
    (pk 7 26 0xbc4e4bf29b5ebca751e3747dc41741395d8e62ac3fb45c44a6b3ebc4b0fffe3ffacc8f36976b44bca74f8faa51a794de5bbdd3faa2946e1394bac98bbc9a3e03d43434174f8e6d5189f4dba6728fff2eb2d68e8f4f63eb49bdebc174be756a8e7cd948c4a82217e98ecb44451178f3e5a51cd0d6d4ab21c559f5aa52e9b48dd078734c8764cb44529bdf8d7a62b0a1b)
    (pk 9 34 0x34b8bd49e12f94b19d81d4783c049e5c0b4ea5d846a73b7bb0eb292634cbe8fa79b829a97493ed12777e6b22ae55f93d3b8203e3394047305d24d47956f77a8aaecbc622a2f49372a4584a706736375436b4ca5593c2f02825298b814f6853aad17ec360b8aa0f4d3e34cecd2d612c6edc7d4f8dea8e2c5a6fdabfca55dafc1748a499cb550422537ae49ac93848f0da0f97494e973d8fa6f4be2f15699564d65cb04d67d7b8f0380ed313da26994a43faca7905facf36117598be0dc85b44733789ca49e524d1f5d94ea54f699d81c4317a068be0f3d98b9d4532aea19b66b2170da5f3598320e478abbf29c8386948d674914db3dad105d070a17f3642ad14f20cd644f52a153724c07d307d830d9945e6f57d0a29419b94ab449de99520d6893b13f0e2c4546ff42b12f294a524dfbff89deac22956881c6229524ed1736d3038c60eecb453cd32f4fbf672e93fe1c82c6d539b831564e79b591d83aa5096d10f9fed23fe7af42abfa4d32d1387e4a41fbf2149ea40e6ba3c81f360f3fe3a523f2783c8f8b8240cedc0b4ea76e63a69266d371039db387f3e1b585d20f2dd4a1d10aa56b4fa6d10ed93))
    (pk 8 25 0x6a849ad933aba24ef4b5ddb27f7fb8f35fb9e6e6dc398da5aa650943404f33d8bd6893d071306964d07bfd194848fd898dbc17713129945e020767c64e04ced566313bc7131db9d3f745c381454ea82d26e6b289a7c36c93cdbfdcdbff86631d88c4e3265a24e326f36b48cab2271f2ad64a49db78ab6b23b13c4e0507b2422c6f541a14b66f29afb0394a5e6d0ed7f09aca76256183c04753e1d9d44ec252f11a65b2af58eafd8dd13cc7e126d7100faf593ab545e528dd3f1c44cdfe6e54899d19d95cd876d508a7dac80bd576ffc93))
    (br 163
    (pk 7 24 0xef1771039d46fb4523c8c0aed9ba76c331037d646c94937103afb36f5ceb0f9a7b53b48e2269b5e249a763e96e1dbb6c389a1ce6c6bda66eb457da49a2635f86c6769f854d7bfe14471cf4d3b09cf31d49321dbe918ee9d84626ce2393cdd4a6b452da35f)
    (pk 9 36 0xd64283f4f51e6d8860689c9a45ab0a7412d9e4dc87ce63b9b7a427e97ba912cec4f9f0ebd9a49c5e39f509c374f42957044ed8b49a18f45ec97a8376b9da1f1540c85e54937ab93260f86e361ba792153cce9f36c4e1bc1bb14c6e0437b48e6274b6762af8a025b9644293ce92ec1b442d1529fbd47648f076bc0098b5e47c316bc9bd7ca01fd81a9132cec36bd6bb7f96cce7508ad117890dc55b5ed69447503b0c0a2a1da0fba291717baf2674f8bc255d17bfe3107d6bd3b475123a9380e9afb2be0f2d894d79a612cedd94c513d9b6062edbcecdb41f206a6dfe3a2183cdcda5b33b1094bcbb29a94070ec9d6880e36038c099d9a4a63f0ecc4ce07037daa7cce6fbad3f3927145af1568b83bb450b7e189af18e7a6691f281b5ec66af7f8734383d06769f35d17015f7cd82ac6af19ba47ba2768eec3737ae76736ceb441bb7f91e35a3a665298bceaf5150edae927130f35a20b46efe59ca94b465a9f263763b8dfad7290e2c8a23986d0a5d1b8fc9e4b731151383f4cb4647b5ebec6bc1c09e479568bee50db4c55b121c6deeb5ebec511dff25d6734f9b1af69cf87bdfa4799c62f31dc52cf9b5ad2ee9a140e288e656ad78ab2950e45c76e289c7)))
    (pk 0 0 0x0)))
  have chunk_40 : ClosedState (140 - 7) 279 (0x40003100000000000000000000000000000000, 0x1414040000410000000000000000000000000000) :=
    (br 166
    (br 122
    (br 64
    (br 135
    (pk 5 16 0x61d7d93dbec9016ff5ea5f22a5cb6fd30b69eda66b6f)
    (br 152
    (pk 2 1 0x5f64f)
    (br 151
    (pk 8 25 0xc60bac6e4d96e81af47ee541649c6fb076d7a687653afb12886d296e55dd9b54a2144c21369ed926bc258ca239df1c5bb10a0689b7c7e02ea00eb35e4d886451285c9a6be5c025b1fb29ac426bba21994d6ba0a61ca51fe985295735771b9966bca458523b077a404e805bc72818cb61aee10b92097a7b6fbad2a5cb689904a3ad7d92e430143c41fd6722574ebed8deebdbb35a0f83d3ee75dd1364aed7d9765dd4d6053aa93246bdf6eb5e692d915946504a24c0bafa97d6bed4a5f682c275396b76ed31634eb3da096da60f329f87e9b14b109dbad9fb5ae9d27)
    (pk 9 32 0xfc1effb4c2115ee535d2eeca5e7029775f09d13bb9860d0a6f7134dfa5287628a96d799435ecba4c2db0b5d20c25a534b2847a268f8760ba96694b94e0ba2651636f8145c510c1700fa75dc8a52d201b757d34a9729ddb82fac6f6bc0ba6c28d7c054669bd34810c55d03516b4382419f8be94e6f109194b7c04257d843d2c0c824a4e2942703c40b212332a9652a261d804a3a604f045313010a23b7169759b647c9bc31fba4a5af234180507a672c2994d77d8edca2899afa1bb9a010dc8bac8cfd7764b8afb4b895ff15f53ce76f2d095ad5dd7da16eb4cf6bd01bb039c5551915924fcab253b55c5480dda6c5edda126b288614bfa7b0ecab03424ca2893dc52e6f5f6a15dd20113829048427108b36b9061dca952ebb9af4be57b56fd1449e8303be7899132136815748dc46bdc48e14de7483ac9d4788513279152ed33d8860f12bdd5f2fb83615e98ba0f9ac15be2948daa7265b5e40a12df75089bd0a655d0b71658d2059a4db5a26c2df36b8996bd1d0b2f))))
    (br 82
    (pk 9 46 0x34a0ed3ea5520ba8f10c07d0d6fb24de62d6b49f9a57a42852151542dfe0ee5f722913b7cc4064ed6c2ecd7a8f6f886c972a85c98b49fc1090865c35e8ca239ba30e5b139e8a50930e823d253f5ec1de99a65b05076d3750273d5b35e2c1fb5e63060ec6bda4c45132cfd941d9c9af2284a147a04da187026d00c18841e165228e1009af2f17aa56b149d09c092ed7a61094465d21afbb696d1af171c2393b4ddb815bfcde3d52ce50ad2bb96da51d2930e4d8bdafaf897628fa8d64e310b25f5c186f215b05e9435f068a5deeb4c218509b18f1be5c2d4a22aed871b71d84e8c721da0b49b7b8bd7abba7cd7ae82e383bc66961d764ec08b6f7035ad7e885dba7ca51ddaa74f864d93e52ddc2118bafac5d0523294944daf5ae467f2d00aec3b69b183b723d216e97123a120cc58cd3028ec92068145e89a14db98752d7ad7509ad02bb6b784213593c8ee91e3eef2c36ad4296a1daa250cf9af236328cd)
    (br 88
    (br 113
    (pk 7 27 0xd6979d88637368bc046bcd65633a8e93668b7fb129c9a16068458c7e9f6b899a58551e329083f51e8f9960b7fa762f4298dd8bb97e52084f77a46f7b5f6209fafb1d0b035aca58c1c8c07d3)
    (pk 9 39 0x11a9d8bc7ebb1e8e9d51c7626c5e0f23813aaed628ff5e50f805953efcb4ae29a7be3d273db94a52e2383bd4258cca0275238ec7a0edc8bb47d6f576d2e750295a027b03a0a91d2ed1deae53a8ea769f89abc076222c28bd07b7faeddb166c0d9d814ca8e82070142a68f7493b2760b8ecadfe02d67b7a9432e3d09eed0a62b64ed1da6726bcde04e973b1af585a57b9a4d7a3eb1d3ab7f96d5e6207d68e427039bf5bdd0a825b0ed135087e24d66bdbff4c42039e976ea35e63dfe852dc0a216b2f07a0e7261dbb7108149b7296e0ba08b09d433474e5f546291d0853473ad2e4e13e93d476bedfe853ddf603b69072dabc0576df42a69c949ad1f105e0ee272212d919a45aedeada1394e90932b44322b1aa196ea5af5479fa0895db179ae3814b6290bd3fbb273a1235f34a74b86ebb62094d852686b8d29d379c9c84d63a1723b4ba8a8abe2f2926f58ef12767a1db9f93df64ec69275f6219a2f31162be3f0069b1f625092295aedf494e659952d4b9d5c45e8ede17859d74cd6bef08653aa093b085af26f42abe52f6a5))
    (br 70
    (pk 8 33 0x7ca689cf56f46b8f08f7144d28add0d0f72726cdad31fb5f3a3e97279144f6617bb5a5c511864f2df137ce65615dd749ce728cd37d7dbd53cf64d01f69844ea21aedea971457d813584e057d845764da5cea7b7b94c78203c6583011e8eb7c9d77ca02e52f3ac51fee2a5c9e5bee5369ec5137c348410c7013435d8fc4ad691b4a52d5b7c8a971ea76dfe4e4fe736d511dcde6d0396f4b0a2529b5c9748a3d2794b59ad19c9ed1da61094dd9cb1fe6d37c4c6f0a33614288518e5dea80b5a8d5e44ed791c252703f120822a47205a64f075c80cec639d8a2c9378c517a6b895abd0293da6276b4ea1243f7b612dafb10808e45e54cec04ea7b5da38f451821ea3a79d64d0ff4c28c7611e93e2605c589ed2b5ac6d31d1442c7a0e3b)
    (pk 9 31 0x86ee69060ca520c433b20d3b6993c0f4916ef647450fdea699db4ca5467ab68744f52f11a52893d06df4ec8ec381dc5716bc1bee9cd04206766d08f2e944e428ef9753c9da31bf2976b70fdeb5f07dfe219d474caf52dc51629708f392be0ac2d5013d48ee98db4219a5da94f631e96151c6acbb6d7a90a19da39940a1602dd35cd1956c9e424354a6d943db616ff16c8c9b5ea5c4a9f1fb089b4d47610dd4a7b50b196d2ea8eb277a4d28e72973a10e94d2d0c8eea2690a3ddb7f881c71d2daecea97bbce72cd781d5f2708f76a50380e9e27e2027b100f5a30785cec436aaea5cf6652db0b4b88bc05ea8e9a6d13847b788ede4d35a6cec024e7b09cbdab745109d3c5bd247e21ed229eda50a0297ce8603e898a3766309428a27235b9bb01d3c5e3a5dfa817d6b4b8a6a313c3db7637929ed5f611d6ff52976718edac3d2c3b)))))
    (br 82
    chunk_33
    (br 126
    (br 109
    (br 110
    (pk 7 24 0x1880b4c9e02bf21d9ecc4fa46831e8ddbc6f723148cb6492df015fa8f1dd4235ade12b92da084b7e022dd1e37ddd555e4e961beaa50adc7d37cb2ed8de9f1f423d746a7b61bb662e58dfa5ae8fa9e4055fbb61683012dc5b3a751be38dfa561ae98a1c7a542a251d632916d3ce48c839a2f5d715a43b35811ebb6c36ffbb)
    (br 108
    (pk 7 20 0x3f2ca4f1e9d49d8b611793b9a4d2d95df0a7f26a2d90c155b2c82a2d6e6b4d821d86ba464cdf7933e8f4087b5df7c825b9ccdfbcb18769f830a4d5343b234fb0dbfda404af5dbb03c8c0f3265da9235b1780b4a0caf37)
    (pk 9 26 0x2d87d13c8eda44a5ddce1ff3ec364c7e2fd66b4593bd28e67527cf332ddb078eeac774fbdcca1b5a09acf56c5b5b8c9b79079465d29ac940265631c41714ded696e62b6edfe46f8f5937a19a1876fccb61b4a22fea09d4dc4ef5a3809d40d0ecd43e917128f45e3f61bb6d2b1d0864f5858bceaa10ed189f3f1931935b4737eb6d446c469ebfd07593fc93686eca3c067ce505cae3c23ccb618f7fb2e4f9f462771cbaf4a6b7b63d00b7b6a61bf48ccb6bbb639b5ab7690779d7732c7eedaf48a326169d80a7cddb5619d504b70f087d6e6b2312a7f5a619d1bc09b36edb0cea7996c0fb266aa12a37c0a7c0792e077dad1e89423da4b72a61da95554e3268c731f542bbdfe7e5cee296e3bb0ca77e87643fbfd5e0cb3b151f6569d4c27e536ed9bb5d88ee5d9481a2f2da1f6b72895ae7b3aa0919aa853e7e9942c04fd822b3479b2c6fdfe5b8e6bbc192e4bcd02edf1ab54eac63a161cd3b76ed33db8a03ac05466f950e7f964c0e6c9cd3e86a5e4685d9cd93d6c63b25b42eddd)))
    (br 159
    (pk 8 26 0x1dbeff3a1f5458c5e6adea2f8ee91ed75f917a16ac6597e835b7e843f4b1fb0ebb435ae29288bd2e832bacd59ab422c73859454e6b808ae98359f0f2e2e3ed0f9becb36854fd3694fbe026addb1d09422da42c944a5b7cee42077be3b9bf4b30e7ec3ee2e3ed89be2dc3e37f58511505679649229b48e7d930eed36d9766b9d93ed665416fad9b5db8a6d43e51690a2c70641a132c835f9cc41d6c3dd1871442a76f74d506fdbb8774fb558cdbbf21de0cda2a4ed8c9b69418b31dd35415fa02d0987c3)
    (br 169
    (pk 7 25 0x83ea2f77f9973e45c9b29d776bbf24fd093fad31718a313513e0f583c4d8ff0ec19ae1f263d927a9f63d6949fbd2f6842cdf3b9bcdd745093d49bfe0f19920b3b1066e3543ed2a2f8eebf5dc377c9b61df5d7a0f20dd47d9f876d3)
    (pk 9 27 0xb27c85aeb628ac5bfdf1a9895eba722d819d877ce3d6963ebf7b65417a68ec68d18428bd42cc4e4046ac33b2bd1ad3e702aeb8bbcd0f8ee1e864f0948f53e5464df911402df9147ca92a3e8099672855c8faa593c7a5253944bf0163be2dc68942fd937eb94a484215b3914406ec2557802b27bf74a593c51291d12b8a626b3b2dc23dd95eba72fd317e5936d45ec2052ddbe154f1f42f4c086345574af3f20a129bb8adacef48040a2ad72d95eba82bb1deb17e026d3d8e732c7f3b278ee9f6aa7b1f484fdbb0175d86ed8074c5e1d95632dd74a7a103eb26051f1294e05c5574cb763261e327fa52a16fb787383ba1fd3589fbed730909bfe0f8dfee2f3776c596b4b72a53a341d9a89bc63b93b9f13b6fbb6652aa4d65130815de0c1a93ea11bcdce6a58cbd593b6b4e576023ddffacdb61bb66d1ee6faed42de6acbfdf6b4da62d556c73db16c087383238ec592f4f4a5a3b7d77391e9f4af3a357587))))
    (br 110
    chunk_34
    chunk_35))))
    (br 160
    (br 151
    (br 109
    (br 94
    (pk 9 24 0x6b57e7e297081a9a752daf50f8dc01c2578d4bd75156073f00e7f7e5fad93e7569012a6115295a59a3d229dbc0c7b0380af4eeb6307a81b4cdd4a37012903b7c3c96e9ab454b1eb4daf3e79b195ed78d6bd228e828ab38d3e894a3a5b162a22f495764d83cdd0f8d4c62d4a3d33b4c0e02c39924ab43e1e40d3b4542a15d6e719c09b9ce670f22a7683441f74d1b6887da1f5e43cac53b5689e63ac5c649e7d58d70f9d5ce16a670fceb1cf8c267d6294e859a86eb455e00eb5b05f03cf6bf41687b225fb295e30fce419f14a71750b6b8e8816fb97ec38f692334156882409d3afeec1a9f839ac0af7329c83c2c160d1fe9821072454a751dbd0b70367ba16e8a1533b24af22812f494c707cd5df8ea2539854fb0eb171a6e71a9ceb1532828dcd7032d12902a0625160b2bd9225412dd0fafcea1f13)
    (br 103
    (pk 7 21 0xd2bf32b1b5c6e9f356bf3a5a29b27d140e2f56d7e07d635de94b0f80701a737ddd1eb397a07d319c9b6bcbed68a7dac968f3bf55e0fd4a28af2bd36e726bcd6514ee70e6cd9cf05b74d6696579ac9dc517e8e1cfd36c65f60e6b3a66bfa220a95c4ce071577dafc7ac3861c4aa53a9513639bdc3b7b13)
    (pk 9 30 0x1bca884ce9f5fa1f7da2ad4a1775927d575fe10f754ac2fcb35efb19aef4453a296fcd64a2fd00f3e2b688771ab79ae2600b3eab41f0150e1dfdd1371612bffa2c67441ebd3526cdc639f671d1aff339bd4e0e94a3b8d6bfcc38ab4d131f4ce7b43b8b0f58cba516487ede457eb5f4b0a2af1577d80fbecd799d3ea3caf015d2fb6dd4b1d5ad7a4db199cd0cd787d295eec63fc265194e8ca0e17ac9ac96c4237635f66bd747ad28a944de70e439e66f1e96d511b9c817c547d4fec852efdf8108294a4541f5d1f85eb3a6083a69e6eb8f32cb6bf5e44b1cc3457a6c66dae3737a2652ff425cf9fa55b3688de1beed2c5487744736fafb29421d93506abaded65503475eaaa5f40372b1a35a52d81ca40568a08562646e98b79201d64d6474542cce7da58966b3795f66b3b2c38c380be3ecd4d7b87339d4f31dd3eba25b4c7d5e51a44f6452ee96ed12964203814b6723bac94b44efc3f616b03896fb35957b69f9c2265435528e9af19cfafd10843acd2d7d896bc80561d3ed64516335e799363a25afb5a21dfd33f3c8f)))
    (br 117
    (pk 8 29 0x1add11e774daa8b5c7e109ac5ed2f241ce402f6852ac733febb765d0f051ba2c16da89b2634ac99aedbe4c87c853e671e6ffdd64c171ccb77eb9b42b24aaa847956456b28986e3425f5eb2774f43ff4b10bf5ae0e54ba0b150dd688d576f56b23d03ac7fd93070f3d73e3267fb235e073686c55871e6c93586dce6722b5e039fae807fe5e6f47bee2eaed68eb610347e6d35e61d75ef26650d8a22a3d9a6b528d7822c9b546abd4be06e305d09d64bac9b5a3beb22b9b2acd786eaf47cda22951ac15cd9a80affbd59414168d4af672dd8c0f1)
    (br 126
    (pk 5 16 0xe83a6bd142951b858081443390eece3eeb08b0e0eebbf)
    (br 120
    (pk 8 25 0xe2a5fe48535ac992a6a34ea128dc0322a3af715496f17f75b4e5839b78d8de7c83cf685821ccfa3d964bc823cbac8d7993558e573689cb7d82564cf483be163a129c864ca7ac0a851dc376bd3e7fcff4976fb3fec927422cfbd90a21515abad56821a91f41f35f3f346bc595061f8b657d9932aee8a8d47fad15f8453e3b87942d4bea3d4b64cf6e1ccb2bc541a928a6e47255350347c6f746d3ecd9689aa45bb7ad64b63d0575632fdd7a372af88e29fdf92e81a7cf93ab876b201b8a2a3d05d7db89dc52ca9dd60ef3878d66ed5a7c373b8f462b8a0f9a6a2c927e683b9fb54c38f6fc7540d7fee11632358ce8bda72da3c39cbac87582dfd7fdaf318e79a2aa59d4fc6a9bbb)
    (pk 9 34 0x5334afcc98f4770161d51338510f45101691ba980b057d994289bd68b6861daed16bc5a204734fcbe4d1a56cea2f3ce29eb2a43ef7723a88b0e3604eb1b80ea80dcd2daa37e67ffdd07368ddd71a5d6e57fce46a91e62e45738df7e18b3429e981b0e365399314c94559af145ecbaca579f8d28a2c99a51b3695e2ad71a94851fc99dea97175873d29ccabec1c64c84ba3f6abfe753d8a2f70382e6526eec2d84b5c6ed29ef5e1631793758a67bd0a6f7129573a063533f3630e2c34a6cb826f4b5ea652da6edad2887d694bb69422671fa0cd3d9a5e65bad17242a287de6c053143ee48cf7d8d2515b0b14f08e6eef197485be736da0baf7593594685f945af6952f55e884b6becc99bcbbd6740f92573eb72bd87d6d1eeec5e6edf6e6cb76163e273657fe83aeb24d0a655a0b94b7757d8ff59d60d7c5ceb3a47ab458708b5ce7356303b0858e993d9)))))
    (br 126
    (br 147
    (pk 8 28 0x10816dd00dbe3ba0d7aa5eb2326cde3733aec351b8ee8198b9b99c0a15bad552c4a5d0686b34db94b021df7f58e4777b05477d6ea1ab6b0e11ebdfe1f5be3baf28326d4b6ff469bc8cce7b1baef9c41a952daa97dbfcaf6fb9c7a7b3278c3739eeb875d89676a0d0f98733a346a30f3477639dbf40ab1b0ed2d72bcf602dfd6a594efd3266d73a77cd803758d4b3699308f7e9d5cfb22765d61d858ccee6d06fd26daa3b8166888c385d1458eecb7ac7d368152e65414edbfdaafd1e809744549d5beb4759)
    (br 159
    (pk 9 35 0xe6ab20b9d934bfc8b8ab876cbcc9b32d4b48f6a8559c92677277e89616d937ec3e6b33ac55d61ce737cba4fad0f8ee67493d6439d3cd975b45fad1ba5dd649bff89787c3eeb23144b4ec772883b7d66554522f7ba4e5b9db8a25bdf8c9afccaf7b454b08a479b5cd87313a9691e315871ddff26daa6a123cf3e71e6cb4be35d66536e1012eb2730eb4524c0f4be61ca8cb0374da4bbb5cdb5969144ba22dd6d647d9da81f3abfd23d2f89665ad93b111e6b44227699692691ea5b9b5450f8286a770d536fd7fdabd115601d660c3648d27ba4d9dad56b2c20f7e8aa0de7a63923ebd1cc0d43e5ff449d07cbd9d8097e1e39117fc09f5a0f9da11545efab357eb9b3fe54971ab3994d7a6289ce7734b066d6a937761a86a2ff25226d9da289381a97ccb08a0c9732e1f76f74e7df326a21a9dc6f4dbf4629f89de1359ba3fd73257e056fa0cd3aca3009a697cc5d05a83eedd3b70ee9cbb818a2673590fba466d41e3)
    (br 163
    (pk 8 28 0x2d993d6252fb5c511d36eb7b83d24c6a0695ed7338eb870b3f405e664c91df4e73f09ca2d288c249c1229b8a25ba142702d5eb7b84fae13abc02d59a9ab12c770132cfcb0ece1381e6bb23f5b2a11192042ac39b4229e4b92216676bb7d27a5c7e54224a0a20a2ab3d873271f96e97cceb60254a705c4ac927b9b089b5fb0613c9c352a3afd469c8447e85736b4505944f09d64a5993c61eec92bdcd8d46fac0b94223998707b4ac66d27a0f4c5b1f92a5b160b39d6d65cd9ae08e5958c61db20f16ca8a2042740cd654450f6b27d3254bf711888af252797a4d8220a464f3a6b3280b1b9b2acdf073b)
    (br 149
    (pk 0 0 0x0)
    (br 115
    (pk 9 28 0xee7e0cab62bfd6d931449cba3f2a2d07c9ec969bddae6ebb20ff4e4045b4dbfe122eadb591dc9b0352fde993c38557bbfc5b41e337fabf9cce48ae8ed5b41f69a0b5cdaf4e4d677fb198d9c9b1d465d1d0a8b7fc24ce0a6ff111036f008563e672adaed95b2141a2c60efce736ce7473633af43e772a55eac2d951634caf4402326bf2ac2cd30254cbd682b0f86298702eace47445026a0056c0a5592abd288944f30ebbd29031535f7d0a559f4c5c72798d445c6370146f86898b86fa437fd5e8947d5781cfb7694d69564dceaaadab870aef805a614bdd58560b421ddb4c455db4a790a0295d923ec3dd6b23591eaee1f0900c61c9eb613d0b548dd2de52064314b78fa08dd6b416bb27b5a6f8506f1f40cc38c99ddace910a3ea95ddf073bbbf2eb9522d9326bb0b30e856b57a0194474029dc74cea58dc2caa314b5b4119cf33e8ab7cba8cdf28b8a578516b202d9558ab1447d91e6caeb784f3cedffd2fc047d33b9da5ac95fad2440a81df1def439c7c03a6d28738b4c94db264e156b6015565282257147dd2b2576910880bf4174d10ab788f1c1eb)
    (pk 7 18 0xb44df42ab6c3b24c984daef39d393676c169d46fd9b7be9d656c4a6f3a9a5bbacba8c3bb28de2b7a69497d63b95e6b464fc92718b93613babdcba8c1e6527b59370af43ee1d378cd64ebfa3f44e4ba60ee4e2194e11ee293cca976373647063266b6f11))))))
    chunk_36))
    (br 100
    chunk_37
    (br 178
    chunk_38
    chunk_39))))
  have chunk_41 : ClosedState (140 - 7) 279 (0x400040001100000000000000000000000000000000, 0x3494042282410100000000000000000000000000) :=
    (br 155
    (pk 0 0 0x0)
    (br 165
    (pk 0 0 0x0)
    (br 125
    (pk 6 25 0x1ac5b9f152b8837d805a8c6a7997d9735b2bc02d4f1aaae466bffe3900b4e93ee2a9621bbea34aafd57404ea055e95ccc9e3e8d4a219cd04eee4e529873144d0af70b61)
    (br 113
    (pk 0 0 0x0)
    (br 161
    (pk 9 38 0x1ff2a2f3480be97c777b51ee52795feaed5ea9db57dbc2a1ec9243e663aa4c0f098ffd7dca64c663b1f2be7a1b8286377fd4999343ed5bd81d7b222456daf1ca7b0b53566a3435737010953d489b83e5a193072b956da2bbb7ff11a2f43702d18a40b522116cddcc57288e53e4ae6ec3b6518ee82fc9e6aff6accb5eabe87cc549612a6f8394e153e90fdcc82ff944df6141489b484df5e999bc97c6dbd03b56571244dff57c74d464f488cd7b0e0980b4af9ec7b46075e882dd5331e9afba3cc00b4a9aa0b57a0714542d928485ac8ee09b9d74a66873bcddb57d77559248a6d47d874c1dd6d47ae8e43ef9c0d140c376863a31782d0eeaca13da0b5ab145af5d6a9ffa4d92497e1f092a15523d84c5d41128faa3cf9429e805a3e587729cec9a688a28c6bc8d3cc97fc5ed5b0dd3a06d50f6932b40d04c1eaed33fe64cd3d64a47cb5982d3fec3813d511abb24d9ba28cdeff513cedee4db5afb)
    (br 189
    (pk 0 0 0x0)
    (br 185
    (pk 0 0 0x0)
    (br 177
    (pk 7 34 0x64c7c805a327fa7207fda351d3edd269d60d4ec89fa63492931d7eec9498e9b42d7590e72164d74d7e9a79a67d30e559e689b5e52126d2b87508fad5293818850f82657ae8a9961a1b6ab8db2d46bd5a35fa42a79cd1b4bcd266199d2689e65a3526573171d0df48cc1301689f535857bb62a8d6f8d4d7814a54f3b847a02279dafb)
    (br 197
    (pk 0 0 0x0)
    (br 135
    (br 163
    (pk 5 19 0xaf9af32d131f4ab04d07d22bcb9dbe826f13ccd3455a53da1f)
    (br 117
    (pk 5 18 0x27749d2f613dd00b47336aec9de94136a93cbc9da976ee71f8cd34cb)
    (br 103
    (pk 6 33 0x6bd19cc29b4a76cced13193351cd75aaa104c079ed34549696762389952dc4a029e55afb13d0a3d2acf6bed493b2881d031fbfe82d27ec74174140cd0c7aff9e6d289bb73ddccc3b594d)
    (br 115
    (br 153
    (pk 9 26 0x7fc310bd93039871872a09cf8846f6c8bee939427b4272946885b1530e7cbb63272571d50b7c139f3fce74f29daca15131ec1460915b5b2c91564e2aee9ad759175bdc8724f421389ec99e8ae36979d0f44ec38215d3680ef972a92b8f626ffa31adfda1f6195d791fe01b4a7fd931965fa4620e32659b1447ed6d485f67d926286f9f83e6b54e4f2748c0c85104df3ec9aea26230994e02d2262156c36944a77cf6d71dce4af16d3d93005bad5d0c9d263aff9514b4aacfdbbf9442dfd93c819e69f5771e01ae8e91b5a4e412bff43cd932ad4e19381a1f27a151330e463268980b5dede206c3a2742d7992ff9b26cc4eebf4e7d515cff35e5da120956bcd208c99373e7ca922a00b40e7a1eb7e2613bd8c6e8f71f1ec2e279ee15b22ebdea84e72aac5e3ad7429f3a4139d6940e81805a3d035c80fac9aa016cd33)
    (pk 9 28 0x5e17dd57c3eb5e3fd07c4f1fb17b266ea594e326ab5247b4130cf655e1eeb22eefc4c27dd04cda9a2a49563ea9002d7da276b4f0bc8619eb23e956b61369e0996c4fd5692ad2eb993af1e95037d6a283cc514a40e6a83e3e8a95fcedab5cae210af4165afa1bb5e3ac9864ccd4e2bff46bdac5f596511bee610dd13e076594866ba571d04d176419b11a83cf6974d9b3311593151ebf5b2310707abe5e0793e0f03cdd96a3dae3b94e8202d324c9a9262e528d36b4abbcf999c8ab8a071f5fa28805a45a1eb99af2bef896d26826b3a7299336f789b52331b5966b2332964b65ac0ee4ef3d147999390d0f1931ec2e57649ebc9c85a4c721ed28c99eabeed8c759371f20f1e94ea119989448535921b9854c4a4c3405a0793efb615a52148402d52573416c90b1a3504ca750fe82231d64d6685b20f00b4517281ec987feb35987c392aae2d8f402d76caed7802d0cb5b64cd7cf9bf76269e8c2123ff8412922ae76f2f2ab5094780d96324e52798267b7fd1361d03))
    (pk 8 33 0xd2dcda5040f0b664e09dee46eaff03549cf93f07dc3b5b4998beccdb2daabc57fe8bed0b4173432bb251cfb7c47736d556023edc3a0f9eda49e51118fb70e572109e32b6f33f665aa257b25061f0736f8478e5562152cb606a934d69332b9e66fc1f64bf45fad066019e7bed29c95e6f32cca02d05cefb326fd77cf97328a310a9627ee66eedc332f70e579e62bc3e6f80b5a46407542f005acb2affa0616c6f80b74ac9849b95fad97791ba4415b53867ab1af5782fb833e1e8fb569ae9d07dc381a3afd8ab5a6b5caac0448094d55b5c9fde29460207714a70488c267d036b33156bc9097dead4b43e016dd1ff55b56eddae87dbfc77178e96c016a320a07733e9be121319327efb35)))))
    (pk 0 0 0x0)))))))))))
  have chunk_42 : ClosedState (140 - 7) 279 (0x400040001100000000000000000000000000000000, 0x1414042000410000000000000000000000000000) :=
    (br 121
    (pk 0 0 0x0)
    (br 157
    (pk 0 0 0x0)
    (br 104
    (pk 0 0 0x0)
    (br 127
    (pk 0 0 0x0)
    (br 129
    (pk 0 0 0x0)
    (br 151
    (pk 0 0 0x0)
    chunk_41))))))
  have chunk_43 : ClosedState (140 - 7) 279 (0x40009180000000000000000000000000000000, 0x401414042000410000000000000000000000000000) :=
    (pk 0 0 0x0)
  exact ⟨chunk_31, chunk_32, chunk_33, chunk_34, chunk_35, chunk_36, chunk_37, chunk_38, chunk_39, chunk_40, chunk_41, chunk_42, chunk_43⟩

private theorem chunk_31 : ClosedState (140 - 7) 279 (0x50001100000000000000000000000000000000, 0x1000000000001404042005414175400000000000000000000000) := chunks3.1
private theorem chunk_32 : ClosedState (140 - 7) 279 (0x50001100000000000000000000000000000000, 0x1404040005414044400000000000000000000000) := chunks3.2.1
private theorem chunk_33 : ClosedState (140 - 7) 279 (0x400040003100000000000400000000000000000000, 0x1414040004410000000000000000000000000000) := chunks3.2.2.1
private theorem chunk_34 : ClosedState (140 - 7) 279 (0x400040003100004000000000000000000000000000, 0x1414040044410000000400000000000000000000) := chunks3.2.2.2.1
private theorem chunk_35 : ClosedState (140 - 7) 279 (0x400040003100000000000000000000000000000000, 0x1414040044414000000400000000000000000000) := chunks3.2.2.2.2.1
private theorem chunk_36 : ClosedState (140 - 7) 279 (0x10040003100000000000000000000000000000000, 0x401494040040410000000000000000000000000000) := chunks3.2.2.2.2.2.1
private theorem chunk_37 : ClosedState (140 - 7) 279 (0x40003100000010000000000000000000000000, 0x411414040000410000000000000000000000000000) := chunks3.2.2.2.2.2.2.1
private theorem chunk_38 : ClosedState (140 - 7) 279 (0x400000040003100000000000000000000000000000000, 0x411414040000410010000000000000000000000000) := chunks3.2.2.2.2.2.2.2.1
private theorem chunk_39 : ClosedState (140 - 7) 279 (0x40003100000000000000000000000000000000, 0x400411414040000410010000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.1
private theorem chunk_40 : ClosedState (140 - 7) 279 (0x40003100000000000000000000000000000000, 0x1414040000410000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.1
private theorem chunk_41 : ClosedState (140 - 7) 279 (0x400040001100000000000000000000000000000000, 0x3494042282410100000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_42 : ClosedState (140 - 7) 279 (0x400040001100000000000000000000000000000000, 0x1414042000410000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_43 : ClosedState (140 - 7) 279 (0x40009180000000000000000000000000000000, 0x401414042000410000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.2

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) chunk_5
  · exact close_prescribed hq (not_goal hs ha) chunk_12
  · exact close_prescribed hq (not_goal hs ha) chunk_32
  · exact close_prescribed hq (not_goal hs ha) chunk_40
  · exact close_prescribed hq (not_goal hs ha) chunk_42
  · exact close_prescribed hq (not_goal hs ha) chunk_43

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4.result
