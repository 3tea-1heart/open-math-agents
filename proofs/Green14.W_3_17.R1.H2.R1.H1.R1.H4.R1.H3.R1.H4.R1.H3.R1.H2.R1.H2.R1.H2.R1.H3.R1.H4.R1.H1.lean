import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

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

private def cellTable : Nat := 0x1000d7800222007fe000fe7f9fd8002d1fc7ee001370007580005400010fbbed00002800001f47ccfabe5001018003d9f07bcf8bdd000f73daf64003da0010300112800889e879e0021b0010c3caf21e678e0020d000083c2f0400408efbbc789dd3d2ee1ea76cf5bb47e1d9800649d875cfcbad0003d80012c00090e9ba5000f2800799d073e000de739cd3a2e61d472ceab947e9c980059400160e3b8d000478003a1c470e00178709c138ae01c86fe001a30009a37ade400122001b100033800179b86dcdcb6c6e9b5376da400192001606c9b1366d840030600053000ea80077c003fcd5b546b1a935ad44000ecd3b4d000c534ad21ae68e0008b00054342d01a267cd7b3c6f99d80052400188cdb35000ed8000cc00398cbb2c661958001699464e0012b000eb322c84001ca001c46398d31ec619262e0017062989332c440029a000e30007a30ac218660e0016f000c6800399805fe000805f97d302be1825ecc3af50004d800259785de000b70007980073c000acb9ae5000312e2b81745bcbaadc5d96d80007c000520000b001092d2b416a59e00211000fe2cab216658cb5ac50001f2c2b04000b0afabd000f58007d400054adab4571598001115855caeaad000be2aaaa400128a9aa5000df8007095053e0005d0002380034c0004200018529498000894851ca5a8c5314529aa214e50e000ce509412a2a016c4fcbca7c6713d800624002e49da75000d280031c00086000364d935800729344cc9ba644e131800639304bc9ca5d0004f8002c92c4ae001970004e25294400322000ee4992524e9212a48c96a45000528002f12047e001bb0008923a8e4003308da35000bb2328c11e45e001450005322a8a4002b600168449112268811643c90a1d000d68000f4003ba001f9000f88008a40044c83a0d0010f8008510440c82a0500110800859003fc809fc420fd2127e10a3ec859f5000e3800760f83dc7c9ed000301ea7a10c3ce000da3c8f18004bc00208779dc3c0ed80035c00158759d5000ca8004ec0037a00034398e5800150e438c739c43a0e11d2700ec37e000b9000bf8004c8dc36c6e9b5000a71b26c40028e00079000c21aa6a0d634e00071000851a2684001246799d000ba19a660d232c6b994378c921a6413c31e000dd0006018a6240015e000be308c118660400302000f82f8bd8003340038200027000f01725c4003e45b96d000f116a5a40009a000382c8b1166580ba2be000862b8ad176560bc2ac5f95500042800744000c85394d000d014a524000e4519442a0a1800598a027e0007f0007613a4e4002d44d934278991524c40030e000a0258958006ac0035049925000a01224809423e001e9001038008008c22c46915000fd8007d88821c4490d0008a10a4240026041905000d9102404002a20004f000168000e87c1ee0010f0007e0f23c40001e0000c1d8750ee3a40000e000021c871800048701bc398dd001050da3640003600209001150d23406a19c358cd000180ca3207a18c3e8c41f8610fe304001842f8bc2385d8004f4000d600068168590b62c4002b82b8ad000a58001f40036e00051000200a22840041e0001d0000b09a2604e12e00024128498000b84811c2788c148450a62205410e0016c108410aa2005c0fc4b87d0009c8002303c0ee00099000cd0721c03a0de000d10006506a1a4002f4198640d8318001bc001b20006d000da05a1602e0ac17855000aa05214400286001a70008804a1240033c118440982104e1003007e000ab0005103a0e4001760019d000e98007201805c0c82d0003a8006e4001e0098240501102a0801a03c0d81d000b18005580c02e000830009f012044002bc0380c0280501a0201e00c1e80431801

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
    (ClosedState (140 - 8) 279 (0x50000902000200000000000000000000000000, 0x800800925da08000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900020200000000000000000000000000, 0x800924fa08000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900100200000000000000000000000000, 0x802924fa28000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900080200000000000000000000000000, 0x20800b24fb28000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000910000200000000000000000000000000, 0x800924fbac010000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000200000000000000000000000000, 0x800924fba8010000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000200000000000000000000000000, 0x800924fa08000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900020008000000000000000000000000, 0x800808029249208200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900100008000000000000000000000000, 0x208029249228200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900400008000000000000000000000000, 0x208009249328200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000902000008000000000000000000000000, 0x8009249f28200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000904000008000000000000000000000000, 0x800924bf28200020000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x800924ff28200020000000000000000000000)) := by
  have chunk_0 : ClosedState (140 - 8) 279 (0x50000902000200000000000000000000000000, 0x800800925da08000000000000000000000000000) :=
    (br 154
    (br 127
    (pk 8 27 0xf18884cddc942bb63c4d7e7496d463860b8640c53d089ea2a1d4e3b874c60f1985f72a7511e67ff74ea3728a102bceeea2a77174f1e76f3d8872d26537b94a385ef7295767a0c62939e5c5f9e67bda39113d1ec3a59fd125dcb2a20ebf51387ec919bb58fc8e9f995b5314981d5da884fc1d46dadcb5ddc89dccc323bc85e42464fc71c95c403cfd1a8a39e4fa52aedfc7f085cdd5b6af6312ff7e3f42a5aa39dcf21f93be04a14c6420923965fa757d1782a976191b89d5f442a725bed77b9486fa319b0d26fae60a98e3621df8bf8f)
    (br 109
    (pk 3 3 0x39dc5fa3)
    (br 162
    (pk 8 25 0x61b5c3b1b2c55dcbb7627c8be181cf2238744f99c598961c7847867b1add1b8558614971dfb9b285be236bbdb857876246336ae71bb5dbe0313f27aee2b97b908cadf76b123b8f26c2aee5c839e65c2b5d99dbaddc935dbe8b33b7642bd576924fe9877d93d046667fda65c96f3d772acf81c977391b75ee7bf9855e43333e071e8278b7b9187453ef43c08e6413c3c93b88ef2390ccc64de9f08e4d760e74cec4ffb845f4f3497df1e4f5f44ded71b828698c7a3b495eb7cfa0ffd)
    (br 95
    (pk 5 13 0xee18dddb386a719e99d4a60baf49f6fdfa47)
    (br 167
    (pk 9 26 0x11c1aaedc5f2dd87c4f9263aee074fc538b13e963cba8eec48baf00ee2661e5923cd91f54cd50f31f14e2265451645d94a44ba38f294c64450517e53d4d72af4f9d411e49907af5160bb3dfccf459aa1a2155f89fe1ebb33d22efcaec328b3aa368f31a6cc7524f6df9fd1e0f7728944673e8de6ef49f4ee7b45fbc9fa8ae4666aa2dba7f070e5d227825c4abf355f24256e4b2bbcf17e7b7bc0ec4a836e4a63a7c634b94a391750e0cde82b113c32196f414fbc477d918809a7d438ee7eb289f330cc79670c2d53edf3fa7e5957924964f9d4e97703bde198d3d9369a78bf6fd8629f9e548b621d09f31212a3918c1399f19e7fd7a32bb689332a7caa7e8e239b4445d90a8389f0a749c9919e29e9f2a09c721d1da8707b7ff43df2e66669d589e6357a7d654d3c139083cf7e19ef8b0cebb1d9674c955a6622d4ca3790bf432630cc459a0de153317e4b8c64b310ae18bf8f0cb4c69b0d2e752b248bb3e077e8781e7627ca7a4c79ae4a614d1cc662fd4fdbe7557de99fbfe7)
    (pk 7 19 0x1da2f4f3e126d4c4d927d897f61e98c527f48f530acd3c92760c6c43c22f1eaf17fce27cc850ce7924c6bb00d1e5c030701c1e47bd0ec9257a48cbdc9b7c9505c365c0fbd23b9ccdbf))))))
    (br 109
    (br 104
    (pk 7 24 0x1c47bc33b4de7433179a1865f7d3f20c9639e966c1bce9d88fdc199276399d234d2cd08c1d53ceb7fe6c5cc4936f6d4f9b1731055bc732ef7cf99a5f88d08be6d3df7e7b86f30cdf467b17e9a485d239190566a51a8863d)
    (br 83
    (pk 6 21 0xcb1557fb6e58cdda4d91cc31c8687c5ef91b99421fcc798be4fef8f79df610cd5eecf3d92abdbf)
    (pk 9 27 0x18e1a0e4653dd20fcfccf960eb3e49f9bdc1f3918796847bcefb1e6af3f429fd298f4ca9fa8853fa46638da04c0f32ccf349371eb7927b406be0ca494afbec5e3914fa476a2d7773f4ceb91ea882e7519ba53f2221e328135bdf323f7124cd9f5ca7e3d239e623af7f8be2fe58cd5e03624345f37238be1aa59e23d1a5cce7fbd8bfca616193f08ddca6e7076bf21c0783a8b34683e6e9be3c033cc469fa39848cbe1b26af33241f08c479667198ddca026a4467244efb30e7f1eaf11f491d9b32ab06804d9131749aad71b8f91dcacf0d3274f390750884888194c7988d1dda3307f2c73ef3a232e47f9194f3383ab95bd4f1e3dfb3e93eaf4a19a075cc79efcb2132f991ef87246f9b7e2cc744bf66ab3c34074b9aa525f11e186a49564bfb8ee3d723d11cfbf725490f9eee1d86c5dc572a4279db7d9e7b12a33b894255effdf8c3669db6e472f9f3bedbecf0cea61b827afe183e65da0fb0fcff4666582bb9bf091c9bbbed71dbfc053ea89ef7522c75ffb227574f1e80df23705b7dae4f9486bd9f38b30d7233054fd9f1eb3cea771c9ec9f45a557ba48614c659b886afc3309fbb76035bc92ee21df19bfd9e8b35)))
    (br 104
    (br 194
    (pk 7 22 0x189933e11cfd1e1e9bbb87b65297cbf70c531ef5c0dee159999c467b0cfb8c6330bb610cf560d6193c0b375112284f1603a17538ac37cb88ca53492d76559b1d8fe8de118f0d2e8f6f8bf1a94b2c72618d7c9ae5e18c7f8bf73dd192ef64de99832365f66defbf)
    (br 164
    (pk 7 24 0x19f0cc7cc63d49948a606532e56d51b45e4a55b3cf62fc0319990c785260f3db86dda330f492e3b193d3e60794c069731ffe0c79f668f5279b0e47961cb8f429652fa133d91658063dffcd752932b3a0260cc6a2c7b86cb307a627709c5abbf13b84f78167476f99b5c276d1a3c9aabb971579a4bdabf2caadc0555f499a6977563951576b57e5f678a95c9)
    (br 174
    (pk 8 22 0xa40b3b0252bf4788b7f29cc964add245c6a69a912a147d51998e2fd87e2d71d0247dd2ffd2e8f0246e1c31dcbc318329795965da1f756dfd70ef17f2150a9e411cf379194a4a67f318c719e3a05a8702ef2c39f8664cab9d0ec2b7d19ecc1802e773fb1d185d8dc61fbcac347a11bc9d88e8701987373bbf0bf06f22e9c05a9e9733f2a869647f0e92abca30c95b08cff153cb215d3868a98ccfc6f30e4530d9ccdfc8a5868b3d3d867a67484c1abbcf)
    (br 102
    (pk 9 25 0x8f03de5be2a0b713128a3c372e5c9705b878b3d828379867a4230c284e4ba9089cfb8b7d910f82414ab019f1ccfa917e290b1486f21117867a612f2f9ecc1827e1efcecc3046099259455a747913a3794f26c6f9aef324b29f9379a1d8ace4c7298ec71c8e29e3947e7c9b311495a33371f8dbc40967289f59a23b3e49463683cc4a31659a7954c329d473ecfc23faea41466cf0194c78e128b645823714e4a378ec1e675f06f1e53f3db08b297f9b3e7a67ca7339365f71c307c62462f36e8ba79712a84a5cf8ec10797ce38377c973306f1e951fc45512ed2ecd0dcff10269c6213945c57c53d9c0a11af98e370d6ab08e47667037e7e3ccd3c8f39f33b0e5530d2e29e3f15913b041bc76137e3bc73e53e7e5130e7e7a0c437d388fa7618ac23a4de7c95f8199f3d24399953189b1185ccdc7e6686f1c8684748911f4b7c31c32a3b49077c46338a391986c45304dda4d83c89cfbb86d2fb080c1bc972a4684c199)
    (pk 8 25 0xce3ca780d1bcee45c9b316192c2f235126ca6c8a4cfc4be24bb38638b0c51b0b2c973191263a9d45be0481e7cab364218667a62a7bcc71ab2c338f6f8279702b1249785edf4de0bffca409cd9163532ff4fe3cd452e52ed3d3718308ca9fdda63aec09f96aec8472546a7b4582826e4cb8472a8f45c96673c73bb3eed7ca871e98332cd9863d33e9847f24ce8b1a8bc65daf95bc0fa432cddaec32e352ac9746cd85509fcc183aed7cade1bc61478690e980ea55336198b3cbe7b059776a898306f7cb5c63233b01219f4e5cf642aec2d5fcc6322fd45da6f9a33f87bf)))))
    (br 155
    (pk 7 26 0x4267a303ce8f4435ef998b173de5d9b4aacd6ed2290b8703928d3da7eed26c123daedfa3fdfa2b4fdcef78248cc614cde2c4eb3cf697f73b0dba3dce67f89562193b5e1e7bdca2f6a3fe89dc4f)
    (br 133
    (pk 0 0 0x0)
    (br 167
    (pk 7 33 0x13fc4fa935eabc1d7e93e95844fc7b4c339d09f4a97eac7b991ff9d444efaecb086e2143357f388ea47f8595d978aee3f128d83e23bae189f420907cbf3d8330bf6bceb4dcbee0e7dd3e0ecc69d16e6272dbe3a8cc43577bb30ff414ef1603f3a0b3e909adeb29fe1ed304a365277075cab2a267bec5635244f)
    (pk 9 30 0x1d2497fbb4a4b2cf9d47625ebceacf8ef9c1d2faf4653fb4d1eb7b2c1f3dee91c9e5ae47f792ed5ec366c769362753c93f838fe07cf8c26528537f152fc2a7f29e0ea10c90ba803cfe98a73261c334a19e20dcb317f8ff5900c4b9fe54c828cd9f2cb2c76d3738bef674311ecc8ec668b9d3d126fe3fe1886ed275891eff5eb2d8b90fe803625ce2f748eb5e30e24ff3fe8f3aa2a73e8293b960cebc4873fe3b53e752e791973a84cea3fec447cee7d4c29cebf97c9614e797ff47574b2d642ca9c841d719d48a5f00dffa6097ead162b32d35941d7cdef7396674be7a6323c03239246f9951ddc7762090c9ebdcddca8b3753e3f8ff7d05c6ee5255319baab0da844304b76f93383ca8537db79ee6629051ea87459178529363fc18dfe8e4ba6d9acfb940e091d9d58aa4b19924677b5e590a92aca0c606be8892fee3b26cc5ca3d048cf4ebb)))))))
  have chunk_1 : ClosedState (140 - 8) 279 (0x50000900020200000000000000000000000000, 0x800924fa08000000000000000000000000000) :=
    (br 94
    (br 137
    (pk 6 20 0x629522abb5e80c6663a6a25298b1487435af6989e076668d1652df7cb5d686bef0d4dccdd90edc6bdcf0b40e6c5a6321)
    (br 127
    (br 153
    (pk 8 22 0x23c1477b08bf748e6eae9ba033ceb8150948646ab9dc588e41471cf27fc77905c57f764aa419143b57ccb9c1d748f3f73f8c8ed8b5dee4123ad5f86657ebb721522e71c76d4f65d4a6ec15bf178e4f20b10486d77b94928d0140d8eb7e79257bd108fae1a3b12bea871b80c31057f0bd4814ca2547149ba8feff63f949e3a3c6ee902c0d43f10a5282c2ddbb756d71b8e3b751b2380c83da01862a7dd7e747d82a0b1d7fe176cdb0c77c911bd924c987844a3446e0d8e61904dc5be488649cf818c34ab63bd863e5bcf7f682dc2883f655987ba197b31d76a51cf25083ec2428c8f03f733)
    (br 133
    (pk 6 26 0xbf5bd2b1746d9b70e32c497d9e9bc5e77909d41e329ee3ed7718f74ab1e21af45e328d35e74f7dd1293c7f523fbdec5cef075652fb74a68db5c4317b361ff9)
    (br 161
    (pk 9 31 0x3c208db796a62c550260781ebe2ff6bdc1d1e676a9255768ca8e76b88bf74f37f76cd6991cccc33f4e4a4844ff98f0b46b0b13a4574be6df89ef711f9f413d8fe654ebd01d06cff6e712f9e4fb445718121d34c6f1b029996a2d40e855eb748b9e63efb711e67a59e1cd95de034ff1e32878145edf74b1d2ac651b67b5d8661db50743bd7c7c5d3717fdddbba20fc91e332fc879c2f0661e23d04648f9f03975edd8fc1d2da9d9abd1a2097e47bbc5bf261ad48787111e22782fb78d3a83cdf239b69d41e7fdfc5b715f16bdcf305fc51548474dbeca2d6dcdfbeab13ce8b78ca45f883cccf9d9e0eb95be5f1fce380f3b5d1fe74e3d3d85edc4f0d387168fa7586d32fc5a5e4731d34f012ac1652e56fb76dd3946f6e3bdb89e0cdde0732198d0cfcc7fc272aec7865c4a5bb13dce1cbbdcacf69907d20d712cacf279d248bc73e07a0df32e97c0de8b8374d045a3273906ef22e1acf8669c8dae8348373bf9cfa72aa3)
    (pk 9 33 0x46142a81be4e4533309fca2d47768488838fd28edae01ceadda693c9175bca66243f2f9fc4f63fc34610c0ed3239fd8b83f9a02831065f1ebb767bab6d42d7f243acb1e278943ae51e734792f6b99e2d45d188c08feeaa7590cd3ab045d9aafe1f5e97e8846b3be230f906e5011d99e4f0cfbb6a394252237bc0ebd074c4830ced48f6ababdf889c7ba3f19e194b3e65a6e35bc1d37e33c274ce9fafe2fc7fe56d63d7a2f6b8656f3e968dd9ed70191cf7fda562e0b12e688f5f7489ecf718be14f672a96b9692ae88fdd3b05fad6d5348916ed9e613362e0b1773518a4fe09c640eacb7e7b99896ca3b232d4211c7b3e89cbbe0171ee96efd833792742dfc4799f69c3e2ed71e77619d0e8893a4e85df09d7995fe7bb68dd7f610bc2dee332dbb544a646bd5f00a3769afb7e57ed73d9db7dc53ccaa24e9e6b789e064ef18f20be57ee329bf7ed291ee2a24ae95bcfe517947121c2b3ef72d3daca4a6fc2d7450e3329b0fd86f744565b79114172f7874aa6f85579a61e2d85fa6be23e93edbf3a3f887edee064e9ffef8bc1416dfb0abd284dfbe8c977625235d1db1fc605ffdbb5453afedd81335bea713dceb3ca8234ef))))
    (br 167
    (br 107
    (pk 7 29 0xef13f61459d9c83ca6555bcef2f906e209c77ad2551ae93d9c435177ac4f86c5d22b342fd167567c1e6ddf25f4ea3dce106b29edc68bbd72a8747a7ef94eb3fc50402d05768908be5a63174b76a7bc0abb)
    (pk 9 28 0x643eddb3ed913c83c4f92083e49c569910c1978bbd8fd5c77b92a2ecd1226a8a5755d82720c1d1876529124edbb0f94c85845f813e1abb3b73e6623caa0587468c2928277d106917df8a28d825841e4a1e6625b5b3c51707265f60f355bb3db0b1242794933064ccf64a42412d0a0eb9d5d98c2f84f67d8827b190e09c47790751718d39bbca41868ff22abb8b1d23cc6a2dbf22a9b7073883cc669bc6348ae9e9fc924bc7256ecece739cf312bb5245f80f17c93c17be7890478e97bcc3916b0a2e0738f4f729e4ba1933255a925bb353e5845bda78e014bb20166724335a49779c7646866779bc720b94be35592d4265d7c8cb7621b5d848495bf208c659576e746cbe62e54878f5e83bc4c2aab8e5920d5ec23be9cd548a2d8f5760207014cd74823c74a178c7bb00e68663490eb78ca9a52aaf8f8ba8897d5eea20a3ce2340e356ff7c27ec4720ea2edf1041f45cedaf78e02aec77efcea19eca3cba070ba3e78ed95f1e3bb7944731c5f18191ab5ee8b0bcc16e1cf71a9216e63b95bb050e7e55ed73ebec3ceed1cc2ddaf8b54e19c57a9f98c17ea2b77c5ef6ec8abf419d))
    (br 155
    (pk 6 20 0x2eb645f4106a39288b98cc37ab291fcee53bca544fefb25728c68d867e784c5c3bff6fa8a2d9e091db6482bd9d71)
    (br 107
    (pk 8 30 0x147de4a8b86abb71af43ccb7ee8368dbdb2c7edf57906e72f13f7fe2663746bdf9a0c5dfccd05c55d8bc083c618b17917f930c45d9f6199b9d5dc79ded73edeedf1ca2c8b80a5502d862f57694417791214a44712a2e8438c78d619f28bf29c18f8a25aa0908e4835eb098081a8279abc2f0d72f1b7c513faac4a557666df445f2141e6a22f08dd104bf336fabb1ac4908e4c330d390b8abb020f7b36445cf9c37f5f33e1d388fe6c99f0e4191dcae71f54e9f84bdf6e1ac79b212198d39776483cf0c07a4a253b0d04f6611ae97feaf67c841e6185074c6713fe71af46f1e7651ecd5e912e918e740a2fdf2054e8f3296bad1a9b20583)
    (pk 8 25 0xc68b9f965687df20e97cea1a10f94840e03c79f26a10c0817fb4868203b274a3c6b2445b118cb52466cfc35e745c344bca62409dabe5e98fd2435ce41a080894d51c41f9186c56444c782de9c3249a97c841c0c3512820a5e9c30d27a3cb7874855d883cd39c825f76ba6488f410d6180ec9861062d17318b5d262aec631f2496dd3db25b7a663640af5cacf6e81c346a4bbfc784a59f3f80ebec1a42f773ba4f68b25071f7de2f7c8bf0a4798af47f63f0ca4a9151bd171e2d371fc8ed5148fb8d189f6cd7f1e79d7a8b920e3f872920e841a7f52dfc267f64af3190405986654881709866871073cb27f337cb5dcadf292380f1395839d))))))
    (br 130
    (br 124
    (pk 9 35 0x19f30e19170fb3445cc618551bc409c1cb2417b1916a6e8b13d86318d543926958b9864337d37ba3a6382c1b93e2198f3792227cf313ef1c463199c6ff604bdb6115180bedde605bc8f85fa48dc162443e14c18fe4a31987cab636648d463dd8834478e76a7cb7ba27cdd77b7c05164202f0a0b95447f3501d2ad644c318c85244adb40f8cfb0c69f9a4768ef8c04f62d070508fdab78293e5f2131c323f30604d34874493f863463cc04b67d838d497c63f8b723f706f96456567cbe1e18ce722e612d87f0c2fc912de632137f7799859d2543b2218f8339f76a23283c8f25b89688b83c8f1a888098c91a88e6300d23b6f1db11026a25b3c7622bf8fe78e888d482463188eb7438c30ded078d4974e1be47c4831950e368edc6a4c3e74e1834c62446a1db8bfa9d3fc625b0d9f011871e077396516428c6a1d38cc261412d83a925fb76e276d1d905f8089e3f548216a295fbbcc09b760f2adee371c7da5e6e74d247e2137f62e078517b91231b98dc1bce58a284df22dd0e47e9a447a3b22706ce4a60d16a216e0305d9d3)
    (br 104
    (pk 9 27 0x20adecda21d87cf2397bce9de5f107a485841e4a34d3369c43a31bb4239d14f8c233f912ed9f96c53707c40aa713b3b5560f5f16c8f3e04b8cbe1d11dc6490d3c90ce9fc1e2da58111ac9d2cfdbf0c2c80bcef167cef4d241883ed233b483e0d6fc31a9fdbe6dd44a77a1064969def7459da0271bb6de1492a60f24c70e125902208d1d87c1bd8aaa27f67c597b482cf87cdbb88d56f29a89fef588af728e9e599a3e784b5ee7f25bd3186b9e3b4edcb67dc6b7de9db3f66928cfc41eda816b21b74c04418b18d18d37923bb59e3231af5c6c279d39eec1846018b217116c5e116e5b8b220a827c713f463e3be31186f38c10e3091b77c721c921d2f9dae95b18fd07359f29c33a0a396c6d4d2257f2fe98db5a77a127762fc94c83a79014fda76534e3c46b28b8618dba0f69db17c60e8be631da8b8837b3e7f11c6d20cbe674d3a660c1f5e2de5bf31ab3cb2afb4dab)
    (br 160
    (pk 5 16 0x1a79a690d73a3c1dc24197d84c0ef7499ab6582abb)
    (br 116
    (pk 8 25 0x2d8b676f49e545efc48fc0ed0586a2f7e263996ef678b784d5bfb88d6788e8b908282e8b6135663912237787d7ce2960ed6c3a2d9de22ea79282e539a445d44824a0406f5bf8ba5b51933bdcbe36b3e096107463210173c780461bf92d1cd5d7827a3ccf25065e9c6b642af3560e096d583d7633d86cb7065f010d511b43b4591b8adfa60a827788f11579e4b65325d38ef1db5ba6ebfa098e937cb95ee792980c3e8b81c14d5abcf3)
    (pk 9 33 0x2379f50ef909fb34cbfc66ad05ba5a635be2f5eada875941bd1bc12e91929ebd1b82e5fe2fe67e2c7ff3c5b16dfc1c71318740f3fcfe3e1fe3415da717f3dc142ebd1ff9cffba5a62f7c9ab6145a523c0e845f186356c0804cb59113c3ee5497fb1fb3ee2c552228fe410a23838fe1bc76e1fbdc34b221c8c6151642039ff5f9d16c20e1e1716087d9f493390a2f4c1d0beb64717b95a6e96fa2c87a79abaf33e37d058aa6ac153b5e070740586591063d7a8c10677895ee20e962f8c31ffbf3a82094590808ffc781cd59e57a464b1fc3d4c20b345b0358586b6feff29ba7d799c3e0e909f66325be4051780cea6f7c94d96d35f30c3d7a0d460583f1abb275830e347413060f4191738d246323f25d9fee9ef76992cc19ab07d3808a30c1cf2c890418e75fe6afdd9a675e92dc3ba4c183a8f69906e322ea73cc3fe9bb4b6ef)))))
    (br 110
    (pk 8 29 0xe512c1ca78d51b3f86a7f0839e53c1bc447ca3fafba4c41e6120e65a10757423bbe4a237a61ce8fe173a53a779296b882e419063c03a9c051efca731812524defb211da9c05f36f93f462f297f2f9dee7230703f890441ed339f57a05c2782636b83a707cb4f311dd2ed5e9f43b2423b9cb28f945f0391fb9ca078ba0f7f74af86576b3ee729af48c1c5da70ca7991e1d1a191d46efc7f1257f15472df7b8feef0261e6652d73c0f2ea5168be1a82f7729a82e91dba936714f0f63f23e36be3cdda4a630fe8205d7e75fe1772ebb11b0cc41bc764f71fdde2135749ee05ba4b6cabb45b066ac89)
    (br 102
    (pk 9 29 0xf71698794a423c7ba47d80f0a3ca6097f3a79cdf9b6a912c797f6fc957ae7ed30c2f0f756dfbefe63f8765f93ddf739e2c1c4f19d0423e7cc620e9814af195b6ff8805ab07db4dfc3d1e3283a88ba5dbee8c3ff4e59845936d22247715b16f2c5a5f89f1e7b06419055f7d83ab6c27ee791223ffd59961204a38b68543b128d98c03e1908c6fe2231e07b3b3d7a00fe60d3dcc6bec26597cf13b41323db683432b2c7a8b3dd3d3ce3f60d473ecf306a527ed313fe24738bca9ec7e44ee91ef34e344a6c2755e9c565fd0447878f305c1d669fddae91940e525f4618c1a208a7e64a17c2819ee098333f4731ad88e1e0193f27f849f9cb3c3ca38d711e56ad94cbeff5eff1285b197c85af930487c059ef7a8b0909d4befe5925410683bfc8f2fe592cd5a2c8c1d31f7c5ac1b6489)
    (br 137
    (pk 4 8 0xfe4a0f1bd760e319083a7d)
    (br 67
    (pk 0 0 0x0)
    (br 87
    (pk 7 26 0x2fc2b3eb2b7ef7234593e8211a0d3e279d59f444c79ca796464f386769654f82cc7ebe7130e2f2cff31a71868d29867f98d74c33fdbed3719dff2fe927189f459065aa7055957453d92cae75f1747fe771b8cd22384e11eca49fe31e2614fb9c2e3be8a2e448c35d45838bad971ad846075d225b2cfaec53e507983)
    (br 90
    (br 133
    (pk 3 4 0x10be5caff05)
    (br 127
    (pk 9 25 0x21c3298bdc784bee718c120261e0bd1c637381862b56a1f67c0373854102a9045c0d6f7e0788eb6c55935eb7b2c20a3c7a3665fd94f619451703b74e3f221dbc0f8f2dea5bf18c1ee481b2c37906792491c46531ec110568939683715108f24c624dbc9e5bc7ccb0438dda76fdd57ccb6229edf94b3ecd2520c5fb7f3a3df2a1c6d0788fcec2601e5c906b87de4a09f8524970c021c6b85968f6086b3dcecf8ed1987e3e01b7df2417bc94edc3521893f95224a3b348d8ddf80635253182632e480b1750e21bde61461f516fd9ee72518d6a071f9d864b3ea23532d687c94b649f9233e8f7e142620bd852d711a8f336e62414711f340785d175a7b7e71cf250560b9c3b47b9c164adf88e5a7b62e8f73b7e820a835116a318cf3c6ba0511e9545b96df87d43ae9273791b9c24415965abe3e98e49c73dde298b6e341e5)
    (pk 8 32 0xd34105c960948a2fddaa385be46007a787b20f38f8924b65af90135465113ce146cb282a20a79e5051d3e23bbc461e4b7116c5b3bebce0f651b1b51ef93643c9f96d1e06a3a63bdc60f3091d1bdbf5be738d951704f8910fa2f0b745edf88325ce8b9b26e2d5b22cf292144ff1013d9df9e698051c684991d9e9bc370a3df682462091c1e32df919069794e9716caf836bbda67907e5841d36ca22f720c1e0bdbc7c72c8cb8a3d5e5b7d24d7627ce213d1622dba8e8239011918c5a4744b24b2d89fe28b9c48c6f18064fa555f28d9422ecb253cbe41bd058abb67d741041f5ecf8260a7d08bc586ec9d56f6588bf122fe46118d1683469c30ae809082f24f23517e1dbbdc45a8df223a5050f9cbbf07)))
    (pk 8 26 0xff3bc8e328681c8dca35258ce795118c037fb3c3584798d495c489e739ebb10603f4abb2240871ba43983711ff1fc620d3864634452d9068b71539b7010d0fb3e0a820de88b9c5b353bcfa0834fd35d8bf25d78ef1a80dbe5f1c7057b95676d7be4963075da3c8fd3485c3ea3dfe60d5da9c6ab7b2c630f0edc3066481f7cf4a3798735897c1bc968b88d2788c55e08717c84e9c923489e33065b5959fd953)))))))))
  have chunk_2 : ClosedState (140 - 8) 279 (0x50000900100200000000000000000000000000, 0x802924fa28000000000000000000000000000) :=
    (br 153
    (br 124
    (br 130
    (pk 7 25 0x11968ed1bc7968f7383acd9890d974599657751b10c32df65dde923cc93229092e1acb62f843dc69098edc348f313cf6cf0fbb457bac5c4321dd8fa26dc6354ad17ba5586717679c6ef4946dce2190d11ee9747f6069ff12321a4ffa2d1b10c840c7da34fd162b1faa559ec76ef7118ab0dee7b45b36c3f3bdfc8435914a718f32535)
    (br 110
    (pk 8 33 0x2742d46f8a3b1710cce6235215764a715277879baa224b50e41b3c8c623cd3afe02edd3f2c8cca1a413ba3fe96672d936ec8d90d88a8f62e65ba9bba662af0626c7c2b35136b7999dc186961b76c453cccb52b9251973afea1c0af4cffa6f0d3cddf4e32d485c95586445290d13f4dd14d2be08da945c987c9443479069cfeed4de63fe593ad7576354799c96cb62e4a21905da752451134d7d7265cde35537a4a3c236a8ce99d479042dbc4beb91a20f4d479c24511047453f3173a3c35bb613cc1308c133f94a3c4336d194a1e6ce421c171df721e73791f92e46c349377afba619de72e67cb2229ae1ae733b3d1e91586f996d08d1d87ee1f259d12e8fd23bc2ddbb6799d84ca51b62e21b5d2647d3af95)
    (pk 9 28 0x12e5bcc2b8b46cf2d42a3e4b8194506459d92af18fa3447ce23ed0a51e183b5eee815447e15d12a38f7547b447eef3e97a04ede13d2e2b29edab09c6345c71c94e19d5f3e5876973508e8b0d2d4a8d6450651984ddfb2790a3d44061a11e2406dd0d8b4a2f518a86a8f106845d39de5c585f88e38a9ec0efda451177b9a927bcbb7e24fdd19f6851b1976f31f11a56ecac4de8c06dda490985073c8b376461f25644170d3eeb69f3234bb0acadfa4908131cbec35ef86168d61a36cf7d8b734c539f6767df13e62ae77491be20b96dc77a8e46c3a018d24a1f2b068c9072ccb21610b746f788d9edce0e81e1eb8db6870ca8d9fc0b952da73e1b0a7e04e2224f09888f0fd1e8b71698e596e733e888d61a908f8434b22d3619f5ae1f7bd976e735cade41a4692520dcbed9d)))
    (br 99
    (pk 7 21 0x9b19b8a3a70d658ca9a4fa71dbc8333a3dcefd3f8cbec8ce34deef70e56cf47b887792a9dbce97d2694abfa491295949fc35baf70a12a347971cf725c69ded73ee58ef0cd2eecfd672a0abf9de6359a3d5e904ceb793641e99dc33ed)
    (pk 9 27 0xa7972d2b02dc85865cb428d48bade336bcafe9e333e45d4467ff26ceecb1fd43986afd3748fe34d3e705ced73a9bf40b3a8208620a515bdf0998f4c492b3daee7276bd194e28e59451678e2f074f27f4771105dce3a68b94f32c68adfa69d79d42d70ec4ee74bb4c13e690676f47188c47cb05333173a09d55e2b1ff4d7cc245e3c83150158cebb2dbb2af7904975a1543f25d9c33cf20c33d596d1c4bda0ad6a97515a7b873b13485a56de05c54f36ecb68e9bcab1dd1f854532d85d3f2fb8dc6f4462a1d17df4bd79094ee8e66d303a3b2b192096d4a5f62e21bdca4061f23f6585b967fc565b569f2e888b696cf36f48afe8b92e150fe58d1299f45650d71444f22de8ba5d96c367b8869d5c77a1f075a6075fdbb12b897ca68db1705c35162180c3ea2674e515e8525c46067dc08a0de5b4acbb55ae4a0551bde5c3fa2f96cd7e8cce4074b6a2465a8ba120c7a65d3b1215e320bb5ce3b8f39c8ca61e7c75eef)))
    (br 161
    (br 124
    (br 102
    (pk 9 28 0x19a2591f8b8fd9f51eca7b026394de67e9068697dfbc1a054396f1581350e3e12ede74e6f699a7ed3aca672d8f8f467e5be22538ac3a53adf9e196685604a3a70503aa44b026ff87cb7f6a22719fa873cc4716d3b2d1e7fd85fac12db9cce171c72c50f1ee9074cded3ea5d19ff32d6ccba73a5be56cb2b53bedef6083ae73e808bf31d85da092de35c67fd2c4706e3f53a7e8b3ea3f0729c7b11cb88ffda73df4dbf2d96a55011a010e8bf23f0b6e25a9d88c723420d748974ed3232101119363e4442ada1f726f70d271e1474fc3e5580b941423a581c078f2ad4a22f2238db523bc51bd650da5bf114f3609888ea7988bf57e08f88bd3f3068b729f0871048e71c7c75b4a763879b341ded62a92e028b617691ba5e47b889c6e707423ac7e62c33f11dff50efe0391c8d9ef7a7f8603b2e65a5a379f404171ff8b0433ce6700c79d28432b13a586e28b51f781718b0cf8e53d1e42fd075451d82e7071c5448aac347074b417313f85ba3c2ba7b795)
    (pk 9 33 0xa85258cac29bc3a838098a5c107348ace3ee94a876b8ec26ede616ea21a3699cc5ae77f3e58d35f47e36d9330c551c4751e205a77cb7c4b0a913bab35c4f32e5c7b43b1bbda3451df71458240604e581d7b118b71edde3d8de328af96d388bf418048be78157386f95386d03e069df20147874025387688345c810fd39190a1f8370809027257683037a9f3ce9c3037968b65548a2371328bb7e55fc6f8df47c68b714bbf9114651220a05523f11fe5f31ffdce37ebe6e77b8edc59aed195d49b03b4cd47fdce63adf155a9697c8fd08904fe46152fdf4488b5778a2feab2dafb46dee35477c88cf376d61339c825b74a4566a5c282e31554e65beb4c1720f7d72a1c06e54d20b6f2e48f977d8d4967f7ca36034d8040fda44534cca11d37bbcf2cbeb944434b154098f35bdbb46df63e8348e9158e9042fdfe6f13d2bf0bf46970fc730fcf31f56fdd96f8889bd968e3480e3fa34990c6f7c1f77834819c5866390650f442937b768dbec065aa6c7dcdfcbc6662ac6a638f30f346477bb5df252ed79))
    (br 160
    (pk 6 24 0x33b9abc6d7726c1d6130523f7f55be3cd2601c48a899d5db9be71d37dd20a2a66bd0afe985fdee5b13cf72b11f9caf15d3)
    (br 154
    (br 167
    (pk 9 27 0x2d5cc4711ca76f2a15aecb7ba9721d1cf8c1553f927e0e3b9e5f68aeca85c15d771769723f7a39d38342a6da6ff1b98e604e7155bd4ce7152382629f153c78396ff1b981c6434b4120aa75ea22970fbbcd1e559a798540eef37d6ec4771d78bd27fc60ea7195873e57aed4d2f25396d5bd5d97c3e8f76b0d2e61c97bd7f1441dbb7127ff27676b0d5e4251473c9c6fe35d4dc4ee540873e88e29953cf798b5209b43cc559c2fd870a7c7f2dab769745c97158684882ab8e5a81302aade7de31f7b57aaf6ec3b9f6de3cdda7f1d8837d8bec76ed2fc6af2f111e3669e46d3bb9c8f328135ea69e3e0a9f4bc8f0acd769b6cd233b763b5e9fc345622f2f9638e3c7985ccc392bb32c1ce6194f323e225769647bb91e8e54aeef49a5871d9fff42a17b2ccc04338f66b0c33afd3)
    (pk 8 26 0x9738ca6c373710d3c9348479a556e2a705cb6935e97a54b6022ac68daed33ba54d11b78154ea07e5c1f157322eee258af18ed1f4990d760acb60bef5eb8c349111f760ac7ff40f81ca80bee585a957ee9856fd299e6208f747178a9688ecb45e5c5f22e2a04e214332dde91b5e96cbf28c8a22fda2dfc847e5f2d45cba45513ed785ccaaf92a42cd1d9048376d76fe5e855ef18e5b53bf8244f3397a062385d5d87c372c82af0ab98ccde1d207f78378c7dd9d3a67b7db5c971f196fcab349603e2497930ccec734132c1f15971e6dd8d8f))
    (br 159
    (pk 8 27 0x34be7d47ee828bf513d9f59b4b9de5bec063370ef796c0439e5919dbb4faa2aeceed7e77d96d0d3c80be63e74bf8dacf5785f1e68b13df28e612385c0677312eecf728280c34b5dcdfd57492def3fda7969e1a67259ff2c02ee68d1625e58b6e2fe23dc88e794fdc479be7a42fd9cbeaf3a9d88e044711da7d762892d2ecf7157a33f8fe6603f307617b7dc5f2cf57828cddcf27f0d46f1c89e305e8b96ef4af9d33c331aa2f972b5c1b9603458296ccb1f32c08898f0cb0ba99f5fa55b9d388b9cfdc022a8a2c8cec0ce9d1c6abb4ebf489d3)
    (pk 9 30 0x6e8397aee97678ad85438ee83157edb8540abc77e2a726c6b9689f8f8962a55fbe63b70af0fd39615c2b912f348b558930b9ec30d97332f4738bb9f53499e830d6e85ffca898e88be7a7e649674a690a677972589eaecca5514dcad705122f9e3a5453c9671c32ab3a466a725cc92c3bb388e45e5c67954a8669b25f9f2c5bd1c489f783269658f37cff42a4b295a795647c3144b54ec3e333956768c25514fb4841757b09f586f9e723511e664c23329909dac7425861a23a3cc757df6df32fe664e297c60e08cbd964b0572a696ef1abb512acbe3e42ffeaa3052ac960c98e8f2dddfaf1ce374b8a9c477d1dd36c13a8effa558281c3a1d597ecb7b72adc4ceaed1b870f8698702e65ea5c0e444c76ec5f8ec72675176936f991701cb14ccfdc748a7812e55f2e022a37c9573ade3b768578dfc7316af4f9bdc1d4f963cc32967d6680a3d6c2bbe245c4f45be5451e5f538abf92ef2462dfdd330c90e2b079d)))))
    (br 173
    (br 155
    (pk 8 23 0x39928ac71c798e6616184abb03a8b76422fca8c4e18f4bb871ccd5712da8202558ec34ef236b787c2aaec5621734a2516e0ec7daaf9729c64ac4e5a8f3159780b74aa9c0ec315ba796fb91e61cddf26af129dd177297a737cff4c8b508ba9c7bc9c60fbbfb4614bbe3bc8defb742dd045cbba6c129957654c4e82fe3fe7f9317998ee2c7404d1cf30397d34809f691143cededa809bc8799e5367d72b8d7419f322a6707482558e3bba9ceae62b24dde79dda303b53bb51b0c8202a1ca4344a1a19e2932b0af76ba679d)
    (br 159
    (pk 9 33 0x3495851ced1a936e23d0d5c94e225a0ef6c7b3c0df6f18cd24fd36196f0aa3d25c7747d2a723d4c9fe10e30fc9a83b333bdcadd83a1953fc23d19669e60efbf1e3374869de89c23df3eb74649b4d25acb0a0d54d34aff19d5ccedfd0951f4ca77f5e8176586a6ecc26a6177733bc399e610c3a0ba88297c9b0f9119bc477730f4f19cd40edc93fa746128cc3ae95eb3572ffc68f0ef19511313ea7eb91ba774e5b4068e0a1f2fe9a2e22e0268ef2051ba372c087f53a387234cb3538f957a25790d42876efc311e6123d4e1c999dedf46368d573972651a6ea512ebe14c289c19fc9a9d5cc078dc5fa7f5eb4ebb4e88c6225231de8bf188b817f05c7fa73b5cc050d53bf91a6ce2fa1182a8701619b6b2dfce63fb1c3f06a37221a8f3d307e3ba8d331a708ea877482e27b0b9d867363acbfd1fc357c0d6ec061f60a3c978ddac305d6f0126d657067fd5d8f4e3a730dd4e67d4267e937ca711fce2bd3cdce4bbe4271e598b0dbb76ce845c289434cc9b1abdc8ef2ba4eb1d010f8697cef4d2e905c144fdfc65916ec06ed222f7e10f82ba4be3cc739a4537780a9c173aa7489f8c47ca2e5cc94c58aa035d821f18f339891351c73caf6bc89)
    (pk 9 35 0x7ceba325019db5965f9084677b080ca8fd460a1902b788b8fbe54cc7624353799c530aef210bf0329cf8fd3bc6d2b96235f2697c718fcc1c84a120254cedd62a9e3b830773fc384d396549584f4738fbc653717ebe73e024263d3e3bb8956e4ec77cd079f1838dd71e59294fb4ed3b4f3087966a65972e74675713e99dfaa72fa6c460f4f35390ba7a53772ccdcc22e4a643b2fdc6420e9d434b4f25f717ede84a8df3d20afb98e037f16b2c433d98e037c827d34e814f977ade07794f89de40a2dc36f4addfdb52137297a0e26c271ffde8c88809b690ade7a61032903efd9542ec5c77798ec13bde075bcbdedcb01c79988d732560a03af79c7f463fbc897b49b9d07c6d7691af8a73f9526dda45cbee5039e5f410c65fc8e0865fb361a16e63b94145591211fcc8d72c9d2b6b937a7708270a90678e0b8091dae4da9cbe2b03b9c1381f18148c9b6117e5f6e88c86795bcfae301b2f4c7690913b0a7e0e98b34947a613cf8c5ba60f323f197d65a70388fa4e33533118fdddcb055bdf25f735d)))
    (pk 9 27 0xfa432a188570cb64fd68cbbbdd472c06933a9ee3ee59046a4b255322241cb5302a8d572dd9e3be65d7ba4c7d03253b9222277d5e11f3e6844b7df6dd971abe59ea2d5290d4551c05122470d231ea092be5baa2af2f9f7b40ef965fe77e9f50545baf9294992ae5360bc158621be406d731cb95af798664fb61b7c5e6a8fbb9748f6fa53e4a865be05267cdbe0a0bb5cd477232d42e523cb7e591e8e619954c8f7de314c94f1c1763af9b0dfa3e91e691dc91354fdf712cba5524cf40e253bbdc4881c131dc3a3bdcbb49b20853b4f257cd8eb767d3e586024aefc65ddf84a0d5d1751b3c8b894ca26c1548fcd895f44da2733d2ec76eeadf8625937c8edb93526f1fe31c77b8a99820b9ddbc6889c66d01bdd4c23e1b7dbf5c9f4068f7bb1545eb79959a0e8472f3db7df2b7b9def499be3517a3137ca07011e969e84e30a71a988c7d5ef7331bfc696fd1bffa1eae80b958623ad57929f534b7662a91c8629f38bc6654f3))))
  have chunk_3 : ClosedState (140 - 8) 279 (0x50000900080200000000000000000000000000, 0x20800b24fb28000000000000000000000000000) :=
    (br 161
    (br 104
    (br 193
    (pk 7 25 0xa65b51c3ef852ac36b9491c1d498edc6a5d012adee278dc072e7f211d9045aade30ef788ecdd8bfe316d71c2f4271417c8910a874b2fb738df437f8c1733956f9531940a663b013dd934f3edbca4529b0bc913b83ae2e64d3cfa5bf8907b516909a9c64f46058b)
    (br 109
    (pk 8 23 0x31c2e2f6e464192c1ce13cccced7c71692c136b97d34884b42d472ea61bb34ef0505b58672288fe78c30cbf6ec46033bdac6676ae98fc647e392787692ccc4145b36cbb4b92d4c5a9b11c3bc626c09f1dc453c32d8e3ae55e5f0f339dc0a6765803624073e5f6fba46e471dcbaf71f6de0384776fa362fc067789f972e63a720cca6df19c2798975a339c80b0c53244a4ee33e5be518b45a371997618795)
    (pk 9 29 0x134f4634dc398ecd91c56b28c93c414631d734ce67e5a5e97e17b2efeed2e9e48e5353cfd42aaedc72f6e4b923651c64f44e7705615cb99ccb8da60e90b3653c48e68febe0f2f48cbf17c7296208125d6e59c64631d317e5f2d1ced4a72ea0c387b2991965fa348a1c3ad3128aacf91b0d1b3219b6e624bcc4fb9de0e866be3501cb867de17e72025403152d25a4502299f2d338c9997c2dcfe185d8ce720c919de191767f122f9756915154720f332c5eecd83a419686d2fef4b61199059754e376583d2e36b4cb5044641814be2333c3da92e01e7c09962bcde2191891c55a60ea6f33b766e24e5dc2291c1d1ca0be4b70846d4dbef9b2216edd9dfc6c3359ddc38080c620ea5cce3ff1cb0d73f0187282e223de9f1c2b03a6008521208edbb3bc641e7bc830bf4161e138f2c71879593fed3334c66535f17b962fc9768445e3297c79be466036501456cb3bccef95e8b2e258b5c535f01cbb0c72158102a13e70958b)))
    (br 124
    (pk 9 22 0x1183b45e118e548c464f08ca993c9078cc2b6616681c82b90a74c65188d2a96e18467395076de73e13612d72bfc018d59bced33b48ecde21980c7c9bdb68dd9ac593783e798aa9ccf73c66169adb580e352325ccb9c825b9334ce332a1c066f874c392e0701538ec8261f760b2dee916cd339859bce324b92e4bc5e12e41c82211947c61aad855fe1e674aa5a3b50aa79171c8aa4642ed2d906be7d39ecbd20191bc31da875388ccc8d9a911f90aa6d9138ee46b7d34d6c46037f8548d4a4cef0a718ac720729ee725cec042a2ec825bcb1894f07ee9e64981be5feed61713b72c5fb791b5be70ad10ac58bf650a91e7c238af3919984f95432b4fb0edbecb47255ed06e1f05be59d972c73ec2999da82309d80a2cb50d2e216e1f0300dde198ca2f0c472d230561ee882e71060bc4e7a1c8c8586b9197f916a2cfb9cef46f2a4b806334bf102b1d2a848e188f438ac89c03351ba2f3c45a09fe6e87456e767b3e50f9611e5c799571624b8b6ed337de37f38a69211faa791db828f338a8732f9d8652fe2a55aca0e72d1c7d5f4b08c37c24b918780d910f31a52288cc32e6a4b90407bb2e68897463cd2f8c0fe5ada690573)
    (br 202
    (pk 8 28 0x1be3fc8cbe0762ab7cf2e254824b075cae9e19f473380dda4b63f0f8ca77aca23ef8976f0afba99e54fd2b90aa3f49dea1dcc2beecd3fe23413bcf8c3ea60b83a36a880bc44f35cb7ca40fed3b5e57b5e5b69837ebd051d7a245f32f9f1c4f7db0c54ef25b9c0130f51410515bed862a5783ddeb7b2c0c3fd073d1b595c5fc07b9456546fa329eed3cf1856ca3b71b855fdc47f5b69a892cccd77bb122b62e0766af5a6da89ea23735)
    (br 94
    (br 164
    (pk 6 13 0x1cc9a786f2e6717215bd859f0a4b9fea71f1ff7a613103b76e40aa453dfd163bca48b333fc561c95050ce8e99c4ff5b)
    (pk 9 28 0x975a1cc6a04c4b3cc38b82c85ba2b971de3345bff179080c722b06f711bb0992a399d80e739bc77317290b0bff13dce3bbd11d6c22c8472daad9f8ab88092fba8dee713f4c5a11385f9ba5d840f81e181556e62d23b3e671599b6a39be9485b869707df41f6dc7d42ef2a398e7c6792d59416ed0757aee39e684ba6fc377f138e98e6b62d3b7f9bed33fd042db9d8637375de9f8b62d47dee52901e2ec7fb0f88e4419fb3d657298851a67fcbb7e072a22d45cf2e39679a627a094e2a9ce9748a69ad2b055154417fa1186cdb3d2e0b290dc7cdbbdb9f5c396bfcc9ced3bd25c766a1cb3ea71a98b1f8c9febd73e17f0b5471e6e2e930ec498a9c4771e397338e568b556339d8ef2aa3781ce33f02c9e03d125571874c34bf38d74725dffbb032b8dfe77197c908cc173c476197514111dc4cbbe303ae4e39fb9ce345d3c4f0ef777a7f2892e83a6512117fb0db530e3b13c0ee2327f7d25d482db783d1b2a61c765f310a9981f42a83acbb3fdce4d3c070ca3bf1c6ea3f49b52de9e1e7c619838e7b2a09c65c337f1cdf44241d377a3))
    (br 164
    (pk 5 20 0x173f9ff67c0e792a474de3fe11ff2c825b5c8da0eadebd1a8ccafd3)
    (br 160
    (pk 5 13 0xbf5bc65abdb82bb82cc58b8df37532ad84c4f)
    (br 154
    (pk 8 24 0x1180d7a1f20acaed2de7f1ffde4db2232f9330f65a6f118f8fe038de791ba8f5e5becaed0abb57ca296ee6211cabe81f052346caaf5ce5f0acde3ccfe23af715312e25a5d89328b61808f88d2fef38cccc3908eecb515bccea72f94cffdf8e3fce392bf3b762e3bcdec7446c479842029bd16c26cb4b919576b7e0eba7b12413bbeb98b7bf97c1d1dd2cc45f31bd066fe5f6fc729f18f30b80eaca9fb0c9607517f5e8f3312fb4d5e735b)
    (pk 9 31 0xfa37e5c833385aefa35bd86026fa08ec1d6eca44623878461ea60305769c676411dbb7e389b298f84647e99a41da338e66e9e6fb8ebd44bdd2ed2f8ec82c551c76e828131941d5bdbf26c3f7278e7685c5c88f1126df5bacb4dedf8e7c73c76182e03f99beab0af3b9916e2b7b2d441efebd2bf4c415ea5833310ae7d9aa73383ae62147259fcdbb8a8aca37ca99d446d075bb29af159e57ad3371c6feb62397d6503ccd16e25a33864541e424557f832573ea2e211b13d29bdda43ce03aff4bb12fd296cd0106519d9ce4ff8d0420e5f4f225cc559ce11a5d1bd2a9f7e642a2f90531c9be37307b4c893cb6a07b916b09f4ff5ead89bf8dbaaf2ac175bc96e9ecd7c82c3e0abd2d9f516d32facacb225fc5f0169a5fecd050173482ecd5ca9e7d20b987d7305f19fd7ad33777))))))))
    (br 173
    (br 155
    (pk 7 22 0x6b39ba7b1d07b876c8f8ec0504ef2567d1e2f837a69e77b87012ad7595ca39944e6ef6f81c97c741d211de3b73e97079caa976b14d08ef21c75cc53412e8ef35ec8d6be79e3094bed629bbcba7907de9ba61f183f72c3f2578e6ba5c568de5f5353a5507482bd7cdcecf278bd1c4d877a12a975117e379052a81d7aee10b5f28e341017289e0fae9de4afe8ca591)
    (br 163
    (br 107
    (pk 7 21 0x1bb72d67d57949dcb97f23e7df23de5f98a30cc08d7ce23e91ef097785d8b4d609dd290e42f923bd0091bddba7f4aa5d5f04ab45f84ba4840cf76e87694c385df29eee52d4aa473bccfb10bb0f07c2dd917c8dd8e99d96dda4c6b3513647773e8f7af8cd8597b219ae87f78e773ec78d6472d3df8ea503ce1fe4334a391bb763cd37bbc7de541)
    (pk 9 26 0x6a3b1985b80ce7cf99f737c9b2fe3bf481cefe36ea69ee1c043542194c8fb2356e82e365f1fd7477bb864ccbde50ba88ae73ea735ede1abb8ee34f7cb99bbee8c030a719cdce077b9de9a7b87420f9a6f772fe12e80ce677a4db2dc72cb89846a4f1742f1aca82c894a3c6e8977b2b9158a68c47bb0cdcc46efc68f0c4be5fa6f03c82efce73b22533b891351de5319365888f75bb72dee59c6dda69ee1c5d0a732736b3eb64bbc68c092b1c68ddce33580ce62b47a69ee1f360fbbc6ca35beca01850ad69c6dd91cff9642dc06e52d6e82aca0b3bd048591294a05f8493667733fb0b3c097cbbd4ee7222c554ae1c14a5cd963598b3974f90bfc20623d2d94d93bcbb9779f1f2d653e532c423cb2aad1b2ef14d6b2d84fe77bd12be48d916597a1e52e73b958cfcaabd3b80895de67644a5ce8e5940f7726d4e7f366f5cebe3de778ac24b4775f91435ad645968f297bb9cfe02bbddc6b5d0708d7a5eecb0bdecf3bb9cc91ecedab3e917a40ac2e1d960f3fbe4565f1974866f5095))
    (br 107
    (pk 7 20 0x4bafec83cd939616e9747781dd96b2da3bd1c7797cdc6cb55ef33b7e4c38af8f36a9a95f723fa31dcce3fb59d84707936d520dbb05338ecef624992a8ff44299d967d7c86bf7ee8e27f2fb7676a74bb75181bcef17ec89c9b2468302bb91266179af94c2310a7f714fdcebd4de0b00633dd9c96a5)
    (pk 9 29 0x1ac140d36e60556e82cb2ee059a40defa74f0f49974059aad2980bb5d5a27bf83b4a933e80ca67f6f9e62d3204fb9732e94c730f312b94a7f2247c4deee533a5cc7f7d2ea9c89c770f1861e3390523f2cb8af4be032d2991f64ef47867e70d6773bc9e2f2fa38379989fbb1f3bd23a0a797281bd1c095a906c74fa4441bc8311c1e67e93e8e6ef2fbb95e335c9f5fc1ae4393e9c335de3173c78205bfe1ad7af1f6477ac8c410e0efe33e97cfed947bab021c7d4d18cf06b47e8d116223af3b80ef414fa592db28731abb98b94e21abbad16998eebe0f9ddf58271ac88ea68f1de5fd901697d91ab76c10f964fb6500c773b1e48fbe16e449da039bc333509f263bd4f9f2c71e58be6a043a1101828bca68f7bdbab2b9c086ca9abc8c7da72eb88cd7127b5984c24480c9e667108e83339156e5dcb9a20cd41e1472517518ee1e01850109fb21f225fcb23991394ccecd178ecc24f3bc6fadcb30d38cd8f1b956542600b1d6ec1406971929e5b646e77abc5edd67bde4b91))))
    (pk 9 25 0x4b809fe194b8868c42e72566c89d4e972d92f8c014bef33ca4069329a692d4c7212446b153ff94420fbfc5b4a6e5d24dcfee1194f3e66bc7d901ab8e350f8d6cfa9c6d373b72d11335066682f3f18e3a3c4479ca8d67faf84aff1b51129b9d96b64b2e454cfe5887e037c851ad6d9a62aec92c373b70066fbf7738c8d74b911c9b1e6424be30c97c979a1b957382d78cf8f3c21cce53d9aae396d6f29972d635e3a8f17caabdf70ce75ca6ce97d07ade16f4b118a50d4956c41f38c46a89c46f8ec30d49734cd2fc5b44b79f4b74e444b63e8f91d459a2d031988de394e5a6a7988c4f0f8d4f1e4c2d518799ab34087213510de17edd7ca4c944883c79a873153b349b4b317395e3aef1a3c4552e58b824beb78e382c649e20cf33157b04d635816ee9378e768468357ae7a54cce255b1d2ee6a5d1ae3dfe0b2119908a329a52e20d8adec3668b9a76be34799c6b0e982d56f92c35f6ad814b586c557b99c965f3c7cb3051c16ccf8cda77d941)))
  have chunk_4 : ClosedState (140 - 8) 279 (0x50000910000200000000000000000000000000, 0x800924fbac010000000000000000000000000) :=
    (br 90
    (pk 0 0 0x0)
    (br 107
    (br 130
    (pk 8 23 0xe226dc185bd3972d60311ce9f41d7c98f1a7e59658d74e629a47bcefb94d943ec8d7c189b031dee72cbe9ba591d80d7df22f87e75d229e3b7ca9ccd8f4aa8f0ce35d8ac542367e74ce41be44197e27518d45fb2c56930de711604aa881b9fe205116fa2782b0a3f359b2be5abfc31a922a332f1399cb4058d1588eef48a5a565c20d452ea742277b9c683a46628324c305fa0be4724a9d494bc5a4cc32b2ca8af42a048d08cf8f6e454b7af96c9b62e0b0afc896f45f26d082b6f052db743e42d97d12f4b8c42e377a7583)
    (br 154
    (pk 0 0 0x0)
    (br 94
    (pk 9 27 0xc4e08e35464af7641aa4c31f4e88a697bc048517e0dc21e38acbf3a418bf3383c9297627a5f2597381e183457c44b83c684bc947c371051e904d42fc8605a6f2099b72e221ee9b2e9296f88235293a111b7c78dd1c411b79d1d8ad976729a48fe520cb4be52e2ff24d766f8e0f7c9b25dadeaed7c88a490e8a70812499737df2ff3e6bb03017864199f7fa38b48667eca3d2ac5c22c0d848e7bcadf27b0d613c36fa896855fe5942048366f5bd8b855091145fa1c8212f7beafd37b17213214785f936f7cc04d696ae32520a0cdfaedee14cb8a414bf2162e4a416e9c724b0cb48f7fe1594337954456c39261c1642c5c9b470177c926ff2b83596de329be8ee36e92c446ff16161ce8725f21a31c44e96d382db68187ff885b7a45a367b3e82daf2e41a74700682830edc4323af98fd9f74951ae060df090c6c430f8db42d84d892502abfc619d00db52db7a930c565a8cc64de15614a074240f5f30fc8b94a9bcfbbe04fbd3a15476c8a508fa3e1d88e7a6a610d6da159498d83)
    (pk 8 20 0x148b68d3fd9f50e631d91d3f0c71e3fd968c05be7147b646315a2d44318d3ea8713fd9c39215a5395834223456c291d6fc71dbb9414a404ad32cadbb3dcb60bc332d49976ff0f34131918f747194f28b29845d2631695b64772618ccd0ee5cac7fc2443f8f20c90ff7fd7c3e4a2d0aca7986c4bfb2059e6e532d18634a491698d48ab2d1698c948322944c4824a76711d877d27fc7b6d1b316158d24a37d92a1174ef983a7))))
    (br 80
    (pk 0 0 0x0)
    (br 127
    (pk 6 21 0x6180815415bf25211b1e714630cdb63c7d9a7d67d858242372df19048ef931052d6fd44cfbecb2915)
    (br 95
    (pk 5 13 0x65819a9aa0c78de325258b76455653065b4d2f705)
    (br 58
    (pk 8 24 0x19f4d98b891c46799cf438c509806370fa3786878479fdd0c536f1c213df1e624487b6485b8860f7d8dd2ec880c55ba23cfa5f18c34694cb5b0563f78e62aa9e930ed8bb488a91d315519aa9f9da61658edca1f7d2ced46d7e3010e541914b3cca7b2d3f926a94a132524904ceed90e50ec176a7f6511a3968ed01e588c379290414939b1c77bb7f9f1eced38cf697208faa0de8f26c1e5f46e712e37c9256ff88c5da65d867278be897014b619aa1a36b9dbf67d6e742d306bb08f347f8d6513ccbcf89b2a65a59896cce0a0fb9)
    (br 54
    (pk 2 2 0xf47e7)
    (br 78
    (pk 8 25 0x11a32d922a97013c71af192d6f59423f1e7c1fdd7b854edd9149a74b23e35958225d0e6767c71c0983ef73303acfa50fa0647e708f032391f1acb3f39f882e5959f739682e567478fbf49b6e16ec5c94cecd31515c8d49672d7671eedc4177060f647b446be0a7bb497843417032312cc482cfb8a39c723a7cc71c8ec55251f8e22c28b7069dbb23b23b675bf67d6c1f4e8f1ce325182e23a7515762353c9382495a4920dc988a84ce36524a3c91db9576a26267cf88b6dabe1da91d05920e8da47675bc17513c77180aac4359fd922cd4d967c9d7d5c868da542a46e76cabb76b883c175cb8d2c523856f2c90e237d2d90c248ff1b74b6ef)
    (br 83
    (pk 8 28 0x2afbb79da20dbeca01038e3a8a5cdfcd213571c37c4815543948911ef472af7712126380dd2cf9ec4f1a328a87c8476e03bdae550e1f0827b07405ca27f1538a97c1a687b7efe588eb7fc8378a6f039dbc6de6c4e1f8094bf6d39c7de30abf28f7397c5411d536f3b4e36f07465d91dabf438db4cd196ffb9260b3e332137bd1e36d5f0f1248f0e1805f219d0e19585ce8246527cef859d7060bae4e50653da5c8587e0936d62abbcf7ced571cf337d7c6e0f737842737a313c1a40f7c852eb9389e62446e663f5415f6c8879878ac92770cdfdf9de3b7e317d83)
    (br 89
    (pk 5 19 0xc2339882c665e49839d7060f0d7391cc34a03b3b9f038f36eb7eb9)
    (br 182
    (pk 7 18 0xe232be8cfbed383c0980beca3dc41e9331c8d96c8b3e0b32865a1d26fb079296b8943e581e8d23a67c66caf81e47afb7ca79b760a88ca71c53dbca863b27d1c7026a1c85862a6ca4757c0b46638cbf207a13)
    (br 102
    (pk 9 27 0x41b7b2c8ea44ed3b73ea70ef8bedbf33466f6adfce079f6f386f53becc72130e9ed53c945b7e6bfdb0d1c76a3d97268884c3d18db5bf622ade92c41a687e329339c436dc23b7df1bbddf2c894926caa24de4920f6b7e78ec318998040c411a497523b0c51fdb868ce9745ba70fc3f1dee1f297145b7e78eb7a877474c4ef636bae970fbdcc750e16ee212208d284586334619e4b7ec37b86929cbba722ca2b286c9619ae28c961815588a8f3c724e7d23a521f5bcddb1ed3b46b8d39c4e9a709ec887ca792e36114a4e98f3a73e3abf10689881e5ec84599611d48767ca764348fe9d1c23e9210743ccf9949344b2a8b359f2150ee548e94f670cac471a3e2717198a3c0ee7596defa14fd931739cb1e3e79f7436d1499765c20de014def474692347a475bf306c8a2f65c5ba38ee9e1a075bfb57c105d2c4c3e7c2b2a8b3e67714a492317f9cc4cbcfa895)
    (pk 8 25 0xab3ea792c3576e225d9e323b9207b1c1624763c4f67c06c88867b2d04e420451a13f742e73e8e3bc114065ac316376769f4831e6c8c962e219c42cef47d93d85b3e0593d9697516ec3543a36410f33707b1701886c89a985284268c95ba3b4bb3e428b48eabb31023b23b87e3e0f3460dee9013b72c1e768381da23c797308edef346b4edcd08e8f7495b69ce4654c1f184dfda236dcf62a0ddbab5451e19e73113c1eaec8dfde111e7cc208a60c91d1f183218edc07c66707413)))))))))))))
  have chunk_5 : ClosedState (140 - 8) 279 (0x50000900000200000000000000000000000000, 0x800924fba8010000000000000000000000000) :=
    (br 124
    (br 110
    (br 127
    (br 133
    (pk 6 19 0x3ec329ef1a853ccb921b92229e6754fc7930d66f346c0aa17fca76b943c47f910150aacb972cde7baf843dd3948e04ed319912139d)
    (pk 9 33 0x7cae4b41d32ca911415d2df76abb294bee8f83dd204c8456b909e59b6997bef9a36cf008132977969be1d1f1d1c03853ab5dca0b6f81f5f17dcf2ce5528caed88173fe4733b882ae5c18da33afb94e502b2c835f679cc9558812ce706098be477ccc49b47f34be4a9ca0b0aa3e6944441a39b72e6bb3144506e1fda659decf2f8c4098791e641a11dd4c9571296fd38df0ad7242ab52483a0f53af4d606e5a39947367da6cd1cf8a870fbb4471a31a74786fc860b82a9dbe540e8f3feed2935e11887453ca0f2caf47a79854e22a7fc4d8ff8ca2a7c7470587cc41b83aea1cfb5f7c8fff6c92c8f57b3a7c9c54e47926a07a509dc45473a7e2a8dcd78d8d4170f82c94cf779bf21817e241a87706aec88a577720269d3dd259f779b4c2dc97c8ee82e371a87c94f721b83059514f1b4667b5893cf6137060b46d3abe29e36e29761350ec881558b8867b76d4225b43ee0cd6752f8dc95da9f8e0b12255a91843484a51cca4b88fe75ba0b079187fe4ebbb72cc665a744fe7526970910a4efc8bee7ae383c6e73be55de79f632b411c2f3a5f739ffe239cdb85b90e73686dc83f2c0de75893a8ef95cb0c1ded923d7f))
    (br 107
    (pk 8 25 0x6e855868f2173c9312945fbb6b2dbac264707e37869bd26239a8be8cb21229e4a3d8b9290a88bf1a15e2233a56bd856c32f96cb94e659bee293238db9317cc8d87449e59a835289a57d1a08cb32e4d390ce843157da6f0f8d482936f924ac5f1a5203842e5692d39aca726d1b44488a67026c15f037b3e5495734e0d43a5ca4f37fe46d065399786820ad6a31c57c54e47fd439efaef7928dc733a6324c9bc9b05b17cb7c96a0d11ef936c2934afc28863525e537454f79a41ee93bc6a9d18d83)
    (br 102
    (br 162
    (pk 7 21 0x4de37296e82e4b88c6047468b703a87ed0364dff213618a97c1e0c6340d1a482473fe16e1deedba47b74621ed9512f8a8082f1d03d685648c92d587ae078c642c32c9ccbe248585cff96f305896652129050c61e6be1908a5f2ca3f11de3a4745f1eb3e620eba4967fd4f438d9a77b9494f26b7992c3ee2a1fb7221bf3781d43af7b482c3152f93792249d7078294e126fe5)
    (br 84
    (pk 7 30 0x11c8b31b3ec3a701216fc825af783a38e7303bec67a38a41d868b47ae53e4467c6d3fe0e8e3a399f732fa58563e23f28dc9493306fe31ae3991728dc3f6f335c5b8c3f526db4388fe447e3285)
    (br 26
    (pk 5 17 0xc7548596a5b4ab4de8e23dbcc098c45d7ddbddf216e6da4a1f3fa87)
    (br 104
    (pk 7 29 0x35d160ed1cf04e19b269d7a09caca7f92133fbf2ca3c3bc7e619f83b15bdc6f4e1f2d179be4f642d533c5b926b694fd23920897c25a16e24d3a31bbc2411b87d1ecf82e631a4d9bebe7c88da3ebe188bdf2326c54943434948130626c11fd969df28de1f15c2625f50ee623724631b92956f905e44471154ac4defce660c2b31b34be7fe27c85)
    (pk 9 35 0x30692cf8bd47d76692c8b61b948f115d28fc88a3abf1ff78e91d610e1ff9bd9f6da055250f8ddc471c31846a5257c8e78e2fbf96d888a7622a3f25b087252947a23da03b234453f1dc64c82c32102ac6f5c3e4a9b12e8714398303efbdca46e799da2dc47e45f69361f157139983559ee489ae39ef9fc2c23521f05b767145a897c577c466314e5611b319ec84164973021e4cb28b0f9d2be2d3d99d9e97df464902623d0e6dbb88154ab0c1918e36845ee8b4b9087c470b7397c7a3432613190777ae4a2c9b737dff8f0be162dc2441743853c49bd8a3c098a9259f23fb3ed7d86417b8c64afe171be67ed26c0b02c0b33ae423d5ea3c962f37b8dd1c31e3a23a950e1f444ca1b7d7713101230589e1a49bc9265df2875a6be7c6e16e4a28e69b74fc8ee75e91f98b766be22a227fed0fee9f61baffa3c6c71d6f37bc652acb5ee370f9282cbe496bb0fdda4abd9350f9133e3fedb9cd911949b30614298b1ce62febe3287fe9f7dc4df73f9)))))
    (br 97
    (pk 8 22 0x8b06f30a4398bff6451dcccfbd33dfc0e3d37eca0dc86050f4dd460d0a436462d84c34e199f398f4b4c52eef1848f0d114df956a4d7216441fc29a544ad86360b026757f07576f980eb4c2e6e0dcacf3973e1bef814e6651725a0e8438d688a0539be5c39f2bee552212388e64488b49b0b2908e09a5567bf89baedca8c4d93781372b839a40afe52eda05aec0c90911ea36353ef091c122165cea0f5dea537b8333fca05292d40b060486a2c04e5c2d51cb95a8d9f644fe632480af48cdd244844f0d1f1c9a6e4ea41ba496c2e0ca7af57c368ceecce4df440af22b53786a889175663065c1afb0891216edef7492d5db3e6707e8eb972c2312979202c29b0d6f8daa2e605bf069bf94973dcb)
    (pk 9 34 0xe52f80e0d7392f75f26c8e2b01c095d80ee68c5f26e7e616211c90e9d3c54e42c31a9685f07a5dc4b6964b4254eeac7c9b168d087ca6085ee40983edf3501d5f8f518b16ec9ec23c3186b43416246f545daeacc60c6ed1b82c870c56021ac2920f4de2f35150eff9618fe615dc5826fb71cf22e3607c1ce0d7cdfdd92bdc4305ba9025de2b7153b0c85bf18cfe3bd68e61d2d4c19adf346d9e88e130fe62a8be099068dd220f299e1dbd32d1140ec88aec1e4983027afebbb5cc41620d06afa5c8d3f1cb3d840ee5075ae42b5f726395c55df3aca5abe68db3cb54e1caa7cb7ca872d62c0504cfb983a4260cda09725c55da89fcd6510767f9c92c4730e81256a77ccb546cb59e7b3894ebe18e454e6da418133f90985bb5dda6705f2d4398c85bf3061bc3a5b246b48461e586e114efc04c1a381d255d97292e6a1cd6650c330c0e1ed9092391fca74752e42678ea3160d52f726cf6425a7a0e724ef0381306f28732b7c1a6d31074cea70d408f4b456421ca71c16fc187e1b09ef2d11306426f97d85)))))
    chunk_4)
    (br 109
    (br 137
    (pk 7 18 0x54b5d40e0e9dd5d8f443251ac3c0b9d91b345a62ecd4610ddd3bc432abb3590a4a4c1d01e7e3d19cadc8798aa4c32fd913be81ecb72be48c762d753baf81e6b1dbe4359b5769231fb3a5d19c39e99)
    (br 161
    (pk 9 24 0x6cb8eb3a17e3c6523a23329d43c47f26b072748e77b2f34e74e8cacb6b94c1eb94d8d61d06547da1adde7999a1948ed647af80ea6778df7c4bc7b0c799833acfa7e778bee2ae381319420c7cd3d913bd9e3ecd23f83027dc8d9bae59c0fba86b76e9e8de37dd7b53f31706474aa4dae5f22d5c87d761943297d72e705c5a768c893abb9723a86b35c1d0e6fe1fb3cf57e245f322297c1972c5edf76907ce6fce97311064ca0b49a7518371548f659186a4d488ddcdf4ea3be87d6733e169fb2d9dbe7079ee9e64db99f0de4ec6f1f7a4474b9858b9669113ad25c89cef2fb8761a7e2fc1149db28df0b97d96ab19d86576c32e7719f8336e4ed94099b8db4ee4da0c90e4d26e576c75de47ef99f04525ecacb11a0c0b02e90fab3b2a9ba7d238ca6b05fc8329adde752751c470bb833ccc499f32cf65fb950a6171787c2a6ea1cbe32b09be5ee05df35)
    (pk 8 20 0x32cea8f261abe7494d9b5d83acf8348df49d0706ae4f4ed6b30c1890e3d7c5fe98893a3d3ea51291f9f3aef85f8f1d77c945fc31eeecc32f847e961a7ecb5a754e86bb8753bb1478256526c4f1ba8e32b973ec10154f4f90b211cb26d7cb2a5226fb2a9123087e5485ee4702fe4828333c68b5cd8654a0f37fb41b956f99e742a2393c437fe1f0586e181e5f1ea74a60e4d29d7683cfa4177df81f7cba82e19fdf534118cbb340475d48e46430fe18d7c19113a9ac65b930c8e44505594db417dd80b31218263511d860e14cea553a9b2e4f403efb831aae4533d0266bed0d43cf3)))
    (br 102
    (pk 5 16 0x656597c798befec288bb431d3b1f8ffbe5917fdc414a072915)
    (br 99
    (pk 9 33 0x1c40e8e341612e97cad06cb8dfdd32954e5b28b52e4199dbb7c936540a6a0e777e674fb9b5e70f8c7249449c917be416dd96a0a218249b0fb5c47f72561cf2c9ba2ce17fec886b3c652e319d5ae1f3b948cac19aedd659becbe57c87c638d8dd1bb3c241621be52e350f928c8296a042d4972a38137cb0982b2d09ce1a5cb067a678849b2ac20909135136ed4aab41e4a592e4958339cf46d472c3248795f2c4710accc972996352a88fce21965ee8c2330f2e9bc768f0f8e46dcda7f16b0630694476707a62927b39d096a6723183e23bcf318ce7f1251fb74b4c1b7c5e0723cb8db1b137f216c9311eaca1e02ef23c35950d29e8e671b58fc8316bce5930618cf460f88cafa18c93266ed726699464c54e670d154621e512ef9be3ffba75d7129fdbe75230f9a8b72c53f2d5863f60d35ef88e8363f1cabb718c88b27896431d94946a29e6541)
    (br 94
    (pk 9 29 0x3dd833ab0c32afb76df33905bf237c83c295f36aef1518ddb24fe6acc7098256afb4ea2a88b76770fbdc6edfb0c822d77a69313fad433dde5e0b0fb8925d5da23b7d683c4481d8bb35f2dd82d7247209dc0fa09defe8daca31af924dc0f86e6377887ee1e6417b8860f1a53a53ddbf3d3dd2494b70964f760c4a76a69df6af7430604c86dfb0d2416411b6ef908c1bf94f282a7783a37d6a30d18e49bac1812437696a25c86d583ea73cb4548d86babf4b8b8e421d87eedab4f6132da3762e16e778861f21292d494c1bb4d5bfbe8631ee847d23cbf1b82c6392497f0785fc6df2be7bb6e04f5f1964a088f95482f70e82ac5651b83ab4f6478ce319051b24858ef5a44af98f12e483ca1056973ca342f3d1563fa14a5912bdcef18cbe9760c422d6f90fd2efb46444c6e566c6ed585)
    (br 158
    (pk 5 16 0x3e60f05c163705068b732c4dcdf26beed1fc6fbe824a2b1a8a983)
    (br 137
    (pk 0 0 0x0)
    (br 154
    (pk 9 22 0x474a9731eb4173ea229fc5b4383ab29f27ca55339ee0a9b8f3e8121e1fcc91b88388ee57dbe2d07827098ae3853095f69c78f91e0c8a536e705f1f9f57cdbaf473af91c79bf8475a1e47d9508723c8c4dc6c17f99bb26ca5bed71ee657ad76131dad05188740bcf8aa212271d9ff3c07c663c248242468d82e976136783a0f169e665374a78bc5f0f0f414fe7092303dba2f8daf84db123f3b94d7a26d7cfa544197c976a23e7a229d54e3e82e7510b3c71c8f8ddca8722707e2a81725c27a111fa917af88e0f04948bd7a7f253904c292117b09af8f4cf5a99425e367d522f97888bae1bad497898cb208f7326edac26df05c5e7f194be1f057bb742fcbb74fa3d3f8bf0aa91194be0e9fd0ba7c7b062317c1e4750e6e8da5fb918c83538091b4635f2d05d34e3f16a3c8307ca83ad70717abe2d4718c5a8cda81208fbbe0e86339e2312318d9e48f58659cb)
    (pk 7 27 0x18d7d9e53a38ca2caa700c97cd9e2fcb40e99d96c22fddd7c84dda3cf3c6310d1b7cb5c1a8ddb44fdddf8db0c04352ecf3bbe4e42fe1f80be5ae46edbbf24feccbfe38bce95c8e4c7e34655a0cb4e775ca131e65aa38026becb6bb0878be3e71df6217a366a59411268e4d2be0e3d11d830c187a515)))))))))
  have chunk_6 : ClosedState (140 - 8) 279 (0x50000900000200000000000000000000000000, 0x800924fa08000000000000000000000000000) :=
    (br 113
    chunk_1
    (br 116
    (br 137
    (pk 8 36 0x299d8cd9a889f4ee4b2da4da31a97ca4d5624cecbaec8b1a1da8bb4eacd9f45fbecf25bee577252e2d8abdcc62519a12f73c298ac9baedc6bd3f388744a0402cb7bd267b29b3e1a1e6e2335761e744fde9299c4695de24532fd95192e842397f92e5967667dc4320439aec859e1a94ed19579f4a544ee193ccb65f4907004c9489e1a23cb17abc7ca35f0265d9ec4b36234292752274b1dae5f636b34ce6387c66e33ba696ec645aa512f830ee7eaf0abe8ef446d4e5367cd261a36a8e5877f28ce32f3f54b3604cb9870191390c01128d01a3625df9bce8ebe4ea1f49350355bd2e6757a35314ca8a684b60554870746d2f8a69b493a9f5f37dfbb988c545a1a35294931c12af4b95908c8097b9efe259d)
    chunk_2)
    (br 115
    (br 133
    (pk 7 26 0x4a2b1f7dc5e53ca5f274eb8ef0bb957235051ca0ac48bcee2fdee95feb5ae2d67d08ff1632025474cec5b2e0de18d737a5335f8c2f74c470756e10c72e6ad64b0c5adf2c2353f83d48b963c33dae7f49b6add4a7d7cb36f72f4acbe8d83ea45d5876d6daae59ed77cb363546d0bfdcab60d447d3cfbe4ee69afec92ee607)
    (br 153
    (br 130
    (pk 9 28 0x2998f2e17605b3bdbb763cc5ccb816b41e3cc0637324de976484473544882b8b58b709890ba6b07565f72e42dab0d16939f87c96597d98e0a4f6789282721df179f02f3c324ec3b16527092cac0788239c2cf6dc138f33392b0d8fdf461e5a2c563b2596497cd0f9299065057f7a074bd3b4916a082a6f6ef8924ed9bc16420591fec3b53388ffa519615c9360ad63bcd3f5ab22d4de42d9497d31267c2c3f168ce21ac1d058e4573f279de3b252cadf1813dde0b4aa245bb4605b8d0477c593f03104d46e11cfc0607bfb098c92d7ab2a502ec81eb24fd6ddc1946933cb3ec25bf703565ae887c6209d876172f4ad6525c0ba096d920ed046a8474f5d1b83aef052c92c5aee3bad882954ef735d1479ba32f127495b3c7ff7711ccb9ba1bd44d9bd2592eee4b9a8a6c2b68cb970b1b3ee9413e5c95b551678ad097a833dc9747b12b4e35d6c9efbb189d9a712263f38be8b5de947d444949b258a64b07f13fada2d419898b4654105269f93cab1ca55947dc8a4b2ca6251a8591dd58d684778f8cfcfc3fe94823b859f417880aef8f65a323cb7ee0f93f1deee9597b516dee3bddcb51aa9d961fa2ff)
    (br 88
    (pk 8 29 0xd946d3677726d438d772a703c9b0e815889b790cd79f46b0cecf686ca3b2e09657fc1931dd20b9deeeb938e99f47783caa9dee714db0a3882ed4b34dda53d2282f37ddea3078b8ec2710e9a655fc41105ad652634c55acfee36f11b2f48eb465ac1bc548293679063b05d4ecba218fa6d95d28ad853dc19b21e8cc54ef72e9f545827fc9b8f01412af7789a7665501934bb91f22b89ba1bd4c420163c578765a4c71c3eb4f8d85e92465111e176d63549b2d87b40bc636178d596c2a3b8e823b8781bc8dbbd3616dafdc4677b1c29f1bd3186ef02a17bb0848ef105adfd4e297bae965af7f9c4c27fa4ba7b4962a67143af573c6694aaaf6cb2cb6714726c595351e3)
    (br 97
    (pk 8 22 0x3895b116d951ec551782f4623af6b9452e56a75e8d911ab746d96a6e962019c8ee2ec32ff7788f9e45ec9b206a652cfb0fd088bc5ad97792c85bb69a3ccea3ee1871eb4fe29d94cff17cd9e67517d33e46d19bb6509b7787cce29c45c516b488e10430871b5322f8c7dd3294733dfe67d7a5ebfe0b865fe0671adebd772defed67138dac47359373f5147acabd6c92d74458ca3d2589d4709fe5391410e7d2aad34755e51cf03bc5cbade91aa0628a32b1def4721d)
    (br 81
    (pk 8 24 0x35ade1699491222527ec92dbb0a63b7493c06c88dcba591ac27b0c6568fe4aba61dda9d04dfa9cb56c01b5f0bdbb222f357648d261da097591539aa4f165363fa38e464ef9716cbac1235bcef26ef40186ab476e0a16eddb58b4068e9330974b416dd7f2c9df165dbe7f8cb2a9b74ba64ef46c1d5bcff83c1baebf88e5de3006d6c8949ff6ecdb83dc67f53c32fcd82e9ecf825fe2378e798174776913b597b4e3bd6f19e4b51fecfb65c191394ede931fe14d94d9485efeb92e9678823ad61b08291bf9b37a29c175d71235c9e409937daef3194ce19463de9654ed75cc6cff2f6dedde59b207ad659492cb623590cd95f42deef5c9fc952a83d6c4aba2defc04c24ffbdc8dc63c889c18758fdf6b93e8f3355c65971d3)
    (br 74
    (br 186
    (pk 8 31 0x2f5eabcbad937e952e4250e9705c1e5ab64fa5db792485bf4bb832594cb510987975b2651fcd6e29715874aff7292d459161630dfdae243e68b5451682cfe10175aef14382dacbc8bbd0c83c2f7f7f8ef53928c97788a1d04a3d3cfa97645af4641ecb517167d4c88efc03ad67d7f81316798c7716b80b9fb59dfb3c62de822b67d7ac48ddaef745ee96f9763f4aadd99d42ab58956a1e6faaf1acff21617492b65aeaf48eb34fac4937c60b0786eb5ab729ee3a24186535a5cff770caaf90e46f2f4c20ad906320f33af54411ea32bf53cbb36425b61af44f15b583cdad5b90620f10596ba635a98edb57fc236fb2982586dd6fdfc955e67cedd91175ffc6bd1ff654792c0fd37193)
    (pk 8 22 0x2d88b095138d04932ec3c230c9eef024ac51c37a15f11f6bb26523b8565ae984f3b3ea4d5e9f8fa2d4bd69e51d355861a526ef3e346458ac3be2d32949bff2da3f6a28bddaa2d67e5b0bb47b8991c6a2c34a92351ba4dee7d2daca8b71530ff412ef18865a2b616b25b6417b5b641d05a6c77b29c63ccbab282db37af71dc7f9dd11e310ae8adfdc176f0ecfafe521dc98c2525d1b8bdfed9e0c3fdddeeb5082379fbdcb2deb8a9945266b9e3bcee88b8972d929cb99c88cdedd512d945f5ee5dcb))
    (pk 8 23 0x7df1aeb83295947f9878ddcce4b12e83c4ff8ee8b6b0ba852e57c58ac8362526cfe98d6d910477cfc41a23f8d2fb1dd18271771f99c0f45b5f19b3651ac827fd32f547420a8f1e787781efed529ee1d9e3be2b4522f4970fc6932b71593d652599c4fc9f1b212d1ff9eeac5b44f2e932c7f2e9acb59e7fc0ef56c27ee2120bb058fd688d87de3b90b3d0671f499d229856c27bfd9bb51fe7125dc4a5897fb59dc41a30ee07964b8f07c426d935a22b456f792a8d6a7e992d1e5b59))))))
    chunk_3))
    (br 100
    (pk 0 0 0x0)
    chunk_5))))
  have chunk_7 : ClosedState (140 - 8) 279 (0x50000900020008000000000000000000000000, 0x800808029249208200000000000000000000000000) :=
    (br 162
    (br 151
    (pk 9 28 0x7065a4d00b9d914980c430ffbb7ce651259b6edc541273e5d969ccc2bf20c6ac78ed7a0da151e732d7ebda4382b21fdb8b403c1ed7d4579a88591490e6dcb5ce0d579d129b769d7ccc775aca37e71fc36d946dc89a27b80a857fced92a0d28b7655ec6131a120695730aebfa80952763fa774cbb7bd9229f835916547fa836f5a663d26ecdda75228d6eb5cb46ea273a985d8ccf7022dc7eb19c8a4337b9380195f98557b8911aa70f50a35bfba0d04548a390732e8df53475b548aa77b811473bb1d87cdb98b5f0403ef00391468bb44fafd3f5cdce53a7c0a10d48cdb2751beec01853a84341153994ce515fd02a7db22ca9376245ec085d0d5ecf7fa853a8335d3916f4fb703c638911dbe64480d37b76f5374994ce8ea0b7adfc96d93a9ccfe3956f97e8876730bb0487dbe39914da9b51e90ebb707f9c7316e6ce8449beec9de906e14698ba4c760fb9a09eac5c0c9c20d8a49f198a18d2f97b4e154f9b6b252e93ebf42a4e4d1686c31c28587bc3edc3306c165a6aed45215655bb1bbf4eb3daeb4dce3fce8d06d149e48b19ed22fb8bb841769a219c83fae63)
    (br 153
    (pk 7 21 0xcfd5c3984e47f8b22f04ef6bc9cb2e766cea5a7b055346d698d415fdc6b5b23faf97aa6dd858caedce94e2cec9358464153a6639d043ed38d6f59b1dbb53e6d8ece42a58e9cef496d8ef3b938d0a91d3bfa5944ea0d12c96b9db6ce1ecabf4c524c2725ac166dcedb20cfc1b)
    (br 159
    (pk 9 25 0x1831e3528a72a692dbe35121fac9ae67d6c93e4724a9875eb4d27d6f698292d977436c9b6a6471abd8eabe1341fbaeb4afdff82c84db26ad23b95be357f38c6d6c934cc3694e66e79f9d6db2697c7b2694d7ae71987a7f3a1d47bc16aa9c76db4fcfe3999b4e891e73b4c66353544da7daa0cbd355ae3b23fd46548b837bc5d9241f48d1ec96ce126f6df1ab9a75b8e72fff8436c24f65f3f9355e64f9cf44ceba1a86957e6672969ed5e6a2644b09cd73ae8b54eb3ad35be676cc93ac67a66df4834354d4180b4ecd8bb246443c21dce85d2f94cfae33b1c706ce947877cdbe1d9a8fd1a9d7ccfa72a6b7c6bbb0d75ce36ddcc0801c5ec9f5433ac6a3dd2f9b95824d2c9d6e63fa7c4d244a622cec6e758d29b749f39935f36f9986ddfc9f6ec9b7aa22497a1e34d56edd63f83d823bd92db093493f303d7dae0dce9a66b27)
    (pk 9 33 0x2440609d5e9cc871a3b71fe6f2d5f8f9876a7ef38341fc0e3643990903739c3ff8353a532248349ce64d0ff48eadb839c3451662e4d7f5408eadf49d4e3749a2f7493d307dcea761719066ab4d9c2257c0e41ade2251db662d3d93b0e4a80482a1e0e64832afc0f73699ca9dba6dd44ce3b015a2916eb9e865f71b948e0f2adda534ebf8270ab39ba830201db06eb91789db24e974fa4d354db02e63a9a73a449fcdb4d1cd69ecec6e975b29d02559ecdc5a6e8d7b748a9d26a9d89c2ae67b19e90ec7fdb938761db5f6fff1fcd33f811bb3e6749cf79a0aed8569d27bd0dba1c3a95eb7ccbee9224e73a6ebe8fa9ad92e838383dab76553a043f8abdd3b6ec1c370b31004ad38ab3982ae823a9564dae1d80974c5b6961ae370f16e2ad93ea69ba3b7396d169bb0b5c166affe6d637fbea02bd8ea377312c0ee75e9fcec7d4ebf5ca3b0e41cef13e9a73020ee4f7c07134ee4e36b1e3b039d665449bb2510cc9c7d080e1b))))
    (br 182
    (br 159
    (pk 9 28 0x1daa28c6d91a8b353df5797c1b69dce0f332bfacaf7f15f9ae707b1d0cdfd067fe27c0ad8c1b35a0d607ba5f6ecddaebecfa7f20df3d22bf75f20f9271855b7c69da736b2cfdc1725dd79bf1e2cd2ccc57e687d29da332cdcc2730f4f36cd7f65f3041a665f0ccb696eb0f006eb1a9339eede4836cfcb2db31b647ff665b0098b1a0b18c02c7e01e7b313f6366cedb263febe335e0fb9d1631fa9b632336d73cdbfb7f03f04686d7f58c6367a2dedcd57f1cc190e4874f8ecb67b18e1478274906f938b3af358cdb631fe696b3c76625f618b192c9b6e7d22dabc373a3ecdfd9259befe459983609cb73a122c2939e07c1f3ae9012d8273fb8319af93e779f473012551af18c31b6464c39e67fbdea02d53d79c6a5d20c8b2cd3b38fe333eb8306d65739acef20c6a5d36e19d3de9eab31fc33d92d97dbae9e39c78fed65d7c92810d5b21e25335fc672736494feef36c73ce827719f4b6e0db2b319a4f5e171d747d731cfbccbe2475277f0f1cc9a4cdde00b66bc67d6349d1de674400bf968697d8d17fd48f73512ec900d6617c9f6105ac6b37f9398f4c8f37d5eb3e73ad2c632507b657a7ffd)
    (br 133
    (pk 7 21 0xd3ba06931fd28fe43216ffa8025406fb331ca9335a5536c99f6efe892ff7a3f8a9a948943b57b64cfdc75a17bd9e3710db2fd6fa2c2b247652355eeec4969a87f53bc6bc6719de3bdffe5da1b8171b8175301855cd9124b5928fff21be9fa92764a67403178692949bb4ea1169c93bc60fbbd9b1d99)
    (br 156
    (pk 6 27 0x64c3c91f70e5d2ac6a5175b64ab76529367c92ac67019d6f8dd818b009a8722ed22fa80508baf639c9def10c5d0e56e085b3a2b7a0056c9d306cef25)
    (br 154
    (pk 5 14 0x1b6db5398ddaa234ed9389f3171908cec60db36076259e023b)
    (br 75
    (pk 7 32 0x1d812c20327cc9f516e9ee96d4ec398273feed93d8da5d20c3bd30e4a8c3ebff85d876d5025eb9e13ed9db29bb4feb5c60aedd38d59a511cb3c7637073896d8d5cdca1d8193bb2515a17601c5810072731c90c61b1083763)
    (br 151
    (pk 9 26 0x3980f932afdd9e7b97a4b9ca9eed515e60689efedc03c615093d8ec68f72d6cbf4a8e38edc6e7bd49def1c8540f8b1c869668da8f10c7fe1f333eabc43370e351033574a867d5d3adcc5ddd81a879b97b7407579bb2b24219fff708c22d03f570ef7a4db2331fc917dcf73b0f96b871a619387316759ee377f6eb7655a4e2f45f28042c00fdc34a4c661f05b0fa849647b0dce8299be13eb64341b2d2adba8bdf124c19d6133f8093a87e0b7fe17663f3b2e836515ac3ea5945b4d498453d632c6f6c2ffca7a20b2a8f3d79ce73b277a4a3c66d9ededc76176e774bff9257bddd27213fee431ee0f497eb8c6de95efff4c391d96c5964928b9386d2d58def1d9f4726b579b9c36632be4f192cd547964f6737bc7671f38c6fd04edd824ab297b9b68b18deebd479647604a4f397c1be1730de4e7a84e3d468bc76938259e7b3316ecce9cb4ee0c330f10c1b4c6921bed)
    (br 130
    (pk 4 6 0x14e0db6cb1952d45bff)
    (br 110
    (pk 6 19 0x348b77c85637ba4c95bb292aed0798bd5ee8b05865cc12c21db9781efe1ca10ec0febfb1cd7a2ab4372af7c6392d936d2ce8d443)
    (pk 9 29 0x21b7c2ca0f39c92aef30269541b73b34ff98f583793a649e3516092801a94459f1ff6df5d7ac6bd03d5f2712406bfa467c632592b9ebc3625838ffb6f3a2776cb455166d8b4fb3ec5b9117fcdd6f0dd7ce953c1645b475449390819ee070197ce906d99249a73ddf492a76fb6d9ef78ec64430c7275ea7c0700b096d3eba1babd28b55e2bc634ebcd41a52607197b71db80634af352149f95fc039276c138edce0db3c0489dc63297e749d73b6c6310cc41e0d92b648353d791273ed1b75ee7517f2e8dca5be15327ff229095e76156ddd20daf5bb03a9ce662ed7189f21739b75e7b37c5e6e0d9b739ce82b44d46392154a15c16b12c0e88b8c1b10cb5da497f5eb4d9e41a9cafe54797402589748cc91f33c2def7a2fe52dd81613d99e6e01f2b7fd4921b5e81c4358cab877bc0b77f39886df2e9a9293af7334059f298d48310da6b1d7af47f01a70a5fc1c19dd848b77cba3acfebd92527b816f886b1977082ab52894768437e51a01048ec0ea70cbca1bef909ec31825ca342ae66ecd443252ec59b62b8343)))))))))
    (br 177
    (br 151
    (pk 8 27 0x1cca9f2a21786a8e26a95e9643c0f531f7a5beeb134cc07957f087ce0ccd4dc5bfbf6ed72882b7bb482df048e4b2e7e57190df6cf6cb75f23558c3e7b6b810825bf62d357798c6e5769d84dd309bc605fa7f706ba078d5f2413daf58eb5cf95a914a5bbcd104735b3a29c93735a7d24c176a7154d49c0efe498d1ff9db23a94d743528a9c55fce6888d224ca855cf3a0f17fe8549f8e5897aadaf1ef7c95f812903dbaaf2777cfd4efcc7a8d36a3ca5da398ec72b78dac4a456986d13f43767763adec4eb4dd5cc6d24cda811ae0c4b0f3ad1edb812c4f38f7b8e0d61caffd5ea0c91fe7544e46ab79f1df32daaf36249d47a8a9c9f1ae69c61edc75eb9c92823b69bdeb182443199ec7b2acf8b)
    (br 193
    (pk 6 21 0x6ec39f5ba0f6ec1bdb8f4e19022ffe13587518b259fc5f9d307dce9419177a078d09bca04f7e709193b83)
    (br 205
    (pk 7 25 0x1d81af7510f8d526df71b4c55f27b625ccfe3dffe4d0193e9f908fe1eb46af93e7343b8b0d6e84b9f8aa3fdc90fce0e15d91ea7635517cb7c3e936c9fc89db71cc1d83a8fbc9c364ec6b9f6259cfb6e811cc9f018c96b8c073b5d01c031a7560bb03624489ec08762bea5a7ac9807a407bd1cc0f270fee31a9083b13bff10c9d44ce41a36e52d69e69bc925)
    (pk 9 28 0x867285fff99bd3275ca05ccf78bdefd2b182f69b9a9c7cfb1343cf70217d38d5be34319d251aa4c7302a72eac6e56e3b381e7f54654e04b2f630f1634cf6759d2ca2c95be350fb124fb95d21b2728ae35a49ef407d04cf9d8734166c1e091a7b8694d7d50bb6f8137dfcf757a8a90e8b3f83ceb8303ee6f73fbd79c49c2fa59acdba591d6f757357ba675c183cfe7d517acaf4d0eb9d2103c9f640d015bc1326a860f3391cfef56cf188f73359353fd31041e4d3f81df306f1a0c7b351adc6075d24ee9bd38cd9af3fbde9c6ec1a29243b58a5fc0ba54f4981fdd276277fe01d95eb7c0642914a896071d8d61e4d51441e720c3be319e9c3bbd0edbefed33ff2a351f676e3420d1bfd586b9b170681b940927538e605ea1a5f7060f19d77b4dc1db9904556c90ce823b45ac6cd69965c6e706a569cb4f663))))
    (pk 8 32 0x166346e04081a9fee7b3dc2431c58b42c09934fc832e9ea2f2d749ec04026e7a8b720d3feb05e77271eef4938aa8d9c90f735a8a16feabd59c9d710c7349f360d4a338db26ed4ce04db95e83253118d9b2f9455d74f095363c1bf6499393fa244475eb10c9f22d25f69a6b3af098363649e9eaf73413d525ef1cba52715df026adc1417b99dceeac7392a2623b1cbbc5a371560c8b0fa4dbe21b12f797cc1975ae2d2bf203505664d7c987020177bde397487c54cce1ce6cf93efb1835ac4bff58dbb7b8e683cba7bacf291921))))
  have chunk_8 : ClosedState (140 - 8) 279 (0x50000900100008000000000000000000000000, 0x208029249228200000000000000000000000000) :=
    (br 121
    (br 161
    (pk 9 31 0x6ec65b6dde6a6469759abf6a0b91f896d7a4b28772712b3a8a6210da27d53ca847cb5ccaa0b28eac19329eb3426bd537f1ca8a72a996add11b785d6e9d4af2be48bed1757cce1d32e4684c87e4d2db7eaf24ecdf2bd210af063b669f2ef7f3df09c516824ba6c973e9094ade8f1c5da350525d18e4821b594e6f70d613ddd43519d4f9a4974220f2a98ce0fcbbbc322360e580ca536728da2b3d91c20efed4ddc2728d2921171d228917f107763fcaa4b8bc85849b06ce653fe5fe3df2c6af5215797cfac275230d1b51e1b5fe737ca8838db7f155caf4b67b4fc72dd99dfc726c837c97ca7b88feef399774c3fe6af56f1941a7fb2d438ae9c4d9b6feb333ae80e36dfd09937ef0bb4e3ff6d7a9f9d97a26c684e3f8172aea3a8cd750753c8c7f4d003958f32a26753a2c9a1b06de591d09ed5669fbb406df2305cea8206cbd8b3a8fe823fb380b9fd1c752a3fb381ba705a23a83d79da0317b7c08ee5c79dafe0b83545d2d35eff1cd3466fa399a9a2bc47153ae813038a99d5e524d0a86cffcb3a0ff37c154f0d37d568be282074d27788ef45642c2735bddc89)
    (br 151
    (pk 7 29 0x7bbd91f56da8af1376ff0a82a1b45ce88c0befd5d110516fb233936ae65351179dc7ac12d936677c9d53a1b5eb94fe51410fb834b95e53d702837be144ab7cfedb20bdb3e67608f41316057302bdc270362ac16258baf5be972b3231cbd4e8c85c2298ff3a731db5d9e7b706bad3)
    (br 98
    (pk 7 24 0xe27f2b7d9aacf9d0d61399de3fc0a8f47da736b8e5f2cda8f11fe53d430d01b7cc8df5ea336866de0dda80aff422e43e1a7b4d25f269db18dbdfe4dbe4bca24a7b7f172a76f8c51bfd1e5f58f08d7e2da92f7b96318b09a0b9886bedb628b7c33d3c3e8df26511a2d2f105615be742697f2cf4463280dbedd11a6efc8941)
    (br 63
    (pk 8 29 0x3429ed87fdfefe5f1fd75f64ee99c434cd842adff726f92a5cf6463329ec4b0ae6de1b71a4ef17aac6c37a1ad1d28e987355c4cef958dbf3dbe6199362f3ff766dada17fd8dd8c828377fab74f13a36caf94651624370834fedb4d145182a5a71fe0d0aa1be5a66a2bd1ceacb232f9bf53d7065fe35255ea749ac48f7721b1ee6584fb0b9b4103558eef9d674172fa08fe1b7ab937e8ca7b18fff329cc9a6b699b3529d8e076b94f260d338b398ff0f682328cc74992c9a35293fb2da61ac2721989b967fb6a698f6ff515fc0e93778ddceb36f78e53f7162e7b2b)
    (pk 9 31 0x17af7458d4fe090cf8325f0b6acd913acacf33be49544ea19928f6fe0d8ff852253481b4d8ffc18a6ea622911bcaed02be88e9a7567b77bfc4a3f85d316a6f856126ca6bd1c76e8e40dcfce6325f45d7a08ac6ee5ca82577ba8ef0d331965d453f158ec1739906db5ca22dc7b78578934a4e97f069ee9c458da1bf51174e12108d06ca4663b7bc124bf63ab1a628f3d9cc12f56a8efdd9ef85da4d806d4dfe1a04dc1866ef269fc33daaf45847a745b123b6d92b8329d377a3fe9889db60299d7b4f763a9dff2515637282ba7a3794f67db6e0c9a7fa2822c6febe8c0dba34744436e2cd8820aa30db4c71e2c471a6ecdbe101b7b610f8e7edca4591f69f20d869aafb1db940ccdbf8df0d2f45919914fbec2d74fc739611d3b6c72753f9ff3559e55a91bf0d6d45693a7293abb5968bf700de5a09482e38e88bb574db339fcab7b92abc71dda146fe2d0ce88ca28b41037967d37eef11a68ac467588949173f1042b8b33173455e9fa695ebe4fa88b36646da0af7b4194de0c7f935cc2a7f8adea914859b054aaed4e8d1fe7d579cc557a41a2f093a0a464b20dda2b1caf51642e0ce6529b1057c27)))))
    (br 161
    (br 109
    (br 127
    (pk 9 29 0x5d23f7414897296841628f31d2297462fea88972a36c2176cf673bcd96317796bd8d6775a86cb8b34b148b197224ef1cb8c0e64979540577dd1edc4720271d18032ef75abf63a412d67b8c240ae5c5dba8db3620cba45df0c979828f0916aee01c6a90e3936cbf78775ae10137fa406447dc2325a9ae8d6ef19e8d9a9148360b0aded0dba5503b8bff1c80b1d1db084167b12eb3a454644b95ee093b71bf9e43f2d38dca35ee61ca522bde02122cdc21237d533c245a0e954fd41b37378c12d0765dbec9b2eb6c13b8c3d83936b57ee348add026fb72a32d5fb3ade11e5b8ceea7721ed9d0846c4dd98ecb9889b05d72a298e77a6963ad65a7feb38ee0e44b8c7c5a7b36e7d71175da1f7bb3877a9974b5c4fae0d9b2292ab89ec066396d65bddaeaf3387dd3f7572dd88fce24b75210ee0c6df6d79dafa51509de1f4aa23fb6e7f64c11f11fd1ded72e4d208a39e5ecab792ab954c04830ce119fdc56e395f5404a632b2a3d22906848dad2a11a9b8c8f0325b76ed11e4c77dbc2bc18a646ea49a6c77b97f44d9d476e472fa6f5bd26a7e45337ff52a99c53026ba9a5bb35)
    (pk 9 31 0x3932c2039695572244172e8cfee4263bcaa652778d5bb268dd0cb07b4fa04c8ea7479cace4fd8e5a2277fef397d5e91545f26b00dcb25a9b6f05726dcd6f91751ef9ae522a9dbb66945345ad6970cfc9ef021bad6cb05ca2a67b26d664b3b7f8f827c77ca0e13e4d5d216efa693bd18d6ebc622e69cb050d24203118161498ebbe190ba22421ce322526420454711d1f9bafa2e3ba5b6611949b3db647f251f75314ebcce06f32d9c148438b8e954a62133ed8962b2a2db6faa24bffe1a7bd9be45bca0244fe87cf4bbc098696ed16f9bde03613a4c95656edd6f853dde97216ea2dca043366477bb58b323a98a7d202f73e8eb34a8addb83445b6677cdbc4765b6c85ee62465265bea69528b8c32b8dbeba7edc9c68247ef97b9de3bebc01a38d455450d20a71bbc896fb589b73f10ef9a49a6e5b647eaf74b8988d57c53c8c6d80904764dc443e4465572b37f59b25c68eff91c765b8df453edfa60c913cee37177))
    (br 93
    (br 97
    (br 154
    (pk 7 18 0x53e7a9d4f02a644e8b71fa97208efab7efe011a6d59e5a8b4ba1037b112efe42fd65c98f5a765a695bdc6f47589c7264d7313d47c64f556e42e0dbb6fd5efd2b28a7ed0f6cb78177514d1d72e3216fc1c7aa9efd7148a328f0d00a36d908711ed40ed65bd266b71b053429e047fe32b73149ade15a3d3)
    (pk 9 30 0x26866cd4e5f7cd5e0ae36665fe94cf72684e59bf42e2686f5a05f13985ac195ac4e6b57837aac47dd8098a79606cf0d766a5bf184fe0bb51fd4f698acb4173fe55be4afe501b8c085bfac4edf9ad5e2f45948a1fe8edc56af35fa82ed88e23bf49b966b4605d5e2680506feb794c139c71aecff5578fe9a6b1a80c64da8d15bde7b839fbbb1fe4ca1a97c956472e056595ba4d1632462b03a115e8e7b82e38e41adf966b0d8a653b08ff8d259881db604cfd2b35bde31d1a3835d452cb558099c70cade9ae727efe448f8e5a55a2c14ce7f11fddce7505ebdc45305c279d032ab31738ca23dd0525b94a6db06e59c2bfa1cebe5c4c14262d11d4ede5782e023b771f99ba5382e5f558ab0555bc3483a2809b3948db47217f1fff401542eb5ad877c20ff56f26809a75c1836db31c9aa7a1b8cd6b92f8a7a86b93fe9a49a41b6dfca714e05fd4c5b4fe4d29a15d))
    (pk 9 28 0x29efe4d90726bae5312240e5314cbb73967b94c2e2ea37d996ce225079ce77767a7e6b2fabc1756615fc0266ed8d257f6809a6c1a4469a8e016dbb88e176fc1388308f66af4d3bd1e0df820d91236d35856f072994396683458ca8f06f05cef2259c60a9af8feebc650d4f1c94f5da1a7e11d1867e8ee57f76989367fdfa16d9905656d91b9cc47fd9cb30d9b616bc31a74bb07f73d39f1d753f23b8e3c1395e71c539ffaf7698b59d420b2c1b0fb35be0a36b8cff8e3bb54394f04ea673295e17143719ff26cb36dddaf474eae7af3b76c0d852bce398926652bc273b82ecba2912183451a5b0c7dd35b659f39be8c4d5786c227b4a2a3ba984148c5b5e537382637dd48e7dedb9ce38f7756d813739894ff4a2837bf134d653235d072de750375e7cf8cc4894b9d071c57a3ed5799890496a7224d65d2929d6f7f32c969a57934b4ac4bb3a786f3facd1e75c185644bb83677f104102cd4ba6b08fe269fdaeccce779097c89d3))
    (br 154
    (pk 8 27 0x190d46d731c8ecf3f41519bf9635dff260fb59fc89f89b8e352ab8d4e779b2c8dcaa237f82b8d2603ffc1beb2e56e3d51b3846ff3883b4cabf3133fd4addb7cedf8977fa119cdf6df3a6f2d58b918681376df312d484651b058b188c82865fe8b393f4f522cda2e39c46bdbb7e02ffe5caddc6376a5eedf2d178296a4bc5993f5092ab59fff388b2690af5433594f97914955fc7256499654b8fbc73c469649a692e62d63d73c846257ce4b90e3a4b92f8c8324e2c15993da2cd60e499aa4256e7b7aa2cff1e23fd409113a8fa756b197f48bd3f9)
    (br 124
    (pk 8 25 0x459de6d535674b4ab2123013976edf245feef8a648b4dea49a914e6901c1c7dd70684537bdca4143e93fd05d1131f2c022ceb3836e02937fa9ccffb725f71982fa0474e7674fdf3112694198efd6b148c8653b96b79890a5d343dce94f36eda8252e624b8ff32a6195d4cee0cffae4be3ea8a2b0d4bb5bf78884c36ba90620ecababf1d4474758f1065c714f9a5fc729e75c453d8517ce45a1106ce4aa7fb7e0267e314ff97f)
    (pk 9 24 0x32c3e65c4fa8880cdffd0d2cc9620c0e20e3c682e244f58b6fc07fe5cbb7eb37a86c34eaa67fe26d168da9a6fb58099f49a5fc036b22767269520adc062d68680316831686838e4972a81b51cd66516cb1cade7ddd8a5be0acb47b889b435beca459b514ba82b2c0874fca6b314ceb6f01cff8f1182a22d68b3239408099f1c1c5c722a8ac0706e7e03e10137f1b7cf05b073967a10dbb04cb3e5c071ab443f4b33f8ceb9cb334c69fe01cbb88ce7f01674fe06719733ccf03dd149d2fe84512e1452ff16ea792f65706970f90fcb6c3b57f1cdaaad8b93a724eb39138052f2c33bfa22470cf96e239258fe832991f3aa7883cfc749701291b567162b275a6671119d0a25e15e83615b4cff04c0bade7f0267d2cf772e4c02a7e1256595fe06fe747b893a1b32d9d884ba3cea2da60ab9223969a488be97c0b8ff88809a96bdd82139d6229f5725f26a5f2dce6b07f701c7de252418fbc1a690373f0ce7808afec2a729d9ec31614a31f53aff1782a2c06cae7f9)))))
    (br 209
    (pk 7 25 0x97008129e5b5d45ba2f7ca4dbe8b018cc8f85ee4a1ba0386cc148bf7018ccdde5929fe642d2cc0e141819cb4bf39fe352d70ea2f9251ef8dc5d3ddd9b35d69e5d0d2336fa4c3e0aa24a031abdfec59b9f0a452ad9b7db7544ee4a5a7b1a1cb138342cf)
    (br 81
    (pk 6 20 0x1c38e59762f822c5a5520d44abf0c9d8546476eddb1deab7dbdd192c0e4582a9c33df778b57f1b6a6eb7d8b96d6b9b4c4cbbec15c4cea28c778db96e0c06fc267e71155fe4b410658bd3)
    (pk 9 37 0x118da0fa75a75797c968214f82828b021d76eaf1eb2edbe52473a9f5ac4dbb596cf8f4fa473aa2ff4415326e117c9bd31059e7b38ccf36a32adee3b29df8a747d3c1adff87830fa8c527b9745b6cab04746e53252dd865a37ca4cc8d5ca5223eecb5f3515f67d26e1b3624a83508c266351d96bd443054b88edfbe59e61dc6334b9ca2199e8e3328fb8675c6b84a88f4c0632ed6f25e14129395fe0ded394eacaa10ae59a600782330a25218cbdca5eb84e3b79a69ae9e04e8f34083d904720252f50d1a9697dfe4a8b6ff094550f8dd2613d7174f771ba643525057df18d51b0fbf48e2f7ca09dcadc97199e9cbea931c7269c7ae71a1514ce1a9502a4c34859b46c41350fe58820ba66ec15f6f969a91c694b68c9aa15b38b197ea2a421a3b7c80e13a2d2e8c29aefbe1711cb66f717bb5164a4651d056681cc3b6a970763202d3157ba2ccf849407fb4b83799b9b33587213fdb7827771522720efc784e34b7be7ba7f385a3d3fcce75698a9bbce59fc8562ce75dc2cdbdd9e55909852a0ced20bd4f9cf113d10e65da6e2c4809a638f9601326985739b561c0eef)))))
  have chunk_9 : ClosedState (140 - 8) 279 (0x50000900400008000000000000000000000000, 0x208009249328200000000000000000000000000) :=
    (br 161
    (br 121
    (pk 9 33 0x54ff0dccb3c0c0e0fdaba55e1b91e782766c7fb6e9766854341a4482c613fccba54e449ba38cab616db7bd0ca5b67db71e6da7fa73a3dbaf5a68f160cd9d471a8dafb157f46c657060fa2699fe831b73b6f5c85117a09cbb6be635150912b3ec6e2a163fe5948540f2e4ea3e51833a9b0a5dae505e756f53ae5c1a87d64596c32c2b931c768f20deab29ca881e0f667d36c6a838ad45c19f56f233fc8936e41ae4b3d3771fd66af4b01c16d1c9b15236fe7eb284dcfe89075e76fb93f415c816d44f6e5059ff2faf50d166483209feb9b3258ffe965a3cfa777586c09763e0adecb3bb346d296d92e7ea7325a83bf58b6993aa75c92cfa6e6d96c6504b7a2d962bf49671e59d1066cf0baf644629e5b1ff2ea211d7ba2d9ef515c8ccf3bec8ff7bb6ca8474176dbcb795a9e749dd3224a7e50826d2947be4363525f13880b669063b03a325da7e6aba4c3a3dee375106f2bb0bac6a7725b98975106cff3b9041246eb46d9e328e0ff772dabc2f7db2d0404cadfd56996f7fc472af77f26c0745b6d7a1f3a69ec9cd081e34caee67d3faf5967fa86ef)
    (br 109
    (br 110
    (pk 9 26 0x21f878695382e7784fdcbcebadc703e9c82425a13fb30f31214b9d66b8435d301bc6243843da6cd039faa0ca9362a87d12b99fc4965143dd174906cd0395c1bc96e7137a6758dde51781749813eb71016681c16d30f90e3762ba4c16350f227154938881c87b149bbd18eb498792dc54e56e076d8693bee4eb770f5215d59b0c8717265ae0d1dbdb752ecfcfcee3ae7e961cd0e3af5d27a79633e90ee706f6dacc96c5ca0b02f26706651772ca3ee372a16f59dd1e888a9deed6b10fd96fa3db8789331954639ec29f9095c9615f89af4484547a222a07bb943706b946c829b359725d1abedb67b8dcae46e517f5996fa07fc8ef35caec2707d60de26e22f90dcab881eee079a9ac89d33b7178ca97c24fd3661fb50e05fcae49762173bad1b888d89843793f01d311b4ddc3bf98f6f842bffe0b20d9997ba33f445d639e759a8a29b2eb046553bdc6ee72a3743dac2afa44b5423a20705b4c6afb738248972a4c5c7287f229fff679ca620729058ca8c85a6e7258d43ca21747)
    (br 171
    (pk 0 0 0x0)
    (br 162
    (pk 7 23 0x3d7db83791b4d1e03c0f08064889d4b45b4d049db789f95cdb03dd03d3bbb01e62e3ae4fe43d11098f703a294ade629b3db93616e419bc6aa7e02f9a765c9f82d6f5126c9d4b71a1c4b5153b89ed9fed224a1936d31376fb9c13b5f5d677)
    (br 159
    (pk 7 23 0x3de99ac9d7dce810e6ddee5d7074e77bbcccd74b3ec3f2256f05c5954e8ecd71a6933e22b32b878ba8301e46cde3db2cd9f20fb46dc087225aeed0570f5bd9b85c182e9b11bb52dc572239dfa6239de32c49c68d4576e0b1c759bb496d78223eb3e88977)
    (br 202
    (pk 8 24 0x321e47ea2cfadef51b95cb42ba8adb7a8193f9738c57779c696a1cc227e576d913cecd2581edb31cf9efea5b3a0edefea971b9cfc19ec5d4604c54edf04c167fb5726da7ee2b959b0b8f4c71b7b8cc3ffa55258c49646f6f3f12ca8ef3260f6f4832c23bcae525a287e3ffd9a195bf9c9ffb9ce17c1309b8ef1edc6f82cf74b6caecd1514f04c0bf947b9cb505d3a23ae0d724be992d1c77bb5f45deb)
    (pk 9 29 0x11df2074e8a8242dd9edb4bb747385c23a7b6e8492ecdb2bc667d9a970f0cb44ae39cafda51297b71561304b6c2dd9e973f54c9ca1bcd5237a615f884db3dff8d4ae4b29ec22beeb90c28b3171e70793fcf8aa5f042fb331d1acf0aea45287ed77492f7601be8e3e71512ecd2aa8b4d2e02e2f776b5bac35770aee35a7b835bc2bd398ae4d615e224b7a9edda1ac72ee9db831a05cbc551cb52d3e867ac07771c4cf48349dc2c0415f8c5a1e62514d8d4e36b5cb4c88a5906027dc253b3cb51abd4ee3b7355d6c49ee5d18c2e350e07eda9d448dc42be992ca44633c3c3e76cd47ba7a8a86ed1c786df3a71ad4c203645aedda6cc322876f93d42c0595c25bb25eee096bdcdd0576d91b3704b59f150f39fb4c5567c962add76dbcede91b6478343182164b4d995c867ac2afa69cbae807e37060f48a2a35cb9692da602c26db0061e6b00e44ffd1cb5cacf7b92f749705f8803dd2245e47e6b76b835aae4fa6ebbbaca4dc0af2bf63a28a8a8db6d3010bfe52a9bb9e8b018df8c460e69f79bb704e34b38df4eeef))))))
    (br 93
    (br 110
    (pk 8 26 0x14efb1f2d72b86b2c014642351598879dc7fc10ae9ad3594e03f2ca4eec8d0d9e6b37168ac6c6dad39c0b7e1705723a7ecb1966b6c3f88546ecb15c1c4db6c8946c3e52d73b94e3503b6c3c17259ac6d73d8450ac41cf01038dac22d2a01d3f7462b9f1c823b08ebec2bb162292c098dae719526e26b3f88e1e20f4c0eef06934cd7cb7698217358fe349dceb02b5bf73d9851453eeb09ed1d6b04ae4b26c370fda785a8f2606f3694fce31dd88d48558795660bd788e0ab0acc1760bb536b764ed03caedd46ce8e9eda659b171039d617394a9a6706b34dbaddaa1d655a76b5966fed95d0ab94178f)
    (br 100
    (pk 7 20 0x1b73f072094e6a62e241a3b830795c03f6a697064183d72a1988d4dc4e8d3ce20d993f7780ee9f3f4d2391aa871b51c831ef8b8329d360f5c86cc21704bb04ee7079d2d5b00f848c57609b79a0db9c964d827315c93f4188c566a6da0806efe309b1a06f7e8de0bb9c8cfe54e228a572aef302ab11447c278ea1dc600d6cd2b305c4752b918f68472bcde239b4c2b5d9)
    (pk 9 26 0xe31fede6b7b83632847e3715bcd6b90720c0d8d46d275180ec857057b6473a06e9c83cf0c81edf3a47277114cf6dd195c652d8353fe32764538f588d2ec6396975a02f976e2ed314b9ac1b195ee078b5c5eeb29defe6b779b1141c3796fe702278d6f014720cd6eb5ca9d652e83e118b3c0aed76cc873119417076780a5d6b2dd66b4e950ddee9761334151b81be5fc7225bfe304ea283a9c32ee25ae9c7ce2d7783663432551ea8e7ad0c37b3fa6f53c790ee232a8aed659733498bad8eb832438782e15db72d9ac7f7d8ae6e0d974e3a7ca3de743bb8f0bde7e0f706972275cb7e2a4193a04f707596cc5d06ce8cbd3020dacd859f04e4b15ca1edb7e716dcb641b8c0dec98a080e72ae87b715c8f7c6d704e646e59b3e41a3c96e2542cca995cac229069b6980671c63961c75dd91afb3da00e0b8ca5cdc0d66fe69b58feb3699afdc8f31779a6e2820374e4118ea7479e1fc2e11ede06f669cb7ad9ce1399bc4b306d040d854274d9969601c170db59cfc73a69ae42a1e02e2a738c1cd3a1871f9441bfaca6c8a96dc5a73a11f65de3f91dacd9ed0addb915b821c93f070579d2a4169a1)))
    (br 102
    (pk 8 22 0x971ff598ff3f60f38cab79d61bcff6460d969c5b71e900deec1a18df046505cd6b7bde73fb974b5432cd6dc770aa38ecaccd6c49828edb3fc7208a6c9ff3e02684b7b10068e316bf3b3f5e3f81338c6f11f0484653150c1c7fc0bbfa8a3167cc21f9ebdd28f194ba3fd0db26d94e8ed974a867f0f33eda9feb39f8ddcfd361fec53fe211e7e11d622ba516a2bdc653171738395c7fc7fc1a6ed923219f8e3b6c04d1dceb78e99fae813e7ce762eb4b03c2596a5940f3cb2bfc56f1bc7fa9db71ff2ecb11ecc08a2583a2cca3dd6621b)
    (pk 9 30 0x62119de8ecf1793f8b6b8dac40e5729478680b2f64e0e379ebba6cbe92c7de52d9ac6ebe4da5943dfc3a67eb641a2dea02db3e9df2a8ff91c8f46f595c48fcfaf97fa1815e552db641db60137fb2b896fcf259f29b06cd67d53b8377993f232243c0db6db7c13d425c1647d901990af16889af046d2581e07f70db1e6207d0c91437661916c3d08538f8e433f2cf08d51db64b20cb34d8788fd6a3bfbcebc72ade8f3bf079ce0d9f38b118caa6b4fc8cf645ed40114351cd6e372a37a43a559774b04adc054373bfce7426d4e4369fe428359e996605cc26e4d92e86d97a891168dc5c7122390df7739de739ed886d26f887072a993d8b8edf80891377d5ce390d71473891c34b4f3686f12e6d8f33d081f5de3ec45e3ff282c2bec94b09bafe46d4891ccaa36be6450d7977c81c176c948dac4ddeb3fae8cf25c5e431173bdec4395d33cdc0435668f225cbbbfd)))))
    (br 121
    (br 151
    (pk 8 35 0xf7299d0db8310c1ef60730c584e8f836db3f8f40f16d915decb56e3bd472b9706cf31cfacd3fbadee2f461e958a28782fff2d9162b8dbcee1510d7d93d27e8cfeee03de945fe16a51c25eb18dacf49a2c976bd5c9b763f4111b5f2c47ca640dd94196091a2cb54e95c16527d0ce5b1fb9812c2dde98f7233b99c3c16036fd85f23572b3d447769a08cceb0d9f40e237f1ed4fd8db99c7ab27b8ee57618f)
    (br 159
    (pk 9 30 0xe27f1fdefef6da88ffff87d185e7a74f4bb63f3a7de84b95d1e099eb511dfe8f274366d9b7834e4bf560feff2f5b326c9a9bbd31df7e0d23b979ff33b04b63ab0fd33e7ee048fbe493371e8d477422deb80cd73ff3cfadffd9a6a73bb3db2941d91812ff9d5a796ab2b7ed353d79b636e75dd6446b963a21b36df866724ed794e6a66f4ce66fda7d58329ce77dcb3842b9a6732f01b7e4a7fbbc0f1ae7dad5fedd2f1aa7a219319b7cccbe7082fe215ddfa62271a3bacb3c7d97964641bd4e04bbd8fcfae60ee7257df8d5049a8d30f30ecd613ebad9ea232716dbec430d60afdf376d50ce3a6314eb5dcddcc16b95cc1a734dfd5e6c9a93ab25786d189d39192b77565b06c7af98d40796f60f4ae66f64210587c951b09b67a6dbfbb8cdec8f64c771dce6f4b26e9ba3b1ebd485dc651fd1b095b93fb7913a4f4c9d26ff9e58681e776c996e1f4c5bd1fb2ccc3dcf27e6e035ebbc3995cc3a6cb579a82bec95f3a1b06ac8ac67774b8ec9b76f3557aaf27565869e2c0d965f3613fb4d5e5be5)
    (pk 7 19 0x7c8ee5cab2b10c0da37d8779e35caeef1168dcc46c3857da89f95a91b857ca0ffb8ef63f03655ff87c8b1ca32da13de3c7794e97932124cf55e23072d92e563b3b99b3b90ccda51a3fa9dd225771ddcca739b393a733d57e1)))
    (br 177
    (br 151
    (pk 9 26 0xee971a81c678b316bb3936b4f31c463597ceb831de8633fc8ee6acbdd88c6d6ba9376fae305769bba867da9658d482b93eb8e6931fb9cd67a309b1c7763bbb0bc7c67f908e9ae8231cf4c16ee9c6386776035390686cb1dd48d43c53a903f4c33ffa746aba0efe5ef08f769a4169769eb86b2c6a1aa08658707baff67d8c9aeeedd3e80df30f9f7f23b9d82c77cb208d53503bd87b20b1feed348a43c63f2350ae9d03ad4bf057e11fc82c340693236a77e1e9ad16d3706a1b35ff8d5dab926c6454fae360ad19cebd371821f1b4c6b826b152ea9d3b440b15dbb7cc67cb02fe43e0332d48f46a41020594841a72315ffcffc9bd490c0f4996569d62a3b71eb8df421e9f29f23774e6ef5cb57c9f5182cd72d72c2ef5d13ffd34581ed617a08fbd315ca3ffad05f4e7d05b9c0794a735bace0c2e547735fd)
    (pk 9 25 0x32977b80dca4237118c8f9aa63bab6ed3780c16f7054c84d39097432adc9737cf6270f9a763a9bcd57579fff86dcd8f7a71b928c8d05486cd8ae33bff461915520cf8c7c327195eb07d09ca6e15c57dc7b48735574c7e0b728e5c6a33a04459986485bb4983c6e9d0e67efb3dc95498fce1ac6ae5d74e3eae839c69f80f52ba7a0139c99d1909482cf902193d1bbf5dce30575aa70f7dae484cfdbcd6b2b8376bac96397ac0fcb2585aba57009a9acfbfa0514130f4478d7382cd9f803c64b0b78c835c99c96fd0f3f6ca369ad1c1aa2f8c8c65727d6591e72fb31333adc6b201304abf5a7a2d01d30670def9a32865733e224b19e3ce35a7c76fce30792fa49fe582f330b0d3adf74e2383c96eb0ca339ab10db780816eb3d0f4f6465ba61afe912ee04e305167644ed71bb767b18fda8746f0ec3382fb9f879f1dbf3dc08c413ae8679f97545c66d0ceef88a4fc23afb2c9746511e898b969c626b669af82a75946719f2d0fc15959b3f012e9649facab79dd2d4310fc27e99d41))
    (pk 8 27 0x1d6a746df97776e9194eb19fd33dbf1aba4c3bdf6f609a6dfce82f4169965aa1be6c7a0233c3d9f69847f2e5330cfde423531e338d9b35c348e634f2604b3c77623686d0f05b6a1b5aa3b9c8486daf32d1ef4c66c24347202426e5558a2b4f3726539dcd4cf328207126832e33c2509bb8fc312f7698e6ec7dee5d016ba31dc67de572877680d89210fe58328ccf09019280a5c1f6787ced8f8496a5cd51ecbce3372e8f6064a821f28c7c94b446eef7290192f967df9bbce320d6f60b3e6b30e8f214eb2223472a2363f46f38f04c39db64c726b2ef3812dd05402f63e72e24f78b73e9add2647b4163a49ad0ae7c15d1ac857e31074c0c775d182dd2f6bf54cb4c0282e9e61dc65aee699e9a683b3))))
  have chunk_10 : ClosedState (140 - 8) 279 (0x50000902000008000000000000000000000000, 0x8009249f28200000000000000000000000000) :=
    (br 104
    (br 122
    (br 161
    (pk 8 22 0x33edb595ff90a8a690b126659c0b46eb33ea78b7d229e7633e8e5ad793f2ea1314f0ee4dc7dc74878bc1776a872fbad3491ca79b9de17e3ca7671f1cbb16a223db699b70e7a484d044d28e2a0e02612ad1bc2aa3f08c20b992e8dc2ec34f9a39098d5ee6d024087fe3bac09d3082be4181dd2eb714bb012168dfc33e13ae3c9b609ddb65f2d8cfc4932b24ca80bafb8ce93a75c58c9043c61328c9707b3)
    (pk 9 23 0xac422b2ec58e5ffb3e618f0a46babf703cef9f856f619d117c1e5145f671676c2ac2704dda335f2c6099610cb3e7cdb86bd25ba706a5976e9d3f69ba51c4183cf442667d74db62a72307bbceb3f97ce4350d20c7246e1d1ea723d7ddccf92eee6119323174ee90dd4fd65bddacff06355bb2d8ca9d1908e9d7c6984125b459dcec3bc5e6c75a8a7ebe1e05ce4512f0dfb5de668201e323469d7c7a471a8cd91a717d918b17ad3f765ab36eb4103e7e390cddef98a8ad3498f5e010fea4b3bf1184ee6a1de2d058e94b2c55bf6b91bd4f5f70479f0a4e8fff20f31ddcb607b1feb9859caf971b814ee824ea5fdc9d2a66cc4e95eda87d82e264343c9fa2dc5dcb183675041d98ed7775a8ed77fe381e6391d3aa1c2c3bb1cb506f50e0bb107c827731c84eca1899208ab7f8fc0a7599590c483778f2e832f138ed90623af23f4cba6d9536cf5de63))
    (br 107
    (pk 8 35 0xfe1dccec1479fcbe9dcb411594834cee3d67f65bdc9416af01bde418d56318c59674635c906af1a8d63f19d750589159d5a2d8915cb926df4bba4f63b58c568470e038b6dc26ddf3f389c834f71e1415fb8eb6fb3429de970182cb5499746a31bdd051ed729029c876e915a16a88d916f64aeac06356bbdc634122d091c1a4ac4a37363ad045456e957876e91b849d3fba55e470833aee8c1c847e1f1614a5ee465db32748e3af899aeb7f10513c99de71af5c90622fadc67e7722ceb9d1eddd4f1527e775f1fc479d0b22649c534882a28e4cbe21477bf9179b0da84449c46ce8ac37251b70a5502b399983)
    (br 102
    (br 133
    (pk 0 0 0x0)
    (br 161
    (pk 7 17 0x675130e6b38bb4e8f2da892ed0986ddb1aa2b3d8bdbe3b67acc1789fc77cb88ca8c46208efad4e2b74a9e29f8251208d528ae86acc13c58215a11752ecdf9b88fa4ce23c21605a88dcbae2597ac85b665b0a09c48518cfee33e2289ff6e0af92e068582653ca70930518fffb83c04d7c97598ac8d09927d65489)
    (br 98
    (pk 8 23 0x151fb1b7efb22ed118f91276e586d67819c38285889c271225841e62eb76afa088d8e2b02e33d183ef61a8f516580d6f614176eb847d2d7516dabccd5048f456c7f661d68214d51b5bed702f4a9ddac22b3ffc87f4620b7c2b2cb663b5d84565f4203c28bc030b9ed3782d8fc566e3b72c1485481782f8a9c8aa5b47956031bb3682c2a23d63f2915efc46d70d6f8c87a05efc14a4ad8fd8528ddf119badb7)
    (pk 8 24 0x65866f91780cd531dd65f1f28bbb2393f2091e7d651aa2dcb683cf603cdeb5d4876fbb46b3d040f2b36e4d8ec1f7bd98eac0f1f18d4c5e8c412cd82d52ca368792fc867cd1b494347a13834a6599598e4db76370ca1e4396143218c8df215496c1ae3bf0c765d98ddbe1a14be7fc6e2f2258ea474f6d72db2c8c943494c3c8e487a28654917bfc20d2ccc950895f3f88fc2ec11beed0b7178523b3e079982706fdb0143f2275b7cba4a2b7ba902956fc1308fd5bf25022b5cdbb095b8cd9b0ce82f5104edcc55243d8cc916ab6f9ea663a7a0e0985eccddf86676b3b883c8fc890517eec7c3b11796eb711991c0682377cbdc94e256e936e2fc8996209670be41a6d6b8159cdb9bfa2512b1537632c147ff99e46df825c456a4415ba7))))
    (pk 8 28 0x7e5c3e6607ccf7e208d4aa20ffe36f9f6f8637f0663e31f69ee7d471de33af2c877336607cef67f238b153d675abe48f65d478cd4e3296516df9ddc57d1a880cce03199d38df19ba58e86f6bbbc417f07984ac07e1b303d481bd08c74cc0fb34625bb867b34791c903e0a826715b0b7c8de3a0fa319fff16509457f293ba49b467156146a9929c3ceebfd7964ac108c3ccb92496719c56620fdf8c4ce9b2bd7c67cce9c4ba38cd6f15a692d94a8a19e581ccb031de144ded924270433117d6af67c534d99fda867826f84e677ca889b33b6a8b2390d8e5a9831f66540bb162459e42e2ed0d2cb5dee823b959b61e5b1794986cdf3d647e60dbf3d))))
    (br 107
    (br 133
    (pk 0 0 0x0)
    (br 161
    (pk 8 25 0x10784318e62cf7667366b361a75fdae5667d6f8ad165795373d97e5c2bdb1cd2e8437f55e9d6b925d16343e5f30d99d88567fc7230480ddb29f3a2746f138cba2c89c7f3b20d5e1fe74831d9dd1f66423ac3f3aaf9f8728cdf3bdc966db89fc591e34ae59be93a4bd14cecd87dfc74597ce2eee6824488223c14b8d55e09150d4552ecee243ca18cbe429f883468f7296dd6353aae45453df57439bb9fd2aa2d8e9755eef)
    (br 153
    (pk 8 31 0x84cc5ea9758c6a24436e740c28bc8cab25fe60537756258b46c430b253d826b9ffc674166271468b413a8a906b903d4bb641a8a475e94f315c9d420c286a94a5966eeb8828f8bb8346e357b92d78be7fc7253c55455bd5ec150c270eeb2c11dcf5f4eb00b25c19d1eabca798eb1bab0af99dd7241e68b2350d415dc778b612112a92c6ce75fb806a45828db175660826e0c13b3736714e904348a99c8ce295eee0f1f8b3772cf8c7847f6ba1ea4cc4038f756c133897390d7d2363f1557974b2ef)
    (pk 9 29 0x6e1a9ae5148f117cae7751158db61bd34f12220f1b56539869e80b72daddb9436dca1ad45c9e8bc7384e217fcc7a0859417523c6fd2ee52e57b99cb919d78572a88a3f11c8165db69fb7d84b20de5aa0a3d966d83d8fddca48906f2982845c722e557c86694af77bf8e1d041ba0ad3df310c945620e12d4c72f1075c84ea67107e5caf729fb06d311de8a750ed66393ff85c1acae9e2cdbedb05338f30564b286abc72592facdfd04a5ee70fca75878ffd22afa10fd57e0343c7b7372b8988ff3172abe5c97f7a08e662ef104c4c3a5ce461c8955834ec9772fb92f0e39fa84125c6f0ecbb7bdeae34883b1ce9148a61c35d5965dd5ee97a8da0a8310708770687a09b7668d4fe1db122b1ad787f412b8a98ee98b460330ac125515041e2afaba078db590340c8b0d17bfb5c8e3ffd878fe721ffb6098347f98a2f8bb8cf84779fbac59f5c7945c7e4485f0faf222cd81e14ee9f97cfb7575b99d6af23c284e82e99d))))
    (br 151
    (pk 8 28 0x63aaf293172956f707b7c147ab0adea18e5edaea45b50196a376fa5c14cbbbe482e57b9494507d457792237c906a2414bb6af53107f5bfc331e0eaee8c0c63d1a8a670905b54b8efd3c070f2cce8190747262cb24a621bdc8255ade36b05847a671ae593a4ebb82c5916ba67c4ec7907247a231d52c7a357712c8d4c4611bbe11af48975e613b94a5c6af725d146225bba7525b50f119b446320b161a86a1504ae3fc7753c0ef920b95ee352989554f928b5bd265db936a8f2e4a28797324978f1ec281fac771b526f723a8bd23bcaa3ba8a6774dbc538b7d)
    (br 155
    (pk 8 25 0x1c42f332ad185f3f2b9c4baa2fb95dfffda8a2ca51984dcdd84a3c112ea7b0bccd05dc1eeee29fa866760b3693458ae5d38f3a11e10f0bba367a2c218695dee672e83fac47eda7e524209616f87f8314e8c1b8fc797471cce0f5f118ea0fa7e9e22caeef1e846a20305be5ae523d7bdbb66c6e23c2ee3b7b9752c77a7f5e5799be8fc24b921b4a7ddbed29f6316ab76f720976e4039d74e7ced9d68ee0c941e9555ec174a37d)
    (br 173
    (pk 7 18 0x14d91a29d55e353addc60d38f412af31c70529a74ae2dec5bb46ee5d29e8aaf255c9f7a40aec572ee1b47db511a513a84c16346a1e050aeef9b172db4ef58aec4ba46edf323a99e37054995c47724aef2e64a081ca5411d4f68dea57a49a94e1)
    (br 161
    (pk 8 28 0x4782dd4a781cf656e3ec1354ba2b82b2c1e12c899703a9a6f578149601e3c1eff179d8779e28ce83c34f6e39b77fee97bcd567a5d5f9f03d1c5580f824d906e2cd6d9f41e3a8a60997ced7d4aa2b9261e7b7f8c19d65ae8e57f8af5e04b0e7c96342b81c4b75a8bc4897711ec11f424792fd48f3b65dfd57cdc52a99a3a8aee5976780e1ec27754bb3d3f74991eabedf5a7a9c139d08f3a534fdbe6dfac67c7483a5dd6759ee2e0c32e34578e7d1f4a7348a61975a89060b7567ebc05b3e742240f3acf327d2fa8bac3c19715151674752bbac763aa9ecf225dc073fd5ea229eeeef0659e9141e77b0a9a3d9a419d52e3aa5d89eb5165ae8645f974aaed6160a89752d185d4fc0fd6a2cf83cbe4dadecb2580eef723b86f5ef52335)
    (pk 8 35 0xf37f091c5e3d3a805773151e3b69329a7e47522f6df0bccd82fb1c5dc0b0f1a17f4f3a8ca3cbeff02f5815748fcb03ebc2f2b89b274b3848eeb6b8bc0aee2bd38fb5e64ea3dbe3d6117abc1621365912eed51b53ec2bfdee532f9755ea749dc81f1fe14eadf355ec359e0fe5bbc3565c44ffe7de6a8ba7a912ca779a74e31ecb7729cae3bf592663451dd7c755d37c1625e97d7b0ee62f97b15d9f49850ff20c87eeb2fa7545eac1cbb9082416f636f44a7593a4c82e137c1fe89dec832151777fecfb05de1648f7177387a75222b906a25f210b2768aeb7f1cffc291247bbc68576fd78777fa7e1a53d22ffcbacf97ca6c157dca31c5457f82596dd834288f3c7c99e1035f2fb77757b94f8fc759307abcba6a13a5733b2d9125a7e5)))))))
  have chunk_11 : ClosedState (140 - 8) 279 (0x50000904000008000000000000000000000000, 0x800924bf28200020000000000000000000000) :=
    (br 109
    (br 137
    (pk 7 20 0x41b3e518f6d7ec1524c153d120c9d75069d7f7fae3157f5e17b5407abeca6d69cc9fa43463ff3c7287bdcb2af29bb407edb3e2a7b320ae35147a10c9463c5b259eeecd8da9f61ea2a9cee8d9b1be68f421f8d3b81aab71b13f623f50ce131d9e47578dd9b4b)
    (br 161
    (br 97
    (br 92
    (pk 6 16 0x67cca51a1baa474be0bbacc3112984dd0ab2e07d3983d29f8ea74f7f94f21d1bcc4f4a7e0fd5c1db20d139669701618b28b6c9fbbc17af)
    (pk 9 26 0xbb9cea38ea28174748e8ea84dca53c44c4030cc5ba404328c47843c9d09b50c072e90e59c5aca338ab9d8f255418ddd47509b67474423a29d47a2d2e53c466704670d5d69c46328e6091c3c46210e0f473aa7406d3e55f14c9beb0488791d1bd4326f6d348476db3f34864c4ff0154865c3c4bb3cc9080907de61b8ce118b7404349a7d56572847cf328c0a2ccc84b740584055acf463159c58263965c0bb3e9fb19d13a1fee18916be039d20d34a9e6e804470d4642dfb07836bbdc16889720d8a888cb4a3a43f77985d957e6a86a5cf8e12ffc05de2119c0f05dcedfb10d9729ec5d82c207eda7ecfa378362c83383a3275e08e8fccab290b0565b170f88ff229b7b984e38eaef6e9c1d783547e8e707d626cbdae05abd4c0babc4df79ade6426e59d33c67b3a3c9b05dd2cfb6d42aa2c83623ff0acd3a6b8d3830267cab43014a43e0b1b8bcd8aa11d55874f29219745a6daa29cde707d69f906c5c02aea6dd7448e4ee45bad728d7c9fe9c1b08ca6945a899f2e679de651c74e80be0cea04fd559ce8ec45286a60b96553c473502f2625cff321e1df431a80b11465ebf9))
    (br 92
    (pk 9 23 0x25ce8e9d2ba6aaf6ea6f0f0aa166acbc756975ba24d37ae9efd74be08288374faf1054c5e7bcb42e49bedde028c3530a3c6a611a61337c10d4ed8f01ba9868c871076c2f4de3dc9990d49552e915191fce090d48f760d25d1a8676a09df488ea413063e749ddb11cc916352749bf75ae2f46917faa50d1e17e3f0688d704ea8b0d298dc8bc488e8748a24447ba24f04286b436d8c86b2e95437fa816fb2987867859a9bb26199bcc33ff90bb43816dd31cba530bb8215ca0497a9d18b4ba1a57da785c6edb029930474a0c0ecf2146059a884dc3af4caa3247d190e48727537b94c7465a05cebf2af1b9faa6084de09ab9c65439fefc722c3afcb54821ca323c8f6a904248f1cdbdb611c7c876780ba37cd161aaf926d2eb4d4628f77a746e6087a550bb836f3dfa88d0911515bc9b23dded72ea554e88b8f7ce08dc44e1e1ad79faa4786ac5b6a701d473ee71ab824b9d5de23af0d6cc1fedc359f889c42974eb758acc62487357053f1cc78ff371feadc043ab08e7b4843a554fd5e376ecd45d8828b4b80cb46e0f678d191f)
    (br 160
    (pk 8 18 0x2996f6b89aeea0b1b7daa29c73c73fc5ba6eb0eab5bb6ba3850f84912ad2e6e30b6fb49142484a297054617054d24ba9825ceeb516728da789742c705e72fee1beeebc308580bdd6b763ad111d145ac42f33b75b0536f91d5da61393c253645f604c14dc9b14c3e8cf5498ba3efb559ae8fcf9fc8edc25591c9b4b8a3db43abc0d2ea2f3e75e7aaad1934fc8a604d0b4d689bf7fd0a7675b6f03b01fc84bb45ed70505b0be6a23777)
    (br 167
    (br 62
    (pk 8 28 0x35d9f5f0e7836bafb8367c1eba49a6c2acca917cbbf317daf379c1b1c1733acc04717bd1e5591f9081c2d6f0fa87fb288faa5e3f5d5880e4baea9825dd389075f6d93f3d8d338e405de17e799e7dcb906a181f441f0742623bb452621e639758ea6929f58ceb303bb4652fbb8755f769da71c8eef34d2b305d3f2eadea788ed375bb79490e42e2411080ecfc13fccbbcc1390667599b74bb08b67e4fe235e2e94ca72875f3b94c5e416ba43acd3f8f29d1c038690c7abe88c43c04412f9773e749d03aca932caa33f659c50603d79c1f29260f75a4572994cb535993aba5982753c214705d9e955da72ae9443c75623aa0c0f91482be7119773b)
    (pk 8 26 0xcaeb1edb5bc170755bd33a9a4f9bb8bfd3cf5091efac63c41dbb48a673db869e16ffe2ecc5b8e16aad2668eafaadc77b77b3ff1ac17acb9ff8bef50b7bcdfa2ded8f7b7c4b88699d89c759145fcbb1892ecb84808e5de7aa5c04359a3959d78fb3aabce45a762fb54c1beab6cce84f6e4bb5e3d04478d6dc1574f3a7748a194eff27f86a43a7e531ff2e67320bec4dbbff085597728ef1a02b31c8ec3c383fd6eb7748adeb294f74f2382e749dd7c47fd8086b836bafaa477eba81eedaf04887fd6072dfc5062fade2ea7ea69a49b7169906eb137fadb0475d4edafd2ecb909de887d53db8b4e53a411d98554b8cac43b5fcf))
    (pk 8 23 0x29c55fe8759d530e78b4c537f8ff4203f5865212addcb7817559ff660599e7e01712a459a396a98212487e267edeb314f9f9080e677f817b6be65da5d9e0598297324be130f4884f8c986ad79b0e66f2ccf69ee8b784c59eced41984ab05cb41bc5d7f9db3f53866de3b67eb7af9ec831d5b6eb9541c32a7e717f90695566db94e3fd5e13b3eb7906a78652deea63a4c77854367af9b720dd653cb45f4bbac1e5ba6e207a87fa1cb0d78a3a65b7447fbec5e021a49776a6f5bc0784c397ca77274755f3f7adc4ede0ccdc8753983ce4196f25dd139c474e3a65981ddc079fc78d)))))
    (br 177
    (br 151
    (pk 8 26 0x293ab7e2302dd01868bcb56588c342a2c6e11a5869d815af5e9d3941261f8eebb2c0fa2b95188cbc21fa30a36a8c7ce70707e2cc80acb1f410dc04d4086a43d6f7594ccd07af88f4c523e8b1654b0a07f18020aeb03a6946d51aae8960dbc63d0cbaf394a7e4769b838f08fed3c65ae63b7e02e36ea5507bb4860727e1dbbaa5863ba9b4eb11d466ee8a47876e97ea3a8d06a085e6e18a08e3b5deafb31cd5dc4d26d405cd5d53a673110c9a443b7b74b2b1c757f8ce15aa33cfdddfaaf38c3dca2a26977323751568fda283f167482b948e02377cb766a71bff2a4bc78141c33ed41f8b7b7057aa5c0e368d4e50bf76371abadafdabe33867959652d71d904071a1511d9da7)
    (pk 8 20 0x7bcadc521512c3f3ea1dd2e3174c729b8d3afb4667f9ce7fea8a7e408f49f839f318efd86ebaf6e62f9d14f63e79f322180f00fff3a7b2ae3a71d28c474b03409498bde42c12a070aa8b4e63a6e15e7750be32a325bb8a4f9219edce5d7bbe6091e91c563c4aacf9746e06fbcbb36073d8868fa711a58beee03a11efa86e25fe63b85c6e7523bdcd40b260733ad79317879c6a292c1edd10dbf72a74080a43f1f6b8d5bf2d5d0bc3e9369a360a5d479d4831a9dc683e2f9aa88136686ace4dbacea1aad06aceee1dcd59acb331d43a9aae8edc8ffa1ab107d38ffc6b4e1a97d26d51c71d4ca1f1ec8f6e9da9cc88edda5b4c6ae68a2b5596ba5a797c1f5d0a0ddfa34107674a32d77057bc3e216ab366380daeee9bdef498faa5a0a722acd625ea07298b))
    (pk 8 23 0x1897b95260373b5cef64417a3cf0d024c3f463d2d5ef1d8ca10ca966c9bc8cee1a0410d1b1f8da61dba0305624b408adf88cc5ca0b28ae9354d4775a0d5dce38139b1671fe7b345173c15de679929e3c35d3156058168d26e31a32daa767b9f23f9e0fa10ed9ef996a41fa921545fc19a606c7bb851df9a3a42937fcd9ad3515263be443e6a33e6c466436836f1a3053166c643dec050da125aa29ab95a6af36d40862db1db6a53578e3a5d1e6bce8202812474e3e02bd9ab4c33ce539fa0ff38ab75325504eedfb95ae52c4a454ebdd378e4b4ab01b751e499961c24e55052a195bc7cb4a5a6772087821fbc463e7c9a96904970ae5020a82809b4691e83b3))))
    (br 102
    (pk 9 30 0x2a9a895e8f11f88ffdc71d97d2f7194170feb91c625e542a317f98c33f215a1855099b616e525ece484dabf9d454791809e38ca4b3f91d4ea3c401939a7509263e3a619ac823f34dd3f5ca49fd79d788297d9f157d80ca63331879ab0c629dab3ec1a2a7bc5d11c73fc621718ba944ebc42afe3ac7823a0b82d16ba3561f24239505f940f4224f10163f36f66478c79a59fd5a356017ae545e0307c90502e630131d9a5f2cec88b2157be5b638ffacf31cbe336681cba02b36fc0a9c714d44937fd7447e78e0fe27dfb987478b4bb43fe9ab1f3fbb26397e4aac0d2e93f5a625995ecf82c69eeff50e420a5a530266301f08baa77ffd0cad592ca7d92f8ccec6ac1fe7edb71222a77382ec557cca8bff4d58173563e7e87b8cbe12657f59e975991f97d9aed03a8d7857640724b24b3706d9fffd47a2c71c963d2caed15783d1105dd2334fd668277)
    (br 98
    (pk 2 2 0x17cc641)
    (br 92
    (pk 0 0 0x0)
    (br 101
    (pk 5 16 0x3579e356cfe863fde2e561598d46ad1908f4ac82698d53808ccdb5f)
    (br 159
    (pk 4 12 0x2be4b94968dfe9fcbe3bdfe3d29a7e33)
    (br 155
    (pk 5 20 0xeb92c89d4a4bbf29720dba9f90ba5ef498c68f25b1174dc319d91b08c6cc040ee5)
    (br 110
    (br 137
    (pk 6 22 0x2a1592b4ad9ec4ec747a6aac6f53d886c232cd868c6ddb051e67217f8579c5228dba6716950dfb)
    (br 95
    (pk 4 10 0x196b31a8c51ff166b9c9b50cfe8f)
    (br 177
    (pk 6 29 0x20d431976abcf68f5db8b4ec1774a456edba675e9c8a23b7bdd2b4ac397f9378d0dd37f38b46424a237024de5b66039665764b331c9078573d1b)
    (pk 9 27 0xadba04dce06f23a750c46c46c86a4c17d5f65315a5c1c5323bf94380aba6bca7a9763c074214d69e8b73a7e418ff85d886a8a311dff2a20bba8b2ba9c762291147194419d6cc77fb9cb1e18a3f17bdc328ccaa9bcce17f2be4a216dd622a6c7f9f3f23945a6ccec4354483383a748e91104c422a98e38474176229169a51f8ff9d4ca3bd115aeba16a6f643fed95a3e4c48f835d7bb77ac72e78dad10d46f73395b99f1645a11190bdd825617797ff168685837a45a04bbef4cf2ca85fe7b8a6160bb9df229215d3bc080df448d168f0d0fcb874c877781373a5c1c6badb3a182db36ea89750981702e71f94e5477c81c16fe54068bca46ad705e7b64355bc40b966a334b5d43ae8ff8d8ea5de7383eb126bc35b22f75a36e70a7f026a18425af7cf46c67847de6cb5364516c434dd477799167fcc5a0e64b8886dae78694a2c970b8d4cf62feedd86a14163bf64bc4b8b509c910dbbb306b1d49059ce9242c75c2f7f2a0acff7387ff13271af47c9026218e7e27ffb8ff0aa1a36d9ed2bcb452ff6ba3d1b7382dba7791f3427ea6cdbacb20d9b057b8bcef0145766b41bc652ccbaff33d6652420b0517e44522f23c6c47e729a861e63))))
    (pk 8 22 0x17c02e2a2b48cc52e2d778ef57bfd3f3df9d1e5229702ed5ca954ff4fc8c692e5b8438d7cbb652a95609d9f73a7f665107badb6f960847521c0609dce04d34b9574a8ec778ef1deb45a7fa5cef92a26463631236be88bad743d878f7e0cc414ef10dff9be200cffe2923ff66755bcba349c71f813669671e3af381a5aa3c516b2b3e8d8f51efe599c64c9514b99d8fd891fecab4b3c886a7ffcccb21b5d1b479c58267778ef33e7c4dbadc180d746264f3950a44bb1b3f9d4c5257c7b9debe4317d687f444b455348475d6a1f8bab3ad9b1f8bf9a3bcf51ee7fb3187f97cab054aa9fbd456e712acb80a7edb1c82c59081be89550e6e33)))))))))
  have chunk_12 : ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x800924ff28200020000000000000000000000) :=
    (br 124
    (br 109
    (br 110
    (br 102
    (pk 6 18 0x92a2cd1b4c516a194feb8f6792d45d745bedf25373b7e09dd6c2c167988781e944250faca93f24f692a2c8fca60afb157ca6c30ec247e44ef97d87a2ddaa28894cc5d76650d83)
    (br 127
    (pk 8 25 0x1979649d6d76d41649e50f23f096c8b04b72cd7230f7ad0c5cbab769bc8405de084fad37117c982889b40a433e77c936e82c8fdbe549492a450f24422dc34c887a22df3be696eddb8cb9c824d99c6a83cebdf37f9d724dc99d3f5c84e38229728124fb892373c6d20c432486ad257a80e32a296acc9213b8b1710d9e6ab05ea3692809068fb47a0a83c1703837bb649da96c11d78bd5ce4ac403e4dda67a34dee212c3d43769d7bac40f0712d8712f26d748a0b0d26a230911d4ac9a6f0fa36a1d6560827246d6d5ea01f246e9636aca59706db7bdc4ab151ebd4c9848df6149204cf1a4af63b4244461e0bb95bf27249366b93b4ca368a927ac4353)
    (pk 9 26 0x1561938e36871f08131a9438f9434d9849635598861fd7388e46d458280a3136ce599e9da04f04077792496c41f12f2f83df0fa6f0550155114f1c651eee545048c95c96b3e3dd15c1a10e6ecc1b83c7e24e5eef69db917d9f614924951518bcc466a73e12363e49c899bbab29eafc93f61e614dec7f4326f0bcf2d917da9e291ab74ef7dfc80f3563d64a258a5112e72e48a1c92132523f7dbe5c1a6c3172b7e0327ac0a026be591c5925964985779b625850d45b2d09430ab0aeb4d9d40bbae560ca8a2a976d6132d5ba24a6dce3109ca2f4f0ecd4098aa3ceaa188f7fac75b75073637e4811bf119a4920ee481e35b503e2dba955ef1b4f77204c93ae2b962188c72df209086a8bf8e231ef2e2c4d95010e71f94f779110689b0f74feb02602e1cb51b30f5bac1e980592df9192aa4a6c9260e4caacc820f53)))
    (br 102
    (pk 9 26 0x671afc660a98e391e4b6df694a8976fd6067cd88a5a474238f74fed026be4798e9804f04a67c729e32d16494547b8f9cb78351662cf30492be8fb4a5d64dd386e5be2d296f60951d6539238ee31832413216685cc10a6ce1a33e586fceddbac532a4272488ad30ac9d7a6287eb526d52d0c53b9cc70985ec966619866c13041cc4be73c441feb2925e1df896444cb2b244b456fdae014ca668c2cc4548a65904c92a2be3bac3c00c3ca625ed94f67d21d9aa278edf1fedbe376a9c1747897d2d392eb19b6e538df9ae9e53deac17396f460b8edd21cbe25b0ea2104278f14e9c8f6a83cc649274c941ab2dff103e03e0b8997a6a2eb9224dd66a9932c0beda6195a608d74a456d518da1b8ed8f1116776a5c94870687e8a03ad75814a6eba1917a7844b1edf9c16559fe7de9b3f24b2a47b39d9d16d32d75b8b1b334c2b2583)
    (br 127
    (pk 6 16 0x1d651705be29f06523a9061391f9ae0c1e33f3b3662e2fae2bb77d3883a865f65db3cc48f2ab953258d490e0fc1923d)
    (br 88
    (pk 5 16 0x11eea5c8feb5174f0262bc60f33a86307a61ee58ea96b971)
    (br 86
    (pk 8 32 0x79165438c3ccb36fb01acfa471878106fc67792f75be03c5622a2b7c28c2dba253dae3b611a908ae503a348e9d3da25c780fe350edba29d4c3f238f820bae649bfa1a9c7ae26706f88e92e4acaa283df2369648fd23aa1c171970588aa1b899cea38f6f104b43ef71f4ef20a36f99866f905314bf0624a8a540e623690566f94bacacfb899cebce19f47a482bea5c93c4c2ce355c92d451a9fac3ab75f2a23549259560cab)
    (pk 9 28 0xffc22cb78f09aa55b3dce32f5410f908a984ea16ec7485892d35416fb67cb2d3461560c46ef34c46df96e1f92588cd5ee69b09de6ab9c34bddca4b23cb0eb8596421da6698e5306eae730a556ee9bff92215ca096fb31073c75df876197537d04f6091dbdc3ec3f10dd73dbf2ca0403166fdf666422977a310666b3b6a7798a9dcecf2cb8c6d6fcc19dbbe811bbcd1f85f56616eb79ed163ee590956ea2557559e9a88d24f134c6250caaca8ba2b8868788318320f0a89e984c1a58d7ac0c2fb25bacf75211b47a718f466a1a0be4a7ac8f5cd9b7e1db9d641b7e7b1567db677b8ceb8b7d46a2e2c133ba4946a6452c61eb6987891d332325a89d494ce9b9a422d068ab34926ccb19bde7b297bb3dc6779a6c18b96792e97d136961e9a9852b837c86e9286b098a5f4dc6fa0f62292dd2c12a19a2d25185))))))
    (br 155
    (pk 5 16 0x274a1c970eb19b612e254ac8303808edda778f56667a3)
    (br 110
    (br 95
    (pk 5 20 0x4beed35c9fe32b1e17bd9e59e53bcfed77c99c6d4ea8af59642b3)
    (br 133
    (pk 7 20 0x93d69bd4362e322adde2183dda4a1f13b2ea4926de99d937b4d240855cbee72b4f09a6630ebca422af78866f0f956c5c421f25dd8b7d41f970787fe4dfc1d5094bd58bbc64711b86a879ea4465ef7a96a7b46c56637f8e5ed679fc4305351de617ab1dd)
    (br 153
    (pk 8 25 0x4b93a39d854bdf766b20ca215b9d4339c565585b0e5c9196a5ef7b6656e23b06f6092948d57a429f92709ac835a2ddd277360b726c1ff303fc459a4ceb176124d6a5dba4a5264d74ea4878911294fcce37a1268d99ad8b948917cd7ad53ad068c49cec6c3205cffceb8310c1ea182ca7ac629c7453bb30ee987361a41e78597b75c0ba3253a911449c94e9ad727f52ff0ca863510d965219d76ed72544d8ffcb24c4429cb3a3a8da6f5caf456dd50d165302642c2e72f4af597a71ed9d057967f87966b2c42b50e59b13fdd5be68db1fb35ce4a8f594434e856b22ba667949962b3fe86e71ffa6ef)
    (pk 8 23 0x7294c36e968f6c816fe65a1309304dc19fc7e76ef4f3b3950ed9aa49b97093af8e6dc2dc1b3c1e7521319467d975827383e51ad38eb9d0d6cbc4e56b395063099f539d070a19f1dfdd67fe740e2b21611c720dca355a7794e35624783f4c20d9ec23abfd96c4a5b2316b7fe057ca5163d628b177856a416cb0da7ff2edd1b431fe3bccbd7210b76ed845a0ba87d6a2cfb10d22f94ce0b4d8cb3bc778515b7d1ed7a1a30f5eb293abb6f2a5df61f6b9ac9b3bc5b96044d2ea38e3bee4a60e287d6cb51434948df29f5bfe070273a5c9de23f0ac2351bb5c55a91098d109ffe464ee58c77c167df281e4c14c2c179d0fae40e36ff677bf95))))
    (pk 8 29 0x124e716f078ec34dbd192db445d218d11109f592b7d16e5154ff897215ac33f5a6c426e0ecacd8eafa1116eb0969092bdd9bf6d6b26259eca8614bac9343b3e7f98d160adf66ce8e271b32367d9bd6e92fa22db3fc08a28cfee53d636a8b887df24a318d4098df67759b70d4594908ac6301eff754eb59ea5f4ef1b65830b3eb73972e7a3272c9d719f597d26aa86b2a3d72a1c8363f31cff668d7449de7319c588a3ca545288851ad367d90dbe3581c11fe60dde3e5b29d3acd5aec174a3d9663852e42413d0bd4a2f507ea1f04e67cab06b28c1cfcc3b51b5823dd83a205425176442ef4798b883eb29d1ab2d2e464133))))
    (br 153
    (br 137
    (pk 6 12 0x24a51d809bf9a86a84c27edd3ad70ca8c2b320290a52a1299dd0ab5cee1583d1e71c8f9d33b7597bb)
    (br 133
    (pk 6 17 0x375ce85ef6bbd5852e6e3a8a95ff8c9dc7b1596add0563f10b177e78a5ae9310c65ef6e9371b10d221ef56291b9ec66743d35)
    (br 77
    (pk 7 23 0xce5394e1c85119949b3e26747dadb3fe7fe24311066ce870e655166b5368173d3dc7a37dd172a79f5de134a3909f43f9e942a0ae7c87490de23bb42d78d9c6c1e193b91a4ba9f31b9ae8246dd0b19d888d97909fd96f6e2b4b82d243496864bf568f)
    (pk 9 28 0x2cded821992290fc6c9ff49baab2cf8333e5510cce2903f3d4e249b54fb52fee29ce927c192bf2f1a5a8675c328c0a176665b57b766caddba8db5c0a8d2eddb830595814d788b32ccda9542649c6c521724b54551bbe29f91c3ad99966d1bc7e06aca9d3a99d2ef79fc2b2f290591d98d7342f6b927ee53f31674ec123217a94f2fd589d3716ad749659491d98ac6aee6692649fbd9976e0f53d9b1bb2f2361212966c434758d8fc0993a19b37775617906364ed0ce40a7a07a5fc414194752a190bab778b2c6d9ef55399c8aabb728a231788653667683fadba3ae9e74a720c6c88ddb8a482d7771dc72567b9ee46dad9cfca67065405d9d2e9f83dde35e235ddcf477f56c453b4cdd2377152d7887bc194e771a4ee3f29f04cfa18fa6b498ab154098ee1ec59a08fe6dd88a9c82e1cb56ba8642ef1aa51c4dc7b8d66e9c8def2ac8d9d90443253bc7a3566b838f1bb49b346c1e176f6e77a552081e8f6b93642c28ea18f4e295d5a7e83))))
    (br 137
    (pk 7 25 0x2913ed4e70e727b36a0723a914ea9c83dd913a5478c91ec4d5461a6fe583b128860bfb469328bbef91dfa780b775207ddb81ee1f2d1ee625e51be179c988c2d698b940f240720c84a88ca283b3dca1a88f3821bb9ac933b2216e9bd43678cac62f6edca7d0588652f5659ed3a2add2d0d2537)
    (br 133
    (pk 8 23 0x86df3d86808951da67750c67a561348a21a6f2ad4bdeeac6ef54b894b57792f240e1524cbc6ceb353dc4330ba94f287a646ec97ccab1dbde3225c33a6fb0bb4340407b0fd9e21eba515bdc4aa44a14b93d06c91dfba15310a7dd37becab522593bcc528c47c344558f18ee922c99324a4c0763f2a2f312ac560add1b94ce92422ac90fb0964b542fe0564c0ef603c963f0525d89d2a2ac87aedf78866f35309852f2ad)
    (br 95
    (pk 2 1 0xeee9)
    (br 109
    (br 161
    (br 159
    (pk 8 25 0xeaed933bd2c934d93bd2e73b9ac9353394ca02a4e5cdf9d0b07d89264ef5b71ebcede0ced7d0780dcb9d03fb45efb239de7735bad113ed14831ca7bb0c99dedd897be329080baad3ccdabc6521fa860b89748b3cc6740f4181bcc0b7299d9e449067ea83527378f6975a37e911896232fff3d9a67f13ff43f12e3c0f418ca6f989ff85b8a765cfb051882f7c65672248d83d8b82dba75b7fed37f2a31b6cf4ba3f928a6dc996b748c621e8f32ccaf918ab7b9)
    (pk 9 28 0x16625cde49c783f1b7b700fbc373523182026cb4187a3c7b1da7596c5fb5ba2ab43bdf7c8db969aa9d1db87c7799baa2bad72cb77bdbb53ac43394bb5ae2ecd50fa763c5bc584c21f46d9e6e7ffef16d99c4ec3702012961c7791fc86e0a0b6e399c5aab3bbe404d42d65d0eddfbcb835c16db7def65d95b93a72b2a3c5a3ecd20d84c14b8388fb477fc926976e3a3d9c073b2870ffb87b350dce5be9dcd9be050861ecc723510fd8bb88e4ab579c6cc3892764399b09236db7cf65a3442b34e9b8f2eed627535b6c65678c5dd51386966161df11371107256f6687e4ff36371cee5c47eb4b0d7971da5b0e38a35a1944984e90ecee7217488ce63c4b1bacfff1668c472ecd93f1f6f96bd88d3f19484b566fbfe38161268f28e8d0b339185dcb985502f0b6c230b3924f36fe395b816b487343b231d4479d026fb4b2173a3c1ca2bb52eb3037b128a960723cca71e700e7236e44bb3908e534f48add7c825892b75986bff08554e8174fede605d940b5a8f2a4499))
    (pk 7 19 0x1a9661a1a978502a53ab5c7b020110fdca43e43cd43edf0d016a8cea2b053af7252d0e42a32cccb0a52024af7ddef96a47251b814d44161dea026ef58831a81d3f6ba5d3ab5f2f729fb3de3d51abc052cc81ea2b7c93b90d426983e96237a8dd96239f81d9b67883be524a5c9abb90b058804d6eb8f15))
    (pk 8 26 0xf72e84c8f0b22497e5311ab6e0720c2cdec7b9d3249ffedbb094c9b2598bde5d3f1fc7324ed15859e9f8f834ac6b651edde33d6acd5b80bce86d9f80f1e4bf29062cb1e41a37ed4fa0bb6219461ffa58d59483b316bbc8fe0cb2ab7e9097f765fff8223ccf2d4db946a1af79728b3a7f3831b48ee508fc1cd2b79a744df58d5ef6550aa30427073dd2f891ecb62e65e125c24162e3906cf3bc09d60ba7e25d6f067d5c9138dc8e55089e5cc48905b091b04eae0dca0241b38b5081914e3d9e12e7e75eb9d7066704ccf77b89c8c45a97b2ae53f4790b04ce024192d851b03a9ce3ca9d15613fc83715bbbf3c96c4bff714b9cbb533d192e051e1ab3e7)))))))
  exact ⟨chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5, chunk_6, chunk_7, chunk_8, chunk_9, chunk_10, chunk_11, chunk_12⟩

private theorem chunk_0 : ClosedState (140 - 8) 279 (0x50000902000200000000000000000000000000, 0x800800925da08000000000000000000000000000) := chunks0.1
private theorem chunk_1 : ClosedState (140 - 8) 279 (0x50000900020200000000000000000000000000, 0x800924fa08000000000000000000000000000) := chunks0.2.1
private theorem chunk_2 : ClosedState (140 - 8) 279 (0x50000900100200000000000000000000000000, 0x802924fa28000000000000000000000000000) := chunks0.2.2.1
private theorem chunk_3 : ClosedState (140 - 8) 279 (0x50000900080200000000000000000000000000, 0x20800b24fb28000000000000000000000000000) := chunks0.2.2.2.1
private theorem chunk_4 : ClosedState (140 - 8) 279 (0x50000910000200000000000000000000000000, 0x800924fbac010000000000000000000000000) := chunks0.2.2.2.2.1
private theorem chunk_5 : ClosedState (140 - 8) 279 (0x50000900000200000000000000000000000000, 0x800924fba8010000000000000000000000000) := chunks0.2.2.2.2.2.1
private theorem chunk_6 : ClosedState (140 - 8) 279 (0x50000900000200000000000000000000000000, 0x800924fa08000000000000000000000000000) := chunks0.2.2.2.2.2.2.1
private theorem chunk_7 : ClosedState (140 - 8) 279 (0x50000900020008000000000000000000000000, 0x800808029249208200000000000000000000000000) := chunks0.2.2.2.2.2.2.2.1
private theorem chunk_8 : ClosedState (140 - 8) 279 (0x50000900100008000000000000000000000000, 0x208029249228200000000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.1
private theorem chunk_9 : ClosedState (140 - 8) 279 (0x50000900400008000000000000000000000000, 0x208009249328200000000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.2.1
private theorem chunk_10 : ClosedState (140 - 8) 279 (0x50000902000008000000000000000000000000, 0x8009249f28200000000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_11 : ClosedState (140 - 8) 279 (0x50000904000008000000000000000000000000, 0x800924bf28200020000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_12 : ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x800924ff28200020000000000000000000000) := chunks0.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks1 :
    (ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x8009249328200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x8009249208200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8050000902000040000000000000000000000000, 0x20008009249a0820c000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8050000902000040000000000000000000000000, 0x8009249208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8050000900020040000000000000000000000000, 0x800924b208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8050000900000040000000000000000000000000, 0x220800924b228208800000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x250000900800040000000000000000000000000, 0x8008009249208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x250000900000040000000000000000000000000, 0x800800b259a08208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8000050000900000040000000000000000000000000, 0x108208009259a08208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8000050000900000040000000000000000000000000, 0x8208009249208208000000000000000000000000)) := by
  have chunk_13 : ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x8009249328200000000000000000000000000) :=
    (br 118
    (br 153
    (br 101
    (pk 8 23 0x2349d9649c9b5bf89744671e747b958bdffa36cf7d8d706233ec64ac837185647c1ad16c03e3778775a677195c4da4e1b06653c4cfce15b8c160d9e9966a08f3cef4e5a4dae471cc19fb348373bff2270ccacf61a3dc24e99f4c77645898273b384332d4bdef79fbff4ebab32caec5d4e55b0568eec3a2d196c772330e5b293d8b7ecbad9198b63319f2dcf4f84535e63bde8c1fb192b0f9e17db8d69746ac7408af727548e3b8315dce7bffe2d5b7f0c9d6bd73a32ac823514e5eecc88eeb5bb15ff433b6ddc83a63db3)
    (br 110
    (pk 9 29 0x5e924652d735bb572596f4e34e53f5b082c6a5e7f8275382c94847b1592a30262cb254446a4d78d9524e12e72d9f69b1388ae252b610ac64834455e59c74c842b371aad0ac7fc94bb6acb11e379b668e22b959fec122761659746adb24b3ca7a2c48e492ff61621e679c4e5b50e5fe9fa0c6267bacb43cfabd4aaa7195bf6150ddc2a71150ab118c9249b926a416314a35612ee7f38305bfd72dcf749fd1b3eaca57ab0f64af9d8d2ecfb9c92548cfb168f1485292ff3d8d73d962b3366d69d68ff5ea0c52721695d97169547ff3997436147bab3b248a3962f3ebb476658d4aeb4e1dfe8f738d33db2b935886ffd9f29699635a32b0a9d9604c5a34fea19f687077fb81e57e24121290ef2bbae4c83669ee63ce3b9ab154650b95bc72d84f42da70ac93594506c7492c4ffabc8fd727d0ae15e4cb9979a512443d0f34ddc2bb22eeeccb41b3)
    (br 107
    (pk 8 23 0x1194868d406ff159c62c342b6abb8dd9ab2e363fd6c032a5d08e371ac2a2b1b1247ee251b546c3fef1d06bbbc7e3b8af561a87b8de241316123627ed68f73ddfe3ff5c0f1a8d94882ba0d5a1e98969af17579b0cb1e03c8263f63e39823dfb33d16d516dda4e515d63f57d99b67733e68a41ab333966729d5bcdb425d3e6a48c378d967d5fd87adb7738c5f388c85eac4bab5e9052ea2239fe8d8d288ad9873d22d52f5e16958b0a98acf9c03dec9b5bc8e777394fe25d02632accb73a45b6a219d59c9e482b493fb6a5231cb8d944691fa3c2b712da4e67209ed258965856c432d1033899d185a9ca5d4572019dd88a3d2d9368f73b171bfc3d0f40fab00d745946a4919490b2dd5b128b315aef)
    (br 102
    (br 121
    (pk 8 28 0x7a552cbeab7bb94f5146667609b60de714161d936c1ecd3d12a90ac2bdb659b846c1645bf514f6e57c58fca794d0c0f7fc51479f11db67f159ff768df959e99fac377b68c6e6d8dcbd82cfb7e8f0d293fe930c8695b08aff608f6ddc9fecb1fa3d82926502bbfedb6413184f5b2138e2a513916d9b328a75c96443d52c2a19b2e23dcdf70579f871f7314595ca58fccd781e71d9252a3b8ad381b6bd1d1631c132f3e8f19faccbd93b9d67a1b)
    (br 97
    (pk 8 19 0x33ffc797375392b2c856dbb3f458cc47a765bac3667711637fcd60bf38ff93629d1c0554dd79aca76765badc75ca71bd7bfb899d7a6b75b6d1e05f3e5d24471c3642db33b8856947f6b1fe6e33658969cba16609ff328b4c10db9c56cbb78576db894e7fe75bc17758b1eb949194f214923f46c168e06cdc0dad09b0dbad09d0c470d0c93623a9e33f3857e211c3684c0b227c111c1b65b9cde7e23f27e34b2245548ea8a4759576eef345a860d8ae677fc3c73d991b114b494565192e91b8363371622cd45b7827ad3b1f8a4a257cf29ec63371376c4c1c881e1bd9)
    (pk 9 35 0x136ed53b34ceeb1c9756f3b41ef71796acd238a7d3f12277f96f0b2f19f82e26e870f2d2b3b5fc9f9e94ece33e11c43c173f975dbd613fc13fbfcceff908ff1e86c0e67e0f6682c2ba72147af163a74fcca0acffa7c7e75dead93f15f6c2bc582d96aca0b94f6ed278a8702642562f4b58e8f52e8da8723b3f8ac6331a71c7ec2ed33837b260f194e157e2b36c2ca4edcb1ff8eb7789dafe955d58cca788c959cd98b6119415d0e9d8fe7ee35bddc6eb2d75ef7cdf6a1d9a3d17928f6fc4a7f749359ddff95b08568ce26e420df38839f09f9139ffc44fdfecf90b3d16a79ff0f07a64272bc13359c69c9f85ce2ba328721b0af7f8acca2db78fdcec43257c92e9058fc1660d39694fc38177385d99cf6525dd727f9673bb8ff0dd999f06ce2e30b731194fe11d459ae9db6e7286ef1e1dcacba5af733fce4127edb9257984e6da228ed15d38ca0bb6fe653a4f1210adac1b05ea4598cb4eee3bf399f930bd5e44e0b909a4ca5fdd6768bdcfb63043688a6bd0ee34667dc4ae293ad4edb770366502f91148cab64fd82a1e862d8c86fbb8dfe6da6f2cc0dae76f116f77a71ddfe599686dc7960cacee329e7f5147fb59099b743b0477a719b8fdd1)))
    (pk 8 34 0x7fe03d1c179d6a58929b55bc45ad782ce266ed0ab3857ab4603ca82d2f665b1db4b7ad5195e560305b09b88ce88dfbacab8854cd462c34a20b67ca576eb18da643584b59a6224ebb79fd124a0c2a6506f0f5bc175e864c56c19af3318f9b16f1142aef2cdda93ed9ddd67b8b524ab58d34a30561f7a09c62ee49cda4bad59a35e2309549d9cae2315c0cd996db68decfe0bac84c0dd78cca9f78c2ae38f0ae2993b88ee521bc6d1df7a8f06cf4eb71936598f452c22a710de06bd718786d915bb2cee4679bc4d84187b8d726705d8d10769a47abd71bac6eb58ebff05a474174de66158cd66e305dbc3d24ece03d738e229c5f41eada4fda63f6b8b39a54f312885cff8ff9e867c6b93e857edc1cb)))))
    chunk_9)
    (br 119
    (br 104
    (br 133
    (pk 3 5 0xabf1cbdc630aaf)
    (br 95
    (pk 5 14 0x44ee91aa08ba1f2b8533a561a98c5d332728d9ae4b5c6bd01)
    (br 81
    (pk 7 27 0x3282972326cae09dda41b6acb3b9b762282eb9299046d9220f5a75c6bd0a3241ee1c9707e22e3a5502b9265890bb3d9b493f28f6d4953a5432eb12241a4969042b45f2e34ed98891542715167104ee0ae4d9f46d24fd6b7ba4ee332b2306f20f1210df95e4ece155a19ce856462b662307291bd71c58bda729e2cc659)
    (pk 9 26 0x9d2751846b20f948cecc8e93847a20b35c5e53ca4570563fb349c8fda950a54e379fa8d798c192adb91fd2066764e47a8e095e66b920c724767927465abd411ecaca288cf7d64a52b2f12bc1c464136e36ba4b2095e968ac768451714693038ad67bf08ca299a5c844e848ae44b3771073e0a99efca42b98e4e37d9f2c9d2b2ca0ee35e96c58081659a74e267eb05c9c6f82e7fcef2901aca0acb1b508d132eebc9d939dc8304d3853819695c1c897194e15c17b7f3ccb12520207658640e4b0336e9d4720ce31603a75edd229068bb32bd0823b367996fcc61c51c63328b479c80f2a80ee29548345fc9b746f3fedfade38e4dabc0ee0f0534b8c96571b406426e303a3792d349482b2c9b5bc3cb7abc65422ae40bf1222906449df4453ce853cbc075e57a1305224e20e7a9120b3eadf666098d1f652a4ea3d169fb8dec9))))
    (br 162
    (pk 8 32 0x1c62902a6415182a3a8ccc976ccce6aacabd5a1da875223299387bb3233aac98cebdf03d9531992ceb8335a371db7fde2b21010631b702dd4ffade3ffd6e52133153d11efa4a8564ea1c93b38ceff92cf8adaea1c1e52773fcb48476e39fa9dd6752b77a8ff8f0653fc1758cd2e4290e6dc2ee888f92b615024b0716f2add43e628f63f22750e0adf213d919053f1d9754e93863338b1aeff3d144c65907f98e9e7e2903f5909664292a79386349c5b2c96bfc7a43ae49f7c93c58f59395808c7e634bed9d0ed4fce71a0dc4eb199ddcefa35)
    (br 102
    (br 133
    (pk 6 22 0x2a5b195451c76ed0d160bca15d7038a5ddbe9302b59aeea514cc7aeb14876146aad6e98c2a150a7b3aa5c2affaf14b5d2c4b29d432d36b351e53bfd3f33c9)
    (br 153
    (pk 8 22 0x116a20defb2d0075e57a92a7d9d883ce773dc54cceb19ac94e2a942a5e99b58b28f45b9cd684520f9d64e8d96bed1e6249ae8cc0ad7252d24ea4a839af6714f39f7b50a944cf4e065499e892b9c53662f53c5267b1b8c93b13076ae9cf03e0f8cdee9d640f99abcaf9219525adaa9c2bce3dac9459c52ba63d653bba3124a8bca48c05d999daef55db91ebd5382e2b27199d4336202d05ae33cb98aedeca4a7ad221557a7e8cc8a5ae939e9d5e085350cfff5943b7b745e5d209291b1fb8c1650dbaed75608b67fcb3377e7da467515af14bb4ee333e3abe9e886ba957bff1980ceaa1e882b5bfc7bd1179056349cfc16f54b948172cebc66752a626cadf992cd68ff599d93fa1dd20ac9c825a3b1951e338b37e336260ae8579cb257)
    (br 77
    (pk 0 0 0x0)
    (br 101
    (pk 2 2 0xea6725)
    (br 174
    (pk 5 15 0x28715b1fabdd245a120b777e61d9e05316564121dfd16d414ff19)
    (br 89
    (pk 5 16 0xa91e0a555eb34b9ea563b0abfd1bcce7592654493a091e05bf)
    (br 173
    (pk 7 28 0x25cac5131749adae6a8097b5e759155d39f4fcac01762eae52bc488e3d51cad9f26e9e491950c455efcee565a32312b9ec766b22701538f8572b7538acc39adbfb32e82b23b2957550c1232313b013d8b8ee9e45536e09d6615e3f668daa74fc1c598aa33324936b7bb5c677293dbe4c429d2754101e3cce3d)
    (pk 9 26 0x421d66f5178e38082775a317b65515bc510b847935be9caca2df990ccb91f8da568deda8283ca75e4fc0bd1079476a72512895f5805d225696192995611cd6df749f555e14cc9ad7ab525e08570252eb46053a2392b0b715d668885c96058094b9905cf6a72b07ba4addb5017a811565af6dca864a6239574b8c1eeb074782b67bacc817a20ecab0aa11920d11b59abd5dbba4a68ca1d2dd4b2a89492dbe888a60eed50eba24e7e390160bfc7c82147b28ddbe15d6d6e9fe6f918dd897bad4f6526415c1e3ca82750e3b444baeb0ad9a9d3f622bc652e4232bac968d9c8f1ec46df1b57a217f9b77ce3c89c92b363f6f8ac4646f0bd16d5ae7f9575089cacfc75d99d5be2342e95945ecf9986fbac7a08ff671e89fd1436edfa5e891f83ca644ebd2b5e4fc9219996fc1e5582bd208a2dfb6a4dba4aaccee413167fac7a67cf089d447c5192332b4f27))))))))
    (pk 8 31 0x18312ed51972bdc1edda191d831fe1230604729fb6ab472b06fa6b20d6506abbaca0439065d30edabde7b5ac456c15149c84711d689bbe507b5d3f38d0cab8c765b47a4e1d7ca42a7a27567d829fbe6e90f92c12532d9fe03af3b8eac1c9198541546eae26dcb63324f5e7773d9850d832a93162bc568eeac15f65d1941738badf2fb20dff469f9087d9f3a824a6035bd66628f925b23ddc0b9573945c455ce7b318b2595c233e5dccc06c16d56693bf))))
    (br 121
    chunk_10
    (br 89
    (pk 7 26 0x38bbd5e3fd24695dc1af43bcc79a18f09c43c894fc7602d90c6c1a3d7227e572ae3198b5fc50e9d1ce5d1b8d53a0b1a39719fe1e62b92c98d45c180d9928ff1ff246e3b3bd3f01413e9ab)
    (br 122
    chunk_11
    chunk_12)))))
  have chunk_14 : ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x8009249208200000000000000000000000000) :=
    (br 113
    (br 137
    (pk 8 28 0x6d87603d399be6cd9b760b830cd78dc2557919aaa2766a25df07a879f7ddbe21a8b05c193e76fffec07b18afa73195eb47a8c879aafb3e3837b3e372518cadc0eb1ba4a88c2a071bce3ec1d8463cd028cbd4f52b9e672f415251aa2ed2feda10af0fdb0edb64f9f48ff65f6f8a9aa8f33865826652ebfb7f1dfa5f7ab7dd3dee355db8a9aac4a3ca7e90d5b75781ece3edac3b0a32db5793e433edb6951b3d9b730350728a6bdb0a434b5cf876240f41832c14d3d7a62a22448e6ad14ec633f82587e3a7dce8faa2f5224f968c7ee190d1aec8470f6da509d3ec9a2727d8972b3a31ffa46eaf3dc1fdb10c94a40e53d7ad3243ad36e3758cab3d9b39)
    (br 167
    (br 153
    (pk 8 26 0x4fd46ccbe9d7b82abc929f748bb16f983e4f999cbdb8145ec263b6c82922ec94ef190291e645950921e88ece40be90aa7c43a619b654fd1e73632cef4394878b63f3ac660d93ec64e00b27458fc5d92bdb8cd6371877174e4915da8babd7fe10dff9d93e9d2cfdc858563209de4a33ce58dd6db591b55786d168f31eb7182af40deea75ef7fed927da6478361ff728c9b320929de32f60edea9bdc3ba4b520a456eb12cb179872531db62edef49196d4ef5a1da9f7e67)
    (br 159
    (br 121
    (pk 7 20 0x17c64669d4fd87e61c3b8f13a3eb249d22e50cffe0781e66eb730f6e72439ced10c69cbe92a2734f8b2af9d7be7794563f05989dee1dcd4e35af03cdb9d3ffeb49399672c45a3defe1cc3ac692f51b7615953f7feb1b946661d1e77a6749fda6336093e0b1edbeb198770e190b9d28e3f0b39bca3dd38f6cfbd1a67bff4eb76b794f848b0d93fbf)
    (pk 9 28 0x75a89d69a62e609825ddd27c16ca5327cf7435bd16e91a45f1b76fd7c928bf4475e1673ad7ab1837b6e06aea8c9a73ee743b59a6fce83d4fb607e081e9d6b1a76fcc6a6debc6ec11ddfd65d53b05fa6b71ed8d418131e2f46987ac9a6b7298a75641a60a9ebf9c304bd757493e1239e35ea0da373e71b6cdbb3ef53ffcbda96916cf4e4a8f7ca74cc36a74e54d35a3f4c538ee2c334f89f7796867ff3ff0a6d8dac4512c8ea1f49f4f1d44eaaf09a7525a3f7e1f5d5fafe3c872da3a9982b97ac6b4f8d09ac39ea45ffa3d9c6efa4c4160dedab837d83d8712239d4b5f61a3683d113eba7f1b6c6a999369d4327c14cee0ede30b3e7c0d6b078f666af7eb71cdb8c99f341239e0f9db7c1fea2983e6207a69dea19dbbe8f37cea49aebe8697cd6e302b5c5edf2132da635fd675dbcafe99224a2cfaffc4327cbee351250d3b3ab04a2b58cc3b8f74fd3069be05bf55ef66240b91c3e2f3b677cd9a6b92c14581bf6eb6d8785b24166bc9b7fd5bf9d09bc63aa4f5be64f8cc0afd6724fa99bd27cc16772c19c2623139b82f475b6a75db9b50ee4b1255ffa8751bbfe773))
    (br 151
    (pk 9 29 0x112a24e83bfba2c7e6155ba510a2259e0f590cd87c21a354081e6bfea74c2a891c326df3d72c04a73f43c86011a24cef4843f906bef74fd091fb84070f0af493ed36e3eec10cd302623b6f8d7093ee304d0cc22a144ee147809ba0a4330e58276edc19ea538d70e9158904a74a843d33094e4304ee0cedb8f820db9a37709576a45312d69a7412535ee63fb0984e589c431345a1b4e02ed4eabdcc3ae119b76fb8f376b209da839cb558721b03692f6e096c8ccfecf938007f58275538db84fb6235479fa15cdf2333fa8b3c87ce0eb1774708ebc2e649aac7f9381e35c1893d79675ac927e661bd6981ef56ea3db66ddbf2af9c0dbe15bd6b182dcedfb04f6bd2cbe655d3815f6e0c3edf9ededcab67be4c3cef98da590907dbafb60ed40e4296596f9b4df384ccdab0811baf92d5102f587c0f5227fb4ebcb6981e1cfcf07841c82bb49a8fc2d3914c32728ed4860dae9fa10d762c6e9ca65ad30e7b2c9a3ae9e3b0adc76fc041a3574f729d5ae02cb76ae9f7b5c2613ab4cf6daeec9d93815ebb22ec5956cf06fdef7)
    (br 101
    (pk 0 0 0x0)
    (br 161
    (br 189
    (pk 9 26 0x176e1abd2d04b6a53e796544ecd3113bffd0de63b53bd35e677a95e65b4cf8bc15f2edffd7eab2c169159a1a798d1738e71e3369e7e2553385fea0de7af4ea7f05b0a45dc70eae68f6e3825eb273a5870367e93be41e9d47b9d7af9912499c9898721fb71cce2ec1a9d6580b47b948e55ce74b9ff4e66c96daf390e410e2d0505fa8e690fb8e0e416e6ce594cee3659d376e67b9b9df29169cf99d237762d1cb0e3bc9ae7bd1fe4e57b7617e79875faa1f43b6168e66e15475e3109ed47a85e507dfe438e6e0c2c71b9fc8eb2739db08905b8f6d9c34f24e5ac3a8e817feb171b9596420db64ef498fd6ddd25d1782abcfbdd1367edc76ce130e729ca32f95cd1b224e4689a5d7f274ef3f86a4d8bb779e1d7ffb98be65f28517abc1b3bdb2da9129f9fdc6ce761ccfa77b2cecd9db27d7a46ca9085d94745b429ae1619568e74edabd8c70722b851efe51d7487e390fddb43e0ffba2a4d6cc871a521dbbcebddb5c28a0bc8774b996b95f323ef457f41d643b98e6cd04fd22a194369f985fdce4d9d23cfe1abd34764e0d03fac9ae925988b775c6e73bd274febc6d07)
    (pk 8 29 0x5bd20e2d42914db87fe48a74ecef027db9aaf9a450d3c0135d66e594b76f47526108d17b7db312e92a9d8b48f3b3bd9d76e313bdb7421f058b41dba72038ef120133be93b4eb157f9651d46df6dd5a2afc7c1a5ba8e3dbe5b541f3a4ec89bea86b5e23858f6f960e2f3d89aa58924c0ef9935afb8eddfab989a7d15aafc748acb05bf8e096eb0952e1546d3120d3f66bd1d5db9566ddd3b51b67f1d9cc1207034b2ce63db8e1c96ee94fa872833bc7f6d974911cc5db769f811ca5af6e5374b986ab3d5e93297c912e56ed22985561627d4a9dee35ed384fae9ac33b9b9545bb3b1dff3269eafecf57945091cc53bce1c872ef0bb4ec9c620eb1fea2a721b38c4ffd8d))
    (pk 9 25 0x7ba4ca81c761796bc60f290480f2728653d60691b488a7ff12ed56377a74694b7dcae3314e825eab18bc1668e87def25e70341c1bdb56693e674e9a3a0939b550ba54e218082dc9353a7cd5236f98f82c51d9bdca1da11ce45055cdca0b03fc8c775c7797886e5eda0f853dd2394b663653a7c9a0f9d4a7763a8cdb33a91475a200b9fbcdd14a38528e95ff6d3b534755d7b74e9139e58cd903eece79d0ce8a58d4965426ed3e07c8a3767205aa0a43ccaaf269daba4dea2af53acd471779c5d4ff280fe501c6d2a03c8a151f3769f47be8d1cd29f37c8cc84c710c1677bd9918e1f00859f7beb18bdb272be5c1bb6bedf3048638be9cda8fe7866e53f81669ca7cbaae8935d0b327dc8a01004691f37522fd88eeb76eec022a4317fb839ba56302ea3a83bdc57de29d9e2f733fb64c5d23db80f5b676a07ce99e5d61cda838bb7a4201419f7f33ee4547b35485d45a3c72e0ccb7d3abd0cfdd3e2913f4f2703e21e27538327221cdeb1a4ce701ce44d1c83f8fece72f5ea4e9709443b1d50b3c2a662ca548b8701595ca1b))))))
    (br 155
    (pk 9 29 0x7d9eea67d3de48393ecf1ee0de5579d958fc6ec4ef9495be9d16190929fa4e667510cccef9748e707397b6bdd2a3ce77cf0619fa5f2420f05b984307949220fee8a753440def74f8e609920407938ea1f1fd5028b219edf2b1b3c9fb32acd2080e3968ae639c946d6301f34435eba40f0c83fff0110d631a492f0655f24f6f9008df94371f17af4ce0910ce40275634c4e663b1d7d93e1f4a7d83e7339468117a4af5cf4e49a267c59ba915cea75bd9eda89117a2c9f7b7355ef7cd9f189543d5e1f3549aa1d496a63b74ea5b0a9aada98f244bffc9f7bc0806c6078a44d333f7597d24653540f76a439285fca5324bfe7ab124bd9b9cb631fc35de65abb5f32fa43bad1fee8b07064244a81cf0f8fce9293022a09efd23dbff46dea3967be6f78dc94c412b199e4e60864093fe73ff7c713f7a1968a3192c7281e93eec60780bd57a63a2d2b641241cd3d4f62f7bc12cf45d9ce81bbdf9df25f10dc64e871dcc3cba0ee920b3c1200c6be673a0949cfee1b734dd9c93affb64077f3df74a45be5d2696d20d2897e4080f163d90af5ba67290e7248675f24a1cfba2c1241679901c832770614503c68b0da7cde106cef)
    chunk_7)))
    (br 116
    (br 137
    (pk 9 28 0xadd8970e3966dbaf51dba5da34067ee73a94aed65a75d285fedf0cd98df6db352b36dec18d3bc56f7682eee35d17fa3ce732522da94b7c632a71d0e19f7624d50d031dddfe2a7b4a8374a318f84be0ff418adc38ca751ea28ccecf18d686dfbbfca5c3b7c12b181716894e5d59ecc74994f4787b4a390aff0d06fb8ff326aa30ee948c84d429f72c7709ee1a32e358c56bf9a35bf44635b60ca514662fa5ae5f78fd6f3ef8ca3fa8c0a6acf0d29771afddcc2377198b19ebc768395e837adf72639de6967d82cea5171d44eaaf46196f950adf6a4e1c688d379a88fa41ce705150298e32e93fcac07c21ca9624d539f3c3b7300e9454d7e451733e441a36ec859b33a74642a632747c9676bf8d5fe3fce0caed8b7d47fb7c9346566d5ddce1fe8def9a3f4ca2dbe2b1a83c9)
    (br 153
    (br 121
    (br 127
    (pk 8 27 0xb4f25b9156702abab4b8da329357a4b58c1776c78b4f8896a4a47af0caea4933be99a753fac6be76a0c5f151a0366726cef39579064d4feca036753fc91ece8548362183d5aca32345c77f1cef254aa62af3395bd38320dc7acb8fcb93fbb8cd67a512bec76a44d72b323511cbb2c2f1a93119291c0633f702a92cb63335d45a7cbb6a756edde6b9f7f31a9b54b4fc41f193dcaf0dc984261bf531fbbc5302c9ab73b8bc1cfbc77b29dea7b18597dc969c694e0daedc64b2bb883f7b12917b86836b19e94e0d91904833f88ddfd5d1)
    (pk 9 29 0xcca199fad3b04165c84138a69453dd6edbf7159953389783b1a7e3566d9edd222640b445e42658d66b8967b51db7efe71ed1fd063833398954d0a632da86716a2547a67769064d0d8ef118e1ce62cadd8959957699dba1a6fe9d459a35af0cdbb3dc295bb6a56658a7bb596a64fe5538eec0b44ce3dd09bf997b59228a34fd962b66db5197697495ff8e4ceb31d905ef1e9ef2708a69b0fef560d394c47257ce2339c4ae9d2e2eeec93f6df926bc7f2f29ca7325d769d51909eea42a757f6959b24d9a32bed6619fdd7a3b1594f2cbea8fa729d742b4a7bba8f709967f76948913ed04ff85017744cdc5a394b13eca48f51463d2f7b43615ea71129315bd7a38e5d2518f6855d47a13ce86ea5caacc564dbf82766ae46524de91efa7153c833a97cc53ba638a5493a79ae6be5b15471d051163f0d02e9a712b3fce89429c4860d9de15a0d6635615bcbeb977))
    (br 97
    (br 154
    (pk 9 31 0x715380c89c194692e3de6f521148d3546446b6a244d549b766d3ab8f4596a0db2f960d1bb1bd32287a90b3e7c758d821bf3cf656f44b1969291f90b3f2a997a658c058b17cb8f9b0fd6a721ccdeffd2bb6bd58b8860a58cbdf60f96a8da2f5cf516a72fb24497e3066e26b29f659151815c7db96a485ed70e78d82e1dff80cb4adcc92e34b7fb9ae46e5dee5b964bbf41f33269acc39c75e9307c475efe1cd8dc3968e30df8256ee24bbe3d103e19af699ac42fe95825b018975c332c696690f697877fe037a3e70d7b96b2f6a08c28f8c96c2faf7bb2df4acdaba582ffd3f2d9ec2ec2374aafd3f67ce4addc3b38a1d119b04367064b8fb8c4880db52d4565bc2f1f2d5c668e9f3296132d5378af832df1b3779e1cfb9bbda92e14e7245192e32b60f8d7bb53829ec1b70ec12da502367e74952225b288fbcce4972b25c973dea369ed08609c9edc6cf9773f5649a6fcb28632537eb05c75c3f82e32ddbb831d5cf21c7c719788fe8e3fa10e05520ce2d60fb38fe9a339d78c4266c1a2ff)
    (br 119
    (pk 6 14 0xea16cd435786619479e2f493dc0dbf02a914464c48198e7b7efb1feeb3a05350fb269dcb32c3fe5c8635a549a480dbf7b94eb8f658cdadaa45624a4b4ab518b)
    (br 151
    (pk 7 18 0x14e1413b830d10c298d3f4328f4e9d0b726e5996660d3524c59486a1324d16b8bca2e0d4e65b3a9e0ce884e3a69eca461951c7e65868ccb9bb167eeec888ca6b579d4c39fca78b25cefb8c38ccfd96b97a9d59e458db651a8a71e2bf711fd8cf46c66d4a7f13ab29e889c1caa356d516e223cef38ea9a4fea26be3)
    (pk 9 23 0xaf3ed359615b5433ffb0563293381bf12418295b868218652a312856592e6aeac032ea228d9ff3fb5ca4846815c484e3ee88b5df6563f8e43ee0ae3ea0cce4a417bccf7c1134fe8897bfc9712bd1d20e439f1c6a036ecabf21458d614fb330ac694e7c2f1ea1b3a5b6273d9ee6784ab32c867ba335dd25d6fdba354459655bf534a2b1869563ede92f1e219ec46cee9fb9d01b04665d1a9352ef98ac8c9da2218099fc97ec5d29aacf556e51677f8fe3344522ba59e2b3399744ffa36cf8ff5219a34b85021fabfc06e937e561ffdd74463ffaa960866f60ac0c94f77b2eeb81bee674b919ec28c4babf70f9f5ba97339edaf96649d32dee30fd1b5d295829bb3533c5d39630502cba2c8d68ff158ff0a781cea6963a915bf06cb92edfeeccea21cb12145fb8ff4b90a2c71c2bcb5585655e2725d68cb936b96b1d6ec8e3f8517a311ed4030ad6f1c9))))
    (br 85
    (br 127
    (pk 9 33 0x774762706be529facc6a5d3ec7f529d930bc940a82adc93cd0bfde25104f9ebcfcd566dce3b6e3894ac627a68eb3c63ea1955b8ef926be580ccb0a4fc14dda5f73ed48a4c8856e80c562f3bb8711a0af815267d769fdf6cd3b8ac76eecbecc25461fddee752f57bb1d598f6f535456add74c83dd9d395c79259992ca067fcfe8d8673c71cbe67924e0d4ea40726ba53978d4824e8ea8fcb26d9e7fc8ee732d74431a9fd1bc742ec992b2f5c52ee053d1a0ac28d46702f3bbcd2e03479269563f7257ee76ecbceda23ed9e7f4a2b2b701a221a58cbc0aa5dc32fb01949f40aa88a362f627692ae8f60adda5c47f64bfb8f79112a080c625eef0fea494adc345f6f1f367a501927ee62419d25c8cf75396310d3de4c9142c93908eca3b0d3dfd52da9177769631f3f8ca6f1e95bb36197b4a5f64566107765e0bebcc6824529a8346ad1d0180bc3b170fb3668e95e5e7cd2866744bf670e07ee01a825fbb1ab363b9214e15f35999d27df2c4a6ee745aa6c9d930f80d961ab7eb9daef3dca74a2cb3f467be59de772f3387233de4ae865ceebb5)
    (pk 8 20 0x1fe8a6d35934723fbf5bbda5275239dc232ee7abcfe4b60f4af41473dea5d63ed1e80bf3a5f34d7772b0ac47dd974139bbcd3ba4ecc4dfb3ace88cca4e88d257484cc5c19f4ef3a97c16de0ac7294b52e6ed67633317c3fbbcac5c71e9ce8c7223f798ddb748e43b8388b8711ecc8884ea223b3966a74ca2ed3e61fe9c1a79c23abb3a49b90c5faba17239ceea3fbbc5d7d1cefe8b6ed44cc4daf9ce147fd324b394cb977cb))
    (br 93
    (br 127
    (br 181
    (pk 5 10 0x7a9ec410b21d4e9d3a578560befdcb1bb8f45e21e3)
    (pk 9 27 0x3d49d61f8f726c26a452c3b8e0ab300cefcb0295876822088fdf1d186c65f67ffe2311e11dd48af5cb935b71daeaf15b3d288d5fc60ed4b2d5b847665f17e3a86cf5780c565e1f2965bd47b2f7f1ff8dee0a17dff04c4e70951bbcaf342a60b9ee5a999c7bb613ed36299d4661b1d6bc0325498ae74ed658ef0a0555bc9b738ca0b90663c1847837d8cc4176757b059a0577814ac55d1584f66ece91e9d19b09ecbb3785e82d620ddce4d76594b097cf4670f6ce8c84a5432688c3efe2133578a704527ac2612f27e49a3ce88c46f69fd393ad7616090796538e4d6efedc9735c53a96babcef63317b198a4f5821eb0709aeadc752eb7632e7598369bdba036bc988e3ba93f9261477445148f8a5840c53378c50467f62fb5f8cc171a86cf58cf65a919d55ec2036b9061f1e8ba1b3ba1eac0d853d725358af1f8eaaf624261dda1ff3159acae0cbe7506e9c9a6b4deaf50d489bff93a6b391661b1a949f694295e4a06d88d4bec745641c114836af2f14cf4050d9ae5fc60added1b2567a90f94cd6eac1448a86c8a6f19d08cca1e0943e3018a7ae4be58f4e32f7781bc32d3bb8bb))
    (pk 7 31 0x53c2b14bd95f8246df99c651bb29af22705c656b6094f159054347779a873e74519c0c47cf80aa09806d623a6dbb1f1c89ebd369caf09c4738e35f68d759d7b1156f50ca65d3a86c32bb8f504c9a67cb0ff4e1572268f47fafe305673d9e59994e1aab69966335f1fc155e331778ccb0d929de71bb9873cd66283))
    (pk 8 23 0x9773883ed222ef1ff2290bfb760b9ce36989e9d4e74a6713456eef7f6082e4d86988f5ee0dbfdcf1e23d35f40267f7f96d78f706cef3bb7e5a4b72a62bdfec25a666094dbf23ba4e7a19d4976fc537f999c6ef4e1369a7391ebcea0d2565999fc7faea3d6fb28f7096e4854c83043889defe19f1bfcb4fa77036874eb7865da9b0a57aca2ccc9fdfe26abc7a34b37c7768f8eb3cd210b31e99d9efb32ff0d80aafa744e7527f7a0be49c708fd3dbf748ad3f328563de72c6ba779d033a990c914fcd539de2f2971bfc53855bc8346ceedf99865681aa6babe24bfc7fe7d3)))))
    chunk_8))
    chunk_13))
  have chunk_15 : ClosedState (140 - 8) 279 (0x8050000902000040000000000000000000000000, 0x20008009249a0820c000000000000000000000000) :=
    (br 91
    (br 210
    (br 153
    (pk 6 15 0x35db64a89d78edc47a69dbd137ce2ccfe135de5bf36d34d30fa334fec5d6fcff8f28c32ff46d130f82b2d3e2269f7da7df35bde414b237078f2c2899871ee9bf4d3d9019d6be1f2f)
    (br 162
    (pk 7 23 0x5d1f0362cd9467a9da2c7d23a7fc8c67bedd238dc7af9be9dbfa237a7ae35f0e7c46231e7be558edc3e37a19856c0a2f3f71c3fb97476ecbf5b65d44dbad38bc88df1a469f03f169a6fbdcb2eeac65f619751b61338f79489)
    (pk 9 28 0x1ec7b0d8f71611e88fd2078bfd9323bf2269a4ba31847f3daec147c416fbf61bff53cc3a91739cd9e0ae46fff3564cecd99a67c20d66a5d986a3a3b034bf611da91679179b7b0e28cc75ededcffe1d631db2ed48857c38f1348c5f130918711361c6b746e3b7abdbad3dbecf8f79b61b3dca8b43f1db4699ab2b67fe3b565860de1417239fecfbd51361bd511b2126fa3365ec7a7f8128e04a1fa3dce6dbf6265bc6a87c2a26fb58dca66e5d8655b5ce28cffd325d9b1a788b092523c3f12a26e761b5d871cc8d17ee4591cdfd95ce899ff843a70ed4a79feb2a3d135b14f37f65a2c45902435ee7b07d5e8cab3559138bff359e1aadb70e47b2a44e39e97238f591b785f13739ae6d829ffb57dcdab7dca5ee633dbe3ee719f09aa1ba6c59ee7b44d870c4d1183cba4744d179a6773de9856f1aa8982ece1a63bc548b9e89ce2cb391b7ff6f07e2d862ede8576bc7b2321c1ffeec880c7c1f2f3fe4d1eb7d5ed723b105e794d714bbddceb664238f362608d2ac15eeb782344e8dfd85cdfe911c0c1a8b51db3dc7c79335468adf728287c068b3212b5d1ccd79192ac3ee54d0f2db5baba9f)))
    (br 158
    (pk 6 17 0x13e7f699c38dc13bffdc4e94a718b13e1d24d9c7aaf1ff7e7399fe2fd6999dcc197fcd9bf3fb4c8f088c2b995793e7fb2d85341a058f6799c659b5b)
    (br 182
    (br 116
    (pk 5 19 0xab7f6f8f31fca723a62bd29e3fe09ae9f49b7d8caf74455e0b9b60636dfde463)
    (br 107
    (pk 7 19 0x62459ec24ffcafe2b64a1a93237b0571a6d4b91787c383ff1bc391b0eb18efdc0d7b26d6323cb02516162fa2c479a626686f0e83c87788698c257b89916e22ea2d1323bd68e9b24a4784db00cc6df15cf42bcddedce1f1d877969705bab1ef7c8c1761a0d11d01c587bda8d3c4b13f5)
    (pk 9 26 0x7c34ab67c1f8b3ff4678ef966c5e1b5ffcc8bcbd83acd9194db717b26c91a2cd9c88ce1dc13360855c8bfe67c796d8f8ec1f0759cf6c898e3a36f64067f6f9feb2756635ef0e1c387d9e0319957ef6e2edd7b2355be1d67cd96fa2f366cfbf6d02446d92b90871bb0dd21a55fba79abb2edb9a6f874f625671ff074ecc57aba07c77ea6cf6d253ff0e81d7b3fe0fe44173accecb074c4feffd7a7b5d22646b3440765fff8ab8b3d9c3e1ec80e9aab1ecbff2b91631a4db65d0d3faf5be1bcd9460d17fb9917b87cfb8e88fc16a2dd15d1ef7235bc63535f03eb20b19fd82effe90e2fc717869e8b3deca8a65efb71c1f61c3557457059e4fa4a66fbc2233133f1fce6db8988bd133095dda67debbe319e8034a9b3b4cd0fef9da630581fdf2f85b9772c5972ccbcf83d9acf3d9887414c6395f85bc9826758bd09a224a7cbc73e4fa1f445f60b8bc1f4516f303e4dbe3ecb0b75e8eb930b765b7c65ce44e888a7132fbe4f6cf517ff2365e05536fb5fc934d81f5d7c8bc535f444ae366870f3eb515daf702f11257de47f55e07ccbdf32f87d97ab6cff739b6940bfb5b)))
    (pk 9 30 0xf6eda8dfe65a80dba977ab5cbdcec3498bef6ee90247c8993ef7844f8bd82f54b8ff5f318761661df9a7c42fe1ce717ef9873c44f227b7076176f1b489aad4504e98942dd3e2e98c26957a66e4992e7c5fa8697deee1d2e55a36dd05bab65b3c63017451a4c60e7c5e03d71e6bc2f4db0c4784f9b22dd01bdded6332c2b9bb0d9ee757c59ba1d5ecb9d196af71e9effa4d44c449bb379f58c0bc89ef1d0573b3e65eeb01a2d266da6876cb55b09262ba26c23d0480c68f7862b72361cf184c6963c3ee1e3b3e23a2ec94f61b09aea6c11ea26e7b79c4ab7b72685f86a344c5ee66137389edfe3e63a7b32d9fd96bef83e31b5cd7db11cbcb79fb8b8556f975e41ac344d353e27deddeaf770eb6641f06784331a037fe9700d6bee8d8bcf73fbd85e12308bfdc9f3200f4f0c29bfc06c316e13f84318d30c9ac600fdc7c172acd35d1a5f21992859a601e1d7109a88bcf797595bf29bf41226eb8c6c30b7eb068bf7c19ffcf917928f8342565269efa66ff08c63fa7d185ecd94c165b61b08c713fb))))
    (br 84
    (br 203
    (pk 9 33 0x4a46c66b1c4d976226846e21e7319b51a68626733de1a5c46f4c06eace63d25c21cc533301a1c3f387e206989b8b871babc0b6615f764a090af9134cd9ddf58720644c95cce3ea7fff65e1ee26dd0e4edc5f69a5eb0e782f69e17161bd59e73cf934635b47cde4e4799c3c6cab048b66e7b7c27d299c3fc8adc0c42bf6d59ec358c2ff50e7de448b72697323bac74c9f644dbb048ddf65e931f71b018066493f94237664c38bf6105c126ecddf69ae201fa8ff9e9700d2806377b1f3a9b64adabab59be60e894e55e6e735437731b542fd26fda5cfb2f61312ee91e33acbab6d442af67df333b987264f9998f708ff0519e3ee1474bb86ae39edc2bf645f63fe7bd4fb0198c032f238e66619a53ab0fc2c18c0d917a87cc2571787af6d0d2844b6b1d93122c8b09a161f85b85709003f7dd3fc9bbb0592eb8ff23f0b9c577a8da176eadef67b34fe399fe2bbab4d6d45f8f47ff118f7e67cd9036ecbd2bbde178e5ef7cbdd2edd10819ec895eb9cb3a60afa616322577518ecafcd30a84412af1d82edfb08ae630afea23a53645755d84c76266663a16e59818f4722f3678dd131794c897f8b)
    (br 189
    (br 118
    (pk 7 23 0x1f05ef2330d2cf15c61e17330baecd6c8998d785fc5b66caae7f3fe9fa30bc72573fb0ba5f64755ccf3f1b45b89a3cf7eb16f65862db16d9c5cf3e334ab61b3d2e0b210d2bb89e8b3dd8ae7b6bb3c23a33179ac6c30590a4f221c7230bcc0dbb26cfe0961224fad71e9eee6b187d13058aeea0f47d916e3b3deed963a56eabbd5964665f18b)
    (pk 9 23 0x2cb3fffbeb6516f98ae8894df67ef5b5c7cffc7d33ff23ef26ca26d7a447c705c767fa310b641665c58aed75bcf391579facf9098dab783ef1cfe7ed151338a3db36457fea345a260a2cb3b22471e39ebd8fe7d8fb115edb194f257364694440feefac8437032f1ebce6d9ce6ed1b175e0917d2738191ca2be99b43578cccd6c9b26d3ff8879b6c67ff88f25d1e680d86cf17a2db2599b53f75ac80bd936d89b8ef589b9d9c89730ae737a91d26ddb2c85437cc666ce11eb3d5ee2973fdcebd5b22cfae26718d7a5b578cc7a793fbab89ec7c8fd7058243fbfcbce618e7e8b36cdb7f5797c8d98c758494d9f7a4719a31aeeb619ec7c8beac66a3a17b5c85167f6707c53dfed761a5d8147f94746ee9ebe7b6ce44673998891d73db165e4da1aa179c4246cbddb6264797dce5374f44d456cad97a33b1c20de4dba672dabd848e89ba8060f9785f1300e4c5bcb1b8cd87f31bb6db3d19f23e93019d59d5e1f737647453dccc0fc79fd6c46a7f757))
    (br 182
    (br 107
    (pk 8 30 0x1fc8daae876fac7ae22f226c42f56e0d4ab185fb54bb0cebc28b57843d6317f57af5635f24c59433799b28f1eabceb620d23fdb244dd9cd13842ddf5bc9848fab084c4adc0c420393122af58dd5919057e1ee13ec693af766ec0679579798cfb0b0bf3ac06930f85f87e70e8c68ec7fb19c5658b187c30bf22cc6ce2ca8e9f784033d3d84824468760670e8c16b18dd872c592fb9d2e8b0745f73578631a7b0cae15c7f39a4d7ac330d64ce3d194c40d852eb1b6a31abcf3ee02431be7ae2cd97322c2c36f5661fd9d71322cae44d8722796f7b31b67b18be99c1d718f1e68ab35d)
    (pk 8 23 0x5bcf764b31f72c572c6be2c818f857bd2caba17b65b62be7d112cccc597c975fc7582f13623fb8fd8be50ffb45579b79bee09678bd168992bd4f63abf78f186e1db52bc6fea97cd30e5bdeceadfecf3a4f6cb671767aa31f4b2465bd5e3b3dc4cc3094bb3c17ff8d967531b345236244c3456f87e67337ff57e7c1f2ee11163f66e65947a2cd0ef91d97d9f790661bb2cb21298e679c2f538bf9fee75ebec7f4ab6018ed0b3e3345abc6b88bc163d47c03198de8aeacf56de7d5e6308626cf83f162f57b3b3cfb1881ac694f97d8cd1833e22fb315be123d6c3fc0d960b04bdd66eb57b091bd8f217af91766032db0b8ec8f8e2d87f898a2cb2fe1ed188cc6cf0f3c380c682453c35983e5b376586359e130b04732f9fce3becf67da98347d0fff57))
    (pk 8 24 0x3342230b6d52ef96edf330e09618ddae4a0f91964161a4abbfe111884e6e20b3fab8ee7c751c1f30b9ad91b3ff4671f7119cc348faf446b2ff2aeeb0fc4c0ffb91a2644fff1e98c759f3f731985ed132c63482c374c176eb63a2dcc20beff84d56e863fffdc8904a360b031b6e3bf624b28dbe563316b9edce88b4c2ddbb37fba0905a26b3c881a4d3fe9b09b5d9130a51b9bbf7598fd3c2a8b70f847a69758cf60dc89bbfd73964e65b027ff70afc4d24438f1b25df5eed7eb2f))))
    (br 77
    (br 182
    (pk 8 26 0xbedfdbb5bb611c729943e996f8f4fcf1c1d1f1cdbfb4fb0cfb29b98170b1b823ac305dff1cfaceb36ccdda4fb2d452dbeabc033ed136196d9f618f15cedbc46646af3acc67f5f0ae317365fe88b1ded9fdef1fd6c16c3b31b57365964dae9aca0dc367a5ca2c599c0bc25e91a8ac262793feebe917dfcd33ca7c33fed11fcf574372e9b6feaf1eafeb632d57c47378e2f17511579e53e2e956cf4583e3b093c8e7d2622f07c8d083ac266d78356caf0d2ebfd142adfd9cdb3ddf)
    (pk 8 22 0x334b9c51d188fef311083587048bc7dea6167a50ab462f67bdc9774c246630c79130bf8dda37b9d4a6e551018f53e1fdd3cfa7319bd48ed35127d1913b6250d3fb6df2df05a4dbf30e789fdd717ab956c37758ccab49bd5be4a2fceb42c2b79d4be1b82c2e178cc6967a64483e337a9d585cd87132438bf5757a8ae266a31e7573de5d86cdb985fcd51591c5452276ec62353c4623abde9453751bedbfca3f6f51c05aae8c062b8dd84c60c634162bb8b5c21e5a2e4431b38630d15c6db7a9f90a8bd4db46e25e11f17ac585dfd2fade23753dd16c74ebdb5d59126715d85866da39655efe0d7cc3e7fef9e5b89cd66397aad85e97a2f7616e4b90e58340c89ef96d32f5ccec3612255e23bdc174bada7cfd459e99))
    (br 80
    (pk 5 12 0x63bae7d1bb232661323eee5dd984cd133b4b65727df2df)
    (br 70
    (br 116
    (pk 6 21 0x7cdea349136b98cdb511211d1d46fea9efdf0d2f7287cab07387ddda6ed746f975853f37d6dfcb2bc745a2209d1e53c8dbb18c6505c288f5e6fbe9be4a0b975bb3d)
    (br 182
    (pk 9 36 0xb666fb1674dbe463188df41f74c256f192d86b3ea2a297c3e9b6a8c9d0e62318690580ef102d6dd6a206ad9928a11f4c603acfe4588357dbe663234382d676449b7c65856690ec30d74b04c7adf765eecf96c0997cf1c34abc172523f2ac163e258887575719b948c1259422fa7fd843a8a426cf87c7d92d98b8909e98368706fb8b6be78e8d82e55e586999b7df6f755cbc6e3e3aac2f7fd8ea22cb0f8ce8fcc4d38f2fabdfc5b37e399c8dacc89a1615bd907f7c5b5908eb891fabcffda184598feb1db0c89c9b3549433a2fa0f9b7a68d11317482e7fd9f2f9d7f67f5d34cabb8a3f3ebb6b7dda69b6d67cf1cbaaf2fde81aedd92d9746f8f974ff9e39ed9f2d967adee888cc32b7d44f6326a8272de59b3865582e28718e2c8bed1f5095609c177b96c5e0cf645e0ba4d9fb62e8d4472219a5579fdf6bd3d0cf9135b35722cf6104b4cbe2eb872f876b6cfb1d1563f43ec9fe191d976dbc68be8cdf8efe47ebd5795c3d2db0cfac2311ee89ff85cb35b24d0ba42be1991e271091741728aca1a5ff827b4f426d9a2ba8a7ff0d67643fec813da0b21364172bba4b25bc74934a2adfe25bdf9)
    (pk 8 30 0x23c67d9fc518bd48bff63f11f5718c37081ab6a291c391b51b458ddbe2f5796c897de7c67cbdaef75799561af5c7e3673e44bac5ec7fc6880be7cfa47adde85e7f6f869f4f693659560b36d1bb4db5fe0f83e5ef946c6e0b58cf66cc5e44c306d160b228b2b82b91b33d96ec31919f7e655bed8e87d267ca16f8dd86cb899b6a2b22e94873f96d86898172b872a234d93386b0e3dbe6cfb912717faf564d900afc7dff9ff18998d2c26e223e1f8697956ed224faeb07e4d9e0ffb8fa2ffb02c47415d1f91c37763fdee0b66c3e2f358cf64749b3c23adde44cf42c31b82b8fb76338b3647d5b215172d3415d97160c765db6265e0d22bfcc85ae1adf7d9e9962f6445746cc266ee1d2646df7df28596ba326d8586e9759899cf73d5d)))
    (pk 9 25 0x3c75bdc5cd446e0b9ff3a47dcbfd36cba2e8b73ff4517fb4db533048cae34c0d29a6ce0d399986aaf9ff66ca6bd4fc1d617582e6702e95c56d5e3d17489edbb4a66d85d5efe6db88eb1fd6f6dbb29ecf85d1607f6ce6a292c4d840b994eb7fc737d57d5c76d05c976dbb354cb16e22235753f57a26c34f805e2dfc372f61b33ff03f83a6326daca894dd20ff10755e3eadb08b6ce5bc36ae45bd8bc6e3aea7c7bbe9344c57db074175167c46c5ec4b3fc3b394743af4f6cdc36dfdef1fe26d81fdb758d6144cce6536ccc2f8da28f4357ac627cafb9a36535103a7a0ff11cccf7cdb1d5ef8ff496f44c7982cd57c9637d1f56d748f7226d867c433bef597cfe645ff1ff78e019937e8a05e7cc885c39be964fed3c22c8fea3c54cdff95d0660d8dedbdcadd84d57563d3f87af9eb7137df20b5f3881ad8d5399360eb4cd32ff58f6b63d17f8cfc71930d38aca5d845b32b18bea3a7d1565d19b8a8a32ade1a7d1e6e63dc307a7356e0ff160a5db8e0e9c68a7b2d9877feb186f963987f7c55fabdcdf2fb3d91d6b6af4db7d9ff3ebab61ab8343a5eaf86e6c8f46e9b0d5ecf93e63))))))
  have chunk_16 : ClosedState (140 - 8) 279 (0x8050000902000040000000000000000000000000, 0x8009249208208000000000000000000000000) :=
    (br 161
    (br 153
    (br 93
    (pk 7 19 0x6d828d1dc14edcedd058b0fabe4389fffdd58cb3df6d77b729c355706dba4d1bbed9eaf0b069e4be0eb641b2b80a34bc4ddf86e845d55db22ed3872be759e5344d22d9c79d9539f1ff8f846d993ad9f21c3e0d97439cb1dbd5edc8415d5a3)
    (pk 9 32 0xee9718253a7cb15cd946c20a422e9b77bfa1982547421db29ff4ba61d93b06f7a0bcf0133e3b6466199c90b0977b69fa5d337b342a9b6fd2e84e38ec987f6ca7b8bdfbf32f4cbb2c59b6e2ce0d6fd16e2db75835fe931c8ed5e07bcaf8b8e6d9fbc51546a8cebadfadeaf713ca4dba477cdff90b3cff268ae0b9d71f99616e2b91b8bff2105078e4e3f3e7072c31e6df1b3185b77a47f623ce4a185b9fe0b658dd260afb0187387e176f71ac273e6d5e0b773b381ef9bdc8ecdb0de9cf8fc75bdd665d08ea4daef8e037bd9b1c9b6b2c8e7fa3f89ce84e271fb460d9715b8e4ebe2f58bd30ca61237533e579f91b3dfedea42cb45834fe8b46c67c242bacf1751835cedaa3d9e1f5959a4d395787932cf4587d97669f82a7c377aa4c0653cc828eca60b595666af11b53f30effc6d76cfaf6eb2f486fce0f8ff3b27d1b07c25ffb741670ecbd71a1bb37326aa4c7617ebb39b7b2cdabcf56be99d3d59083b3aef5d3c5b2c7ec4acd3f8b076cf84fbdfd5c052323d9deae955cca2d661b))
    (br 118
    (pk 9 32 0x1182d8967868eca7abcfaf532eacffbd96add4fdca3b85a4ceaf52ae8ccd2b88f3c6e67fb86eabe5de8f684eae5c1e4bef5aef715c851c97f6e7b9c4bc76cf7aabcfa43b538c588d3fb280f1bed91e9c66e9f643df1d32f47ff1c7e1fef6c1235bc8566ab86c6df10fbb6c3a5d9f53b99d384074e6e2f919336f7374bcf9e17f983a6f50489ba15ee68354e56e428dee99547602d84cd9b3d6c15c5f9af705e13ba3b02435fdf2e51ba372c7b8d04d947b8d031fe910d7092fcd92e2f37039d7cd817a1b2d66797cc6e165e832060b049edeabd3916d0fd48b36840037f8ae721b9ad746f63f3374cf8e1cde8ed6c5b7b67c334eb34b9cf080d2d48fc5fecb16f0909cd67578f0e4fe0d2cb7b6d87665163cf1064bd199a46498361a4e6d3cd9238dc2c0b1defc396da11f23e376e82f3c6685adfae7b93f3cbdb7edb7ab896f3fb6c35ca0b2147f66dd9d1)
    (br 167
    (br 93
    (pk 7 23 0x6c8fda193eaf53996e6d932f0bd8f79e39fa834fd7b67912791a40ea43d7e39c38e4fa64cd3f85c1e74e773e48976bfa867529e7577a19034cd79bad4553837b75ea2ed0d5e0eaf4d54be697a55f35ef88fdcd3f5fd4538a7ccffa9e439dbfb0e4731a5b2843fc870759f0b6e8f3514faa1bb49b72b3c76a7239cd5727f88e3b24fb954373a438ae5f224a7dbc857a75531e43990e1b)
    (pk 9 32 0xf23cee383a533ba9c34f7560b3546bdef5022827739eae7730a71b1fff90b3c1b7bb0bfef8be60b0fabeaea72128554781165c3e3f1733e61a7fa83664bd68e89729e3fa7db8a1d3af41bd2a94f075b68de0d8b8ee769b71f04e33f1be6dab7ab91e12e9ec12f7ab23e7e7f94f06c1d39a9d9ef60ab1e78b12930590f0e71f9abd3fab80f6d8dbd29ee7074ba0db04334ef5756c38659eca7b2ec1bd2ad38d5bc7fabbd53f1cf9c841b67a37b8d94b7b2ce4c49aa191a61c7213f7a32335732c3cd57bc7229aaf881f4e53f563ca3835748dec832358551efa7847de9eff4ffc106c1fd30bc3542bf3db9865f6142d4c9ffb9cb8f697930c87571f82348aafb7484e29e3eca43c386cf12b7171c8aacf91c1b55db6d3217ffc39b4f568e87db76ffd5fc38e41b239ccccfc33ce29d2e30aaf71e931c8f63eaf2134777f3439eafd2d31ce1))
    (br 104
    (pk 8 24 0xf51edeab323c3ef5459a3bc425ee34cbd871879736b9e4b9ef9eab9be08a4d8bc6e6d23d08c7e66b9a7e8f6d84aae644236d10a1ab9e16d7336f730e094fc9764253b98c8e460b9e98f2498596ad721f8ce3f5980a1d539cc64ce42b65706ebbd5b6120dab8d5a25b39a5cf6049568de9ba4cd7bc15ea97b311b3548dc9bd8a7ff95ba2d87e1d224dfc486aeba360df55b4030dbea973d8c99fdc55bd489059b8f684df3fe0370ed362484536fc6ccd0902d9c10f0e1d4bb28c59efea32721ed1e1d4b9c51fa661c1beeffc846467af33bcb2ca734b80b67018c87c345f3926cf919fb5fe891f9b1e4154e734fc856ca297398edec730696573a707bad1bd166d4e53fe900c7ff4f8937e34da1db7dd35719c73a67bcda8e7464c12abd9e1)
    (br 90
    (pk 8 25 0xdb2874ff376af91d9672e7b2274ceb04563f03e39db57a7f7a7b9be8e2fe224ce57a846f9ef4fab0691eca53e7857226882f2276c2e6fdce2b71b74c8e6fc34f3c8d5eb71c36e094fd239cdaa3ea51398b1febd2fbed663cd8fdc5d5b091c89323de9d160b50e5314e86510ea222985cdfdb2f9ebf205e242ba739118f7165dad8f1ca61e7b67fdea8f2d8bc84b7fb8f77c77939ebdf314cb784f547035f1f4cafbd0c86a3c3e03658aba1d9e4288bfc5be53aa7c1f00c5e15ca0b06ee91c0fefb8707e5869e68ec6ddf0263cd7a5f3ab75ce0b83e4c1bbf37f3c1937c6adb4f083346c12cf059a3a1f0aead5e477ccf2b365fa97ae724dfe840a3b3fe752fbac1757acd841f163751c6d2f9d4e7dba357)
    (pk 9 23 0x1b67f5425f6325b029aecde273c5d5cab8cb99cf840329cb86dc7e55f3c36aae53e117a552d9e5f765174abbc8e6bea772dbc5d6d99ab6df8e5a671b79cc5fbe174dabd65d9fe61c062f7bade23d5ce2bd0bb0a7c5f38ed9e5be5b7db7ec3442f2ce5c2f3b7a92e9f6240bb2bec7bc2372ac14c3ee2adba0a7fef96570e84f5192adee37613925cfb2f6fbdc02e43b1209399ce113fea1cf7d56df9ec7fa1cd39dee0a4f8dc7655af4bd42b7b8d1224d32ae5ee51c479d361fdcd7c740917fe9266e7147017dd3e7bae812d71c9742f6b8cb0e44b9957a44b7cb8ff0b0e43feae3925d84aca7e8585d3971d32af48a5f7c3cfdf35976e73dfb69dccd55da653c9761e4734d752e5b112be332ae19d7791ff9d1d559742aeaef697df37d26c88587dcd34f7cbd323b65da91399ce59967ed94970b2b97a6593e1d738bdbf19a23acbec4a9dfb9a977394f9653d119957736982708d8f))))))
    (br 119
    (br 153
    (pk 8 30 0x9b6301b759f0bc294ceb66392ccae971ffae2fc2bfaa4d9e227d684b34990fb885ae65226943707a6e27e892a37137aaf62d96116ebd6c15796519663aa2cf51388cffdf944898e5cecb518b2f5195e772f7dfcc33f5814f58885aecb2505b876fc8cc46489d16f9d5c3288e26dfd394ec15d0c9feab8679dbf59442cf7cd6f3e846eff6b37fe671b8ce14df99d129f6a0f9dceae976c4c44c7ddaf76fdae753d19cfb3b853ddb6a8ab202bbc583ef7179647ab34587b13618295c4796190cbe6b389bb5263b8e4573ae6c3d46d63212c63d21898e62c43ea7dcb887dc4b9e051915c6ecf3dd0e19179604eb9f6d7dfe448b1e8c1898f36bdebb5ee9f79)
    (br 157
    (pk 8 28 0x66db53e7635b51b6e8bf07c370f84c58b6c79c3b0e6d70407bcb362fdceeb45a3655b755fef1b217263874d3870b2ac5fa362ac348fb74e1c3e6e3ac9bd8571bb0fa25e16ddb7476e2ffe69ac751b2ac2f376ca4c8b095a79873903e0cd9cfccc8b6b0e5985a2cbc0955b74326e9a8fcba1ec7f7cdfa29ba2b71fcb2364f87d09be58c6e2f3af7d4fb2af0a7cc17ec7b22755d6521102dee8a9103a9f22fa5ce3db9a9d18856336574327a7bc31161261c2fd441f2f45bd9746e930f716e60ac32102fda5)
    (pk 9 31 0xb2216693e7d069ff67f8845daae53463ef3d1b2eacdd5b6ac899c0637eb17b75be11de8486aa3cb33c28f23cbfd2b642bb64f44bb65987048ffb7d385711bd1d16cb1fb04474e3d61ba412c4626708d9b8261db517857593fc7cee0db58bbbff335101779a0952277074b28d66ea23cb37c856dcd26ebd6a18cca71e030668c5fee5b1bb0d9f3382feb6b93f469a0fd15be19cbc24462fdd18e0812ebcb02c8dbe7b678503f642f0525d1bd69c0a579ac8bdba7a233a956cf24fdd6f05921e863701a9c4d6751450d1e58ebba1b856f8628f6405bfcccd93da205b5c8437f9887dc723cb3df326974a68d66571fe28cba30567c1ca30b04acceaf7c1f3b9796dcc422fe5320848c5ed755d3412e99f8f566f5050d71790cfd820a6734954e73595bf5e11b0c723d1fe70167b461ca17b737daa2edf7c24889d591078bf0fa5c06cfefc396724fb68c8f41eef87cadc284bbfba365be141f46ba134ba12420b3b94d44eabd1db812724adf67dbae7370f769e321dbb22f77c8bcae3d31d5a889c8dbfbbf303aeb1e936ccd926e18eedf0fbd526c896dcb8b)))
    (br 98
    (br 155
    (pk 8 28 0x4fa2cd946c2cfbc91c6531769b69fe0de5327e897d4ef901b5c6e1a0b19764729fb6df6514582cc613f45fe5fe213f4f431470919feb29983c113e167889a21d25d9fed7715b2dedb7511e4236b12cf7bf0b09bdb8255e68de0de31b6cffcd8ffba27ea2d9c27a6ea895dce184f666c4be23db0cf75432d8eb44dba71f616346cb147f128aff225cc618f10a9cc5456b8347d18177da528a1e25cd943517f29cc63dfd)
    (br 167
    (br 55
    (pk 7 20 0x1138ca4acda775b08e4fddb3c9ce9f25e3d137bc8994fc3d944a424494df27f17b74a70b195962c6ab5d9f46f479bb18733e1c73b21ccda53c78f95964758a3781d23a86cbbd03e7e3db0e194628e9f3ff1189b6717333fef8737e5c739fac6171de4bd4fb08536c3563611b52e198b36dcd644fdfb7a30f4e63)
    (pk 9 28 0x2266c945ccfa8894c73eb1e3af9e5fa7f1e51ff8e61d1327d433fc3a3cc6f078ff61d317d5fe39dbd89a62517fd7e38bb70c458dbcd139bf45d9b69fc1760bb39bd82ce394437b0ff6c0f5dbe78f26302ef6ca783a343dd104d7b3f9e435b34734c8735350f3e05d479cfd1ec7cfb323fcec1466c223875ce61e9ce75147a7e05a50519bf4fd0fbd18bf4d3db18c8f07b9d164482f7a9f835d6ea27d7a9a3d69f3c4d3323d4e70e1f1929c4f641d5376c5e0b3ea3626b15ea8626a3b9dfa53225d62263c8f4fd102c53db5384d7b62e702fa7b654365b9c871c3ed908241d50c64fe8b67af4cd734bac8ff33dccb2e9a9c7367b4c69458b1cd1bc2e39d10c6db659cfa781e51737d071c3dfcd70ccbc47f918b99dafa1a2af2c167560f51398d3d3416e1db548b0a9f8fb9e558a7fc80b48730e9fb71f87051797c726406fb298c323368be38bc97de39a9da65587c1d225ef643182868c87c71dba5ea885c62faf92acfe9f06dd93650874797cb2dd23f3a9293ea66f82ecd399098df6a859bef269bf9f29a23cfc735fa1f1))
    (br 173
    (pk 8 20 0xfd2f5a66361847f5a7113bd834f43bcd8c8342e69c6f310c74405f6c030f224f231bf80f38e8897dd6dd53b7c8ec2cb227a787ab318d9e7a633f5e93f7b53bd4dba25900f89da3e97c4c0b2ac8ff23ee5a68ab3f82ef78f5ba4264498b08c623a6a7c594fc0f1ff6e2605dd0ecc61e4b3134fc9bd21ce11fad353b0c8ef9937871cf101f84165ab74f4db00c291347eda06a39082dc43fbe9418f4a869462eaa2cd5143e32e20acb0d2f912e618dbb1c766cbe6ede59a36991330e93638e1f34fd40b319dafe14a27b2b8d5c234cdf2daa2c5ee26311fe8d98e2c48905e7e538151f9ef62319db448915cf436b09d6e2cf626fb540ef0e1eed9c637f48d5513cb6c12cd8c6c242cf34fd5d27237c3e1ac2151315c8973d9)
    (br 116
    (pk 6 15 0x1ce8edb075441fa702e89be4fa03314d7a88e31f12f47a121977434613d96a091ebd5e5c5ba3d8e4cab1a54232b7b2cc59ec3539fce1c4ab67f61bcbb6b0acc636f85)
    (pk 9 27 0x79364cdd6d76f9aaa72bce896bb25384af4b2f9985286bd83cdb317f9a66306518e26f9929fd45cefb5e9e83e2dd980dbb2d54e39e934fd4dbdd0f985c3412f2eb0b77a80dae599e5f3337d99bdb19abd594c56db6590754ef575bfc793706ff30d0f0f1de41ea70ae171ffb61a377f3e64bba9a1ff4f4323c1b97c178998cdb07bfbd47fee8ff310d4a04a111f7ff419bda7ed9238c8c5aadf269e3e251a2fd0cfd426e60b217316133540bad52ea183d657bd44e9732dbfd636cf1388eb3c97ec9c43d662ccf4c85f4506a9d7a3d598c6537d999c5cc7b0b0f47d9e067b2161ebca8a1fc307b1339b3c63e92c60d2f5a7acdda889da172ac16cf0630bc3fd38885e72cd3538c6889081ffa3ce1b3c3596fe3e6cda6fd39e101b96376ed668d90ecb09ccd9333f9857dfa19aad9fbe3d4f666198d3f9e47acf0f4c67151d38719ec911fd226730bb0a51e4733a4bd863d6fbed9653899660be239cb9138decf12fb25f67bec9708530bb0bedbeeba225e728aff5ead85)))))
    chunk_15)))
  have chunk_17 : ClosedState (140 - 8) 279 (0x8050000900020040000000000000000000000000, 0x800924b208208000000000000000000000000) :=
    (br 127
    (br 161
    (br 109
    (pk 7 24 0xa676f98e392eca3a420b65d9c7ed18ca02f9a3e12f377c95fd988fff19af62f0936e5536e4387bb0fd27b1a01bd27b0fe6a5c6f2defd66ba4f8e5bd2d3f217ff1e3a52dc57ccd712da552117e04e225b12dba521dda0defc3281e8c1b04e30a591f90ade4228bfd2033f11a4fec4bcd07c8e8a23d33ed0983b53712d97f940fdb67)
    (br 85
    (pk 9 30 0xed2daf431b59f31acc824f8733da61f8d13f6c0dedcbb16c7cdb36f0fd187fdb319be5f9f3039a76b11dada89ecfc3fb30b637f3436faa094fdae7c7594e33e82cdfbeab586e63ed013b59c6b621f53c46230dc657cbacc98765db3c76f7013ac682731ed0faf4ed6b5146330fecc2e36d1994d9f2329e12d6fb4ce19edc7834b405beb79fcc51df63c8766731463c98cb43e3588ccf342d51f5d6603371f7c1f0219b7dbb37e64631a6ec06df13cfe7d8537375d603f72f05e8ccf15b87d42a869edc767be5bf7fdf36ca6960217a68c51c27d98d717bd919aa3b2398c17b5dedd62fcdaef8ec059e4b5b1bef6023b67a4c8fd5e270eb9abd479891e173f9f7f423f6b5f02978d1a56d756e523f19543b3c6e0b012d7bb22f930e6dad77581f2f0349b2c32fe81406f700e585ff2be23d7df40d229fbb44416e51b83e065ecb49b5ccb29f89df202759f8db1a3dbfd985e5948e1a406b6be526cb7569a2d23330f)
    (br 175
    (pk 4 10 0x5f615f6780d6d897e8d1dbb7df3)
    (br 81
    (pk 6 20 0x7baf3f8cc8dbe5e1959b7fb4675f30e5f55e5fbee465ad733b12c23da3b7d665fe91e8e8775e8887c9ed7478f61edf04c27e2efa51f6531f86cd63db87eac17a36a95bb3cc3bf)
    (pk 9 26 0x13cc3b2dd3c799082f1a632326b0fc2cbb613934be0dbd327f1b634ea795bcbe79198d06bfadecb269b51f2316ccb371e8de19369b6adcb2b3f48325e06d94b29799cadfa4cba154d56106d99b6be06edbd8bb0fe6d134465bb68dee42c2cdb8c8d86bdcbdef347b6736ca66709c333a91c9a09e3c7b7929e0d9ed6daedf0bc7ca79b637318ed851bc8c678f0d3c836647c70f14f3392ed6f3fb2df31b83d7e7e6f819d474215787748bf1f6dff85dbab598ec8d867e6ae270c60d3a54df307c79182e7f3eacc535f57fe9b60dfb6b8bc3b5b04835fcce36c6824ceeae7ee1c1ff983534090b11b1bbe43bf069373c47956fd6e391c761982cf3bf0488efecb1a36c6cfc139082d6f82596c3ff8d01adf9fbf76def341bc7e23c68264d232b762576e6a8dd65ffc23a09c1b1d94759e0f4aa8decd6e3af73e0da0bb2d8f6df8d61197347653d1f3f0bf1ebb71b4eafd0f5e8beeb670634987c9ab330e465b9f82f7b2d8f6346528e98723cd5e93c5793c3615f76f3f09c096b67a58f66daf8ce5e53d1bcfaf767c1e6bd3)))))
    (br 119
    (pk 7 26 0x460b17829457b9f016f8a22798c647c899bf5e94a2b40337ebe8a2f01b2d26df210f92bd9d4cef772b7e5a026aad89ff5b12881ecebd61b0404b4127dfa98b7eca1e41f13339f4794b5e9f643d6626b0ccca1f6593f034d010e44cc661cd6df311368ed45a7da3cf119be96e63ecbceb42377ce3c18cbeccbd59)
    (br 84
    (br 153
    (pk 7 17 0xffc37c887cbc1664d77ba8e8064f609ffc88fe5e17818cd96498585e942fc22fa37976143e850281d71cd71b80cdb466cb618ed26f505fcc192f466ba9876c22f27b36c4be647026bd199f5263b29bd626d7b300c5eddab8e51d199f5d594dc3efcf72330cc833ee06530dc5b5f0a63a099c46603278feddb097c6e1f8988c9a8e3f943afbdfd61c4b66b46faf767d2ffb)
    (pk 9 28 0x1e6651f3f199d405826b19a967da32113301736983eb647bc8965ff78324b9f8a7d7a474ea46d335bfaf44b39ac88e595ee791f65165291e033ac76e1a7ed966b4d0e6f76601f12f91fdb2ee112d57bdcebb66deb91f9f4a623d7dff871c3ff79f0fbc59a1466b6d853f3eb5ca647844b6e605997ef6657b6d678aa2f9bf6d9929bffc3f6985fdfa599761b7ec6e9f91f9aa756be08fef6422e2b20d20282d7dca063fe58bea3a3302109accfa42e3032323bac5fcbdd8fbe266b5d960b7b6135464cddf9c409b6be1686413ee6b6982ff89ac5d8f2b3f63faf9f5aedb299f7bf3edc4d5b38ff79ae47e47759d4f2b33e94ef47f3ece39f7b65302c5b9d7663e811db0b7eddb5d5e47fd05b8bcc4f6ec8e28e96feb6bb08485b7f3ff33c3af41f0b30d991f978d0b52a361f0559bf46e5f17867d32682e793e3acc71cfb5b3a80b3eaf3593fdb27e30f9ab3e2715929bf85e47bb0f29ae2733ebd55ec74ab46dbab36446e5349be42f5a8e02e45263cdbac28db363b3398bac9b967d8d65ec891c192fdd85e3e937ab0d9665b7604ea9713))
    (br 70
    (pk 8 23 0xff430bc5ee3899566659db195eec205cfed618d85ff0fff617e457c3e76d7871db6834945f113b5263336deb10ef89631e588c5e937d05e349f5bb37e223192871dbe31f6bdcdfaf4f82f1a178f95675e190864556b5f3cb0bc87766591d9c7f93196b64717fb80b5a7b3c84356d26cb16fdcdb5bb23a688e7f76964be5587c160ae28f359bb1acb19a306fa88ceac682cf655b8efc473765e5f7688f3f1d433eb2ccb78e5bdacd70b06e1814ccc6179c4697e644d198c2fed6f72269467f51b51e7bf5876c28e1fd6cdda3928d37cfe3599af9bef9e581)
    (pk 8 29 0x3ad133ed694cce5972a22729cca6599f85f5e3ad139d25e465a32178dd6cb28f3ac6bdc0601e5837ec591fe1f6cdbcbb17d7af4c582558c982d67d999b68596f711e37ad9f2bfb4fbdb4cb23215113d3f179ec65da0bbab328b671d7b98375f57d5ef01b363f93c5f8347c1f5b589058fff693b31fc8d3f6ec3ecb05fb69f82e6a98dd6f739b385e0418fd9f4ffb3e02d63ffd6af0dfff33e11fc845e1a21461be5ef8536fbe5f6c27d1ffd0a2d3946a387f5a4d57bdfe630fd9aa092999dd6f9efc5b1ee55928d0bcdc597bbe4fb266da252d998ca7cf58375b966586ef894fe31fe9bef9460214dff985b132d51e930186bdcf546dd8c8cfedbf6bf1)))))
    (br 130
    (br 155
    (pk 3 6 0x11bff2d83692db01)
    (br 157
    (pk 9 33 0x7bc6bdd422dd96d49804c9b7917c8e9027571758cfda361ac0896bcbc19024af6cb0d65ef1cedf985f630c8fa9eda6530b1617a302e119766dfd900aede1cd567ac67b5ee4405f346f2f96cec63d208a01cd9913642809b7d2559d4e38b6d65a7be7bb0b6a4d892af875227f049686bd59e4d376d6f9a51e3e5b7c3b49a9117d98cf1958fa48cb5be0b75b8acfec4d230bd28d7f6cf9d6859605cc6139f609bf3a29792b7cbcc75259f7d661d828deedac32698b899e7e7d8be07ab0696808172d0b85e4027d8d071d29fdc662cb18ced6b1087695c7f67de3aeb1ac5f6671b994dbe14b37dd8c178178e769ad18eb2f32008d0b88c64461603f31f6170f38e7a1cb4f60232dd3c76ecc5d67bd6cbdc33de324daf58d8508816a6715782dc38094cf1df33ac59f60a8c0b6dbefe4d93f88fe57ce230cef6cbe4d75b0e58788de0a4a3199d435b09a5fbb0bc062ca6df0f695cdb225a3128bebd7a1b)
    (pk 9 27 0x71fc5a884fe2eacb65dbc903cc7fc57ce1daa02838e162f0e7e6dde9c4c35f1a0c6bf5e6445f70e030d0a323b693da5328ebe64ceda0697bce98920734022e1af4b65f7c8bda7ba45b0c94b62531f39ea6b6ca4df24a05cd309eeef8bedf2d07a33b44d6d996fe4b257be1b7c1774b122f23f9924035f0d236e9e3ba4a6e76fbe5f3cf16f08f21b01b248d26eb354c48416140d2797c3ddb46409dd935893abcf06dba0456118fecdb34fec76f557a495e9607ec86ee4fda319a8cdb23197685e1cd302c14e380709d469b6493bcb19634cb020d73a37da116e9f615f27197ef8b524df658d30fcdb64b5b733093f5e80c967ac6f561b36f745b883f87bf7319ad6db22db678968d3093ce37a6cc59c74c6cc59c64b1063e261c5e4b015e9695fea5b66ed87b7f716dd1127c4cfe925bff3db35f6b196bd5d5809b3858616141b4c68f5a78b6c3917b64d09c01fb89e624b02811798162ddb6da88fcdb710373809d62c611bf661537c8781e03d7c1b9a6ff169af56c2df5eeccdc238e45e4025bb601a6e586349a2c9a1bb3)))
    (br 118
    (pk 8 36 0x4fcbcb46e93477590af4651c51cfef25e1f17eed27dd5956932d05be59ec8b7e42e545bddae6489ee889f16fdeac3498d69847bb499fe4893b6e60330c8b3b6b04681a1a7b6493fb689e581bb2e26d76e9901b8f489279cb7591c0665c58348472f7408259f808c908cadd7c87cde5d7bb2f05c4d961b1cc9fb3b4d7acd01e372f7c93f1376a480ba70986db1fc2fc2dd0b6e6ce09c7f7513c7f65df118c3c4724c3e932edef04ee279c4e49020dfd813984c382e6613f86beda73f34fde609781ec20980fcb61da8c2ea617fe91fc79218f0d113fc35e2497bc96492cdc5834891563cdeed971332d27d417abe26226b64d161bb3)
    (br 109
    (br 161
    (pk 8 25 0x12ef649611ffae30597ddbc4659e49b3848ecfd71e70099d09896c0ecbf26cef99aa74d9adea180b3708039f259aa47e6acdd40a50edb6f9d735b205d11a339fa351c73a8837b8cfad761157fa37cd1d97dee13cfdcd07daedfe78f12d9a1e39d2d89fa8dec8961b17dbece61f9e5b977d4412323cdfafb32f8968bca2bed750dc67136d9d882c4b3db9c69be7bcd0ed96d70d717ab37a41afbc26fb0fcc096e3bd57d57b713cb434f8e43f05bff23d477128c674799aea178d74f03f674c23326a92ec4bc497d1bc930b67acd44df02428d11c0b46c423db3ccdfd3af)
    (br 119
    (pk 5 12 0x19f7c968b22366626cf5a3c04efb3d1989059f80cb37ccb796f5)
    (br 84
    (pk 8 31 0x3087c2b13a8ead9b791f871d2ec31d9dd9871d116176a026cfa8c45b8b2c28cd73376468eb63ba1b68de5028c98b0964ea5b33be675eda13165ebe9e6b9ca168a23f143f5b104cc3c605cd9eb3ed19e63ec6b7ee1cf6e51a402fb0b0691faca5f06f711f74ccdaf36d18363799e226db945e94609f602e567c206f4265b026755bc976dd4b3097db66dfe9a7c4fd0cabe596685bb09f62c6cafb38bec29645a9b5c5f46f9e594394c5f7d7c8bdbb7cc9438ff64b898e733a8a4b71fb658eb3f2cc8ebd16d947)
    (pk 8 26 0xc159917c4fd3f5f4b6e599d5e17a586b1a8436fb8345e6e8b7465986e13d5132317fc96f4a37c6fd8b2598cd7990becf6c4e671781966673da26716babcea5b13c8f456e8e9369b313178d23fec9603ff615ef841ff99be9408af0a6f8d239f89766d91d4361533e96dc617cc1df8b1966c4f7dfaa101a864771c7836cdbf7130f4ade37c28c1c27147f67aa10693d9b37e2c0a1a04473f02c0b1f679a17e8a0111efb5c8ed38fcb15e4765bc75bca1d7c61f8a5885873c7de68cdc159b6d118f00b451b5e4a253e3f16fe378658fb0ef56234dffb8a912afc4f465b65894147cffd2cd532f0c059c9322c7da663bf6f565fcc4b113d144b47113a57cc3cfb4051605cb0db6713e7))))
    (pk 9 38 0xf9818475331176e09ef79a1406ad85e90364a3b067e18c2e610f29e5130c9e3195b98e7deada8162eccf9c98f987b3801d9bfa4c5e5fd303c2706d13e05fc8b28818339a01a4cd669f59434fbb416e6e533cbf8d0139a5f67eec0b71fd3e7917ba46ef82c283516763fb380f7394dfc9786623b680c2f298799cf2a2e71d85319ce4fc56e3f813d9871a6227c34637a968bd25ef8fc7ba2f6e1ba2c04f24f14525d6fec7e796ec379cfa60b70b0b6649b7d1f6c7f11670fb6fe930901a7ea39a4bb74b3e254b2ced3c74eda8a930b98737cca22eb3544a32eb259ed6ccd0de09cb30f008580df9c6bfa4c64d53197c76cf3384f6218dcf8646f6f86e98523f10d621df758537c2e473766eef978eb179af7c7cbe2ac6690ef82c099e4291cb68642f4bdded897913764b09c59e687c1723b9cc6056fa50f2db0a4adf9302815fc8e59a9b221f13226eb738bf04908ca4a2dbf6eb3c05ea0346f2cd1bd240642cf011b4eaf54b0259df30d834ddbc8d67b1db3cc77cdb92050f226be4fc36f9a3)))))
  have chunk_18 : ClosedState (140 - 8) 279 (0x8050000900000040000000000000000000000000, 0x220800924b228208800000000000000000000000) :=
    (br 127
    (pk 9 38 0xfb3063cc14b3582f87c152cae0faeb4c4b69ac88fedcdfdbc7ccae5d4660897fbf615cedc3cfb119743d86cd9b4668781e963465d97c3345298da1eb60f8962cbf46e681118dc2b97c661e477582e4488f8ddc17f352c25f59f2eb5f079f48e5302ddc77facf4aa17c77fd359fb8fd2c8972b383e3aebb94c89d64c8f07a98bea1c0c8911ffafa77cb60be526d723815413a58edf67b3e94dd6d36da4757d533dbccd423f52eeb67b8d5e033b9d47c6562711d7f48974f35e271c67561013d99cc4be6b29a3d2c84efda2b7312f19d1ee9e62c1213a9c7da1b0bc056c5bcc52ecd76bff6fe3cae66867f5beb78ba7dcb06e5d99ae93ea8965dd74aaa281666feb2cc63c4bb2996b51ecadcd705d9c87e1b0bf2adf2e372a4cb68695bbff1790fc1fb4fa4457174194ba44170d21f8bd6f15cec339e3d8e59e6b21f9655d428e48ba77a237ff52b99e54ef53f93e4d)
    (br 116
    (pk 3 4 0x1961a7f2119)
    (br 90
    (pk 2 1 0xd689a7)
    (br 110
    (pk 9 33 0xe3b266d172b754392137b20b83aa1bb48eaf3a94cb25718734689b29964f328bf62f8c26caaf2dff982c39aba2ed14eb15f1f9f7ca2133ff7b8dc5e7dc7e16e55827313ca8b671773c44e616191a2c9234c259cd5d3673cfa174e7c9f5da1f0d74f04e0de97db3dbea2852fa9dca4211d05987195126d4329810e0551964964f62b85fcd7584e66826af74f3ab3d2c672e9276489ccd8b306378f8e591a074573cc2bf4f175aef9acc34bec8e6d1f1c2f2beecfbe53099d2dd61e05ca1c8e2fa32595dc4a65911ebcfa08c5ef991fa2d8aa4b35d9d9135c1348eaf83af92991391cba570f759dbbe757db1185963262ed6692686ba7511c590f3b9818be7247c46f644e658d17cca7cdaac31897ce4939a7fe3966bb5f26db840583cab26d7f64394b06bec16e426dbaee23296455b103e2c6da04dd7b21b6d3965c52a90b9fb447f239c574bb1658a985f19734a6e2011b6bdb0bd5bf71a703f94e25c724b8964277398a5aeb9c7985291277)
    (br 173
    (br 177
    (pk 7 21 0x108519ac38c3d9996cf1e6089a7d53b06f1f43135d47b46cf23cbbbf1279b2cb9cc11f3b91eeacf39c15bd434fc859ee72f974ea4646f32ee59dc168a232ea504db36712e6b9c7b1f2300dac67cf072ce7b0573a10c5dd24973ecbe907f7c4d2e8e439772d0ef4c39cf927259a1ce19477ccd5ee6bd)
    (pk 9 27 0xcba718e990b9db61a3da4bd5f3210e4e1d1b64e1ca68f1c8a7114951670ca5be3fe61ca9df373d0e36f64c123e36246a28f1dbb0fdc6f97abb93653739980b47432491ba945b634a716765d26ec682a868899ecc39516bcae188480c6416f56790abcf603be6c9b62fc69ed8631c4e0fc221cb54299da34989213bee2f9e58ea0d19daaf60d922127836e0e6834cfa66ce794fc67bf280ded33bec9d58abc75298bd1af8dfcf4fcf661c5e3761a509382dd80c6d30e3ecf1980628b82fa47a9834f17e66a215c2c859e46341d8de939d88058d36a3cc5ec5f3117c32c222bb76596fe9c5f920f88e8a763d21982637e9cfa8ce90dec8159e942b99a365452b96d3e0a8621cf9bf2783a60f4945e266a30c379e0b8a3d7d57b1886c97b5747b82c72c490b949435187717a31bacf76cd85f8106d2402fe73f1c96f92428de05c05cce765e844333d82e063bfcb12def982e4df6a8650eea33ac8936f3bb8ced75a23105ae8767b71ba41b50cb44f3a964ee93665707c2dcdb66cba02067d7480649088d2272d35cdef))
    (br 189
    (br 87
    (pk 0 0 0x0)
    (br 91
    (pk 8 23 0x34cd0906fa346913ffcdb7e0fe7b0dce6ca399a0461d97891f2d0efff364b67bdf83e05cee5c13ed865d3337e5983ebafb04b0c4d038290ee9658d24b7ee5df37ef719828bcbedfa1e109fc384f0ae5e5bea010ecbbc26da95474e3f620de67e8867430afce5913d2cc486dcc27f1182675d05ba4c59a7b1bb7cfff3b9644f19eca92cb3dafaa4b19ccd9b84a3c5636d8368cf2af)
    (pk 9 29 0x9fa311ed83659e6b364b18a8a68365cc39ecc7e3386c8c9afb27857dfb88cf59a6b7c37a4e24232f7c1b6b968493434337889f87ec4e677da306787e1eba27e4f25d19b27eab8c66f143f2d8cd27a59c4684f211d98b1ff4857157821e6b86baabdbe775f038f6a5e5ef91acdee069e098f1a2f12f3cc4879c3924a6a34d676d4b6a2cf499db34936d6ccc38374ddf9b566b36595156e3392c1e04c8c4b3b75336860ed1d78b34be7334c14b738d1b2ce6612d9db2621ac12fe19661426efdee047b135db489670e735860f8dc16cc05ce1aee1d43cc4e33770d49b0527ec4fccec56502e36a4ad9da3abba58eab2027d11dad4319f4b7c626719df745239ce34663352c9ea2334ddfb8f91c4f1991a89ee3c7dd932cd559869b54330d6934c13db9d31e1ad9c48344fb35223b50c27a326c907dca25b3a8a865a9edb2057708966687614167b7d8bd1b8759b120d85ecf09069e342f4d3e64ff573)))
    (br 171
    (pk 8 27 0x6599f48af89c3e5f01a36a1964fb118da09fa4675f77609d2ba26d111856f8ba4d020e5359bda51185db45a6cd97f640219c0aeba44f46df79aa1944728cf7058dc068df9e5176ba5345d46f1be0424896fcd6cf4b0a29a5765b099df2468dbedbeeb24397281ebb86268cc51c1728ed9edf89eba340259037a586d33c72587a8806b6df844462786c0fc7fb05018dc3e2689b4496fb92a1b7c1b2f0151d7b9893c3cebd)
    (br 193
    (pk 7 22 0x5f30e0f1d92cb22259d25b68dee9e5b04ee774b880302671db7dae4a160d83ef6e6233dbba7e60b0edb7a9edef4d1ce882b7c30f4eba61232696929f7d2757bdb67b0f30d78e61b3caca25f38c2e616e2b362bd)
    (br 107
    (pk 8 23 0x5d26b2c1adf3b819f72c9475a24666cbc2fae82648d6a72f8665e6c86982760d395795c1a66e9e11250b73069cb96093e92a8a3eae181d2e8ccbec380dc130534b43e4653c8713c7237df74e5ee6673ac7af466b98ba67c578f4fd7aeb35b34f2af1a53a329d2f38447043dd6e33597c9a7559196572eed89236a9deae6c142246bd11344cb8f25019beb9aea9dea03ce1c808d3872f23dcec397e5388e92a72bb11569e61dd69fb6d7a1364bad869fe6925d543579e5ce4a8f5b16fa3c4672ffbcd908f082fc21da3422571749a66e7224c24d6fb9e4743bf53dd562fbaabdc5ccb226e18152b1)
    (br 122
    (pk 8 25 0x2c7ceee723e494f25bb01b78da593ba37a86db67c68bf12f2447fb759b8702e1b6a2fcab1d8f8094e187a73d9663c6e5897d759808f346f0d4bb183847546c4059872eca6ef0deacdba798848495d70e349fd1194c4f6db33186b339e4c7e6996b67b91b2c76e025149988bc7dae7735ecc2d3e4f0984d2ec1250f9adb24c02661d24fe43b04a39211f2c1e368dd924c460a76d76fccb1a05b31c8ce0432bba580aa1da30daf731c399ac4cd31a2178ce3cc1a18c574cdd98672e1781e6ea1df21a0227f83c65d3e6113342e31b350c4bcb3db82c5e5a1dbd85e342f1f18d99f326ddb78c1a72d9dd964b50fb4771b5d4673aa5dba88acd4e03af85cd5e794d)
    (br 151
    (pk 8 22 0x19d445f30708920b85b60eec9e574d644a86333aabc92fbd7178da096180b6d43733e4bf24eebdc27925b616ee6dd2c957969a024ba19d8649d68719dedb617fcb7d5ee633ac83a36a58c3f02a8a9105b3f84eedf6d9689e7b17b9abc6bde1b51fc249937a989aa44ecda8b0daedf58dee2f7bf9c335d2671b70b74a7043b7d4357b9924f2db2fe59560a036e636a5a3c1d73adaf4db73f1)
    (br 162
    (pk 8 23 0x6e179bdbaee17a81ea7189d08c98963ef5716ed775c7bc3312c2147b76e3b8c90edaa669c965ebbe4956e2dce5b53543bf50ec9e497b35c3c6d5d2c9d48929a301de1c128f11c69c73da36985aaf523dec5f96574686249e0e86785bf24f5f706f2969ed89cb20ebda8f929a8446d023dbe6c7692db771be0402cef53d86dcc3046bd5c491dcd920d0a496236b3ec36d4df068dc76f5054bc91f28ad53056574eae63d648e4be797129e753b94cc4b28c89e75e86d81731d836c34786af4f2df2fb9c156def)
    (pk 8 25 0x7b7db777d180cb46e023b0d32eeca6b989f7c6e2e8112c6858f562021c2c06377b80a37a3d3404be389eed5f028edc523a63ce05cb85d025a0b17b9d8766c27f4f6f2c896cea227e74fdb95871dd9cc2a8f61274b8d08a43b05440f6b2c9c83325b0e609c978c4e27769ef08824f66a9648d8687ec433189fec06b4f771b86a4d86e50f9aefb92160cc2cc381043f538bcdbe3e5a53c12df24cd67728121d01e87e9f964a64774a9d2c672798213a88e9032271b414665930e3b2df1ee52d09724144f0f9f4d51da312cf9d3b9c04c38dadfb958e8ec8d1fda01a68596f236164da19be033e91c4f29d2b5c1fc3249d91bcdaafb0ccf6149a05ad62baafc2e6bd09272c302d9dbb2ca88da1a23ba816042f77c24917eea68c765cc157ae73c97db6e2df5b)))))))))))))
  have chunk_19 : ClosedState (140 - 8) 279 (0x250000900800040000000000000000000000000, 0x8008009249208208000000000000000000000000) :=
    (br 157
    (br 179
    (pk 9 27 0x2686599989de7b4ec2ca1d8edd67bec84cbeb02e6e26a302c8549da37296b2cd4c2b9793e33e53da7d3de649f21af1752937a4f0cc3a719cec4f63a6385908b6cfbba2e8f89a9bd4987f66d94e783326cf31df6ddeb1e4a4574dc5256e84eb0a212f29d29daf787dba6382a57e6199b58529a776e8bd66cb359087c15f69f13785b74949f598bcc7af5b1b246fe62e91bc34d0b6e9863e7d298c70a59f5b3c05e59b84d3e85b3d180b4d4de0a3761fbb548165e48e83a94e94217a11fb0578f30e1f2e84756f05458f59efb18e8c2cd8eb1b3ccd86640fc8ea51b949bab1f5908bf6ceb03a66d6b24de8d9498eeb1e4bccb31c5edb3735867f6123e7438794d05fb4d65ee1876a6639b633af09a1d7d178c7fb1c3bc8cfac5956e0cd979afb1d94abc7d99a2cb22f2936d9d5c464add359edd8e82b2dbb0893eaf61991fb13d26c481be1f989d910521199313c27fd8bcffc8e88e8f18e85b6a7109e83d2f50d5f2a9761111d1ea448f8455b82f7db3c6e42c1c88a62b975971b67c59844425327945930b9f622ae1a4dba8453e13f08e27a4424a931bb1212539348c6e8b19b2d2653213ede85e62757af5f6c30b3222f4add04bd8f344a983)
    (br 174
    (pk 9 36 0x22c293ca787e3a4c34f5b51bcc8bc74ee3b77cd7ea998765f8adf0c5e652371bb4212c486e0a647385dd7d8ed0add4f832a484c88bf3e62fcc9ac34f2e909d8dc459d848690df7645979bec7c76d3b0c8859cbb698370e1434b3609296edf30d6126e2458e876e7522c743e244349474c1824ba2bba19c4e1f812a604f991bab730d5e7f30e509830cfd8643e093064f63aa4667cc9122c2def6ecde3ff3b7d8e3bde644dc9bf0cc3cd86e488edd8e8646929b743b4fa38eec31833beac19a1638760ec54bdc3e707d3e677da97bc139e13ecf56e6b0276cb27fcbc4f989fe624466eacffb12670498345bd8f660ac87d093fde4ed9f9dcbd90e2cae9576dce7e924f4e539d59e7717ece3b4e50866965dba4f44af4de4b53a4e7d5131cbcc1cd5cb3f60e64e4d2ca9d9e56ecbb39df7d2dd9dd44f654cf530e5440973eecb27ce4e5e153751cf657d1359d34ee32985b943774fa3)
    (br 184
    (pk 9 29 0x213b8b7567f92d5e6012a7b537b776331c8b58c7660cc716e3ba982dc2ceaceddf65b05272ae3a15392cff0e4a6c660df79131d2db76791e85f9dba36c89aaeacc1bed27f33222fc9e5228b137eed273915609167a61c53b8eaf32cbab0bf2785fdbcdf66ef13826cc4dea44f59bab3ece4b314ae89fdae97cc7ced19d1b539662d34f13c3e9cd8c7a307ac7bd58507c7ff6d5796c1d74bab1db8730639108910a3cab7377f313d679b0e5165d7cd662782df7ef19b1d8bf53861f4673eb23da4d627358f454c1884cfd26442e27bec3db352097bf3c0aaf31d9667505a6fc4ef7825ec673b6943cf66d0a474ab849ff1dbbde6382a2c8de44ddbb98313df3599ecbc1c9ec55f33e67b153d178723a94eff16d3527f9a363b6cbec16c61dd79835205e7accc8c89d596cb2eedd8b74de47e473d8cb3df7ba1fe5b0fc753937eed487ddb4763ea68abab1ed826761fb9d276d44fb33fe53cb)
    (br 176
    (pk 6 21 0x491eca6f7928e0abc5b4fb3d49c96d057bc4f7d88c72ee6ef36c88ceaf63bff3044f1527eccf63d)
    (br 199
    (br 133
    (pk 0 0 0x0)
    (br 207
    (pk 4 7 0xf58935b3c723e327b)
    (br 185
    (pk 7 28 0x11dfef7badb25d26b1f913a9d16ce4b0743d027abdea477b49f31394cfc3382639efcb7db0c19e8752b626c78ade45052168d8293efbbeab0c5b36e89ff50e8de2748a638bdaba3d7d58b78e33aae8be9)
    (pk 9 35 0x290ceaf0b460b346336452282dd5f16fb122a96b395397a09f1619948af6309ebacef7ab72985d122cf427e456f23a4dd6753bb2ecdbb13a9d7a05cfcc754957f6e6466f8b02d193e4dfffb132726f61dd27de084619cde7205e13756c48f4c27ff816c3b224fbec7c9173c5386288d661fe46365357858f5db49f0d25947fdf636c2c48bb6a458dc9dd23ed37985c1e245feaf27c2bab1773c6daae471eb3d26161f638a66f4217a7a16b326a9cff76d2ebacc70fb05ffe5885573597566cf4fdba27e7b16c4ed4464f8150eec4601385d22b28b29cc9c52c393eb57effd9e1ce098984688cf4eeacbb7f7b2ecc4e59895e9b7627237d8ce841fcec32fca70505bd222793efb7381ced8bad6164d578baeb7dbe6961ca7d4ea589c45513cf4bdcbb1e4fff6f2c93f4b0cc8149f538856352c48a4c839bd43f67c42cecb6ea45108ce0add1973acc6753b6a736ccc339990c5b04c753453d645b05843e584f1945e26880b7b867df4c786bc741e3e661fb3c6b0acf6362733ef4f6e6b67992127c0a199a7bed96e97385dc6c439b26a902effb74c75b))))
    (pk 7 27 0x1573b86b9bd4becc32b729299bd825b55c54a60a619983f5e7260c49bdd988fec2915d277f8d69a60d5e0f99b38af522b8cd667a162c6a53e46c3e6a93e0bff8162bb0fdbb306af1f55d78919d679e0559be68db1cb1e6cca2c121435216534deb36e98e8bcb21))))))
    (br 127
    (br 133
    (pk 5 14 0x33e5cd525522844971bfcd4908857496add7bc12f5)
    (br 93
    (br 121
    (pk 7 22 0x4bb2cc52bf794de5301bad6331cf9eb865f355d9f298587255f67fcdd2f1d59f29aae4beeb36d803eb63a8db6c54f277250dd48949ef782c278f9ee5e13c2a118efbac69365b3e27bde471bf5609e5e0b215221f51415572502c977e4fbdcff83794c1c99756b298721679ae76a443bdfbaa3)
    (pk 9 28 0x3ab0bb4221d71285974eec4e757591d1bd5bf0172667c23f30e5f6840b63833bf0fbd566b19759e930308c2f0871f643088f5aa0191943c8891970770b4643ef11bde334a6d943a9370d7afba678c8dd088ccc72550d2e627036efb991252bd48578e07dee37420b4b8752ba337e6fe4d4828235d2b8cc85ee0aeb35c2225773abf02c8df4a61b9910a033d8cbff7cdaeb33ba36dd13c163a785fed85dd66b61f87708974f546e9129164508fb9f36a87227a13e67b0324d2a97bc7ccbac4b6c2c840b31d0bb0fd089d8bb9e5ab763d97e3d8c91cd6eb2d5bb67d9b74d7971485257ba3007ae1ca167a36499e58e8917b92a96e9199e166b9194f0fbfed14a57edf96a5a7be62d5ddef3adbb6b55cffb8c3eb3463760828f7ee7b818f703426ba52f0b3af358691951c4fc329fd8d9d82752cebd49bbf78a57453ee29252136d931b7772c6553e50e291257ef6bd6e9da112380d8fc532fda29377bc5d03e16eb0bb6e996deb92e9f15cb))
    (br 189
    (br 53
    (pk 8 24 0x1e447858b54bbf056d9f3af02d8c97d23b04a9d7a33c2813bf8440bf51b6541e7d669ac96a72d94f5e6ab74b68289ef52f1d294cc3554fea0a4efeaf26b13c9765e359f7342a149519ea6d85f22825969f951db8758cf45b7b735af4add89355aedd2fdf9ae9466753d42c0b3b6592c7a0ab1ffe36bbf2570ec48253f29e623b05b2c1563236707a6ec8b2d26639e399caf3cf3543d3b61b132e0b55b4d395bdba53cfa38ed73af591cee5d37ed6cb67c9fd392c3b9736e4fcf576e44e468fed)
    (pk 9 26 0x1228b6153ef0d9b1a7b2ee5ce1d8661f6aedc4bd8c70fd233c35dbb105db0d63915ef7b3558918963663b0f4244aa176b7bf0b7d275199c8b6176dfffedb339782c146e6ab871cbdd963b7566ddf33c94b3e0daf662965b18caa2a3167c96ed051cb6cf387570921652b65a8065e61c8a59f5b3e61a5a1162576e09339b6eb3e75e33355d5efd2f9a769b6392f2da4da9c66eac37e9e0a769e3fb85bdfc90a9959a6a8795bcb095523ab67a62f774f14d2205f565d6d8ce1137f976bb733de8141e2a6d99a5d4eead664b4631d6193def59ba78547725d2db55c72472718fde44712f867a238f4bca85e635712949c8a7d45b258ed63599ff5db8f54e9763f673a4ccea2db2c14d7ebf783ff089529ee329b0fdef3392d2e8c2902f7f088dc944a3d05e93acbcd55db9afb646f1c5d1358fde589313a9bf3d3548db7da1d97b2e04f2beadb1da33d69d87278f))
    (pk 8 32 0x4b862bd6c4a7abd2f59d895249f780b3b2130fae3b6f4ce5ebcb76dab7524120b31df8c52e0a2feb0ee9c52314a92547ceae8c4b9ee9ab62f6bb6adfb2c2384f2df684f2f63a67fa4e413872d57bdae1be185da1189ee09056b93e1f17debdeda8f739976583ac3938f53b7ccf2f73ea33046e4fbdc012eb48a1658a519f69f6bb3f2700e110e65cc3cbb18b3e5e54cc760313feec7e933c7719885fda0e9e4b646fa5661f31d278bf6bb2dba0b7cdef61a5e488d2cf5a7094a9ec784224d0dcac792ce5f36252765b5c2a8c37f78dbd5842978f7bc063709edf80c570b1e686dd0e59dae317b3dea3a09d9ecb15235d))))
    (br 133
    (pk 5 19 0x322760a16fb2da326277b66a6f23b5d48a4bcc71bbdef52d412dd)
    (br 122
    (br 121
    (pk 8 31 0xed446d31c8fc848cdb3ffae6b88e8778fc31de56fe72deea76debec42517976b2d1c26bc7889ae1e45a7eb32f48566fb0b723479d85c287db3b0a291d943a1031ae62761eedad3d8e909b28cdbdf9365e87bb87ac7e397da3dbf58c289ded913acd6367c1e0bce26a349f788c3cfac594ae8763d5307b1646b23d51b6dce4fe2d66543d13d9763967a454aa6dd248cb236b34cfd202aca6dca6470190b7e9f9ebdf864902de5bf4b9194c8b61b9ca866cc86bc22a8f48d8262e73b0e9ff83f3f11dbc19951c96a244ce8b1e8b39e974215490a07f5d48a484152e462379af1482e7fdc2f75c1ef4755e7b79553f324913f3cbdc7e7be256f165dd43bde3d58ef757bee88b3327ae92f)
    (pk 9 26 0x1abc5923f4b64f6c108fc4705cbc0b5301b5ca8bfd4f646914b62790ed99f3c47ed0cbc703e3dce61964b67576824ce621d11bb52e0e8142e6aabcc5f642e7330972f3d9b72a7201757992a914966747e273daeef374f195f37d96c72a1ca66dd3f73b34ce8f768b22a2f3479e5f667ee15e664cd5a6a8d965f6de833b7ae467bbb65c3d2a43866db10f4dfcfc77592f18b0ce4479531e9093f76ff0f9d344d2d83a39f78c15b3cb12f71ef6277b74bdd64d509e7267315d459162697a86c1d75bc1e3d1502e49a6bcacb3e38f6e873a94c65a6fbcdb153ab3f864b1342b3f579ad8b66da6f682f76b74ea0f4d5dbb3d138542702ab3ee3d7bc479a673c8c7f5e913459937dbdecf17829189e3de2c8fba2ceed76e2c848bf0e87b59478c8e3cb7bedbd582d725a2d74dd458c92c976cd17ef56099ebc7245f3d985e1949bee5b449facd7adb3b))
    (br 162
    (br 121
    (pk 8 29 0x3ff1ede2c0663abcc121f0bb6249f23320ca9cb50febcb9ff8511e183a1ea91ce0a7add1967d8fd2ebd55c0bd17af0e5bcc7647e7167aaeacc8cc3b040673e1917ae0f362bd9f8b7867f9bb6ab702e6f8b30e6d9c729916dbb5c061f2eacc633f58d572360b0fdb92e9f35fff3b148c70fc588ecfdc05bd4c56f27c7a56e64955af166b819ee14a43dc32a13c767960bd42ecdb8c807db5d5b769bca61f37)
    (pk 9 29 0x24cdd9b82c5fbd508a49229261342ea724505ccf1397ea9ba91189518ec4f9b5905d94757d5155b0c7c3f8f323ba2fdea1b59b0513f48add4dedab1c9e15c48bf7ac224fad054eac5713b742a0f4fc06db33c2262eda151f07d3e47479365567db63d70e62cbb61fb34ce51d5b5a1aab5744fd6f68c8950a37322c6932d8dc9ada87a4f27c13adf78549addb36622915acd3c82a112794aedc123dfb93fc1305aaf5ab8370b5b40bce304176a63b749b6ec3ef6eeac2ec5fa5c8c3d669d2b27b7ffcc5827ce5c7dbd2de6f605dbd918aa368446eb18bf0dad505c4e2c8a3a845824d5e9dc14c3cfcd51e9896c13f693eb42a2d2553de9608cc13ef76def27fd6153ebc812edd4abdd992ad5c59cfd19edc960b355b62a46ba149ef3836d3ee399c30cc30d6cfdedd25ee0af56d466b6b2a9c97e7354ce7609b4e46290ed194e3b1bad108eea6f68a817cf67441ab664b2d51b02fe6eb27def47ae8b))
    (br 182
    (br 121
    (pk 8 21 0x678ec32a476b352333b9c873910ec9e0336c528d080b8cd4eead2edd3bfb0764f55f644bb533d641e9b672eda59ec87aeedd199dbd4062b160e508edc3acd9e6e2cccb1c772f11e429fa2db236f573b150ad98372a033b9781dbc9c83a47e0a9d2ecf57a31b6ce7931dd690f4648ee93ef09e7fc76977bcc57a327d8dc161952ba5661925cd3fe46c7684f44ae7ffc324fb9ebf0c52192a1542f51f7faa4f8ed9b491c8e7b79f709acc43b61d984f8773acdf75e619f567fc198ca5c7672f51225ab76c751b7492032ff7)
    (pk 8 30 0x290cc05a96b5a796d6c98e9307944da323d14549bd988e3c1f597d80600baca9c0bd1b35a6667a93ef9caf396d7dcf72c8743b237bb1167de759786e94034faf278ca3cd766fb2caf5ce4ab6421ed647aa72cc9e4ae73a58709ecdffccfda827ad5b06f66d6194b6e739072ffc9ecf5db827074d53ea9cdb0e6cf9c7a462dbc9ec5bc1af7de18b6eeca64f85baf587e1a589cd536eb1a5c663d01a4cb47b46c332421ea9197606773e98e332360bac846eb28b0c817190dab261be93e6b594954fff0e3d2568dc92da89e5e59a300e2dfc706f66f7f51650f48b22f4a0ce180c66f559abd1661e091f3865ce019e63d1633578dce4928b29678a68e895))
    (br 121
    (pk 8 21 0x27945d5a4dce0593ceadd0f94b3d65624cff78ec0b426262d2fea2e94f2899fea425d39d2ed8b353ebca290e2f6cf58a287e8fb95ea60f08528c8252e44e9551e546d95331f70447956d8753f6da4ff059e4fb12279dcba75211d5859da5c3b8b2889e940b253313f520ea2ddaebafbd19e846265ee3b75b355fd2721bbf6f3f0eede61eeabdea16e058aa12e8fa66eb07fdc9f01676a41779e3b8b54719bd5baeb73a361761f2928e9aacf61cb96f7b75152a825ea16e2793e42cf4bfbc1f2fdf825972158daee1d66c389edc712858bcf7eb3dedba2df6771959)
    (pk 9 27 0x39caa114b87d798f11dac8fa1bacb4f615c176b6d9abd134cc33f707df6776b89e524a2ab22c9349f6ec89c96a42fdfbc89e0e9d5da7b2574b9c595cea2f2eac844f2583a593db04958854cc153326fbe799c619936e8f2533855ebd278eed73a889f986f2a5ba7b0599e95ae9a19b58e733f7148bdce6dcf6dd31c162cebbab7b8b23e9263828ba70a94568e4b516bac1e5e29677bb0c668baf0e5f6973bbad5e4bf78ced72516e08cdbf213db0ca389c2bd2397bd74c3f2ea117398a3c8516e97bcec23fd4eea259338bdda1633eecc39d5bd93f5230e1d24eae75d78b47c0b19c307c4fcf24dbafb179f667ee194fce453151793f160e4f665ea9305834bbaae53ae07c3927b05d5b6a32770b6edd6f70e62d976620925ba41a5ec914ccec67991dabc965befb3))))))))
  have chunk_20 : ClosedState (140 - 8) 279 (0x250000900000040000000000000000000000000, 0x800800b259a08208000000000000000000000000) :=
    (br 164
    (br 121
    (br 116
    (pk 0 0 0x0)
    (br 104
    (pk 8 22 0x7ea8f863ae2f2f9fcffbc9f4db035bc561a409a889106ade663fe0aa01be97c291c572214c06626396a3b6458428ddbb26e596f2df4542636e15cf9f390ecd8f42707deb05c065f23f1d9fc2a936cb23b66b08a1d4b2cf42a9a0d58eae15b097ca60eb6f3e19074db2a8c3cf52ca5c59463b1eb898a2d48d38eac7a0acd3f6ca51e176c34b8fe793b2c68c8f48adb7fe3b7d0b653ac1a53cac8cbe79598178e994e45996f25417656df99b84fe7feadc7236cab0ed5577169c9)
    (br 84
    (pk 9 27 0x1c439e738b9d34f33ed9efc491aca91471fbf9e9a7e1f7b7a6b32fbacf2b229e2fcf1987bd592f16459ba59714fdf315b9c03bd3cb3c67b79b3127fcec93599b6928ae5e8f358c93b3d72133eb2cfe648524c465227d35ea5c977923613a7e6c334dfe9f98646daacf882e5f1d8c8bfd58ce3ccb53151f41a0dcf850a4ef080684db1dd94ea0ec2c930fcc5bd4d87ed7178914629bacfadab22d766c0637294945b2eccb1b0c84374cf51963a1ccfd91522d36db88337ab8c799b6575634244146694f997803395226dc8ec284257cfec15a68dff5723c656d8b2e27f65a3c5ffa3d152def23b4594cdff5633a719dc516b19099ffcfdb65206bfc47e7fc71ef48ca584e3aeea257eb6bca87644fa08faf7ae2467d33a87e71fec4323f67d6b8bc92c88bcc4ee81bab7f9fca5667da3ab884e2ff38e6d67a63ef0a2dc4c89d4ac63b6611595da6b28eadce642bdb698d3d31d06e9d39edcff15c7a7921350ec754ed3cb4d)
    (pk 8 20 0xb191beeaeb37fecf15b8ecb698e330bd185f9e5f3e852495cbd679d524ac0190c90299ac6cf29eff03ac47a0549339647a46e2914b321f796d3fd17a602ade664a63b5d967d2917a2dbf15c359e2b7924c935722f4fe61647af5cf07a348f4c64c4cedfa8a2c674e73a861d51624a7964e7425673ba99f4a153700dfe0acae5e4915e2c7fe3a196ba31d49406fa59a90f74c32498d24bcb4c8f2c92d3a74d))))
    (br 113
    (br 161
    (pk 8 31 0x905b6edba1f6de592dedc54694867ea4fb5d17662f35abdbf6190bf5896271d9c4727b0a9ea3b03ef522b4d9addb32f56787e0ef76126130e8d0aed9bb2d0daa2349f15af0e46789c2bfa0d7a9790850769fe1e11dab722b12031afb6190fd9b049f589c5b5f69b3e2a3a67e375dbb13371f863bf6b1d987f7a6db384fbc943bb4a67d5f13ece09c6ecd6dc78bd5f478659db6530f322748d5f575c668d2904e3732c3d85f3fd0146e65bada87cb564412f998efb59b36d73d93fc4edb8090532da8686774be19fd36c643f886432390c84868296ddd978765b2910f42ff)
    (br 84
    (pk 8 21 0x1f62d01d8dea0fa170d1eeda6adf37d95f840ddb2a230e84815d64d29de8532b9630d7dc3be6fb1523330db0ac212cb0299e680ee191e2432e27da3356cb3b0b42919aa7dde8da7159313ab2cb6e02f16b9d4066ad8c5e0ec280dafbb374b45fe185215c5ecc885f5f9b69b6a4d45d9b6d2f8bf439f45b0337f5ec4e750e7de18c7e082b1ece1d4c97d7af623a3d48f137e23f0fde6ff0fcf67d0d4a3de661503068482a1185b664031a43ae5317d66dd997d7fa3eccb4cb6757a8dcbb716e7f85c3be6b315216dc68e95b8916bb4df34632212b30250b091be65eff)
    (pk 9 26 0x5f84cb6bfc191cbff872358c5b14e456f17edb36c66199ac7f9d76fb5ae64336a87f8693fd251d2a2909f5b35f4a386b39c37499b2cd5239fc6e7d6bfbc0d211397f864127f4a638dc7ffbce1d1daf9b128ccd6f1cdb3fcead3f1b968a83acdb4db6b75e2d025fe5ef2152c7863c8f3d593e6380dfe3eb598789c8dfb5c72bc42342a1dbfca55e178d0ff5b9bcd66da3aeb8ff1267665ae35de8245e9f79eda67cd6645fe2f5f7cc0a8d4de6e2467d844f1d89def1d1d0d6c4e649f11f99bc8125ef980dfe3eaf81ac8bac8c9f3565a0af2c3179fc0647b7814be52ddba4fec33b6efd89585da9f9b682468ee44c74596918dc5ecb4d1c4c96317dadb78623471348fedf30b7b6465421c3bde734c52cd108998da75bfe3b3f8f3b671af3225efd01873ce19cd3c697af6edd35569cf861dac6f549a8b764f96a30bf73b6ca855642b6a4745d981a791e7885290bcabf4bed3d9)))
    (br 101
    (pk 7 25 0x2133f8573791f948aecb2311d39b68f65ad1d436a9fed6f31781371dd29d4f056cfa729c69fd962bb8b756c33d3856b652cb7b77fee211bfe33ce2bcde63cb2c6b0315d848dff9494e5fb26d8b656c266ec91908726f6b6585c3cc9132dce5b01be94eb79b13b1d074fa37234fe86429a5f7eb760a0f)
    (br 104
    (pk 6 28 0x1346e1a6b75b8c92f19ac6cb09b939129e11323ae078dc273e8c765db08dd96f252614a1f2997c6bd366b13b760a3b0a56d979b)
    (br 110
    (pk 6 33 0x1f2a5323f6eba7b76a1dda9fb363d2cf5ca6753e96add2570eb191b0c5624faca469bb244145765acdc409397cc1e42cda7fb617e9bab7f8579ccfd1669fc9f)
    (br 63
    (pk 5 21 0x2693689ad1163f1ac0ca782e4716e3dd6ff28ed8fe1e053d13fc4197f95d3f2fb9c668b)
    (br 130
    (pk 6 27 0x540f1ff191cb3f3f2da1e3b47e4264fd4f74f45b6c192ac4634382dbfeff66c8c7996a2e9cacf1cce8f143bfe1116fde33f3807432be880617187e54948dced649ed)
    (br 118
    (pk 9 23 0x15dd664eaa1b2dd5b7448be64f9aa6b018f26b08f0f0ebac7f2965ba5e4c4d6075c79d7ab63ce7c2c6ff0d15bdb91f173af566fff6c50e1f6511b54e735d13d48e6b6dba447c57aa34e498bd300f23f2139f9e488bacdb5f4c83a075d66dacb239e516a25673e7c8b07857cfb6192f39d3e0d252c75661a7f8adac752d9fe7900f2cd64fb1db7985eb3e56cb29216dad8032b75bea2dce32f9e88567fa5c125e075b6c473ad8bd3f24529bcfb5b39c62568f5116dfe4a1121303c7f2dc91951194b4bcaf23f07e3aa185ef25716c84456645e6da7f45a8b9e9c4631010e45560bfc621bd667d0f3ed688d3e29cf81f7aa73cb54a8ff4fd82a7327f739e6d37f54e7c2671db23d4f3798ffda610879527cdb4f3239c79cda673d5f80653a399dfc750eed03487e581e570af84ede61965854a5f6dabdee2ff15f1d0ffa76988e9d62caff0f16f9d3f69b6cce07a9f8af4e2d545c870ae2ae713fa67abf01ab6e2ff27c8e6ba712655aa674584e0aec71ba4d5c711f227fc2fa775bb49f03df596f215308a8bc7d561f968c3f7f96d95911fe56c116f0cc21f9c794f9b68a5ad6665a6644a4762b93f16c4cb2915c8e9f83ae2a1b74fe6ad13d)
    (pk 7 25 0x31711960a6b01be6fb5b376056ea23d22f0cf386d0b8fed583d369591e05cddf145accc97a0b8d194fa7fb591105500caceab3179edba6452c261488bfa47489c6590e4448f47a70c8db96548ccba1ca715becea624765e986d3c9ad89235e9fd16e71c79cea4753e9bb6bd3e06d0e3ff8ed8c55e1e738ffe2be2876b3fa4b2da6937697c7a79a2eb)))))))))
    (br 104
    (br 121
    (br 174
    (pk 7 23 0xb7ed02bebb680c9a2a77529bc53f32d4c71586e5ab6cc8a47c7fe1f3b017910a1df56530ec2626287322f2d30a3c9531d9e8419c4d2f8e8fe792153ade616ecf01ac697052f0554b4db62f15eec19791e41efed302eee2a0bde535fa15331e704e34e8c03644a70bddc3b84b1df36780f76647b41e235b43216191fd736c1dd3a34785b86908cd84fe53bf)
    (pk 9 30 0x2133661850ee2d3f012143e2450a903d1c8fca6297f0bf2787a66dd8ad2e0300f2ccbc22976d6ec56c25e3ee78a66f32c2c0a9760afc661766a8dacdb3c56058b61815840a2dd3f1c9502e990c90c8a9658ccc7298545a5c8bc261922ba70564efc05b8bd45731d76271d856f9e59ae1efb7778d8cb31d8e7c16f37a8a1dad4f52f05c58579b0acce03658697fe6be682dea5a8ec16cc4fc7cbb18ffc77ae17952c9ffd14638518faa9f083d7cd1bcb2c65f2e04c0bc4816e63bd62c4597f2d84cbf9bd5db4ec0b66ffc57c7451d4ba117fef981362454b68bc7cd72cc76b1d1390af9e3dbebb08ed8963a346e0d8981719c7b84a79f4c21e2cd3b6c8f611a7ae6872cf0f853e68db093473961d6146a5cdb3b370e43ef6ea70dc27859d876341626a405ea4cfe58af441267ca9b64f26f11d5bcfeed2877d7929bf466668af10cccff58785be8bca9e71590a96704178ae52f2ed4d1c42dfe60fe0d394e792694f1518f119bba333ee21e45d82dc5db4f5aeb31587784c1478605633db3397e882586eb23c31d7c1edb671588ccc091a3ca6b0d2e5453c667f36d9eedc48721f99c8fea97a70a7096595668ededc8c57825157981e554fc6499))
    (br 110
    (pk 5 15 0x15f1d3109e493664098474fa53052de671c6eeb25)
    (br 118
    (pk 9 31 0x1888c46a5974e699bb699591bb8ddb3d2bc805cb9586c963a60af4dba5d9f0699a5724e2c4e2db4dba253bc8492a5678ecd865797711b386de99799b2b3d388a4f246ef976c75692479716fcbc8eae0cf539b2f8442d71624acfb0d9e9f85f57f78a752f78aeab8b652339343866592365a112563a3d65dbde777d03d776099cb6b3cb3bbd70590b8445548696d31c2dc5e60f75945dcb666f4f18e4f1c88f6cebb31b9848f765e6ec6fbf16d1b98eb4f59b760795d863347e3086a9030be2c7703393e7e3950fc73597bad89cb60329c6b3d8678e67f10bce4d5b375d96644f52f458c75d863903f042b447597a2d86474e6b7118e6b7e5644c8b2f3efbccb33f1323119e70d7b570c1b32a1cb3e792b182579e7b0bf7e29cbd82c74a46ebd50edb4cf15f10dd979dd9f2921365b5d89cae2ab0d9acbb7bcf1e49932ccb45d3986899b80c842fd708e9d2aae0d9277ed36ced8981e8c1bd7ab33b)
    (pk 8 29 0x1733eb4670dbf2102e54a4fe06be46533eb5ccfbd1d6bc220511d17f1f813f6989f35439662ae276adeb11978b587ef0a62a5f6199948dcfaa1c5f13143c909f86396ec8409b7e52759917855184741716e6b4cd59865f1b96e26d70ddb0465e65d3cc4fa5acd8ec0b439fd960cbb7da78e155f790c26e66d70a993e814bdef66da66ac7989b5809c8af45403c33f86b5c8e2f294b57))))
    (br 110
    (pk 0 0 0x0)
    (br 121
    (pk 0 0 0x0)
    (br 122
    (pk 0 0 0x0)
    (br 174
    (br 94
    (pk 8 30 0x7f6ecfa374583d112a4b32db2db357a473c84dec4e6406153d66c76a7ec52b7bee9c59239fd0983433a7caa9e88b68f9c66274f87af2ff0a42b71a76e8a5fe5a6ed19bb866ee2666cdb5289bf8e3a687cf3a61ba9cc76ebde476ec9f1486fd83f1d1f74e76e3c8ab9e8a11c65db5ce9fd3d782afe3fe98500dcea7ed0c998797f8330a6387c13b0b76ed0ede48e4de2f2386b12cd9ab327b02ad898ff8f067138b1ffaedf9da7fc337676d1f2daf99f57afb2f464a8cf956dc787d995bde5fe47b9cbc89c5a916339f6c54c9fe0586537a9790170df5ae349c414540c1fe148f3b717b9fecea1a17a9578a40c5203c35e8a4515fff6f22a157d3dfae1f57)
    (pk 9 28 0x39ce7322bd213fca4f614fa27dce545a2bf6e279b571e4543c619da89bfc55d3576274b8dbc4e900dfeee74d38a40aee7a39cab5655c7acd98edb71539880c321aa731d2eff2f13ef9b76031fea4657d8ffa7d37719484727b30eae3b36dd91380d2e9374f3eb35cea1d5e61e99868eed1da89587ccbf76423b61bb42b4e32a8707a22db0fb4c07ae27c56e56e2cd8ec77061a7fe664aa9caddfecd739ae1ea2db1fe6643bf2c9bf23c1e0b1b8694bfc5213cab3cbc53ceeac7229d3186a6266ff1d226b2dd35634e264ff0d696fa26ba27571912961fe1b3c761a53c4d449bc539127de3963c75da13d2ecf2f2da74ad5ba13e2f2ab4cf5930c762f3fd2ea2562b767eb8b1fffce18eb5ab323cb3c0644c6eee5a8ad082bdf96ac759e1a2f16ab42ecc70ff3ba917e10bc07ae15e714a16e8a5abfb4d))
    (pk 8 23 0x1a42918ed86b4f31d37d5cbe09c3e791e40b249a493722e9cccfa0d53978cdab818068e33a263701b6c126ac35c55e0a5f3aa909b13619f471c344c5eb3fb0be48fa14c35f7499d4e1e179e85e5642214de87fd8a4290991f9d4667f6d80eae01e7c4da267c1333984f40f2b36c656f3ea8acf91d8964a8374bdfc2f0358cb28b30c2d358e87ca4928cbe792144c174cb344cb3155242c30ac8d950a9f)))))))
  have chunk_21 : ClosedState (140 - 8) 279 (0x8000050000900000040000000000000000000000000, 0x108208009259a08208000000000000000000000000) :=
    (br 109
    (br 133
    (pk 5 14 0x2f66813ae3725a55011902fc86f840ed33563b25)
    (br 174
    (pk 8 27 0x2ae2adb4b809df0cf78364eff7cb7c9aa249d192719833b4d8fd829f1d1bdff9dd1ecf8ef9c3ec9ca6c12d57b8c96abed8fb472c92d9f55cfd55f6c777c9f40a8c652d25b3ee7330f2ae8f09c770392d6c54ab81091a20a990130e8f49d9b314d89804edb7c0bea47f28278995bbab1c80a5d9f1ddfeaba89697e2ae8b3b8db62c3c4c44ff4ec32adc06394ba4e1a039e08e4eeef636cccb54592c06e96fb9ceeffcb2dc7193fe263efa89e6cb3a5c0483aae8c75a2609d468ceb648bbe33c595babc06e59380935ae393de69f677010560bf4ff76b7dab)
    (br 179
    (pk 8 24 0x6b99658bc6ed593476df35433b564637fb32dfa14cde11eeaef972a2c0e623651b361a318f6f91d1623d4cb2a1dd3c13a37b088c9768ded374f36e7fa2f3e55c0eed9dcabfdabd896c343146543c8f0726c4c4633c7a7ee9ee91b757b2b71cb6074a9348f2682e3937d51f5762cd9eac38772e36cc74eeae1df4a5d1bcd64dffc4d0711bd8c48dff248983d76cdb826762a97231b74d92237b04e070ec69ff441c3d5dbec2372fcfc745a86073fcc3beceb753ff8f89abc34f6fd26e686d94df6cd1e61a7f9870fab9576add2075149c11ede3c46c40dff4d35f244db8f3669b67f99d88beae3f5be8f3c87e1de6c3b8b1fac41c07233da68f7ed8ae07153316531475e1d82703957cd3bb2c55a62bd1013c139)
    (br 189
    (br 118
    (pk 7 17 0xe4760586238b44cd5912cee30b6a7912e377490390fe5494b33f4402f645a49abdb24b0d13071d52e5f57ecf6db61b130c8c938513cd2489e36a2c55443913f7e6ad133e5188cc272e949cce89b133)
    (br 122
    (pk 8 21 0x4b02e8c72df877b266b39fe8f5f578be96259ca2d88b23b1a0ff3bff0d5ee3bff30edf872772ec30103e0f5f1185c72738d1e601be7640be08d5eb8ee4d9d41e66248e73ee70d258091c79fb70dca64b50c4b0f7ec44467fd78260faf98e0a7e396fd6f23abca65b259dcfb6dd86020e3355e3a370d1780b9626c30136ac60c7a58c6bc67c4fdb91c668fabc8e33ecbff28ea2d86dfc91fe722af9f6c7d9b94c84db605ff5b2d701817f931551c97f6e12fde670f22d2e5e01e72a0e784522623db1549cdfc581ff2d74bb11edca98b3794462adf855fedb0dfd4dfe6cdfd94d9cd7380e3a113e3a347707c21c2a6a9b6d589786f545987277b03ed99249cd1991d5ebb71dc270125924a86d1)
    (pk 8 29 0x2260f9ab067471303913df9137fd5c6aca663b0ec9ec7fe199f3fce41f4d8c4ffcd0f30e2c4b10fdab09c47d2338a667629fbff3daf8ce72df8bf21ca78479fd93fc0f7e9ec66ed3d4e63c7e827b62f00e8c271b2057fbe1fe5e89e6d5def187e99237f573565b1a01789c9237db051e7b1ca2c6d35584ff0d03d1169e8ddcc74d936648692548bf6c89f08a44c341d167b6bb3dca2afb644e72d12483a2d9e8c67c3364f546c64e4906bfc732e039fdc3225b504e2f595d244ea2ff31543cd64b45a5ca7951bfcaeac065abdb9ecdfe174b3c672a7717b64abb5604898fd1a8b49304c626c4e0e90e487cf8a83babed893c7c6f00e027ff96d5e0393b13e681f3bc3013359f6182a4d16926131466b6711f9a67e93ff97e7)))
    (pk 9 27 0x1ab2efc1cadc7cdb1b13679138b3db4d5ee92d964e71de2c04c0f822ed9de2618e629bc8fc5e5b298caaf8983964ae44eae3b99f19bda854ee596ec96a1df648ba43dbe8f73c4cf6ce17aae1387d848f869b7612da2dd20af1e0e0ba867724eea4b55c9382b3e68488272c8f34eaecd3ffc2939ec7b627395c30cfbf9723c65aae336fcfb66c6c78bcb6cf3d9bf2a1edf37eeeff334772bd137e1a79c3e5b7c0da48ff54b21a1f4fc74afc34f7562fd44ff748bcd7130235ba4b6898ab6cf6a215e5da633b1226a4b2cb0122f0d9a9a4bbedb6d59849a510e1d9b2476626cf33dab61ab8e7b33f1398b9f6c4dcd23626ed8b6c5863297c15131d4aec15157bf41c8d8cdb6966194ca8d580c091b15c565cffd2e8fdf0151347b4c6dd8ec92c0384dbdf91fce22696af0730a68d656ae37e30ffa6b6e3c79bf67013d8e42b570ae2aabb16f9dd277fc9)))))
    (br 104
    (br 133
    (pk 4 12 0x1b8ec641beaec2b192965ae975131)
    (br 121
    (pk 9 32 0x15adb0aae1ad32c8143a1dc587932ce0d00cc9502866998d846d88d3c3e95f9ef0e151b8654ed41fab877160b724413130c8f2194df1b89824720316d7d9e97cd856077171bc3f90e1e7e2a7a97d733648348cc16ccc6cf49b458912997d24f6d7678a837d10db9beb71b26c921d0dcada61f11392322fc4f3b0c9e81632ee1e8cb115733b192416f37a9028d06f130f33d1d869a3a27e6c3d7fff2126363d378b3d8561d964722b5162749b1d65913ed3dc6d630d2446dcfd2a193694734b6adc673d9d25582060555b9922776cf22d1e12d7db05d8ec729315bb6e44fa141bd2e0eac6c743d472b4f571cfe16e145dc5a6f31ca630fc13c38e4a79b0d23936df296796c09f9291ddb5cf6034a46ca4ee3315253d80d9e970a95d4477dd89ec3bf16d0e1e8873137a8ac1bcdb53c363668ea91157ea2dd2c12ca5ccb3dbf69a3)
    (pk 9 40 0x5724c913b3eb182cab29256bbe48dbf47b084b7712b2c16cf956671324b6d696467a258e2c3719dab6a8d58cc2b92df8e59f2ceecab359b0594b06f2f2acb59f6686759459abe92cacf89fa5c4cb6c403439f2ee0e802db3247422776fd96558dd43d100bc700f68d5e6de43565516d76fd9b1a3b33544ee6af4c5b4915c34d056fb04fe5f1e42abe44c3233bcb6caa3cc489cffd60099e76e2644e15028458e7bc474dba1c5f2c9f4b6d35eb3e627f50e1e458a9136d99f0ac2670c5e99c06cb613d956ec89d9b1ab023ce19566df6a69d618f135941bcc406cf04b4c8ca65f4594753f479ab32c060967a7e5fc36bb7fb6df3b054335f66d9629f5ac6f91373d69ec05ae33e1913df9b68c3a08e1e9a1ab0f7699b76036f9fc2f0a94328f2662a19af8794d2fb7de3af468030a179e59f05951885c2a95daa1f04c302dc2b76df47928dc92138a80c0434cdac01492c61f330ccc8ce6eedb136fe6d5c387a45ef0ce16fd16cf6e3854c713b341d50e6aa6b367d7699a62b2db6f829ab359e9d6620b1bba7f489)))
    (br 110
    (pk 0 0 0x0)
    (br 122
    (pk 0 0 0x0)
    (br 174
    (br 133
    (pk 1 0 0xf9)
    (br 89
    (pk 9 29 0x6dc9a32eac3ff0a5aac6f7b6a2b13c3f274f8bf0f73c2b820539016fdaea259179699c55a4c4f6442931db8e32cd62bd1e5fe02db33d5c56e70e4ab64526ab9517edfa4e26f619344d9316dfb327f9eafb1a01d32ac0256290b3ec2f285e52ead4886a86f510aafb042ad5f95bf157fb6277a83d8e96d2ac5e2b50cfd51ef49cab0de556e49e1f9272443293e6ccd9b98e1f3fc1776190131cadc3eeaf7c0a091078f04e3d35b4d48bdeab8b6a6808a8bcc77da89f693478a5ad4404a2335e2afe2916d32028e7d9ffbe26f32ae387dc38c77df7bf02ad1138f29a3fc10e07065277935809bfcf1e26f695e60aeacb5bf7387c07a4075ed5c49fb4f4979a9f2bc63bfd26df13dca5a2a590f43f3c2f59b01792583494bab012ad3402bd0515070e77efb4fa89644dcf1e76c3d670b7445be47863c7a6b6d44ce595aef13056269727cd6e76b8ed45a6d59277b)
    (pk 8 30 0x1f6ae373209c44c7bb4cf3b6f81e3d8a89522496c367aaeaf091756cf3b2af7bce00d5f34339b2f4f4017ca8776f38bd9e463b04eaf5e8cacda7e9a55ccc31eaeb43c9d5d28f04cdb433fb44444e8f6d92c71c1d748f59a337f010f33c4c17d5c8d449f8b0662f2d0ed3e7daba3ce7c317e3ff4be5ca27d189faf338f27a030a22757d3023b7e275726dc6f20f06e08093444c5ee515abb765146e36f936032381c9a03ef698add2671ebfdae7b1ea792a7b5eb04ce7f7564d8ed44c74082b4d9b0ecc70d02282ee9159366666dfe3d6ac4fbab226662fc127f809134d13cce1993f447a032d4f644e2f7e739576ac738f9f4f65a1a667907b0c7a078280936ff2af16d359)))
    (pk 8 21 0x9759434be0f1ab134bd2b132f7d489ada7eff2f83d3f3aabd6fdb03c9cb6ec17d97e26c42a6acdbc7d5c7fbd95724b57a61e41e78e471335614b29274fa4cd81efee36996c9a065fe564855570a2fc1589c589f1a7484e1cbd8389f05fdb2de6dde58313076ae49d302bfc0e7b1e5aba23564d671da9f3d1fe45889cb67bc12ff03d5c03e0b14786e9a3f87c4c27e4f49ecce053d2fb5f34c1356e91e99da6b23fd83))))))
  have chunk_22 : ClosedState (140 - 8) 279 (0x8000050000900000040000000000000000000000000, 0x8208009249208208000000000000000000000000) :=
    (br 119
    (br 157
    (br 69
    (br 121
    (pk 8 25 0x29d57af20bd1d8e151f65b7f8459bc7d43157be46db2e94c3226ce489ca9657a37e8e88eb077d9748ca62abd51f6e36fb20bfa7371b01a47e36ed46f29e46a2b649b6d964fabd1545500739444eea22a5356e098db804c1cb2eabd091ffbce19be590598e0b936f97db985e4adf6fcc758cba47e537e46f07dcd7a2f0519748ef36748389102e542a338661f28eb0766ce439a97294c37ed2f47c547332df4a1f41c768f0446ca9260edaa893ecda864d16765ff0510bb6e66d8f82e7905bacba2f2b7491c934cdde9652a25a44b239e1919994494b639448ac6a1d104ca69fbac1fc7470aa8883c7d2de6cdff4b2ca22275d63aadcff9b767)
    (br 161
    (pk 8 30 0xb298255f6cb6f828bff78241c4f012ad9a515d3ee4d16151be19ef3b18672ff0ab024f96987048f926a6137dedfed16d17b0f6c6dfbccc53178edd3cf1d9aa1dda9fecaf46dd2ca28c8dec3150481dbf3b62dd2e626c02b6a45169f80ef2c376d50d7a21176cf9179d2b4a68b514a8b79a759364bb13ca6638576d7a3b3fcf1ddacd3900a58728c31def390bca92cff9cd96029a16fa5bea44f1ca7b6d9f7694d7a4b4587266736df0fc39d1291db67)
    (pk 9 29 0x385e3e4aff02eb4db98e5373869514ea3b85703db701294457a9acf9c878eed5ebcbde7fdf690e2f2fc393bd0c2fc3f8274bde3579cdb9ff394bf422cf8bd6fdf1fe75022935d580b94ffa87d627ef2754b236ceb63301351732887d188ceb7faf5876c8c77087db05f8215f642fc7cea671e8ccb53f74879e94d2345ac9d275ad118c87c8aa527fd824d89adb9ccb229c318fbf113adbe8727bf0cbf05c3af4cfc751a45b739361cc5964a3a0a2fc44fef398e90b866181f91d5a363dc345968172d1e80b7e53c7992ba9745a5d17e39017d8c98e66a63e8b2522b56313cab1b9b5beab9c5acffd89a793d9158e2c34f4a37d94fb7396a86b79ff05ca7443918e2da63b2cb5d477db29f4a8a7c5a1346930ec1071873309b4bba260a2730877345964bc332ad9f2393e39a5a2950ff8e9c17d5e9563aa2d4c5585c3344e5ea6917651875a61957f273d127c8b2f2a61cfd9a708aff66c9630ca9d48c4f66d164b2d74b98ff6a8ec27)))
    (br 55
    (pk 6 15 0xd7b5dfac727f7a4e73cdada7e39f380565d61ce785993ec9b58b09ecf522e74b1a3aa44d56cb6d6567985509c8cbb72dc9)
    (br 93
    (br 42
    (pk 8 26 0x4690e2f2d67ce40bb5a4e731b9825404cd3324e73358aa511a7dc62d04eeb12273198ec053f1567d797a3b039b691389b9acf94c2aea329c22f19087eda15e174bb7381cea4a531d99b4549c8caceb3c87dbf26d0cdfed8f24bb1993eba7c8d635a34fbac5e370ad9f5ebac654d2e89f609cca8baa684515e54ffa9127db6961cbb5438bd27015144b6fc5e0bb6c17bca68e654ba66530aa7c2b15c10a937944d2b73fca6db03ad6dced1dab69aeb1787dbe26c9ce6533352dcedb6700bb6fb6638ac5ec135935bf067267e67ce6546ff6f34594ce4e53d9)
    (pk 9 26 0x1bf12abc34f0bb46d1c4d11a56387997828b6b05da17095ddb70966f6fcccb4f2b89aba108bb605d2219df92ec8172c562c9f053ec9f73efc5e1235eed728dbad00b54df97e05f64af23bc95e1fe9e6d89f2a2b3545fa931f9cceaaf269b2766ed195ea4cdeb37f6f922de4f9c89f750bd8efb25de789b136e615baabd9abd7381c1f05dcbd6237fe08ea4b738067ece15e9a8e9fb047d79134ce0bb7cf3dab6d6134cd97430aa9872c16c8335e0b950abe39aa1544eeb0e4ecba15071cd6c3b6de79b6ff182fa3314742e4f9db5e3c7757d9b6eb1ca9769634f07c5d8956cc77389f31c33eb2ad649398edbb774f04e5bdb02ff66dae9daff738d661159c2ae1164e117be2baac8e771b619a273995b9b6df93d14b407cf9be63812d9dd28489b82e5d066f22eb3af582534fc4db5ec8f9473995c21cdf31cff7587ddb40effc4fbacae5e3a26bb69ca56df25b04955c7013fdf6eb3d2ae1d998f4946d6094391c9c6c99b5b1f88ebc462ecdff59bf6ca39d7432d815b25711a9b2ccf1ea58171b968f35795e84d9f7c9f4a6a1ade4acb15c6655ff))
    (pk 9 26 0x3e5daf1f6cdb9f6ae09cd6eb0d9dfed7333c97ec732274fc1ee3358271b574db3fd6cab97839ab96cc2284262e83f64d904c13b995bba79fe793956d8fc04facff82eaf9382f251b9691545f9658fce516da8dacf3aa7eeb359cd34cf6fba794c72af26a7eeb24e9fd5f9c3676dbf577d83f08b9c089acf3d1cc049a01af0edac735d1b4ff8f52c04dd71d8766f056d250f6e9395fff0c7925ee38555b9ab9e55aae938abdb1b9869615ec9aa30e5b13d1693ae9b6b42a94e43ffc3938ae3e1a2cac571caed857b25a4ac763f015a2d9b1bc9db72d792ea692728bb62a4a4d12f0ccc61c9c27ca609b7cab9cb42bb75e3c8fbd624e643257db9b75796b9cf493bdb8e49645936336fbacb61997956c86dcad1855296861cab676cdf49d867d768cebc1cc9eaeff84da4fb66d951e96c964aafc7455cebc1939755e8b594c15b2bd2d9e49cf45f9d8ab99b2716e7e7255f6c93ac8f3de617f58f43edf7f8ff19176f574d6c9196496ce758bcf23346f27ddaab8ed8fd5e78e1c96dfe6db3b9dacdb2ae948d5e5d1b72a158b63f73a7fbfbd))))
    (br 101
    (pk 5 16 0x2ae1e9e9e456f7bd8cc94e63de69ef9ee50bf8b6cc9cc404bd39)
    (br 162
    (pk 8 20 0x2b3d87bce156dc638273838bf2f4321a79ec5c9c7bcaf341ecbaeb269993c79cc960a93c4b03b98ad1bca9e5da5d27c0e1504f825a6fb9d124e512b6272d197b36bd239b7d82c42bcd1878b00d5e48e61155cd44c4ffefaaeedabd1cfa59c2a46c32e8ac929af5517f8512bf5134e6058e92c0acdf1a68c923f2d6b9524d5c2ac493d2514651017b24e08059cabbfdce3ddb)
    (br 161
    (br 127
    (pk 8 28 0x1864d6fc760c4ad261a79c89e3b46f0a9ed7a5aeadb8e43f6fd22a5c773f3c776bde153da3322fc9fb0e7bdbf7301009be020943f708a0a5a4617aafc120e3b26c08adb3a70dc653393c75e81e027fdee370523ab8565c2fed1cd878f0a9b490edf9cf346fc0e46c336ea4412aba5d7a2b1e00ebde1164cb2b6e55fa9121fabcd89c8def66856eea797bc76469a7b7091589e73679c8da197b93843f6d412955b6a1c5bb28dc1e5330e2fcf1cdba4e7b1dbb4569fb3d9a72626bc105e735e398e71ee949cb6bd67)
    (br 122
    (pk 8 23 0xc31ec728de5374827e1c9c5e548c1895a87748ed8636d973c74822acac3157330f349396d6f0f8ec5636b35c6533983861c9e3c8f5360927d90f8ed9ae32367ed4c466f94fcd56fc792f0ae553a41cdb36a868f46f2a939bf3b66b0cc3c58f2c12d8bf4bb154138bdc636b3edb0aecb5e11c7b38087615026a99d82af0297927465ee78acdb578dae33a9e4b5299899c0edfd2213d1bc0e9391b9d1)
    (pk 9 33 0x1c80afaa43f0564e5dc345abcd61eac1b2957e55488edb2dc717e1f4b9877fe7b2b064a9ac063782a057a0e76c55d5b6ecf9aca61727cd513f21cdba1dd61913e6dca87c377b35d78721f57bde53c9b7594d45c11b3b64d5d1279327d2ecf80fb958671e1536f1bcb4c16c9db7f442a514faeddd2966d8f2bb72d82f2750c19bc979ad5f570bd3abae8a3dd327cd03f54661d42ef77bdd69b7d87cf6a2549f25957e972b55c08adf96c76c147b124e158f0147fac39e9618ec9a154ba8aea47c6f55c8fd1662af6692c1c9396d7a4b6705e54ce9709e96cd311d8772676e1a4e09e1709e04c38f856bc0ee6011cbedee7935974db938a8ac9aaf1ea577a5a12678392ba27a839db15b7c12db8da2ae739acf5785d8724f4bc9c3bfe38567e1eb44aa3c778247ddb93f4b08e53a2df55c960e137ea27b3d8873d26719cc43b6aeceb28857ebf54ec63d71ca3a17fdbd1d3e3a5528a9e7bf3576e515d151b6cdabb063c04b7cedb6a2cf2aec52cbf57a4a3272883a5dcc3baaca4a3a0b7d81cba67478cbda3)))
    (pk 8 32 0x25c3146372980db50706ed76d8ed9ec4d7639cf49e4a3a0de53c73db18e5589751c58568619f4f3dc1bdb51d4a676cf297dd5c3995415471bc0df3e2d573691645d5f359f0e65346c8e0abc1caae372275958fd1e93c59add3d8236bb6934f25d7d8bf6731f81cce7a07d189eff0ab731b8543724f3c7546f63fc8deddffb6d5bb6a05f099266d11f382efde3d93c46fb4b80dca94d9df938df6dcee88db4d46c4f67ad88ccaf40524c8ff76c929474140b82af0aeba05e527c27999ef0f6f4ac3bcf0f51e2ae9e7148f615b22b15c66af56e656518a4c3ef79ce6dc6d1f5522b6a55f8ed3f6e3b13a8a44e53d9a562e95e2ce77393bff2ae73864b01)))))
    (br 124
    (br 133
    (pk 5 23 0x5499aa5aba5c678eed36f64cf24b63d5f2140b34b2b18ed7a2b698569584ff0d)
    (br 161
    (br 118
    (pk 6 21 0xeacddf2cb72b3cb4560bb51622d85c4cc7019b6825433dbedb601f8abef748dafabf23f2d3e58ade4f950572b1673)
    (pk 9 33 0xee8ed8f73ba1d846d66d1633cbb05a7b28f72c9cdbfd1fd3ecf049ac2997c167b609d6fe79a26704e8c27e3dbf609e437b3e7ea8b8dbf27c1f5b0700f44fe049399f0c27c1c93e9d14d36236cc3fd3f54c532b91f8acb609813a7c61feb653f511998e5f627e839512e9f8ae62b619cfd0104e3cc5848c5631072a33a5cbe8bd3e90729323f3f9b76da378dadf93e7b25d8fe9694f0389fc10182715b3cb6d37f83fe3f4c3ca2962f8530e99e4987c258653131e605e8b4dc65133d950ce30f07d47d4e96fe5c89b6d2cc117d8863af95cc7fee5a9736e0e9f527192da8ba73497512378f6172279abb76fc1266e192c93cbecffe1bbdf49c24f6e97b8dc64973e9da8e58097d80c1e5f3e382667514b92d966df49523d861f5150cc384ec218fb22a6f84ecf72bd45aad8dc5f227ef3d91fa60e8aec2510f9b9652adfba7042fd13b38cdf5337e6e512a5178e513b331839a2bfa3e52c543c09f70215c2ffeb7c53cf953eb4dc678e09c039a5b76bfc1f56f25c782701f1e665b511f23a860e4b9fb4454a6332ca2a5f4b8f391d69b8cfa3359c2576e14eeddda5f5167a5d2c2fc792c1ee91983a373))
    (pk 9 30 0x192f4b2c113db29758c767e990a5e9eb3c3fc6dec79e56fc7f8b1e41e6c9922c1c72c5b634c9b7594c7fb103f6d378077f1e672d92fb201e4e94cd4b73015e53e4d005ccaa88d649cb78394d4335854fc1d5105c5723cc5647a4d12b3815fc05c1eb3a52cbe0faf90ba6ead4433324a0d6b2d6fc9a09d901c03da292378495ef7689f1f12efc53ca9a0b7d97c4ba68b11eeb59513127db25f7c8b2945f2b92cfe140ef64333ee44287a9f0152de8149f2b65866163713ff60a53e7d0a331e8d23605613376b36fb4de3e6dec8515d9b6591cb6a2a6f6ed7a8f1bbec9f0ca9b180a9f073b79412dfc9de4676c9298704b6d27038be4db8d449627c79688f7fb145b9852dfb946e3b15a6e7bf419fa4e9d32d91e3c573eff42dd9e47e3ef3edb4b1e8e60e0099a512bd7e45f7f3f4ac731cc94fe2b05ac61f1c7fb2b7191e8b21447e736fd43c6c53f23345c9cfd49ef493bf4963d252cb3456bd53001f95be967b154737d4d0f09ab4cee5057da2c0e5300fd28b8f2fa4e562649cfd5ebd4760eb3e2b522dabb40e6681e6de69fc0ebd7e93ea463d1727258f3440f39a99dace609cd473c2ff7c4b37c4c737b14ca8670a3)))
    (br 164
    (br 137
    (pk 7 22 0x1bb6731cc25b205d23da37fe97008a82a5dffb3957bd312d88e899eeadb549b0bde5a0a4673590f305012b80402a297315e8af9f233db559b2f4e72430e03b6e1dff9b77aa893e627603ecaa2cf759acc57a4a2272aff1ffa63d)
    (br 161
    (br 109
    (pk 7 16 0x6c81267d167255ffa4e15704ca956181cb6572d42bd2d303cab95d911fb32724e67cddb33e3aed81da65b15d34c787977fb39531d9e4d73b13bd5ff8ff3b1fe0e6dec99364fdfb1c8669a2995c4d2de5850d578f3fdbf0167a4e3e67db3d2d35fa1d84c28bcf663b76471980d2e02cb678a9c3a5cca58c2eacec04659edfd1)
    (pk 9 30 0x150205b03ea1f61daaf522a4cb6ae55cc80ac7af487e64db8f33176d5c5ef7a8acdb352e02ff39d2c70e1e3c7864bdfe31f13bb5ce7dffe72970c7e7021cbed260319a29a36eae4ffe8ed325f25b6c5f9fc15ffa5c2a3e2fa5dff8083bde090bb23c676a15fdc330e2c076fcdb82a8afd310ff3973bde937fefd7ab0829fe3d82e92599c090e545d29f97d1bcff07021ce19d9fa1ca6e7bd4b534742ecab355ef7562fd22957e9a7b0448a7e0936d3f8b4bbff09fdba27b2a268166bf476566fc624df9f0150dfa47e9f91eb6533397ca95c196599a8b3c7fe9a5ea3c12666717c0b0d82532a55d6dfbb251619b67fb2dd22bbdefd8fd30e4e1cd1d1d86d6fc1cff16d9c21bcc3a65d22970308fd34bd07336c80e245e1c8f3b6099c6d0e8acdbed99a398b0edea7f7fe07354610f2752d6aecd7fc7bd589c8f3b7e9c8ce6d0b6670db22b45ab702a4d7e8cd578f1dbd4e43e7b6c8da2b4ba7e8bb292bf499aa0e6f467876d4bd3b0ccb81e897a192b4b9ff9f27))
    (pk 9 32 0xae7fc787b95b2cf135270e7271cd634d6c8c8087e108cff2db6563c263b6c76c47a73d103de57a4f81e1901c0c6edd86f84c7f97e158cc717ed71d835183adb28eab8ee1d27008c2498f9187956b7999bb07f581f93e696c734707da3a49d4b22014f87f9962749cff9fc76db03118cf2fd81e3087bab8f4d3d6330bedaa51d678edb6e1c37039bab9f655c098e3b00bfcf6db6456a39dcc9f522cd1cf3d7a3d66c241221e1cbde02e51980c2b3c393256e8de7b17e7d97d87e07df664727de99f77a01d22498bf67beda60946f1b571e8079a0f96cff2b8cd87fff870af59e8de93608da4aa29fca4f6d9259899dffac697748f5b64d2db4d9a2bac879c29f01bff851575b3225671e5fe2fcc39e2f46bd9ce54e747032b6ffca66f122537e9f7a657032063b58c7d48bff296eda60a3fdcc2c63e52d3932505621e6daac79b28e873932686f0e26bc9a6a4457244661e2d9fe7b5a8573357f664e07fa6ad990685594f6fd2cb64af0c15c3d9f04a3cd6c893edb0aee6d38b)))
    chunk_21)))
  exact ⟨chunk_13, chunk_14, chunk_15, chunk_16, chunk_17, chunk_18, chunk_19, chunk_20, chunk_21, chunk_22⟩

private theorem chunk_13 : ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x8009249328200000000000000000000000000) := chunks1.1
private theorem chunk_14 : ClosedState (140 - 8) 279 (0x50000900000008000000000000000000000000, 0x8009249208200000000000000000000000000) := chunks1.2.1
private theorem chunk_15 : ClosedState (140 - 8) 279 (0x8050000902000040000000000000000000000000, 0x20008009249a0820c000000000000000000000000) := chunks1.2.2.1
private theorem chunk_16 : ClosedState (140 - 8) 279 (0x8050000902000040000000000000000000000000, 0x8009249208208000000000000000000000000) := chunks1.2.2.2.1
private theorem chunk_17 : ClosedState (140 - 8) 279 (0x8050000900020040000000000000000000000000, 0x800924b208208000000000000000000000000) := chunks1.2.2.2.2.1
private theorem chunk_18 : ClosedState (140 - 8) 279 (0x8050000900000040000000000000000000000000, 0x220800924b228208800000000000000000000000) := chunks1.2.2.2.2.2.1
private theorem chunk_19 : ClosedState (140 - 8) 279 (0x250000900800040000000000000000000000000, 0x8008009249208208000000000000000000000000) := chunks1.2.2.2.2.2.2.1
private theorem chunk_20 : ClosedState (140 - 8) 279 (0x250000900000040000000000000000000000000, 0x800800b259a08208000000000000000000000000) := chunks1.2.2.2.2.2.2.2.1
private theorem chunk_21 : ClosedState (140 - 8) 279 (0x8000050000900000040000000000000000000000000, 0x108208009259a08208000000000000000000000000) := chunks1.2.2.2.2.2.2.2.2.1
private theorem chunk_22 : ClosedState (140 - 8) 279 (0x8000050000900000040000000000000000000000000, 0x8208009249208208000000000000000000000000) := chunks1.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks2 :
    (ClosedState (140 - 8) 279 (0x200000050000900000040000000000000000000000000, 0x800820800925920e208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x200000050000900000040000000000000000000000000, 0x8008208009259208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8000000050000900000040000000000000000000000000, 0x208008208009249208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x8000000000050000900000040200000000000000000000000, 0x8208008208009249208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x200000000050000900000040008000000000000000000000, 0x820800820802b249208208200000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000040000000000000000000000000, 0x8208008208009249208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000040000000000000000000000000, 0x8009249208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x50000900000000000000000000000000000000, 0x8009249208200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x2040850218001000008000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x850218001000008000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x840218001000000000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40002980000008000000000000000000000000, 0x40238001000400200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000008000000000000000000000000, 0x40238001000000200000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000008000000000000000000000000, 0x40018001000000200000000000000000000000000)) := by
  have chunk_23 : ClosedState (140 - 8) 279 (0x200000050000900000040000000000000000000000000, 0x800820800925920e208000000000000000000000000) :=
    (br 104
    (br 133
    (pk 0 0 0x0)
    (br 121
    (pk 9 31 0x327a0f44f33861e9dcc8eecc5653cc31f0f73e61ffe399fbd48bcd9b730f4c2ccdc5e15eddffc4ca42a0c950db8716537fef566d6f927ad9431c366ca56c17d9d9a09c32ccac78761c85f136252d74915ab87ab3df8120a66c14f4ab82e18143a3befd1ed74a1a196149a8b66aae53759944ca59b25590285786189f0dea66c9670efff1599089e7dea7d671e82c566ecf6fc34b34e3e6a5ae8bb19661659f0e5c6fe9d188c63164bc79643563f70ec7ab3c93175644cccf68b7cd1bcdedc6a8ecdb80bc908e892c77d3bbc9253467f929b30162f2946c895386be5e75c321bcf91be6433962b899e85527de197cfdc158b4929e1a7fc1bd9f0754f6f1b73d7dc7a0b2e089db7323b5dba31afea9fb13a454b8cca65f3396ca41dcf0df7e149e828aac697236ed2d1)
    (pk 8 27 0x2c651148166996c176b36cdbd323728c945a5c609e64a8776b3405f2536604eb8968c9267c33a7dcb303b2406498b61b5c328d9a975e8dc95eecdb0588ec8992e985264c392d74b80b4c947619a2777bada69457ce97f27e0e8c5e444cec973e07e794ca2bd7a837ba5bf0ca34d6f80fbd047e8d9cb69237c367ca866b79fc76341d96d459ac8dd61a6416c6169505f6243f790d3d228257a317f25c963a19eedefb30fa3ea6bc9ac2a1eb3025116319bca7eb389b5c39460a5ea2cdc4deda44f7def9b570bca4eecd91385447537a8776a3d9a5b5135a9d866476d359b2cfa9a29020a7a6ac89)))
    (br 162
    (pk 6 21 0x8f2d95818febe3fc9dda2f306e984bab9fc28ff3797a171fd1c5f532aece3ed102a7cab8126f2b89f26d3c9458d5a3)
    (br 122
    (pk 5 19 0x159f653e9893326e9a976d423addadf264e26c5824c544049646df9ab)
    (br 164
    (br 75
    (pk 7 29 0x12f9c8d9a7faf4232a7f8ec9246963fc37ac6cfb3413ba4abc9c9fb9dcb7a53594a3a651ef52afdb5054925b3e47bfaf59b2d3162758eae971d827074ab9ffa5f0ce7dfc9d6c1f0173a4d11369ce76fcf473c9ccdabe989a098b2ae023d316683a4d4fd64d627dab)
    (pk 9 33 0x310343c0f5db9496d42a81f3f2ca35fe17c3c5d991e4c79c4a47273ee8d5c29e673c3193fcc7a28d5c3ea6ade7f0f5786951fd3e2b11e7d2392cbeddb361e2daf4fe72af729acea26e272f77e5f25878d7ce47e7c394ff04038cdacffe967990c4bd037d9c8dc299b5e9348e5a1d7cc4f9f61f2716cf40fb1d3119feffc69f64fe684665572a19dae189fa7025ce3a96c6d479e475ffc3930de5f75726dce358d04a691f4518e9944ec6b5f17c3c3b47b9dbf7ab35d62b0d4b01e9c4d3dd627dfe530252ccb3e1affcb6ab9528cb91e26997d92d453f578da0f2fa9c56066640c9f758670d451e9755cbe55a77a27e19b5b63a8f4d01ce479ab97cc32a64cda37ad34bc9c239576824eacd1ac0983eaee7074034f80e0f3b3a74d4e136f4bd7482e8e07299b68297b5713fa6a7152fc9dfc47d5da6a36f92335fe2a157f022de23812061da94b9876b927b6797b271e9474d4e47162f43d270153866f2b21aeae0e4b6f29f97c66057a8b47a4a8b4c7a5967a9dab))
    (br 84
    (pk 8 29 0x71529e0eb3e2b7bc3eeb0cc54a4762b44c255ee93067f33a9dc63d07a554e031fe226f25a24e03abde9dd63322ae93c4cb6a91ff94533f24e1d37f4e55c1c93b0eb66adae39eae78e09d3f74b341d04a9c7a61dae2b038101daba4e61c123d4781ede298b1ab4660d2837f557b04ff074268d23e757bc8cd5b8c52938fe6b1993f036b6fc151e2fd16036259e93a913587f22d61f2d5c9395a5d636b9868c899e8abb5b5644ddd288f4e492a60d8986b211324e0afe5930e521ab66ac046ae2d7ad723306094aeb3be9846c7c0cce7aa9108d5ccda6a71e9830b)
    (br 174
    (br 133
    (pk 0 0 0x0)
    (br 137
    (pk 5 15 0x3b09d1be5ca2b1d4b69a7f9fc1d9ea72c8f5a61a77)
    (br 75
    (pk 7 25 0x72d5cfb0a32b6a9f8271eb343b7944d2f199694d6c8917ec482927fb6fc4c2ae72af45e45eb794df66b5b31018f53f49f7e16393add3854c5dc44ca77901b9489c9df655f7e9a9fb7cee0bf261987273ba7c44d6d6489a4e59268cadf3be9825ae8b23)
    (br 91
    (pk 6 24 0x4fcf5fe7b4d7db7dc60bb7e1dde4799b6ba7a7d5e6ff05450bd2dd261c324d3fe89f6fe595ec4c12d71523)
    (br 173
    (pk 3 5 0x4fd13296fb7e4d)
    (br 167
    (pk 4 10 0xc3ddb74c808654b7cb25a0a33)
    (br 166
    (pk 0 0 0x0)
    (br 63
    (pk 7 25 0x713e7c9ce9f07134bc53a6fb01cf6887fa2b4961ee6c79591988f3fd891592c665932d3bd3b428243f8396d29050743404662275e1c854de2f728cc12dfade7281898faad653dfe19fc9132da44bff0507404349653d63e70c5e534dfde8a40c32b51cad71f570096435befb74bb8f21f54a6abc66b79f7bf69969e152e19e5938140b276fcddbb92c4d5901c3)
    (pk 9 28 0x1fee52de34052731cee0f21dfad5d6f0a9bdff91c3139d85aff05f56fdbf9f19992de66d47927d315295b61faae376edbee549dc61a35835e27f9996fb979c55d5e4f94d431b4cb051f3782f4fff1c76caa6b7f28e98797a9ca8b4c5428abba58c6f0708f31793ab95346bb798cdbb46f5b0d625f66415a64b3e4aade7a24e9ab7b7d1e2ad309c7f8d34fb5b7c664fc56ae09c08c40eee35b4c9609c179122fd1bcd609c1d69b1d5b4d1527e451270b4ee5372b7dfe368f3bf5141df6cf0a9e9bfe75b00ef2df968f6880ccfa5ee57d993b0f83adf968ab7eae0f2facd968ac349fdea371953f3209c7a27cab74664d61ccd856e763339578a9f6b47909c7a770a3a7ef4ef437d3faba3dbf3233134f49bdfe0213131fc0b27007e524f7a2796a65f69a09189c796b1adfe278ec14ca4e6fdcff619b7e47b7bffab8ffe260a7d5bc06ab9501c304dbd0504aae031359)))))))))
    (pk 8 29 0x66032880c4f957fe7951414be32bb56f3eb11fd1dc675198ec691ff05ef923d13fa630c2f2fade5e95313ac9aba263d8f2903205c97bd088bc692246e8f7cbac073367925bacf758df940affabb5c4f45fa8271fe9c18d5c07748b68f19cd7becc62ff2439595751d32f5d6651b744c270132a698a806f3698a93f458ee08a3a74f247a529a15767b4c2b45fc6904e337189ea727d189f672cc4d89ac99ed5983)))))))
  have chunk_24 : ClosedState (140 - 8) 279 (0x200000050000900000040000000000000000000000000, 0x8008208009259208208000000000000000000000000) :=
    (br 109
    (br 81
    (br 122
    (pk 8 21 0x77259b05579944cf52fd5fb31c7c33d9bd5132fd57b1cc5813bf137a44584950a876bf2e04bdf3cdfa5dfe3fc8b2aa249971d927659e07269b9ca3b6b82a5d5e29f74b02a5d23666a81d4e1f292cddc13def4b03bfcb32a938e467c1e4a89ae3ff376a64539e974660c729d423a3cd1e070f8decc677b753a3d9aa2379259bfdfa7b749d93f428171b89ea2e509e75a29b2157c4b9ed9f4fecc72a2549f82d7b3cc1ad)
    (br 133
    (pk 0 0 0x0)
    (br 121
    (pk 7 19 0x977f863767866ff6686ed977094977b9997c16fddfa319bdf9aaf58b3d5dd21d282773b34bea772b2ca5871330c2856e8dbecfa69e09338e5ea4a64fb11e19d986fb4d119fef6ee5178efea0ad330e07ec85156e7b7a99676fca6cce9af)
    (br 118
    (pk 8 25 0x9ff29966ca5eef51ee9c124611c3ddaea36e0f770c4e0792ebd2598d7c764bac1eb785c23f1b640e87bb41319f32772a752242bae4b4dec49f2f66b2cc0cb33bad7b88f95eaa2659b2917b399f1973c5b4dd304bc0ff54980cb696a7bb346c3ec31f45e03e52967eecd73bb0cd60b87dee3dc0afdd2069273ba892064977619b69afde13fadbb1ddaef72f108d9a9fb39c8e19e7ea7ed4a25d2cf639678f60ba6f17bd489cfa0e67371ea54321782e099366cdc4c9761876190cbef862784f46971b9c80733f61944e89b3c899533)
    (pk 8 30 0x44a5d7c93e61e29026be32ccb4cb5b50fa5df652ebb311f7c5fa29f4940962725546df83b9c328ca7b4c4fc3033fb0f04caf38b35461bfc53cedfcd823d33fce4288cec9549551bd84623328ed2d9c0fb05fe3b8de1c8be32878dba5b3ca7fa88fa425a96987cff898c333b2231c8963932195ce151bcf72fc76f869e4a25f5cf8724a46b46c85236eca7abdd273a5b7f663fcd989b9496cb6bbdf3439ccfa22af05d86eb1e61e474664931db72cca58e9467b5a3da7f9a1def896dfa69e90e5acd3701c193b04c3974a30ca23a47c873139a6a876b513f52bcf546e704d9832997ccd667fdc9602646befd4fcf6f66339bb7edfd993571184b935ecd1f6cc2703c964aee24be597865ae967bd59764a4b2aa7)))))
    (br 93
    (pk 8 27 0x4d6dccecec8aed335b13dbcfa0b897434aa2359bb8cc4b2e15c94be0e6fc3bb3a6811136dcdc32169192cdb8dd341bd1bd2aa5dddef039297c27051136793af8aa379820eb3a74d7bd89d2e027c115d6967bf171c0790e1b7f54ba3013a6d0ceb11d29d9c674b96c0f270673b32098ceee15c0c912d6f27e89b7e970159baddc94779397dd55e1903b33251375b6eb31502e0e02972d2592fe88e5f24cfc173ea862a04c8b938c4839c9d55e36ffbee2589f5714b0642225d9bde4655e3c0e02e329499017927217fd8cd3f126cc6d227469a2daae145db995f0ca7e46df1b40e0b97dfb4e5992746ee227ff8292cae8b0641c97ee7bcb88c92772dd9bf46d2f8ae59850c18f7abb4155efd2fc9075a26a53079a55c05ae66a54bb7e3b2d15dee2aff)
    (br 179
    (pk 7 23 0x461b91bcdedcc8c4993ba6abf0dea5fab160758655f93454399fb12e9ab83f0d9a43f5394accd544cee376d7ff3ff1c855ffbdefd6d54f86127fe7ff86da9d94ecfe78d9a71db58397fe92cd1b73e44b9495d27b190fbd7361867251d44c2c65f601d9bd40955c9e370ace15cd5bd4c3ace5cc181cff)
    (br 127
    (pk 8 26 0xa595c49b2def1f5412eb0f30caa5c0ac9b6a64b353c1391dca3b85997d2570cfb8be84512cfdb3359dd3f1b5133ee683b74bb7865289330ca918bdd6cd0f72a6f6592b1d6d5be4494f1dba513ab8a287c9d9c46349f9e637e55cad76094d13618ec959b7580bf4be04dc66b29698ce96072cc78b367618dcab7cbe2aece6519df42b1e55f2cb79d99929e0eb4cb6152b8cfef4b867024a8f365997bd2fee0652cbe44b959ca783a3cda6f78ae972d9d86b672da1140b770968c052eed3ebde1f7baae5a80c1715f341567b792f270386c9)
    (br 110
    (pk 7 27 0x70259666d98275154ee70106f9a38ee9514ae2a61a3f67966939f12db71c2a9f5ee7b459d8fa5f75e196614845738b3e72a7b759e59b345127d9a73e5ba0b0f8ece59bd66eb0224eccc4e1e6807a4c924ab8ae12031e65813ef2e669b515c927b7c35987623a1653c8972992d3c2b7d1b3864682594db209d9c1ea7039930e0a8f24edb8a9834a77)
    (br 103
    (pk 4 7 0x4b93f69717a315f9faba9dbe5f)
    (br 183
    (pk 5 12 0x56dfeedf49924ddca44b38c3673b5798330eb3)
    (br 199
    (pk 7 21 0x13794d5c5725a917b640386e5354728b321949db711f9b9578f30f2dbe12c9346c345bed6f3d8ae64326e6b0122648642c89bb86d51e1bdc33ca93225d29a05e96057753908a9264b7c59cad6238f36edad9b3983)
    (br 184
    (pk 7 21 0x187ff82b6b66fb225ca024c952cd2cc19bfcd96616ce4a1a25fa987570afd202e4b9586fb658fa140cffe0ace94351e04d60cf4e393b84a4e2f44c55cee54966897d29a14f55c6d256d52767cf)
    (br 167
    (pk 8 28 0x565b76d71786b9d9e33b2da7576e82794e6b0b6d40b15dd254a65f291263eaa131994bafec5e6dd8c4f67ca53c893765e6ad9c678f4d6182e3dd3bd56519b6acd179aca5d25a8ce53a6acca59a0476e6f58689b9e33d7b6e0a2379b6a8f3935bdb85db957ea83f8607dbdd2cd13cd567828bc36ae31d29e54dbbdb817d2f51998e84e44b8d9aee640f072ce0acf7399668654865dd1edf4a009b34e6b6750d5e55fde2274a73ad5be3330c2d160ebad1e6eddd973782a4a04d8e9aaeb459dd9a1222d5704e537589b4d15539ecbe44b38efd261f3bff112b315d9f718f372dbc6753d2a986eb17b673434c9ca3959d9a64798aa2dda0e96a7d5791dc6eb2573cde190a356b3cb0659e3cda618e9ef3478aab7522b329ec13d92dea27bacb5539ac349b2527)
    (pk 8 27 0x30db5676fd663395c16c773e9151e61dd2cb096968ff1fd9aca25935edf0cc773c47e45d9ed426d9dbcdf987661667c474297bb5d273fea59a2dbf53c05b3cb306136cf34891344dc3e566ccf0adfdbe1c9cdf8f6dfb362fa4dfbdd24f5cdffc93b7e959ce725adecb66bff35d5cc868daa7ee77aa26269519c06e55f320a31f2c2ae5b785ab3b35de65f749876980d4f396cc6760c3479b8dbe14b3b9d282c2a12bef39aad36c85534e5f50d0ac7b2d9a92b3ab811861ca9a1f6fc14df9dd6f8bb332f7113ffd86194d019dd6604021cb8766728145829662a6bfcebd6f354c9efff95c328b579b32792394085b38f7671f6cc151b6f866ae59c9c6797ef)))))))))))
    (br 110
    (pk 8 34 0x2f82ef749c91444933ffa5d63248794f310acfc93ee17e9f3635586f966c729758c35136f850ce7ecaf64e37e8c6df37b77bb0cf6b1918378e53fd967acc0f3d5e9d9ab01e315f6f91c564e6cc9ab8b393ac92da622dfd9acb0736409bf03f39dc8930675a87698f54edf9646565bfc92475e2bd57050147a2da6ed7dfb9fc0edf2c8aa89ab44cc19dd114a497fe0a7d2996476ed0759a7f7591255c8b07058690f6592abceeb49f)
    chunk_23))
  have chunk_25 : ClosedState (140 - 8) 279 (0x8000000050000900000040000000000000000000000000, 0x208008208009249208208000000000000000000000000) :=
    (br 81
    (br 162
    (pk 8 31 0x497e9e4c7711bae89e7fd1b1c8ad86175cd265265cadf01d5d23c5af4920ce4ae8ad86df238dc1c0a6c997f0670cf43f64a8b0c6eba8bd301cd31edfa1bc1d1b51b6f89ee6b4925a3d4783c2ec9298daae38bf2dae6371ca2fdc5d61865e42ba23d73a2c361fe4e926f8f2d77ba2c1d9396a897c3d2b5e9863d5b1cb8bf489d9125cd87a6492cdcc668b711c8f4cec324fb9129b3f1fdee9f24bfc13c1bd7ae919bd4ed66448f6ff2f9fdce29fe9e54e39a6bdc564fa585a6fae8dca6035e81dc46dcf64d7f8ac2b0dc91eb0c721ce4975860d967ae494d458e4c91239d753e54c4bf4939cd0894749a4b0531cd53fc9f2d3204f60c9cce1f2dadc732c4b5dce1b45a8b7c9395bd472f74659)
    (br 137
    (pk 4 9 0x8b15a4969647a7711ec8aefd)
    (br 133
    (pk 6 20 0x1bc7603b8b05eca8a8f46f0d854d66e2f926c992c9160e17eb8db8e7aeb415f67f414ab196eceec74b56346f1b948ece6070bb31dfb16944a9366dd23b7c96dfe7f)
    (br 101
    (pk 2 1 0xce57cd)
    (br 161
    (pk 9 30 0x174072b3f81ba90f80f154d5179596b6a467fbd4364fd34f7e91adfc7b8f13ebaaf364ca22527f3c9b6ade4fa69ef3eabad1e35bfcd92b94d66072ef11779cbe35c575dfd1adee2b83653fa90fd892d8b13e7eae8ae5f672a0c715fbccb681c2dd86e2af0ad34f626a33ea986b4ff1ff1e6cd9b36162e89a2b86dce2792c8d871b257a61fdaab35b03e2eecbd8f6127cd1b0fd5e2a5f07ddad91796b4dba3fca8f67d516a3fd4594fc5ce3fc8d9e8b1df485d06cdbb4dee2a2f23dc74587fde7e9ff1e3d8bdf37d87c063b1b2655ebe15fe380ab1e197dd0e2f8ab1f238dd1776e59e1319cedc2ff788f7b6dc7b462322f6406fb17b5c66888ca2fb555fc4fd3cc237b6cf48f7f23399ae3b2e97c8cd74ae055ef139c4bd976c3f7bdce372ea68a6e2cd98edf679fe6759859438bc55ee2ea4f12373ec36dd46c4f23f50ec3b370f96f1b9ad3f057e9a6ba15eedd5f890ea5757bf4bab44f22e3645fc89af6e640a1b02a59cf8607ff566fb2f8ae5d2d7fb0e22cae036bbec5ef56e8360705a36df6187c97bf73)
    (pk 9 39 0x166e5624ee0305a36f935c7cae397b803b34c9e382dbb31dca392bbdf753f3e42877a672bdcddea1986c948c251aa7d7b749cdf66cbef8abccbdedfe1bd51b1225390180bb7b1228d8ebde036eebb945e37e67ee25df66cb63b598153bb22397d96aaf3fb75f25e64f7dfb94ae3737eba0593dd5abcb616ef796d5e98654be5d73b0981c4bfa7330dec7f638a51995114acfdc722f7abedca2fdbe14c32335d66ead9b7bdbe473f14bfa88bc72f72b149cc8d9b7cb5d8e856942ec1386aacd1b6276b98e372af6487e0b74bd5bac75ca767bc76372af7666dfc2b7bceeb304e2a47fa0a499f3c382d9f3a87dba376ecc773af40ee5153219f78b1b3667322d86d7237a928afdf4c25236f63d6b82c5e2bb3652647215e2cb315717eef51ba680af60c857be19cc6e29396fb94b3d7250afbf37ef746f5cf93864d77b85dbde07075b50d9cdbe2f17e1cccb8a300d9cd1b6d70dbe0b04b36f645517ee24adb81b377c8ec4ab6b2a88dbc7bd47b3967a9cfee57f87623639ca2552cf05c328e3ba301b7ee386f747b369f0cdacd31b454c10fa6ad))))))
    (br 93
    (br 133
    (pk 4 11 0x5c96b8f4b25b35929ab159fecd)
    (br 137
    (pk 2 1 0xe76b)
    (br 174
    (pk 3 2 0xf7270ad87)
    (br 101
    (pk 2 1 0x67d9)
    (br 167
    (pk 8 38 0x7bc1693975f62b93ee548749992f8ba5ab6a731a79c7e60dbf54e3ef578e2e7821b753a4e673f1d06f08a61ceace60e0265614d823eaa43beccb6a0de8de4b5ea3def6781fdb94e7f6709fe1dff0afd47139f0ef613575ada670e55b3c363b9fc334eb449d7557e38fbcb51ec1338161b30ed50acb52730edab4c0ec1338687465b39277b16eba438f7ea60fb7359873fb3c56da86e2648662c61fdcff)
    (br 94
    (pk 5 18 0x1ef7282c7602e25606d876985b897be0334dfc4d5a05c281b03b4d3e30ee724ff)
    (br 161
    (br 162
    (pk 8 26 0x3993d9f0d2d837934c948ad1653966e7ee022d95d7a49cffcc9d4ce02df15cfe7b2a29a4e0e1ece62b277abdc05c4b6eb03a38176ba8735fadda1533479cc0b70ba699cf71b8f92c031bc93bd9b2791592c9a26839d86c3226e4e5376a8735fac1d1d92c34d95b03bfe3989a1d5a19c33b2bd039fd21e4ebee70fb27191d70f82b746edf3fb9496a1dd65a0747997bfe8b74c2af74f8f69386b3e7bcfe042ae627f8acc31e9f6493bff7a8087c029fcd3d5b2fd0a3997c9b50eeb2d038a998138ac9f1da599a9a624f67fd43a868f05259fde47b3359f4c79155381cce1b5d)
    (pk 9 30 0x13437e561b039ed8901f04ce64b7a7cb7c79aa27eca49c3a6ff3c372ebddca0a19df7393e520defe036f707020ed1fb2022b27f8867d9716fc0e53c7f4724e5d8f028fb745d4fd9861c1dd90afdc696f4b7fe9346f25b05ba7b0db3ccecf957e0e81d891b25693b89ec89b7a3cd5113661a1581d66773a99d5e1a9f0133fce5f2a06c65699f01c9146dccd399d74b4be4b2cdee072a7cf5b948957fe9ae2a5d296f969b727c1b0a851fc0acc7f6e93e350fcd91747fd961f4c2e93c571ee4e63b8457fef78681d9ec487615ce2baf719b78152d87730f6e4d156de4e6757b88081c29d910396d4fcc8dc5d4d0f9592c36da84d07dd05dfabf015795fe8362cd98f24dcc9315bdbbe6d50ce649e1480a2cba7f0b737ae38170df649605ebdff3d8d727e3a08f2a57135b32739996f8dd172281b296fa4d562e99cf6b3d31cd9eb4d929158ab0217d9becc4ad69850b))
    (pk 6 18 0x17445b9b2ccbdcc99f76fb5d7a2b9fe7be5b940ea779175ee90e4fbf455ef728dd4e73cf02f9c198b7b86cdf8d036d7fb02812d))))))))
    (br 133
    (pk 5 18 0xd716df3dbebb9d5eeb0db346e7f975ef012d5bc34fefd)
    (br 63
    (pk 7 36 0x7c913dc4f647960b776594b7c1586fff1b81b61dd3d4523824b6e1b791b97dbe338f036b290e0ff08a268d498c37386f04d7fd11ae81fc4c83a1fef612197b9e8ba0b2fb882a4bf81bf513ef51b957663dcc83ce64e1fe4fa6194a498b2d35b65bf)
    (br 124
    (pk 6 18 0x5c30d2372992c8f4b62fc46f2ffc1b3e82b22dd98edf325b048ed9693257b1cbd5c41ba6198b)
    (br 104
    (pk 6 35 0x1506c0415a4cee52cb7ba69961968aeb2bd4f65ef10666416f56d46d71e9306cc042f1a037bca8563cce732fc93f9960daccfe738b3c8f5fa356b2d30cdbd27)
    (pk 9 36 0xbdaedbc9c8e7d7c97c577b338ac93ffedf03d2cfeb281cc868293d88fc5ab6f273267924fcf4151bccb4bef5f7738e40ae2b49a9cfe07332788521b5904fd1f862f3586dcecf75a69e6aba456393f81dc434b4ca324e9bf42d05e8ca58973158ed1e3b8132e7713ddfc735919ff47311bdd1e3b3f997eaf456e73c95c7a7be9b560a4c749de9ee7a15837b8edf1c992d04809b81868d1b355897b1d8acc8dc7affc4d52f70dbd40ee703c6b7cb4be397169bf72c051962f6ba697c14892327e26fcde5f61b67828adca372fe19c3f48a40a8cff46ca89e608d09f9f9e9909af2fe2dd0aa05d89ee92f9fc34b6679dc5a6392c81e4e19fd049acb5871f312715cbe2bc357b9cb63b3544f5959e7fb0edc77fee925991e7d4591f616518a82b2f0d5e6b0d9f6d524bfdd2659edf178ecbecdbd9fc72e20769bf4342c3121b0bb05dd2673f9ab13c6dd6d4ee26b2dbd7e89ae67bdec0dbf4e61b1e7bdbcd702094a2691e671b8aefd1eb4dab05964e65b160573d98ee50545b76cb33ee0b7a868dd26fdb309324e2dd61a5a993f80dfa57bf)))))))
  have chunk_26 : ClosedState (140 - 8) 279 (0x8000000000050000900000040200000000000000000000000, 0x8208008208009249208208000000000000000000000000) :=
    (br 162
    (br 137
    (pk 4 9 0xfd6f9fef727d571e81dce79)
    (br 161
    (br 119
    (pk 8 19 0x5b40616e51d054de04ab76d1b94cdb1901c0df8aa0a55bdca9aef7b335c9e56038aa7c313e95984536a733b0a80ef233a700b384748847414a3aa19d5d67946f066e6a19d5d6070b85d73038ad7aeb53a688d2c0776d8f27fb43a9741f4ded6b8cc6ba87db47e440605ced8dea1b74c7ac598eefaabd3c8159102dd01cafc67a727de3876ffef216e1f5bc0614bc85236eb5c158c7d77bd43935e4a6dd0b1ffa92acff85b80ca6dd3727cbd758ecbacf27)
    (pk 9 24 0x6dd5c540af957899124d0afbc4f00f389a5667cec1739dede4e159cceea7739fa2b739ff608d8de61fe265f1b4f79516e2dd32ccc7198099a46f02e60136691abbdcfad3269126e364ecdbf72d321b2546757268364f7a13764e659fea5834a1c2a3534166abde5afd2daae27834565aeb8bd939d8b45789ffe16d34e61f298a8e6176b91c4d17dccae0e05c8e8db5cf1c967b49c1f55f65ba2b36a14a51eda6f712f8bcdd623d7269c6ded91ff7b2de472db6427258b52a0a49f223079d9a3b313fe024b032cdaece768bcdaea18292de4c103be8f601a699f4c8b333351ed3337f4b623d925bac6730519f54663b3f4359f0501a8719b4c9a4ba71c5192d48934341bf6c032ae6ba36c1d276980b9c472a6a98e7e927039affa4dd39343e0a2dd0e639ce2da73fe088e9626e9ae8a75d6700feef7b5d1602ab9ecf75a78ea291cc72591b4f3424fb69a03650abf49b3a99d1e1741ede5b5145d4d46c2e4494cee9f))
    (pk 8 23 0xcd3982c3ec493e3b31c3b0d87fc36560ddf1e408a5dcba13ccb9dcad7730bec934731add2cd1b0b31c7d1f4de3eef8a912530ac4d854fbde013309bceb33b18b64ee5f3d8abf5685fe719c5804ba9bc0dd96fa2db65afa44bc8545d154d69bf4a6abf2c4c75655bc9fc470506cc9cdfaf773a324e1a6dc4c575e83780ca60267651649cac0ee737ff5aed33fc9f2e836f723a7)))
    (br 180
    (br 133
    (pk 1 0 0xd9)
    (br 157
    (pk 8 32 0xae771ffc9d49631a40d3378fabc73df8dcc8e64888e8649d4c9329b324a31decd5edfa36e1d63478dd7a647a071227f4d1cf4caf36c55e6ae237b24b15b4d5e075b1cf3c6629df119352857496f8114acc29577eb4c63808dd9efb730af255e3346f3f9577da9cf6fd4ab4ab8afca2f4298e81038b535fadf49e2c598cb95be6681732aef2a726bfc1ed6bec8b5357398e7be2b22ccc95acdb29f399a15d37c9645ca16e628b199f4929b2d827255992548573b119cd163b038a92bec67271cd4dbe2facc577d94db693f39ce0b72b87726dffd5d)
    (pk 9 33 0xda2f7ed363a5595c76f8530eaab7cc2ac9ef22f0ce3b662ae861b01b32dfec92bde8b93916571c9d5bfa30ab46d50cad9acba0a04f466ab1d7cc6d5ea9e4e7f8bcbefd739fcd6d358d228e4545715928ca937f9e67f28dcdf8d0d516ee2af539cc4db7af5ffb876d4159b93c16f2606eccdfa59378d678bc4649d49b76fc367f2b713652c462dcbe15cce2ffb199b36623af7e8a73c1a4a59f2615d2643f290fb3d7452340d9b8a449b1d1b999122958bd6c0695d1cecc3ef9884f940d95b6406e4c2dd2bf63a2f33bb9457ed12ebd18cd1b679d59b8696c1a4f645561cd1bf41b13d1b33c6786c7d55bccc726ff9abcac2dccf15f6872934611caddce623b324c0c49cad5e6393cceb85d4d63af9bde8f4de63a0de6559cc66d619ab84f8b3223999179fdfa49ca5744d9fc2dd8e8ccd64b31db2dab3c5ee1bcc87f4e2dd5ccf1f18e57738ab150ca93f8bc1c932aebc5d2ae2c29ef1b9ef467f55f4c47bb2423157e2afc280c2bf901dfc3574eea442dd571bb764b7c764a32040aed9024d7fec269324c9aab8362e8aee68c0bc3af4fd1cfb5ae8fb31cc54cc0600958b116173c579c97c925291d89e7fad)))
    (br 189
    (br 133
    (pk 1 0 0x5)
    (br 157
    (pk 8 25 0x1fa05572686af5c38ec7a7fbff58d9e9398b228db7e7b7c87c15b239a4efd3f93e26b34fd1760dcee48f404b409daa793fcf6735d3eccd73ab814797c974e7f35e809dc3eac91cca9911adf9f4abadd926f1f393bc82a49ddf62b7393e5d5b16f73cf5216a9168550d1b7bc0a3935b65f6539e3e5754c1fb301ff9a96ed668d82bd96d31c7300aef283b1ca99393798efb2b461573dfcb7cbab672adac49121a49fec6e531beeee62efe87ce3a5d7ea37985dbf22434b68df64372dac724e73a73ecfbf93e96d1bb954ecf15bde5d39b5a5)
    (br 175
    (pk 0 0 0x0)
    (br 174
    (pk 0 0 0x0)
    (br 127
    (pk 3 3 0x2dea44bcb727)
    (br 113
    (pk 6 19 0x1f6f985d8e59e236dc9c6ef762516226f4926d3544655be069fe4e6dcd513d7af474c4cd317a3a27f17924f39b6b489d63)
    (pk 9 27 0x1912b8bdeddff956791dd6367c2815fc2795b9c967b9cff43dbc9d1ad3df363ac1499fcc4572ad34b7b59740d8ab0a9f72b7c6e525b2d0d126312add5bf4fe2b9683fb8e28c1c9496a377fef7243caa625595918387bd6a36dcceb33dae89f0d5981c3ecf8dc57230aec3850fa9a448ae558694df20db782ec873a69fd758fc6e4bb3b1ef37be4ab04e1f3da3cb4156c5d2783f978f653470d2967c67b2498f322437f4b636d486b6a03269122f4f88ece43f4596f3d88cfe8b11a95d7b9b2b61b7468b1b8692ed1ee753c9ac499cec56ef98cc1c4fd7c9cdb1347ea9ec760a628ca7268ae87ecd33e3df175afaa0eaf4589e01d18bdee8b0d93b98db8ac269581cab27c3e0a4b0afb3ef7a14749f2adb24b2b57ade62565a750ac6dd8b1293c553b80e661faa140343f2ac4f9845578ae5446767b7304ea558cd9f2a15e79decc6dc0fda6091e69ec1f1d51a37847b6c759f46f055145c71e536af6d49f63f2996cea052bb6f270543b4d0bdb766a2cab1babcac3e8fdf8148dcc7953817c162735abdda2ba4393edb0a9c94fbf758ccb58967de99eb36715b98e5ab1d6d43e5b46e6b97bdec4a43a0de67b2302b3a3793e938ae4f0dc9)))))))
    (br 90
    (pk 8 31 0x2da4feedf53be48caf3fd282e44e332e92b7df60bb59fe05168f75e697c3fed6f24494c5a8b293ccde2ea68ba547a17e0e2ec9c525709f6b2f9374c7fff54f130aea76acab829137cc9f647bd39eca77e335b689c9cd944dd6e2b31a599996687e8b2255e026b2d0a95e653025aa4dfae7227ba93bff13c52f7179bd5c2b96d13715bdc64b55d669a12657b66b13cd5b115134f94fa67e9b66b4d0707615ce9bcc77b9ff0182a9a532b8f8ebe1f25adee314ad917b21da7c27c93aad4d9ae9fa2ad4db62bb743e63853ae838afca6f6c912af55c6b2f1753ed372a3926cbb983)
    (br 81
    (pk 9 27 0xb32ae4ade4f8f56355dba7fbe59edf2309f16d70771ce493e8cd555c36c7e234586f37dfed3739d92c4d24b5cac7ab19fe3fecd16e76992d5723f72aed589b1301b462f6f94a2d9a792dbdc89d9956268365fa735927644f3ba113fc9f356b4f722716df06d66fb3fc96ba44c1a4b4ee032919abdcf25fa06cae53a53fc89b5e4e5b156d3198f5be4a93924aae966237fa58b785ba56793e1dbfc4f73943aac73e50aea4736b7d96c9689a4efc1752725be80c1725520af25b8e5f0bb3fc95bf55cbcb4dc2b44def599692a682b25162b8c7dfabc59c95d0bb2d9cdce4f82bc91225a956374d69855feab969292c8fdc5b13765abb4f01cb44db31eac67fb3c54b3d92311b5617496a4563703abcd62a4d0dcbafb6abdedd31dce538980bb3b57853b51bdef99cc42bf239ab679680ceeb196dae63a51291c59277e49231b682edc38dd9ea7796d557b3522031781c9f15ded48476614e6599ccff15ccc334a269e813a596b0436c3983)
    (pk 9 25 0x1ad92924d19fe2acf4582a5aa62605d8693e537bc0a5177dc89825fbd5e481c7a4f9289fa723150a02f25ef1985db3deeab8f4579c02c9f725939a649a1a4e176532b89aa76ac44dcddc7749df8ab520afb019264dbaa70ac3784e336fd572d924da0127b9d9e2a1e454be4e4a3d3fc3660c53ad459ecba3cb9dab27ce793b5c5f2ebe42b935d7aefb1500fde3329cdb2bfb9efce26bc8e7f7939275585548d647579235e49e5f30fb7c93ee89eeca749df91614a30ecbdb8eda96a4cf7eeb7e8b24c9e4fc936dfe3d0d8762d7b294580dbed7571dbf27c34ff1eb4cd5bb85b29398ac5a8cf693b77130a4f66e2f01da7ee1340fbcdd018cd680e5d2b8e55d55d18d6376ed2701a367ba917918fc923c93a691b4f9cd929c58f72b2adcad73d9fe0d176f7b7c4f4591a27bf1691bb9f223134adb2d72e96bab0bc6f6623739223df2be2cf77f86c2ec4c1b4bcd1ab60e6f))))))
  have chunk_27 : ClosedState (140 - 8) 279 (0x200000000050000900000040008000000000000000000000, 0x820800820802b249208208200000000000000000000000) :=
    (br 157
    (br 110
    (pk 5 22 0xcb296f8a83c9c656fc9b2d2c876bedb1eb8a22eb53879d5c893fd5e77)
    (br 119
    (pk 9 27 0x2d978c70cca73d8293136db51130d1fbccc3239dcf49f9995b7c5233af14d5c6fbe3a1f9f64d6446ddf508a3ee59bf619ef2eca84b2f7f83bad9ad248ecb4d1e6aef1c2b1d48eb6cb65da4b671f84acd659ec9b23a692fb46185eff65975dac49646d237960c7827cfa9fbd5f965876fcdb99d8fd5eed2ded89a36e269de7e473aa8636ece8deb63feca67d79bfc11776c4b2515b04cc67c7ecb3371ed9233b096abe59fefb2689a5eaf2315eb187820af7e022b0ec3627422eb36eaf21f95ba3d967b2a3ba71973f4792d4eabf3860a3e487c72672b71e8247616054aa288e2fe575ac666aaeb1a9db658e3c7d76956fb1df29ca3dc330ca99ac35791f9f32ac265d4f9578d8ebaba3d9bc75483ee527cffa48accf9625df08dd5e69e2ad34abbe9571b7db8ab9f9869f30557e523daa36ed1d1b757094727)
    (br 162
    (pk 5 15 0x549a2fc7a2b2e964ee448b2f24fb9d4e7383b7c5327)
    (br 118
    (pk 8 29 0x1492730cf4933b728eea47fb113e79a22295d14ba93636eff8f293b34f73f7191e3ff87e750724f5e956c7499aae938bc890f7289edfa54454333b041eaf55c12b358c662f1e92d9e59e77114f58304bc4bbf58d6663a3623f3711f859565a3de1ad897e4ee44bc92736e55d6e28e461ff36d05c8e4d8f4abad9f2114c5dacd2cec8590b6a528bc66f211d48e9b69d447fca3776816dd27dddc48c8975bf9d615abb8c9f7691cc4b607669feb36c9fdac198bcad3815eb3b96c8e61d1eedd90abf8ed433aabcf2a73fc1a41dce93c9)
    (pk 8 42 0x940e7fd9f8f0acfb074a3fdbcc2ddba1ded91c4bf36f8971f9d45208a67ebe4e25df98e1d97aca449273de18968a254b67986543e6956d66b18bc768f09c075a1e63c54c3bbcd5ed6769fd654792cf430e4e7b579364b6d9acd577998767b7cb4939ea8af2ff4f8239fe4e4d8bd6525b3d5e9f2d4601d83b0c5b7d4fafb6db753e7f5b6f968259e673aa22334aee35f10ff4fc975a9c6e0f1281a5ad6323793d548dc3314c9cfb1bbf92c79179f46efb6b0ccf61a424c3e5224f9824f60ae20e76df75817bcdb2358690e23eb534f6f99bd5bf37cdc8e6cb0d6dbb2973a4f2449db766a3794df21adfb959eb2b9c52f96b75b643eae1135759)))))
    (br 161
    (br 110
    (pk 5 16 0x8895a28ca44b1f98acc76cdd90af5e4f945073b83c0f9388fcee5)
    (br 90
    (pk 7 37 0x3c9345e6b2bb48e46cb33a3cb6a2233224c416c4575b3e073a78dbb5bfe0b92cff299b6153fc5eb4b2f6a4ecbab82f4d3709f93f380b27af39dd3d7c5f55f9447eed2bb8c2b7503ccaa7c762b9fe07a76c89e77)
    (br 121
    (pk 7 21 0xf6069edfedb9570a0d2f2d4727ffea8b3127fe58c34d071343734679ba0e9a8b712b0b57b1878f6db35893d49edd65b3c7245849451c95b7c2bffcf5ab91676670d9edc721f339877a8dc16cc4d7b6082e68ac87e3b538aa913af0c6d30aa559f534f17bd48eaba3)
    (pk 9 34 0x148b50df4fad26dac8cbc67a32589e3301811764f70acb32cdcbe0663e5af897b74ce5229933870f0bf139d5fe29377a89e13e2ff70a23fdca5bea2f69db9638fb89edd058d65edf33a8af1c6b3165b6d7c1a9636e8c6d998db74f12aed3166913b357364b6570f50503f700f65d66cb6e2b8eac4ee797285b04fee0e5655c27cafdc32f895d919e5644abd662b97c3ce24d072ce3c4ddf9b2c39b277161f2ff9bb13c894d908a61b6e626b30f8a3cb2c58474c1cf93ea1abcea9a7b83887eee15d966b7c91b13bc99cbf3f32c0f75a2236d472d27c9b2ca2b333ba86794d3fcce7b2fd3846759af16c4e7d27c8fd40b22d5e370500fdc8fd4eafc4fa59ea46deb8aaeacb53d4296a2c66790911cfc2d7f9ca0b233abfc318e31c372ac2e4db205a699fbe07b6466af0ddfe4fbacd64d317b9d5fefc797a80f3c96b79a7e1f6e856c27bf13cff230b729857e25b6e72815fbac0bb12be2cbc18e01adb164b6eb95432b199691869e39308a015f84b9bc9a5a02caf873cc0372b769133f13bad9602e7ec4e7f9ebbf36ec74f2eb4dffe459192d0fd573d95338ecabc7b2ecf1dda1b37ee2c3e7))))
    (br 104
    (pk 5 15 0x1088bddaeb3d82e422989b735b34fefd6f912e9)
    (br 155
    (pk 5 16 0x298fa2cff17a8affc9f292d9fdbe0b36e620d4a7b)
    (br 179
    (pk 3 6 0x5b4583d96279ec1b)
    (br 94
    (pk 4 11 0xf706c348ccb52db74f6377289e0d7385)
    (br 121
    (br 89
    (pk 7 29 0x74bcb04576e9f535b8e56e748d55ce9e7078959c738d7fc7fc7a1bc33dc0da50ffbc8aea557cd0362b6eae987d6db1d216c75b7963fd660e0555ceaebf92c8292ab374bac0e7fc37b92bdbd42a4a2b3fe4db2ec0e5d14c7be4eedd73bd4355705b2f5dbe2f)
    (br 184
    (pk 6 23 0x9e8f0d9ec1293524702a7a95fb9d9e1b8b3391bcc9bf3fddc5d38655c1c4bfa23c37ca3fdfa4a34036a453c391dca677103ba70d57299121b967f6dbd5be2f)
    (pk 9 33 0xc5775b1f9fe7f7113ceef965b9415be2f1349e7fc36e512ee38e39b7514098173bbe5bacbd70368d9a09c036a495e59a036275797d631ef394f094567fd967ac14afc14528cba1e59ab706d0d9282a9cf253c17036ba3fe56e1f67bdb9775c150d93d8902f4b1397d45238b1aedc702e793c70526d82cfb12cd8b749e97d4ee704e53f1f852f2a77f0cf0db5cf4c39fe8e74f11fd9c8b3220acb313161b11ae89ee271624ff2ac4f56e7f11a3bd8ba0e079f1f773be6a2ba4c4fe5fab865a31995b929f47a159198e9a1538e7723a2c795d1948b08dee7e0a7f8acba26bc719495b7376438f74ecf86cbe0733ba4fee21786052542787d9f160a0adca9d59af74553974c146eb0db899f0dbe2f03671aba509e520affc0aab974c3b5dff97c723e3ea9dd8eba7b7f2dd27f590563cf18b056f9df6c8b0f327f0dbe2f058bb434de3fa53e94f579d4759d7ee6da5fc32bcaecb178788fd454effa304f233679fd9f6e3825c3ae8ba7a4d3fd57711a2ae1daab5229f77b4de06d34940a054871e5ddecea369f3abb949a4a5f67c2c5de902d9cff14f1c31741c27bfbd42987aae35be2f6d85e9f8f)))
    (pk 5 14 0x8bf73dc3cff8ed1e0b2d917ce7bb136e2799d967b))))))))
  have chunk_28 : ClosedState (140 - 8) 279 (0x50000900000040000000000000000000000000, 0x8208008208009249208208000000000000000000000000) :=
    (br 93
    (br 195
    chunk_26
    (br 87
    (pk 9 40 0x661a0adf8ae78ecd29bb58fcbe44a9f655e7b1da4e2d4ff7ea73e8ddc228cd4524c6e7d194b69e5b74598724e49ccfb6ed9f6e6fe9d167567a68728c964f9599f8e9ec46764fdacafdb7592715e5817c4b34362d658ad27e249cceb66cd988c1dfb2494ba3d14aae4961d66df23d2b1f912a75781c9f2d895fe24950396cfaa08ef2331ff5727db2954e77493b0553fb655f2dd63c929194db2ba18e5e1e5f29a77994e8f82676dc6df7d8fc535e57c22e7137b51e3fe3dc9e595fb66ca1176a4df2af3582b7c55b64cefbef373b7e47a5625631d999b62aba37ebcb79a4fca5433ab6d5746c66c4ac661c6d2d3d5fb2dbe35f79bfcdb3072cdfcfc57ac361e56d8915b959a3ff2cf43dbffee115358eb6c7b3fe8f1ba48ac543cbd8ab12df15857247b47f30ca56e7cd4ba93eaf334536df944a6646dca33cb149e86c4faeace4e227f6260f4294d2aeb436448a7d6b3898369c89ed89b465f6c8aed736e8b227fab260cc88c0b668b6ca9c1b1271d8562b9615a7c1415950d99c3da6d980ed68f25857b2644ffe80e1a2695df9975793eed3)
    (br 189
    (br 133
    (pk 1 0 0x73)
    (br 157
    (br 63
    (pk 9 35 0x6fbedef338cc3e7b1ac7ffccfec12da1a9f804cdace3ca3585aba3dce2fc895391e0e12de4079f9d5cac5501769ad5ec4b898753b9d342da272b4a1fe8f5381597799c489d914f58b67a251cc9ce56ca4f632c64d2d8d89b966cc92496b96cc7c76d9126380a9df62b3fc87edd8d94d27c565f6db9d252693fcc93d98f6eeaf7281dd62bc9a077f499dca56a30fe5ecb2937f4e570a4c5c5342dad7f918f415ced96d97c461a0793bad743d91d254e6b46abb12023d5fb0e23eb119ec5e6b624ff018f32ccc5a9a13649ed976630eebaf2ccff15db2b64904aeaf68e4ee623c0e75339adca5b47a955e5d39bad6325a4e259583f25663d83e75938acabd79bb369dc9395c59bdc78db92e48ffdf91e39a2725aaf8249674625816cf2c16d1d2acc1758d273a8930b46cb563728bdf277461c9dc6edfb1d525d16cac75c48f27fb129635f38a4372feb2cdd6e325a864f8cd8249f9c1301f2cb3758bdcd340b9cdbf37e664a4d25b04d7b21b)
    (br 75
    (pk 9 35 0x29c7314fc8b874fc8e11d299aa04cfb27399270ce4af913b28f3672c9676df152aeb439d39e518a773314aa5b49c270f3276f8ccb6c60aec812ae46b2233c8a40b88edda76d5c66cb39a4ee52da680b979cdb6b1b7ee560b8cea592d017e92cd947661ef17954d2dac67f65a4965b6fd77062db3b8aeb782b3d66337965b7cb5bf017eec9e8135f37692d437dbc9db27056fb6ce6b68f46f3f91a57f82e3a92691b7dcafd2d36548b994c55742ab3e7175ac39c9248cca76f2270126bacc1089f06de8c94514e76f26baeae5bd2d1bc26baeae2fe11738d776e3d0ff3b7db6ceaffcffb12df51525672716f719ff2ebc806bca6b30cb82016b37cb53f58e9c63a9cd927bdedfaaf240ef7f276c7adb889c73c18f0e7bf4afd63052bd496a117389b2746f50c171363d6692db5b37c734b05def012d009f5347305c63c9c9aa7d93ff961b)
    (br 51
    (pk 8 21 0x92791ea692d9e09cdb924a9fe939276cf6df8b5b6df92ed6373d5c92b62e96a7c268262f65b8b7ee61e49f5d2d398136dfaee243ad7bf056b225b023bcb12ed48041302effabc73294b3e65e0fb5805280477bf2ae7fa4e8c7f81f13a8600953deadd9f609e392cafed12cbdce739268c04b62fb31ce564e011755b8ff4b118becdce93a689b656dc63a9a7a2570eaf2d151342a8ecc0e7fb6d27479ffe584ab5eced5318fd62d59ef9823db6e2a469637ecb3db6eeb56e05ef2db85f5e750ef13b2dd68454c8a1b)
    (br 39
    (br 219
    (pk 7 30 0x3f92edbe7d93ade7b4794f6796bcb12c135974963c957eb7e23b189a5db32c89aff3672c49db759964ffa716c1c9f1fadbb98df924a531e44d95b79fe0714feb5db8579603bdac63da3243c9cafa73052cdf17934f61ca48c7c74b24d396608724ef623b19277fb6e1b29d966dcc14b36eedcb27f9cc27)
    (pk 9 28 0x2ae3ff7e93b3c1473b3e9b247f3d398f20d8f27bb2758f77c4fceca7bdbde55c1bb189acfad0acaacc4d6fd18665d36c7af2fd399ec08e70b4909c7b2de1b7e9cdbfa729c9a33e727b59b7c940e1f0d8f65713575b6eb1d5cc3bfd112df3994c9b24f4fb26d9984d796ca9dfc465b67d25d6abefcaf3d6dc255b15c8953aaefd3593e58def55ca7a9c8f9cd99227f7e235a237311a9acd8effac1dd7ca5423a90e2942693bf55e06c96f27384e0db34fcff3acf425e526b64e381b59c924eb7a314baf6c3efcc9f3fd27298f5b606e481bcf24ecc6dd6bf479d912db613a3855faafa724c5d35836a4e60aa71514ec67b12ad11c95980858a5ca0704c3dc9dbe55f7e531feb4dfd9974e6b19999e925a26a30bf94a65700ef2b339f6db2924b53bf92bf3e6a5247b5a6ef0873125f8faff89f3b399b20489cb1b759b1290e09dbf6c8f27adb53919cca7b143f))
    (pk 8 26 0x37e731d4a65492e1d4f9f0d964baaba4e2dfd6246fd1d994e0453c4d75b78ccabf133ec4460d80ac67b598cd138f22d97b7cba0e0397525fc3dc9c9f6fc159f57968bc0b0d91d653b89a0e7a2355c139cdfe06c2ae05687c5e0b6f370e466231071d9ec15038155c1bf999fcf0d74ecfaaeff1ee4e55d27331fe0dabcf43d53837b2946fd76e1b15896c115a349c7ff1365fc36e2c11b55757b95be53c542a563ce7bad276dcc115822982a1d573da4f21d891bf794fcd57bc8d8292e1d8971158aaae93e7c3fecb6316cb286ce65371070bc8d893b81bcf964ff717ea4e6b3f976cc79cb1e49f86cff759873dad1251acc270a908928dadf31d5e5a17d9918b5ed961b135e4667f367f5632c81dc4ff49e9e45)))))
    (br 174
    (pk 1 0 0x157)
    (br 175
    (pk 5 15 0xabdbd19aaf6e2788f34fe4f974b68de2b3fd9659)
    (br 101
    (pk 4 8 0xfeda3cd12ecf427b3bf4be77)
    (br 161
    (br 167
    (pk 9 24 0x47732f7bc3ab9834f1dd5c1cd5ca7b23453cf1cf0473b31f57dce5795872b315854e7b25329c4e55dec71732fb052ec7ba729c9151bc69fd5e2b6695c710b9dcc4e63bda9c97636e0990fca67350ceaaf24cc74f275739dc2c8e7cd4abc7c72f8e5b634b304c0b87cfbf62f15e6817239fcfa2a5f53bff270b0bd73ba9d9e0aaf7dbdeeb259ac7c72a2f3ea379fdceb3673ab36c7999acfb6f2715338e75767816b55e71026e7b329dfc55f28dbbfeda8e6c489fd23cb510fd6a4e2b1d8393e55c62af06b0b4d7525a378bcdb676dc8df21c32b2cfa471cdacea4d3b334ac2b05f0493a7c3b5f54f6939cc1cc139d38cf9e4aa46f7b2a1b14f2a8e3b39a3356fc10ae520a1a5f6a1b6e610f96eb13dcc955b6f639ff6378a7f6ec749f3db05d6fe1c9b760bfe14b6e7b791ed2c8dee1159eeb2962706f115bdba69b26c85d9cd66099c3ffb6a735a7e36b6e7b712a127dac4e36d9bde23c9d9e2a4f8a60e1b5d)
    (pk 9 36 0x2682b2773a8a4b36535ef3fbdfff716dcf7e694f30eaf2d9ac34f3170e56afc738a7cfff043353589db6fd25da4e560e13c072b25927db3b0560e2aaf2da9c87e396695c26958ef1224f66c4bd8df0cfdd9f1509aba07ffc0761c4d8dee1cac8de2b8236877c51e6dec89e7b90e0695a378977b227efc9312a93caddba2b9d4a6477108557b71cabcd9e15914cfffe53dce5b4de0de4f827a96fb35edc161f5d939adef25b3893b301c52eadf1993e0deeb6da9c0bd780f9ae1c96134b693ef729ffcd6df57bad9a159370e61cc73103837e087f55ba9765a8e713bdcab1bbad456fa556c856ccd6f7b3d4edbdf89b165670f1bc93b395e63e127b3cb159d859ecb0432b3bac2eaf2593e48bef4870f81c286c0dd5c09171d316d9f2dbec9876bafd53594837b7436e1b4b3b7b70efff1527b0472cf0b327b38cdffb34c3abdba95fabcc963960e2537bde59a6997488ae1a2379b27657df81dcc150d7e90ffff0ace46dcda7306f6247b70d6d5892ac3e932f951cd9b870ac69e15e2730e2ccaf10aef659b389ad9cd3ffabad))
    (pk 8 33 0x1fe33c2b5c755149f22abf47c7927bff11c87e66f1775783fbb759d3cbd18f47fb39c79427958ddbe49c548e06cae06ccd3c9d479578a91c3661dbf67d9a337e0e66958e7ca373641bf76099e0a7a15e3c46fe3bfe8153e11abc36d606c7b0a6b72a3c9ac15d037638b066a30b198f42dc2e6a9f4e6a296c1380c56e503bf49f06c9a9333b7c6f96cfb7ecf1b9adee2afd2eabcccf2b9b73fc581c34f21fb7c159a915ffb124f9feb18ad974e4991d76e4d156b8bc0bffd966ab12279ff95a3dbe372d8f79c1fab85569bf358f4db8bc16d76f8ae2b539ddb25d2d658d29)))))))
    (pk 6 19 0x12c0cdee68de592d84d734aab1e5abcfe6b29dfe0269f1e81c3581e729db2e7f71b34fa632d351bcdc73fd004d9cb15db4fce757))))
    (br 189
    (br 87
    (br 133
    (pk 4 12 0x5662dd67b5d631bba42bd93f857e535607)
    (br 137
    (pk 6 25 0x77ee1d8d47ac65ab280eb6cf57bac7573878cc07aae7f6b4d1b9ef244dd912d3644dfe03bb80f1644d64d9a70695dfa3d)
    chunk_27))
    (pk 9 27 0x4d023b15889d1a26cd89f4b052f84f8144c793f8ad1ac644eeb09f52af6fbac667f0700f133733d6b65acf78f36db61ed633579b736f2cfe9ff3b6e8b749fdc39d39ff70701c8d5e6d0a876d71e014e7dd883307314bb0ecf5dd92ec12eb57c4c1b1bcdb6714c4b6d953f97cdb6bd9ab86d9961f2a6b268104eb19eeae44c9a26b5cc7359fd97b2daa31e57d9b15ac8464b2acb1ba26af738ed9f7281e9c0ec1d3ecf66d1ee329b5d9636a7e372c96a9dfe0383b7a80965634ada80f9b01f9cd6fb6da6b7daecb2d7bad96312d1b2cae2265afb46c06b1b6ceac49ed16529acb23770cfd94d3fdeee766c76379253fe83b4f6eedb8da211db029a608ee04359b230272aa378058fd9c467570e925b1d81df71357812134cc36ebb94171388e48d7089573e90881251b82969edca47e938272978a48ebc031bc213db01670764ae1df6f536f5767c84408bdca0774c4c3ccb5f16d2642201db70e2f76adec4a5b6a6d4ec037b8ef3c6da23f67479836f0274e2363a3b92cd95c07e3ac4eed4871797cee026b91f19b57b29eff6f8397dd15d2f9b7c941f9253ec804a9daeffae63d))
    (pk 9 28 0x5381c0b9b3d6355da6f78bc56e56f9ad16268172c55c172dcc11b5ecaf7915489f2f3ebd698cb73920569ad8e6abaf73655c752bfd89a26ebb5abc7367b6aff09bb2c569f2fb713ba9c571d96da6fe2db4d3ee73ed34a62da7dfc06930b61afe9358d8ea95eb76233d9699d7adb71622af131ad485f526ad3c651b80cfa05b7b8b369bd91331ad64524fa3c13b7cb5b646ff16e9ca7078280f6403ae23318b1e8666ca680dbe52b1e9815b15b77337f266d1646239bc17948991b9a529d9b35de402db98af402d57bc027639eecb7fd82abcab950262d8b0abf89a31d057dad2fb9b368b678ac37012a2f8b5cc56cf3b25af55e7f0f1364873155a7f5bdfe071e8b74c2a9f7384803bf8ae72e5a2d1b640bbb67b36153769f0f9fdd66d9d857d4075bd2ab5807abb6e7e32f6d6433731af896c0fd92af5ea717d6f6eb5c3e2a57022327d8805fe004aa7dea7fa9db24b923d13fa7ee339fe46abaf59e8b153b8f40eaf7393e4a7ffd)))
  have chunk_29 : ClosedState (140 - 8) 279 (0x50000900000040000000000000000000000000, 0x8009249208208000000000000000000000000) :=
    (br 159
    (br 121
    chunk_16
    (br 113
    chunk_17
    (br 153
    (br 101
    (pk 8 27 0x388f38469c30dde591323ee3d710246ad216b8b74d34cd8f97dbb30fe997ce02d91256bb3dbb4dd934c3c6ed999b4d8b2ccbc195d3b8bdbb1eb9ca68b7db66267bb5d965f7e9dd18934d6786b0cae27f96462b90861fa6c4f22533b85da361f1e7ac0604f4dcb61abcc12e72db6661fb9f32f3e644d758932ecdcef7179b967ae058dc85662bbdc079efb0d99e46c36686b4cc4eae2db2f9a7ce61879e447b20d3136b05)
    (br 110
    (pk 6 25 0x1eff17abcfa514fa2289b0ca67f768131779d7a445dc960bba4cb3fc1e468997c960a7f445da0bb127761b6e9c76cf1e8cb6457)
    (br 88
    (pk 4 8 0x36d75d99ac14fe77538b6ff)
    (br 119
    (pk 9 32 0x3caccb55abf2d19abcc0c97a36339fb7e4aa44b4849e3e73fc32b7374377b9d71e673cbfc8fc3392ccabfcf11f864ff3c5f65027adebcb0e5ac13cda8f2b761b74d667594f8e51da7039757d6030560bfc665313f2fb327f4e09d9ff6f99d1d3e89e5ae31e8dcc8bf3aabdba1f32da5e9aaf63aa45ec5b45b46fbb3ebac76edd63ac8d8cb18f85eb30b2be861cc6c2b85199d6d66464ca616936c6eb298bfc302f3cddfd82f4d4a57a1899913dc4d89f68156689e794e9484b34beb8ba2389fd9c3b2fde1b9294faef7c4913396fcb33babc8c9f6fdaefb01978af7ce26cf659662582d66f3ae49853dc843e0a6e67994f7fb12e2a974fb0bdf65d7bebb7e376794742fbd0be2617a519fedc4f4e31169e5ef29365829ae8443489eebadfb154626fd63ec28bc8c0bdf8c7acba796b7fd11d71353bdb908285ed62ce7e420a6b6256d29d5b8af899b88cb6a4decba4fbd5bf8b19e89d38e4577490a7e0eb0cfb0a2d8ae46c48254e037ccbdbfe7)
    (pk 8 30 0x1ad3eb3194ba49711c5251f76a2cb3de3dfe8bac065e1ce2706c599c78fc47bade191b2ce2939769a144bd358893c596c4e46b345b3edd98ed8474e3fcf1c36115d3ec474d49badb65d134b6ff13d308e9f018dc16db2db8ca67549bacc871b4c652f50ceac55314d65d83ddca2079c42f777fa4b2ec769a44e18a873eb3587a6ba6b67b1f98766212ccff1ff253449e2ba898ee3c5d8b1d4c67e27c1689974c92fde32e889bc48f646de99febc7916c8dbb7729b2fb45d7594f4513619ddb7ce0ff66ff3cb9cee147f828ed9ec344c1eed2982e9f974ee3c992bba42b835662b9fd4534ee7a1933)))))
    (br 157
    (br 109
    (pk 9 27 0xa745a359b65c45edb2597c0d91b6c897197d162f05e083e8445815186f3c7725b13acefea25e11dc691e59978172cb48f09c84b362c2054b3559e0b0a6ab1799ddd26aa8ae1c05eacf15634160f23f0e397af8c17197ccf913b83c1642617e66058bf19354be5e45a3f05b82e785f840becf04ee0f2d6782dfbf3b2188cbd4282dbb4617a2c2fd1fccae2f8efb2051982c974ea22db9a937cc1b17c5e7542e75b036c15bcb609738bc7606d1a2c0b7b1dd88c3e6b0a536a642f1f6117f6666f342f2783fba55a8605bd9b74348095616333abd41f5a17b763526c3210fa44adcb7167928dc8d34023e9fa4b1f46e102d4c4b3eb13ef3e0d16e4590b13e44fb644a7ead9367e49428ceb4c34887dd96103d35f2fb6a8252fc293c0de72526e79b61fa842e0a915105a30873c8c05161b1d21ecf66c0fc361256f8141b8b48732f4c0f0278ea2f62365a2dc6dd97db68f71615131d6125058131ed5d)
    (br 110
    (pk 6 22 0x1ce487338f307f9dfc5fcb0b75d3a92c176ec5fd64dbb5be310e8ae759ffb61b69c0bbbac93e476cabc89)
    (br 101
    (pk 8 32 0x374ab230ae165a396186857374d11f9f5653ab0c961a47bb250f234a4cfadde12106946cd849653cb17789d61e7f0696b6f89a424a6b3f9c4ca9d963ff7cbf6d8df7bfb0bb9b26e982af22e2dd83c8fdf3359746e8f7db75a6cb6f92cfef6c24a0b020f97f86b09b4c7cfa06d282fde53611ff4e0573242b4f6e82fde27e6416a1809fe3c05d6d07485bb8435a637252f078bf7db7cd6db5b0b4cb768b599261b6d82c67df7d83f3c3c9f32f1b9f51bd7ae96792cce178ceb67d32c5f7aeb0d8f65f82f796799c070809fe74e9a0f010fc5f6df69b6ddc7c9dc95bb4d2991b6c5e192bb7cd6fb6267a9c844a2cbb66989dfde2bc78dc17515da4a6b179fc7ae24b6c8522cc5b6cf23e71757c89)
    (pk 9 40 0x3e66b1663e93ff30e42e845e5fd527ed63cf580ade25d3990c96d6a8bf38737337b50dd097a6bec6bdf1c3baccbe51b522fb6fd9543298842b3c0bc307c172627c9aa45286c4dd31346802b36d913a66da7d7a368cbaceefe1fc570bd3416fbd3621454d1346964414a74fad13fbe8d8ec0df5bd44fbf8ae3fed92f2c66d3764d95f04705d7aeb358dcbc2fa770edd1e6cc6d16e097526d3254585b012f0b6594e8d35f60a608fe3fd3abdc646ff3aa7c4f8177969bb99f02e1605d76e9fa3794c50dfe0b46dbe0a9329bdac658d1a2f34f78ce1113508720f90a115224664bf05ef74e12faf2c1e54e9a53a5dbc6b46532557e5d86ccd3769325459dd35962326f58b684cd4f9d68baf00bf89f0e81f7b57d381776f136bd4e53052b88d742f3592828aeeb1ba36932ee1ed38cebb61d7828c5b4d3d82c0dc222bacd85179e304477965a688fa60afb2eb6ca6c4db03659d3a6ec80da6beccbb36c93e5d5bcfec2620a27e1beb6d9e9b2bf444a0d31255d236d9fc890cc9f30eeb259197f38b662cd35975b2b329b36fb0505d6d9de8ade3df798a6c51eff66d86460930e1de7a2cf29f289eba4be0f73f1))))
    (br 95
    (pk 0 0 0x0)
    chunk_18)))))
    (br 153
    (br 119
    chunk_19
    (br 124
    (br 133
    (pk 3 2 0x62a69e1)
    (br 161
    (pk 9 28 0xe4ce4fc783d89ca94f2d8ff74a6b35663dc34d129e3ccec4efd7cc4f3145e99fbb66d9a3a2abf559fce25c6b3c577cc7233b6adf8adfe2782d16cde227cff1fffbff80d27d2e4b62701bfdd65a9d7966b9588f974d056ffdb458cf84abd59ab3327138d9934b3608c82e7f33b3dffb6cf3453f3166ad036e1bad965a9345655a68c18eb9fb961fa715ca67d7dbacc70197c4f9ae2b5bc7c1d29e7d0197df65a63fb89f47a68cdc41e7be99eef247b0becc767c06f5213f70dda465ab367668487ee7c2774f4fd859ab30adfb4e01d12311d0e7d29bb7641add6b663a6e7059cf86092d236daedcd56d5fa2d514bf11945a7e4b67fbca247fd2301a2c84d7f7a7fb63cdb2330190be6f7d114e8790e7eddb9b7bf10e08b7ecf133f8fc461bc97670ce1997d21c7df4586eb3c874fd0911a5d85ede9c23f7a9e294bbdd3e31dd20b7bb893e1aa748ba66131dae9a7a5ca5b50bb74b0ca792fef45d999e4216e6f27079ffca767ff4c28c9742dfb056f06e791fd223e24ba8a7e4e0f3d9ac964d313b)
    (br 91
    (pk 9 28 0x3d89fc113c4fbf96f4d738ff1661c78cf32ce13e56067ef5853fbb2331482d1e63bad34d5320e80c3456cd8b4a52984dcfb61d163f568ac8d6f6bfbb220de4c7d64e70accb1163524a7a958bd4ffbb359f6d8dc594d59eec6719ad8b3618568ca4c868addaa61c4df51b83f70c6e65ed9f23b8d16a26ab9e7e291beecb7fb864edf74b30ca4cf8d4f84be1ac665eec4c15bcb166b4a796f88ece26e80c4aaffee4bb398771127971e53c7f4a9f0ce782cb199c27fd4ecc397b1e67bd49e29edb5c4f7e90ef3edb527133fb714e18dd9594bec2ef7e13e6516524ac14605bed2e3642fd5bacf619873380c959b6fc5b9b2f9b3cde4e3c71d94f159e5bf07cfd27ba780cf1dee7ebd92ce9e7b1592c3e2791f138a984fcbb719e4c8647dca43e8d92becc701a895ddbac6e3ee8b89ecc41637256fdbb2895a697cb6ed66dfe08f82daa2cc5272cfb9b6bf416515a4a252d04a4ec15251467594f1165cec498e9704aca2b05b5c598b36d1ed6a8a4ec323cbd3)
    (br 127
    (pk 5 18 0x34cb7f662dfbac06cb1bbddda4b5eb765f60bf59b1895)
    (pk 9 38 0x6dea3d82a4664a1f515daf22b9c564d96731de8e8b343b0c4bd22904cc99abe539388f6dac96936dd9ff166c67147e6da426533f91ff4a78b6b642b4fa7e393678b7e6729ea263b10fe11bc98fc472ffcc99cbd31954a7a457bd4397c5747b6d86fd29ba5bfcf8537ab34b90bdc8d86cb05a457bcc715c6e5f6dbf4a613927eb17d2c1d359d67d50e9766889ac9ad8616ef7bad1e617de904e0eb3e59b130e4ed7d303cf7f5ad87d1f6cc379bceb3ee18a7764fbc865d60983a03358cebd27c060ded767dd23b2351e209cfe9a0b1a905b13ace26f7e9b89a6576e8aca66389a93461f127529493eb8ccfe3b060fba7cc2a457bd6db8ca65b0f969eccedd67c13a26eb3597c966545bffb16ca8cb296b913478acfd296ab4d183e6e0e9d3861b745613253ee69a9eb262a24f8ec6dd133ba453bd03d6d515eeb2b0c6dba60dfb1eea584a7bde4d9f516463b67facc10e8b253d7bc56f12bc81e7ddba1f44cc86519ff037b0a86f766d1ea43cf2cb6b0d9b7a53def074a6a29f938fb52f792bad6c35c8fd4b05c46e4b3e94dba89ba4c9ee9f250ce136c3c5629efd468b2a15d1e3b66db6c3bfe7)))))
    (br 133
    (pk 2 1 0x29fd)
    chunk_20)))
    (br 171
    chunk_22
    (br 177
    (br 124
    (br 81
    (pk 9 30 0x3de95d65f1cc1db22579768ff2b8e644d167b7d948f8ceccd9fd5e8f473a27f148f2db5265b337acbe13fe4a7ecbdca6157afd2cd87ce69a512879eec3fb22d86b31e81efe0e618cf66e6618ce7c9cb36c9871367986947a7f59095cdda2bb357a7f1eb677e6b16f13cb609dcc89878e766d75e964032de18e61d3fb64d63d3ca8a580e791eb4d16cb39d872716d2ccedfa7c19cb0d22bb9df2dd93e0cd8cb20e9feeac5fa9699cdae1cd694d9bdd169a7381ea92da64c30a3333c4cb27b3f6c6f729e970cefc4f2d6caf4e67f950f656ee6f5251ccb41cf6ea44de53f92fee39acd2e4ae53fefcb3609660e4d7aa8c58c107d33a4a8c17ab5dcaf72905d3f1999dcf35635e9bf3d0ec7a9f3fe9c739e5866b60bb4c7075384f9729ecd25d35a64b0c7071945719b4dfaeb5394f36e6725d109a0e05d6c666dd1e673fd86e93b00f44d6dfba4ce2b9fefd3fd98551366ec83ff0e3dedd48b13ba59b512d7ab7c0a766cba65c328ffc16f9bf9a471ffda60ec9fb4e96367f4a860a58241733a2ecd8629cb982954ff8f3f4aa43d14f57b7074b34b4d12fd2662d97c8e53513fcfa0f1983b9c91cd83)
    (br 155
    (pk 6 27 0x4653824d25fa454b34bad8fbde64bc973358dbf5af5face0799b6472a332375e913b3ac65b59bd59b4b8b72a92ca7869ff4e39a5c971e1bc9c3fc9ab2b3bf9e4939eb3493a7c0e8b)
    (br 133
    (pk 4 5 0xce4abd12ff2a5167f)
    (br 93
    (pk 9 33 0x69b64cd2268f7bd653ebe417c11e6fd29928cdcc32899287cb5344fbf9132515a5c772713564f62d53c58933da877696d3295fb0fd1b7bc3eddb4d969a9bcd637237ca5f051aacb939b316012f389a9de44a4b26a9fecd93fe7f259481dc6531d93ed3012ca31ff01369a69ad1bd9a5313528cc574599dd6939fcbe465981da7fa3f64e1d24eb24b53f38d95a3d2c9e4075c268399cabdc4b2329c966455be1b814b8e311ff45fd92db99fa0e3381828e72afd4f966d948711b6f27364cc1af219b64f62b2fe99ef768a81d2e9a014ba263b59bb54e979601c273c84d3cbde2b077594f152f9cca7ea0e88d2c46d327c96f7c8a05f1380f2e27d9cd333027d9118ce4f6f1d7272f968f593cb93490eb783b0493b38a6170ae04f259ec80eb623f194f25bf9fa71c7b64ede73ac8e3cf4cd9793acf29a53a7c9fb3833272fbadfa8f0129e5a23a6b05fce7074dbade5b33a9cfed96b25e6c9)
    (br 173
    (pk 4 7 0xc92b0d3efea7479adb24d)
    (br 116
    (pk 6 24 0xa586f29f89e7b7cbe65af76b83ab31cf270b98ecb35936f47fa72ce48f36f0664e1a8c077f913d301)
    (br 104
    (pk 7 21 0x9649cb81dc32cf6a66a5553dccb359005ccfb13596492c659a66e26596d4a7b0cffd2e33c9669274accb23923c72ff2e59a966d9e2a89c9c53631671329d6a69d23eb9e98b261b98a9ac961bcc3669269cfe599915c9ad32cb3d63719e5182a9f9664e7abd)
    (pk 9 34 0x1ba49ed632926dee0b197d7dbb4a678e3282ee32f96d9a66fe80ade07a3d274a2266e3b7ba5d66cf1a3c9e624c05cb6b9496ecd9e025987e2623fabdc5761ac64abd67074f2962cbf9ced6293eb9cd60e8e72d59399a62d8996496094bac67935b8d7bcace2dd7165fef714fda4a685b7380b746ed3659cffa9bdca53899e897927f07ba7a2673dbc5bcdface8fc06b29098056c0189a4a68eb92f5159694acab1868bd4d89be874f3c4d644d3d39e4e532a2cc733252f7625fab2b360593465665371bf4d659020fe78a4ec7393337ea7f58d7ace3386c9cc349cd3fc7a0dd31cd292e9cc31b7056fc4d9661998a8f2fec1538392455656f908ab78979aa70d2cb4d2ecf0e52b94f676d56f748f302799678f71935a60eb9f0c02df414be2a2bbf5da52df0f9266f7b814ece57f93f4d67cb1f52ea749ac6fb196d59a5f3fee32c9ac359eb3333f9e40e34c4fc393a3))))))))
    chunk_24)
    (br 183
    chunk_25
    chunk_28)))))
  have chunk_30 : ClosedState (140 - 8) 279 (0x50000900000000000000000000000000000000, 0x8009249208200000000000000000000000000) :=
    (br 99
    chunk_14
    (br 102
    chunk_29
    (br 122
    (pk 9 35 0x934887c092d1b7bc4f678bc154ecd148817ac4cf67da57e23b7934bec55dbdef3ed34461e976274991f9a1f0b3e51c01467b2f1b8063794e4639122da98e377bd9ae1c0fa44337f87f2cb9153de8db549a5f5c33e5817fa237cd3431e605a37d79d4dbe33d4977fc70f3b917ede13717e2231dcba4c3901cd92b4269cbecff6782a691bae56f25a37e102d8ed739018bf00995bb0bfcd6d44f0072c7aaf7ded9bbf97bd9e269fb89a4cfdf50bc976544d35e5371b2c7201cdc5c472e0e40e13ad2614861b8cf2bf3d9aacf70e4bc9421087a4b3c0472a44431e62a4bf7733fd12c9e456bd16f118729f815a0f25d972cba732d7c2fb3bb6b8a9e8de46f609d9fb2a8ddee01425ccd225db6c5cad4d9dc033483c637b950dec6538f23967edac9fe8800a3736167ade7f18e8909e4be2a1a2b04bdd2c461a022b971131bb986e5a925b51605aef904a5d631cff421eecd54fc02f22d2b7b9379ae9383213ba5c637cb5dd6e2af45869e54e2a7abd66f6424ecad1ba5d7a3b3fc7a5b6232e7)
    (br 93
    (br 95
    (pk 0 0 0x0)
    (br 118
    (pk 9 27 0x5ab20b9d7c1ae4fa01af2ae1e97711baf5bb36c562af96d7252344ccb418174e76c220447c465815bd57b22367fde016a9b64265d39d8953e67f4cff128cd1ab8d2b75ae2f45baca58bb2cf204db32c0a5d160b9223b2f8913f7a45071ac2b366de2a66cd27f059e4dbcb3139d95e4a1e3732cd40996d500bfda6430d64a04d95a16add17e2f62e92af65812d1659c1fddc4c9f60b4cd53667eb6290f8bc6b2335eae1f1d9f5c5856908c66be982c6e357285649e7ec3fcd63505810c7fa3b698b5dd9aacb49770c4ecb770b62edd88d48b7406cf3d72d1b3cc3a6f2da37ad02c7c10f2f1770661fbacb65a5e1dcb589ceae0c3e8f12659dd49b6350181c163b07989fef5c0856e16cb1181c2179b817ca32fd56f0e51a7e4fc56378cb021ca36242c03b6c4e237ff22c91242c065c50d1a5249285d9aa9f8aa5cce6d8142236dbd9871ba4887b6639966edd2fdd58352fcda17fd810093db516fbc03ea10cb6d77ebdef5538cafb1b41c4784c4689c5b3f086dd8da37c20168ce5aa10e3617a53089e852f9a3b8f6c48bc6e05969313730c4ff6672cb75ad8289b6c52776b87d9ee37e81e7)
    (pk 9 27 0x19f037d78cb0bc0984d5ee65eef659f69806bdf2660bd0bb595e0c7bece68559f1da981eb182a9da6cd3cf58978ceb7d14eafd9fd004a8062635d3874d71098e7bf718d848c8980a5698edfa6771fd9f6057dd15be2335478a982961afec72cf6251c6ed89fd6792d6f0de2274f89c0782a36a877c38fa6b5f1994ea623d90866b659182c10f2c843d6f2f8a4ea425f7d0219e6cb05a35a10e3bee3aa59fa945be9cadc97b204cde3017c190d780f025f3a91bedbbdb7306bf7026771bf476a703ebf9eae25087830a1486daa4d2eb4f30ee319a26439a66829a8439a94cd3e90b6a933fc76e3cb336de3fd969b18eb591d488dac4a4d6ff716a9b99fc05fbfdad96b798bf49b0ae22ab18ed7ba63ddadfa2da5151d8399a4a629308ea2c8c9b151ac1cfe93b6304e0dd55e31af4c5ace33329d5c12db655ac35fb8396c07af6099cffe74f866956f533ae447b5cb6dade6b4d22a3312bf466846358cfe629f57965a6d977)))
    (br 95
    (pk 1 0 0xf)
    (br 90
    (pk 9 39 0x2265eed79018f3cac5530fce39137d1656a1a95706db63a4fa6b4c07fb0561015fecfa5c66418ed3f6d8d4c6d94ab6f94591a8acb7597d5ea7056fb6b45a7641bab038cb072defa638f85fb545141c062f0a6d969c719666be0f8cc07360081d1e136cc601af1192c5864943509b7f2350976c84be6a9f5eacd8bf75b3d168f1ab090631b35f21a25215a4f00e174eae0ffe80103b6df67b898d516f92353a8a0ad37ea5777380ba62afd13f4566883e72d45adb024b5e80af94a2aed3396ab780ad9fbd61fe2dbc1af59a5b3cb6d6f25a5323c72de5a042aebfd6f97c1ed33cac804d2965be793151414cef9a757b6433cc80e76190270607db314788fb52bac4d2576ad01d6f6781375b4c85b603b6e2a3b310f30a91498c3504b9acfaf783699997a54313b53b4c1e2644c2bc1fc82947814ae52118c43daf975f562dafabb58269fe0f7ee98e5ffb3c835a771aebc4da7338daed01922bc04bd091025941f659f7d81409e3a66ac916af5203ba91bd7a541fcb079954fd5c15abbad9a36b65f416a1f15029323adecbabb3ecd7d9f5ceffcd6cee203e99c65cb657c9f7)
    (br 118
    (pk 9 30 0x32ebb68c163738e58ed1e5b213fc23672ae8494d6cf92dba2b67954b815e842cb027f878946e7fa5c16c22f2119cd83cd5c0a3d7ac23b15b3edb679fe6ba727c15a75e9083ff55e0db1f01794becb89570f50d5ec8b3e7566c1c4fb2e2c4aa45b19f39b20f4999f4e524241b89fe631e4db4354e9552ec20f45a867533b758aa8f73bf463212d2965bb8039baf416c117923a66156da5b1d80f2fb2cf9d696369d5fae76ebb49f3b9feaf9216548096a1a5c6dd6ec66070f8dcf20b499dd27ec1ec86dd1db82c723b29db153b83dfa2d5da10d6d3af174b8431f6c81e16e0d265bc174e32f6d8e8d9b18b99fb679accd1ca51966495085a04dc42cf4980484dc37cb1abbae2fd36fb4e2a648d6ab8778b9093e92199b87694f65e0083eae234a5970e419b50de92cf89b9866eb76948bd634796dcecd99b42db45b08ea5324fb370a95abcb279e5)
    (pk 9 32 0x1ce47054a15b78ebba329697c2a1ef908663ab8a52dc45a2ae26da7572bdd6f31cf207258c6b211eafa615676b76a4d960cea72a36fbf59363a8e25f4689945fb03d08277c80e9d51824347757226540fe5fd11558b8cf82d33a8ec02b2ed2f81facf7358f314fe91c2b964a3b03bb69c46fbb90a8c91c97302a1fd6d35c8c64b538dbb5936935e55c546b797397d254c2194958cdb65b1d43332a4d9665fe852d6beb7b8c1e6e69b1cc13bf51cc57a35a4838e6cd5334de46b23ade5247f6b2fdc533592d1439955b1fe63259ee535e03911797069323d5c3a995bcc48447f718c965f5154333b05c55e9329936fd65f3a7c020b40a9f170fb4cab154a6a1c7608d064acbb17b4c34e4541df33582a65fdd913e5f6db8c66b198b4c56795ebac6325a9c0ed977))))))))
  have chunk_31 : ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x2040850218001000008000000000000000000000000000) :=
    (br 188
    (br 163
    (pk 6 33 0x14a2437e895d0930ce8a8039a8d8ff91194f24daeb894f2db8c3cf4c5faf3bad22ea2e89113afc0899f2dce8ae048a96fc6c85229560bf44e79f43603923d1983c6e96ef72d39a4ec5)
    (br 97
    (pk 9 36 0x10fdcf703089372d92cf95dd54053a3d19be413a89bed58c195db565708544c7493383cbe32b7dab005ab169495f5c7ab4a107b7621a4dce62533b97dbe6e7d35bdd6520cf6c27aa44b992e6add51126b3e8dacf80daedf718adf27aa5a0f58c7a331fac1fbaaa02ef0b4a24f5649d507886b181110fb955317b77160bab6d472c2f917c04457096121fb6a97f72130e9d199cd68c18104ea31e0f9a2476cf889ddfd18b7c863688c93aa4d80c433a2b8ac7ab187f77ad01610bec1a8a418dd8baaa0b297cd8485c1abcfa306d6d7019ec0ecf39936974efb827515d0ef7aa2fcc38270bb7caaad7292101510ef53fea277e3be4e399dcbe8f079acb5ee7aa8b82ea5d13240883d4406e77cac62b7b8f5274e96809ea86c22444b98ac77bd56fe49dcd6e31e83693b0886b1b2edee5a0241ebf)
    (br 164
    (pk 8 39 0x84a5840a6e532dd5525b8d22ec44d30d2aac22591ad173e9ba522b5556f3fdb933c84c721863cb7fb57b5c2464c05b9778b9c502a1e91de57a3f15ae57059ae06f98ef194991e315defb45d6909022aed9b03b4479f986774093bd9b6eb12628d255a4def2b6798a2bb3e5b49abb2ac16f6ec4bed8e1b92df3cc74247acb8449fd8186ab151d757ad0b4245fb9197bd2a8116e9d81bb1eef2e5add2cffd5a7ea955416c2592d9e4625cee9adc1af4ea0333ae82bdc969d5ef0583ca60349da45dcd98e7eeb81e767a628d6755f29022b483df27d2992dfed656b88675526293d0fd52b98e25be2d15f3578160d2ed7e939ccf615c1eb49f49b216ac016accc4b76acfac26fd299ac7245cba0302abe45677c94eb7e41)
    (br 109
    (pk 8 31 0x6280da4dea8f575ee55e4fdab3c9172f8937abbe5d083be89092f563c893bd445f9ec44a0b3c5727112ea98ab90a2d0b1251247bd5356a4449abaa82b6ac6d4e9748bb5fa4e41225be19e3d3b24faf962a10f575c42894b73bf7e048bab13d463c06cd9ec150889927715d2dca5553e96be59e2b629eae101ed599865ab1b5443285455a75c160a374e9ac6aff46aeaa393aa0d9172eaeafdafd276102ab7cef7cb7e416281)
    (br 137
    (pk 7 34 0x16eb90989278cab1057fba2fc645b442b198bf9bd5d9fee576e158dda609d113c7749c7028ecbdcb7649aab1956c5cc7f98843a3bb8c1d5db9562fc650b848bcb224971979c3a925c0788e4dd5f0dc2812422b644d51c96d7bc139482956071b8cd8babbc52e6d20b7c9d53e464d5511e62f5a56f7190b177d4596e5beaaaf)
    (br 130
    (pk 0 0 0x0)
    (br 114
    (pk 8 44 0x57658c95fdcb76b1a45779e5c1972beb477e447799fa419cfd14b7997996309d5d8bff331d6924567ce3358480e5e651aaabb3396d8f678b4cfb2aae2f37d98e2b4255774074c56904abbb93597b632131c5bd3d9eb2aae8f5d1def9b74c72d55515cb8efdfc54def9059f6021fab7cd695bdc1b12cd8ed1b4b9dcb798bcdf2429735b363bb92d99f269bd48ba7db7cbe15edcc3a5d9e0b1d96c65552902236325cb880ee3cfb09a5f14c5a262bc80e84a5d42bf66d45aa1ab2fd24b8cc9a9d6833f72a455758d5da45c55aa2977496cb6a4cc3b3685b56798bbbae27b0629160cd60d80b05beeacb6cdac6abbde324253847a9d6bf179d53db7e4149)
    (br 102
    (pk 6 24 0x67d12c2ab82e483d5505179496836c533ffa373cb3cb4062f059adafe4abc14f1da62b83df252abb15277f3d5)
    (br 90
    (pk 8 32 0x5236fecba4ea4175f174b8e0d91771ad25a4dc52f675449c365d3cc5f2f059ba04dd49c162fc20bf3cf5fa242944d5444a125c0cc27aa2ab83cb58a3bc7a0782ed9e3d2f8b4dc0bd3d45450aeea7d5d2e54cee05e316b1cf2b4abc0aa2af488ab7a8b58576ebaa7cc3bdae87ab80bae817ed69521f5dfa650e5d4b8dca1d4909d557b6ae32fd778a2ee12d80f5c94e2aaa8bb060c1857796905f7f200eab906cfc50796f3ed7e938ed6305be62f66d447a7b4bb7e9fb74c54149b094aaaaf5cbd5)
    (pk 9 38 0x8dfeb8d450db4d5123720b6b886a290b594c7ea8ab7c949d5d9e4a610dada6e946c6bd7ebe17d777d5e890ce3cdae42c2aaa24052e0f2ca88daee2b8893bc0cb455d456e82dbf622f6101abb22e0d8ac6e0957aaa0a527ee7a4ef54b93d1ea86a89e094bac61e67d4115be63d2229721b7aa3d504c7ab276eadeef052f552488adaa364d8860369b7c7ab571e693b5a7e755bab7ebb5f833e56f575cfa0887abbe9758d844f5771ef991158b8696ec1b10d1b36d01aded6524db3cea8ac16d2e33f5dd5e2b98e45cf25f2e80e280cc79170acf5783daec38a935544348ac48ac165b6fb36522515d3caca218ba1ee95147dd36ea4d84ee032fabc5e6b5544beb835dc8f73eef0aeba04b118b73ba07fccbffa15c065f04477a2e6bac98a35e7d9b1781efadd556ae11bc56b714445e791e94d448ba9f7c023ae2b8e55e5f2eadad1ad85aeaec2de569717b5f14b227bab67febe6775780cb6cda90f4ec6255ca28babca45604457057eac065b4c76fa1167aaeaf3caca5f35aee2964b63b55508095a0a425f5c86e573b96d5529022bb2fc79dd55754abae7e583))))))))))
    (br 97
    (br 216
    (pk 9 36 0xbc77b9bd52922e9a55505c1b9237728280dbd57be18ccbadf611beaa9e4a69d2f9dca48335b0c33ae0a6186cdf77c94487aa0ae501b3cbb86df61226c619f44a74a64827022f97ba1089c3440438d7d3ceab5cf7555bb654eb944f7bd8324e0ac76f54833dabd86e515c8b836375564a880c665d6f90b0a386f9dc93d515c2bb5dde218f57dc1dc92f3aa0a3d5470ac0c7aaf633729871128413ac75d860cef183f70447a49e54ebe4c3aaa09ca41e6c1bdcf7554c8c1e16b811214e82df3fa6bd11cac19482eaa86957657011b4b6acf239ec8b836736bf61ad37ffa36be5cee25f0afee073fae811611c8575a408a913203511839d57609caed4b5c60d08cc8bb3c8e0d9de736bf49cf692c3021d5420affd89290ae5c8225f296e8bf7cad33c67fead2af15d72f74ead04510a895ac639bf4081dab)
    (br 175
    (pk 7 32 0x247b996ead2901a744f554f7f28111ef2bbf45e529d2fad2325fb06e54efbc565fb06a243f1c89edf10c6e32d75546676e7bf139fa93555692904eb28ae3330f5da5c2ebdc72a2f78cc9e118342cf3d8a5552d6ac356a28f7bc5f89edf33eb4ea7555db6ab29060a36b94f6c32692e625c3df72faaa42d729a7583f922e93b5f83677b7ec3)
    (br 137
    (pk 6 18 0x277dcfd6b58c5e0a2798e5f1994aaae515844e975a1afdc08aaedc677d71acccfdd33f6d3246ba212f277c08b955515d47871fa7efbdedcf95baee607)
    (br 179
    (pk 7 37 0x18be1471e94fdd9f3b97cd6fd17795bec1af4fdaec5e30eea9183393dfc38c1ce857a2183d7970c1fbd9f6ea893df23763064f7282eb1b5ff548bab57b8c1ea29d15eaa4ba8a11de306c5fdd7a9152e07d555e0bbde5f576f91af94c382751211e8cca4116d424ca58bb7c7ac19dc1ee35115dde9d72b08ccd62f7c97ec122e0db3cf6736bf49)
    (pk 9 33 0x39525550531c1bffa896982c0724be2b1eb944358c2bb60dca63b3cbf85bff275460dcbeeba045270a649ec46d12c5c1661cbe3d048ccf6e53b58cdc7ecbbbc1bf9e77ba2b8f5456392f77b08cd3a0b47c924ae85d6b9d4162fdd97112eab3e21b95ee61d633dfbc3dbd513aaabd5f7292e85d6bfbd138633e522f69b5c7253d9e33238977bff4064715aca53d758b82c44da648ae61cd75547327576b1b77870df32ef09c4ba251723631496f80c738624a24a5d5b0476ef71ccba74663d72b0acae70da882fbd57794b5c6ee1c1b2ea88cf1799e48ef5f58cf60b18e101a8a75123d72efc2e84486dfa4ba2e888ae4701fbcf7a0c44bbc44f0eaa82e4b6af972bdc56c30e328befc267f7ceeb4e1a882b871daaaaf17b5ca55d9def55cc36af54ca692ac6667bbdca0a52449ad84431b836cbb58c8361ebf04f44812289fd6bf15cb51b41b07b4d917bc7345e4be45611324c704e37c30197c8e3d46c66d724bd9697e81122ab4c1ed75760901b06e528fb88993a1)))))
    (br 202
    (pk 8 33 0x35bd55765d3aa52024292dd2fae8ac0ee79176bf21013d5618e38378d8c73dad44b60f31c1617e4ce86f27576175891749d450896a55ac6e30798ec301778633b551ea24938191c66e5035bd5718690529b952fbe9d2091c1e0d8de496544f22b91731cba332921013bd6aae5c94875fd715d2d9e45ad6639f6067c70d253058081db4969df5769d615787a45d5e37576620315dd51572fd855df2b0603d68dcd31acb9fb71cf1837c706d697cc171b82549f247c2aba363d2f8cdafcea9ec82c34996e0eca796cb52da8d83c84ea8642dca52035541d26d5e638af25ab)
    (br 165
    (pk 9 35 0x6e8307be2f346d23a2f61fe9eaad71abc7aa8271818d60eb562d7d87a88a2c19128b841b8b057aa2628d8bdf2e3618cd69ead5c449bec19369737e062250809facf9139f4a638e413bb8cf542b5fbbc5c983dd31cea0f1139f7cb8cd5a89e8890df8beaff30383a0add69a8a49ab1eb3ed73a0f54d5a4b7fbe45dac430196d6167ae404158644531c45dd56bf1981dc644da41dec1e0b9ceebe0f5a4a6623d0a2f3576f98b6cb8c1f2ade1e3b07ba307be8d89ec320909ed24eab7ec22f198be336ae5b8ae18367c29f615c34d105c15d830b7613558c19798348493619f60c0c14be62e34b77552ef992edf1b4ea8df74b2bd6d582f95a12ed83aec0a4322ec3216120a36279edbf491d464b21bfe80a5c22fbec73d8f55dac67546da06895d12dd8301583514f28d8c1fc8c1baa4dbedac60d171f3be71cbbf51b10c05de07ac1815d1989e92c222e8911742c305d44fe886cd5155d2df7e37d12823bdea8892f37f4c578f0d7be1b)
    (pk 8 31 0x1ed85bf3c9170198e333aa423d56fb8326c1d578ccc7018282c8584b6b49171b836d7f24411eaabcbef983dc6b48dd2766c8ba764a24f55c69ddf078283a75416af018dcb227a89e4c7199ec8b90836b444d7635b562b81a7f25f1b56f0581deddab7560edab2fc6af8d2aa451bb7649dec2df9077d872dc1adab05b8c0e41b3587be218dcb4f2af49c5722ed7edf90587944ea2524088dbef7d85edd3a2459a7d15b9c05f20a0b2f9680c8ebaab8ab9b9d57196cf2af4e8aeaed83)))))
  have chunk_32 : ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x850218001000008000000000000000000000000000) :=
    (br 174
    (br 155
    (pk 7 30 0x25afc82370cae36fb585dac6075cd141e1b95907146b478eee69320eb96cfd7f1f4d71b1cc12546f9fc5fb58d6ef0af0d8931c7615996ea4c543637f0d1b5385da8b5f891c23f5ac683517007a286e2d5c9361d78ef6b8ac3569612d217037aa065eab99e87ab8bca9d49cf25d01)
    (br 137
    (pk 9 28 0x4b74b8090abb07437023bb1def95d809bf453efd8b6ff2434023c67ff14e52a3f878c7b9293efdc9b53b580b24b5ef0b676efae64be492dfe796ee558cf60142013d073ee345e212b12df8f1402fa01aa96492ee21aeccc4b73306a10bb555eea71507abbd300bdcae49299dcea98e52aa9379877d9482c5632aa817c8a9f5cc6135a931b886b18bc14f65a909f5113b6ed72d69f8ac9b0d37f141e0b0f94aabfa13c5632232ad3aa84f61a1c73edaf145ca5be2fcccd3981fb97bd0cfc537c9f772bd0d26dc6334e9dd8a0b515e42d3aa8544f61ac5df36a66d77c54e008fbabb69bf4b570e3aa89d09519e04f7fdb87159d8658acf7bc541c73010089ff621f76d41f322f10bd9be354ef9b881c579b16a1de1370e933aa2f3d82df36f81c4256e21b2e2d359c65c53f72e5e45bd303865ccb79ce665b9c3b0e4b9f6d6772b73994c4fcd314544f024b7df33ebb37c2c3b4b749fec9d7)
    (br 133
    (br 179
    (pk 9 28 0x48d21174b732b7c17c56eb8703ed7fd528ab61fd8e0bfcc425e24526cf7282df66e927eecf3aa2f058cad216ccad29bc163487d5db7d3a2fcf7c5396ae17a1af39548ead545cfe9fb55512d9e4d61ebfaaeaf5a47f2e794ae3ef1428d74e157e038aaad14098d9fa54c5524de1a56926c06ed57669f2aae5c86fe89b62cde629aa8c6bd9fee6f8a8d77262bfbaa3133410e010efe7a6394a9dbecf324b7292ad1b6e8a989fc577ece83e0eb945f8598acf42bab9c57eadec269d15dd2ed0d23b76c8a4c090b7d8bcfd18e33eff711d8b5d865080b423dcf33c22e138a1a4749a765b83493c5779f842cfe8f58a9daa9ef55402bffbdfd73766be1fbf55dbe63b33d5db1c851b1c9f55e5d299700fc51f7bcfe78e2fc32b1cff974dc72b6f8ec195a8254e3b1c9758961315b749bfb0fbc5026e4762b3e8f812b6df3ff69e4b72d8cd769313d9e314a7b9fd03ac567da781f575122e045da792c96c62abbf85d5156fb94d8cb550aafedc8ae8e2f288bc6384e0a45e5c3d0751e474de2f35936770cb15fd48b9fb292afd8a0acf42ef)
    (br 165
    (pk 8 21 0x3de15eef9aeb94ee16e177de1f3aa6edd12ddad8edf645ae3ef74376cab49b8098e7548bb5abdee1eb4c64a4c4feba3117eb8d65eae8ee522bbedef178b5f7b49fafe5ceb81ff786977965e53965b821ec60bb522dc76fb6a2fd9e09c64feaed0fe949dcc769bdcf296eb799d722b936fb122d8da6523c40a8575aedf2c6f7bbcb1a2fd3c835d1b91733b8af41d3c86f6310a90dc1c69b5cb723bec3f9ac2bbd3a2ed7b7daf570c537bed89049fd2ddca1b34f072cf0d74beeca3d14f5eae9df22829bb32df2b)
    (pk 8 32 0x4deab1ca9d69e8d94ac6030586bf7a4708430ef093d9f6451b1ad2dd1b7dad3f20597e7eb14ea3cfe3129173cab018f9c2f72b6e868dc16a458f085396bccf713fde55c0627ad8047d745e06e8f6be51e82ceeb915d69576045eeea9728e7b9112d95c8baae0f326cc7955dae8d73a7700bf9cb6330a9af059e546d9e3d55cfab4abb5d186e53a0bfa4b7af3239f2ff552aa3fabb2aa4f7e80def7155d1b053158d746e64f763825be7cb7ef0bf27f2abcd228c986c68d87c377c0fd3d09f7a91028da744fd70ab6ba45279f4c71b8a6aa01fbdbe45d630d578be5cef077298d8bf6214a4dde63917cf1880363b5fb9f23e2e848075edf0139fae018514cea1)))
    (br 138
    (br 115
    (pk 4 11 0x6b51417194c76e8c9360adf3bcc357)
    (br 163
    (pk 7 22 0x22d63ed6cca35dac3637314c3fae614e295984cd75bf99bac3be2d2e7263f64f6d1ae5b6105fd9fce64d8e3a7eb90b8ef7e9cc1b72953f5ca37398d5780babdcd720926cfe2a4473c336317e3bf146390cc53d291af94b1efc9c8dc9edbf62b314d7aecf24e1316d2b5a63d4fc77b98a869fdca7690c160b9af6357f181e7785)
    (pk 9 32 0x3e0480c1e023d3c3aaeb42baaa3f5c77a7e1d35f3c7213f27eb9ed0446cabfd726c122f329b193f15bf83eb1c44044d7e349cfefd3e9af45b91c73ed893da36b9089d36018f8d7aeef0ac7e3ad4d705593db51cad46c2afd6a8ad55d825f33eb581328bd8bcf7cd71b8a3b4b98e2add00c38777b7d69ed9ef984816fda2212aa9959e44f7267f142d26f82273cfad3d8fb5aab9f7e619f6b5ab988ad40901cb9720ca0889e195ddde23972eefd3e9fd11a2bdc1f23a527d83fbe8da4e279ed9b39b3f74778ef23ab49cc61ff52713c0ecf6eb3672058fba29fdba12343bd728ed72d5c644e072ae51f6396e934e78064f0458e9f5a623da4fe62e539865fd0d41923a6482471c7983deeb48dc5673194d7d7e2d4a9c7724172d782ddf7eb5abc727f5c863f6ef554437b8a98eb18f5ca3715c98d7f2406af6296b3c34c76e8dc726d4aac62bc2512085)))
    (pk 9 39 0xc21cca75e5cb58d7692bd69091ac2e2dc783d5d8dfe7713c7399ac8b8ca67576c49b6fb890e7a87594123fadae8d63fb8bbcc654ffde733c75955d83c7346dbfda74d786da72456b185dcf6bf1d82cab69b362fd631b90becf62b0a1fd75afc8b83c6b105f4a5552115b3e53737786b3e99f699271a1c16af29b7cb2d7eaa9ec43ab925be35bbd55074fe0b5c965a7270b6a482df1a1aff9d4b8def769565d576733d8ec5642b183cef190325c5d73d71ccdf6bf498868f49ce682a724e06ab98e3211762314197296bac62b7542139b5979afc8204c30fb86dd6b80d5c349c3aaf9e3f9bb8bb47f55b8db53bc655c80e9d507e3945af213b4b0bf86fbb0526c6b4459a377bd44ead5c03e306eff2451abbbcabbd892ffdaba019dee21e73d7635c9c031778c8f52f79ed241242e61febcbc77a99f6aecbbbf8a1cdafcd6376bbb4a60f17b8f15273d1afc76eb64bb9909bf8a6b38da682530583c932758c0621cea24017449ad5d848b98110897f0d9727fc0ec8aca376ffcf3c39a25696ec088d7e8945c739759444ef8cae2c890c6d11044b1e7715325a62bbf4ee9d6b80c356349c662b7c808f4a91dee5ae5)))))
    (br 181
    (br 62
    (br 159
    (pk 6 25 0x3a5d21df25c7d9161011b86e4f37f0c44eb8890b19a9d3a5ae57b8bc148eab8c3863955deaa5babb)
    (br 124
    (pk 7 20 0x52d3449cd556b9083e7655289112fe1f0b73997f1444b9becc70fa222fe4c142dd8a9b7bb762ba5b96b948e1baaab498e5f3f83d8bb7c161f17e7bcbf8a3ab4389e0a0492dfec0216754c5f76eca7aa8ea82eae5f26f9429c5619760ca762aaa071567dc4ab3d87ce6f76bb0dbf499d)
    (br 164
    (pk 7 28 0x2d030f22e2b5545e8e36d639e40f2b81f5e4dabb0113af29cb2dcfd51c518b2ddaea61b8d68e7557d83032c1ad2ad55610752e426da4d9e5fa96e5ffb49dafd3a731997a2d2044c927ce6696af80ee61ce2408aabb2bbd725fe622790e0325b81d2f8ad59ea8f546b93b5f0c49bd59230dea8ad72f99e4eaa4e42c5015798fbf)
    (pk 9 36 0x52896fa4e5c6edda88bf158629976a255eb917edd94c9c161fb252e527755572641ef544f3db996c088ae1138a7aada83bafc025eab8d553546e7957936c26fd15d26279edcd1c7aa44818d7e897553a330893285ca62b06396bb02359ae6ed5ac6ab87aa8f0198e373aa0a02d6049c6035c8ada6e0d69022aed4715269d578bca5f6aa95da3b06522d7022d58d5ad8d595c7aa6adcc358066ec18bca5557db7cc3b6ab49ccf548794576d599867d83c518342937d96c57178ccab5e9ea80a2e169df39bd5555cac75f3079e48b8aeaf01198dd84cea82abb926febf5a306423b493d50ca27083b9edae6b4e82bd51eaad22ee373018aed7eab9e55e3363af9913861b81b8572bfaaed3c8cdac56fb1799aa2459129c553b891ce67b2ac5e75460f7c012d4b9e43ee2e33fe2b56aaa4d25872dc0b7c6f67e2acadab3647a37c9237f56e639ba99f9d1cd6dfc726cc845f09d5cec502247955271eaebf1851285ca2242781b362264ae55e02d76bf6191cbee54e986f54dc448740e2fd5753b357bbf))))
    (br 90
    (pk 8 36 0xc51f556b5a4ed7ee315c2eca66e795a5f6df0572bb6b098ad84844f3cb060d6bd5fc560b3ee2e73cfd91c7a535bdbeb48aee396e8d8042d26045f4cb2e76bf6b23a7e7915bef14b6a4d2e3d6f8ae4296eea9ec66410094a24b60bf5d83d125b922f3d525c5b8ad598a922b153c98e2b9176bf4b72d98a89c3249ab4eb0eaa00d125b5398edf4e8ae471e94b9586d7eab9eaefc28744abd5db7dc455af87c43c54e8096c14b457238b9029495cb58eb8cf38a9d358aa9cbe5913cb6c18a1d8323d5c44ae526e2c889e1f4ea9cf22b9082c14b5572fa08b4bf2dc225d50596dbf052d1b91d57c35d)
    (br 114
    (pk 8 33 0xb4b578a3b1ab425580b56dd70e558ec846e2fd3a397d8f972154e45c6ad7d26375ae5ab4b156f487576d5a9d3a45c57ee0b6bf55d855572975be0259fc505ade57653c2e346d4e29ade6b5a1684ade0b42df0655bae6b85cc59d1d59f522fa39aef2108764c53abb05cf2be14d7aa8a751f72d297d9f7ca470745a7b8ba15cbf63df9f2fbab576bd0917e22050ba9c97c2b4949b86401215f3c848aca5c655b1746d2e4750eb607d6b14a6b4a9c434b9ef875cf735d1e4c2df29482a553a83ab4d54fb6b9f755279abb960c35653738d5812d9cee46af123571b1ab3235679b7c16374eb5faaeaab0999d5496fd8641)
    (br 159
    (pk 6 25 0x24fc388649e892703059beeaa24eedf44b22f982cee9d0f8872e00d129d7ccb681113afc2fa270d9e06b7ec6d131e797fe3769b2221889770fe28ae33239ecb5caf71782819c386f5557)
    (br 97
    (pk 8 30 0xc2d7194ba741ebd60d5518352307a67705ad2449ea8cc928e2fc8401142d6d5803dab67c6df74260d1ec207492b85a9d92aa8da3d65db945fb0a5dc3b6a7ea5c8970e36b7d850b9a886b6add50164dad2f557ad36b9e52aa5c84c7579125a0470c7abafc07a25171fae6cbb59476d70f564995ea754408a9dc381c570117ed7e22e89df8a3ef271ca4760c0902a44ea94804bf6faaa9d70ea2420767a5dae7361a489d92895d)
    (br 164
    (pk 7 31 0x478e52aeb5acea3ded3aa6399f5c8d6ea7dc5317ecfdb4af4c545c6d14d119ab60891e011471eb7415113ebb46506f5eb5a980b21adedd81d23c98780ffde9578ba64a7af40e592ad5e5b6e8b508badae296fa7b9074c5e97cc16032bf94c72b9fa7edc94ebb60ce692dfb0c61c3578b7ec650555dafd8af54a76bb56356669d)
    (pk 9 38 0xc52ae7494b5ac6cfa880bde0b1e559ef15be0bb883dc6af3cb4c9b3f4f4df9d215d22e891125e22486d7e5a9391dca5bcab848bab5851b6e99f0c96914b5bab4fcf5c60bae972fa9d3b83a0440e35b1c375301eae67de48b88f3d5f0b4aefbc08d12d37a23ee41efb756772981d7b5de283d2b97abfd20b16978575b00dbb7eabb613291ea4c570ea9d47ad6fd15ca527729d17b0b7417ae3b6e6aa11dadca5d3aa29a2e7d16adef9caaeebd8335dbe27bd52bb016ac37e48ec3e7b1e6e91794aaad762a746517c2b8dea9e55eaec660587c1ecfb0b6a3d71a8886891eaa2e6b828ed1b179d55bcf2e372956332b0f5715686fcebf4b60392755ca471596b0d742944a115c7abafc04425ad5b98891fa226d2ba0757a75baa2e32991c3ec5c560f019dc088af8a49da82c44e110c44c9c39a4e8915cee474ea916f80cffa36845357729258af547abafd7bbf)))))))
    chunk_31))
  have chunk_33 : ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x840218001000000000000000000000000000000000) :=
    (br 160
    (br 159
    (pk 5 21 0x225fdda8d97c0fdc62258aee0d8112e8ae96e477b8ddbeabbaa2f052d)
    (br 119
    (pk 5 22 0x125cddd1209c574b719808863d3aab1b369390a88ddee477296b1557)
    (br 163
    (pk 2 2 0x16944c9)
    (br 179
    (br 161
    (pk 0 0 0x0)
    (br 175
    (pk 0 0 0x0)
    (br 185
    (pk 0 0 0x0)
    (br 117
    (pk 0 0 0x0)
    (br 109
    (pk 0 0 0x0)
    (br 213
    (pk 0 0 0x0)
    (br 133
    (br 114
    (pk 9 26 0x26f6f8e30b92eb99b4bfd9edc12914d5c2ab8b53df692508bdcaabf65d4708367c9e4df9b3b4b68b9f6b495748816fc6088fe5b0f6221f9894c799aa472adc387c2dd634ba475be721893cc3d3c47aec163fa2e7503a9dc4d50929e1d0fb3655a5d5702fdf8918f5602b3e7f5a6aa7ea529908a388bfbce3df3139b2fc7e97eb92987614e35c8e7ec0bef33fd595d90c04a5b198edfe5034fbfdc07b3e0b5a69cee45c45d6dd5d94c20b1154bf53baba203a375957384a67187c16b2bab17ef796d1751712ad7cf795d928bf3c98ecd87def096f9eff72abaea25f1a16c73727920c4716c6f561cb10737326195650fb542ddc8ef7e82641acb69e0d5f0bf45c197a7e138cb6aeca6a1cc4b96aa131da375d08e3cfb12b7b5d2e20cd345c25d3cf2775948f070248303aca1d02588ffc47f0b5fbb4ff9972071a3fd13886af8fb7f29b8a3617ec42836d22cbf322e455c27cdc416bb3e757c5)
    (pk 9 27 0x5381e07a8a0af717991c65778964dbffa1955dbb83d5bcee1f4b98b4deeef0e5cd87d5521fd6ecef3f58b16bb01f0977c8e95d8d51b92de754341b5daf8172fad87777a4d1ecd539567fcbe621f7ba2e3bbdd5dd79c4c58a50eef3f51cb90737c3a57bb97cb93d7f14de4160c5ca45d9b46d6c7a77090f82d08b5c5a9787277bab66c3ef757a117ec53a88ec57bfeb095c7780b95c8bb361bd3c087756590789e3bd6daec29bda6aa95da99560b57f18a65f2ad6f058be1ef7ab9fa5c83c7a755bee37cd5e2aa7aeed253a0c6d74f7f7bbde66f7626d2b141a5fa4d92adf9f2d21620d09723cf8c2fdbb0bf3d7190b152e74fb96225dd762aa4b9f4b95095fd5d98b178820ed27ae309c7f0bfb971336e32f36ed64c4ac6c7413a22e31a71ad866dcfeade71abb2d9ee9805c57f04ee24d96cef76804cafc6e0e89da28e2bf5c7720b31dc18ca4d8ab8b7deeea239fab7bfa22e32bb0591cf2e3ed0f3de71c52153ad20f5764dd788f575d))
    (pk 0 0 0x0))))))))
    (pk 9 36 0x6162a363060ab186a4dcbfa025263078a755ef728f50869b061e75460d0abb051831b6301ec191c775fee307c62bb60dfc31583aec14ea81fa4ed7eee3f4f7e2aca45d572104b06614ab19368f29a9163a7569b94eabde5c662b3d809cd240f0bf148477736ed26023d01868867555761316bd1201a481fad8041ce4c65422aa703829738a52204770feffe9beea01af3c81110fb8430226657abb215f10fc56c639f181a944552549b1758c6ef707e7ba103c1d1169abb5b10bf94efdb4b56015830bd0bbcae051fa3e7760d690a6c1c7abb0a306841fc275c5109db3e3064f3df363063b8d8071d8dc5fbab19f36f7e10758ea5c8794c5f986f4e4b825ce1a27bdf896f5b3dc36ae1dc9b5c663d39b5f9d5178acf602932dc3e6698d3b3104ec4a886e0f5a736596281a8f22abe60ee10910c4db37ee06a47413a8be4b20eb12c5c221ba806fecf815847c3fd7982baa5760b2e6ff160dae2bd834230643572d9cc567b01495d)))))
    (br 111
    (br 171
    (pk 6 32 0x1dc9ddf73448cc049456d75558639baaa44fe3151234760a3982bbc39a2548da44e2f7f54f6a2f7b35b50380ca5123b298ae0a02b9555aec35b239ff7c9651b7296a5bbdd5749)
    (br 124
    (pk 6 27 0x26d138604f31b4f52894111215631122ec4484ecd1131e793983bcab0a8976a6cead30891fdb5e361b5ceaaf04e06528f39baa1f10f14574b70638a024aaa9ffdf94ce91deee52d49)
    (pk 9 35 0xd5817dab3e816bcd29d066d5a89653f15e682dfbee3d5c31eaefc257aac585571abc557857bd5aba09123fabbad5929d56254d84c6d05179e4a5cb5f34b3466490b2bc8614cea4d99c1eb90d10dab1b5894871bbb8d5bebe401af3efb83d5df155c91730eb4f24d83c0aaf9198edee376235deae14e8afc2823d561df8168906229f105156131b5c75ef54b67d1bef54dcf95f1ddb7059d41e619d26c573c8cf0c3157a24bec30112e89411dc828d9d43c8e2b94d21c3eb910cb5eef94d38ae61058ba24abbd5238aefd7bc78755127aadf2d9ab7f0c397ceac7273ad97c258b9f5ea80ebd5cf8c7341e334eef55cc8b9483ea24283c8ef90fa4bdcb714c50e56a8b7cb2226c62d618da75737c8ec44e2f378477aa44bf8fe448bcb504448131417dbb3a9cf9d44567bdabdf3c5bc36257261c82931b8bf6b9294ac6aaa3c077e3e91357778dd0ec0a7ec1198dc5f1bae5ced7cd33a8866af8133b3ed72d2d717079ce624085ac65c90ca2f6058d19e2f96d458e627170796a05ae9df703c66db816b907a51bf2548b6fe16efb3e6dc430d079fc95d519f945ff925c5602df2f9beb4cf8ad5aae62c2df9058677cb7)))
    chunk_32))
  have chunk_34 : ClosedState (140 - 8) 279 (0x40002980000008000000000000000000000000, 0x40238001000400200000000000000000000000000) :=
    (br 114
    (br 160
    (br 158
    (pk 7 20 0xf8e16ad436e4489110b6f92972ab1d4888bcd45a784b63aad5df52546cbe9bdbeb331c76279379f1f0b8cb7433de4446ebd5105e109c4a7ae2838b9c5e2922e7d58bbdbbde6382dfa4a0aaf313fec5a44717dc039dbd572a2f72adc42ddf79b)
    (pk 9 30 0x55f853eb3177df646d092e6e629084e62e24c5f991bf7c929956c5be63a8ab791d6963a7f4d3da6a45ef4a02649c86e5f27a8887361a0b317dc1b96a490adf24859435f97028d517bd9834b3f789fea2aa5c94df7660705813a5211cbdecdbff0fcba8bd5ef2616ac50fbad26092566c351b93ae16a0b8a4335c95ec69937bb94d450d47bdd8a15f30fe112ec04fe8a66fbe7fa8e62bab6cf593eb53808d1122d17b1114471d94f3da7fd65d28d3b6daa5b011d7df5bdd1cf7534def99741677e275af98a14f9aaa71926ddee39b30477c729e3b8f4de4a915d29f90acd4469ea4f3365ca8bdc115bc88a970f97cea07298ebe9e5f8f09f9a62cff081b38c88fcc6d57e3bdc173dd1c1124a992684f9e1222ea06ffd01d6c954588748fbd54cab05929b7444973ac28dc423ecd817dee5663dba790e12cc3482bdd8ac4b09efb462dc90929b74fd45891af98c31b4441661f86b15be3e0fb1f5c0449497c24f3d41494b65598ee1dbe4450b5dc4a737d0ca155c62dfa8b8e9552bf13d4ea1829e394316e5ce12860a94a1ae9bf665caf82c0ab3706a1a3f28cde510d66c840aadb719d45c723a9bfad))
    (br 90
    (pk 9 39 0x168831f03b6d8b9fbc434a3d683f2e5ca136245a84df023bfe494b6e28ef37ca6f7b22e25b5382c76ba76e1099eff9c5059872fa8e79273662f0e3751ec8b125b8aa452f79916cde1694a87c57396c16a71a2dea2a3dc6873fe212d6860b2dfa8522b5d78b84524f11fb8df2430eabfca2112c97b4992e311444f72889e39dda62ef1c514c2e315dec25b5bea7520b7297e862e399c28e7c551293c74998e7abaa8adf0517fe41650fca7fdac3eb9dfafb706cf0d00d0ef90695a8bd443644a41f77c517c20cdc953f5bcab7c908a1a7fdb5513be2a4d08b7083673e98b93179dacbfca519725c856e5503e2937175f4c76f82df20d96e8713cf69305aa81115ea9bd3f5b02a48d5d3beaa33d6c862df18658bd3d4302fbcebdf1dff2492d2782cc56b02af81769326f9521ad1fd3d8b84f6e5b3239ab)
    (br 174
    (pk 8 26 0x2483e73a8d0d7714a185df2279cec54ea66286d1105f5686a6dd13e4906a2ef1af43083920777b899d6ca1e9803a9dca9c7fcfaf57cdbe53620bfe8a1e2bf5f374943eb97311107be0bda424bbd1b679089e3e1a5582c1715b0886ee21612d1bb24b714eed325d9efa21ad633e4be677b0a8886f72dc993f1de3edf7b07fee58ad2197cb15ad4352249b87c629bb74b6b089ec434c8a6f2d529304f7794b0ade616edd62afd82c5baa888b1f71f59ff214a25278ef9bde2ed15be0dba4b4a2b15baa65b64525f7ca23d4d4e5b05af41b69892a63b2969a23c40e6b3bce9ab065b935652e52acfa9d4998ef947)
    (br 181
    (pk 9 31 0x5ad723b8cee55886c5d1b291589e937d85ab6b336e09dd58432b30dd694b0a918f7a8e3a5cd7aa8173a22afe9ab0d589f840aaafaf283eaaef9d3dee023c6559e3af4eed37eb58ea420452fce3ee74eb3aae97d2ab9e491e1b8697510dfab4bed7aaa8bfd635ef948be372ad915e9b69adf614498f4ba36aa87c93fadf10dca42a2f534c29496ae809b91b53f05d5517fdc3ef996d75973f673ef9dc11143e72b08e65756db4aa42f55ea74644351d7613578a50d1e6ecdbcf1f4dc7fee5c6935d0bb8a7dfd176222e85ceba271b6d2cdca6adaca1ce9db46ef982a75264750cff82e3696d2daaafb718221bcfe8a5bcea422372da93b9238ac5baec26ac4f74f35f4cf57b1abfd3bad21bb5c1c5b7da489ec2975a4f66add5a55768db9a1b966b77aa295503af4169fef924d5ed96617e9)
    (br 202
    (pk 6 25 0x84b4835222782908bccab0fad1bb36a209c5635d6c902fc92ea477b5ca5aee4755bc88add022245c46e536d7dcf609f66d76e39edef84eb47356029d)
    (br 188
    (pk 9 33 0x15c729b8dfa0ba8ab79f2c538e5be871740ee3d601f98438a5bbe6f9f38aa2d624efeeaaa02cbb8ccea209dba6b03a6f7cbdd89579bff66c7632f5555de7594e531db837a9debe49a1d5536d8943177ad9b1dd14f786cc50de53cb7488c47502f43014d3d5e6ffdb57c96dc516fd443197b90eb8ea02f2413a9a223ab59affa3bd6cba0af95a82e9adb724c45df7c5e70e4fb8da90ebef840cebbed48b7456355ec7255ad33bde27b6a6b06f273cb686d33d0fb8c21d0af88da1522e8135fd477fc8ac1334f6e95661d2bf7feaab6a49977abb696d10cdd2d75c6492a59e1b98a1034ad4afdffb6a5b59e4221bd6910fa85acb4f21295d322040a7565693f21de325f1bb17a96ade6d7115688e380fd9baa1b5fde0b74fac75ad7782773a88eff72496a8ae9faa477a8f192fbb438b409cdd44376ebd465a6cf2dae1e8602426b38a875d44501cd628ae7eb419dceb5d515eba4be6706c2ddd76d6b96aeb517bdd437d395714c5315748aa0a27be70dc9ab)
    (pk 7 26 0x62e531fb3af953796d663b67ad191a45b713c77cb9872f98b5e662a1315ac0b9b31484170847e6e195d021bada1c743f596c6ae6f5c7bf5cb513d2e7d0223b1596d2ad1c2d4a65b42dd8bbf5ba84464be026e62ae956e5a18ffc2aaa2796d6bb095e6ef01f90e94750f5cb6bd9ab)))))))
    (br 119
    (pk 9 36 0xb93f94c29bed0c1702f3a0e62ae943af4aa1af267496b63d6bcea8d9a83fad29a75241ca7b151e5cf19f4dba395e9d36a075be51e86526cc9b274426eb0f9b726e491c6a4beb88fea47f28652cef24d795f7a7582219b35cb894f719c5f4a95f3f275d6c42a4b0105cffb34fe6283b58a29af14a497955433d407add3c7d8f498a9d66a3b14d1d9be70759d50ca8dae9e4acd338b5747a1b7a4138c6e5c65322aa3c47f4f13cf6fe3dd787c6a043e106a37253136ad52e753fbdb9b7196282d4e716282dd51da74144aa41c7abd29e67258ac07c202b318c935a7eee41813984eb5a077117bf58b51cc2833ab13d41dce3735291e9755e611bbeb0b529437582753929a8addc77fb7b949746b937567fd89d40e33ecdebcf725ca6c6b75991adcee9530b4d58435c5016b8a6b36705cdb9efe91b97492b373bd4433aaf705cc5d4a4d71ff24a9b9c162f35291bd0c947a4dc78c676d2175894dee0f7c80d4e9d598111e80b95c4d67f59)
    (br 120
    (br 100
    (pk 6 18 0x72a4ba7988c8dae27fcb5f601ad9d6969d3aed24eef93bda0dab4be9fa22e2c559b9cd4b95315)
    (br 101
    (pk 6 21 0x1e0a2da6226da38ea7355301617d8d4122b3d92accc3b7404343ec3fa21dc8c5acb34b3d794b3017dbb48082bb9fb3a5f)
    (pk 9 27 0xb5adb675286ea90635e3f05cc744314e4fac5e515dce73ad438fe31456b0d7acff9d68eeacea0b8a2a53aaaa93e75c8cb11d66a611a954c48e4a0b9d5d5906a710c977ee20cd71a9eec53febe91d6b3555eefb5a0b8d4057237250d39e86547b88aae7c56b6b86e3e47af8da7bb11addee249759529dce6a3bc6a922ab60bc3c71c35a2bb86e02d7555be933db36471d9d5194b03cee3bcee8f2591c658ae4ff96d29c6773a86a8ee70d4ee754def76e91cfaef28a6e3ba59f372b492d0c773ddacf6a3841c37ed2e323a4c1cb4b5be674c51ad69ff617caaaf72d8d497944762acc499a90b0a9c836298b1e6bd0d8fcc5bab4758d5d241ad13c5724eb7bb3d2634b4bdceb0f6e90c0296169889aa53dc2816fd6ed196ec21b150c1525bb7237c935cd0edd5af70523b59d65591e74f75cf2e2b9c04f64a2f555ca92533a8b46a8e55becff9bbb9050f896eedf11e061ac5d748e973baa1a74dc5a499924c833fe07f525b7dce428f16e29721423b1414d649665b4312d56079f528f5057b8ad14ea249d7ec6526f52d5698a6ec96d87b1286b78281e8eeeeffd)))
    (br 110
    (br 154
    (pk 9 27 0xeb0da5a0e0a1f6e83e5d50f8fc5c72871e61dfc70283e8a6ab25350dba07ae543214a0455a1d7ed08c93bce3c426d24beca814a2c9e73ec9284b566c48a8aaabe6dd7af4f03c0c351b40a854312878867da925f7406ba3a93f5a52aa8f99e2b1550c3e3710d557a968492d8867d2295ae4b6e8d43e7b53c2e64a69effc96a44437cca7bab13deadf3fe0915b1554639e09e5904a3ca792d8b7555a1ed43a9afb8077b87c2aa7ad2aac5d3c968f3213c522907a4c08af50e6556bb15559e7f973e7fc72b763a31368158729e4b9912e5326f57b12e5edf3f92c56fe394f2d4676a07f5c2467eededdd3fdc338fecc52310f8c8ca6b7bb6d692c6a097390661d1e7a286679ad88dc155e641956dc76d48aac4959af2e0910c6439f52d0785d5a53cc41f2b18a91921eacb920c969bc8eb3579a457fec489568176a3fefe43240af5212d35143a0ce701d6dca3dbe4262b79eb4892c95b8e3574f5a830e21be6dd16d525649091f03a3c658921f7c5)
    (br 124
    (pk 9 30 0x6a6152a18adde6fb07b7406df2502ed896fb3c6e21928f4a6e2145610c3ec4dd75c518e8ad26831ea5c4f0f7098528da1066ac441be655bb4566a82bab67d98258ed546295beb24afc43f53e47403cd8ffba7bdbf430d1506a95a0f86de702322912dc575684426f615be280c6adb53b892c548f424a1db9c7154535566597feeac6a5a2ae76225313d2e4244a641ab300e28d71df71a78aa2886393d4ad9ecd8ed488ca5d913a9ed664b8d612c8fe844fda8b25af78a80929ec85b59d056cf1562fb62707a874de021e39beb58ac41fcf63a0f42f78855564537929edf313cd4cfed055cec40d22824931ff2acf04a1bd8d15ef62ce83e931525d8a6b3a8dd43624bee89e157b67b3621362ae40ed40fcb8ac6e534def79ecb53a4180ddb662765d720f3aa9d9e5ab3738d08ab26fe4b920d46b6fba7a5c274f16d5f67ad993f091b53ae716e297204c52d1a20d2cd3617bdce55251e75b7cc5f77530a9e5)
    (br 184
    (pk 8 33 0x5c8470b86ad6864bbb13c5a06a1d25551943fae8f444d59d4fb45210e3ba2288628a42537067fcea9297ed9303d72fe61490d6280cffca5205c4aee52e5222a4dda7f3e8cef8fedfc26558aadcbdc2b740da29451f28bee76a4c991eb57eb45417e2a53567ba924f94e5558b4fa625a83d727544774c572a227d195ea2a1f6e8ffef886770a111445e515514f6fed61afee1fa292bb4da995ca7f0975fed552ac15baa19ff04ce229633a11f89ab50d8fcdf329acfa5314fa76d8f42e52ecd76a714467e3560b2625e52e5115ba9d01c6a9304cf515a7e9d6d46a27a4c64f61ac20f4b10a75ba23f2a49672ee72525cd4a9246a4b1962bd43e2135a0f1116e488ba9bb62f566ac0bce213dd76b1af)
    (br 164
    (pk 7 21 0x3496368aa4b505194b988a52dedb41bd66b971cc21a1e6bb59d61b4395fba2597294f42552b69260fb335cc5d6498ded00c4440d1c7a0ab30d352ccb56125a1807ca1a94b74fb1a34ca6bdba4320d1e6bc5)
    (pk 9 28 0x172af6bb3cf62186b266b2d5ba322b7a8bc974e8866b6eaaaf567b14561f6fe1010c39aa487cd6c56e851af2e7f1a8c64def0f96add7a8adca218f464058417ec8401eb972ef4335635b15499b0ca29e9353b762b6926cffd623e5c47c56db8a9cc57f26cfa9a6e449948bee7b5ba5ca529dc40e773e9367f256dff1cd5972eb3d35c54b33a23853d57d692c75f3422888f53f6db768635ee41e8c236cfcd53bd6107d68e55c9b745e021a35694b91a994d7db083d74275839d6dd0d1b5b66add5e29bad3921e2d5d67f0d106c26a610a2b35611f8b141c07fe3b6c7a8f0b83514c7d29af8a9d6ee3f028bd9b2c8ec5627b3c04a58b80dbb498152a1102bac07a55502e1154eb7543e524c75f13524c5794e509c3562b754f4fcb91f0d45528a484676c32347ac7f5e7a886239aa59971ca4f59a84f1c818eb7799ac45ca03ef8daed6ecb94a6f9ae07a559490ba74a5ba06f492129f5e3249eac350e64a866129fae75290228860b953ae3d8a6ad883eb481fb4b103acc540b244aab49b755e52e53fb5ad)))))
    (pk 8 25 0x5329eb320d26e9ec7e0b3dd8929366b3dc43b93d8c57552516bc49d15a4449b14c9b6daaa8d409b6a0b3d24ca1a99b67bd20d56bdca47ab21ea3e7428755628f5d20b1b86910c695e94f5f9388873a515c77c6b754c59262a4cb9f73aaf521490d2c7e2182cbe3e612d38a3235e3f2f9c7e58e9275e1cb0f2a931524846d4fcb20631343a8661af49317890a1135d31727dc5779a66fa3dc18c90a4b8daca4067d7119d1174b89f5435f34db637af73989cf2e5b3bca654967f)))))
  have chunk_35 : ClosedState (140 - 8) 279 (0x40000980000008000000000000000000000000, 0x40238001000000200000000000000000000000000) :=
    (br 133
    (br 118
    (br 114
    (br 158
    (pk 8 30 0xddba2daa977146a3b1ef03b546dbe6ea52d9b59bc37cd877f2010b23c68436fb75c7ce18ab424e45bcf00fb9ba0324e35f57b680876eb12915b51cb3df6cd8edef49af3012fb1abdc16cf5a9384d660abc502f97b8e51b6f86b3cc5a2b36b316fde5a6ec9059584eae95a9063c7d3c087251b4f98f06cfebd517fe53843b13bef6167b755546dfffa99eb403436facc6af71ca4ad4370df0acd3f3146dba30b3811aab7df2cf159294b9df6921a4f)
    (br 161
    (pk 8 27 0x33c1b05c8edb037d6c5c46271cbad3592e32bb81b9d12bf9f2be35e451b4a4ba0b50d1becc2ddd7cc34175bdd67f4e97c04f19f5dab9a19430d9f7c4baf9374122ed0c6e626386bad55e7008dd437cb9c1b47109a507c34b09b6aaab171b92869d66535bdeb32f96ad3fdf1441cb808ec176132150c1bcee6396a8daf43beb3135f3ba441ad06d665f49a76551686946ca5ce425d6259e6e90bbcb566db531425ee7b13d261a04fbce73beac5f10688b5ceee33f8df14138dafb35928f8fc53a7b59e987ff886db9756329874aa7d50e2e38857c4ac4b93920d6602d35b)
    (pk 8 34 0x38b87254798a8acd8690a4cb6973d8cb5cd602629d3cdd85ba1a8f75e28fbde278693d9ff499f76663b7c16351fd6cd62da87ae312fb1789430b98a946ebfee32d86cdd62b5cd6a45a8fe27a0dd6e25f3da4ca4b60568d6ce2975a37a9105c433d82d430d6d412f561555ae6b6d83fc6a2c5cf057d61a6749b363b13dae8f01e70acb6024092e9aaaa298bb69aac263b05b363ad8a8f359f4cdf384a1025ec6b1a50c6568c56a2dc98338a1b143ebc2313ad7dce8e69d9fb8eb13f5cfa4a3fece34cfab788856c23b15f329fc6889ad6f05c83712fa8650d662198a8e954172f9adc51be438be5b78e4a089d7cf1b1c6fb257594ad3d88ee3a6022b73a62a5daea2cf35b6c2878a278fbedc6ed6ddc9c1bec111b57a5b7133a745366e777)))
    (br 110
    (br 158
    (pk 6 19 0x18a27b122b75615b7f756b6a5ce10d2bdf6ba2dcf598b5bb2432810f562adebaa98aa04cdcf525699f64f0d3080aeabdffacd264c197097243f73acfb10f74b292b3012ac4f49a9)
    (pk 9 25 0xdd008561ee2b56f25857eea7a8b8a557d46ad72861242c2278b6ccc52f0feb56a926e85673cbc92d4770925ecd85ea32492788613d69ae922b554858a036f948efce218c8ddee5e50cd6219360b8dd551a81176975ee29fbab27fc521693c56355546a9794bdc6409c577bb429e1ec530e35422e7196fc77cd4329445dc26d2c125a0de0b94f9f8ffefd15880bb1286a7943b79f6adca1994cd82663a34af7b8dc94ab2161528e01362b1194f4d30d493dcf62780b096acd8f742606496262b365e66f1f8563492bb4501be48ad8464f6eda5aacede36f4f74f73dda863ee4725d69fcee624fe6a5d5fef925481ef7d718acd848626c6369ec74653da4510dbadaacca7f8e3fe5df50c5c407dd85bed70bb1796bde6beee29ae62daaccc9ae356287c5e1a02219edee7bd6097dad0d29bcab21153d9f45aa79efdadd984110fb7ceb7ab76da9de094b88636868c92dcedfb32cd49ef8fc97dd1eeb4f752d7214a6eb08aff1c521eb3cfbeefe3a5c089747922aa43725226fac4ad6372de3e515f4ff9241310cc2eb026044fffb926bc237c90de74a159b08f48329e1e213515eef52a13ccb193))
    (br 107
    (br 95
    (pk 7 29 0x5b4fd8fdca8db7c3e561368362eb4f7e3af72935467145a41bb52744937184e0de49c6f3a7138f702e5da8c7eb79b1368dea21619db24cb6ce20def0af13ce738d148b9dff8acd5756955b68de677bce31f19c5579bdc34d1d66c4f3d93f7badb6a125102fa4cf97671b94a5871d8d7555698705b6ae52946f35b9c7b67b30b7a78bd1bdd2aa89ef909ea4646b4a3dfb86e1)
    (pk 9 30 0xaab08e4c717b8c02b79588ab9359b61b53474092207e11c9868f2a366e36adf3f8da6da57c87e51dba366abdfc4477b37f743e2d645d52865b1dbdecd89edb4fc27f3a367b0f8bc6803c20bf94087cf656719912623f194f5bae0b43fd4652eb8cff94325591b53f2d85bc5d6655e61671dce985ae5d5236a27f2974eabadba3252be0f6e07949b2796c9d3275493eb0087a3653dd5b8cbe6a8d5aef787c5ff216b5f0a4d5504b9cdb7fb32224980c3cd6e216e554b6a5667290dce50c6fba482d9b8a86a8ade418bdd5aaaeb46cda96b4347128598fd7c5a91c93c66a03ebc5baf3a19f94249296d51b1c6fe0306f2e956f9555ee88b5c13a362f4203ca7adeb78acdde710add51b4721a6dc1e17f88430f0de511fe6bac32ce33e3f107b615b836ed10eaad50c35cb3f0ea95aabce3ef8a1318e29dd18ffed69cb6f445d6fe15bad6baaa3707b1d17813668e4ce36b5453ecc8463b8a8641badee1f11d7def7061222a9ef431d5eace3245e67da85cd0d11755da0f5bdd6ee63f11cfff2ce841eba222f358cf73c63779d69e6e3bfaaa238797ce73739e8a0d9facc6485b54eb8cb6bce333e1c5))
    (br 102
    (pk 9 28 0x218dc3784ba084d8a9021db571bffc5756f7966651b66c121bfa8b3c7b65d137c5c1becd77fc3daf5bcfe5f759c6c7e8e0d9454fddab797ca4ffabdc417620f1507b26af6bb8ad99e93712b5a1d6b3ae0db6a5d0d7138adbd9f6af2905a50c56a866d85bb456ee09e16fb35cbc086fada18113fabcee2f4230937d221527b89c4c8974ab359756a412f5210065c2a841e092fbd56c63aa5d5858abc56bbdee3f9157e2bd6dd66b6b9291fc45b5b22808ac51bc3b07929ac369c6c6bc372a84e2045dce357b8e29f343286c57186e166b749886ce2972400d152cddc5189eb8ca18f4feb22d6da43a5006225ab612a43adba5d6a1964d63d1e3e1c5505b457a27d7a3dc6b361628b4b654b2f8e1513c4b6f86ae9154b22196908858566e55bab2dbed48b47bfd59b74f5102521e959895559e26ec9e5)
    (pk 8 25 0x1ff7d10f1a7eeb3f956514082c6a72a8bb4953f4994f05b89ae43ad1fc7ce55b3c71267d5a2dfb018862b72b7c1b30eda9ac127bb314349ad04eb9660912d0cf6b9710d1580bb8eb02be01f90bdae1a61d7a624af93d0f4a197c947a037f716b86b94970277522d526eb0f94fb87a7bb58863ecd2d56f7cc967fc16889ac6efea28b78c4855f771822728dc09eea294978b52808a8a137cd402f7256e811d71acbeeb515c7f22d6bbbe13acb4c4634325cc75c7a6b9a816a4c3b6a5f18949bbddd5)))))
    chunk_34)
    (br 137
    (br 160
    (pk 8 32 0x514e59361195be9511354a6923312725556fb142b5790fdb5339bf8a0fdea03f8b552182196a4215bd5c64c168f3afefd9a64953a18ccdc733aafbdd8b575886140725a8f197c0cec6f5fd31dbb60af47a14fbe1ca62a73377bc0f7b059ce3496c27bf354437facc5838a3aa9955e1ceba2331786bde56613b01fe6cdf42f926ed249f709bf7555fa928c0a554cd691d9ee2f0f8ecf7f64623889d5194f70b80550f7512e6dc6af029b546c5dbea60cf36aab7c15cc737162fe973253e555ea278660fc34c70f69f6169b0fc0ea2bb698e55b8d6f6b84fe2baa736f82d9b4a25f780cbc5cc867603feb11da4be92757701e6ef9a7)
    (br 166
    (pk 8 27 0x25cf20c96cd513b9b512ebc8cd57bdbe1a355ec8fc5339061296bda4a86c7e1a165426fb2cadc577317099e541f8d53275abf3601c651dbba4dc8fb516d87b367747a1387491946416da81f75ad19df37c6e84df73119539ebc46fb74839bbdfd8ecc5d694d5e2798ac416f7a4c34e6e71b5fb46a73ff3220ca8e7241b84acb91ed295bbff6eb12071d83eb517895682c3b07ef91ffaf710d616fe787b420703f3ecec579bfd2aa4e8eb49755a6de0ae4497362d78a83f191988d099c7bc62522701e8cad5ec5478ab7c346ed60ad0b876d8aa8b89c7174c46250fb082c5afbe90c2ae11905959c41c478b85a973c61cdc78adf7c418af149d7bb14952ccf2434cf422e775da0bade71b39ba0fc07e160fd0c5b40ff7c2b03ffd0efab1ebbcb7)
    (pk 9 29 0xe63a88c4b438f79d1b13fc4fb5a6569862fd9965b88c177610fc29c87b83e292a367d298e44a097aa5aaa5a3d44e62948ad7ab8cfe3d4e9cc76e31ecf18b65679fc46f675854223327fee2bd47bd494b59ee72a3051af8f5fbcd89416aabb99bc25b53957bb4f8b42a8a751ad22f12d4bac547b3ace41f8daada767815aacd9c4979d5e03f25aab4c6e313b82a8aaa20c14a662e3624e26b7705d3e23b481f0bd61dd3e0e15f39aa11fd6e7557f4a6e2e925b8db69d370867dbbcb72ab5f8a13e96e14cd772ca740eaf16e999a96ff6bf54559e6a82d89d9b6153af8b49f10d26c4b0a88cc0e6aad227c4f3d96b120b0fa4d3ac2336ecb7156981f97d5ecdb3c6e761f6a29f6952ddddd68c559b01fd540bfa03faf0b40e8d7c6ee619f3ab4cfdd0a9b8b4be8f3bb9c13abc1f9faf541af6a8d6937fb741abcadcfe43f579825d5bde389ce6827355844f03e292c63937a7dba3713d8a1be7a52110b3c910968b54aea92de5b97cfe615fb71c5415c3a889ee35a69e1039c496139c43e4a4b627355c3a4d8734c5e712f2886a729338f466aa817d563f904f9fce494cd9d9b685ce8f927b7a8699df)))
    (br 138
    (br 161
    (pk 9 29 0x29b9bf4539307a693f68a63b5c39b7d1db54aa77a8bc625f69367f3b83683f9d1cecdd61c6eeef2bd8e5b496eb398ef53c33273a4aaaae44a64e67782ee7275dd6f245cd14f4ea595f2667d9eb88ee30fa4ca5faaa9fdd62dd75992cefdfd7e7b9c6e78a38ca5c41fa757c5f0b1264b5e4b20a3c832da2bca01fcb8cb6ac52321209d41e5f374b5de6bbb94efab375b10a8cacf2157b15b649988ca6ab743e7f230490efb6ae515acd4ed637dfa41a3d6f733125ddec55141e7f3ab8ceed73ea744bb5f0e64bbe2b53b59490bac1c239571acdbe4b3bcbe77274fa0fc829703ad8b4e33b94d3baeb3b487383dad5ffba66eb5f9bfc6aa87d8af7291883bada63bd6d696b90566e50446b83ba9e64edcc4b69128135433ba278e7a6db00858ef47d98ac287d377ad28cfe2a253f90832e6d6b9759d7de57ebf7b95e976082cfaaaaca46f7011ad29ff6d4b6753fb5fc997dcb27)
    (pk 9 34 0xc732dd051597c433bc4f5cb5fb4c727f5546b6bf69b6a8d9efd7296906cc67e09063dbbc31d5aeffd3f494feaa9aaf79d55e5ceb9fab27d729b45aaf023fd133e745a527d39ef81c3b8ef66d77b014b0d60b8dc7cb4155e9d6facac46224740e3e6b4de6abd4ea2f377bde5f516f9fdd74537e3c59fea335f87c0e08983a6b486eb49ac36159482b6d1e96af61360965a63d23f6bf022b783ce63ab6d6f13cdf8f6b3b9363ecf07c8669bf80172ac769eaf27828adc3a51dcfab9aa84a856a0b9eb022535a5be6e0d8f83af5da52c23da41726e3c430c26a51e3ecf15886753fb5d98d6018bd568c755f7b8ebd303ae413847d6d6056086c7391d1ce880e7704475bea475441b259dd64777f1675fbbc7357811699aaeda0d96f75ac67b749ab693e6b523c1bce619753e695fbb686926d6a5912e9b58e6d3022efd793e29275b35f9503f))
    (br 185
    (pk 0 0 0x0)
    (br 136
    (br 161
    (br 121
    (pk 8 30 0x1a61a5112d94c948e0fb98e726c576949de2566c799b6f1d42e9a4098ab1aa7536991e8e195cca7e9e2982a6c8311eead6239de750f1654a54751d51fa94f8d6e27513e1eeb1ba58952e75050f9366a14f4f9cc963bc82d7616fc71c75bc6f8a35770d5a6df1bbac6b477fc8f01698689e75158ec659e6dd3f50e27c3ccde227dddd637b91823bf153e77758381efa14c97be609ff1d8dd4e32736b75b4c1e77b4827f7d04fa2b3bb3cc7051783c962a355f03f9a775bc173eae4bea73bd9efe0c38cb3c04d6523920f88ac0217656ec48ac7641b3dff8e5d20f2791e853eeb3fb0ad21b)
    (br 117
    (pk 8 23 0xeb02fbec5305562a77949fdda84526b93e81b73be029a5ba015a7f359e394acdc4b34e9947cb92aed49966ff9724bc5fd25314d4b51fc5a25e732ec89c368ecd06d99ba3e50f76e9e2272a2e38059ace0d33ca697144dce97c2b65399b535af23c77b38829649f68a6550692d37bde42cdb3e7477a3c965a7a904fb7ef9be5cad29ed4a4e99cadc84474b2a252096bdf8a14dde6a9f)
    (pk 9 28 0x3b4df19dde3e152bbc77a0b365ab758b98ec2753a4cd4714c135a4efdf12ddc4638d1d28b5df5c4b23b5c94ee71c77978dfed3b529be4a8e77f7895be2d776b91cfd3bf79a553766b77f4f0c9052e5a3e9f2869d371c63c09cef4b35d29d2faaf5a4be60f19dbd3c29f4c871d7345312c09f8b6dc7beaf4872fce8961e6baaa3bd289469054d8a63767ba783c135d08d99462f1224ba0875fd3b9363e7d0674bfda1b75551b8eaba35a512ed2a4194ebff0d13ceb39fd4aae353b9c1e4a2387384ef59965c14f99c6efea2723d0633809a0c9b595cc3699dfa963594c9b75a3c361ae5e623fcca53e6b04e2eee93a4f8d08fbe1a33a911b522f6f8dd1eef304eff477a99367e9263747f788c4b3ffc4cfd619071de3e57a3c372e54731aec2e6e2c562e9f1de1b75ad26a3386a74fae307abd664d97dfc305cc4bc5fae7976d4fe03f8bfe0792ee608a49b887d3a7f7e8691e08acbb1598766c25692b71c9dce936e3f34394120f4c4b598641cbaeb3e9367f4eb4d6c473bdfa1d4e467736daf49b2f9dc3bc162a9072abfda8a5fb727ef582711a099f2e038df71cc15b3074d9b2866a61c731f3f5fcaf0da101)))
    (br 97
    (pk 3 4 0xfd3bc1bd7e0f)
    (br 165
    (pk 8 29 0x16b3cef595ae554fa0fc061a5ce699fce35fd26cfd3356ce83277a97f01ffbc07e0badecd26c65b6b93bcd65f71ba4feee3ed1b0ba86b66ad2f1e397407edb81fabc9b6ba5dba1ac131cba0b9e9f6102e6896aa0ef4fa3753ecbc61461a4ab4e2d735028dc946b7ebb53fef3f4c89f317ebb877f78d584dae6079de3755405ce14d783f195c9fd65a203f01ff603f773a4c94c4ad667a9730176b35d67f7540205cf09e827da91fccb08af19535501fbbcdf5bafc0266850287b2227c9e359e8141c77a360227b0b5d915cbabac46be3a4eed72d52ec232b221ea189428d6ef2f8ef8f7304fbbdac714fbbbad4352aa81efa335366719b4803c4eb3a233aa1ac2d7554fa594e8f56929b1894bc7712d83694eb08bcdcff27)
    (pk 8 35 0xaaae8c8866b1bae4fe5b3d436e23fe79de25cb825d11b5692375a92dbb5ba974ebf4646a07e7f7a99c7da37735fb549d627783dc4eae7a5db8ea4483516d472a1b7cef211bb365b13ea423fb3513f1e3a8106a5d3ba666ebf14d38b61b13fb96700e09288d1eb974f66c95afc070853a6fe3ab6993846979387c9582c2cbb25906cdfbc0b1640fd48dc6a4aaf355ef7ab89d527857b6c833ea9f5fa50f919fcb236a5d3a07ee908307e1e613262777a80b8ad73a08ba21b5f9ac65ef7594b896d9e75dc8367785))))
    (pk 0 0 0x0))))))
  have chunk_36 : ClosedState (140 - 8) 279 (0x40000980000008000000000000000000000000, 0x40018001000000200000000000000000000000000) :=
    (br 153
    (br 137
    (pk 9 29 0x7ff557bbd484ee2305c92e5ddd62f1e9489e7587bb6843493840b03fe936dee5b807e3e7fd9b0d1783deec242eb338ccae1b99c8ebc4aafd324918dccee21a42540df76219592fe816dd25d6e4e989fd578691982d267746dadeabae7b9f7ea7b3b8ac153e7baab6913e72215f1550ecdc943457f5cecd3546b879dc14965b3a99b6beb702b55b6af2b35bd13f43ec8978cfbb03d094c1b82d55fd9201fa4eaaa1c060feb8bc2bc23bbfb34fd9207a16de98eff65f11c333d8bc1f94cee43690ac7677e305e6ec277f50ab9fdc2188fc772b1dee5bb7d86b0a3c8d926176f9dcd5528565ef5212917db09fb8d6f845e423b058897324c292be556bd3e6a251d441828693ceeb49562f0faaa6aaf1c43d551782d9f24b947bad9ef50d44e2add989dd12ce9859cd646534e0e5ced3f7491e99cf62f58ca55507d199)
    (br 149
    (pk 0 0 0x0)
    (br 167
    (pk 0 0 0x0)
    (br 111
    (pk 0 0 0x0)
    (br 117
    (pk 0 0 0x0)
    (br 116
    (pk 0 0 0x0)
    (br 121
    (pk 0 0 0x0)
    (br 133
    (br 114
    (pk 8 36 0x11164ece8bb54bff50cc44f355892d43bc2cd893cf42f5158113ecf52afc35666eaaa4515b138a67b22c75ff98eead6607f9d2672d36d4e71a4550acdcd6bd47b872afdb6dabff59b8e2bab4986d2259b8ad8ab522be0d0fe245f599d9d5997bc9fbd9910b2cdfaa40bcdb0fb836c9b09afe62cd486b220b7bcf67d3c71596a16ec221fb97315ee97522f9b12cda4c4f059094709eef66a13c0a84c7498c877858918fccb61a7b974ef2dbe62790656f79ed289a7b8dd4bf4ee753e94d697189e638d51c4d2f92bd4845663a226b50ca65ab8e742b7b9f31a975287f27e13acd6f7fd0dc6aea2e5fdee75fb0292bdefbc51eb87362505a9e513a840886aaac266e36f989effdc5ef1962436cbb8c95eac5d7)
    (br 110
    (pk 9 24 0xac56785675b76a761b30d1ed0aaa3df5675e79d5e2857ba021e3cf785da8cfc5e72cd48d7c7f3a179e82d55d60d5d624f63d99e97dc4d0441e2ecea367beeb3661353bcf74234fdcba0f46dba278187a523ef514acd9e03976bc98f72b0bdbb7bc6a0446417fbbdd99daa4b3c2d700d08a4f7e7a52ce5c087ceb520def5238add056ffc85efc5314dc2807c99de75625ae03212d48fce41bdedd193da9fab314e72b6ba4d8464a4b33b6e98b2e7579f2aa9e611285496aac52cf8e994d9e1bba86e5e0b5d317b76ead8bcef7fb85e1a73675625e762a9e51ca4f66d55210878a738f9efbb3940c652e759785eef2bccd7b48ad8a9d75bb803dd210fa6f1297b1267d982ef5dee6ee29a3a1b9952051266ea45a8bc3ee7c4b362b14f59de1da1628cbded5f9844f6ec3e7750cc3d60a5222773a114993bc43b734f18a77e71e957e045196db0ffe4e8c4d9b9cdd8add3bdff9ce373af1427f2959845fea7592bbd221db36045258f53affd896e8cbd5cbd5b1)
    (pk 9 40 0x867cd89f7d3359568444a6e627b8595b1d24fff617563e6b4f4a4f0af3c88e6caf428d8ead9f2627b0a90dd66c49f572e2aaa36cf13c95ec3777718ceed1a4a6abab13d8b95663bed1b396aa52eb0860b46f0d48a8d92aaaf67d6166f4c159d4259bf92dc662535d096aa1efbbaa729a81b91cab6782c36abcbea7bbadeadd8dcb33513cee525e0d2752bff057a64abab37bd9e2f29212d7142d4dcea967efae625ea29c21b3de0b1bb09ec4f67b5ceeaf37cd1b756f53aa2d86cf7e2949eb9b3271836e205bd80faf1a8f03654933171bb76c5b5f0f41b6b2bd09c1b1cec72b1486bc113dcd635a910c7c525d174c8be616e0c538fc5da2bac8eed4d2d5c65302dddef02229c535c3cc5fb3a90cb8089ee52a792e8f0d966520649a99ee52af3aacf1f98bb518bb5296789ec768617715367b975ecdab4cbc3706ddc738dcbf8c3586c2c4b9cebbd6338baa5c62b62b58858a6a1a987ac936b2e8f81b4dabca61484dd0c372e2b55416ea887ab1ddd589ae933aaf7194fca6355558ae9479e9263d699d456298f9db483700cac5aa14d253a9fcdd52eb3e87dde052b75e6386dd61ae25587c5642f75c97c6a7785)))
    (pk 0 0 0x0)))))))))
    (br 149
    (br 159
    (pk 8 37 0x35fa566db50872e0f75ae4fe3ab444f2593a0fcfaaf37c07ce6bf36817bc3e83f03d3f9e27ddcfb8d80fc9f019ac6edf026774bad0b73ab227cd6c467b7c3e8883d2e954e27ee46a7775b8c6e4b3f89e1b008363699cadd44022ecb66a8dd9e1a590784307e1aad13eef848323c33c78f8d5b6e720d9eb92d2581f965d7691286ff61f3aba79aadf3bb999e03f67e1fd1684f028de284f336431b8ee34fd4b16b6dd6f78e7846d7eabcc41f8079ced0b069909f678150cc4a2647c6a86a4ecf618d8c372759aa3c96d7eaf2c86f5c2512e94363cd549b8bb534ef9f5720dfd37fac4eef906cd71a5c343e93bf83cee27cee1b3f4dc0133c7da44b49b9c944bdc5e0a7b)
    (br 133
    (br 183
    (pk 9 30 0xb7aff5be03d79faebb48ee2f0d87a14fd935116cb766c4d3e67cebff47bcbed226e6cdfa1893621b0d4293afe1acb73ecc40eb49de638dd430536e269dbe78c6e467efad30e093f4075a96e3bcfb61c5a6aaf62578d6d207abc654d0fe9af92d04ce9f6cf0a6b4a01968fc900dd0d2935d50ad2dd26cf0d424ea87c692dc2c4d99d5e67b7cb110c9b079de715b4d37ca87c94fef989a1b1fd8e937e96f3cc726d4e7fc96eef3a83c161f153fc4477d11d545593f526861df2dc77a3839246836d216bbcdc0dbf49b5e3128d8ca46d6ae3053f4242dd898557a8ddf22d4d11cea4dda811512e5ec34d4755c6f93bd21d8fd5e752d99c64168f5a4f449a485b88696ee34d7eced54006eb06e3d2dcee8e13c6e045ff87dbe5cbb9d4657aa86bd0dd1b0d80eb95ecb762022b24b7a2759e92dd34071a6a9d35e12e40441c721a16e01f0819fd5e218dc7ae227b74d6cf3bd3a2b3aa0b5f129251c088dc3ef517c7cadcea894f0fa864e86dce7757a68129dfd2c8d6afb481b022ea8ea9e81)
    (br 161
    (pk 0 0 0x0)
    (br 177
    (pk 9 39 0x2784b7f55a4daa928696d4b6b7d8e8dd9e1addfd3f674a1b6bc616d156429eb5b505b8d8e89b2dc95ba1bd2031f7fa7aceb1dcd92c315a9d05bb8eece3ec946eb5baf905e446b2abd67bae3d434a75f3fd0abf4110435a944a7a1a032f06ee37ca360317b7d3416cdf2863fb5e18eb9dc1c93236aa968aa7496a1b94346feab4f0598e776f9fc7aaf752f8aac6c11c1107e6c42678fca4a46c17431d68e0faa86e77a202254a1bf9d75e1ba6ad18a592ddea915f27775222075f1067a4fdea2da18b7954e5f5933623dc97c9adf0580cfef933abc02266c3d69ff30eaf0dfda29a896f437c886935781c061adf678f4947dee268c497f4fef946c7a5f0fa5ba74b4c76f9dcac6bbad21d453b92cd67ff526b3cc8f28a80c7a26fbabc0e1b00e96e157515b93f94940bd72cbf5f672fb8ea7a2fbe47c0452dd9b7d8dd5eb97b87ed26446e2182929ed697e819f6ee12e8e781)
    (br 164
    (pk 5 14 0x4b7022779353f4787cf600a6af8a83662cd80d69)
    (br 219
    (pk 6 23 0x554355e5a9ddef0690cd513cd70b0f9ece9754ef12dcebae045fadd2d453d2dc95de1f579909dfd079dd44ea87cce51a1eb9ea089ac16afb493a7548f9b1ed26279d5351e8ac1b7c97db5)
    (pk 9 38 0xcf1e9559d2ac6e0b1787c93135ba7ecb7aa87b4deb31cd7df359ae7a5a674ab059697559b25b877755f6088f47c6b8228da9cc71782b74ab7da5b8d1defeaf5a5f06b3cb696a77252ac6efb17834110dc0c160a1f1b707b138d11b43e9d25058aa3dedc08eb956df010d2aa120a7dee8b4b127826b12ad8fd1ec261add6dcb20b2f09e34f0dc16831cad578021d6d782d557fea296cc7059e31a0d5b7fe26faae7a36df009785f84ccf0130eaf32cad472f7a6972afc88aa8869afd4eb74a6033765e0aaf5eb7facaf75e51ba4b75aeba4c16f61cafee2b24b3e936753d94c62ee370183c166b5791dd50089ec62fd250220bd73f6bc7bfb12ef8a3ae3472b589189b9434d06f433fbad8949b8ae5fab20d38a562527ca7e979a81f25bce988475bf6310b1beb8bcb5053aaaf324b717affa80475dea5f0ca69ba4f1b82c239950cf6dd2fcb717e2706e2f645db5be2dc99d569f52d24f2e65b82ceab7496ebe072aaf63d050fed42cce8139e3d81b6a3abca1f0d8196bb3dedc9e9a0b6e80cb20d8065e31dd5050f84f3d0388f69f912dd69e9d13d8b817e82dff9d41b312b))))))
    (br 136
    (br 160
    (pk 8 25 0xed18f59de4975a3fe9ef5966c3449fd732be88fdc52e649361a05b987cfea20f772d8d7afd7e3b86cf79eba8d3d76a874d288a36032d81d824d9ff5c99d630106dafcfe539396912c1f96c03afcef49e86493baf862925b53d7911b49d47bc62384a9b972d82cb45e24d1f08edd916bf00e2a3c5b7789777a98ef50c07bb3d4684ba9c9c832d2d90c4773843027783f0081f98e0b2d17b0b15dc4703f2d9c5696d62e1f6b82d692a7cc63dbfa9f)
    (br 161
    (pk 7 27 0x7130ecdbb5ff9dd913f9f46ec2c133bad37bde024b738fedd2527cb2c78ce7f9d33fa5489434b15d7e3369f1a01259388f4f86c336903c941b25b13983eaa7c04cf0d8959c89cb518a581c67950687d54a9fffc0d0bb014fb0e0d71b17a7c564e3ba74d6ae3b22371586abd26c11f3f49fb484a2ed9e772d25569bebe1870de9617e92dccfd7f973deb496b3d2e2bc5)
    (pk 9 30 0x389f55e6b1e97c08c2af0236ebf1f63c1400e7eba3c87ea45c39780fdd501fb0b9c68cf4ea7cc8c207de6bf2b309de322b0701fb989fb489f4198827ebb0988620ffd5ba1afb05192abafc0f754eeb4fe388ce0fddd6360bec56d7ef7a4d1e6bfcd053f93a4fb3409cc1e81e7fd1ae97271de5c00a7d272c9de6b0199c3c7a537d87c96e33eabc03b4a3dafc9393e320af9a36779aeb4356916b9984accea4734d7ef7f39fd2e944b253bcea75bba89870dbef02e0a3c0187895de774f91fce13ffb84fd7f08dfa9f7ef6202e21de9fc13f9d558c1f80662b7144f9d4d693bed2e5308eb7cfed7e50ff5ce0a5400ff41ee33beb93ee766cb227e896c72e261020713f6912b118baa311f30959475489af272fa5cff4e1aff0dca4e27e3cb2624b308384ffa936aab7ca9fd2e1b)))
    (pk 9 37 0x3f053f6e52603fe73aaf972a74f6e1cd6612b0386ae60b06a579b678c5152f83f5a0af5df6341a958281dea533f9560b153f4698e7e9b8b7e43ee56d80fbee34e9f5285ca0f082ec1f8ab3c161a8d3178cfaaf169352f12baa66fe4775f3553a6b2db19ea0fb5dde5b98a0a66129a9ddbee1dbb3574959f71b0aede615e2730e3a2a1a6a9561ab083c34d515f52debedd0ac2c350797835d557969ad9ef94f81a660bee6fbd45664b90d33c34965b47913a4cc71a8cd5ac166cfe63ffee73383f0381bfe9abec12cd7cd3a1f6b92cc725c51915fc1b8cfa075cb8ad2e71a950d53e0419afe87c89c654781f8cd8d5e63be67d669cc6e1b86aa3ec87e5551c76ebd579c4aa3d89cd525897875c64156973b152ddeab197dee576ac388d5a0d55353978703955af4eb3db52d3582b6acc2f6c4ba7a3caddc46ac69aa61cdb99debae33faf749c9f26a5bb5fac74e0da4a5cef01))))
    chunk_35))
  exact ⟨chunk_23, chunk_24, chunk_25, chunk_26, chunk_27, chunk_28, chunk_29, chunk_30, chunk_31, chunk_32, chunk_33, chunk_34, chunk_35, chunk_36⟩

private theorem chunk_23 : ClosedState (140 - 8) 279 (0x200000050000900000040000000000000000000000000, 0x800820800925920e208000000000000000000000000) := chunks2.1
private theorem chunk_24 : ClosedState (140 - 8) 279 (0x200000050000900000040000000000000000000000000, 0x8008208009259208208000000000000000000000000) := chunks2.2.1
private theorem chunk_25 : ClosedState (140 - 8) 279 (0x8000000050000900000040000000000000000000000000, 0x208008208009249208208000000000000000000000000) := chunks2.2.2.1
private theorem chunk_26 : ClosedState (140 - 8) 279 (0x8000000000050000900000040200000000000000000000000, 0x8208008208009249208208000000000000000000000000) := chunks2.2.2.2.1
private theorem chunk_27 : ClosedState (140 - 8) 279 (0x200000000050000900000040008000000000000000000000, 0x820800820802b249208208200000000000000000000000) := chunks2.2.2.2.2.1
private theorem chunk_28 : ClosedState (140 - 8) 279 (0x50000900000040000000000000000000000000, 0x8208008208009249208208000000000000000000000000) := chunks2.2.2.2.2.2.1
private theorem chunk_29 : ClosedState (140 - 8) 279 (0x50000900000040000000000000000000000000, 0x8009249208208000000000000000000000000) := chunks2.2.2.2.2.2.2.1
private theorem chunk_30 : ClosedState (140 - 8) 279 (0x50000900000000000000000000000000000000, 0x8009249208200000000000000000000000000) := chunks2.2.2.2.2.2.2.2.1
private theorem chunk_31 : ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x2040850218001000008000000000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.1
private theorem chunk_32 : ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x850218001000008000000000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_33 : ClosedState (140 - 8) 279 (0x40000980000200000000000000000000000000, 0x840218001000000000000000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_34 : ClosedState (140 - 8) 279 (0x40002980000008000000000000000000000000, 0x40238001000400200000000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_35 : ClosedState (140 - 8) 279 (0x40000980000008000000000000000000000000, 0x40238001000000200000000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_36 : ClosedState (140 - 8) 279 (0x40000980000008000000000000000000000000, 0x40018001000000200000000000000000000000000) := chunks2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 0 in
private theorem chunks3 :
    (ClosedState (140 - 8) 279 (0x40000980008000000000000000000000000000, 0x40218011010040208000000200000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980008000000000000000000000000000, 0x40018001010000208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980200000000000000000000000000000, 0x40018001000008208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40040980000000000000000000000000000000, 0x40418001000208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40020980000000000000000000000000000000, 0x48418051000208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40002980000000000000000000000000000000, 0x4841807100120a208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x48018041000208208000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x40018001000000000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x18001000000000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x440000900100000000000000000000000000000, 0x1100018001080000000040000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x440000900100000000000000000000000000000, 0x18001080000000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x440000904000000000000000000000000000000, 0x40818009088308008000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x440000904000000000000000000000000000000, 0x18001080100000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x2440010900000000000000000000000000000000, 0x180430c4100000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x2440000900000000000000000000000000000000, 0x18001084100000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x440000d00200000000000000000000000000000, 0x2018001084100000000000000000000000000000)) ∧
    (ClosedState (140 - 8) 279 (0x440000900600000000000000000000000000000, 0x2018001484100000000000000000000000000000)) := by
  have chunk_37 : ClosedState (140 - 8) 279 (0x40000980008000000000000000000000000000, 0x40218011010040208000000200000000000000000) :=
    (br 138
    (br 109
    (br 100
    (pk 8 34 0xdd0651f724f60ea2786c54c53c26e71be89a9ebf0130b88f9ab91e5ba88a6ea10e194173dacadb5c8680952f853d4c06fabf5c81543405caaaa4388fde47641e3124ca61a522280dee521a0369109d13eb8f5fa50d7a9ab611bb09ef9edbf1db869644432d5554dec5d08b0cb6905caf729ed38d6403c5537e89bb8776fa56fd5501516443e89b9584ca2df6443ec5cfbe55a493b2f85f899b9f58e30c4ac5eaa2c5c9bd4cdbf78edda5920f1eb8a1f833076c32a98a7c4c76bf1e6222a7d2f99bc73a2d24a7910cb384df5244f95ceaa987eed7e2a149d71bb46bf4a0a372d5a53a76e7c3e0bae54ce36dcf7c5c4b5ce693a1f718ddbe368aa89f56973a228e5ed4ea132d20b928a6f2e3889844f444c586aaa4b22031b96b89f5da5f78e4eb0fc348edf5c1f5993)
    (pk 8 30 0x50d867d6f91c762f62edfbdc0e2aa2ed7394cee31d858aaa274ee535b24824a47e6dd34b8c025dd132d5262fcb8acc3a438098bfc99adddf38e69920a25051bb7f0c4aa671a87afdeeef30c37899861524b29bcc837394d26a2e376b7c2c175a49d106d2ed0b5a2c7f43768ac961bed8b51b71147644e9a4f1c4b69770581d115d5fa4380c257b81de454c416031c2a8edd115349a742a79b7e8a2596c16ed299885dc4446d2313bbd4056817411888e9de5376a114e8cd4a5331444ef208f3695a7e2289d7950dda2ae731445b68632482cf80bd5bf63ac8965da5bc111fdcb8f18a1d1687d7))
    (pk 9 39 0x7d23677b961ad497c8861f49b745a8c5b020fbf82b7c5ca3bea8716c44558110b85abba2e23f169c4dfaef1ce8e060e83ed6ee45405c5b6dd7ba4c15de3bbf82f2aa31b3740c2ae25aa20a9346515314c05727f44f7edf3a8578d69d7e279691a238b90d2d71ebf3fb74cffd49b0c044f1dfbea1b4cfa4181c3bb5d6947e71c857883b246e9489ac9afebcdb6bf9d7284eebb37dc16d59134ee10eee36981dfaef1529e0fab59e629fb22cda36218ddc4ee0aa2dfbddde93719ec062f1df5fa5c16e5295b1dd64493da5ddecf2dc313d3a1ac2af356be02815185a417624c394f6dc69369ae75cfa71d7886c32adbaf9055a023babd48775b5f33f9c5ad7e221232959899aeafc229e02b4b8ceb9406822d2a1a095e0835fafb6eac73241a84db37274efd7e377ec25d79fd4549b751bdb36f8c521563028d7564efcd43074837e82d24041239039f555898f2c724b5fa26e0cfe639ff50c946e0bad85aefdf145132c87c3525ea9331dbf07483fb1cb7f0883cb57))
    (br 154
    (pk 0 0 0x0)
    (br 159
    (pk 0 0 0x0)
    (br 163
    (pk 0 0 0x0)
    (br 155
    (pk 0 0 0x0)
    (br 171
    (pk 0 0 0x0)
    (br 81
    (pk 0 0 0x0)
    (br 137
    (br 149
    (br 160
    (pk 8 29 0x1de10395fee4a61b1934816d38a617f06b6b55169c20b075ae07316c7440539ad276370fb1704aaaf56db876d59a4b1c9aa1a677b00e9ce2ac8ab0adbb8273651d2222ec35d3d8fc13aca368ef3f7e83a673361a4b03f389a3fe6d1f88e0bd7b0475a2019ce8f3799b05bbf5d6d22a2d45783aff37ad223c477c592d3ed2b6879cd16ab6e7c5c01d6d4477b923fe33173ff58b6db93793ca36901cff26fd3adc75e5a4ad5403abf8d260a03c45439ff194a793615fd1b47f791d57d8b96c2182a9858c2ee593544f2d20bdf3aa5a64c143aabd37bbad49f23f29b981)
    (pk 9 33 0x2bdbec12d6d45fb174fc08258fc139eb827aac8bf29e2d3be27bee5d1b1e6c62385dad27e016ab1c6a967872855393ec3db78a2c7bf9b3b58b8b52f8a931c83dec76cf1fc69bec496708af3a9650899fec651c8a9f4c3ac22bb407bb762ecd27c8fcb64d94d3a63a6ff701204b544f02423c38e4fa3b31d9e9d398ab6dfa0f0d2d979b63158efb6eb9dc1a6f05dda7f1783c2f88b7cb4ea9dd3a057c269ff14b6a4cf261ce6db678dc1ef74a1dcb63715dfa04f65adb17929e42c164ae2ab4a69a42da2fb6fb120704b3e4b0d2c96c55dcce669c6f2df05836e2e0b0f38454326c940bed625dc77268793496c5e4d079537d4c0809038a07fe87d9d91e6960bf55eaa9f6db9443c47df668b38adbe74eeb8c5df7dbdd9e639e44dfbedb3983d26be0b250a2cb0bf5693ea74fe2a56e0a5b4c73381c72933165cbef758debf2e5))
    (br 165
    (pk 4 7 0x288103a74c77bd8ba6f)
    (br 109
    (br 157
    (pk 8 28 0x1a8eefbf53d96d1e66f2ad433a937b394976ebecf168d529f5df30e09748bcdf1ed5f8ba32d83cce5a7543edd0d4bc6fa3a44b4fcd7276c985e6603f48ebaf524337d8e6ffd95ebe0466a9370bf9410ddf5c0b03906e1d22b3c76c4ef6e097bc8cc3ba6487bfec2dd2375c94dc69d70e356fa508c2ff17078dc4687eed756517b6d5f69a790d08b139d78974a486b8748a4a10f6d9f55)
    (br 161
    (pk 7 20 0x2d2462a5b2bfb5681d3a0ccdd5e7966da5d20bdf6b815da5da0bdf6bab708c0ee39aec39d3ef13e774a6136da4c8cbe05a57bfff11817bece06f8bbac1638e045a4dcc710ff1762748a0f39256e3bff30e095caac01eb5a467ee0a75e0476db152d97ccee93c9364f8248c6601f735)
    (pk 9 35 0x1a9f61990f7ddca227c3ea19be0733772983d3a7d2ac28145715fbe3533b7415dcea7d15858d56f96b0be67d33d54be1a866c5ed3ee3ecd55a794d3af77bd702d288c35ae397ef5122036b8690cb6a5d9b67b2261c12278435a58915a694b9877ab7c72c2cf1f35c1b41c1ea2c49ae60d71cd546674bb3c86f64d2a60a8ad9b2dadfd7dd106fa5f0cd9ab7c861450fae62e5ad70d31c06f561fb0b830796d4228cb4bef7dba5f3b2bcf517e4fa31a97835e36b830f9a9a486ee10ebc54c5d9cd71a87866fa0396cdadb9fd510fcb5beaaa315ba407c4a222b9d4c709fae2f2f858437d83faea41f6abd6032933ba4be7708616d7754c5c66c4b36534bbd406844b68abec16cf0d1ca4c844bf17b7414a4c72bd69d53a8ecbe2baac75abcea6a53370b3552bccdaebb71c91f968d5da75ba9453e1a75952d8eafa5f0977da5f5317c2f33292db5cce57f70bc6446d29af1b94fde74cd00e56677abb9f5281)))
    (pk 8 28 0x1ae76854165f2c9ff333e8fa571d73555758104e9d0775a0b16e6e499cc3b9d5558d2e2bcda489a3eaa96913816652c6aadf54079f98efb1d560a5d84b408958f2072cef810041d72347552e4bc930eddb8724ad7bc5e545b525492ff249e50fa053bee0ce48d53a6e01c0a269dd70d717758044c7021b8cd6a757d6c4e8a81178d6d2758cdef466d5be9d57a112fbdbbde2fd48824c3c93b94aaacf0d5ac491b173d93a1e3733ac62bdb))))
    (pk 0 0 0x0)))))))))
  have chunk_38 : ClosedState (140 - 8) 279 (0x40000980008000000000000000000000000000, 0x40018001010000208000000000000000000000000) :=
    (br 114
    (br 154
    (pk 0 0 0x0)
    (br 160
    (pk 0 0 0x0)
    (br 163
    (pk 0 0 0x0)
    (br 168
    (pk 0 0 0x0)
    (br 137
    (br 166
    (pk 7 23 0x5b17cd1b99fcef71d56c8fc56230f25024b0736e89b6c9fb7f8c026df183d1ee725ae413258a1580e0582c575ae5c3bddb6e353338c593a60798cd6ffa07ce92e0cae3752392cce5b7696d4d7e9e45b889b61e612d4c744d34f7bca524565a4b2d99dadc2c0f35b85bf4b60e2516db76b74bb9cc66e8f66333bf5a6c5b977)
    (pk 9 31 0x18a377ba6f1c9ed825a4acd83ce631c8c3317ceb9beeb9373fec48e733467f1cace77917dfc944649dd49a69d517c89d44560f04e67252da9712f5be284666e6fb9e372d456f9a222fc333b3ab120566a31e4861066e9a2dbf8a6944d75462efb8a057beb7070b724b4e60f3aa9fb147df76dc049ba9023ef1bf5a69d0c7467f770e6e72d8393b1f13556e30d25a2b66cea92d2e2d376785a9cfb89a3b4a05addf252e50b6d876074917824ea8dc3ac9719ddd6044b4399b9d50482f3409c7d229e099ce3218ffa96b701f145b25b6e3b96dcefe6b7f93b52873249db7409b77ab04f66725877cef792be44362a3db65a6649e500ed6ebffa494459f33a3ceab9416496a92be4a41d4fc34139df4d3bbe3ba8b9cc5d274c3e8ff83a74b6817cb95b6777bc1e01c575002fb9ace1bd8c021617dd519ea1b813b11ebeeb2dfd18ba6f69824b6515292be6dd3af208363afbf9be7f218f23b729680648dc93be34d6d11bf25637a99d463c5f4d38a9fa68166fbfa5016fb14cb6e739853157c2feb0dbc9f902c8c3df5be558947f93a69d33899cea2d371b3cb67772ba45e5f2960b0a5d9b4915bdc6e63))
    (pk 0 0 0x0))))))
    (br 153
    (pk 8 37 0x25c2ae731c699cfbee5f2bcd45ecf06d8dab1ab771abf78579ab56771792b3d2fadc1db5dab17ed917627c2b906f31c1397dee510a66d289efd0d6bf3ea74ce4b1abb1a5d5731152dbd86acce6dc7621b71c6f633dd54a4d6e56eda89e1767d22e5f1c8a9aadb55cc4836bf3d86b9d9f258adf9091802b56773ea88dc3bb563e74baa4d217b8d5f2b3d6c728d5ab71bf5693e9dd895130e34f6d7edfb148babd295b88ef1361904ef)
    (br 69
    (br 164
    (pk 7 34 0x512591fa7e7370e9766c766dd8b97c59d6e519a41639a7d7a63a481655b6155b13e35a614afbe98b3af7b56217aa2b89d1a4621a88351ca6ed022e70480cb2d7e3515c66eb07b5bae4045ab27f5c736b7778f57f43d5c3864d)
    (br 161
    (pk 7 29 0x62e5f72a6905b5c4ab48262038ada5eab4c9f1eafe8f547aa958641d7e1def56ae082f55e46501bf58aed2ac176fce8aeeb35c95ab13a4ad599825b9b5dab0f016fb5661dbf48ad7616196b6c35b562a75c5afda6044c48472fd03904ef3705ed5a6969356b7)
    (br 157
    (pk 8 28 0x1ab0a65a670d6b97dab14b0be8ae55bca746ee1db5619893a795cbd573829c2f545fa08f556c0e00b5690e940cdcdab6d8dc08917716116bd56bbac9a6ab9ca79a0953a05c386b56376bf22ee2dab15bf6190ac6f51db09ead542d5f7d6eb8b0c6eb187c8daefd6bf7aa5161da61f57d6407e339bac57268cd8a0927dde067697bc122f6b99db6e1c76c558dab31c9a072f8dcb58b98904ef0f6b7)
    (br 154
    (pk 7 27 0xc55c9f512227ded3513a83c44f185fa0cfd1139b571128c62a25d60fe19728e45dc41ed7ee32d9d5da7969b120889c5056fc8fcbeb927c3ef91b4a48246d7e5b20df71715744a6c847d31730223315c9a533d5)
    (pk 9 39 0xc524c0ee2e66281448614144e1801a2714281f4431c562eb4a8b5f82c762190d5444953146ecd17e5b256bfdf969150176b176fcfa2febf6f909196dea8662d2eb3a8117e83cd43e1ae12697c09beb5c3a5d6306af5731a522fbaadb7bdf2e56293baed581477ed221f597d3793e470a848fab63b536162c96c567512154bb949582f925813e683c753c94dc392d7ae960b1f83c341386e51d70e53078ec5434753546dcaf949bef8c6a8aac92f1125ee49bb48575c9f3382c570afe98a797d37e75ab0d5b7d26796b8099d865b1c731fac67bb70740893e357b645c6ad342cb57f626f59fd16c1c449ab7d01cfb8fc6ae7e2751247e2db889184b2b4af41d4fdb636a2455724d49bcbde112d507572db7bd8fd3fcd0d4bf0084ee729b8f5f88927d9a2257cc77d9e5c63cbf5722180dc1b34964707da4ea4d96c088ae4d298899d113aec75b835bd12c9ab7c663b1f053ad6cb4a7c2ec0a4f16528d5fd3ea74086a5e399d5a61f2fc9d5af786b5613d069707d7492968176bdec5dae5b6acbed303baa35697f90d586b8a740e5a03adf94f54c4b4e18f577e523d5d7edb1eaa090e6c39d12eb2997c1eb757)))))
    (br 136
    (br 113
    (pk 3 6 0x4e9de0b5a70d8afd)
    (br 149
    (br 168
    (pk 9 27 0x289cc9717e3b19f096c6e1f053756943fd4e8166f0b8f8623bd877ce00aaee1edb2d837a743e7b50facc57def92e0f779befdc5d88f6fa3b8c4b5ecdfc21acb86b26eb1edde3b877622ecf24d9f5976e1cef0f012c53f26c73176e74705d968da915ba1f6112261094ba4e6f326f0481f85aa30adcd9ae34775b0b6125916e2ee70262a5d0fc7bc107c1386169bfeae1ddd2efd3eb0d37da7e693a5e636b1148fdd3df6df8e4262398f1abddc1750d824b0c5dc5f9ecb69bdb744a296f89ff0edf477fe9458bce2e7f55e310f3e9c6756471f6e61b1171d721a2d3bcda3761512afe678fbfa9d150fb3e78e4b2c9fa172d9ccefd7e0d405aeee059336d3fe6dfe8dd116f9f42cfd0df6ccfb6d04e4db761f15673b3e90e17eb3b969e16e1e609098eece7ede9364b3167d5e079d275e38c262ee7db2862cf92dc6591b5cedb0d2d773c936c103b986b2769)
    (br 160
    (pk 7 17 0x2d288b9dafd60e9ce8eed39dfcafcd8157c7b61fd03d3e5a5cee6629f60ac436b1576eb231e9ee7151bb620e03b983de6d6eb80ac622ee049b54b97972fe2dd7e07852ad434dec5c95de1dd648ea204027303b8ae4c5afd349ff1df430128e77039643dd67f5b)
    (br 159
    (pk 7 23 0x7702f5df60302cdd2e6f97e3be3a2d29b03cf6fe9405b9a5cf28d87d37b1717ea2fb5a7e137dced71df0929ff140f3beec3efb339ff22ec5d725f7f27dfa9bd5ee7275dc10d6dce777eabdef0b515a40ea883d658a0fa7708101716e740af4fa3ea3abca79cdb7afc4d3dc528b4dcea82daea1b1)
    (pk 9 25 0x9be740eebcd74f60bb5ef679cc0f0b62ea22ca8da55efd0e784cd5b05b85a8bb86e755895fafd698e3bef887edf2f01b5c7bc2bbc0b84b24ad7e2df6e3b74de2fc779c63bf883db8e3bc63bb85f879bb13474a2973d8e5b5f7a112d227c0aee9d7eb1239fdaff3c3f87a755e77e085e3b85b916eb814fd67fda696bf239ff0fa82d77a458bb3e1390fdc3b6a75e091fd4c39fdafcc177b543edc3b1775cb5dd3dc40677efc0bcdc9467b6e3de6b8bdfea67b08bdf72e395faa7ae276bb1354242ce1b193a6783f040e29be09f5a705bfcf18c6c6393c77ff54c19bc1bdedf14764a9145fb6d9b58c4fad86f38730b98ad2fd5ea867fd82d7e5eacabc6296e2a2e736837596d24eb7776075123951ae0e91c3eee05e6c0605ad03d28ee7bdf0beff8e9838a3fcbb7666ceec50912eee6287da45bd7e03fedd6176a1b5dbec47b3b956f7a1116dc81c03e73544bd7ee27d1b454e1c2d263d90c347bdf02d6c9428e7e303c953e593b9bf378ee3eef03c9f0ff8483ab44a1fc4ee716d6ab488fafc8fc1733e741ff7bdba5c034bbd8276281c3))))
    (pk 9 36 0xa5ddbb211db073c1d01b5cb52607736683c56398d31c5e3b9ae12ac95c58620c08a46bf29cf71b7c3508a09563b1785d9d51aa4c94feeb5c81dc58620815b0e6822792daed35ebf4fe0ebad720771252c9d501292d3701787b5fe78a4bf1aa4cbe075c8ee6e4dbacff8495aee1cb5012cd16db9d55051f5de0178cef1f3cf2bf5ccf7788b9dfb63be22051a8bd85aedb522ce31071060f1c387b3949b813c8777088a597cc5dcfa317781d5e9a77dcc9d05554ef6fa512a75556b956376f906a2b95e81cefc1105fdd6fd010d5ae2229b1b7317701d777973304e77337041b9ad6bf3abef0e69b6fabd29690220ceeef18bf8f7fab23bce31e55ec4aaeb85b5e0ee21dec55f4403bbe692ab3a3ba0dafc41be97cfb3be103cee6e13ee2791e6c4affb4d29d0797c833ea0b98ef7f0147c50379de2da51aae5c40e97739195)))
    chunk_37))))
  have chunk_39 : ClosedState (140 - 8) 279 (0x40000980200000000000000000000000000000, 0x40018001000008208000000000000000000000000) :=
    (br 153
    (pk 0 0 0x0)
    (br 138
    (br 154
    (pk 8 37 0x2e77e0ba22532d1d80b7df2d70becc4acebd0afb5b62d97c07d49255ee428f2317e264d8f4fe0a0f321019231edadd5eb7e0a5a8837b29e5a31c516d7db36218dc05ba422b7925c8fb1d7744c53c63b6fe0f91b74a7b2ec1964bbacaf720d1321da832e3f6daf8563c25edbd566467f6e9ddb559fd1b5598ac3ef576d2ca3cb41d1efe94cbe95fb1d312d56f05a711a2e2de2add21237722f44acf6e2bd05c8e5b61366c4331c76f9538f454bedfa4966b405db45b136f9091b6c9b0260a8f3f917793f43b92b32d516b9e64c1899cf290ecf6eb98b64bb96a5f44513056fa9dee428f49919fcb3d618a8b3521dd6e6a197c765a3b77a8b5c5598360bb6d1e3d6f82be4fe93212344f8c0ba8757)
    (br 167
    (pk 5 20 0x575d4eb90d96be6558ac0494349d7b4944cfefd3b97d5ec5)
    (br 88
    (pk 5 24 0x44d8af8e7299483731576abcee622f58c089b8acb4f96395f24842b6639dcb7cb27f)
    (br 119
    (pk 6 22 0xa8b3b4f065f8a0376b5cdccfa38ffca9a5eea2adfd60bb891ee60e40a7e62bd714b2754cc54a298225a4fe0b92f8ce3b9)
    (pk 9 34 0x15d735ddcfeaaa8a3645cb23d02f28dca44ed5404b9774dee1c567b01739b80df655bde930d76a74b5ca53af0cc93ca3c5e494a57a2769089efc37477bc167ae10dd6a48571d7cddc341adff1924ce1a5a94af59f6a4c15924a9173244feddb4b563ab35cdbc48789abd4d1e12efcb506f49bd59ec237e94ec172d7cce38f1b86e7dbb91789a870ab7f111eabcc367691f3312d9f1cca4ca65aaf1ea8e55c68f59ce92692c29d7c9681d7028aa4c069d2dafb0d72b9dda4a432e497f5ccaf25275ca419d40a7eed26c9ddb58cb48b8979cdb2b5142b1e3ac5eb66e4ea98eb6936ef49da702b58d4edbebd75e92a595eeb0b8b744af3d7a96408bf7dc57813df5d084b7195e043cbed28b537758b538e1bc4cc3f1a75d7b6ddb4e32d44b89968ad43a22afb4eb8efc38af7707f5cab22720d69b312c94a35e7a0dc7dcae1dd2cf71abcc675fae67fc50d7a2931da3c43252d59abed2923d2bc4aa181548fd668992c79b1d12d5417ae21be78c4d325556b9486a8acd132d5b3fe12c6c652905be45e1f1510ede6ef68258a9d1d62282c6e0ba51975c5bd642a649ab8113a9fdfa59df)))))
    (br 98
    (pk 0 0 0x0)
    (br 167
    (pk 0 0 0x0)
    (br 136
    (br 149
    (br 160
    (pk 7 23 0x24bfbf9882b76b2b9cb93d02e07693a94cd7af02e43016bdbb013f94f62fda5a47b1e513f9502c0bb16d2757694dbb256da5a5d65a5fdda074869a4b5888c524ea5a7ac54365f37653a6c541b57a7ceb492f9fd45551e8a93688ad9eafd26dcc7f2fa224d809561f2ab72a2ef)
    (br 174
    (pk 8 28 0x6fe0abd457a39b3ba51c51cf6f8adae57b9f68ed471545c96152bcf3258ad4cdf1f1afbe4b150b4445a417f136af2f40cca4e896042b248bbecd76f1e8dc47059fdf44727c7a9d7485ff38cab7a3c961ea2e418ae1985240482e925b9d113fb0c8b85c218ff5eb237cfbf65a3e99012ca74960adde285ac5af6fa75270536d444175bdbbaa8c5209d527f745eaa8dd1b1f45ff66185829b6a22ddbfe1a4562f320d7bb49f1db8863d1945465ead71788f55629f415bb46c3e3736d446e4c507f9c04034166c030a75459d71069c20b5b0c5f86cc54ec93156806c54f9ae417309e7b6ed1149b5c143e3749aada4c55543e92ef)
    (pk 9 33 0x1391f7e4cea8dc5f2fd45da63b76eb358860a5781969c21d409d791f96ab78e382e6b1bbaf5ccf0feb584f663c99ad1b6bbadda5f05b907fdfb4a586ec2564ea8926bfde5c9554ebf812bcbc2fcb2ef00a8e29be470fe6e475cb772621b5d04f780cb4955af017f209df433c7194316eb3e4ca67926ddaeb516291c67c9b59268b9ef3d2f8932a754823d052daf39df5ff3ec556d23bff46b3a967345cd1792d2fa5f14557430effd09cb9470275a5171febf154e2d23a08368f2d25b3a5785eb51b2cad25a7144ba1a8a5cc784fdf01a775c9d730ebb4b75686d418bcce4b51358367fc14ab3aafb2bea30f7d8b9ac43018bf5115bdec20bf0bf5c3a75ef15b9d8693ae8880b1482ed4f8d627408bf1ba4e27b3d553d8ee4deaf7b0895fefeb81e3c9814b218bc2cd72c8c77d44f7b5cc14b158fe4b927cf0cd6492a3c715ad9d275243a1506cf44442df336d153f9ad7c3d45c6b4953b5dde632b34820dd7946e4b4a8675d7a88524964833cbecc767ae54403be0a45c54ceafc224e048366d45f663b3c567b6157b0c0bc95ca7c66c97300abc37925e32386eb1bd54ef1f)))
    (br 159
    (pk 9 30 0x6ed5e522dc7dd5a78f694338a03ba4adb2397cab0f894a6e4ea32a864f8da7906adb3eb32f86bf87c9b7a8343d817fe2255935f6dbb16ef4c6bc4a021afa37dec34c834651700e28798ff8aef30c79851ee63775e0d8697da113bdfa73629aad1d54e0fdc93f449386807141bb49c54e3760b143ca9c3a6b04e32c566b3e067427ad3ce24516a5629d6bc9f479adbb0d2c896a8dae44b6912a5969d71f5693713eef06f69ea43fee92d387357a5292f9d4b5129deeb2fd38f87dc98cb176443eeb62b75bb739498a9c53725ad7b5c6e4b479b42da3c374b59569fbe16eaf0ca4fa9cb6af4a6b096258f19df35be6b4f6444896a373fa38b64747c9cec90b262c97f16e9caf025f29d3e7392868f63fe2812f8969f06e69b689f88a9c5fcd9691bc96b2bdb68b82e0d8f0d465ccb486c7f0d2d5bdd2ed6eb15d3c348ca7fd1b10ca47992d434796a844ab5c8dd1dd5)
    (br 151
    (pk 7 21 0xcdb87554aaa958d9eeb1ad5eb486ceb4994e18523e618db97bc29732f308181b219acfa8f5397effcc3a557491733bde73158bddadd62eef0bcc30d913b3645c832c937d554492a4353afe11df36fe158c437135fa8b90a329d5a55eabb0ac62f49c5)
    (br 161
    (pk 9 35 0x2d6b0e68e8db7476b7bdea79d738917dc9b7ca65245d2854367be1113eb512be93a650ab4ff4bed3a02245be537bc8476092d04f197d94c99ed9e639e49b11f7e8a2d04c5e958a0bdd294df9d113e298b9765f1e6cd711454bda6d95b998a2a84ce93da9df6536e948bc67df11cab7615730dd79bee202ed21619f582fd3994c78299db151c6bcd645ef194048b8acea5f7e9f52c6e2399c6eed4ed0c06856162e638aa36aab5e4c488954b150891729834dcbe5a92ee402f2678e45d9f73a55bcd5422bd3a9694dbe5f122a750c1b13ffa32ae496db47d1ad28a96bf53b691681b4b110d525b8a9129553a4c56293b7bcab1acdcbe5b2d298d711128de747c1afd6297dbe06c56d29d25f581b251535094b4769a7a7ee71901b5bc4476aa9db75e23e4426d1ca8e294c5f46e0b7fd01bb4c6ccfa192ccf45cbe50e758afe3fe23d3e0fad1dbb874def783e5edf07e865cbdeabfd13e6d0162e27d09574b13e944acdb9bb4cf250ede5f4fd3516a2e3ee28caef)
    (pk 8 28 0x473ed4a364db8a2211eaec3f6b14ac9ce1605ed4a259286c06d6cd46b5583c7018aad22edfc25f1eb6c6d291f0a713bb4b4bef67783cdde1bfa7eb387fc9f1ded7eaaf39cc8f50a1ba102d55ef0bcdeca6558faef6fa51f4036b5a6e948ef4a638d45b55b933c8efd7bd72426cf8d417554eaf525bf879055eb5ad2c13394dc6aee1c6b2fc77ad2ad852b7d553d8d70c3885194a7f1bbd58bbacf60361b1e298662b76b555d753857e19ea1496d6aab5c6a1a92c06df3fb3c9f1962733ad85a3496a51e0b0f8d7ef49d8485691b8ec1b023f9ac56745a019f6a448b870d26396aaa95d69d2f0ab2da67b9b762dc5cc75cb0c04ff8a0db7c760d218fe6e0d5b1aa9dd5)))))
    (pk 0 0 0x0))))))
  have chunk_40 : ClosedState (140 - 8) 279 (0x40040980000000000000000000000000000000, 0x40418001000208208000000000000000000000000) :=
    (br 166
    (br 102
    (pk 8 28 0xce14fca69bcd513db6cf312c81b8a5ab08ed130423134b76df517a5d242f1a62023163d6a7ee647a112f7e2db306825da5917167abc7c34b7148f27967853f371457cd444f478d31679ed66c4e5a8fb094b852971ba5b8d130df5019f6c3812c41a48e5b1b6789f8a422581289b88d31211af1af13812a5136447d9e5a97018d66e25f1758121b00d1c09c2644d8e29aa6292d6a0d43c381793c34768db09b3c85131f2380c2f13fd59157fbd8506ae3a54559bed6114db5d638ec883c0fa0b7eb1fbd1106ad06eaeaf29c981b2a49614de62a27dc99096ad3515866afdcc52b23)
    (br 120
    (pk 6 21 0x1254507b7e2b7e89bac8c1d0d49356b36b00cec6b29ad71b4c47c4c8c0636a9d2585046b495b082b51728a922a6adda4db6ee41b)
    (br 92
    (pk 6 24 0x30fd6b22b3ab897247ad331105248492b58649d980d43a29f3eb1f333d5d431eb4cea790dc512e7c1b4e1e52a9945898f2b247692ae1a5969b3e534fc56460e5b16ebc557277)
    (br 98
    (pk 6 22 0x11d149c415a623ae8adef24a4157bad2c84ca7bb41e209e65a3cdc8a854a59c4ac5cc5a9b2d2b2315296de8e7a607)
    (br 72
    (pk 8 24 0x3cd5c8c8bb4d4e0a9e6aea7eb7488f4502e474a7bde88fce0783943593a85193a26bdedaa1c65539654c7a34f8869cf91dd6bd3a8554a9e89a69b3179cb25333844dcc6b0c1e5945c7a5e8380fd23983db6751e904b2c4898627904eb1a50dc51d957c2f712b6c1a8ba2655cca0bacc0d3a6f2528244d4c54a2c93397a16ad36158c35b62b608252baf147689ace4e3db48948ba36b1cda6b6b9)
    (pk 9 28 0x981eb30d7ba4d9e6ac4be9e93aaab9af2350dda5a8f51447a36cfbe61e6357312965b7db7ca40f2a9bdf2eb6b2bd1c6b49dca86e657a6c7fc5494858a7505949ab23d31ccf445cf7ab836b27581322e42473fe751954c5b7a02f7a2b23155cb4ca60d838822cf082f1a826aa37ff8ad8689b4cea612086e35498a20d5c161b1ac3587fef13c398ddf9455a8e72649d8b63089a9e8b5713cf6df15be65346d26b413cc5323b4986d4e1a03679683545a2a0b1750ef99489f8a1a59e8db599ceb7518c9c89d3882b3571e95745d5e55c52971367b170182d5f44041bce49d4c5620b13d56a591065c0e0cc4f7e3d035e48f036ce7946c76e1a5ac359b836a6a18f318f49645abacb41d5e3dc5731f12c28b44ca5d4f27461baae541f698b77cb516a76e16e09eb5c3f07e285f84cc49930e198ec898b630198af745150d1ea9c0906c0ea71e9894d9f193d89e2b6136477eaf499196528127d85f4524f86a7c2f5211eb7e619523f70c94549a9c8e827549d228eca62099f098aafbd1cfde49a9d68d6c5126d6c45ababd298a0e2cf095239369))))))
    (br 178
    (br 120
    (pk 6 21 0x4b8a03c9356b35131746df9f513296b1e62f1653193a26256acb61ee2f1e356899d4b26eed2f91701b4c1b)
    (br 88
    (pk 4 7 0x18a882d27259fb8ae6e3)
    (br 110
    (pk 7 33 0x3a55a022b7abe6f7b6db52f4694dce0abaafd2be6c26a8af3ec5a78a07dfe262d933384962973dd23d34dab2c92c6acaaccc5df927c31db52b1435cc0fb69b7f6d58c0ec5d84cab498bcc5e8455e3296d05a36b0c9696d4b886377c8ca89aaadbdd05)
    (br 107
    (pk 5 14 0x1cc73cd4796b695af38ad289545cdc78a5a7e4a1caba57f12e18348517156b2331)
    (br 92
    (pk 5 15 0xc6ae2a033abe4c553769fcb606ef47a5a41cb27d23)
    (br 94
    (pk 9 40 0x3d5da2f47a15adf8b65d8470e7d4767e3ac2697027d5ef17b0b7e53f6dd96f3e9e3c6d08be65bfe4b68b5558ca44fac0492d1434b516a53f63e0fb7e04cedf14424a7625af0097d5a43513578b56b8a4305ee22796a4b8ac2dfbb488a75578cadd10ca416933759d5ca27b58d84d26a731530558fa4d14434b1e88e62c2dfa2e5bd64924a0c54c4329b48f45a9f5d6b7d5d84c011f7cd6f7ab3bdf8a7a9c51f571a12ed25323fc98ae70b9f2478f8bdd655c5e02e2076ebde371dbaddb273396cfa76d5316b6a3b598867b0394c5ec24add1a93316be88178fbac8ec5c12f981d5e938a02e9df8f589a2ee649ca8b1a52268b9ecb21a427f62e18f9c9d196631c328808672dcfb09ade0096d168a52afd7a3d29759277cca5d6eac1c85f213cf64b6fd2e02219d5d2f994acdf2ebab82afd2da4ea61a2b3217cc7aeb74be7d45e16da5f63b77cc5e52753ad842e1ca4e6ab3ccec2f7be6fa2ae0f6f01c86e23d7f1fca56714632612d4ee73ea5d8495865993b89699c851945bf2a1b)
    (pk 7 25 0x933382194c8e535e07514fa612a6186c7aa7b48ebc51a57ed92528afc57bc76b7c9cfa3db491e1b31498a86434ab05c6f5576b17299282e895e39c7ad00755b0da54e2a8c46c31e965084bc5618ade87d4a9a58b82c84655bd45479d4171b81c1b096be8ad81fc50149b75435996b6d5751555f246df82ec21a89a49ab1eade477f)))))))
    (br 100
    (pk 9 36 0x15b145201168faa6268bb15243d42194998d5473591cfdcfbc324ff492939176290a8a511728b0d6de8f20ee3b924ed2055ab09a378ec6345ca2183d5561a4bdcc549514a7fca32636bf64e4d964fa4124f7a1cc737767d7a5385176d8197345c8fd2586bd5b186c5fa0ee34b24b0c4b3a799158ca3cdc6e774d5484732c86a5117bd1cc1d8e23f9d19f4c315045a7ed483d631e415d6c8936645d4ae38780c7c37f78ab297ccd6036eb8c59e69b83c9b1a75904b56eefcc5613ec098f288324a1eaa18b43b7ff692a3ee36eb49ad2ea23922e03050de2650fca39d541d311077edb932d2952dda11d2cd6b3079cdf44a92326189b1cb486ae11d69298edca49ceb996c06e1d3787dea52c5c6feae45c0af43473a20bfc3494a422dc9db6544af722e07a090acd188982dfd81314db05d3f7d9adea9bcdd8b9895b9e585bb132381f3d677ed4a08820db31e6f558c725b23878b7ef274f27b1c86a13ec61050283ca7defc545324c54b571e41dc6460ddf3679ab15252f812306e0a2458ea112adbfabb097c54b52dab929b748db7cb262b554d3c37f)
    (br 94
    (br 196
    (br 102
    (pk 8 25 0x18401ab80468dd7a55d8813ea5933a096789c841af733af4c416e57aefcd58b6267aaae3e1a61c66cdbf58d2ecf11ca4dc1ff90bc080da5be66f34cb54913d137cfbc53ca4216f89be62f4b887575a0df7c5004687cb4169289c99692b1858a5ef90d6e95b9c1b1713da0a4dca227696161349b75ca6e0b06efeae44d26976fdba370d711782d666489b898a351b49bdeb40dac9ab03497c915bf804a8e7865f)
    (pk 9 32 0x31d32f9179bdd6f362e1a44317b944a6ad13b0cbe4b009b8122c379732d1b8f408b94d597deb2639905176d83b7c561317d4f66ad5726cc4ca0088c64e4143f2db0a4b6c9b22e95ba7b5a8f2c20b29039ecd5a496afd095278662edb27104b7d467dd2fb6dfc7eb9965caf539509ab06d572a1ab4add497bc55bf3dec5264d91753959f314e4dca6ea96d91717f584b84f66ad258e3164ee37a1fd2be5262f7598e524239953d98b2715be63e08efd3991704816eb0a09ff156da36595e81139d8714d59db51b938d1ab55f8c4131721146e7746c047e6a2b763e1a1a5861ec08691dbb7eb1bd57b2606e2b0cfe63ca9201dd71843eac73d42c45c075a672598afe41105880e655e8b41175ad2a626185cc2b252744f0cf64261f712cde5a616290de9276fdd6ab836fea24110fa8847c2d4989aae9383693156e8adee97f917e130c29766c7cb21a5a3988feda76d27d5cd5193d969f25040dc9dea06f7e2b7597b1d31d636ebe4614110d692d5261790582f1bc61bb62e3f8ab5619579303692672ae5b3))
    (pk 8 33 0x169f5289cf152712bfc5c27f314c552bd6fd2e5b40e1b0585a1f03c4cb2dfb150896d159fd2706dca85f22a927ca3034dc93e14a2cf16740da8afa6189483857af5513561f1ce491c98b32d1ac21f4b8bcc3fad428f3ebe4b6b75262a524b5702ec341b1ca36218f6978a68eb3cddb0998e21a3785bfabae41ab239fbcdcf2b182c0d992aeb1fa83f2730ad718adbaf91523492f24ebdf718928bfe1963a2e427d20d9ec33da74ab953fbf48c37044376ad245f25193fb1d2ac434ee2862e72f758cfec74ab10f164e6298bd6639ff10cfa31e75f2b7b8dba7949919fe1119d45474a20f33b14fd39dcadee34e9fcfa791fca82df3f317c3772948bc85171cbddfababf0227d76d7c919fd6d37e45df32361b14364e9581))
    (pk 8 40 0x2486106d63c523a2642f780d554de93015154f3a41b9ca6938621b0bed25304e0e906e262c9d1376d1618cfe9abe2b753f20dfd2ee549a8af41d53a26dbb36192dc4a693bb5647a44f4cc307127ebf707f1ff34b2a75e969a220c9883c1d5d637681cbfd6c3298d0bd170d587c0b0ca8be6ad66899177687cb20d82220a2603fa0107c36ed29bf482898f42e0849be2682a75540ef773834bfac55da3d6194cb2939ab22e0bad88bbb95728da49d0717c247ae9514548fd34b170598bfa5a588358a42647ee1c7985b91d37ad3867ec4c0da4e3d28836c5e8647e0b7483c55faa6ed11751771efd6fb2d384391fb835bcdf344c7a0aa1d86ed4994dfa177305f49a0acbde1f1e8a81d2706cb673b9372325)))))
  have chunk_41 : ClosedState (140 - 8) 279 (0x40020980000000000000000000000000000000, 0x48418051000208208000000000000000000000000) :=
    (br 114
    (br 157
    (br 109
    (pk 9 29 0x19335720bd8bfdbb4ce9d792adc633b8d7dca7540bf2d60117c294929d5058d01197563b571ddb43496ae33d96d6eb3d8b94b5c98214af2a3a7db36c5dcacf09c2fe1c714a0b2981cb6254b92668f9488673525c3928273705a8e48be04f2b9eb124f5462fcf62f6e92c04655a4dda443e28737eb1b5897c8d6641bfec120b0f0847c7ab97fe7b230d253ced8fb0a3ec7a3cfa993d956dd0566c76022db79f6c4e464fa14a3c9f47dfb0b3e651dbed42205e2e211d51f29b676d2873a3d3dbcb7544cd0ae32f330b67962ecf5a66d083e5b233207a8b882dfa5b71a499b3b62f266df69b634a63cf4f1e40f72194bd73ecc5c2908f3ae5a7127d97d498bf0e369725b496a294ed9d505bb8b4662d014acf00996981c52c5fd44b4492466b9d1d50fa10d16c9614328f2d49eb23cdc93ae05d6977334cd42e549233cb1705b8c02eef95fdf)
    (br 107
    (pk 8 31 0xb5acc587eed0d6e98efd4eb8d29d5268dc6b375343c4a1609d25f55b32e3df38dec1c990d1bb7dc6eb2f99c4a1e5e22707b8c6bcdd71e81db7c7a956cbe53c1c0fe27d98bd4c63d43ec617d098edf58c9bca6d85c9976ad98b5dc4b4949a5b45ef2a40fc51ae1b9af1479429bfecfe638947f1f330ce7e4d1357c43be2d53441085b5dc1a6ae463b61c2ad1629addc4a72c5d26fb65dbde4bb6e98ed75f556a914aadc7579887e339b022b138bf13c7656e8de0719b82320762e29158933c9)
    (pk 9 37 0x38e0e968aee0faccd05074ea376b48a4a7d9d98237059fcea1e37de59a652d8f2ce1d58f25512d9067a1ba767e6fa8ed9d7ae3d94b74ea82d1bc3e2f58c05d642cf3203ed2cde311fd9d517f458b86b9c83756f52d9453a755e4ab0129079d10a18ce418f5d6362e0263fccb6894cf456e9f6166ba2a88f7c138c87a967f770fb79a2fa1ddaff40f3bae436e896d0d777499c965bd729e09dfa7de21ad2b174fc7255b9dbeb1809440ab1ceae50b94038a4607ad03f74322f2df9059981d4fcf20f3a8b6768de955ce4b058bc6e8f4d0633d5f492e42f791d432f798e3b17b952453f145b41b587c4b3d71fb00a8ac6c51daf8b6fe2456b14f4556682c6d51717287d185bb93f94f9f8b67a9ea34c9291ef875ad9ea1e752591c0b773e60b755e5ba5a9dbbe370caac954667e9a7d9ce659a95412dfd707)))
    (br 166
    (br 109
    (pk 8 28 0x2fb62edb36e03c2c6ef9336f7fd8bdb5678b5c59a4b3da8ed8436b16a9bf528b57221a220c0345c71ed37171a11eb74168445ec5df333abcd229edff824d562476a28fdb04f718133591f475c59e376da58f94404d653317e34602eb90f7103c64b4958bbad437bbc9194cd651d211a6e83db6ed50dc6c5cdb0b12fab2d35bb8cdb9129192c3ca6250b0cd278ce349db31723a219f903c69adddcacfb69a88856c9625bb868f5add1384a663ba3094cd3b24775b508924c9c7263bb588faca1f061a05bc9c66ef9df)
    (pk 9 25 0xe25c8ec052e42c265ac49ac16dfa2711a23c3198f1213fea2773d2d29e2b9d3174e8ac641394f1ba58d50d1df8ad8834619d23a477720ce37515976fceed1c70ea9a4b6c5773283c67621d85b040f05a69e233b587bfb31a685b07b8a3d8a026dc3d42df9d2d26ae48d9a2b71f5a4894b91452eb762e044b8a91402765cbdc68e373d3c63ae52ec5d9e41e100ade15f39c5e4c562960f33b39cca45514638dc96cc51b29496125359f68c4b796fa74ea82ddcc23b0ea560434776b7df0ebbf44512b0d4bcfd8a07bad18e21e6ddbe3abbce8196e4836ffdb5a68387b1215509eae4cedd6296d6ec3d15a511a5bb8dc775a1a5b109949db31beddd2ef6844c762e27b75f20b1725666d08f8955b92e77c4b7c0bbfbc508736d53365e04f84b95238fdfb9c468ce9f85db0b123cf495b8aceb1ebd9906b15681f3ecc6df3ba4ce2b4965cadc4f338cc90efc5ffa89ec0e3d3bd3))
    (br 107
    (pk 6 28 0x18a1ddb6dd8df149a1f1139c9adba2fc4f611b4be8f1585b5a428fc1cd3558a25973b8b60e09cdb730cc5e4fb1484ee8f338f8725a972562f487607251bf1922d1bbeb97b83c63)
    (br 175
    (pk 9 30 0x6292a8831d83a31b8b59a4185d8276b71597fd43b1a234a0d7544629f727f92e30b5addc4dfbe4aa262e16235a2f2fb0534771ba91fc8dfadcee97517ab04a48d9a9635b3803eb7c51b94cbe0b17e03a592b894948c97198aeedf3f80e8f9c845f25b7c0f771b90949e8d51e9094b36971afdc1398b3f28c989e1a755263c21171413b5ba5d9e0925b891f9dca4a796a48681c8e743c97d2ec5c3fceb9027463915b7cc8cd1764ab24b467f43b07cdca251b482d6f3ea74a1dac790dc72be9733ee27687f9817be09d6b0a32e923bf7ecf65a5597df3178bec729157ba2f8f9c6163a9bbe24b4e9d74417edd76e69ed697c17be8c06743a599abfeef9a8a536f989e303ae4ef3f119fa0bdf3dcc89e3729514a4905949288c977d1bd9b678dd2e092b1ad6905a6f0f47ca5446d7543c9910fd186e6d4fc5371998667a7be24946895be85cc077f54e64a917fddb43e368cb7ccca64ea5710cdc92717277e666959d6ea972be06e6ade322b62edf3aae2d61ba933834e99d0cb5ae49d5f517cc5625df7312f18e632fa428f23cf4fe775b)
    (pk 8 30 0x61218edba7fca60e5687c1639a529e2e4ac2090f82cc4cd6933c90e64a6b933a3abaa71af927830ea673aad64aee7da4a692548ee4b8a29bf81416d273239d5c61f75b14165ffb17a74664acf038ddca756891e05a5f9134b48ec833bd125bf4c53767f39ce771dac65a2f4de0b3aacdd6e1cc563b92673bbe5b8e7b7a82a8e6c0ec1d1e5b256c5a62bb8dd9e5b49423a649cd1e4ae758cb484f6f5322362e07c0b8ba3071b82c4b7ab06d25a46f8a6b79f97c5bbe07a511bfa744664e5e308c1ddc46a5b68f2118c6884753dd2e2f66d3bf6931bb086b8f2da11a755f263b6cc48979f15f33157c3752773d)))))
    (br 149
    (br 160
    (pk 9 38 0x1e7f2f827739365901dfd8f5c9e4634e0a2fee6b3ee37ff528f13392c59bd13ea62e5fc3e0b04e3701b7c66cf94f444f2e300c43058bdbe3db15554f8e34705c09fc1ca31e01a7309e38525da4a20faf00ffaa2ade639d543198ca792fb8dd6af28e7c02cebd5a4b4d382725bb89b5a4a8777f3d3f47baa929692a630cf45eab631db1be513b96ac5f097d5ee2fd4f8674fbab8330bc824db99b47ee1cc775ade0aaab99ceaf67d7af526ceee1d4ee36db051e5b3980e5496347f335fd064747a690756f5dba7fc67dbc8277065f7691f87541879473ec1083a3ce3cb8c8de1e9662e6539dc1bfe3ace3259d507706c151715dae73ab175bc8e3b7a97cffa3f88946984a21f4e36ea35e0af158b6c1a51028d8ec12b78bdae47eaaac6954c2b262e753ad8c4fe4a5f2dbd4139e4ee0929e1a8f7107b6d3e6701fc69b18c07fd1283c0e46f1a5534aa829d605ca91cee4b2d3553396a04ebf726cb4a9b5c94a24bc251bd3ac54c65f711641718ff4318d1c7f4bee3299d567d5e59759eb6cb60cdf194f02b2a19ff555b647758683d3411)
    (br 156
    (pk 3 6 0x5555aef7255c811)
    (br 166
    (pk 7 23 0xb78dcc163b0e604a824ce019d538f55e59359368f31196280f9ae3c6af31065e39d2759aee3b8498a1e61c8f35b05c7171ecc8b29b044eb256088ee7dad1df0e7d8578a0d3e8abcb6c4ea77bc1e278c8ed9fb667004ac08b2ed1e675130ef7ba5cee37db1700aca692a9a7d8ab175959b39a9c0eaf05b37f42b318127346f022af1ea3dfa31a6962ecd058d1696463bd)
    (pk 9 34 0x12e32af3da4c16cd8f40ee25b194c753808ce8fe4dd55341e673e8089cb05db45715e3e7545f692e45a8ca8899929d4fbee519d28a7c9d09608da4b499d3e39473ed8e3543d7ef15db5eeb2c7e1a4fc78f2c5514ef101127cfeb63ebde9cb4a112e53e597592b173eb980440ba3f64d539d537144797483a7c0aa7fd8b8dd4e4b2c9f69a7f6b1e8089ee9f512bed2732509fb4998bcb4b5b173172ba74a810110a8aec57394cb6e2a72bcf4b48d719dcc73dd5ee3713fe0305aaa9d4f812e41d632d315289f7f0117549b3f0dd3c83c8ee29a9d1905059d549813f9dc573981d7db62c8c24f9d44f02e1c4d5b8a5549f13e5c4fd8d9b0c5e88074d7f2d714beeb35bb9c6ce1ad23b44b35e0a32e59c53389ef7b364a9a932b77a87c72b1b11aab632bd0d164a82c6bb482a9c763d39ef8a7b4b7c7aa263ac6aab153a07e50a3beed27cc4124d9b73a7d4d078113aacd82968ae3ec026edae2a6f579acc5c3a36756d2320b7bd266f8047c6e2b83d9b05058ca51796d4e2a730d2b1645a279dfedba32be65b46e045727d5ea1127cdf3d539eb6905abd9e930d1539fe84f8ae844becdb896d4fee63))))
    (br 109
    (br 122
    (pk 9 29 0x2aa2a322099efae931bbd49fa3965843b3ef916e268f0a9ef4bc744bdb1e78d8932b7807894ccf259ae34fb237068f2988d2e26219719f36c20ac5e96e2e34b88cc8a5eb8dd1366c0b943c1a4214cfb6c1744cce78eed6e98e52ee00995bd7c238996d5bd9a8f1512cfb230f01d703e4cd7259ddea0bcd866ab7cb941503551aeee942a465a561dd43d744d8e6b91b899b8977ee12bba98af791b92c96742a8f5caf8becd3b85a21951fdae4c71b5ef2ac72cf4b8ec4ba225fb91398b951ea05d2595a7d80a111bdc6a7e44cf43d52cfb8991d18050a5c43449df9944ecab610bc05555a9f8748781f73de014654ea6612e89d54804acfbf912c2a04dcf7e5b49697680cb487b882c7afd02f8c1a567bf594b957219f9668f263d1053ba6c4ba52370e44ecf20c1d6db8bacbeb966c9)
    (pk 9 37 0x12c477d769d5c40f0d31ed275464236bb5251317928adf24db6cc5d2fc4ce5b331ac2e0a99dc8eaa489af856bcb7abff40f7c9d525ae4be477bb94064a04dc1a983454dc5be273a5788653712f99c6e4a3ca4becb4eab746e1a4ab7bb4ced7be2980e475fae7065bdf267441eee31e54c543c790b6976b8bf49b49252fabcce9f351f4675a410d2dbaed23a8a41ae494b4eadb713346198c80a137fe442ea87d01253301ae4962b6fc91bf69523c8cfdce35a48d25c4ce793512cea25bded203445c5b65b1ab1c6b3ea6cf75f7eb5c6f9a7115eb13ace07074831ea268f0d255cb35c43db04cee962e072db3c552e2b2d3308c0e66057252df2bfddc69f1366b55089821a376816fd7ae4edc4536d02f9a6fa5113cd216b12d0c10e264a66b79f4e234f2320345faedd21c5602954ccd671efbdecf9068d1350c6d2ac765a42a3692fa7c57b173cbac663546a2908c97c565b847d520cdf4564b5c71d79d77))
    (br 122
    (pk 6 26 0x3dca879083eb23d058ecb447443cea53719f484fe9d294931d8a2b02db3b92463d72fbf513)
    (br 160
    (pk 7 30 0x2e40ed13f8cc0e26c93aaf75b20c96490226a6c494da75ca4c1471038cdb6aaa4e9811014f89fe74a01ed2a6309d1752d3d6515f2d210da5d6aa82e0208936473aac62b2fb7db6e310bf94ca80e7f53ac77a71a9c46025a9d55bfddd6b27b9e866f4df663b6c9646a202a727cb208d780eeefd)
    (br 94
    (pk 9 38 0x1240b36c3f6531bb349662a744c01fb6fac81cfd2b3f4ca0221e4daf4c7199f3ae5b6d9dd3a16f4eefbfa8776b745e373eae4e517b7443333389126d7ad73102210c3c37899dd343344cfe2a07056db7d3a7fdf344f211dbe0252a20e9a59ee2c53f82f295b71d37e86fbf9f5348cc929198bca861d8fc1399cf663e9a48aa13b91321628093545d51195944c69f09f35cc73ab905dce775e81f8c66c943bc5db5ea32529f2144f7c652272f924aae56f594e29b513be992411719be1de2608a4b4ed23f64e79443cfda728855dd9b678119ba27a81af22662a7231fda7be773cb6c66a26390ac8cf4ba7c43a63344c1eb2a9d467446230292565a4bd3e95373f4cfb9d719ba6cf20c9b2966cee89a891359611dd0b146e698799acdabd441e4f8113f7a38c091b15135e8ef45c1806e465490782225dfc57f4cd5388d65f5356816c0e9f6db7c86264d25a9d2b5d7a02776162b9c5463022b4918d008c4c66db69b5cf9df3d109187d25c0e0f519d5c86395b492dda6681ccdc4b9af4f8ed5a53e8d4e370c9e9ff025f6d965a6d7f7)
    (pk 9 38 0x1ef0fe3205ef754062f58d2e92c23372af4c41dee47dda558bcb5706aaa5c56e5615924fd913a7e3287f89878681fae31a68fb4d7d1c67d4da71081d248c63515c8691caa51fc70247af2995fd65f00c6463589d08bbcd44a87a225a32bb5c49b2997dc67f3e9dcc71599935136fabd3e3dccca6eb2397cddb601f1780e65eae50d76a689b4563159aeb4975930ec259545b6842a635b0c96f313fe0e5944df246c518c84cd28154b4fd7bacbeb4ce8f400b6fc4cc86968117c8cd794e889e4aca07330caea8172eb182bdd28c3a112627ca5c8110f249b8fea489d556c562d49194b8f485727b15eb9d4b97d5797c43d60f3134eb898e3715aaad70c399d6dc40e7f5cb5e4a5153eabcbeeb470b5aeb18ccbe2b5b056fd11256c9a5f3ee10db3f8e4556d28f719d71c8a9b6a228f53ae49f71bd45647045633e97cc6c53bad3a6fd)))))))
  have chunk_42 : ClosedState (140 - 8) 279 (0x40002980000000000000000000000000000000, 0x4841807100120a208000000000000000000000000) :=
    (br 114
    (br 153
    (pk 8 33 0x179b5b8c8e49ae934c7048ee6a511a8255515ad38a057b2866b16d754396a0f7194cbf3a7ea894d7a4a5147769fa0de28d49a5f2dfb8efc415ceaaa4ee283cfe4ed3b8cab5c8d5efca554f7b1bac4306d9843aa958e5ffbab66c376ac8a6693db6176f785664f61f02fd1bd3ac4b9c6c8a1a78c9aacd52295f0546c914e7b1a1f8f71a6a7dfa8a51b420bf1a06d32558d7b723b8fb9ca942ec833dd08155523b892bdbde121ca95495630fc8af722ab17a20a7f2fb3ea7106a7e13de1acad65e51eb2a9a3a56e9a7abcc3566e34ebff15850485db3e4186e1763241ed8a7a129c5d31eeb37ee16996605fbc996a0925210fb8deac5d701526fbf72eb4ca27b7ab357a62e28f7bc7627bf52f6607b15f36789e3b4b82d7d1b6134eaa774e8364d7d)
    (br 165
    (br 93
    (pk 8 42 0x7f37fb598099dc655886df2ea5dfd51dbeea36b4f7caaa0df7f5b82419175e99fd54530e09db637f4ccb876b92909eff73135cc8a571da44a7aeebe80fce04bf602b56137cc725abf3731dbe35975fc5abe868a71eb4bee71f25d4865a6569d0644a329151b7baaa4187c2b0d2914976d7517175a7add321314d128fe1fee41ca662b5b66a6b8d4c53a4d7734c677106f1b5ea1767fc173253719720ffdb8cf55d70e2103bd46ad3abf4745d4a773830915afb7cb8cd469bff38c19a4271f1d9f8f305b76d98a742895fad2d30d62776a75ef82c5cc4fa7730eb1e1)
    (br 107
    (pk 5 18 0x4beac5def5bd696bb12eac04025d1cc9377dcabbdf2a9ef229be649a2552c2b3)
    (br 113
    (pk 8 23 0xf812fab18d4960a8ae5297ade94f2873eacc352ae7c6b5ea0c7de72de7ebddba52f96bdb3f4f75ae736e7950c833ea1095746b7597f881b3ac5c3e7950f6c292406d7afa5ecec7b9c9d1ba86f97b9e4bab36798efbdb62eb5032ea9d256bb06f4da5143eaf9ac7cef9f2d65b46e120f17d1f88fd6a50e7d6dc6b2fee85f9a7b56f0d63e93ae5bdae963c1c6b7c9f3d64d2f574433e795ce2efe8d61e52db7f23cbe9724bfb6c9a21b95ae52ce2e97cea4ead29ee776b95b66be31741f495eb8daca6d223799dfd6f2135)
    (pk 9 40 0x3dc769a9aadfa197997cfec20a6b2afdf3624bb1ddb71ff7521d22b9ca4b4b9d72a78a1e0b9c3a2d368b7891542d484c6f46d616e9ac273de64356bb74d56117ecf2afcadc87ec4effd890d3db536ee74d3c9779f11c0af88fe12f56fbb9ff6d5b8eafc7756b49eab935e08d653ce53c77645f27fc177db5d737ae9ec42483b1eb7bc361fc1d72777d1697cd65b59edf644a6d76d4976cfb9de8efe97a5b3f02468b5341cebe7563be688bb5720f008ebea728290968d3de8a0261abd2192888366e5aad250cd7c38d7d6f9554a4b48c26d6ea35fe8d7455bc375cbf5f3297c95c375ab741b1f3ed4396aeb0b9d61af20c7eb1bb0be8fbf3be7e9cf72942f9bbd1d5a56f2d5de6a291cfb32832fd87bac5f3ab3fc4cfe10e3149bd17fb5f26a250dceab5431aeb83b6ca71e73bd4e9ee764525c3a37ba57a7efa91d9f48e9139ff6235afbde1a369346a774fd17005ea1b290572934bedd47b389a0dcd4b648c83a0a5d35ae435cac14797f8c0a2b2d7ea0c5ec79e4be844baf91f2c535c6679d))))
    (br 171
    (pk 9 34 0x35dee36a12353f59129b04ebee2fa39ee340fead4492fedf499eca4354a32d7248c4b55b0ddff3cd7aabd41c0735c7ba23e4a5cd14a5553aff4be5d31dbe25c1e5c97e8984bf073d9aa3b56ab79e5d253dfaee6a11cd46e0ac8c912a92abacbe6af474a7b1297f03b3f24d8b8d03a5b4d422ed496457d53558b8c8ddbe0bb0ad22fdfa510d43d917f3dd25ac07dcbb435926394af863c90a7db7cb6941ca71e3d96dee0a831df8c537e934b6924a75bfbead01fb93fbd59a0a7db096d298c94bab74b3cfebe350771fc9ce77db1f25f07bb544799edd591d7230a8a8f46d1c69266af50d79efe0ecfb8c3577bd14bdd9c23c36892da4a456236c648b7dc5afa2d5b2f829eeed5546a976bfea2e01d29da9b3a0b5ee7b638dd6f2d47d26078d2eb7c1a8ecd1d5347992bab03acecf514a5557eb6dc6b489af99d1ee124dd736cd6ae1dae1cbe6a1ee4f5ca43e7b9ec6908bf85fc1c34495f2db347565738241a670a2b09bf33a14dcc9d3)
    (br 164
    (pk 7 24 0xa3ae35c1075a7b1d808ac354b8402ba2eb5fab18ed4a2b62ebe8c23e63b58020e1d0d57ac89754525e52881ebd7ea89770bde2b5f168d5d5b95cee25b3d8ac0436ab82daeb5c6e3546f5a5598e61db505e980ca651be8a455a9a2687d5e67b04b5bb9def74a3c1b756ab9f57ace92b3)
    (br 177
    (pk 9 31 0x299d43e353fae41a82b9582c51f4e554b5eae566c8e2d705be0abd74f1dc2df2c4d4d63fe6ed691d3a97d70112a923c163436ebd7ca917e8dcd4a4d6024a3e0e03bd8efc614c35bd3f98e376f8da0e77719acf9522dcd1c66b4359869eed21dcd5aeb3158094a4c4f5559afd0fa550d26ae54ee3cf8a5adcb51ee926bad9ae541838f04d5635a7f72810e0a41b5b97cee4557cba7a2e2d34e773f808ecf65f59b957a8f67172c67e009747f0b7c8ae4a0fc10b7068a1ada4656335cb4c6c0be511d695a4a9d268bed7adc9d2756f18f55ac5cbef601250a7d82cfecf3105770c4b4166a3e02f5cff9fdca077c974643e4a3a95d483a83adcfd137df47b729f3489f20d26a0a523557a85d948a50f9ed9ce5090ec1c25f5cd1379a8ad8949ad2c5d663735949064555a245a21d148a8969d8bfd3c3e278273ea712bf5bae169f55a6d19d3)
    (pk 9 31 0x68d3f50177f7ae9a0b94cbeb5ca4eaaa14e52d4a02e981dfc3e3fad3f2050d0748e2187cc5f346d84cd559b776a599af3af64ebe9ae6a77064797d415727b02308ab49fd9767746cc52287c6a14d8aaed4de1f42262d6e6ba52abca6bbb409ef393f8cfab2ed6b9d6a00aabea560b5e55af782853f54a5f01f9d8b989f5693d9d5d987d9f3b97f452416bafef2d84a2da26a4dd6e422febd16e7b8c3545cebdd13c5635e1162e2b7bc9a7f67a9c24076b0a7d75bfa18ad3fe535eb22e31598ecf05b7c29445b7bc8bad2d75e9a8ac4f73bb8b435077c9acfecf0d9697d1f696747bcd5d2c5d9efb55589dfa0d89edd04a360af637fad691bd55bacd82cfa5d359dd3a6fa6b16b86afb7e82b227b5c9690db3c03b10b3fa52744a17ef00e03c7ba44f644a67d05a74ba6ab16fb5d9eddb28941b1f2360dd0c1aa11253b5a317e8c1634e1af1be6915ef269dcb68bc905fad2b6cc26d98d496ae2e8d462e9d623ba9dc5baf7a773e4925ec156623d5d9c1dc91b8ca86f79170759b10d630f8d4699e04bf2e49926cdbe7ca496a68b75d37becbd1f19a64feb4968172a9))))))
    (br 102
    (br 119
    (pk 9 28 0x7a0766ccea7758db98955a75c2a767f1588dff26b8d6df2b075d77a10f342b2459b33b3cb4955552422155e0ac97e4cecf07abc9bc2c12eb66dea26abc56aa28ead3ae3c4d37134bcc7e51dc2b5af97288de1db3b1525542948a58da6be69eecf0bde16ced26bedbe555befe1537bd14c969c63839bf1e3b52eb856d77db7ca77d59231e110a57a21fca366382b3df6373de1134762ab49205a6b36f96fbadadcbcaa9c3abe48c56daeabb384dd7f50ddae5d1d886b19ec1456cf6fad233ef971fd69025940a6ba29ef927718ad749263c8f3d3cb5c4b2f1e548a5742d30549e9b608719f087af8e2b6d4db9ca527971bab7bcfa596c77a149bd1435d5cc4123d75376de77168de4a6924c14b9e96a0a791580abe7f8a5a7827eeccb05ba2b9e4d60f583aedd0590d5e032cb8a0a2d89fef12e5b7bcbe3cc54a3b514ea97b18bf7fec4b6c97cd8ba7b2dac676c8a6f613b59b662ebc8bbd61ba68eeafcbb0de3653d5437312f25f5c05cb8ecba1e9bda41bc231e3b8bca8f661b18c828efec3dd8cbbd26eabf15485e29b331c6e611792e44b7ca63)
    (br 124
    (pk 9 38 0x19166d8a632aa436da36b189e2fc2ecf68de13d9cc5f56f82b095602f78c9b65b423bd3479698af4c53d0cf8ae3715e9089ea296cf631828aefe7eaf5b60242f7ac831a93f6aa546998f741d827075b68f7696cd302e2b3529bdca5f7bd8bf22ca5969d6e516104ef79f6d30260bd54ce6298a52598ae53d316cabd1693cc5b1a3ce3453098bf6c8a90aaf2e998ca4476b1bde5f075d27f7166c4f7a99cb23d6f85766b651315492cce8f6132292cbde4a31cb80ca97bcce90e7d3d28e9e282c63dd128b6aa54c212a9d9ea8a3d4825c545152adea756642a4f0f65db6590ad6deff93b4a3cbadc3048ee2e0f947c74b1b51ec4e8decdb5b99d5e6dd3f893e5218b4bf58c1da23d1531708cea45b322d84a5c4f022db4d66f6127f2b6a4447bd699ed84d84125ab8d0a682d2171c1c51fb265a824165b2d13cf6dd0d625c405ef15a9cac9)
    (pk 9 44 0xacf6f9a36c4b1d31b6a0913f3398c9ea1be45f91c96620ac64f708343c31ad5572c9569a51f500e442bfb0c7535ac16a19562bcba8a7731c1baedf03b1415adaae8d96a095783d8a84d70acafc2930d3d4dcabcb9ff6b6f8878c4bba558a6ccdd71908ddca97128eae34de24731189ee2a9c3fc7839aff62bad0ac2fe5197ab5cb24d956ab80be4ffa8663b7c0f551492908509ac4e5aa1869d5c455e2bece35e2ae925d5dae136f4da47b3988aea79228a69ec2f18caf6d83f944f3db7daef796a487fd578a9431f48b2a3842aa9aa292c295aec515de74c3fc962da44d07ad263d61c7ea4a9a559ae5eda8bf759ff05158ea28a68f75cf2eb5792bb457852e0b187945e179975945d719eca15278acebf2a73df7a922d07d6e554c295b7fa1474cb29afd7c8c7ab8c6fb5f)))
    (br 124
    (br 165
    (pk 8 28 0x108ae444456a588e3b0412a1dfb726396a7fc8e4d8a56835e4a60f1cebd6095a3c8aa3218d6b44ae5bc55a96b11f6c5a5345106306e68a3c1b73b6cc4b57abe46bd634f6c31d11e94d79457a06dd65632f7b6c1215d6aa2bf8432d4ff5714465b1a86f506c62513d26d8906d6be633a88360631257bd1b691f116b0f546bc1bd1471ac565a2ba914cb9735512bf1bdca7e845f331d88a88a6f1379e91cf795fb59440d5e344781b76b18369f8ae53cf2af0250e5a529f9fcc55ee9eaaf58d68f193caaa9bd8967b9d2e0e948099eae60a551920c6a53db60187abc32ce4dba7944f5d3a67afcbaa05aed84bdba6f31b5db55e6756aec4b3c052e3535456b9339498c9)
    (pk 9 33 0x3acc66b7f976d31c6a030592e355a3d2d4d6e7f1eb3cb5c1becea2b297f14fcbde4b90dde67c9d7d6e4c73ac0caa85809948c51171143d1a6b7324b9cfd66335b94bd8aa94bf9edadc6379932ccb4065568a476d9e416f931def0e8517da9b32e4d4cea1d9e032d4dc1eb3fe77c1a5a9b0fe03cf26dd2374dec5def7c87dea7b2d169e8b4acc72abbe3575475452637ca50a65c56f90b4d3031e9a886fb18c564a63863cf62f845a34f6b3192b8b42d07c13cbe1253525c3afb47966a59e292b6f8c869eff42d32ee8abd4f85ce31a98c4fd66d859a2aa18b21278e36abc356b4d89d8bbe5573d96a2b28e7a1067baa0b4998d8b87c546582df0d69b0bf4563f9ea93d96b58673d03a539e1f6696811645a4bfae73c9d462a66b758691c5a2b36d080d89cf1c6a6d83a6373be744472d67bf41b55d4ee72c82645168118c78a382a1ba5ef1d9d5ced6e358dbd0f6c4ecf66c0dd2e753b383762ef79e395c8ee774f30f48a8d5fa7a144cc9ba5ef26dfa3551457312d2d41218f76c5ecc2acf19f9f71ff3f446fe715cb54f3af6d23a54a602cd0759eabbde1ab369c9))
    (br 119
    (br 98
    (pk 7 22 0x1e9dac66a6b1ba53f963368243510fd4351f0dab435c5f08bf3aa184f4ea7f0fbd6c6eacb412eb59e28967e18c67b3678bf2d197b15972319ac6df5cbcea965c562ef506a5e7558afb6f94d45bd158631f35d64fec5ef3d87badc8bcb8092e6b7252da76d91792af)
    (br 153
    (pk 7 23 0x1eb855562ac6755e9d5059294936db1d9ed66614bb362fd349edf6b3079d57ae326cf42f65ccef9906f522eb33deb936528e371487573d262c6cd9bbad26f980d4908848eafbe5cb4f3b0f6cc833d87bee18f2f8ad64bbe98a0878a93527d20deaaaaccf6c263bf8373d62bec6a36aaa3e91dfd3f59baebc7b53)
    (pk 9 29 0x757a8ae5a6a8e58966c126a1ab8df3ea6b9b93622ea61aef86bee75b5b11fdea5cad26cef3eb6fa9d5eb25e8f4948bb7d5e6b3b159aea43fadaa8b57a520700fe41dcd1fdadd7af96f87ca4068f579d4a67d3685e312794ba41d0fa9d9f0984bf17292c215dae925bc6558dc8e3d6f886925eb962e6a4d972d653620be4b5ef42ff900647644fa2bb3d89365335abdea0b1eeb737d4815d85e3e276b757be60946cb453728f29a51d6c5ae3d1e3a3d544962c25667fbc29b167abc5e0335f3cb808fe7a8388e376fb174b874fdef07ddf078f01d7af9b6c041ea1ba49b3a94f5c9ff1835dd5b917be65b4c761158fb7cd67a3fa87ab837f5298bd82c22196b5c7a359940e52fb0f4ae1d537af0ea9b959aeafdf012e63d6f4a2e413abcf41bbf982c413abc1c5aa603b0e5ef187b3f0173a7f5bd5b55cb17bd5e8b82bbabceab9ae281f62be4eaaab117e52914129551bc6d57b6dce7b12785d6cef755d25efb3)))
    (br 149
    (pk 8 40 0x19e0d3d6834aeaa8ddbe0bc5d7ae3317c4e4d928bceea77bdd2e705cb26b7e8c4afa85b840c5e81d89d52286d9407093f46e7a7ded75c5fabc25fd03b7dd61aa1a8b221f058bc8bb36d7128257d561f8bdc3a910fb7c727559b7561a6ab5d4322eb43b079fca6e31ff048468906f504a8713c3e29a2e7718d3af4b27ea227a3f48ec54f3347aad2baaaa7478b78c3e751b41e771e917510b80da34b7d554a153bcbb12983c7b65c22ddb351ebae5af628a317513c3eaab7cd62fc3f22b1c39172864a45d856ba4f5fd309e9ef5c5fbe4762b57a5cc82b83e25c8b1c2754ebee1fd1c083b45c05ce01cbacaaa8f59c1881a36df3aa5a8c73c1c359b33c9)
    (br 94
    (pk 9 35 0x6291f5711fd604c78f85fb65320cffb8cee4716ad525158b537c516ba603dc80e1f9707f0ad1846eb5577ccaa9c2dc53d0c45e41aae873649bd00dec1b5c12dacf19c53cabf6dce9753a4c55be02ea8934aa45263058c21e98c43fd0266daeb1518878db8f63fb98bf267510c4531c7a474bb177cd69482e16e31ac619032ac435ce28c75b45b5e0faeabd46376d01e2b09b7db5026e337145479bb7c4371b09869789e2dc20b23c7547a62f7b3d6b13b762f66c5c86ad17862979bcc7fd5c658f6ac260b07c3509ef6707ef4645b843d27948c7ae12ae75dceaf1bc9972499b96a250d5a31516bcb682f5ac70b52d94abbde64525a7a1be294e58f14b5d5f7037755575ae724d482dfc5a10b17ea5756a77bc34f7e2b4c2dc573a9def570de37249249dff945c2fdeec5b3)
    (pk 8 28 0xc56f026c105dae8f36d0d347a20bbf517117a72be222d0e936bd3ad64c5579e8ad1317cc06a28da0ba3dceef31b8a906eb00b39088ea7b34cfbd34d738a1b90ac87b4e210e806c72b86409c5731d99446245d68b6483a2d1798e93d615cd5f31fa541d7394d9e1a92d3539f435af0329c5463fa6319d44f40935ff6cc739eb36eb05a8aaa625aea9446b8bb601abd9eb362d5c0315c7ab31b86dfd62a9)))))))
  have chunk_43 : ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x48018041000208208000000000000000000000000) :=
    (br 154
    (br 136
    (pk 0 0 0x0)
    (br 109
    (pk 0 0 0x0)
    (br 107
    (pk 8 50 0x14828ce85ba3b2d237e294a5531c6edf7b70796ad736eb59b555b51aeb45dacc526316bd99c762d421687528858a6a18e4c52aa9ed66936b8d463f9d1063192d0a1221294450c50a55b74febeb79b707be5f32d465262b16c6cf64a4456faaad7f501715ce6dafbd4b63b2db2b060f6c187ca57dbaf9be59b7ab7d556b9293e33cd316ae2927cb7178c560e480b0d1323152ca4e0326d2e8f31)
    (br 116
    (pk 0 0 0x0)
    (br 75
    (pk 6 28 0x9792e2a38a4b5e9fd4e5b3d80c1e02c32f852893c9a25d83d6edd2344c8d98dfaee25d459a624692fb57198f45527)
    (br 133
    (br 95
    (pk 0 0 0x0)
    (br 153
    (pk 6 15 0x2c6aab5d667f2f87c2ff7236a422efb8a62de85e9acf08baccc4f68f2d857b8bcbf448e03)
    (br 69
    (pk 9 39 0x5a3504a48380a9a544d4b6b5d556f8c8d6941ac1ee5f58bb6d7a7aa58bfee4de281f0571ffb512d8c862e3fce5a7f1d83673bfe5b0a2ddf1683ff642357cbe662efa362fd3796d9b1dc924de98b552f75cc552d6e1459fc5075add2497655be53796d6257acd6badedab363b291f21f7071ba7f7c8ae5b072eb89063b29b6d2ebd514a0ff438cbb545bef95559b6b8b508ed630774f16d948373b6cf7ad94d7af733725add6aa7718f903f582b832f94f3abf4a407cfb75ae3ec262e83a94a1ad475716b35f871ff6cfd4192fce1f6cb7a7d9ae296dc6cd66c762d414d5195d6e32fb5d0d5e5b8095a6b5397d1c47931575ee2bd4b523a69ee542f9ac3ae29087f91d4a168fb5bb8b6e62f681f096b5e8966f96e3147f7492d507c08b14c9cee9e5b6b74912a115c1b5a838a45b717ee2d730e6a906dab3662a11c8cb6c96bd17b5bfa89242b1b6a554c8e45f80feb2ddee5d01f894c972600fade365a4ba735ba4950aa6b8d887dcbc903cd526d7317dcb6e306c9b26818fa7ea5268bc6a476b72596c06bd3fa2e4b7b3)
    (br 113
    (pk 4 9 0x3ea6e2aaad7294992a865afd)
    (br 110
    (pk 7 27 0x2dcdbe692aaad45e03299aa4cff885fc7fdd374270724e7c0f53db612acb5b82a49dd2de86756d6e64fb4d1add565455a90d6b56094ca5ce09cabc524b5bd38541e32b95394dc5bbee60ba7948271da48f8541efa5d624b1eec517)
    (pk 9 34 0xee0f3ca22ed46c1232a749ba4d607b8ef5d3cfa257196daeaab5bbdd245162adfc659052d9a8d6db8578de079b4ea2517bdc1525f40977073e4211ac3cffbed282f773511cae0e3597d37b7527adc43eee3621aa6cd6e24c0ead42b2b75ea4b821c99dd08bc566b25620b56a85ea2785ca2aaeb737686b24728d9a48cb14129a5c8774ac49b2c9ff555eee30d8144ac41e307159e5cb14621e84752fdc46dc7c6d7bc2d5f1cdb943756e96c7650d0972f1cb97fccf9d43c3326210ed15a46f9c6262a9bd10b177b1555badc1aad3ec070f13db6c4a5c602588f94f17215edc1e520d49a84836d58b89b75bc6d13c3abd3db5bbb8b6ca62d8ceaf93fe5366dea36fce418ec72bd60b6a2b13c0b9ec48deb73178cb67b6686c3507d6b5d55293db75263b67fb8b974a4520c7c5c8b54a3a52c6ca5aef76eb1628dab136bde46d8adf7ba86cf668f9ec1c7f4d18f1b6e48cf927d7aaaa35c1ca4ba5b718241b5af7a7009f55eb3eeb67a498e0f7bb5bbdedd07cc4eab78c42714a4fe0e2da7719357c3503792eb43a20d7d172494d9cb718bd566960ae2fd1493db8c2f770af431b4b60e216b7bd5995))))))
    (pk 0 0 0x0)))))))
    (br 136
    (br 102
    (br 149
    (pk 8 30 0x249691f71c31d8c22b04f63733968df1993fa495f5bc06541f2f2d25f96cb26fb98575d9b0afa9fa2ea5bde2f0ba97ea35b6e3bad8f60e157ede8ce3e01e6a3cc159c22e9640efe03b09df7e02153bd112e54d71af0d5561326dd9b2eb345fb8d448f5b25cf435debf809cc691e9701aaadabd563398bf3d80b7f2701cba938bd45c55e737193f8a24a8b14042b8447974fa22ed3f9cd5515b0d9b25a5)
    (pk 9 34 0x67e49be6230f2662bec8e3c4bb17a59cfbfd05957b324cf324a110acc7c0621b99c7696993e07d552fb8b989f93310188727168118bb8f54e628bcd61e0b4eee78afd5931446b48259b1d82c3e2b7aacc5e033b8860f734b1bf272e1acd9866f169912ecc16e6628390b4deab187c1e7910c06eb08769010cec55a5a7be0b35b5dc59e0f599e4040621bad18f54e4fae8bafe07f0739ad2314b5d2f8bdb66b92ab9e4634e5949cee1a5403aea5c847a932305886d30aa57112e96af8639833d5f089654531f5381dd6779202d30863e4e7f712c86ad86b01a549c845e77538f41ad3eb4c95380cee5443248f9fcc55959bf6f46f80c9455cc9f69d137c6fc97e8ddcc162f061332476da82dcc8783237580c43316883d9b3b9464e7f6680a9d7bbf))
    (br 149
    (pk 8 25 0x4962cf24a8066a2d77c23f58d544fc8a33a2e49073ac3c97e703d652730b7c6355733acd777a207984364fa86df7381b9245ce693c445a616fc97f1be9f019cc687320e480d9e32f57e9170d512ca4e5f867ad32c13d99d243797754d74b9d5194966d630d22ea2aa9693e9425f53b9e806356102253f46a4b3d8b575be4a3d86d5c70d97048099c7f3b9f4f4b27ea2e41e18774f9cc04fe3d17fbf1edd603016113d9f3bacacf3591edb2c9fd8a483c3d4f81eeb35838eeeb67249ddcc4bce1ff7c0e0f39b5c0497de3ba2e0793e77253093e2fd9ecf8c80c56db279cd82627b4bb7e6ba2616f8feb415bb495dc5)
    (pk 9 30 0x7d49c06e37a868cf7d422d7c56981c3ca4ad58c5beaf7963e717af25a64374a154eeb2e89e0d8c81f08b58af569a9e5d5e7a9eaf221baceb92af06c0ec4ced662dc9dcfe35314086b33d5c296bc56986b6d18db1a939dd727f2581c9fdf98a0da10a5d78a1f49cee2193e0e8d47f4b449229c2c57bc064661df3bae4fe6719036b6ccc524efc3c7a27c4fd5c43019fdbf1e826ce7eb1adfd8c9478a75dbf0186af5448d75272a5130c0755e3d5bdb6b59e63a8ab1837ad1b019d506f3bdee0ca2878a5e475465ec7ec7988f572140ddf5303aaf1b94b8305616ec5bbe9714c5d75d49d6406eceee32f7c90381b6b3379e0fbd5ef7b55d26125ad9d486e6d5110c14d13a59f0985ec1e293773b5f7e294973acc1e978f288da9728b3c9c5210a99ba50366a6111d9819be6fddcd6343d5296b5abc0e591d5e338d171e88b87aaaa2536f8355605c52d641be663956df04e0eb5d557728a03e099cab6fc9c033b9b8d6371c7554ab117774b37c098fa06ba2d35c573)))
    (br 137
    chunk_41
    (br 109
    (pk 0 0 0x0)
    (br 133
    (br 120
    (br 119
    (pk 9 37 0x962182e7512d694774bed1e357688fe3b90cef8b9e3315a497d6db02b96b1739aed2b372bb48e4ba702fbde7af29d0671f118b154c8f4d972b625f9ce373972d6afb4ba496368c9068f2da2e16da4e35e9696bc231aa8ac14f6e55980abe4c3d524b52e0e3cd15be3c81cf328b7adb07f89560ae36207c562e5b46edab364b46c06cf6fb8c144f598ac6524656df4bec5a58ae3599af582e5ecfc355b20d5e45ddcaf2bdc6b973b896e5c4a4b7719555eeb30172b386b39f141c4beb26ca67749aaa5b5ebe94ec567b11465b68d956fb6b7052d9e47bb5b5c6d5bd9ae2350ed6d4e7707338f37b2dceb62abcea7b598096a4a5c1da58396e7467d3a3503ddd7ae762549d25c10c577fec10fe15c91d8a352f3a94def697294f5ee76d9ec7b5b154b73180705db679715eb100dad8b87735b5bb9d8955a45e8d58dc8acd7cd3d8bf59abd550159)
    (br 149
    (pk 9 39 0x311f330effca61f66d8bac5ef789e6a5f35b174b7974eb95eed701fddae573a96af93c98e0f18f59ac2dd731df6b993237a9b8cfa3ac54177ccd5c6ee3bcb733df27d35bdcb1f2a517cd6372dcd806024d57c7cfd75d5404b131d26c88bc95c6c5d2dcfa8db3cd6b7cb8093baca685a6ae529e4767d554fc56bc0e81d5f3b841785f350762e2b2eb61f3fd4e825f2474b747e14bfa8961f3aa6391dd65b3bbe55e9d4b717ef567d2e560ce14eaaaf63f4b55529ade96e5f62e327d35cba369d72bddae2bcd0a8c9f52eaa9dd5e5915a75aef51a01c6ecf66c6a5aaf29bddf20393b7a1a2b4fc835923e16682bad7e91c59777c8ac359e5346d3a6b976dda461bd3696945cb483acd48a071dd2abd89cc3b9def2c7b53d82fc28e6126cb85eb5056ebab3ae3616fae786857e53170d054bbaa67cc48b991689a8f550d5af2dc4d2ac5eaf9d11701de38d4b2b4bedcef7b17f9308ae96ebe2b2deb49642b034b73db34c2bfef4436d1e7b3518ebbddcb449d2a5b671f22f2ac565a82b743efb3aaaf62ef72ab692743a26ad2f8dcf5e533e5e8825fa0416a060e7544f46dba0931d551586b3cb4ce8157dfa96e672680c9)
    (br 114
    (pk 8 28 0x629da1f315875d691cab02ff61aaf83e14c2c5f917d8b7a25cf07096365a1acf5999d469c0fe517d44f25abe5caff935c62397c3e22a8d568bec56651d753bb8e521a2d73582be443254f3afd1f5f7db94d53ec296d613a8ca36cf016e83d45bb5e28d417724c54a051aaf54525fb17e22326e07d545aa180b3d8a47eb24fc82d096b5eb7544b7ae0e16db6b45b1e3b1580b3c357a3759c98076b7d33935c772554a20ef65e96f358d6459a421bd14a2ba906315b6db88bf445f0aea19edf675371ab3d4456dd1f1ad6726531f5286abd59eb9fb4e6726fb9f663)
    (br 164
    (pk 8 24 0x550bac8f10f149b76a9dadb62b9ae6310b14f63761192d05cea4dd128ad736caa98c72518db6797d8cafa7381cd688bb49b74f31538ad7804ec41d2c0dc0c09aded6514726ca6eb53abc635f0756894c0f6967c9b2fb092c2bfa6a238ae02ce35ff7881da590b58adf6d71abac9b67cea5353acef4af2f83a12a15a92e9ea70b5353a92d8b956c18ccf98bff3aa925b2d6da9c5b352b8b5e40f4d89688f5d783a63896eb12d1c370e99fe52d969b686f1ed625b3d7c37d745c5b2d2fb752496c231809fe9d536fadc57a0d2fa7576a689aed39d288b9ab1396c96bd2c65abf5589c12eae37a456d4531abf49b431893585ff9d4eaa457cdb56e90c5631644ea1fcd7bcf62f8d28a797cc4306ad17cd49b443b58ad5bc346bca02b359)
    (pk 8 26 0xdc3ee31643cc700c3ed710d29ca9adf6b18935dc0dd2acc6f08ec5d65303dd6b662d15da4d966bc07e93096c652d5500c9ab901fa59a4dbdee535394c5f2421ad60e7fd7253c9b516d9645718a983d5553de8770c51fd7a136864e7072ca4ceeaabe80f6b7391dca3750cff9db7267f8c572fbed551ac78cf42c2ce16925ca8e2bb0b14a6774a5901f8e74312d4ac51114b1eb9611918ab43e6da2f3ba4cc53ab3a223fc8138683a9dc76918a031791cab2d5ba02590720c032ca526b7cf60ab36db954ee3fa0c5697b6971be5f6db3db74eaa486eba74c3caaf2f808b5aea2a1a1338d5552a15545cad2e356b90b14f60a62da5fa63)))))
    chunk_42)
    (pk 0 0 0x0))))))
  have chunk_44 : ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x40018001000000000000000000000000000000000) :=
    (br 105
    (br 153
    (br 163
    (pk 0 0 0x0)
    (br 159
    (pk 0 0 0x0)
    (br 119
    (pk 0 0 0x0)
    (br 155
    (pk 0 0 0x0)
    (br 133
    (br 124
    (pk 8 32 0xddcf528dbab07fea5bac65aa8a16afd49de1377ed9f4e9f6b64b8f98e01b71cac67f6b7406124eb0b74c8fba57196329d319f2e1d06257ee09c51d55d96cfa6b079362da453a83dd5a5babbd3719fc35a96452e5a9fff47ee115af9563107a5d8a3e1bc6c379d422fbdc062da5e74567b87569718583ec526c1ee33e96a63824062b0ad0bbcfd2db8a5b9a98485a6a7711583a0971d542742c5b6b4acdb17163f7c249adec5d11fd2c621bddb69fa8e0dec6c8aadc60595cc746c4470834dc430583ae26a0adee57fb0adc6c8bab3ee4eaa0ae7637521d4af17942b98a35ee4ae557607b956c1a15e280cfe2798b3d2ed60d5f71aaaea816375a5c675699dedd66c1d1a8c87cea97d2fef)
    (br 114
    (pk 7 24 0x1235b1434be851b0582363c529718a7edc52628e2bbdef6782c2845f156aa1c4f0df097af717cecb666d0a8705a4c4f3533d8aa45ef1229366d4e628d6110c6d4389e0b2b317e6512fa381ab1e134f14c2b52acc21606b595b2253ca07dde3511729c59739437533a210d057bd545ca3a8b8b3effca5ef194ba36c5d7)
    (pk 9 25 0x14fe9d5158ec15ca638a49ec2290ae33a9b98e45c562c78a52ea897943aa90f9d8e5379305845d8a034b5e9d6b15d5500337974786e5647e7509fa63d4e8560898eb1b361ba15556c9d3f94b4d76e0de75074831553aaa45d6931fec45d1b555c6d35a43ec24bfeb94aec6b14d4c55f0d5fa3581142937cdca1d41125554c72d5c4eced0f0d6e4c2348f435037d85bb180f5c6b7d0a9fad7693b48f5e728f407a610a98bdf6d71aad2af075f3728cb0b4c2fadb5c6584a71162bde8b9a645c22f5f26422c71f5e47a10dfabeb4f1ac0a6e25b2bdea631c069b3f55eb695f72023f65633dad26cf83a49a38f4764d9e5f6af2da915e0d3e91e2326fb05d690191f83a8f1eb141bc9b31caf1dbdecd7162a9bf46a57f7014930450bec42ee8db758916c044e5892f0bfff7bc3e2dbdc86c667cf445c5e432e2c78a642f2799fae0f4beaa3f5088408fba5def13cec2f051967cdd8da917560e8f43e02e79091d48e2be65b10e9bed48ff81372fe02cb9ee8497c50f58aa4aeef)))
    (pk 9 37 0x15c87943b9f3210d2995d3ab644eb921231792f19e576ef99c5dce30b86e71c75aecb9a23d16aa69d25ca6cd8e38f40fc1d0f12ba7858b689e5beb8b94ecb7299f7dcf7393099ff274fb4fcf6a1d55f9908cb8cea4d81f94dc38af5cee7faf05a90eb9d5296459f1b8ec7a75022639ff3efb9509df72a75122b946d2dc21f74b9ec145e46753aa924b7773dd48a91c07f63958c13cbd248eb19d56e8280dca5619af2235d9567f6b1ddc6af3501bd11554ea359929048a508c272dcdc0676ad45aa382c96fee4d92dc573a35d703f011af02ebb1c8aac67fd301e08a5bda45335ccccec48241bda2ac5d5512a30ce74a69cc103d7209fca0ab19dca47fded24359e1f4a1dfb72302ccb76dd4b7aecb99f9ad69fd6ac8b84ba75ba0a0b3aa4da6455576d5fb80cd6dab62edd35a8755d1b13cfee51a0b3b3b9d558c56922f01b0b14a48c435f47974ef))))))
    (br 167
    (br 113
    (pk 0 0 0x0)
    (br 124
    (pk 0 0 0x0)
    (br 159
    (pk 6 29 0xfd1907f14063b6b82bbcb6b1d3f58ad26786dea873088f564c8bb953aaf610d39a4ed7e797d8cdbe35)
    (br 160
    (pk 5 27 0xfebb29b8c035e0f444667f5a40890dab3aa45da6279069749dafd8525868f2d4b706cef)
    (br 138
    (pk 8 32 0xa604c5e60226523e4e7f6b1fcbc54fa0306b92c4d5eb8044ddfd196b579c73f7e6e50d5822c74e9ab6b2ad451e7f1d9114dfa29bff3444177185bbf9e022c715194e83d1d3f0aebf422b92da1ff1436490c8d61b6fa4bdb96aedd8bf46b0f07472594fd5ee54ee19866afdcfd5f03f006628227ddf1587264c38c55ca8a9dc66544471dbe7f3efcd26dd129511c2a036f89b620f30ffa03f3933f3f3f55db173aa9cfee367c8e854399f894068edf04407e7e9f79c6527f31ae08e982ff7cc43a1f4ca4eca01c9caec472a8f4fc77b2ebf2452d2516bf3c592539adf3155c83d1e3b03f178cefc71fcd7dde0bf934aac2b91d8c81131d3f2da2a976bf03f0af5c6917)
    (pk 9 36 0x66b7341c6fbcd5a7fdf04e3b6b1ac1c07914640b5387fdc0b2fbdcc77373fd839fdc1bab2ac160e87c76732f99e5ba9d65022a1d5cdc6df250bea7a553b9ff9c541f8343271b9c083a6731211d8adca2ddaacb2dee496e4b716ade7be61cce9145c7191df1f0e1bed6b996e6aa7ee29145f73a2199f6b4fa3ea95632f79725c932d19b998987217b8c9febc0f3515ccb77187605f22aa73994dacfaf7b496f67c8e10fe88ec64095c35ad2169df6b6d54ef98c92ae4062bfb61fa7f9a2e394cfb97fd0a63fb7495af7cdf5f539c4c5f2a7075c8ae2aafaec67dc4f2a71aaed3f2bb2b03f0fa77335398b8abb7e8395f452e1e4b94ef9bb6ae4ea51e27db5fb808cfc2a7be8bddd26b298a6a7b8b98640529441b65e1c197346f7e958732d192b21f91c0434161f51355ee1595d3fcd0e6a74a9f838d67d823be24fe8f60e321abb715354e6f757b8ebb02c47af158ca6a95e435c9298707e712e59f07868ae650f887eea195dcb971e9e3bbc8d55301d5da38160fce9719d335f6aef8c2df781f83e9435c19d477be2e5cc1f441f1abf6dd7c9c1993ee5c2fc5dee7d87c48b177bbe5c629efa5503f3b1e4a7b0e79cb7d76ac8367b7e0db0cef))))))
    chunk_33))
    (br 99
    chunk_36
    (br 111
    (br 124
    (pk 9 40 0x52f204ef239066dcc58bb3495aeaa83c853a7f517390423ce386abd86f399c7de7e84e512fa116bb8f4f1fde4f79073c09ceacde2d63acbb49b23b3e7d03cc14db9dda6717f8bacf1c737547faf039f4eb67d1e30fe7da2fd9ed1edb5905c8457dbb1feaa42609dc18be7fe25a5e39ff165e45fb2af4e0e883c59755da4db3e47418fe04eb019fca4cea3846ff1a7c778af38be874c5ca7d0db6bd18bad5eb6e57a5df591f91c9be881c57f1b12bd7c4da7c33bea89b6da4af23ad24d2bffb570099f553fcee29575b30ca8e76fac6c38a1a0b0f89bcc270492c3e0b026f80c2d021662823d808f786df73baa39f0cda61bc8039fbf1ed864731c6e973aa1ac5d841279056fce79b03c1662dfd71896734c53aa5acd97e33e1fdf1ed69f46d01778fe01d72f9e45f82d8bad8d703e1b7efb2a4e91d440961a6f621a5a75c7a97f9a3bdccc3b4f188bf5a46e6a89e0a1afd3de2e67cf1d652c9eab52e13f9c0563c524cb709be5a1755d6e8944c6349)
    chunk_38)
    (br 117
    chunk_39
    (br 138
    (br 154
    (br 157
    (pk 7 30 0x155cc56b1b82ea76983d3f6d81506ae6fa4e8d8860bfa7e9ebf97c0f9efdeb20040f8a5bd0feb3cb4b7ea0c56428ca1fb903edf67aaf8a5f7312cdfabd1718b2ee0382822dd31c9396d7b867ec988648968b8e35bae6f80e49d474c0a3f8a69b1ccedd209868b9be8e02776b96a3)
    (br 115
    (pk 0 0 0x0)
    (br 121
    (pk 8 25 0xfd3d39f4d6525bab6d4f78631930155c3e468f17a8e0619b3249c827def125cbf2cd65ea197f7e8051c7965750ccd3c17238fea62cbb847a7b623811759b4db23621dda675045d62ec7dbe99f7cc098cbfa3e5bc19fb07b90d60bfa963b9d45f9af88fa6b2581cf4233ac13beb283ff3645f59f0d88f7d29e4729836cfa864b673ac47b7c95e4968891f662f37cd84c8e6b7d02632d5c071f6aedf7a9dc0b6655cca55c83db1edee28b9790498ef792528867b61b362f7bb7526db18d9b980f92bebd4b5036b23d1571f018cb6dd59158c1f77c52580efe23f76ea4c84088ad1)
    (pk 9 43 0xbaf40f03b6da604c650d34a31fb7ca6fa29ff15ba572d65e9e84b736f7a8365cb98bd2d5acd5159d572f7c9c5147157bd6013fd532f64c4b809093c56b918b8290412f2fef9bdb8edc8fe1c79cf9f61387f0a0967c13cde4441763f6603a271fdf6d60f23d5cd56d817f40d9587a8f0123f3db7dcc4307cffea6fdbcf5c2675fb827f5819beb9938a55f75265bcdf7153b4c7a11c16aee6050718b7c0b9ef526c721bfb3ef6c7967959fa3cd5db6df6440663a36592af2e054388a39b6e4c8dbd9572f2afba941ae8a95b66abd4f641ae68be864eb2cc2b8350cea4183cc584cf20bae46e05071956f1ad6b8a2b178fa069353bddae7361bd47a7eaca59fa3abf5f51862b246be1fc23eaf8af917bcb75262b59a116dae5f5eac36b8f48cb3c600bfb72d3748f33f52dda0d82e32882d6a291dd78a088d7c50f9fddc46cb48eb2b5b8c1e9fbadc4172581db63299ce6b63101b3df36eacdc4e6d30395))))
    chunk_40)
    (br 159
    (br 120
    (pk 0 0 0x0)
    (br 114
    (pk 0 0 0x0)
    (br 153
    (pk 0 0 0x0)
    (br 113
    (pk 0 0 0x0)
    (br 157
    (pk 0 0 0x0)
    (br 182
    (pk 0 0 0x0)
    (br 89
    (pk 5 24 0x794792a713da605f8a117bcbec32d75c79fcb273449dd262b92deaa29341b)
    (br 107
    (pk 6 27 0x2e89d1b9a0f46d70e40b17388c9ee5c0d9d379387f9392b04c4161ae7594b3b50c90c5d5a73b8e6c93d1572079a92701baa39e5cb566a512a24b93d86419dec2c5)
    (br 119
    (pk 8 32 0xa26b5959f2711b3dddc69247b7ef4d6e96a1dd25145d5e4939d183dc6296b96a93bb83e4a0f1bb8e2271c78d5cd431cc46ce4a4b71a3d5ebd53b9c3a3983c431e5dd6473316bc49aaf79ed4350e27a3d9ee35e9648babd45be3235230311b5b8d5d25925a4f59add2ecd193d9271733a8ba446772974f60965ced6e92bd93a86fe222524af51bb7cf6e6b493668917da5c58a7d)
    (pk 9 30 0x11e0f92ddaba6bda7b141f5a9390bd40607e4a310ccdcd88ddc773ff93a4c069767b225a1f66c2c1f3b88fbe5af562b3e6725bcb985d75bb4be8f4b0196bde1f61b14f23293eb75e8b408b2d6f4e71d108d9be3faec50107af48f1acf9392c12429f29c939225849682dadc04b2946b70293bf92b5e15781347bdec5261f511abac09c6ae4fb7f011480a887d9f3593eb9c139c064f945fc6a4badc53027d6ec145c30b9bde53dd65d45d1e6b3d83c7959418fe773598a9f297bdd67b4e809652c3537f8a6ade89627dcca4ee355ee6cfb2918eb73559b33a77f41ad1b8d9162e1a53579f5263baac6e5d079114ae69d5cbf5d67f5ec916986883ab3a725f5dbe3edb2750bde7b09fd6e94831af3ca7f51ff3635dc972ee4be2918a7d6e6a70e6b1a29c958a48691be84fb5b7cff9fc0810e229f3b8799b0e8171b78afe1bceb0b3c9534b3602033fea199d1e6b7393f443ced83ccd7dceac8cd773ea3c62796b1252b3b3635035db66c944307a3de6893b431dd65ce4f69449de4d))))))))))
    chunk_43))))))
  have chunk_45 : ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x18001000000000000000000000000000000000) :=
    (br 162
    (br 137
    (br 149
    (pk 8 32 0x9d5a2f0d4d388bc55bb2d4c707058f55d8eeb26bb98777b5a397a86a3d1b6eba5839b499562f3fe6707e07fb8eed50558d079de5b850cc16d22581f5bae5f2b9be6f80fced7d3e35d5d81f8d3187703f5a40fbba6ef83d26b9b19ae0a5b51b3fe336117bdd22bff15c12b193e0707e28149a6e7cc03cb7df26b5cb23703fe735c1fdf03af47a67055774e6bac65ab76c5610aad29d34156907ae7f43b9fc77fdc255934cd99b07c3f0a7c3737cec2c1b9a3bb545a5ea17143de13bb98efae0599b0f7902ff0fe965af4e7a979a8b9ffd9b5133934432ac5fb6a16e3700e835e965ec1bc3b88f4571ed68f3ae1ec1f93e638f4fa31ed9bed52d264c12a5a7e755)
    (br 114
    (br 178
    (pk 7 24 0x3f3b072d306bb0dc334fd116b835763d1bee812367cc55d8f4f1cfeb7b896a732188701fbb85e777900b38ee9a08cbe0edab0b36a2761a92160fa267fc05275c1f6ea49907cf23280ff5c1f3711c43944085b94c9f9d0b6bb4438f40ef504ee73b9e49ad7c5315446f6931d3aa9246776b8053e1a1f4b)
    (pk 9 28 0x2d887212914998962e5b1d83f39a21d722f0bfee93a44dcee721ff5f4d137faa16d8bf6d269b41bd22dd7a9edfd5134efe626829cd1e4b4874fceb395b1dbfaa8885b85e668f39934dd26c4bb6ada17d6bf8070e7dd6d3217968b6fbbb69ed6949a111962e52755e40b870c402be1cf13f98b906628d87dc4ca0d8872d39ebb33513bb874603c3e760b3189a5582ca3a93199dcfe1a4370af99e6483dfccf71bf6d0276dc500a10a6bfd6a23b0ecffbdd635a45e65ae2e66f94cd8fb6ae1c8873918c935ca74ff245b5dc029a8db1c4d275e53f21b6cd333a4a758a6d8963a83f5f03e882e0d071e87d0feda6dad4e0fe6078f9afbe806880eff9fab51f76c32c875845026e0ee4cd09cedaa27e83fe75a4dc9d7718e02162d6296d01197901c07b905e5fd36e8ddce770ee7e1e4b2483f0c82cca3cd102c08d39fad4773360ed355a685e7b1ef6cdb5a51d6242f339c98e1af985e1669eeb9d8a4e8116af8f20f96d683f338982d19e1ce6aecce3d514438c651c527f9b1f0cfcc51dbdd18a3eea8b4dc5ae11b6329d1f421d8c858b68103dffd7))
    (br 118
    (pk 0 0 0x0)
    (br 164
    (pk 7 21 0x14433b048373aaac5d44b26e2a4dae45744383f27cf2191dc225b5f33cad28d10e3d53b09085b428bd26dd5546408051e42e723a489f7687a9c657c2a5f0ace8c6c7008a87c632d3713e0f6041f87b8af510e63a9c7a53219f81e07ec5e1c024b03674e72a1e472d35d85eb61f18ebe925769998ce7515ca3a88869555693c93efadb)
    (pk 9 26 0x1bda572b2b15aecd99deab1b7417be35612483fe8b1fe984ecea94be69233318555229abb53add9bb7c148f928462a21c855558d84a65a0b37218ddd732db2f9beaa91d72c23b26d3a920f4f8aaefa9d10efd497f02e27d7ddc4f8abe8662a572cfea3350d70e3bfcdb6889e466c2e160d41fc4c0f42c26dad1dd8e5f35d10e15027ebea89ba860786aee02c5d55494f8eb373bef83c812c98e370fb876d48510e3ec4d6b5c6adf258f55d998fd328966e6d8a92c661e63ce8b200ad331d8349f750cc9f463ca980ff086eaec9724ee6fa11ea21ed2759bebe2a4b5a4c71d4cc5f6dbe9e4c8d72ae1cab23955b4969f99c4e41e666a65a58e0b5c863ad07af99b21bf40f25bd5690cdcb74ab010d70e397cddcaee63a407e6e8871b713019d387423ba7d8bb9913013c886fa27d10e8f18c0eb93200a7cd49deb699fc07e9ddf5b)))))
    (br 149
    (pk 0 0 0x0)
    (br 157
    (pk 0 0 0x0)
    (br 153
    (pk 0 0 0x0)
    (br 188
    (pk 0 0 0x0)
    (br 164
    (pk 0 0 0x0)
    (br 114
    (pk 0 0 0x0)
    (br 136
    (br 161
    (pk 8 25 0x7f1fc93da504e65a6bb4de4f9de1bee65ab9935d09f713f9f6bb55c8b9ef13f3a7f75ae9c4ba93aae45ce6b670fafc733ebbc733be6f13e6bf530d9501e0dfbc9f77275afcd7e96e1d9b4b8a8826e39a2e5a5b54bc438ab9bcf79beab5b4aeeaa7d23cfab4910fa6473f91727d74c549a90ab9d2f176ae349d978d8c8acf6c2422fc76792bb750d2b48e6b699c55a09beba523ad76aa5a5fc20b38a86c3b49df4d75c80a378da1a2b45cc5aba3)
    (pk 9 41 0xe62d20db36327fc9f039d49b7597d27bf2d2c8bd4e47c2bd576d7e5b24efe355c808fa4f869562fdbf237383cee23b488ceabd75b896deaf78bf193fabb0db4c0b27c5fb6ac8b09ed8b96a8dae5ba5a4677c7b3511b27d186c6e4e810dd4b5fc9ceadafd82e7290117ea73f96cb2f569a2e823b83661aec848d725407efc169bdef019ba4dae0e93679c29717eb1948ecb49d46eb03b6c535da3ccdac9bf1a2a7f713feb92adce020fc7b37ee6b1a5c7232151044374f74aaa845dc93c780fe360326c0484a4ea5958cf67f06f0abb1ab5fae621c0d81bdfd5c93bbc9d1aaaa88733af4852e8f25b0bdeb18a9ddbf230781f9df8603f2bb61e12ab3a414439fd744f87b375c9ff7127d5db041fa74643277c9c33576bf168100b098a89ec9f6fcb68c969abae8fe7d39abb6bf49f7416db4b0d72dd775267ca43729733a96a534ea36aee21c165cc1f91accbedf0150cff8c91755dafc329f2f13e732d5aec5cfe558bc5a07eee88735c5))
    (pk 0 0 0x0)))))))))
    chunk_44)
  have chunk_46 : ClosedState (140 - 8) 279 (0x440000900100000000000000000000000000000, 0x1100018001080000000040000000000000000000000) :=
    (br 156
    (pk 0 0 0x0)
    (br 96
    (pk 0 0 0x0)
    (br 136
    (br 123
    (br 98
    (pk 6 31 0x18a521f01514c710d96e75e8d059381caecd4645e672d2f9891e1a0f17b15eb160fe19c519ad5ea724ec3212ab305e54f2ed8982b130783f14a4e35155b)
    (pk 9 39 0x2bbc55e9064e6773b04b6622fcdf425a896b698bf69f9e483075b6218c9297c1ac5ab8adafc8872d8535fd9a9c01443b3d561f074c4b62adfd795e887c3068aade5abed68d7ecf4159aaec323221c0ed5caa4ec58b156bd1551898d31a91b3e2a8362e42cd194ba2d8adf8643b7a5c4074c5516b191a5079de97ecf97b669735fd102fbd4a55a5d45b70bf35269dfb171c75fe29a6d7f1e57b1406c5c6a2fdbf47e6d5c352105d86dfad889e9c9cabb134c51abb891f8d5113cd9aea34e2d9c49d567a2bc8234958a62e71075f9cfc6bb097b544d7fef6fd2e749ffaf1d35f9e2fcd39395d9a95f8a04cce712a0aad602a9b7ed30194acd865a2f1a8aa2d130f1ea4662a652db619291329659507bed2ee2aecf535e296c6b14f7e31e2688765c9c47110d72771ed066271e1e978d5660e07e0ac59bfaf2ae97b36590896bb2096d1ad5f8a02afd845955991a696698b2d4ec5ab9e62bbab9a95dc9c5fb781b5d80c4319074b515acd86025a01aac5e8b0f3141f8dfc9c1c5ae207e12aac23f2fed4df5e716981f81cf32bc1305f442f3681ddb45e603f845f36459ae76bf292275ea6f2da8db8347a4f435bc07e321e2aea4ab7938e581eeb1347))
    (br 117
    (br 110
    (pk 7 21 0x855d95d85eaecaba4aeebc5f9a4851f24f54b0bc1f80fe2601fa1cf8ab06d7682c3110e978a5bd10e8fc2f350b9aed566282ab59acab179ff295392f8a26c369945415bc2fb929e21c6bd6e35b99473e1a9ffaf03f3cc1e605662a8992cc47abd67c82c30aa98978a2f83f5bc13)
    (br 94
    (pk 8 31 0x7ef4059ae2aed5e1e7f6a770655ced3b4fff4d76530d202f69b699d7a79924bcd49a423d5d7a670d2a761320d7aad87b68b62e417390b143480c8e2f1b666c13c5378bcc83ed20876e3e4228694afb36cd54e7fc44cda8c87c9767feae71a2e74a351047722acf4c2f12e9b5b904858b7a7687db69e44ace63450364905add130139074d7a3b1949d4e8990b5ba6f4a2fe3cc357655ef54e35312f99c133a51e7a71608f42e3b6bb24e76eda10e7fee4e29611e5a9504ce32c515b5b8291f6689909daa40d978f48d8bcd496e605fbff7497b66092f587c58b9ecf32587746aeaecc4aed9c1b1e95)
    (pk 9 40 0x2ad43061a2757513cca96d88a25d76020e90612c568abb5e96e691ff19e8689904f68b1e7271c4ac43910eaecaecaa260edbce222edf10f4e5768f1c74439e9c59f0d6af5ea62de355357a896f2abe2ca2fa58271ab122585d5725195964183a38e39d1533fee9eb7ba4e35fda599c4edc564232ef376d0d25aa4deb25165ae733b3e15766f6aad21553496a356b77d86931ca784f0d99d4ebd2738950f38f28a58c77fcc4afbd02639dbc01aad7c0275e88762aade5fa723f0ab6d093b3e8990952fb364162a8a985c55b7ddac5c065b97451b566a2d4c963cc67a73b4f48872fd9659d5c3cf143cce394ff647eb7ba7ba5458888b39b3e3fe548fab97d5e2d8d7b409a991fbc83da51915bd4c76599c79aadf647fa62d17d483f055a58999a5f019249e917f4cb6bd16ce3871e2ca1d76528f0edc1554e4b1cede19b3658f32f049a707f8886429a6bb1a84f3cc3cd8e476d9c6bcffa995dabca908a0fa36352396a9c1314ea744e27a4d345779bb4899781f81adf55937891422b30d7bd9166ccd02688b3c28047c1f4144c35215ac34598b1b17e7b531be8f450bfb4f207f4337d1bcb15da8cd2ed5f0f3d3b9)))
    (br 94
    (pk 7 18 0x6b72a11c9069555856f447e7593b8b9c2f0bccafdc9376b5010aa124efcd6e52b68355629412482ae527c57387815927fc3e88178fc901925080904a58a157fd11239c7da239382a8ea192aaf35bdecde068d454b527c111fbad5c8f49c4b8d3a736413b549d3b51571e3ad11d66f0a5d57adb73a4ee2972d1f1273b7eb9cb4eb7276d788315abc9d3)
    (br 111
    (pk 9 30 0x22673e094e292c09a6f338ab1791f86863136ff1806be1784a5c55e0913cd1ad7913cb5e9c7c404d7a897d7a5b7499cb6b05c4a2c55e96d8b2eae11e28078ebb05f5f72018d446956310ca41d5e8bc3ccb55f4c44f8cda87a365a627b7ab045f5b5863501b7d2ecb57654a22f3cc66cf61afb42972dacf0ae18d57a90ee2179096a22931bfa1dc81d888687184d280c0e9a878c40e73c49138d80ec48b9435e1b78b7f5d9c4095e0486fc501ece7976b8af986dfcde67a6f0a8bf43be019e7adc89b9a88c73ef51e91715189a879cb96d66c3442f68872f6f9bf524be1904ed44dbf6b729c50258bc62917a7e395f13b4f02879eb76ff173099adf7f37913624c48c89efc3c899cf2d5dbb84197e638d586414dee3576971f0da3bc4c2f37fadd9ac5577723d259ade21c17c4d891581323f016686a5d5da21d8aa245c2e6b72ac8fca59b4de151f0537f8abe5cf1fd)
    (br 99
    (br 98
    (pk 6 18 0xdfc6c3efb21051a11e6d0fade3b93faacc1f025a2f05f73adc2f6298e2196e581e47adf2e9bdeac521519224e1e4deb66a09e0d988cc9c9345ce8c6b762dbcb7c43b39adcc507fd)
    (br 110
    (pk 7 25 0x2a6f9489e397137c2712fc621c8404dc747143755bdce7fdf57ee24229c51e8827a2421cff8e3bbcd7a419896b9d114438507cbd4e17eb7922ad430aeb7af01f2a5b245e17a3444978870d0120a9c133bcc04da7446d731a9ce01b7f6f57ae46abd6b7c505437d4c8e5519080a21d2ab164886036b7291a8bc15475156b7711aa3f0ea5338815c9438f5396f88c90aeb767)
    (br 74
    (pk 8 26 0x5bcab25010f2d4de5a918154dbf499110d248cb63c8fdda9a449462a47e3282edb6703d2cc45a19271510983d6c0638e6a399bfe22b1b1568db222196908aef3287c4a534bb6e41592d6e4b251a984ee4b65e2d8da37fc46a732abe0a81c96e949c364b6d66155f2d2313cec672fd5c8891e0e5f0d15235cf1815a202c501aae954652ae0e03f1bb4ce6b701e49b68603a3f2aed36b7c45304962a50fa5cc4d28fd6a62a4b7d26219482a863c90d629496a43f10157eebc88883356db1140f072d808eafdc54314efddac740fb7a3c88c6d3797d5eb975)
    (pk 8 24 0x237bf5bc69c46566b2dea67e0b6d6351015c9f613d1bdf36e4a5ea3939bb053506ad86a73887c51bf938f8c501abd98344101e26a83dea2b0391e62b34ffdc9728aab281d3f13d4e53928f8da673fe4b6fede5aa3606d8e0a3502aa23c64e62d986529f896f4b38c781fcee616fa709d9ec521234d26083bb4be8f29d9c346a7349cb919496b2b158209cc4ff80454263283f23aa1cdababf3b7eafc046adff1a237e368441e3b7212d526f5cb9223cc386b372466f4b2d9eb3abad069cc4ab7c9cdf5b0560f47a535156b9af6fccd425bc0e35fb3ee4c55b7c0b222189739c0c96fdbe3fadc9392e12d128d0c14a1ad1b7d41ad525f7d9724d6e9284e35e65c438d6f821e3ab9aaec88321af52d64a4c1e7303d995))))
    (br 110
    (pk 8 25 0x6434df96f975edbdcddd4e5a9889e823e25edff6398509e4338a580cb796f1c5dee4e63e055524794c71530190677b78bf026fa2c14a5092447c99729e038d8979242a767c7a6751399781577b7a3f00fc4e653c176ecc1412599d7c7798ea8f36d05cab179e650ebfbf04cf78123234068b17e93d6e6b7510186b3e4121350a8ea0e6fc9642355f25d4c36deb3e419a45d4d29315711a9bf8b29f866fa8ab92fade49f789e0305c5)
    (pk 9 30 0x1add24c3156df37e6f2fcd6f2e6271725c085282642fd8e490a3ecb05d87d9690aab782978298f37f247d8663b8ada459915b4548415860b98e5bf11597450875ba4fd8416fc94b1bf2f0f6285f984c5f83e798871efb15684c26a4dfd6e4937f965e15c31cf14142f7d8783b4b5b1a14904696d8a66a59378fb2e361db89cd13cb197882c42f0f24a138e1865022de2848c6c21f181a0f4de674752bf2115a5d8a2459162f1663e59a836886971a8c70dbb1f0831b1aa522f7c4af65b0861e71a11055645b7d260f2ac948434cbecc723c964b8a38d2f8ab790956cd49a4e2a1f710a7137f1f5711e82c3258cadedf31526abcb09edf254bb0e7e3b9c56bd122020928d71cc47ce2cd4b28fda361946263ede4263ada6f8261286cbe739a43254a26a09e9456712abd45c244dfe68d1736f0d4dab645b36ae2ad6fcb3ec3e4986025be5c128d8861aa677cc51e5bf14c504cc71c7244347cd2619525f228b04d2132e279e604814de61e609b8cd42458a03bf25dbf2da2a63a107eb753)))))))
    (pk 0 0 0x0))))
  have chunk_47 : ClosedState (140 - 8) 279 (0x440000900100000000000000000000000000000, 0x18001080000000000000000000000000000000) :=
    (br 90
    (pk 0 0 0x0)
    (br 164
    (pk 0 0 0x0)
    (br 168
    (pk 0 0 0x0)
    chunk_46)))
  have chunk_48 : ClosedState (140 - 8) 279 (0x440000904000000000000000000000000000000, 0x40818009088308008000000000000000000000000) :=
    (br 129
    (pk 0 0 0x0)
    (br 159
    (pk 0 0 0x0)
    (br 133
    (br 126
    (pk 9 30 0xb93dfc8dc975263a4bd48bb3496178d0ab31e48a5686b5b84bad928872fdd35d66d6ebd3da2c2f7e9648bb5fd496b514b14525bfa559ec088696a96e631cd08a87db2c4a2c762fc97039bad579b9c564bfcaf44234bd7c9e9179e558848ec70ddecd707649aebdb30dc3ee64bee88df159969edf6a45ceca6c67a95998e4c3756a9196c891151798692da5ab172ad9b0fb6a373659ee31ba4df61f0bfe61b2e2d6bc59f656f50114b7f909b887731fa67dcd6f67cb98ee33eb6cb6cd7a86a5baf6cc18d4bdb5b8e7249e1697ef52107c5e5b6b72d679ff22c3f5e3190a1107fec365cfb5a936a263b14d462c78d7d935c7d5f10e4439503f10edb5389e323b639163b621aa2e6beb718c022355a8401d68c7c6344bad4998e5963c4f238a988c63b2da3559b3e1117c044c735558970f98ac70d3e8862a02232eb81fb4ffd18fea22fd5a9d8913d6957f60c83bd80dc51f2ac864834b54e319ec577462c58c663a86af07bf476db2d9567b1a80e2b9f3d26cd722c7fe40d45569886e85adc1ec49379f7c9ecab7a89e8b7309)
    (br 120
    (br 105
    (pk 8 23 0x1266215c582a3def01584e858ec8abe6753675b89e45ebb74af3182f6b77113c6aa747bdd8874318d3e9bbedf40ecff701fb5ef0a98ca71a0d41cda0ae7cac31f795443722115a1c378d863dd374bc4f03cf7d9d70d58b8692d5d2150a2162fee5c98d9acf7b71589e13cbdba1d0facf3babfec5e32d7078adba95688497210d4964cfa41b5dee2b63f24b9f60748b84bdb8ad6835cdb1813ef16c0bc7a488ee8e213724bba71f8b66d1aeb573c388bc592ccfffe02ad834bddc41bd48b871bad11e5d166aa892c1cb28afd91a854aa45a3b7494eb7b8a38ccf375ab799871d8ac425e66b9225a8ddaf05d72429331d1e4a5b51b3cb88a8535b93c42ab364b4da87ade7926dc45409d7f77c8d9425e71b362c7bada733)
    (br 115
    (pk 8 28 0xbb22b428b7ab744f7ca4b8d1ef78c4d59a41b9d4e6cde868a1f59ae7d18838df64940718e25ea4b5e57f3812fb03f186b9b8a11f84956a1c4f0d1d8049a83cb83db631e31901ef45e8db5cfaa75f16cc53def55e145ed77cdadc4f4b339ba3556d10963571824049afcb5f145e2799cb545dc315796d686a5e4263037d915b9cce350d423189e7bebb5b8c62d7af9931aa179a8dc0eb19ae945bb21ad6e8b7c80eb541eb1a15798adce4b59)
    (br 75
    (pk 2 1 0xb959)
    (br 165
    (pk 8 29 0x3dc2496fb5ef5cdeb9ce8e9b767c296dbc151117e9a5439b767cb42d8d67cb45adb91ce3d924dec78179cf76cb118bd52286a109127d49bfddaa0164dcd1375d4dd7deb8b529b292f78b38ddc04fab651b62e6ab3cb65a8cbe642f73a8675fe41c0c8d06d9e4731db2bd0745bdcbe6cbd71721668c667a53adb2c496777c96df4830298efb67c0dbb9365a47b652df8d9a752f9f6fa6cee8fa774a3efb97b4403c7ad92c63e27a9c42b9cab7d96929583c76ae46afb668dc1c1bd112d3e80fc434635138a383c575e06fdbdd34908c9aa5a9292db26247fd)
    (br 119
    (pk 6 26 0x2f77158b18d8bae5d9a219658b83a63b746ed70fa5997fb18de96a2d492d46d2ad34b356f3b81df24be30c65d1c072fc319a9088d494f62b2d46d45e7bdd66af)
    (br 103
    (pk 8 25 0x198b4aaf46621fd96d1d41a56ba7dc8ffc92bd56638bd4317ceb3376f1a10bf3c5a6ae684a2ac5256f3d86956f9b8cbecd350eda8882eb18bf2db1b67a13a9ed27e45e9bbd51c0519886eb3b8dd87ec52434c7718bcbe352d8b049b18b975116c98f087ed2e1a7bd70b65ecc3367b6a2fd8b886fb1b99f24cd8cdb2af71b3c3b92459aa452da11ade379a6dbd525ef71af814b66d06bf6c7067f2358f0decc7db162ecda86f5756feabde8b25c6aa198e48a1171ad33d66f635ba145a6959968d469f69749d719ff26bcb99090bc97925a8bf62e5bba1ff8175bb285fa18ecd796f5f366492c244d45e2d8b47b35bab3f7)
    (pk 8 33 0x1506663a4dba59625da6d97929d52efb5a6325d7d1b4580ea3622fdd88d51b17bed68c73e1bb69210c63333f65caa7ec13ab9cbe8431a114bbe78c5abb81995435e1533ec52c2a26f3eb66b8eed6e0e8bf31dba373d8683cb58dbdc6a92b7de91c2a67df29323716319567531e5d8b8bf1ae92c568682dddaf9522c7524ab10df6c5dae37458bfdecc0798f343df3e49928d4f632976b8ad692cb6bd3bbe45b256fd966876be47a238ec8c642a39e12c5b9dba2b7bcb708b6b96b8c1e33492aa247d97badecd4b7a7)))))))
    (br 105
    (br 183
    (br 170
    (pk 6 17 0x318a92abcdd5582a5b8ac6e0c6d758f764c2f4231f90f8687a6cad99d5e370dc505eb43e67f15dc6257ad1586ac81f8d9dc0eaf4998a4bc44f1b46254d9730d2d8b)
    (pk 9 34 0xd9711f14ce66ac21cab10e28273a81745c9b0b935fb61fb22f78ca1162e067f78a3e0741bc244d4dc4a541947cabf63a90aa6ab123962e3ec8812653548e21c2207db2b1b1703b884a119bccff838fb372c2615244078fb22426e45c975c2a1f2afd4c334568871f9ae4dde96f3bd798436c8aa8a42c5c952ddc7e47c9ccc62df6c5cd930fcdce6095e8bcca609d9efbd722ecf93c0b8d11b6c9f4eec26320f4a147ed2ad45bde58c7c4bf35eb171cfe449a562ef6ef787ccc9367c8619d798c49e10c6eb73221a9094c65698ea503e120b8696dd76391b07dc63726c347b166383f8acf2b11e7358e2cbc3513c2e397af4b69562b0fb5c6607714c610a98cc7a16ee30bb42255ac655f887e4d53668b3c049ae2bde7bf17193ecc6355f7ff8c5f9c89f64f18b459162435d91f0fb0eaf5b38ac496d158ed2649a545c33066875b8c6e32e869ec4a110f8f59ec39b27131a4c9b3fe2a3a3a6ac703973f936714b68f4665a4255c583eaa118d9f644bc28b40a631b4430fbe57a2b13c5ea7039871dabd262a1a376b7dd))
    (pk 8 25 0x1364f0cf5c3d4a0762e358b22c24458ac094a5b5f6cf6d6c69313c645476ab3de5f91634e21599eb73173e0d56f3ebde9370e245aefbc4a6f0fb759e2fc2e9ab3d69e32fb4ac5d680de151684c567809053677621a887cd4856b747ad73184ed42ac6bd078861a589711eb3c638a7d8dc64856b17129adfef5c18e7c25b517ec4b5b8699fc5cc3b3d26ffc7c24f8d0c58b49e25dd315b28da4c3e561f4dd9ec5c3ee28b3b1c415228e4649589d9e71b1e28abff1d85508f5ae636387d98c5fa2c9ea48b163fb1b8c8bf0d0b5f6dae7c257a3d458547aa62d42cf23c1ce6333c81f2dc43aec71485dfbee290cd09bb9e21dabde1f0d0c67a0d2425f848b3c296327857e418d6a3cd5ae0f765fad77bb8c3e3547bde1a45d5ecf8b10b741c07732f))
    (br 92
    (pk 7 26 0x851645c1d67c8f532d82e67716b719d6589ecd7a22d432e22fb26c9b2b2b9b191667db1d8b433a9e5e2eccb92f90de98a42db1b47677517133af64972fa04f62cf771dcce5b4d255917c51668766acc360138a8b98c22f7ad95ca3c35368d)
    (pk 9 33 0x50ebe1f5fa18eafa528b31f82eee531b216f4ff8c5297bef2f4684ac64e5c60e2fb84a856a3ee5dce4a1ab929ee839065d02812b46222fe41d8ba4bec941e03ad3e86a840b9b86b5e5ce1cc72b03e7cfd9ff07b5c34965cda3665f74215b26078bfb3fa8b81fb61883929741e47afae5cc5231bd598f93542db3996c1b15e68b963ea39ae41b6ea4deace015897ca5ee0e5aa4dba2b0d3e99cb48b9ce9c5e8d46ed762b21172c969ce5c9e17a8b909289ed729d95c965f62f5ae8bbba4cc62116eca9c0fa62ac59dc9681f07d91b4b95f9713cd7d312ea4c631fdc45b12d6d45fbd5db55e6c266a96a27916772d4deda8bf31c2bdcf603afa49a9f2f78f00debd8f69b9c1c7753d229697bef3e380e9435531698c772b077145966a3c5a0eb631428ed434996bdc92c562cfb6c1d1596c4f18df42d6b731d8d3862b2ce24a2d8b5bb5d9e01f1456dd5eb1c62b415b16dc53f7007638ae75bcb6a1d4e7fdee05c3aab25d9c5ab231278c7b36686f881c8de5c565ad7678f80fea3b4de6236ec7212f52e593dec80e34426a31d1)))))
    (pk 0 0 0x0))))
  have chunk_49 : ClosedState (140 - 8) 279 (0x440000904000000000000000000000000000000, 0x18001080100000000000000000000000000000) :=
    (br 155
    (pk 0 0 0x0)
    (br 135
    (br 129
    (pk 7 30 0x972a1f13cb63555494c5adc140ecb1785f24a482237ee18c5f404aeebdafcd738abb461f1ca83f463b2d4725b1ab8f3cfdd7e323735f5b8cfd7e1a0f2dd7835f4829271bf4091b0701f0ca534d7e6581d7d55016dbb95dd1538418de981a0e7d71cb70352903a689e35f20ae751554654e5d3d2c63d887)
    (br 149
    (pk 9 41 0x18f5c4b7070e5b63e7b17ec48757a7551299dc4de8b9b88bd9543a5bbf55d81c711f07d35faaee86155766a7fd10e134adfad7e0f1cdce58c7fb579f62786bc68dae41e3d8fb7529ae3537611475a32c1bbeb65171ab6c6d1f49abd5db3c07151a27bed7c074438edba45fe4ab1918ec4a21c2acf350218fae07eba0fa5b96d7cbecab1a9289ac5fad7e5a8949e6e9b82a21c8bb2e48be628d96b2e5c070dd7cb509c622e6b8fbd526b52445c9e6bde956fb19248c6bd257e4f2d4a6c9b2a717e3255bed724b8873b3d99614932e25017694d7ad96d9d5d66a09621c79809564b7df1b641c92ce0fbed36515f365348876bb100b5ebb3773ca20f67d2e4db655d8d4683b844ffbd572024d194b8acbe2f31225d6796d10d5dbec340a2455dbec34ddf412c438c6f5d76db66bc0380b6621d09980e03d8bb09b1276887313ff960f90deafb756af2e8c4bec578f75261537257bccb7b1957650c084d88bf196af97daf4c56910e9467443814b70f8dc6596eadafd5eaecf64f212acc70acba9eaa579abf)
    (br 117
    (pk 8 25 0x33e483a7b2d8ac5b429a61c82b91eb120206de37e8bf27a21cb6afc305e029a3696d2dd10ec4ad2d67be4cee725a88ac9e67c8a8871e94f4b72db1241cf92ddc68338c9b6081f5793ca96d2457c96245d2dd45fbb617e488b988dc565a5aabc9bd929e8f2d8f510fc457a68f482628872da5ba4825562561abc8b8f64f012d15a21cc8b51ea2328872d91d8e4916af91cab1ea1101cb1abf)
    (br 185
    (pk 7 24 0x1a02dd55485ef57666412326b6c128d96988ad9e638d38cbdef6d8292aaa278ba3346d4555d924d7996b5f24952158364a30cd9e0e04f3b92aa9aa52cf237c8da0bc4395d85e76f78af4c4d3d210cc09523f0ca2b644399)
    (br 189
    (pk 7 27 0x45c4f17a21cab31c764b555c98c45d7445e9d2ddfaaec2f072f8336ca5b974c6c14fd5e8f5c913b876dabb0d53a37c88d2504469a2d96b9dc38ec0e0bd7e3637538ad10ea4841fc314e4a426697294b77eb6cba2b50cb4be1b9e357e3d01)
    (br 118
    (pk 8 29 0x2f8dd1a6e82791e7c9322c41722e631996d0fa3c6e352f292a2d5b0632f39210108c7d7c45cad863c85dabba7d9149e9ae291a463d0f6bb0a9a9c41e67d77244556204c7925dc5f90b0c1f86e2e98ff4490bebbd933ae5f641b5c8235210161bb4faa71e917af023c6cc63307e1f1b92f96db539295d9eb0c84044f57f382dfc4683af798cb69f9174780d55f10f3136a76332090a9c074c31d725374cc3ef96251b1ab2d631b90485862b39c084f5a3deaccb07)
    (br 95
    (pk 4 9 0x16b8abb75abc8241b6d550d)
    (br 123
    (pk 5 18 0xc60f4b92ceabd26cb6aedd58e4a60e8835f75a3d4edb0d)
    (pk 9 28 0x295a2b1e6b95e8341ab55da3c1f952d863e71ae55062495d924b645646352d25555f20bc431ed808092f510fb172dbe46ecdb0c941485facb070973198904840e3b015f2d9dd5e2f65e9a9d2dd10e02fc3e765103f4b7355ae1cb6bec0be5bd4125e6abde2fd2e0a5652290d568d25e4c712eabc5e8f5a0f050d6e87d2834be93414904f0bcab2c4315b6a8871b24f5948879f9b28fc427b6510e13827c4387e4ccb5b5a2d525598f5500e81d27ad7a94a5f122fc728e82f27f10af6a2a13d9663a5c3e0ad50af0e13cb425186df12f392361adb47bab75bf494a696e7757a21f5cc6071bb0c05ce8b83fe5494933513c09ea5ee2d700469e3b9732e9116f3c67bbaf4be7d6d472cbc2644380d945b71259f877d38f6185509a64a0a150f1a3ab36a8707e443817de9fa30d76c42235288fad07df6c8ac62fd2895c41f9046252c912fd5eb82d0f2d49e639745a3e55d547758ce427f3924b42849a3644b517e5d3bad07cbb5532cd4ab7d9890525ae3973ed4555ae8bb9d7a4b9f57bb23407f112ec975d64197cfb9e0525db318359e9701feb92919ddb241626bb07131b9c6e8efb33e1e5b48717c43a8b8c1d33e9d86aec0edb0daf33)))))))))
    (br 99
    (pk 0 0 0x0)
    (br 162
    (pk 0 0 0x0)
    (br 111
    (pk 0 0 0x0)
    (br 123
    (pk 0 0 0x0)
    (br 117
    (pk 0 0 0x0)
    chunk_48)))))))
  have chunk_50 : ClosedState (140 - 8) 279 (0x2440010900000000000000000000000000000000, 0x180430c4100000000000000000000000000000) :=
    (br 129
    (br 162
    (pk 4 14 0x3f0dd371824e6e1d37a4ca6c506dafd5749)
    (br 113
    (pk 8 31 0x11c151b3fee366c96c5cc71b8082d79c41f8257a8d9748e751f54cb698e5a95f5501fac7f62ad7cc5f8cc40a7d073ec14b5fd1be298a4f10c6bfcf2f978344a14bf265781f8f8be032457a52fc58cd01b9a8b51023b36e4bb06dd6259a68a6183f3125d79abf398a6627186762a6cf8692f3d69e5d0958b5e12f9a3657824af29620773076a5d6327fd456b0eac48e1b7ad31cca61afb3feb4f7197434f6698738d1da6026b46df3a238c3b5d320a09017d0751f10c2dce355050c9780fc698a9619a2d3af5e9abf0c4023e6be903f1565e8b25afa3)
    (pk 8 35 0x718946afebdf6c511d55ba230a3d24b3c0d338f82a33d4432db1619aaa98ba8e0511f17702a2d8e6d8c5f6f8d4e7d1e91c0e772b3883dac0f8ca9d6f2e9abf239c5ac7a7d523b9bb98af63bf85639873475e43f6259b1c987608f4fe6afc7602b197dc65e38a2c04a41f2f3fe715b01b2f7f18fd58abc5af23f227259b6b3fafc55494bc1ec505f9f88a622a915af0496d25a365b1e83c84d363129732e51389b6dacf85ee30730cc75b83ebaeb2d3d7c77758518bacc887dfd9f2d828df885147c43646bdadc14a586e767cb7348c73fbe9adcc707e699bc7185c5c679ebaca7a8a4b2db3e2bafc1f874fa918259b5dba439b750d826773628eec706e4e3b9c5fc2e58c938adb524e125f188bf07e328d99e8cbc62d7ee6c5fd17cf55558b929abf6bf1e90586025d18b83fe3d3)))
    (br 123
    (br 100
    (pk 9 27 0x73638e28c94842832159120b1242c58ba2c7f0760a1a3ec7cf33c97741f07d2ad07c0ac75a846c7118ffd846e622f3d48abcd8e91c54ebf796ac8b36c31cd870d24b6bfe267a11083f3d713552919f44db30e6773313b8951556535fd2259668978b222c9910b36d53de43a603f712a218b01fb898733808edd63d38b4f5f982b22b5513626d1cd7eb271773fea2b225f8b269b983807e859a9a57a62a295b919ff513b8eee66df10243c07e0e4b35fac809b4bc679787c65163b039d4a63d0a8ecc70db1761b15ba17e077e1b44db7ea23b1eb8952c9ab9e36bac2ed2abd476a45ef20a455135b14c38c9641b66a9d192c5f853712cb3ee62362a189bed34cbc1bbf75a9c7a4b5141ae4597f27865264a23cdedd354cd07e152f9b467b4f30e25a22392dd2c4a1929488ff6df96aed10c143ef2192f82e280eb16b22ce207cabeda2b3c14034528a97c2bd625cf876c4e22a558bd431afa437afc0b8ba8a2f29d7edfbac153792cebcd0ec1f8488d312e8c8b58708865566a82ec1b3789146388fb74ab388d6feb8e235a9ba07f8a7587c14dd969224bf6c5c3a84c5a6c62710d32097d9aac891dafc55556fc4b16a757)
    (pk 7 32 0x2f2513c0fd9acfb14be4153a8b9c3cb2e6938092392a37f6417516546e5a62d72c0783f513d37e0e3b88d8ea7511df3e3d5e904040eb7b3607fc42d59f7707b8855a61f0266725355888ff62fc2b9e5905d2aa9c9b7f6082443d061503f0d893e9bfe0f8c8ac05165a2ad644f49d742aae6a22a597725659fcff9754cc5eae629494d6f055cebf03743))
    (br 159
    (pk 5 25 0x58d74e6844d55ad7e5b2125b6aaf7d87c5fb3c1f9a6ab513e8dd277e9489e8b)
    (br 111
    (br 110
    (pk 6 21 0x476b721cf2c96a5e35f96a8eaadc828a47c5f8f6d81f2a1735b813dcf11bb43ab9adc2f473cd1b15f57215a23fd8ab84aaa42ba5782a3c1746ceefb3f8dd738a7d)
    (br 98
    (pk 8 25 0x10ae59ac5c3cfeaa9e4146d0b6efc15565a81c420b80aaa1aa22f39e59727905f3ed907b72a2af8fe3e2ff68f6fa2b8e55361ed367d5c83c0e62cb150abff183d0f2f83a4b20d44fa07eb0a2878272db9965e381f7683dccc4ca31153db121f6d8c4462fc565ee61a5106dfc7f21d6ec308427340414df95543d58c7c5024c3c26c53d084bd69658b8c36267bf95523bd97c438a7595e3af)
    (br 124
    (pk 7 25 0x38d8bb76f9b22937d96d46d9e1a537886dd257698bad1568c5a2d89bc5d1b2fb3dc662c31da45250aed10c314a3f5738c8eaa6283eb5fc7b4718bad48a4cf2bdf8c50ad310cb4a508abb14ce1a5c4e647258bf7a96d5577402abcb)
    (br 104
    (pk 8 26 0xa25ec5864625a92cb4c7afe5ab14fa716b70f1957271039678c3d5658f58f2310f75ad8a4965b71b9852d6edf824b5d67060f5b36d7f1e8ff379cdb712b146e6284d5c7371b8b5bb0d574711c5b5adc5b5fd890671d5d1f873051f37fba5a23f507aae136f60a3746c3522a4c1f2fcfaf507848f1a51ed6a2f96a78e32aae8dada5792cf6e31be283e4a53879a245109d71c0ff1c454d895fcf217f599e291f2fcaf737a8ca5a8b714fbafcab8df171ccd6f5eeb14ebf26da65b0ddbf7f2bd7d085a42b51797d1bcb)
    (pk 9 28 0xfb013db1731cffbf2512f19c71b055540eeb14891c36cfb5b8edce639ee32f31c538e921c3ccfffc091f6d82bcfb3d8eb2238fd5d27f54f4fa9b717369b170cde34a3d7a85e8568e6c5d9a31d6ac8309a3e797b0fda63b77aa4cdb1f64586c5c644bdd61faa85eab07bf895552d5636db17759c6fb0b8a1cd4bac67a16d868acf65587d912f6e8f586c562e03bfaf1ec06c9671b9b9cc33d7a82716f4ad3cda0f6d8ff37b158b821e7c731f17968b76ad33ed48a77ec6bc1aff3cfe6184d79b473291eb12ff121b605beead096bf11d54c4433d98a4bc31d8fa26e69cf04e16a38279145ab1b34054f128f815ba5a87dd655aaaa29bc36052dc5ebd1b05eae009b8e6938d9f50facb27d25b4dcee0ce604b8fb44d8789b79108ad7ed6f9e66876e5e8e2adafc12c5d8a4d965febcb6a36b95f38d1bcb)))))
    (br 162
    (pk 3 5 0xd91eb14be7fb9)
    (br 204
    (pk 5 16 0x212d425d63d191dbab10c0906c436473c15c5860271c50bf25553ff0b57af)
    (br 196
    (pk 7 21 0x36cb2dd255a06dcd26f50d0ae8d792d1e0496a3c979a3f42b572ca3d8b8cad17e42f531ef42447c55cff86931c9b1951e535a21cf0fbd73e55dfa1711ede67dc45fa88da7b15bd586aa9cddb49b7d1d99e7ead2aefaa28d9e39ad88b4abd7b3e373f908ace6f53de295e63bf4172db14e6d31ff7d716187c653d)
    (br 96
    (pk 4 10 0xddab908c815eba5ea7f33f3e31e11)
    (br 113
    (pk 7 27 0x4a0525af62e0438c91d69e38ca6da2ce796d554d95ea60777657b5bf447a2bd012297759f5e2f2da374225af681235eb5d2a2a72faf58be68d8dd8f8097fe04a914e7924bc7c4d8d76835ff17e88a66f23bdfbac5cd98b0ad5686122844f661a92d714fd4b)
    (pk 9 34 0x2d1c58bbd56863d0cf46575ecb7626e8973a6532c9bb0923f08b22d370e930d7a95bbab25dd46f363a5eaf764b6c49e5da5221b76c5dea42d32cad0bdba954b6055195da4a7a1b7f4913de0d70e6ca1309a5245ea05549b1d470122439e5b625e375286b2290aa936ed8b8cad02abab63ae8e87b3781abd2f1367a47f551b5dd2517e4d9082ff5406d6989cfe29bcc2f36a947a42c5cbcebc2d7ad79089b2f74b8769b34968f10d10a61b47b4f12669364bffd4e13612f529908dd55250268f3d287faed5bdcc2fe3605c50bf06da7f258ffe82a13349fb721dc5b099ef4230ff3376de17e64bc8b9bca1ada0a57a6cc4f1b76b157c4a376e47c1f928b21051bb0996d46dacdd2aa3ef9a6f346d6f78e25034ade6025ea19897c35453f1d2154b79e7b876133df08b0f75fd51db835ef1e8bcc5fe45eac741526ddb171c4beaac54de6ff8f51f0105dbb29a45197cc125b51b1b9fc3df5fba8d8bf69965fa0267a11e8cf550dacfb997857922f529a8723a3679aaa3d32bb58ab5))))))))))
  have chunk_51 : ClosedState (140 - 8) 279 (0x2440000900000000000000000000000000000000, 0x18001084100000000000000000000000000000) :=
    (br 133
    (pk 0 0 0x0)
    (br 126
    (pk 0 0 0x0)
    (br 136
    (br 138
    (pk 0 0 0x0)
    chunk_50)
    (br 149
    (pk 0 0 0x0)
    (br 176
    (pk 0 0 0x0)
    (br 162
    (pk 0 0 0x0)
    (br 168
    (pk 0 0 0x0)
    (br 138
    (br 121
    (pk 7 22 0x8d916eec480b7c348c022329ae367b0d514ee021f7cd27f43d5583e8221f8d919fbbe927b0d01d307a8525ae467b0d01457e0e21af3de5bab8d3af00e9af479044b1edb124b5cabc2be885ad3f014687f7c6b6fa3194a60d7715732b6d3f02255cddf36ffe86da6ff6de3debe287a6246d8fafca2d7ec573)
    (br 115
    (br 109
    (pk 6 16 0x2c4efe2d9b354b65bc69c4bf0098b1babc09e2fae6fcda6f991f569ae4f0096d155c55df5a66774b9d6f310cf57d947b0d2dc0fd048bf5)
    (pk 9 27 0x10d6d0f5a4d166b3b91fa862a5f9bec710fd95632126bf1f6ea8efcd7460f98e429b0d07b160fa098beb9186f11081fa2d1e1a73a36e90448965446304410d9b58dea1a457f1615319be8d6f6e848c74d9bf2451d570502b7cfac335f7e05b072a07e4dec76cb09af8f33af1d42dd1a68486011426137771619ac4f20bd4ab37184d086d8c3e67c4f2103f6d90414411f8b1a6f20231646dd0f98c5f22c8bdfbbc57eab8d35e886dd1db8f323be9ad6310fc8078afdaff7c348d90a1f0ca0d5c5f5581f83e27a2d863293df82bd9d7364dc3180ba6f651e4de8d8b825bf58cd9d76f91ced5a96f6b49b740fc1135f908cb225f69be49b0788d1608b741515f81f8156d44cac46d9040e9303f0fb12f50d230a376eb7ff636192d97a7d35a5bac607e32a440ec5c96fba8b3bb1c63eb99bf96f86331e88847d645f66bff97bd8e9310c4282dd61b54d901f80ff5fadb171947b8905ba6bf713b98c2d852786321a441bebf8b01fb83a203f16f675c07fbe088e26e0228465f2d718b1dbac361cfd33458cc73742644c6fd10d264d82b7f655e69d110be8c817f96ed5c0955c648b411f157d731c1522b6a6ab76df510d7c8c6dd7d8ce244155d1604a20f98d1ad))
    (br 78
    (pk 0 0 0x0)
    (br 103
    (br 120
    (pk 8 23 0x696ff148304be62b5bc437217ed6320c8fdbf46f159ee31a187fea0a5adcefaae212a21056210fdb3d37b1c0dee5d7b6f98aca1caeca4ca2cf6fc5fa4df32da55a36c5cee3be4543825c4c3027b07edd1081fc918b728cd930fca91bd5379c6d25bb61f8edc48b1d4def9b2277eda46deb84c155fe330fceee3844b7b8f170dc1f885917ab1c07f262d7afd86ec3f4781fb1731df37dbb6a4d6dd707a15b22a6269a2281fb8856ae05e30cd148dc980b0cc8ac9ebba15097d)
    (pk 8 31 0x2ae317dfefdf67deff5b09856b537c5609bd4374201b18861a7159f31ca324d935c6c2155d6a02f98867b46c1f83983f47ef83d635eb178cabc988afc0b7ef546cf6bd3f98ee8b186509fd1b3d8eeae63ae44b7c53dbd464348af2253516781fb88537e55a4c43f2be01fef83c4358cf6d93faf4be42cf6292df7f86499e862de814c54e9fb3c76c38dcc7ab8c73eb916c1fa3dba21926e8100d14999ff561ad19e840996a9375b743e0a6b315e83d44dbb8b64647a8afca8e76f0b4d9629fb7dba55ac63b108131eae9231bd710d2c31e97d451e2af5d31fcafe36c82a5b96447df83443bfc569a305bc60e9d557711b72a0fd5ea293299bf04c7a1683f73629ac1eeb06c57ed35bc675c732101fd5cf9bd69ade5ffd))
    (pk 8 28 0x3f153d82969f42bceec707e1a467c5a2bfc492de3cdf7d05e362915f8780fd9c67a2bf3d82f18bf3eb36c56236a92dd17e8afd8bc744cfcde36d566387c04c9f76f11b3e58e55bec76e96fbe57b647c1f71a6f645f63d49e6c63b0e07d8eee0f8d22d3738fd42fc2835c78a054ceee5f07eb7bb59b1e8efd65318f5e2d3738c69d7d7efd0f4f7d75f98f167d2dafb2ac8325b741e8f51679ec34fb0a6afdfd7e0feb956c89dc3bc5f38c4ee54097d07e2d3f7daffff03e128b02317d737249935fe2efce21f29363848ab5f8cd6d9312fa0f5bce264e38afd6ff0c457f258662fb37f7e4f1160fcc5fb2adaefd4118ae345b83195ba3750c47fb692d71afd106bc70f450f3ec96799164be91477f64a2ce622b57)))))
    (pk 0 0 0x0)))))))))
  have chunk_52 : ClosedState (140 - 8) 279 (0x440000d00200000000000000000000000000000, 0x2018001084100000000000000000000000000000) :=
    (pk 0 0 0x0)
  have chunk_53 : ClosedState (140 - 8) 279 (0x440000900600000000000000000000000000000, 0x2018001484100000000000000000000000000000) :=
    (br 165
    (pk 0 0 0x0)
    (br 135
    (br 162
    (pk 7 21 0x2b624067474548b83e21c98e35a87c43372acff91905c586023748216eb5ae7474dd7376d5a7f16953dbd0dff92c9116a32e7ab18648a13745eeacfe2ae0c76ab07c5e55b7c0cfd7fc39ee8dc433b9f4b40817f1814446e81b93ea4c43f9bd854fee0dc5a6fd6f9564d9ff2091b0d727d01844d70100a2f247349f7)
    (pk 9 28 0xd3c35f2024da51884acaa197ce64f0039eab8afc5f322b33c34d52d4129320c5633e4b1c4803308700a3f0bb0d20fbeae78ce3471a4a04a5b8dd8afc064a38ed37338fcaca457e8e4f09ec42f99e064f0d922bc68064f328ccf66a9109f251b22f783a34c4a3e33fe9bd43644b50366cd51d8e464b6c3413759e13c8fc66e3d11b92cfd70e32781d6e157c635421bbb2c30f8f5ead3279048b894fb097a8f4680915f9583e677c018afdadc8412c268db5dbe3709fba4306a904a5485da96e737eae49e07ee9e09c0d51fae4faed6f93ebc02295f93de83192dad0047c940fad0b5730edc0d19e41a61aad04c4b0fe5f613c826ed6e07f6c064ad75799c9641811b7b32462414961956ee6191817029f9dcce07ed725951563743c6f601f709e7b17c9bc0c5faf03f4b769c9249922bf390689e8b83b2a33adc415a80359775ae7933d496a043d8d3d00fcab10ce6acf23af46572e2dd6bad22bf16b1207ee75eb4c7a2aa44c3b889e6a321a562d0264fb9f2297b1c8f7add09b2457e0de7732581f8e62789515fe782788dae1fb122b03f03013c469e39cb719f82b403f738dce8322bf15b1698b4068ba32f))
    (pk 0 0 0x0)))
  exact ⟨chunk_37, chunk_38, chunk_39, chunk_40, chunk_41, chunk_42, chunk_43, chunk_44, chunk_45, chunk_46, chunk_47, chunk_48, chunk_49, chunk_50, chunk_51, chunk_52, chunk_53⟩

private theorem chunk_37 : ClosedState (140 - 8) 279 (0x40000980008000000000000000000000000000, 0x40218011010040208000000200000000000000000) := chunks3.1
private theorem chunk_38 : ClosedState (140 - 8) 279 (0x40000980008000000000000000000000000000, 0x40018001010000208000000000000000000000000) := chunks3.2.1
private theorem chunk_39 : ClosedState (140 - 8) 279 (0x40000980200000000000000000000000000000, 0x40018001000008208000000000000000000000000) := chunks3.2.2.1
private theorem chunk_40 : ClosedState (140 - 8) 279 (0x40040980000000000000000000000000000000, 0x40418001000208208000000000000000000000000) := chunks3.2.2.2.1
private theorem chunk_41 : ClosedState (140 - 8) 279 (0x40020980000000000000000000000000000000, 0x48418051000208208000000000000000000000000) := chunks3.2.2.2.2.1
private theorem chunk_42 : ClosedState (140 - 8) 279 (0x40002980000000000000000000000000000000, 0x4841807100120a208000000000000000000000000) := chunks3.2.2.2.2.2.1
private theorem chunk_43 : ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x48018041000208208000000000000000000000000) := chunks3.2.2.2.2.2.2.1
private theorem chunk_44 : ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x40018001000000000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.1
private theorem chunk_45 : ClosedState (140 - 8) 279 (0x40000980000000000000000000000000000000, 0x18001000000000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.1
private theorem chunk_46 : ClosedState (140 - 8) 279 (0x440000900100000000000000000000000000000, 0x1100018001080000000040000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.1
private theorem chunk_47 : ClosedState (140 - 8) 279 (0x440000900100000000000000000000000000000, 0x18001080000000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_48 : ClosedState (140 - 8) 279 (0x440000904000000000000000000000000000000, 0x40818009088308008000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_49 : ClosedState (140 - 8) 279 (0x440000904000000000000000000000000000000, 0x18001080100000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_50 : ClosedState (140 - 8) 279 (0x2440010900000000000000000000000000000000, 0x180430c4100000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_51 : ClosedState (140 - 8) 279 (0x2440000900000000000000000000000000000000, 0x18001084100000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_52 : ClosedState (140 - 8) 279 (0x440000d00200000000000000000000000000000, 0x2018001084100000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem chunk_53 : ClosedState (140 - 8) 279 (0x440000900600000000000000000000000000000, 0x2018001484100000000000000000000000000000) := chunks3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) chunk_0
  · exact close_prescribed hq (not_goal hs ha) chunk_6
  · exact close_prescribed hq (not_goal hs ha) chunk_30
  · exact close_prescribed hq (not_goal hs ha) chunk_45
  · exact close_prescribed hq (not_goal hs ha) chunk_47
  · exact close_prescribed hq (not_goal hs ha) chunk_49
  · exact close_prescribed hq (not_goal hs ha) chunk_51
  · exact close_prescribed hq (not_goal hs ha) chunk_52
  · exact close_prescribed hq (not_goal hs ha) chunk_53

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1.result
