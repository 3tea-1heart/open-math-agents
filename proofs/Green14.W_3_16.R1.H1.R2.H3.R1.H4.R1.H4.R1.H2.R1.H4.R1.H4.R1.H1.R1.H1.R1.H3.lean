import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,false),(148,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,false),(148,false),(108,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,false),(148,false),(108,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  have e120 : c 120 = false := hq (120, false) (by decide)
  have e122 : c 122 = false := hq (122, false) (by decide)
  have e114 : c 114 = false := hq (114, false) (by decide)
  have e124 : c 124 = false := hq (124, false) (by decide)
  have e128 : c 128 = false := hq (128, false) (by decide)
  have e132 : c 132 = false := hq (132, false) (by decide)
  have e123 : c 123 = true := hq (123, true) (by decide)
  have e130 : c 130 = false := hq (130, false) (by decide)
  have e134 : c 134 = false := hq (134, false) (by decide)
  have e118 : c 118 = false := hq (118, false) (by decide)
  have e116 : c 116 = false := hq (116, false) (by decide)
  have e138 : c 138 = false := hq (138, false) (by decide)
  have e140 : c 140 = false := hq (140, false) (by decide)
  have e142 : c 142 = true := hq (142, true) (by decide)
  cases e172 : c 172 with
  | true => exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116, e138, e140, e142, e172]⟩
  | false =>
    cases e148 : c 148 with
    | true => exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,false),(148,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116, e138, e140, e142, e172, e148]⟩
    | false =>
      cases e108 : c 108 with
      | true => exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,false),(148,false),(108,true)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116, e138, e140, e142, e172, e148, e108]⟩
      | false => exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,true),(172,false),(148,false),(108,false)], by decide, by simp [e120, e122, e114, e124, e128, e132, e123, e130, e134, e118, e116, e138, e140, e142, e172, e148, e108]⟩

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

section

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xede9e7e5dcb4aeaca18e8c8a88868482807f7e7c7b7a787674726f6e68614e4a47372f0d0b09070503020100ebe815110ce6e3e1dd190fdf060413211b0adbd5d11d2dea17d92be4100e08d3d723cfde27161f18ec12cd33bb3b251ae2311c29c928c7c114261ed6d4c5e024d8c33dcbda392032bf41bd94352a75ca222e2c483f34add03666d298cecc3c303ab146a8c8c4c65d5843706cb9609d4b9691b264c0beb7b84551a6566bb638b557a0a597c2b0baa3695044bcaf5f4c4f4d4953b3935c52559caaab63879f546d73a99e813e5a8f629a997140679ba4907da76a77426559a28d855b957983898b5e92

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 4 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000011000000400008004000000000000000000000000001, 0x1455d5548000000000000000000000000000) :=
(br 166
(k 8 16 0x146730c8f400acbb40d03ab2bb935a7681c22310347e314966849854622f9ad3d0b01acd00824b759ed3ba287c370ea8c011c924bb5a53074a64907034178a82a1a023138c0fc979f9e8183a833b80e23008afb47251e6b477c2f3b9b42a17854347f2a0730a3111e387312cd12c1109ad224620fc88c89391f416090f83ecab6b8a99aeeb24a3f84aed24e7a5ced668947c2a1680d2a0218a5c5e85768541a012483892d7668040111868fc44431d99c0220d0ccd22809787c2f3387ddcf6a40fd4c0c4a1659dbe25669895a6681c1f90488cbc1284ac9a87c2532d126a1f07d84a2d6b8360e1f04bb81a06918a8ad352c87c1ff6d9d)
(br 144
(br 186
(k 8 17 0x2dab4fa4913c323d0545a361eb8afc17caac62990223da98101b7902388c4ec075a18c3f52b3390d156be114b8bc3e39cd334036b9b5bc8c27cb8333d2f0f908193342ea47a57158860336b342166a7d6856696f072adae40b5c7fa4fe82c10c08c41c49204840ead1d01f812d8c4fa6b2116c927dd76d0c49e0c47c440f9a25d9aa52b839c99a11158a9228d856fd660303918fa311087c161ab22af35ae2f208449209023963d11c0902313e9081904afcbc49411053c1e2404d08850227e686134a0ca9a53b49996cd335f48c9311a240d24a241f22d4108c620366978d9220957012811221e8904a048c6d643e865021ad7151265f71088d655cd1f9d)
(k 9 20 0xac16b3d700b3b81769e63cead47920ad03f9d4a74ec06c1810d1463d0185a4c1242c249633ae026149eba22bb4869d0ff406193e91e5823a920854ab0a8362340ce9ac1b2b090460ff9bc0796cd3888752ad1901f62e81d5adacd082070c964139f129e6a4a954061c61c361fb0559f520a9659e24ad41c2ccd1196d662f047962aed19335f4e420bb73c2a0a9c8cd10a1412b29d76812ab151b5718e39086cdb4218172ae2b31a83acd13ecc6685817f8e4be55c61f2d3a668252b52664c8420425fcb36e9cba04466624c0642b060403230d2b5268101c0d3a23d721416ab6d1505dcf51849f5ae6d6682c07031020e038275c466d152f2ac092cfff31183e58072786cb6cd11e5839a46a4da0f5aaa122160ecd3e88cbce6e48124b1ced08868227d10a3a0dcf12c12664202242810920411211d5d1f49e0892d2eb21631fb212082c560a9d4fa49044856425b47dcd084be698d436b2cd9d1f))
(br 148
(k 8 16 0x31558bc79809aa850590527563244637f245aeb56121113c2a7d1195213321a0480b4b2e8344b3133ed940d0a8dc5d24950cd9f5ba55465a2a4b52bb65e33c042ade2eb358ccf4abcd3e2321324e29f1520159599d492c90bf4b4730bf77c549197caf3a1200800ac96a767c3e24834640d2ca18420fc92d3d46cd114513b9ed328d2a3e1f413961f4a8045417e82a011129e88e8469127d973aa30046e9739d996482490c46e493a8547459aa467856b474b202412ad120085475de4486a782bab190703)
(br 100
(k 8 23 0xfe83cd60e9547c839a038253e0bf4d41ab588c073e8d5320f97ddc3ff9a5a1506efa20a5c5e4b03e581917a4482fa110387c5f935882579a091ae0720ab47fa4fea982207153327ccf350a815cf5f43fd09f69f96660cd5408d54f5f7345f60661103aa8bf352a32bef8330343fe820b5de643bb5c4f7387f2675184998f83e2a00fb209df7432660ff8540dc6346153b9986c7db604198643333a8cb23d1f85042665953154227d0ff4135b9207d929fd38919e3340a7c2a6e1d05e934314c2a3ba7c08ea8554d68382fa9979642a962306a33cfa986787389550232092a60e237715a8111b7cde9ffa9890315acedf15a6897dc998d43e153f)
(br 152
(k 7 16 0x2d64a7cae1602d22452d69808ac014882c1c3d05f245012b8e41ea34f8887c1d0369e532b8e73c029602f917808d421113d0387c278c45f433d4fe8279e8be49299208659e8087dde4124e48ff43ba7cf4962a87aee4b17b243e4269b253e1f90b3588a6ea7fc7e2f20b1c3e675228d6592c74f8e4010050e354883c3ea363ac968cecc1dd52162b3d08a5c5e410bc22724bad)
(br 135
(k 6 12 0x439e660efa4624533c0fb55809d4463f1f0b708e273c7e3e5c88c0564071f96449188fd043a0b80e3f39048773c021c82c0b1fc0ea4323e94d04cc03cec1c033f5a15)
(br 133
(k 7 13 0x2e44905dc020085415191ee48cc00946db0b0d0161a1a2dd69970bec04cc0d428e42b2a0ccea15011d102663d0cc741a420e90424348340412730787a0d0b01acadb0353c5c0f1d59ad)
(br 96
(k 8 18 0x12a41885de150300c590185c0839339c45c97534080d0b150dca639569799996890189e3701908c524332984f811703f281298a69e0623410c47e0319d2a0dcc56e7f03598ccbccf0dadc02d35900d3c1f99c621603a180e696e93e3f808cc0cbc17c046d7e0b1dacd684330accea5e0b810ce9f1fab5028732398cd3e0ee041f91894c2c46827a209643381568ad5f650909e022c9d4c4016f8cc5e120dc34ba0a8587fa33091c901199ec08e51400cfff56b91f9d408d7f6b12eb05bc3358c3966040a804dd063d0ce3d6f33091f)
(k 9 23 0xb0eb899f3b81b4c3e509d6626386ea10fd8d6d72df5c893c04ea488063e771d2443fe80adc0fb2bb1c5d20f3c0c03d30f9f83d01679223d248774c24350f482570f4830624904ce31770305fba69f31c041c3390cd427ccf8770f8bf74c8da205f2057cf245b1fe9ac047d248851524a045ce61616c7fe6b798026f13d02912985e627fab3705f21b96c2cd291179f434285a4045e0d5d017370b3ec4818ee18868565400d081be66d330dd560d1910c508181a162a9916ca65e608c9075c0d0095482151d02e1d06808174980999052a56188dc3a0d24873c910a2b3e80874ab358be40d64013a9f4bc68be9a4565b02c6b3fbe96d64008be45e674086a1a6484190a9cc156ba850c560ab5c5e2845f21f91b81805b04b7256464808cc5939b446616151582e5d07e46e0772178d647c8bc839ea6953f0ba17c8bc2a333d069ba433a8d259a110c7a750ab386e6b0abcc7e0d1b06e1d2f3796459c30a878180d1eb740ff1510d3e3d332b0045d3a9ea5c8141248d7409fc4202430de065e4133530542b108bb3c172992e2f0a81f2062b3325c2e0d41778da3900796534fdda48584135369dc4318a24823f53950336707aa966fc0d0342d7e068cea624b9c1a150f0342c0d5083ca60b4b874851fa083e57e0642924ee310acaa78a695092334a8b858bc641c7d2d8fc5f598c83ff508dce6194086881155c86a7ff4909ad)))))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000010400000400008004000000000000000000000000001, 0x10000001455d5548000000000000000000000000000) :=
(br 100
(k 9 20 0x350685ecf1b3b94546153691f21f054179a86c7e4b1e826b4a21f2d01c6783874d4211f0d60e1a8664c3e0682a1b0f0f9dbd92312032ed073e874843e0fc80f0aa20be49a1f11c1c071eeb848892d83c2f3516855f435531ec2a511ae391832418648c3a1da361e351787c1c0a6203c1fd6c9bc1ceb3e8548c760787cc47b378d4141441205357687ec6f3bc7592502a0aac9287b44a99dc4a6d476eb442528d6d98070280d441d068241e90814460fb00a6aed0341346a20620d1b1904bd876850ec0e59311f064fa1f15256eb45e40f54a7679251da6f239d83f6671bf7c659ec95e46c0683fe4a77338f8fe64ae48cb61f339aa3701daccef65bbc8ad48a636c8e0fda8d49da510a45eee32028a30d0941d44961e678c42f07ecfa0a178380f2256879a8a312989dc463f9a54824f2d1015521da0a3d254d9b55a36a205eaa79191e5ba2b4185efa7a6a07495ba470499d52231f27)
(br 96
(k 9 21 0x1241a035148d863e8359a070070647708461ede09fbc0549cf510731ebe8448cea0700e42925b92a595b82e69a8a1cb0ec5ec301c16cd228fa46a210cd451e32fd80d0193d2a0e1113cd43c6cc4cd7689d6e1e8687a5b01edd9a623e289564f76bbc2d17a58f5f44198cf4c41118ac8113d14222deed0d06ba5418f4c52ecf24838e6110f41c4e3e225f462070f8a21b663e834651e8890c43659e43cd43d07d8f66591a86f34e40b8436e25393d8c4311f83437da55fc191b9fc1bed65da1a2fb72ac424a0a28b3c720d9f85f6e2516d0c350b3d0f49a2702834f61241a727b5b948887a0513822a13fcb87e17f83f030289c6c3d2589ce42376cd01ad0d744050380e43b7c167a07a0e4d2c9cb783ed66034c4222483c48510711bd80a1c8447a0887c4a3d6eaff64375900e051287dbe183d079c87c8f679a05f24b22c8a42259e6e189a43510bcb229169cd699ddc0d039240a4b08dec3735bcc1f92e85d014b034440682bbd562dae918945d1c81438c350e6f6abd896fc05129183f68439bdfc141114ca896b402d69c61ff07edbe0692ac87f370dc34372f03446ec07791500e0a17fcb67667089755c83e482507591f8de02a2724450bac9196e3f3d0524d1780a3d2682e54ff2e91d4923282cf43ab3994148bbe568aa86b3229280ed95999c7e290f5748a8e1b99d9ba26a225bd5a590dd662911b34030fc325486ad018a512ceee249d44a5db3b341be4ca7a07aebbe954d66918448fc3fe7acd25988923112c28f80a02a2894372187c4b45231553)
(br 162
(k 8 16 0x50fa1e4649816d463048d5da9a03b5d561341a9e430fbd8350355bce381a1f39250455d3537ee81a80b442c158345e0235cfe6e0d051cc561206134aa2b3185c04a626848a4851ffcc552900a1e01058f30f0cb78240d08826edec0784802093d03025b4b66c03c16596524868e43a0fc81494cf03f43a1112439bf8287f050e9bdd9b4bf2912cad683a11368a4788585c73009d9680507f45e160901fcdd9fe4040c0cb440e090ff9ec53006b405259c81f6865c39bc07171cc28149401d69b41995034b60507e494a6ba0e71cd400d695a0652ad45fd2bab40a4ad159b3)
(br 108
(k 9 23 0xb6033f85d673f96ca23b2c8bfc6700103370689c7e0a36069449609a305eb603035fedc352ba9842270752c62138e43a552c88872572c828226d04e6301f68bce4f6368e55eec03660dc049209392062b090047e374b8965e03404329a0a279240a27288880a0ca0a390d7f1d405f3560a110d09c120325874a41b8292c167e9e19fa3f1bbd92cae3b378e4ee0528a4855191a8160fd10e81e01030921d11028e406de625a0141ad11680c04ee07e462a209e37ed01289249ecc06e780422018189cc3a0a110d258fc4e492ded02c8629924020a0184978963101a627f138881a3f050924ed1024b42711dd4dbb13c024a44474258253f2f30245a9a33875545e92db367681a49090e94c85024441a420e92ce4165daa21a62052502c514d072cf0b3e94816427b325461d311fc3a0fca8d2e28c2d6612a8c3cbc5f8fcb44a9a7705284a21ca44622b375222b0e4ee511aa393464a4211d119502c6268894b295268bce3ed11c4edd2c84af70f11c4e866a0a18884659098c3c17d83421511a8c88829310e83f29321c16191d82bb9b41551fb44a291780aed258bc3d2272189fc07341f77522255995867dd088c82b010ce8832e603019572b530aa433745ab34db38fa9b010486e7d028047e5bb13781864bc0dfba02212985f62506fdd0e94eed3625310337432221b8bc320a01a21012982774675d36958439102844339a9a005f4426b1b81be66689c4a5318b3f52226eacd6cd3f0b3d)
(br 186
(k 6 12 0xb702545bc3e10e6f51390bc5212a8c7f36ccc35b8a21b5b87d1cc3238873566d10dea211847356e72b20447a8eda67)
(k 9 20 0x352289cda288d43c059458e19079683e3d15452620536a381fd907c1e8ec739b30638787d44723bc0a1d510f80a02b54da1d512d4713bc803512b8a27f00fb23258440f769b3907d1ecfb441b6c3a1a5b0f7da92134d44f248d41c3a0a769da4913835eced3b46d46a2088149a0d044199302bca5cd48406924d56e51925da0700e6a117686b34847c069089ca2030afb4d16838d43ca241fb49b1f0b734e4248ac167d01c723e669f4161fd27d80e1d13f40a1f1c80e1d6f668798815abe7adc9320cec6782243264e3e2dd46ae02aa806876c85fe57668f8158caa81fb078f98a3851258f87d18a2537da460f838270380fda83513b512ba35118682ba389c0e3ec7cd39064e6650799b6aa52d88c191a8323507d945bc5b4df697d98ae1f01c6acd092c31a8481c070690c9816ed0500fbd83f684fd1d9a988fa088ad06ab3e98b348c0185ff058ec4f9289513d8246ac36f1b1ed9a658186a052708c0e4b02a1db8cf1aa4435830f0066a121459b263e07c1f21a95d34049440b2f060fa140a91b5c707c169a814af6e8f46045da3e6f058d4e56494189d42f94b935421ae68743e768ec24947b086ce1f350fe41f0480fd60600fd7b5b9cc1c3a35d12091b23036b7071f2500b051287f3c1b51b74d735642c9bd2a251f0ffbba04a5ddaa30f807e8a43e6a57cd33a3d9a984e7d1c83d3502864a20fb3037bb23d98108341fdcd470bf4ce593cdbf694c027b1b58e0129ca8059b97e091908808258c8dc620239b39bd1))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000010000100400008004000000000000000000000000001, 0x14000001455d5548000000000000000000000000000) :=
(br 160
(k 7 13 0x9e1f07cd5a23f3441e1b46a3f46b71dc8e510085ac88e07af24f47648111e968220fc90b216056fdb87f0c66ee3fa9059c3771a8529e264f49e292c8087ecc08445de0719803f9998dddea1777f0280d19bbadd4606838ee7a1e8a6840a3f0b28c07da08cd2e294fad)
(br 158
(k 6 13 0x2a52a0fb75520e9248255028d4211e97c0ab20146c6abfa9472a53af5d34aa99920bf4820fec5f6a6514aaa47233ad)
(br 148
(k 6 11 0x2a582b1889cfe8ea9010224b0280262494759aa42c10a54a939cf13d82a99fb7082950341fd13cf8582232a9d1)
(br 108
(k 8 17 0x5f39c1a0a17cf45e4b14934647791042694a8d5ce0a4b0896e8297c5e299d158c86a1d83c88ba412f81407e87cfa98520d13ec373d1792cab189245e248944eb20d27c6a5341051645e6d188ae18aa904f429d58345306a09dc5e0abe0292ca228f180af34883ba986d5d64772927d0414bba1d444135471390858310b1a8142114c15dc28f19de54514ea7c510b271cd481a51db9564a87aa504a373cb81f9518952eee4d0142989eacfe2244e861d348ad649a2f9209e8d654866ac1a1490c1e6239058383a3902a589fd0920e31a320a84524b9f4f0842b1e8754d9229988a10be725de537f195222b82ac8a41d08b8c0a9a3f92c3f85a5c57864e02044a41a4d17802bbab852e22b39b446a1627c880e4902894fa4f25879c64f009dc8339a933)
(br 88
(k 8 17 0x348344601e428e321683ef50792c313b948d51da6c707ca23b07f4d8e4a4fbcca277d10b0fe8e2700a231e82e1d3a4a2cb458249124a29705770bc7df410a2a742f330f82c1683ce416471487ddda3525a9252e41095643302c1fab524816b2413d258a43e0463e35a34f83a7811a9122728e54814bc5259012241e31b74d4461f5f89425208bc6da1d22aa9914894d4eec30f8cba62a8a67cec053ba547a0e8f4ee05470153)
(k 9 19 0x2c56299060fdbbab80b1e92c66be232b8ec19fa93e44f05851bc8881c7c13ed543e931483d932b03e1fd13e535dc1e924645720c882ccc7f2396d06456a30d81c861f064442a8ade49a0a6a3682c9e5303ec0c8db0c1615856320b3d02bb8088425fb03856ee36da3e0ee1f2113fc5eda665113c7ac73916a32298787c191135710231c879ad129e2291c3e334489d926a218440b6e14895be0508eaa613b044250b0f8ec27878447bbe3e87a07128ec0bb36f86ee09f2a250f44afdbac702c876e27f8635fb880a4a1d84343aa8a7843e8e6aa62382d439c4bec35f89c16a1ce28e270fddb9a9446601d1a90367a0bf23e7d13c3e561889c2c038f98e163f9251c853258f831778587d8c02bf07b44548e444a62b004563904a0e3e9e14c963e0b3714f441f78603d86a60383c561108ec93d1281c2ddc736e0c44a211dc790ad3c7f2276d1f15c3f98838440a510fa317c0a0f2a47d278284495461f0ca17e89cb42c7154b6c4554b28acae910f9220f0f92a987a022dc0a9e39058041cd564770050b08c02aebf5308b45460ab07efa9a54c8708d187a389c39088045202dc20a3d11afc863b2a8924f1e8eddc312794c04a20c4b58e0290c0245533547124ccc127a99f14da2271989f532f8ef3bd5d545210889ac663213e8c0a53178cc3c051d8bc551689e7cd752510be8e3e3f911dba2705a362903928522f534883c92828cc3c3e11359d))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000010000001400008004000100000000000000000000001, 0x15001001455d5548000040000000000000000000000) :=
(br 150
(k 8 16 0x11912230330c6a79451a5060ad5996ea3b8555675812c446b52d1b204467591114bfb2a8ed22be489cc83470ca471a968290701dcc5645068ee7a79219325c4b1b0e9068ebe00e45508d566da0d93811f18c5fb0a924ea114861c0e909d483221f18815f409278beda513b9027d0120d288d9f53410849460e5c019da4d020883a760f927d9cc6f28827f97ce2da3e0460fff9b6b3c6f510faba3878070f0e2127d77ad)
(br 162
(k 8 15 0x6b2aa9422ad159022b01c38da851a8b406c9822bf4a319443d21d287ae7a61cc240e0d27e38f95a070892e5b088340335844eca3025f1e4be961e258070e32c0ca6430453c3c8c14ab41a123d01a295a8491be99e796b9441403144c2964f068960d4900f3b56848e6650d5f01c7a290486b0903844ee04ad050b16e2956af8d7ad218287d43279188ade0448a46855887c2d5f0df2df0535a9)
(br 160
(k 7 14 0x1b7b2180c1c4521d4a24070ec88a407f2231bcb0f4aeab6d569be41ab4ec290ffea646f65680cd42414884a63614bb8297b354f0ec2906926051dbd8d8587a089ac1c5e0514a88530480c7505fb93091b3534c288fff0eb51681f22d3931de181e0f56b967651b30f4d3df2880fd5b9a85a51b307f2079147a36761dc564f07316d1f)
(k 9 19 0x438091b43c4b240a3a924460380b5a1fca980a9e3aab44f2997c3c0796d4c2c69418232114924634b4520c9a9105b0846712487f1e18493a834529e792d0ea9e0b224e687078e6398388c1276a636824165361bcabbd80db0cec240a676ea49072a4a4c40195d8641af948a60f0a01ca461e59c42f5604b59081a3e8df562b86dac845284aa4865246126120b1fc842312fd68fa0b0a5d45f7993c5e43491b6d7708c1a2900a420d14be889292481c0a16a216c923f929823da43aa822ed6b0e65ff0302ff75c31ec1d209b41d4f29249440705f2a6490688355159149e524326144f4750f556f253429241c511d14873088387586293b310869231298e2832792ca57c7c2916843290a4c78c0a0df6a618c2e78ba0fb01c52018922fd968487f241082f90701e378607a455dae108fa980ed5a854cc45301f942d584ab4a4094904553248345f23a8847c118ff45607294f7b154d62aa288c8632c240e92751880be5ac8452fa11adcadb417efbc9e35d561d0902a98342350aacc405750079627bd94bc88207d83ff80d5a121d02a98341d0698942921594c48851f54b0d5a0281c523614e7a89a95a6980cbe07b22732456293751680f4cece23e5b81fd29d6a1d5cb51f422c3d3569dd4453528447a5bf8b0cd6cc2d4522d2695c8c4d5294a713508ddc3ca23607fa0e0d24836d306c8376a78364c84078741d4a625f1f0eb232f8254c1a750d4b6232906a0e290a61fc9bc6c6a465f31919d))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010000001400008004004000000000000000000000001, 0x15001001455d5548000140000000000000000000000) :=
(br 96
(k 7 13 0x1c221fe955426b14c5508b1b0c3d3ec1b9c8d625583f6559af8ca2299f47d0fd843c6460a13c2283091e88c0ab30350c73295f10a530fbdb0c45218869275298172c2101d4c0a2ab0c3eb35f8fe6dc430887c8e36114fa2d234285ab35f15016b4ec0fc8df604a8862110249e46057b4483ff0f8242f19b710a862ea78a82205ad81)
(br 88
(k 7 13 0x2b018ec914f1143e2b3d0f4444ff13881f0fedc4df862bbc438c98fd18065f028a8773a43a742ff518f1932f81fcb840f2657871f01c52091901fb870fbe9c291064764981ca4830e1f5347)
(k 9 19 0x142892b8cc0c5608d1c822f56874f408d0236065720c8a03531279653ad06681148bc06473a2249a0611ceab422119590803474eaf8480be485025f49a38545ead0434756eda0e14218ad12034ea3ab54c64509984d3104a8c66320491406a62440c82a17089f62b29029068cc8cbe120ec4f903e46c6675e42302f90a8c8241c08bda5c84518651c36157909123568487b158dab4640a4fb01c79299d44501948ea82ad090549a3326125062b108c856530195c559d56854241921948620d14855e575869e2a88cda3590846ad27d8bd862b0461d4e8bc09413c908ab210aab462a210868125561af9e815f4070894c9329abec1d97c6f1c038aa432631870aea5070505c172f19607cb1dbd7fef3a1e24c6dee038f43a15d0b8e550f466104243a832101f6e71994547023a83c3c997d1c7c408a43e3cc46870cbc482f224ec4063f468e0243c8e6d4390c075a529941236814bf5a1f0121f63588455a848664cb517fdcf0e8e365a00c5501b6cd6523328cd60349090ca1d068f94c320e110066b1584834589357eaa19218386649112113a15088ac03e45f3a450aed82fd5a908d80bfdce834763bcc393a1101c88b5794394cb12f01a121fd8d878072129803aa8aca4552d3e8d8c918530703c226b81c52327d2331142730196934474e83e41fc3115541b0ab9cae223d41af9062b5a8b11b2309e0e7b288d6a3210f0571)))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000010000001400008004000000000000000000000000001, 0x15101001455d5548004140000000000000000000000) :=
(br 88
(k 9 21 0x71f51870162a33148f4a62e0b8c8c75693f215510b94d8c536f0da3e1cc062f1f22834ee11024c2030cab4bfaa21700e92294f298a6de421e83fb0d1b4de520f84af8ee5b064424151949464b1985eed2b8a4841bc0c241eab518f505f415948641e7d54a78890fd874ee575323104ae1f0a21f0e85c46c6e711148460e620593c0cb0c670e6f93298330f549448c171194474146d14a74110beca26f5ab0c6647052dac34e91ddf8402f4b0c2a575302f0783e4b65a8312c0a330aa294c7a2445aee510186f901afe1d48b51eec9063d5a8b5d35b908c71c7c56aa41f27716dda5a5683cb6ed298640aa91505e2928d6e18030af499b642a73c035a8ae38f8b13283c06615a8fe995c1fca8ca68f0e764e84e9257c42037084bb80a650bfe1c1924d4aad5f14414542b4e814a614c3f78eae0180f9d32b56a6f1795c64534e8bd5a17f85eb12fec882a0a83879982bad0a657c70fd81e77860accb2600edcec65151f71)
(br 108
(k 8 17 0x29896160e4902d22290d02cf41981a88510d0380b0329016c600c54ee769271090490b0d148c8a919819cc326d4e94220b05ae77514ea24a139948268bd440ce205e069d006365717dfb8169d6f389492614da120580c7a1abe1e8a20e15948cc3d14d466b249441c52765f310a60fc9adec660ec663241891275c1dc3d4dda570c82d47560a2385702844869df701e818153aef96de03fa477880f0308e1bbc39d836c31583cfa1481d3cae01c1b3af11905e117b097112c9e190a61e3a0d13a2b7b095d01256da224613ebbaa4243e864267422435121)
(br 58
(k 8 15 0x32283c923108814311f00d06b10441e0569e30061f21738c40a232c5ce87e32d07a05da442057705537e42c3ed3aab7df00f83e895bbcbbd2eca1d2261033b03bd2ec9d9ec66e300a3b8cc0677b30f7e018755c819349e1e110061ebf034528a33d50212f87f2ee06013aaed21450f406179e658f4d76ede107c60e290a2c706f9a94394c37c60e0a38d4c9e34dbe1fd9bca60fb770560329e39995c8c24848344b2926ca90f83ec0fd4b1c5a07da6f8c3fbb12a60c1b575f1440300c3c17f87f36eee330030f1eadddc22336f3b71)
(br 96
(k 8 17 0x388b50e3cbbd7e1fb0a404ade99d8b6ea16ca405759720cc20517e5b7d4305807f96878969d1e82c0a8ade7194ccb7700c860b3c80696ecb1e1c0706825c44114982f203c3bbc3f60cafc22a7465e486870624605711545abef7da2981c52de09f3b62a8bc1f4a1dc0ff6fcb891c4713a47db08aa9ee71b1045846f7691c2c793dd44de1fc26a81602eaa880a072182417dbb2024bfe4b4e89a5f1ff54ade36cbfe9d77033b1b052623592c52420881b17f4240d115f18c1a5f1882231451d534efb47c533c896793e9bc7d1909607edab14c369e46148ca4f2dcde061211824440abe076064f09148f8a9d6214be110782c240bfc52092d419ff4e2e13b33)
(br 94
(k 7 13 0x3785b8ec11aa93407f72c07cdb9da38db7bb9c40c88c0dedb72b9bd3a2a14c4b5f18b1c6c97cefbe351b1fb5c47c1dbd50e5347389985a6980fe9e4ed1c6c668738832d1ce2121929189d42a32852751883f68e3b1fed51)
(br 80
(k 9 15 0x5a85c3e4d05508a681fe83095f01cc4159149a5709489188312d7f641f8ad4640d87cbe8ec74d00ff588d87c07fdfb64ae564210cbf26b0780f999241612152d562832585c8652be20d6a0790848129e2ac422fc91c563632461047cfa1918cae560b3127f89a03fc165357067061517c761fa62ba0c0a27f97c652885455576308c0e2a8ac2416220affeb03e4072fca6b4cbe450f02a5614a182c4d0c8ac07c1855ceb523576d1b056193cbb9445f0f264462928b3d5fa8ede07f20937a1d72da5319fe0f2d45617e4aa2bd319151bc0b14cea32046f2bf14aa958425303dbe746c068a4640f09157b01243058556d2b03fd4765852ef7b03dbe746c0acde32da3b4eabbb8292b058b132c1a745a0e12b90c9c18ed3a2aaf8db1c7f23f6e2d41e29f4bd81627a6db4a6188a50a0d0a4219d158441a750905bd8d84ed190c325203815d47d315114407a69cd0e5315848460d191510c161d84462df9d14efc0b2d024461a0782c4507ac4b57e498c4fa0516cea8a382b298393a0d9548e2b4e844864c4526a440908d28650f0ae39d89a0791c9a369d5f1fed)
(k 9 17 0xc94c298fec0914b6bb4ac3a8c4a7da1e148ac2c1092452da0f298862bedbf04576a49d7ac03b68b842465a20c5ff7a89f2320b00e56f70f6f1a48a3b1581e168fedbe3b02c3201c5cb4b141df8fe5b4750fec7626adc57ee27cb7bb8433c8c9cc22875227d21a7879ed218acdea6460264c1a070527d230682f93d4512444148c9f50c28c4ff11bbb69ec3c84891e91416110acf2113e919896e8907ed9e1d055703f90fe864f2114a4ea49046ee62da3cf69d6e13c84d0587f421796d76d1832024524d1fea5477b04656bda6f4506492310b02da44901412fa2d8c4d605750f1b510afbcb1345346052330e17f9eba602c8a2b1fed181fe908c44616fabb845091190d7c23189eabefa3f91d68752afe0cb5328f4ec0f91b5722d028eeb903fa692d3b06429eb16c994d5dbccc2f8fe4124386463da31864be315d056859334deebfbe3e3e9321fb1d812531dbd8be3e0247fdf175b1cbe3b1f47947a3570fa0978822f6365729df80d878becae530f8a9c23b0ef4c768a45eb6db144ee129107f61464c55529dabec3c6dbc0ae32911fe97c3e8e1dc6d8edeed16cde078abb43f961d4c50a09298097529ab8322a0e948be3b1f7b0a636a30ba7b1b6f89b79d)))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000010000010400008004000000000000000000000000001, 0x14001011455d5548000000000000000000000000000) :=
(br 88
(k 9 18 0x95c0903cf74802b78738857cba46e69cf01938ba712895c7f01bb14654cf2b8044b08a23830138e9ab4698080a5718432b70bfe6dbd1c2b8051e7c1da591c1d1af4c053e06a623ab4a60fd8b4cb2489c61673686d64a544e8a03c7044128e01b8812ea3e30f4c5aad2395ca73e1f446090fd8ec871ff44e4988c7c5a03c723ab5468c4ada8ffa730193b0495c025a534a99eb4ad025cc02e9dad180e39ba8c207004a285094ad696ac756d1818a9760193eba373880a540380cdb3e77a885223089d40e3e0c26f766d1189d9e8c798081c5a0fd802a22f0012d07088692401450040a398396c0c54e407a741415110484e13bf9d4620ac142209cf0a67c07fc2d2a1b8788a322a02228753e155304402056180209d3f23769829a62326298e91d9f443380605390ffadc799acb64b088257c621f3392a113287c8a024a90e67733a43ed65b032643b52a5c9c5287fd2a99512d9c8ab446b448030ead53a9)
(br 96
(k 9 20 0x274370b4f9f4a22f84f18090f3b1b1e6fe31010fc05032480231845fc924e7200280bf96c12f6511b5f80251f701c1276258c40e0539d51440e1102ca8fe0ddaa4e17d81f63f394fdb9ee4524a1cbf2088dccb60281d6441049240a033ad5a899567104920501754ec134dcea35c193d5a358190c148a02209348a1bb981c7c2091804ab568041512189fd2e7d4c2e88ca20a1fc5e029f2992faa950148a963f8fe85055586eba0e004fe6e9f2780a3720a147f4f5a83f78786e1f46efe3f031c5e28a0b25dc2ef05a89562703f52c428683b9829918c4141ff8dd920e1fc620a2783ca925ac0b29ad8fe2583614271f9049202a5c34fe9e22058456a25a483e9a178a65b23451f49a412f8ba3b6f4398285009386375f1afcce3b0b627ff187dc50ef609e146e2325cf8189a60804968a01fae6ef2d81ea848a96aeb5f87fd6399c51679a6e311df99c3ff2a029242d2fe42ee625834461c233f9564b73179449c4fb252a49871440e4b048644b11afe5cc0c853e90ea21f41412854a9392407010932b32d61f9973e991bad80d24cc89d643f61cc830193c04b60a0f805148203f51201d59120901f5cfbc82fd5bb3c1949c7ece0240d45274af18c4022a07ed32a247d1)
(br 108
(k 8 15 0x1f80e05358743f3061c3c43910113c7e9d008c90a013aa7424491f80a0105f47bce61600a17c6169c8275b9c95cf6151ec4e151ec3f2059b671ed121385fb7601c3e6f2c73029ac3a3f878ac09150126c869d531c612511c8091b43a7c721c868fc03859e60a3f0496a757f368ee2082ce2a470560b577191dc47100a17dabbd946a3972a148024e0d05231012782c270d170040900c389d74008343c120b4e9d80d048547b6a8dc2814151fdec0d04dd90a0c868266f2c06824629e7f0345404936787f01028c4720d9b51a3b88a2064a236164f9511)
(k 9 19 0x4e0fe83fe01f909428c4463f0044621054e875ed4c09d9e1399e36da031f4729d186da3029c88e0129e88230e8140e8f120bf58e0300e073e1f04f417f1f4ba5208415de710a4648c2909044123e056527d1f1d470824617ecfa092907c03908a51cc428be87dfd64472707e0a0481804038285c0900a7515ec3a0646c3a0480c3ffa3cf81d20a381d44a3838f8e36c80c3e8e02e2a60a67c6f2395cce39a30088e4fdb94c02e3a2f21fc1fa4100c74d605ce6753580f3fbf228d87e370081c7c01808eb887f20c627508c75c47c79139c8db3f4603a8a310585222020641bd6051bcf819eb3189c19016703205f180afdc7446b0e8821f09f1b477116d181a1f1f87e1f4f29b1c540f2b85746766c3921c0746d10581f150bf5a60bf46d46d1531ec25875f41253a31393fa2f3763d8dc011f9eeac053d904894501f58463fc8e9d600c7c741d072adc60ae207e32025715edc0580b89e4a253d10a48ff03697562252c1e3736ab8b44e0bf40e949fc7c4e438621643cb51a395))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000010000000400008004010000000000000000000000001, 0x14001111455d5548000000000000000000000000000) :=
(br 164
(k 8 14 0x225b12736661fc8f822810286fd24c5e07c868a464d40302a6d442f8f5023f6665a7ca20bdaaa3408a4230a1fa64351994a78c9f6b464a7ca236e9a9044b60fd8114d07ec7c1d1b4523363a78fc03414235ae70fc1fe888f4970a33362583f752064be4b3ec28155a7487ea6cca314897cb5b0e8b6290edb85b08aa45957c8d87c3a7e3307c8573ad546326a08822460fccfbc8a87e332cc7a2a0a8cc8f3e51d1)
(br 158
(k 7 13 0x3ed500a3617e8821d1a8151c18aac153e0903791e4f60799da2a9238290492e21267c27d1dc43c3a238f85671248244705359b14c038553c1206af69f2495c2ab971539bad36815d053edc6a1f81)
(br 88
(k 7 15 0x5d07ece2a933238667123c48655d23824e2238d75552f6548541dc64a736663e8241fd29a3d69624286874930aaa4321b8746a0eb4c670e59531de923d2aa7838aa2213c3eaa2f5883c2487288661d23aa4b2a6d12324c6d3bd18755ad10f6a427b4d4677079da494dac5719825220f2b02a664734ded125901558455ecb26e214f0581)
(br 178
(k 6 11 0x25ba0128ff3306603095b7907fa31a917c0251fea93303323095b790f209335c88decff2890dc120ce6c1cd409068ae350230a3619a982d1b19854eeda519b02277292882415d5a9ad)
(k 9 18 0xd46e9a86cec1fd3b8bc1d0fe46f0d91c9e773c87f20e1a848f83e6f1a81f471a9bcb43c04f5836352d08e3d0711c247c5e326e87433529745e7a2a8c8031b7487801a7cd83fba6a2a1e8c40a03108a41b1687c5e3589e0a1e07818cc11748cc1b1f156fa903cbd9bc6ca233a936e88294707fec902914ae410eba40f43271232fa38fbcb3c1d2bbd80add0301ff816eb2d121048c52076ee48caf613f40ff48a4c1ea3178f2ae3448c3a0120f55d3814daa439f4d545e0e74935a2cf63ab83eccca92c9dcf2093596c091d99d8eae060f60f8138a6cdc3a293a4a9330e838a80f448f604be67374ec813c9ba3a204469b1dee9c5520fb331f6f1e412c71022fdb3c246e151485e2965a042a6f4483ee8893c87ec3fb04b88090a87f74cc09e30129302aa81207dd0f80903aa87e0452025e43e15f2121f817b07c9b0714814292f84b8a39aa981d1981c52f63b9be0423eaa043c1a86e0473949d5420d2994702ce03452539b1aaf848812681c52f621448825d01c966e1fc660a310887f51854660a5f18b8868843c4c9c58461738b5045235094f0371b0716d465f0919902711980c9b1c4cded12a7220be46651924666e0d03c37532f0482e330681115a4834df02d52900e5a3d0925a9e5310214d74520d7b0a5b66ccc2d4085f651c915190ec5a029a854ae517d024a6772fd12773338c0ea21d9dc028441f97b148a96d121d85547541b81a9ad)))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000010000000400008004000010000000000000000000001, 0x14001111455d5548010000000000000000000000000) :=
(br 92
(k 7 13 0x30c873b2d8ae0f112dd920a07f3ba17fc0aec61bb8043196c050e2a5102e5177815d818164e0583d223d8046e07448f9220e8dc92451fdd1123e9fa308100c19c5ef4456874dfa398b6bbad0b074e6011f07f23b13e46fd56a8e04ce1dc774c0122a8c1d638481c9722024ec0a011855a3581750353)
(br 96
(k 8 17 0x6727b00ddcdc067252a662e0181d44c31c96c5a2d9225a09f0c1f2820385c9611293b022510a47a510ffc38080283588dc0a17a58aa122943805228088a232f8f83f935ab07a07da1ccc228d49fa172f814043d34dab8e77d24aaeeb4239dbaa986e4f0dcf455178485e9928808178087d97825ff9180233290647a221c88c12110289fb21ea38524f118723b2887ec516f2380c393241048a40a046deee470de7a3e35ab03d1f008ec0ade27f83e6603e9187125b4385f635755302928b791ddca7a2270cc9ff29adcef5b025f8391105b24f70e1cc1c12061cca82e37039980ab50141c122900d2a0202a2a981a331054d4ab53a402183d2ded9439d99c332999cd4b10093c66720a0083ee9030aa768a1205c655a351181014660045c6665112715)
(k 9 20 0x1dc5b1e8a8e20b96c142b1117944144ef2a328ac358e63a089c44a44b0a51c18828f5acb66e1fc2241cb070b0a34dbb99e143d0dca206575f2ec84240b088241104a38c47a5b910642a05482910b048160582bb9681667470345e661e01c9b51a489ca41481c450437518cd320881c172393e4a464042ee765f4f9499c242705cba063302c12018cddf540b95150221a692581c028681baa334a8a87a7976048ac060d00c563955208ee5e7a0643da20301e197f0d0e8299696fa05c2b3ff4a2e96883e45e1442c57aa2a00bea931c87a0d08814640c8287fad22a5a330273a8c532221c5fda25736155501a31171c8dd1c0c466630e8f4be6c2f1581cb606e0773f52db383b733296cd22b09150312c222d488157308868cc0d04b880b113e86697aa52021388e0dd247ada2728858223689c2c151b87a79c20ddddb44e67095d9327b238a4667715da27b368a816ced7637150b8a43fe06688bc9c06042b14a7c20854ac6e2f331d807688ffa292b05b88ae33388bed763d4557e2feba49f3bec76013d4022b0e068153)))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010010000400008005000000000000000000000000001, 0x54001511455d5548010010000000000000000000000) :=
(br 96
(k 8 14 0xea17fad9fc390366b96138fcf7322f0b05a724c8d82d1b0f40afe02860fe160fb139ec07d9ed3edc59531ec373787a7392660860b1d8b8dd6466ee3d824a63f94c04662fcdddc0c2d8450c16218521610c222e5facf1bd85e01329bc1206331503416410def6351c854b292348de0b0393cb20d3b054ee01c072473e20a002de06122c81c126f0f1010041a597b2d052688805c32eba472350880b07068a805b177330f)
(br 131
(k 7 11 0x59730ca0c7a1a9365313452023647e883b1370057e377703a6fb2949a65349a8dcba2a060653cb61519c27bd8d85574ac49378cb03089a8490308ae8166e068b1371a8ec1606112d0f)
(k 9 19 0x337f2d854c91ac6a11368a8fcb60a9fcf415774301472037cd622f038a8fc2f0b8fcf42f168a472b61c938187a5b3681fe2d8a49f6f33f958c13de49dc3d3b93ec2a06feeaa172c86a6d1741a050bac96a182a7f034ba0e13f47e5b58b042e7a061e85b08ee8b8daee9b0a958d82f3980c551480c6d6e4413f47627c818badd15a384fd81dba03b787f606608a4bb008145cad9c0e9046a01198182e5600ac403171985e6e7b22a65085917689b8c62c98454421a410cae62b01501bb1735c1ffd242a53622213f50635488ac53470533b8545c5e92b220d3fa0bd88ad041c5905f366a195542ad10dccab22f170b2030673050b2051aad8c4fc2c330ad96bb5305cdeb1238bc2c370eaec1d269bd8217fdced93396ec4554701058fc145d158cc6a1a85c07b10b1124c4fd06c2f05818ba8e0a008546a571159034661d3582fe96c547e7f054b6b22f05368fec1588744447069de82035042e00d8888825b17828fc2cb43c00adbcc5a3f001558a8bec4313f11ca42c27eac4420a6c48e1602cb41a472687888fe53004a627290a958c80e371483d029689c660676f071e8aa5c522703284ac0401148c841608290c208540c691f819b160b782fb9b43c36aac8207e89d2e6e209f87e3721148581d138b82c294c934641e350557409c2c025213ec8e0e1d07e96e851980484441ac0ca6473ba444e020b8ac170a81c442c533f806470508444a12480d2e77108747eb72d0f594f)))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000010000000400008005000000000000000000000000001, 0x54101511455d5548010010000000000000000000000) :=
(br 184
(k 9 17 0x4b0681c0d0533ec2931678583755a641496290e26a0e9e1384114bebfa5c0344e1643294ba7db886052586a029b8a44910838580e37044f99cb741f64399858ce48e20a5c72da299052168e11c2182cce0e0535871040a47eb441e9b8a40e6a0fb08ee635448a43a07997b1bc03904526b0e35a253270b0dd247350db8e78e2d710ba433979c4439e01c0a21cfcb68a24cc05b78171a9f87e35188bcdc330c83d761c051e81e7fd19b88a4554c1a9983d61ec9c86c178f4e46a070ca2f39050dc38c3715f9427b1ec439e661b530e50a068fca67b3d0381a3f179323f258bc2c0694e1c7e1e0b6e1a6144b94cfce76eae89cfe2789c161a0a2b520342c0d062332903858653c29b7031290685e4806e48542c148aa7d48887fd7284347a96837f5870710cd6422982d52522782d52220c88e330ab88030281f61514a993e1c7f65082ce24302c320590d9c1c438b8880733089046e0a1481d712199cb77)
(br 96
(br 133
(k 7 14 0x10614020d02aedaab7214020506b55762a01e0209155b87a0045dd669390d4724b109a4c469068282e76b20e4a41201034140d3d0caa10d0ed8c0d6917870e46a993d867009a8e454ee3572c2a4b3b6f2d054120d02e16212a9493872cf0d22eee0681cd22a1c89f6015c9dc2a71d533)
(k 9 18 0x1d4147a19062490506e9231bb148587a47e81c520590c523d594c85e4101e0b1b1acc966ed4c05298a6dc0b0d66e079c4041a0a2a1e848050b3e8670b5b9a80b1f828a8fe0ff40a05c141e2a86020fc2a0fbb01a069f8281c3d3be180a3d309d8580a3d1fa78763b8540e0f05e0a771e87fd0c05641952272773d078724f0dd4a2f308587265348651b618d45c3c14e7529545e1e80f958d2a450c041a41562bfa53098cee1c2943c86bf294b26a5d18432760a2fcb6867ade092d1437643a0c340f41248631d8be46e16d7c4282490ed7424398b97c2dbe9246e5e1f4cac6bf4d244be827a374730e01e2ecea5418df276358aa5bf75f0518cb63e994870f3556c27fc045fe3601c3c5f94398cb63d391045ff0296d7f86de061790452015fc7a721fd420d268be4a12f01d0485297717e1fd0bd4dc43f9345f22f006020d1f9e806875f9bc3d39070f60fb71cf1745e6b0dc926901886037b07151ba060b0defe3705016057f1ba841c5fa182dc453aa660f115e7179681a0a9879c92fa07fd3c7f5b8e62f1996cfed5068a8587f172f8bcba37054f6016b1fccc0c7d3f92582855fadc9e26524827f6087f6e167a134e62f055740c249cb7028e43f8b47e413923f4f6a51f5aa05b71ed4c0c86328bb3b0321cf8268da0924721e4486ede218149c1489c5c0114d287fc17c8bd2e4153334b))
(br 200
(k 9 17 0x155247e1e834f60686454120dc62410a858266cb40743e4590183f0385b6968277435018ac724e1a8359e7b0d49cab0389c1a826e83f26d150349a15090152585844b49b069c4128526938cb381d3f0c4222a05054ba1a1ed9fa8506e2be6fe07a62973f0443117c974343f2b8d4062d8d4c1138187e911896c5ff9e7f0d431030340a8600c140eaa1689c569a37920da27192d15876072b82e07178ac2c5517e4ae37ec1457071b1345a1206038ab2e9e81cd4373e8c5ac0696ada182e222bba034b52e7b01a5f2d0c5ec569a0680e1e85c0ece0f430df2222b15710104e86110481ff07e4621ffa570e80818b60d03a18160911025b7740e89c053e351f42401151f6243d3980c591ae791fa07e4622a890b0df20709d6cfa894308492150682447240c4541becf40a3106bf808e6110b104ba3505844266c034842bba2d8446a550190d364e0685726df2c068789c3683f47e08939e6ab045ad82f602090aace56058ce9ff029641ccec16cebf0886412e92702f93995c0db3a4c17576b1d874040c1680daa04fded63995f043a6e02717bddb90dc249f974027f264fe420a07a5874122c91fab7208fc2691f27659cf0490e3b0e855268bfc768f9010123b357b61802050be5ae21d9c162e55049645493570353)
(br 192
(br 156
(k 7 11 0x550ec52ba1705d0e1b3f3d87a49028590c050046dd2149a87535748fd1f233985d2091506a161d07fe5d096f030f6691bd34041590c1c6eba662685286079343fa218a87435148240f3f15afd1c01c7aaa19010967f17c8966ef62f3371)
(k 9 18 0x28422030cc220f1b9d45e96154e29a0d1544b0317496567e620bde67f2e0144e3d17ca6437e883c36014346285716ea681a330797bf8ba330d8452252088220d4220d430fc3c1411045bcda9a1d2d1ac561b089387f068281a072d030071bb59bf437f3429e8a866a1008667e199050b2e050041a2584b0b9be45e020d297f01a27da08fcc43da7cce0392f2ca4089481d047e5c97a480106828fc0e0680f924838186a3f1781c23ba2a068c53201806aa1f8f337dd5968ac54827a162492cfe1b9326b492582e0d290b0041a059488875a3b38a42a05c8eaae20b2b1910d420be5a2710a958573201c887e370b2086b43159de6b1b055e5b0434023f8715462e7710f2ac1a3f0b0503a07e83404160e4ffe07c8337b319741a02522202c3a52961a4d42fd3d86f2d50819c4221be522034d07f0d189240d248fcd203152fd223f4d126643f4125968780d028572c7e4192c9206160e34afcbe4b10647550a85c96e20be40d028cc546e2925858d64b03f41a22044041a198a84e5223afc9693712b194f0dd471255cca0821a3f2d0f17a0c4e161ad342f150829aa1851bc965f138ec0f2fa1c4e2a5a0611c06068a42a7f4d388095848220e83343078226bf30340f0c998a4adfc1e8450c1e1d15010440a750a8863d973564305088681d2483f41a5235aacdc4332cf619c32aa3911219683a784105088926e068bc04330b9b46e2a328ad32521ec1be62b070b1ba71470903d15189d4045207048120b0bc0e0b3b6f07617010fe751985c04140109dd0377))
(k 7 13 0x1f50a2108796521e90c3a0f6ae1e3900874860a0a4b41e85afc8644828a46d1ddc05cb2f635430c80a0dc15ec3c12009357e432b150050392e0b1e80bf80e15a114bb92ccc431e83d0f46f853ee3028751c05808545e03d080fb0aa18f69f4b3353)))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000010000000400008004000000000000000000000000001, 0x14001111455d5549010010000000000000000000000) :=
(br 156
(br 96
(k 9 18 0x87dd64517cce3f492080fb03e2f2280dbc04cc311488d7219937ae7c67208dc461b8fc7f1fcf9dc6772011dcf63f0088c60bd8ccbc83d20a01f66a73238764705814ce02e18d4cc437583f6adc9ffc057301fa4d5c87c0ffa54821f3c8c5948e9e1e1880ad55b80a7f720103071bc6a05837eb0fba5bc6a6649208ee47f9e4020cd3c6e411780c6bd20b021fb8c8547f8040b37800b59fc8ff955517f486e79333a43311b5c7482934960fb430fae862d7509d2d71fdc867d60623fc021181402968a1f80d3e47fb5d045481238841e70d3fd6e9032283fd2848a07178840d7409e76370b22c097d240181f7d68212408eb550857c247e1b8fc62ce1a85faeeb0d53e1a8cc35bf3383ec043575ae4b20e5f8d45b358d59cfd0c3f009945f214ca433e8c7ad3440dc91fe5e410fde40c3711fe02268d586012180306652313c05008dd1fe4d210ca8ff311be051483195063ff588737191c8c0f720eec43519e08c465349c66a3347fae7a47cf40b0196b92bf19db22f3517c8621b282cd36900416118dc8e3f1f16e7c0fc9aa3fe440ec0d42aa1ff964431f3107cb25d3da787a4b03fd4fe3954864631451a61e23fd14fe4b39c624b2f0c4013587f3279950183722b8462037b2fe9051145b3d32c46960d4fc140e83561bf64b07fa554fa69ad7406bc6f6d32386a894307048fcf42783a48ab011348e73072ac84d22f16d723f450502a5d1748407313b0242ace9f1f804056e41c32038fd344b2f050375)
(k 9 17 0x2645e7e6f6182ffbac3ace91059143f0488a3aeb03819a8ce0b0ce0a4b1181fac3a2a0397c46d30067a4b1097c463a3e16cea36dd01b4c2295d42f66a09ef603ab79b04abeb3aadcfc08dd47e120712c7e3d732da0802d30191c69a69cc61bd8d46c8e1e0a69b442a3a04246558f425ecc305413bad303024b7698185fa12d06677b34c0facfeedc44f23fcce1896c0fd62288965d5818028e1f10ec70335003861fc8d44f93391ee9d6e21ac240e07c7fa0721018c5d43d2da08ea0043ed65b3d208568aba3ac0fb55836e26713d3fba020700c8e7e3990607eb1ec0673238bb85229fb8878462f4f9147e2103ba8281e6768846d36180c6a1ab88f8d3711bd9ddc090f8a8ebc80f97ff741f0083ea343a3b78540741237770f81837009ccf411bd828d8cb0246e1500ad9e9b2036e91c143adfaa65824770031b23bb87de5ae893d07cb6170aa081414ad846e611c48097a87f7475eedc02819d48a991181c0e81c0b26996e87d1c4903842ab23a240607a1c16f60a3626a441203ed228e1f01d19ba4539a1c0fe7740c54d400bd91c1e15d181))
(k 9 20 0x47d81f2089683d27ed12ce3916bca1c24b049f697278f50e05cbfea1078ec29bfd9032ac7a2d064760347a021fdf87c90b4370888c7a0787d9c110fc3efbd8fe091e8624f0303c7c2f208281eb08e4ca063280c7e1c551ca0c6e8b8ee1dbe650589a0b0b80cbf3b0fd9d512457e804dc1b832375b3f93cec240f2182c44030f9621160982212481c62415127d8511b80d3404910b6491fea28720628a1979e81a06804b60197a8849b10ffcdc1475e187c3614a24dd9c5b2a8447f2a8bc14793d9445e1fef04504008ffcbff1343e4fc137cbcf4050147a361f006024f1e90c3e0fb67236f3bd96794c8bcef438ddcd7239c485e79a110479171b90e172f1ac8c412906e7a3e621e8c453821ea8412f3108a53edc0487a22161ecb6233d1f124009ac167aa2238047267372fd86671d8368e46de0a4c42e4f0a72c6e034f4294f790ec461d8f83ec7f2b2038eea2011480fb5d01411173fad464114dc0e6b56294028df2ab348087c990b2d354300a0b319ac22fe02c225b22e98225b2d0347dbc591646c4f1fc80a2486424863fc293f7cd4111a87c22997a4361fd306aba012df4d65c76af6177be873298d7e1e6b17482b9249ac6308c5e1fc8ec3d7e00ad8282332afcb61a412484b7818370caa8093727879940fb0863701c6e1e1b93d772cd4cc54055d80d791b93c521fc444e6af60bd0e3d2c9b8a4792891c8c02ee7193c021180444662ba204f411b7b3f))

private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000400008004000000000000000000000000001, 0x1455d5548000000000000000000000000000) :=
(br 168
closed0_0
(br 166
closed0_1
(br 152
closed0_2
(br 144
(br 90
(k 9 20 0xed03ecde3b40e1a053ed68070696d442d82bcd481a7d3b48d64ad03952569d96964d451b2c0e3d0db31f48215278ad515483eb305f75a82190283998f2233e8b6a3118f504c41f0cb049ea323a154236834a8a24abe659033e62b34965b41a162a942ba6906a783a4879ed0dfe17c844ba7913ca23262039e49e110d3eba8d618e186d330daed1f0c98bc922413ba5e146d49166a27942868da3538bb445a92c9181798d49043276a24a20a0d7d01c111e9881afa1541e4d471eacccd3c842b0f9acb2231a952712c86f911a44320cb59d58c6a1f1b02fb66938974ed16bac6aca8e0062e690c9642c574a3b42c5627909c4476a05a2562759988a379a4ae3795de42c3e589cd82ab7d1cd651c339701903f52f0a071088cb356b7e4ce940183203a533419641951b9c88dead01bb5223608694e7522ac0fb0b1181c933280d527522b9b1a5948975139aa486a102cf442258fa7900afa791513ecea41558a0c642d854b3522f06a89195647159cc2a524e1c5664f00d217d034c662368a8fa0d273d2cd867da51c566b615acd628e3ead01c0725c853cfa1e3a0ffc56690b8162b5b109d4ba05ca2595685888d46f8fab45691cdfe62b35859863585ac8f335858d6cc1c00fb91c3599e8e9129b0b356e5947ccb2926b0503e5920db46a412cd5a5907db574420e274f02c9e9b166590ba50f83e0faea387f9b52981)
(br 164
(k 9 19 0x1c55259348764d0eea5155a0522123ed42ab5033a3688502560475205e83ed231b9d1348e9d54a284f91685fbad4e98646768bb935206a211426a289a06b2ad158dacc178188a08b292c8ea45456d49b6e407e4240b796132e463d2492e0a05e06158031b5920918481455f44914b555a9d2748b522b40636b903f223a90e9f40a2a9e2746091d4b2fb55a11958294502c282302d48ef453a9f40a018149d616f214fadaad1b51045091cc221abe1f422124b149181454a956a740a2a958220d1e814553c642292ca41a0c8ae4ca93b07a111b02920b5c9fd3ed4897298536848357c499045e12591ec0a89661ae8507ed44da1dac84822731e8bc357c540a16087b41a0643fbed2c83fbc337a2829498840acbed9d05c29232c814ac1b058360b096056308d49964b27406f574918143adf6e2af23480d6a1be476d9035674c3620a85668e35874f469518896a710d86f920a3948a5b36fb0cdb318da746d156362d7159a39ae3191e16a4ed06942d2a30a24fca4b696c457c5906d1c0623835667a9d1669d034a29d3d7b3b810b673412e8b60d034ecf422423e2287d520d1581a518347c5622408290a811f4aa114096c7d518a9348c5e291935)
(br 92
closed0_3
(br 98
closed0_4
(br 160
(k 9 18 0x6476050af91785f96dafc66320f646295304c881b070a23633090c87b781ec8c6caedf6f3a274a44951a752608c345228c32290fe8ff51429209e6dead2e8de3d0c919584836454e8569cc1ca4641713f4073b11c8a9882ab6580d9dd353faf6049054414d5dbccc3d1c11ce91c2ad6b2cda472b425741984948853c0d4b8cc158385c1a820672cd251568d293568ac1ca42c0136a2b936d1f13a2e46dbeb45b19a395aa61f0322d8175acb1b19b787d447719ae45108f265d1b4e80929178c9ea16df1206caedf0e060eddc4f048d94c15bd9441449e53775187f427e9746c0dbf0c1d8d23be96f6c8169170e187c07a9824773a2e94c320f13ca60eddc0e52ae498fa38661087452ee2badb301c1617088df28b480c6f4d238b38717003c30a86c32de1f00f41d586406de06acf0d44c35d03bb799e5a78e94ebb854375a1206806e186dbca25d8302c2fb2885cba2f693d0150b0d0575c420c93c5c6f0dab5866b5d113b082152ec381bdf3cd7edef617d9441403c8e6b0bedb236deb3618227b5aa241b870905586b34f03fd01b78df86155123a9)
closed0_5)))))
(br 148
closed0_6
(br 100
closed0_7
(br 88
closed0_8
(br 108
(br 170
(k 9 19 0x3e808023fca18fa0cc0442317f52836d8cbce6361200838171b1c9e803331a8f4b61fe87ad527f5f50c3d198523339034660cd2c7a0d395dc28fe5b1e8fa3f24dd908527f1e9885d4839c246c62390306c1760904f40e310b8107a2f3903896190963987178b47a17972a0ff4d65d89d0e8103148f40680a04921219002663f09c1a0707e5fc7a490047a62810b3041a756e83f281249c406c0dfc129b73361e8344e7d034a13d078015c89aca1687c08b697852f849f42f3981ea40d2a0241e070107e4620485ccfb18d481c80d1fe6b3d5486a0f02950b151ac1a7d03d7d06bf80e2a310021a3d188e7543d07a416f0918c0818ef15238c4311ac54f4850a8c47a820a40f399adde6d2d01c0a485807239042c0780a1c7f0e8c77424848047b020736058748607957702e693d0689c66034e42e653081a6109fabb170cc08621971049b15dc095ce286160936302711987821c3a6cee172a223884281c2cfb2a0b57216e259870ee161fda3)
(br 150
(k 8 14 0x1f41ce883c6a5509ca403e5a0858122923958161902ee412220591d4c0a955a20912df432ce2ba98028782ee406858bf41a8e59c9ca6e3760bd9659075d8220701c4e0d08a08bc2c0b158c8da37028da5910a7816112d8c878150b1580c4e130227867398583e5c08948c40e0d1c21643274710a6f9799f5fc29218190b073241d351101e7f139f504662f05cf00e6a1ff2ccd4c3f93c321a4305c440b02d9ca60eee1595)
(br 160
closed0_9
closed0_10)))
closed0_11))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000010400008004040000000000000000000000001, 0x100000001455d5548000000000000000000000000000) :=
(br 84
(br 170
(k 4 10 0x5cea9e4da6a9395fbeb34af08f2b357)
(br 150
(k 5 11 0x38846f3e4f94d2a67b3255c5021d1345222cf87412f227ae52a7f20814264ecb)
(br 82
(k 8 16 0x2e6303fc0e8095a2e690f09e0a324ab3431278fc640553ab59a0ff1b4df7e0cab5b21fc9bc3fa5a0095a19633345cdf663cb3845028881a0537b35fe0478844d39a6d378052d6285c227e7918cde1b95a2e1e07f859c20fe83d260583d5aa7010743456809f8980527d8c220dcd379b426a5bc879098452c0a7e1b8b4dacd3c8344f969fc78c82d796711e0212cfd32cf032ad1f80c78f2ce5ab30901fe193985c191133c0cd86f05599e47e9f53)
(br 156
(k 6 12 0x1667913e163f0fe0a41aa51a9ff30240a811fe4acb25592cf255049fa2840dca28ba492b02ba96eaf5885c17b35486d60d785d666ff50f01)
(br 192
(k 9 21 0x3ca36bc2265338555fd79fe5ea37d981a2781014aa5ff097b27102e3fc9bf842c2212c1fe3f2a8c8dea5057c7626508c6a28408ca29955e271955e065144e65578fe4e3c238df99c67328bfe1109a8a69339fc684b359a4646eaf46ab7d4b46509ef2811fcb7c578dd67c2de6746836e2c085db37e34e68fe59a0d9a1d1bc7a54af36bdd8a4b37afcfccd0ffdce173684582ad81f50f0e61583c6a4c0a77814640739b38320566832a7f55687ba8021824f35e78acea029946b940d7a8deb366abedd32e5052708802cd0cc083204704e6af02808272d5785b1beae33f09c0fb729041d40514fde4089e465be6772892270a795161166c6819eb7aacd1adf1e0663c6267058ea7f66802cd8f4086974794088d618f410739006abd145afe6b1145a72e22781439410320a20c68363f3401c05c59ab90191c80b8bf904ce66c79f829268881c010386bbc5d1f81c1afe0681c721325c787282f2539ac0b411488207ec784f3c9c804267e20ae80b296685aaf6684fd40217ecf2015d1103b6cf80b278349cd6249483cea05aacd6790f232ad418ddbf1f8a22a9c22672a83cfca70e9741a4f2b3bc228a4c7ca01271f9740e8f1344e37970531ab91140406f89f81c0b0681de42683532f25da72bdd4e50081cea0d8f4f1cf7236c796672c79c7148222abc1e4b3f493909)
(k 8 17 0xf27500e110c9c2e2f20899c8b02054f0a4ba1906845fc0681c3cce0b19a0a4b3382d526e334141a32ad8f2bc4f2a78d14ea609829e57bf82938752292c32f2038663cc425808b26f599fe3c07fe024e4f539848207790d2110d02966be59b78787e009380e790080ff07f5260a3888a78713cecbf8c92a212e90406c78881c0a62139e5bece72459746ecd109043e9c804ab168dc52fe4e004359a2205f2957f6699a014f1b828008e54e979a00aa5c46f820c80239111c532cd07ed2a1a478e414c485043e2690f0c9720a0f3e394520b338dcf227395b0af7947acc1fb54a795e25c0b4f2cb8bc96d1eb32bd9e6700acd2e728053c60a65156c9caf0d3909))))))
(br 184
(k 8 13 0x7e070b4e2220f0eaf405088741e1f9943acee1b9016bd21845c2e31acd33481510220533dbcfe597a815301d7a9f24d5c222f80ff0cb88160f02c1e0a0729c1e238e059c432de02116f4572d13ab63471265862ff83d940f1d6700e9e8165af40503cf82e2a05c3d7ba6a76609fa8a852059a1e20446f44322af54c05105142772904b4291fa9af67ca21f814e2671bcce710117f63f338ca1738809ff45ae3114d6052715a9)
(br 164
(k 9 20 0x1d44c45069b53c4bef3f8450e9acea96f222e08e6669c46c126716cc6cdad0340205b308a035e721655205008353b2e26415fc07e4fe0145ef19a370504a77067c25b18741798c6c163298cbe961cc160ae2258fd1f1a05a2837cf5e258745a279d43270b382d98452680b6909028114bfb36e3604a3c4b17e9680802c0ff05c1049ac9e0204c7e7d78e62b229ad5e35abe3ecce53b361c41416348611b5f1bd8caa03fc5c13f661133eda824aa1771017360266ee4e4390085ec10acbe61c5051328a1d090920d0bcd985a636bc11a26360a679d274ceb24f97c2d228099c8b15abc8a7366068248a01ac6af3799cba71050497c6c03522a59b555a9d0023609738e416b30bd780682824be3752a2059f48509098144db88260baf598a9e49d0580abbb3016bd468c179caac018b358dc54a2875453a115c48509cf84906cf85fb566b0b68a0d5197037856a9d5943a2b4eb489d45a3bd)
(k 9 19 0x5e8a95f6b7610370b09e282e2183914137a5e90e94e23606ef5e4c503c937a0211499289a434121a594360e29c4474037b1a0786538868581fb26a186e0fd82b382922b292496150382a0a033b68b455f90d4a06afc92050a8864531acb283c04016186c6f0567a9155aa51058112bae5320515810222ff827cc93bf2c812924999d04591dbdad01601f2c3f088255c17fcaf4a6539df388a86906811bb1fae87cf839388080eab1b82c547e863f9240695c030a00ae99f2c3b7b36469d26208c081a450123cde0666d6ea5f574a04a20a2a51b3e51c3195ce05009c4e6cc8d339c41222826f56e54826224504a8816743c84c138a8d044f37a5ea19c35a0c4933e0540ce86f370480a29b102e0e2904b28e6ce8c38f294d6e0349a0507b3ac84502dbd481d24a992f7a05b301a17af408156618ef201af00271bbb3bd3905c3a2c8273a224e84a881fb73b9408d4bcaf4b33c9bd5a67c519f2048693492b22f4da9b118101a45790e2790d0d822028dbd36c69009e5942e038dd8417a51e5c6bc37c7d981ae520976598fad18a0302725983c4305aa5649d01a1d1b1c84c16b2225b004254447ae9b4523caf41f618cc28a1d3880e82a3465a2fd))))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000010400008004010000000000000000000000001, 0x100000001455d5548040000400000000000000000000) :=
(br 178
(k 8 15 0x46370462685569381c7e6d4d996293c89c2a06a0dce0f34838262241b9d6232229c57a039c4548ead210458338de9125b5e952894d53115646d2280c7e270c964e22a462980d130c90eaf2111819c2e20993ab410c9ab59a23470137a150897a532323d49d89209118a6bd9b3c8e2112daf68c8e0782a9a65788b48f5203884092323852232c8886b38018ca7651c1a594b3415072b552150d311b)
(br 162
(k 9 22 0x2a55e37928078392a1d52af1b08410d59740d9a43c33260f7a21a0400c3b0b564292dcaba0e379b08d5d06af5ced525838133eef9bdc793322e84d5e1d0ca5d0a20b041ac95528b03f263c2609cdae88b8118936c9458e8d7df560e14a4a6b1b3f81f5205cfe0f0254d784a6b2e8251d578b81ae36a12ab407a94680e0d0140721c3ed52f02a91b57c7837d0e360e1e3242175821e6b7381c961ac3a0e3b25b9c6d5e6e439645ad580d5a2040d1a7156908e80aaf0e9ba9bd842c910236b3388b3c71bee1811b21c5b921e0eda0cb94137b0189401f0a42b5538e88d0f4c85dac974ca34069e778dd7a320ea212a34b225b546aa3494e29b051b33abcfc26c1dcb1b4d2ad5e35abdfea45d5b0421d609ad34749c6655f52a67382517dbd94d7a9b368254d936d69a73abc6f7ba91b8f0fdf4548adc40f15b090c1bc3c7e711b54a987b03299565d0dd2f3631c0cb2177b368dc780eb09c664da377d09466d48c1646d8267549f8074680e0d108d87aa4068fc273651034f0fc0e01ced169e1319111bf1e9b0741d5d23cdc221343c22450e90bd8438dc0844f6da4288c26128e84434a31b89481014230af66d5110a9b12b89bcce8746b258ea93f1f2b4461288fd6a8e83455095c48c13f6e2612a8e89fb5dcb1b07ec212f80c051b0681d05ad26c699c05089b68c128b8bd6e4b11be80a0d098fc2daf66439c5cbfb68b268991836d5fed6c1231f845eea40fc150ad6bd0880a1a55b043fd152d6fa46321acfc1aa301a370ea0b045e5b053e8a913231f27)
(br 170
(k 9 20 0x767147b2c6b052d6f61101a1d088bee24b323ecde028ea1f53a72e478744501864db32c8a050612115b23d523b01814af32c3c3a0e04e9846941198a4c110288da72e2a4c4222704816940fe83f6b71a03e5cb63a8c533563db0596ef190432e6b08a791e751493dde1103792342e2f0e86fa90701a0fd1381cd6111ac4e11c1188999683348c827e8e8c42a6041c4e29015a41a31e503f2a9894f074328783fa473b0b61e3781be28d65231061f91daa483893890848261d04c1a191100d06120249e1d0989c440a7609c2422430988a111923db0241e412db043f4288eac1ff78c8ea0607e4429e35bbcb662048622923db7925c426f13814e23113f629993a8b699608749e6b797d1b1023fe8789d26433c47b13c6aa58eb31db080f0881564ca6daa51c3596c527d1f8c5e5c46cf13fc8f8253bd12a70e81e133b21071743a2500e9e0f098284407852f87e4313cbe84d715991c0fc87d067d5f090321311108262e8c3965d1a4a0363832a301a25233888502e544d490289872a4252362c684881250841a89a9438314b88d124b1a030704f1a2173a040946d1889960343a62232a44a420e10a9d461d0908bc821255481a625188825139d44cca11231e5f4116a48d46850e8480bed84d203024225b6f2ce584c9186d4c08d84a27034422222918fde80e00f9bf3884fd211883824bf1a5ec3a3c0c45f6a9070488e760489dc41dc0aa46f92aa41c6217fc4724498c41c1281bd1bad)
(br 106
(k 8 18 0x2378536b34734c4486fc5168f0217e807d309121470d9bcb23b810bc8d4759b880fd6a9fa9aa44a0ea0c6f2c87bc553548941ce70c8fc78a38396c120c58e4a7b118b0368d470753daff7a47e1ec1526364a4691b0e1b0484207fbc4364b46e21023a4107228640aab231ec0d2db6c224a7623803fc4f3a828c715c4298b3a57c764a03814fe09a39b7907117b1cfc141deda2c4402d989425790093f8455fe6f1b71a311c0579a9119380b501cbb06431b7b3b1fac9284a8e8d0760a232703b07048149446f209c96a63d9a11994a61d518436e0cacba949952a36f89c9084f20d2517c8a2128c440d2327bd)
(br 108
(k 6 12 0x270156c65c74224e2605c5aa92a79c1462678f26c24098b9948e8f439d87fb048ec111b824764f0253)
(k 9 22 0x11078b86b3485c1fbfe24083c123b1fec1d84736264e8e12c0e4249188346589d0206918ba11974d61197935520c075506a0694af39e4c8a1191136f44996db37d1c766f1909c3ad7823210681e0c4f1e2ab6c641fdd891e131a1b7e2eb2320d62af91d81ad74461edb488984432de07e50607e4aa1127c8b1472d36f1635e41747f957c085d231e270421d83898251c07188613b2e8bf9408389b78238764c0b1e6d04c6a24211042e25071046211c4a2d55174bf96589a348d170714c7825e46f488cd18de6511e4229ef608465d0520cc417409154a473b013234293814627508e9de6a44b84e0536250242fd126e76f5fe2803a35d574ab21251d07526bf08e34d23baf29c05238941c108282b0148c8452bf9af036f5ba40f9613288dbc8e694685c051034e460181d262e42291d01fa1d0979010c68e895e5926f89530231d088149c62752fc1e47088c906e7108486b29db61123bcd4a4218babc9d8225502c481e11098268c29de4795384c9c8d0a3c828c6a4258130ca9c8de51242208943a522bc8c246d3f53712c42e049a4b48e27c81757c9d65a4713e476f22a85c320f44b882e00e0dbc1d4483b36e227c91d4c09829c5d64944afea59cc12042402c09d5820d1880d03b085c06d2aa878109d835844e235f84813230392e463d320ec485d1189e3c131a0458235874252289469383d4ef236902b51893474222a89b5e1064d1346b099c74531e20ce276913384d184aaf5a8c50bfd5f06026af07abef158e4a4385caa8de36121efc032bedc6ce0943fd1fa3ed12e200f14e289915359))))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000040010400008004001000000000000000000000001, 0x100000001455d5548050000000000000000000000000) :=
(br 88
(k 8 16 0x8a1103afce55f80d0e2e0b44a030065d44a629a596c143723edb60f12814a6228f9820b07c1e4529808221a0283b1853db553b0dc02250f96e0632914924fd364370246e3fb008bed927702038eca6a52d9886e1f00802961101e6317d89cd6af0052c132e05a035793a35ee6fe90fd282fb530b4ca375b5f255a62703cbfa459d4e665028fb3932951b9ca9506a880457a58440280d448f4587fbf8329149c0612b633914de03a539)
(br 156
(k 7 16 0x6ee6433183b338c62f1b88c146c31bd8fc7c3d5e1b84a9e130961e5b43094b616af171748203d0a4b052096d5ef602cf856a043cea0aaf010149407128dc032a40a7c240c00ee2236f01c6f1a69052080a4a4088c0212ca388ddc62d918c402af45)
(br 166
(k 8 18 0x8c777e1148c6c11df8422f2a98c1a06bd9d83703db8975587ecbaf636010325c429752e2f6e08efc22918dbd8c2b93996c1d81694b6d540bd8ce2f1b204ea450103017c28d6c87f2012d1fd8e407a146dc21841442f1dfbd804084176e4a3738c36f6012d06d6a23edb6aa0ba4642db06b1902050143ff779265ee40d6388dc70fda05ec0fdb1c040c06aac5c468b1ed740d079bb2c380d1b88c4b1baefb8940b0cbc70e372d0084b0cb04048243118967f5d235ac6bab1e782ab2e9bbd8fe230ddad97721ff09a324f15e3f95a89fe7b9542f43b1abc57fb89fef61d808d8187b372786407c86494025a3931c3fb408460db93381ff5799d02f6011f6f0861f56928214300a142fb10d5b02f67bdcac90e17f28522fb83725fbb1c18c3d0bef0e3606599f)
(br 160
(k 7 14 0x9bcd965d08835a14baf6fe5110455b49dda838210500d3cdcab0ca2c9a2ded9190e033d88a118b5bc6e872680d546908d6d9443929c88a37348ab651b91da84845e305c0a17d8e413232559007b20d6f697d34aa9445b56f438434ba68148aad5901)
(br 106
(k 8 15 0x3050a3f038298463214821ff578360ffb1d5f7212e1442b7a1ce2820dd57b05e179bf4118b5ab0938264b288a21e8500de80d118892c0f2a0021ff81c141a497b12af5d4730aa25f145b896d6a00473162f0d84a392ab6ce21cc59d8e21c939bfc6947f0b7b6493ed2876230ffb6232497fd1671031fd3d56c68a3888c8627348dc1bb79a4595d4b1c46e119541667a52d80463058048f9b5090d6757f4b9cd6a0eca07fc311fb785527f10de2763339d81ff18c032a079cd444a09939d22307cb88422701c07b901dd5fc755ccb8ffc1317fc3fd397426c275694d)
(br 92
(k 7 14 0xce050ff22fb168430d0b9c65baa53986bc01e5a4d228db8d0c493fd387edec993cc12232d5f8f699068244614664ef549953f1928038246d321184732af5125bd16a06f19281112c850a16af172685a6100b29322fa944a5b578222361e343174e28d1da29382fcb55fcb61b35487b20ffad5d3229fabcaf0fc472e3ed29de578465cbd2e9456cd9a59925114a21ff39)
(br 90
(k 9 17 0x1f88b9c4c8bc03b2c763004ed7a0a25f90225a32160c98c4f973a280c26954022f75b1ec80bd9019dabc9c17328b61c08f4d8c7608dd6c62f80e0991b192ec99dbc433299dc42e88d0e170b419954fabd3431b79c514fc730588ae1388790d5ea200b5f2588cca5a1baf7795e0b7304fdabcaa2e22abd75167e2311271cd5e089393e1342962e71569e6fd1b749f8040dfc2d02cfe268052cfc2212c0a110b579d611433cc3f4b2088c2209452702409ee52a870fd9f8040c31abe646aaf42fb77846649c94e57797a9516894128a4310416994a87abc06a32e168d9169f8883c2aa34eb78b6dc7658c4501c580feba57de208d7f64375e09d17c2d901b38728bec940911f6c6556d8092a9325bb2037492939d845d883d461c1ba2cb436030634501eca1c94cede0898c1eaf0180d282e11824579142495444504cfa430247f2e5d9915e450902a8938091fb98bc0c43819c405044128aaf31ce23b03279f5b)
(br 112
(k 7 14 0x11812e7118bfabfca17017a531f0f180c021685a617591814c77e228b40d1b9145b6fd8284a015f8d14a0332afc5a0212bacbabe0186501afabe48c6c03288dd4ad55e84d5509fb1a00b54621182b28e52d5ea357fa40488c8a4ed3115a60315fed5c7011b6f)
(br 86
(k 7 15 0x5cfc1a310488c0224994c68b1cc5e975a9a76207ca2cdec213c14ef5c99feb52d8c7aaf6255eba86330b1c7f65a06308aa5b171b83730939bc5fdb2af8c42c09029fc23208344249112d8225b3139a29b65f009157e5b43)
(br 94
(k 9 18 0xc14287fa1b9bec052f88c053fb98688a4f1f8efbc1bec3c02bfc2aac3756e08963f5d125ac6b1f9040e0bec463f5d0689842016a81ae70fd2614643dc5f6766505bd52342805c40111b181ff3287f671670ca5b41178aa92be034047f0e12f6250450a3706826461186e236f0b89651038d897c6023f9894a0098ed91f9b3ee2fb0dcc2de36069878ce2cf2a04dac0288426a76b3f92e148a25814478200b7e451fb892d3c1d969154e3f9790a9642a5f55ec610d92c464516c051193f61fbc716c051187edec4aa212e155697358b40411888022339a5ca93831071b8ba4619c1c6e23b93bc2318caa88221ba5a149c259bf5ce9701bd055388ec961fff707fe858710a1325d6a1223610465b3b4527022b15f3bc2322f183f6c60c4232f1692d8c7f612c3fb17d86103e4b7eec7273b1eec665871b9f)
(k 9 17 0x442585b0af93a1c0693a1c1b88c9d0e7e0155016b11dbc49d9c1e0be23e51df0b780d1f92c86be235f8de1b0f013d6871f48c693b08c76deaa4a0c9a402ad004dfa2585f0292c457a9e5297c04b6868505a552dde8bcb503834b60a36cb64e308daf858365b13f4433191962015f10e711b5fb4c02762d0f096f100afd0cf70f044fe5b12c0e2f0283d0a3616ce2e048260088c7ed68673021d93899cec5f9378b4072e83b1ff88d5a0a2d08bf8d3398b4dfa2578cb87a68172ea788d3e37012076311b9c44e10d81a079b9bc14ad1b985ee22cde5fd96f486d7c62167588c230dc2f84022ff9d5540739d6202088d20d5a87f4ba9e86ca34d8dc6a51a6c6a537969c40bc6cc22e0f38bc4de0a048127d1b1f67d568b23022fe5b310e2bd25b187125008b43c6cb88b444b6b516c7b230b4445c07a3ec0ff06f64632a83cb42d01a53b45)))))))))))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000000010400008004001000000000000000000000001, 0x100400001455d5548050000010000000000000000000) :=
(br 156
(k 8 17 0x73578feaf37052bcaf894c88af2185b70607c912796310efc7f62c85d6f2ca1abcf24122c09188a031b97e467e18c828a1203d84f26f08cc68eaf0255e6337819c4ec05134fc3f3c9cd5efe14a55057c5d35b8c8e0137b1ff93ebc8a3a914230c883af994701806f60af20712f91c849e0a1e459538dcf7a0bed2abd49010dc612291a2c124049fa208148fc4278288d8c470083c370511af97a8f448498967a3d34b27608cdc52413a4061ff4063fb3f00c8a020ffc5583f5ccb76b2dbc8269249f2a753ca581e2403bd711f0fe4d3c84c04620023fc687fd5e5937004768f1bae82fb116545ee22ac32fe41790507e794682a557a8f209183280c6d628a52008920608d7f25b7b099f)
(br 80
(k 9 18 0xcd1f9c8045d7e0f08307fac514b51dbc4921e652182c05358847e0fc30c6fc7d08452095f0384f00c7f61313c3fb01af9f8285205315105e633f11c063083f0d7c093ca5cb65f26814ecab149888fd1f9e462a23c8141102988ca4707af8d8f846110b14899424223f4508a12111187a256c1f03d068a171141f6258914c6ad02b29646c450b83c22c2012235b07c8622104fc520ff4508a17112cb080d512081fe030f034b2cb4a724a384c6c26681d4403fb62a51da0ce4cd311f5064658b9c390ba7dc677868a1189443390e4433e91e1afc392cb9cc59411248b28a0228813d296cdf90908b34e4623be52a02088046e7d4a9184a114c65b419384b28f81303ec133c8fa7c8cef3728839454f9e4043b1c80d5100878381de80f3591c241a0703ce65b01d344539b280ce44cb5988e65b01ce69a033f0a507985a6973903e4e021207c024e8b2304612076504a390701a27133c81f6460103bd568b52380c45393f057518607ca574c0661938064501194364705b390d8c54514aa03258d)
(br 168
(k 9 18 0x43e53c9384e0340e16c223244be4b430c4ad3b11878810925d9a88b6f121812fab51d27639009ba0c014b03220dfd2e464b9d88262b54b0ec1fd81f3b68b5a84916b14688b083e1b03084a8d8abd1a8b39718e309118392523edc6832708fb06a04244b23009681e22774a6d83c078c67cb24f4b12c62db588b4443f983628b4b22d6222c20428fb09168c4221cc896c02320620ff7f83634500d22d286c248d78834866ecd1751e37129f48b52ad4538f8bac28a250904e1a7f5391e433911230fe1f2373824220f914221a02008c941a881a023909810345d33fd2c4a62048443ea71896acd4b9fc357c51538550da0c0472a70d07650c59a32586768a04496253b22c62ca3e2e8dc961b0124b2de989514091fcdc9c4fcd390c41225965147295014912c3f93ab7340b37334220890c8c5290c46bf3c0fb19a953e8464305938952d443f8892c36d5044349232954c608c765aaf59d2a284f0a0688c6ead248783b0c6651b2d4507abde4040b218314f39002764f0e50c3482370717204391683ca204e8b897d7509c412ebabbd1e96112301f91088fbd1e6e31a1c3144876390d51071de96408881c0465a8804010cb4a975ac888c82a7070887de47d2a98227398c4f32091e47de9609c041a220fa1a27194448a4601799f03)
(br 108
(k 9 16 0x10c4a310036e251d8bfc0505c04959f0185b9c8bfa3f014fe480e4a1c84c3925510d52d01288941f32e2f83c5a0b8445bb66303ce607318028f1147d85fe0d67307b0822ca63019c81a06cacfdbbf80f390080c0b0183872010909c5a0300c053e220ed0672730325f022722e037fb712828250d348231a0884b2d2847e80689329c84815929f5b094be0aa2206b350d84e10fd86c45f02b0c3c5c0100aaa160097c0a3f4f872e507a04956405b183c730e5a028444a095883912888258d940127c140e0081ceca22692424134483fe951fd2b3e81b700ec21f81e54b64a06364f8045f0b9941c97d84ca1ebf1b00b1e954f91e9f1f8045acdc90152a0709d9a3fc96b7f00739108ec6c3bc942e7f4b068be39090300b180a2a9645a010289a763666adc82057f1100c4a8782c06028886b050380d3e0288dbbf80881d85868710c060f3b392f81496941447e4a12055bcf)
(br 86
(k 7 14 0x5abd7c8a059888345579184b450128a2d2923cb6fa608c84508a365b23b7ecfc977d0189c14070296cc47582da65ae111d842301b2acd7d446c8b433564f294325b2785b16b0d155e362648a13ed2f0a1205275139)
(br 90
(k 9 21 0xeb089bc11a88781a0f08b28aaa706af8ea897584607ab01b1886830049693966c4b32883c06896f5f0bd06193a91206088bb18030902b2ad9e26f1d8167788f3e0c1390c9a8134888b8230484c9c7e0f05c760f0cd89724d6f5f03d121f0460327b91342e01b4c2ec20f1304f41ec80cfc6794407b20bc17b2de4fd67533c514bb3d148326b6c5e640bed81a1197813aceab6c65788d0217651b0a246110fc1c2303b0c5e1187ca21a1443dbc17367943e510fcaf590704434e55cb3c8d8c6318c5d946c1101e6505235b8f01f3f148dca8b6953580c3e1188a234184a9f94972dc4832e6209ca992d80d454e1d54f2e5b4cae879560fb7900c01a8d585145818b944a2c0cc356de0c3122fef459253201477b2b34ca2c304275e0b45dc86cb7943e366bc37b196c2d5887ced1406a24e114c2030b422233bd9367ac640c98514061a43c2d2593ec51970156eac08f05149c1da28fbc8ab014462f08eae0d161c04ced5e460d1bd0e0b072fa188b05957650e795905e553b364863b61968896116a64f2b2871700c8a232ed382ffb496586eb65a5)
(k 9 20 0xbfbdea27b0af4f5140ba82e09eef61379343c86472280d0605e5cb60341f4b0d445d1f3f0963f21408345207a0c0e3789c8619ef0456c1b1e130c6a526a0cca4e070684c229384e0803f242c12753a283de40680622b184e8e2cd7c48fad65b97264049496d140a43ef0f209ef4baac86130d65b09d590dde03813e878862193427a555a295e43992ac86f3049e4061f82a2464081b6510836eb4704fb23a8d28386b8f10a0c8a09a89196ce30531044aa836d914450bb1d624187b19062331c5e942ab7b1d628e1c2deb12ca39342363d2d784e0489d6c9e2ffd666f13e45a6148e981e0b22abc0320c8a030f5a98ed9018bb180f57f98ed91715fe0607acd28d85b2789d662ff16fa70ce1018037509b1a3a88610906a3c628109c7907d8c50203a8818c69767a68147cecaf0592400d0a970593c14267e3103c2ff0d5106c222fea2c1a3e0594b0a0a2375e032d2903213184bc0f01e481e46a21f0f61f27078a48e2d249d8613242c060f51eb095f)))))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000000010400008004000010000000000000000000001, 0x100000001455d5548051000000000000000000000000) :=
(br 84
(k 9 19 0x10e1fc80d44408c98cbe278b1f3940661d447d3289393782903809918a6555ea21f4ca465f029388b11848140f02259b8fd1ab4d33689c6378c08c6b1409cab4f6ce09c1fb4d9360e4d869c9176e13673cacf6581c1f513681e5d03c08da51373dd190f5b1e1c89c5dcb478da9b2be3ca3473e23c168fe4db6e289ca261c9b6f0a39604c79b4251cb14da8ff00f2a094d89936ea0963cb4090391e1262cbfd89368fc0d1ab55c270143b3905c061fc82ffb84ff2b7169d9383a9d9381472578f06e730336023684c23162d90fd331826be1b52c0a208141c52376f1f0dd0627ca80ed38102c967f4900f90f3a819b76f0520d5e7345010dfb6f3490edfd11e45208173c022633c0eda9b0eca4025391ba8f64f36a0411a4d16468d5aaea6439ea139c8eb9e510104bb7558041451118fcd)
(br 90
(br 76
(k 7 11 0xf11c46f262044f1637034a8b1a5479fc4183e94feca184ea6f2703861568881c01750d0300604d8a2dc407e9844eba459ba4de8e2e7589b27507b28c263ba818dc54610549c031381e6e070512e124b02a490e71c5a3)
(br 162
(k 8 19 0x6a20be4a21a095b4071e5ab51c98649576035108b6a5b1bda74a4e17a9c22c1044265b415d1c54aca2956ac532a88c13feb4c060a110d1f1c21ff54a8a4e62832f3052d6984e4aa28b5c4712b4ad94c52e944fea51693695451598eaf75030112e5b450732d0f13abc8a1f05258161f2d89c02ca16a1c0cdc0b068644ad30ca4a3e068098a2b5d984a2060e79a2cba6d1e26e8b2e873450881db4021ff1160d17c85d1b8edbd0f7606258f)
(k 9 22 0x41092fe412dcf8018dc34933ee500caf8f7a6d1282104d1a94c615fe2d51ec928342112a0414651681a882127a288a82458846e05492d8834501b6e0649034123789bd128124aad4b74624c26dabd4a8440e03251fcea25050137a5da54144aba4283cae7509f62f451260714b6a8d2a4a820882495250d51224da28dea544b02cd20cb5030287f2dafa0db607f7b20febd694191b80dbd1408a280cf522d18a5018492b0825228c76a5780e94240a5b7527184d205ad84a03a500c0934a8b352c250503b28f8fea52544607f6caa7d5fde081fd8703d0e711d9683e19112153e454a86411289b6ca2bc98325ae21a168458b3ea883e13c73a818450194460a28351f6fe2286406b1b503d2283168dd634ade4a82d76093cc56039f490100c0d0280dfc0b0283e9403c5ad06445c3d688a1b9b5268c17fcc2c62d40827fd8d5f77461931ef40c4dcba94815b076c60f944f5b50ffabe8c9c110c49e9717da04204240e452ba6e1e24ad019e151458bd87129b7a85a194d91851111186939280a158883cb60efb81649f40f129b13928021b81c0c4b7a128dc30928de944e7f0d6f8f)))
(br 152
(k 2 3 0x5a34ef9)
(br 150
(k 9 17 0x283c8a468bd30c76b8e00e251e25291ccce6e67a4cb5c722938c6b12289609139164c277183114ab469ba0d16338472a7d45e3b284e7083c1c2529114dc25659101e5b1782ed4b5e7398560ffc1f6a12f39cc1c7304805b5c756895ad00fa76a1e6e2a16d5e45030b5f11da283cc21230ec26567d3184135a2d71d5a5a1e2b58d18f1d142ffd63a6ad0f0248d07f50f765b873e018dc9619349a6c3318ca0f6187c03128248a43261b89c147d0495eea250791da96a07f2f774c68460942417261fd2ce9b9832035883c3b379651a1fb508a03230940726019157e5c13088030908e3adc88ca49cbba4234504c0e093a8183e193480c160c3164e34be3b23d1a14824428f251fc9f0eb54409b1ab45f408849332838f66d409188a523d8bf7124a2b564da6f07f51a872d57)
(br 156
(k 8 16 0x2da6f0b9c4cf0b99f6a7f91cc54e74880791371140a0f34b096a5a80a7d86e208d14694487c760b07a6308140922b7f40e8f8540a0e2bc1c12295e80512ea066380773738a815210388c210f88f155c054741d4e1cce2456d028e65b570a864847307e0d36198f01c8f23c17b39ce796059637a827173e2494038bfe06224b24aae016057b251263b877a818dc541501ad)
(k 9 20 0x852c1da2c240a24c0a4288e781fbbdc727116a587748060529c0677a70200c1e19e9116710bfed4e6e90c81303078640fc387cb22c0b049b4ea7d0faea3140a2eac6907ad53f4c33cef642587f38ed9872cb090e32030930e96615020302e98ff24e4a9b5c20f711f00cda61388953aaf44e9107ec0c1e19e98d510510f01c641a3e01f8b0e0455e0f34b0926c606a05940a3f6a2f81c5363e0f0b82e4e14fa5fc7730beb67d028f663c9dac683e158c743a7e44562b88fc98420705061d38d63b857e945406506f69b7ab0c0626c2b9603871fd83e5159006d9e9890195fef49380633fa5443e0f89ca2ba8b13627e939c062a513b01fd2c923c78f05946b898c2f263129c8cbe2c8da3e87389d80e36af502120d7a812891488ce23fcc6a1d1e538157153a05b5328959c5570699b853a83bf574968178449c27759b0324d16650384281075ea012d4a83a6b3f99c9cf72c868880e092f8b4093b4085384af584fa2df5204febd16809167322c76bd0775031503c5a22c76c22df500cf8a51d8bfc030792c2d11e90c27507807caff45f078ae2b97a634151d37a75270180806370620ee78bed924a0140c7a885f25108965a310091a714086fec9b141d0107f4b4455c8d338045d4581958566917864018082a034a89d12110d128fe0b018952a0e2e2b84f1a6700b88031289e3c2c9680c04ce7603fe8f1564a541603371ea5a957b81eb2278105ad))))))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000010400008005000000000000000000000000001, 0x140000001455d5548051010000000000000000000000) :=
(br 168
(k 8 17 0x4584b03261a6525849868c838811283a2c5c008bf44a009549d642146a3d9689138021283c84c62e1d02fd1290804271c8058c938d590243a41668b225556903caacd6509c420bb94d23acd491961e730c8ae2e590d11054069284a2e95390e812b93b0929f570133812010e8843b11270722ec799ca6124b66872490349c064cac0093a540e2500b812780444ea1a0345c0e2501da4b50c05fe390f3ab3cba025183a378f2d12922054c4a537f4aa4289138e8153052e03021a2232c4a81151c82a5d159d4ab33dd422430d010868115034ea02894f29838110d248273f924051e7d0340e59c72d9f03)
(br 133
(k 9 21 0x1a690d24ec60692801270382a8f250e64e190581c4a5a0e894841d469482b09b49651a8208505bd8a8c433028d0d8b02af69b2389c4d8189c8f8aa3448090081832571602b021a391a516192125134326915d4702254f80d0f0e5a44a5917c86fd3382dc3165a764f9929b15c4ecf0291122d2152ba2d2608e3978966055cac243498c041225130421243610044da0b0413fc55361d01814f8791669092011d48c0894a33f8827f814f87c282617c899214f87902563213834bb0ea8d1227076e6063c0085503368f5ca7c07dc4a7ae8ae070683601004a5463083d8c01692144a0eb08021e2796c8e25572126d2e310c8e4ae010d810953603059011282c32aa26d7602b71281938720996edc4a0093c3423aaba58e3c06c04860b2a816558127670010cddc0aba8cb46b006044a0081d8c016909e34009328f35dd802b302272125c5d9b0c868a8b85ff0bfcf5475f8e40104836ec2fd10ad64b51a2489390692c382a448344e0c8e51a529f0b0aa391385456320f4f0108b975ec6c4e544a89c6c07c0a3c4e0206584ca0363c021e721c80564630e726348f0c8351a0640fb67e49028f6306a3abe680586404b42790492059b9f03a931aa0207172100ff0f630120fe133c6834252644a42954f1502107f51a564e329699c253291c3ce4172c87b1512a541a1f0a196142712108168d358481e3a0d61004068d805ed6e0281200bdb7c4a8d5d132bb0104894841a2aae4f8123907c684e15038758c53463183401318741b6e57cd71)
(br 76
(k 8 16 0x3dc62a1d03c6e650b8750a9638c54720a14c3f0c394190c7ba548e832b171b83c0ef191c1e7604d0a0041ff2bf7e3238384e3dd1e2c24051841e8e6509cb62e161d41e121718c0a048bc26073b0540e2fee07020642ff78abac44590b048b410b0bfe5f348fac63ec5818d2031ca180f9489d85b318c88b5f0b98c17814a81817f8191c726943204ecaa4e00f90f050051e091f8ec2fd030641e161f9ea0e0b8ddce07c82b0e561cb41c98d7e171901d5713f180d0e8383a83051cca80e059b0aa4e4d752b28cc7571c878c24aa683d0c58804fc0d2fec762aa30c6733f5ba8c2c05432d71)
(br 166
(k 9 18 0x2b09617c9755dca7e05f207e87414052082a2b8b2101226bb2602484ec4e3105f28b398ac16098828e678bc0c03428b9f9c817c858e43406ac8370f20818c25d2b3148e5939094b6891cafc2a8d818e728cec3c3f935825d0f29ab9922539058d689718e44a3376470ad960103f068b8d91c0d30c982a1f805ec8f8a1e658dc2d6439068649c16042b9f8ae09068581a575b8180a722caec822c8e42c730bac912a8d56b760dd82e8dbd8dc02b2390051c3c370085e762ecb201570bd84151c8ee945c0c160407e2e3b17b6c7f008ff244a178fc5f61e0a090493f9ccfc1a0c7bd2c2a2e13804ec0c0d85a7c0657470328b238585c063b399b2d13e75270e92e6b6d8757e274f85fa8d0078692c1736014f4bb949b9f04ce60105a37044b099c956c9314705cd)
(br 162
(k 8 17 0x5f6bb995c8c53d8282442048ff7d4c06808fd2a2506e731b00859682602812be0d61d050498c6d0e5b369514a0e6304808180f0eb841d4283c14077140af6620e0bb8a1d0589c14128b17c0a06039592c680b271aee42706807099f8341287b91940a0f8d2505d1b2a17562870f13809c8ab530482c2fd80b0704a980e091589e347332b239c3657178e426974322d7b010e85973208bcdc373e98295210d0f0421900ab8ec1a560e41716874143c2629958041ce11289d7e12e227ed964ba54dcba0d0940104dd95836010e73b0bfb80f4b80826ef140905c9ff012d0972087dda983fafe72c0336026a7772a0614d0aab068045d16298041abb5d058158782c1c121741c162d21995906c02048ba0336953981)
(k 9 22 0x5182d32951f936a301c680796039820fd2d882250b0830271188147e561ceecb206a61d44cab2581e2b171d9d54c4e090586e3f2189c560589b12ca85c167e431383a0d2b027551726894641412e201812c6c9806473888d057f20a9cac382c814124e162b9643209c52d00c068fc145a5c8dfbb53138182c8e2e238170383c0c4ae1c513e4ec11c8603530c838157414d540e2e09094ed66046c1da378466cd8c14d9ef7cac2149c6c0c275b96e0ff89c05fbb14ec14558783a384eb3028700b975963606432701774addfeec273185fe06472cc0968ba1543d5c8e1d4d80d4c15cdadc0d958876e4ee2023a804a992904420954cac1b035704b9602e3606431d50ae2cd012700beca69e7e7b139280402874a6e2579b227366420b040a373fa9841149ff34210145e6371535cabcae78819b23724334ac864e2e89e56c11382e04995901e505b3603ce65a03f217da7a140fb252caeee4394ac164abb89018e1612a90c09814b6e2560b5139e064e0841e8c9b728864e0f1fe6976064160f6084c14121ac153c054901013329b0120b272cdcf2c082b03e1c145de506ca83ef28141f9a264fc94b1958d3905d4480e1d6ea301c0527aea2c05718d05d67bf868a43f838ba0b6f9601c1403c14caaec37153950240727ed160710129bd828be4711c8d6533117aebf80d46f0962cf2b8d6432b9bec703012d15e553c0e634a64d0fc5fb05710a41a712d419b07e294f015052a09d2c2695b7cd9f))))))

private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000010400008004000001000000000000000000001, 0x100011041455d5549051010410000000000000000000) :=
(br 150
(br 178
(k 7 13 0x3907a352a11aba7128a55e5120a1567b7f44bca55047d04c0efe1f414843cbea0918088c9748211bebc803ec36f6f2958d2908f0509a9c1347a68c5e4da891e4450b0c94cd846c91d965ea390a4fe7d951b4d67f9b37)
(br 86
(k 9 20 0xc572829148237b241d0db86e6bc4a1b88c7207128291881f64a0509e3aea05fc9f47c85c43625ef02610cbbbc8c6e24c7c4a1b289481d07541b07dbf2624450e81ce203c840ff0c41f143e90ea90a23b917226e58c41c22fe38b141dd52900e5d53bbc822901f6b989e1129c8d5032e4e55e36f212852f27524885448440b0783ec9592ef5114795b4290712903c284c1279897286e6c1f5fd4e0f94a88623083153a4d44461e3e0e01544de540a50a7d510b0e84c1307cdc140643f0a79169488851254d91622449c53626124e10abc72510d89f91c87236f2e536a6c7293a1cda791358f863c5a97c475e139e50e5a69a1ce21481c468927ea5794229958cb2436d7b17d0e2317db20ff007dbca561e4c791ba55b3e249a1c5f616309dca72aca2ce1633904f5e037bf5)
(br 92
(k 8 17 0x699ea0974d12b902847b09546fd3cb448ee2bcb94b117de26f797aa251e496d0de09e53680c9cc5711f00911aef28dd0e79114ea07d5e4e0710e3e436d611bce6690f510792303ae44dec3cae6bc4a0679b3c23ee6bcdbca5a0f83c126d1db88d8f2129c4f23e04c3e9665044a46e07911b4538fbc849c8c5d31880f2237d16276d2504a1b6d5ba24f2373915e578948c2226699347625097b81)
(br 80
(k 8 13 0x24d871c8b049e4236297d847903b7fec55e63254c521c75e44e2ff03d5e02d8962f72a865bd26269943ac62683e0f843a948dc4b0b4a46e111e43e2887d041c9fa1445d13bc9d89b3c93bbc93621203fac7129db78097502cfa26c672158dfa22af82b229c9229a17b10ea1d1f1142d948522a4c7522c49e5541b8d61295510f1625ab18e544b46c1101eaf2313134e62d090ac4fd02e0cc62d197b)
(k 9 17 0x51b88c1e07f897c8572934dec6026463727039c80e12c4e0b449d8dc84272312d7dec348582303b7ac43c5a89c9a036f788eac63e5c9f411b19a49d8e72a2027724212e264229273a80a3e189d50a7babc89d903e1f2c57a6864d211814d2e53d97ec9cda1358d560f0122611038c4c6da3ea20641e4d3b0b9741daf09d169b1f06d463cdf1720b0f8a7949cdf1da89bc18c7d12a29b870dfca9b8f392504642a743abc58aff43a3e026c43e652d49a030f92abcaf149b44a72a255805f5f080c244e13154ca0e1f8503e42050063e133d896324604c6c4d1f02838a72307d7c240b04894256cabd443e72c27a82b3b589c84d12944da362e904e44c3e18806211cbe8fb4e1f23144f62c5063f8aaf1d3c4765b0869ca77d090f790741e45318fe53a0838167d157d70a52017148a2507c22527203814fe6e27950a207025b215fad517e9dabc0f14ca816090121e0b0c954ec0507d783ede4e40ba889107afd78061fc85d0f620890c55093985d6a030c82dca0196a6901f5816451700d5e46a2c63605b9378a44e4ec0f900c28b64ecde736265014f6049c9bd363cb4234582302d8abf84a701c6f6a174946e1fe2048dc0e320244fb4991b1922191344a912d098d689417287c2104c224e7914fca754587cc6ba53a48483e27373901ccb0b8aa4d15918444c0715a0c64164782cdc07114160fe10260753c8c98ba2523097b81)))))
(br 86
(k 7 15 0x2593f205cb0a4833102a889c7c3fe4baa21918c1f759bc5a70bad36c5c400ffb17107d8bf6270cd383f13ec8e62b0fb6cdeb207ca2452f85d6bb26f16d88b10fec9c41fdb32b1b08795c87d848b194dc79c81f94a8d219213bc259ac9facba795f1888c1857c4d2d455f92a311345f0feb68e43cd2229a59407b4d7879cb6a80f2a1f89daa1fb03511b)
(br 80
(k 8 17 0x126e124f1c30e291fa659c76ef2679386117ec43c9bc22ff064ea65134231315464ca0b270eada42dc9f80f2fa2934636558a88ca4d07415b6029583c07c8649a595f1f05fe0f05fe320b32ad4b50799562a25a65946fc1183c03fc1f960536a8da9d8d85a399940b1584cca0f7926d8841090249c1a03b1c094fc84fe20383564754ab162d4478825c27899f227e8bfec422d8b1c4ff8b2be4fc7da6329222d0061ea5158bfc09758b7843ca29cd96c475013ca89798b8721d226d9d4dff708f90c3f1454aeb4523e4dec56989fe0636d8e3ee107f82bfc7c06d38770bad94098fb0b188f922cca099349fe16c3bc80cec70bac5b622298fc2c63b1b39)
(br 90
(k 9 20 0x130253dca13e45a0d5c83f6264241ab909f21fbe51b0a47c268ac364e3101b725b7501d1623a703caa2b18c32d91df083ec061f7906c0d8ba2cdfe5d608691b57cb8062cb3c063601c88495e1e458c95e8b2c8c2430db68f9f805058c812e545a54f2630c8f89a1f0620e4b048ec630b8ed0d56da6f4a80707edca9ef221a54f2d204cec646c790308a120d07ec06148347c9d443f728eb090685c6fb907ec6f2c834590fda55446cdf7a8fc4f93c5bfa68b1f8103f6265169a41e3b0c623348983efa0b07a250c4501fe1f0d98d447e326c88c8b19165b21f1ba708a6f32a88a2b9b11f91623631d81c38328b06aaca20f945120e04a244e2100c0f16114327e2e96458648b1082c225111456193a9876c26120be4a21a28a2c1c61158bc98968b158c20fb0187ca2f2139e406ba87ff72ba728f2a2af0f8f)
(k 9 18 0x25822452fa688c1091bacac2b044569aab41848be2b0b044162e134563f6f0b82c12268afdcbe1e4cb2c21228ec9a6913059961adb41fb0905c084b85f24e0f3b15c78231305a3f6ebc17759a4be3111df9d6af0b82c452fabd4e4307a682f6a5a15844492560e4ce7232f98cdb2becec64093c84281088172d2a02be803a189c4c65114229e6141848866ca78b43d341300e0b06a787a0da407048a45a75098447793c4b54039e44cde7d9503132456120d7fd600c86c65a0b21cfa418144c5a1e0389686450196dd465446cd32dc3cae8025b6dcfc2591fa298779211396f03ea368da4fd0744fd05914060ead6c409259443d3f23726358c26562839881436bd43c0487f3a615fe651b45c9c083a45050ea0e13f21b070f26814c7c4c50d883079cdd4366fa2c4e4c9318816943102f88c92649ae81316c635934320d1862c09f913538da2d6e7e4914a585155914e67e0a0fc52276d095f1f)))))

private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000010400008004000000100000000000000000001, 0x100000001455d5549051011010000000000000000000) :=
(br 156
(k 9 17 0x2689a3993404b71f7b34c1d5ea247c120103c72f41e08a05e3b50f805212a8a4ac3b0797cdb054d134ea73097b1b03ce6092687c2a83d351a0846fc76a361ccc23e0f04818a8434d0c8ac2904ba86b1f96ed51a4d1d4b6451901e1d4d014ac090381f2e701fe5f0fbf1b7481e0371b98a88a3987a9c39a68e65b09a280c1611904162082d2d8e13e3369f8160193585ce790925c97092909fb89279d4820780c541c033b5712c6b2d83c8a3c81d1fa7ecf1ac6b0ea68a81d1f878540745818068b4dc709a0a6b0141c3a360e96e0e523e4a0730f04a7e234508bc6c302d785f0fbf1b7b01821976bc6c54910798600bc6c32a9e6bd7ed57b1b0131c4b1b062291b01e05038d92c183ca581c6c0722151f0940a170183d8a249e46c014978a3b11878d6735c84a683637e934161181496d55c570185fa1fa359)
(br 150
(k 9 16 0xd3014763e9e5054e3121036260d8f81cad51a068b1318e063e42460f89e0b0f87a341f2788446966e0f844a431c7c5a0f2d6451a060e489cc031481c172e108c422da9341e108c5e7840718c68070f8601e0907ccb9cc08a1c0619b546916e64de31524d369703ce6bd08c889a4da4e45078e3e2a995862d03c7d04b2a68172288c3cf35aa45ce5a322691482029343c4d911f09c92750a83107b1ac47cac6c4da680c0517f46c930e83d8e1b24c0a0ffa36d5078a0141c125673a08b933e2484f24604326311187d8c1f7329570ac1e29c8536514bbc8f2971789c7c0781e23c5970ed1601e3b66d61c11a265d6b1a44a0c112b9d813621d51a1223631b08a6b3a95d8ca4e49404a7d14a897f4f6789078e731f07e1f0c2a0fb149a39ad49a0747c3c2302baabf0cafb07957bd89cbe28874953409732d1b036730f0ace60306d34243eae1591407114ca25272b8f86ff309d4ae2d0902609169f5142261913959)
(br 162
(k 9 19 0x8a2d011144c014d0f83e07d7c02bf0983d351a09da81fd6395bd80ff1847c708b4043e3607ef44c615a8ac2b050fc68960109bd9756f9847c222d4825b0fdea7c4c288f804240ce40b78a4925994251635898640c410680a2b1d698b4ca5e89ce3190341222c871c0a3e074a07642230855ee4361780d7c07f8423f4580d5c1d048d836562600d16be04812c242fa22c56260f156260d0390a797e5703c5636336a294ae738d8c8061e2e1971c2ff08d5cb5190445645005214f0681a461e02844d6231909f91115848d8aa1441c14039043cd6420fc443abe3e9a1947c0fadad43c09d30cb98b66339822bd2d8c6862b1912e4212d8cae7edf328783f0f358076308b165c45bc526120d32d282f095b1f0bf6090241c450ca192693fc7fd0bfce1e51f3b04c3e0701c242e19b101a0945219c23e65631b05c3b02968bc2b0ae944c5b056db759301d94aec51f07c1e2d1b873910a0f3e824472e736989a0e88d2649e3abda80511a68d926b55b05c320484c84132307c0eb12b8286e946c8f8b49a1b01426a2a589afa6ced8b6cac60f8b62ce634940121aec4ec505a4e13deb981d0785c5af627a508a5ac762da807915345fb1b214575f029cc7c940f805b20087cc37ac5270454bc9994b63e99253959)
(br 144
(br 90
(k 9 17 0x3fd236a97315a6019d878123ea2ed4569702e9e0903cae4515a2ed52e7ebd2d5164bad58c2d0b5c762a29d84607108287bcf088a04764754d019f80e11047165d9e3e1623fb0f2c8728ade514ca0c8ac4517c26d9b6113b03c1be26c9167e3b031e3b32614835947c0324d6a8be1145260311f6224d828f9bcb2c74a0fedbe890c63e2d078437898f941f030be2cb856572ca5c04847642b932c812ca3f4a18cef35a8cbda8b16395cb2975a821248cafecfc5e1cd6a1900c3cfc0ec60a009e531a295c0fb018c7510f79093a55db15447cee1c3f5e87f0e0b09c7e057909c920bce65f93019f8f8019d87de4a56c2ba0c572e0781c161917828b291418af2678a681a07651f09a1e07f9066da6a4c7c02bab2b182ec507d0e43c98b45fec307cfa170c83d341f26b2d887d2b8c96478f08ca2fcb6d0ea2c51f01e512bbc8444e70d8a69d8d8a24b8786d360fed96c2d49b6e2c498f9345a5b0dd88d9a5610a5c36d8f8b6ca2287d86d3098785e1f61638d)
(k 9 18 0xab15b04846275069ce4d158482c118a442634b08824059f8296a76320782ee6431ce544e7793c657a45816e60c43c86274d1de19ce83618b40a4487422274d1143b0f5f8b40a323600a0b7341867a4c31b87114d34381201cc452750a56f2fa40c09ab01d0503846d44fb084253c26f0817fad45a1e36320c74c3f14f485bc80b7289f8406bb00c8fd0882c195b7910c3f5f0280a4e0583c0aca26814b46cbf61365cb65f844843620cafd6d83f24f3f0e89cfa0a09f6c205318d510140b7b3bc0b1b1ac1f908556da23cfb929c3ff068a4120c84c563102ba82de57a0c84f558d91fa018c80f0cf485bca887e2ff48fd1d842057b795c826470e628120b1b14e7506908a5e403e407c9351fb8a4ab6cfa311b518d571253649ad80a2904d2af4932693cb6bb04255931880ef73c6d4d8141e014fd36039480de57a0580a31108074a1d407263f188fec4ff795eb7d7fa13fc06bbcfe908b79138183cb201de8f25713914c21940cb70a0d60e213ebc89c060a079d80e0d14988628d01def4e38622904862912ba940507e4aa62c8a943c563a13f59420d14aeb219931440a318464c27d9ac52629a3601853365c8756c529541e03bd26e784d3f5e84f795ea9522bfd67f48aa0ea696c450f1b5f1f))
(k 7 15 0x968d179843b2b739cc0108446a741959cc5fa0b424c2651cc561f110c256730f8bf434044edce020224b91010f93904f20701d221f0d0303422398ac3fb61580c3f1601bed88cd7997f4822b0883401094902207133e82c5c05b98acae28c3824911581a163095e0ff85fa1a12f205a768a4905a67ca295eea1a57010128a651f59)))))

private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000000010400008004000100000000000000000000001, 0x100000001455d5549051011110000000000000000000) :=
(br 150
(k 9 21 0x1860be3e5132a2a055e2fd0455e07c6c22aa99425840985024c6ea228be691b0447d5c9422849683e094fa98092516be85f1d0481205118f95ea217c46090f8d8a9385a4588c56c507c8abe4a144141222a08511b698b4449e342895c078e1d0121306dcf1346b18ae3a364aaf2bc03578da35a6158ca4697790f0361ea62d426531b814d17aae8d07d1b6a04abc610b95d0e28856f461314081817ee28bd571bfd2c624d2d1542e4e36d32c43e16bdd5e7b138d83e4a535f01cae0ac6296078d2f44a12c6e63e90c625d3a86b17d04ea3121074fa07e3ca67d45328361f610a356310f539181d5388ec4516529104dd2c08ec46d8a0a40c4e69128f84caa0f87888815d24cbe5ac31148c248f04ad4094dabdcf1b408ba0e8fa9878b525328362528818511b4d61070244d5d06feb140c1d067c793997a93b134935022f526df7b812bd7d1681e381d8b26994fa1f52cca690322d9e695500681118db1469553e879288bc51f57910973fbc89c0d5e4b01e42072500d5f8e00e910292f140c154b6422923af8f08c0f0714a982437d1625211d18c811287838143aa1502a75d458480a4e0297cdc7c0196b5e13ed6ac6018dc3d2c0f03c26461f134dc143f91e4a4d0f0700e4b13c68fa3ee2abc6c371fbd510149a039348a298475e0a073f0603a24f2512284b791b9d4073a914947c288a43e2887c1c946f1a0445fa370ca0e292522c5e442d1948a891584494734d2f502155b2484891024e6631b46da826fe116f502af328f91a0508af43e135104c1109152739)
(br 156
(k 9 17 0x1e37ea2c2a03d3906456303d7c832187e441f610740ffe27ea474ebd0f065730bc8752a8a4128a07112424147854744539c880a3b2fa68172291814b50b955228603c1c470603d384d0ed3a0c26044fa0cdf868721c5a8e9369c899fe3791b21485e3216fc22a145f6438901cb63104d0d571e01d4e29af2dba90a21aae3cea8953e094ef2114b6360b468463faf5f81c0993d4e369a53b98a8be09aea2d8e06cba7345c985fb0aa3e041c0a57874ca038a403ad50642c17b6d0a9e4ec7c6b0c40fd35a787307a757252047e011b7024b5ee29be37af2f402451142f5e0c496c38b8e250c6372f8d894025740a368b12bc83183e284c4b028d4d0db188282496258b8d87c4a0bb1c55cc3fcaf4025e90f263100838f25f008483fcbd8045d0084c08ba01228dc3b4b5e84b1318a4c020f8e0f9e496440c2180cba99448a420c860f8f4ca2484538ac7af046436593f642290741e0421c84fe8a8101e0e45048a40d5ef21b41d25070957c4605228be05118ed1a25790e61fd9e52ef47c409e70db203091d30d80ebd0f8ebd0267f5d13f04992e96e49bd36e3a28087f3588c6c0080a3e231bc500a3e4a124043b7a00c02055d09824da2317ec4b02ea2fd)
(br 162
(k 9 18 0x228740d04d3814862f825340bf20748402261e5fa50230fa5c703f6513fe818c2b12fa94062f805629a3ea34165a4e08c4e4b008dcbe6901b8a430700ec2632b0307d186e7140c01d8444c6d22b178e84b156430d13dce28b8a5118049cbe04ad8bdcc114d21d2d5f85c3e4f6b7a29cac0a172193453a1413c76a3d9445598c1a090081e0ef65111e510f008bd28181e4d5a90c165a16e26510087cb6734b81ad6f604a7628160582826567d1b4790c01c1b1e510c205b72885c8f28e7898246c0c15995845f11d38551304a3c0e345f2b8078e0529c6c068480d4e430249c0a763e34ac54a2b0598a5d1588c245e15be8c20982d5db22d871b441a70230e576113b648a02b28f8864f8f08a4e0158aa28b612169c471b6a0faad4e13aad4eb6e633c4c1223019f4a73a80d5c2e22af93211d389c071a57c7a69282da284487761447d6a8f3984b02889acd5af5e85fb1b57a3e8f46b0a780e23108167d515e83f1e99432344f3ecc88d7b4e4a21b6493229aa4fd8e616c2228057a73b12a8ba3b5284804c9765554a56363f96c65a51ea4f4c8bc2402bb1a12825bd450297b0a3e4e0d8072ec246d1e4a018139)
(br 144
(br 82
(k 7 14 0x22d8a3e730288502c7af42c8bb52257a2940b1f5603e3c233eaac6d440c0f059a4bd19f31e0ea64173c111f9e47c0483f6791b01d1b4505a1e443f068263d1a368f81b3ea8cbb08f2069e075167e02c3eda5d07148f2960f99e395ea641c978a23a7)
(k 9 18 0x608242bd841e5fb01c2212436900ec113048272183e3efcac970b83113049742ec65f4d02ec08490da51e4b8253644134183d4e2aad4b456f20ee3c2c01c7a1c7f9638d273d301a23039d44c31039d44b1f60c3c918340e17fd2ddb54c1408359631098229edb3ea68784300d22632f8789b480a073e858da892e4b2f9622fc874c322055a9074a21e4d025f028ab6aba0ab03cbb0c98c48a052d88abe0fc4e21932fa06477c07148dff0492c1b916985fd63022a28ba504e4f0880d44bad96dc2c99be0b8e19e3ab5059140636204ea2722c18832280c2236c2aa0692e408e80c1c292ed7a792161a5c887900cf38aaf1b2d48a7941e9af85a96dd43ba6ca009088db080e4c41c980c22aa048a21af117878140f0bfd9694ec7c2b394242767945aa0385823e5408497ec08b098c57a07945f5280ec2a2bd93144daca3e308bfa1b16dca729ff58a3ef22585e0d11856120b8344609cf1b1d48a4198436161fa2d020d04eec4e3e7d5100e360d97626f42b17b763e2d85bcc78db4534a0c09a2a2532860f9a46522c181f0743751558ab5228d222db5296aca73619136cd22b1150c2da2c18c6911e4d6632dc190dd41f05914452ac89969e1ce402819948a3496ad4795e962656fc18458b5ed3b645f49938f8af0782da51e2309d7e565389d343a9142206b500e2127e88a0a269888e3c4197d14ea617d1f4ea0d1fb54974d348782d446c1f16d8a17fe960c6cdaa95846c96c1f74e57915624d1b398d))
(k 7 12 0xb5bb024222fd0241f0d984ec5f908c128b112705a96b0a0c242196838696107cd2cd1b528d245159965c443439a2cb4398ac6cf24e2e0ea8116a28bf40247c228a4e8b5d1a4116db08460783024161f6508c1f5d07d84093741a28fa1302c0fb7913cc31e2e821742422436685de510a24022fd0dc9666824449c111749)))))

private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000010400008004000000000000000000000000001, 0x100000001455d5549051111110000000000000000000) :=
(br 70
(k 6 11 0xeb1b017984257c2d07f58cea362a0047fb0909a9801c7112e909259100c0315418b5298940c563a94c4a30b49065617fc0253b5d901601049542776252d1b8d)
(br 68
(k 8 16 0xc655088980f31da9e49a1b1163fbc72f8f916c509646070f5108a7502461eb0240f4a1e364a518745a1193422aa047e59448c6e1e5f0bb3612374a01a11a8878246d8c3fb01a8b130883773934a236d30981150930f2ab197c3ae08c59423049a4112898d280804aa83fa0132b640cd2529840f907f4754b1544430b64be06476a0ac0d228ac2304d28a944291182512516d1b619282ffcaa0691728d9223e00dca362515a38d)
(br 86
(k 9 16 0x3fa36c30b8110bb090d628b2d08353cc8ff6bb3f4787cb515a3c46360183e16815061f273907f4690052707ef2c476a391a4065a44987146d4494127c61fb500db34ba60ddbe2a83fa2b650c2222fb225c4ab5616280d118258ac205a197fc932fd8a2cb4e41381fd0066eedeee625075a404e1253a8a3eec06e6252d01ffef89d844fdc53154a630e994ac1874ccf9f51783fa129a60dca3ca4e2505114da23b21a4ba4beb1b968420d4996c256d23b51b1500fbe2704c1cef8444a36d317d826514590b76271ea39df13c78ffc450b00c8f735ac98423a9148c5207910ac1e1874c7f60185427d31c93fd8c450e9a61f228a215176103c2e251be371bf46d6213f896ce40645c1b28654587ce4030b8752387e8e4176a1189c520b8363d90bb651283c2e037300c731b89c0e1d6105c47265897ce6c76a0996c5ff5a9cda45f0b8e4d25b0e58a77cdac896d18018af7c6c4a0456127f8d85db43dc6e7c2fd03ec4a153dc2fd01d953)
(br 94
(k 9 18 0x830b83c83f2ca76170f3e9b23e0dc464b0f5f03eea450a2b14785c8c0e1e3a8740e03a1fdbb0fc56337c2ffc3fa5508df6c46fd2f85c22878fac31c93fd8c3e05e03fb9e4ca765f0fc896fa1fc7910764e3f40812cec3fb278f1faec0fb0f8364481f677b2c73901e361f46c4e4ff03b1f7dc6c721e518ed176401e3c3c121fc7077a29846c26254494488087c450788caa7d09d465100802659393fd8c6c488d807d86ca50b97cfa01c1abfb91dfbb139c8faa209e94273eb6c5f2263010e47cec1b30a3c6147dd8328385c34be457901c8a3e8e87e8c1f25c7bd18c4a4b0e4c61b0bc78df5e8bed3c1a42e0f46f2039559e1b0e68c4a261298c2e1c92d3c118768c4a171313e4b237d9123c8f510905fb12d4ed8edf9112c224534926949155012d0240e0049f9d95d002092aafef817ec02f2362527c3fb00e1e092f9843e20c8bce38022f8011b4fc8efe29da980f27fd1445270bfe4504936270f94504275b09609bb1391af882552db49d40f189842f17ec027d272d85e0913f4c24ff8c24ec78a7580211518fc4a0425111dd8d804257c0117003e4046c9d8cb40d83d7c2ea50f8fa4fda8cc269f7c715)
(k 9 18 0x5f48b4d6a8b012010788d7d1643489680583f7f2412038041e23048dc865acac50ecbec704e125a6302456115ab08dd068a02c022221838b8c6613287c223286e8a8b090ba48766307fe4f4d848093f11af43d221db1c7293b1e4d7a651f1749eb95d8ba0b14834460508ee49d7ac70260b5c9383f79e408f8d80384b49f56a269f56a1fb1763fe86d03265db29b64d088149c7d44328f80965108bd34468b0ad163fd8a25a9da452e0b0f93812070dd5846c58307d178fe25aa44fa0b172d4095d81c47b20ea134dd9228d9378ec71e4a0ac261e09c88a2751f23c0fb0167c55c7a7d3fe30c4944f20e328a28f0f9e42c450f935f4a4074787c0f8aa7d17edd879bd18ba23479363e3bc6d3fe33fc528dad48486da01518733480487cd376011b52efec8012d0dd89b86563a946c218dcd2360480765465aa2085b43e048842fd95643216d1b06d5d8488c6d46a2118263c94092785cfa0fe89a4302f4ad2650117c134d0be637312fa8df4d52e296ab900968ac09807d4c6d21f1b2715)))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000000010400008004000000000000000000000000001, 0x100000001455d5548000000000000000000000000000) :=
(br 102
closed1_0
(br 100
(br 82
(k 9 20 0x1f9c5298b615474227da31f9450e061f022537b2889febf05432df29c3b847f0201c3a511505e193b01915cb3fc9bd0e077acd03b0a1f87c6f3604a343346537121ca617a2cfa3ea2e1ca6060844107a30871329838440ef59ab3c70a21ff1ff57a0a8343a891f81a194482754a6e2b366d698a9b048c918835eca21544f93b098f07ec7b1f9658e3e0129b44e2ab4ec1f8385e4cbe311183fc538c5ec7e1378ae2c734964be3e09793c41f418241f2038be47dc5854aa0ff06c8b452ad2c6805610b8c446fa31564d271144541fb03f2f2269a4ca04d2c694a93458c4be3ca6cec7c11f63604a697d4a0f906cf3d629484464d2f9a41fe0f9a4ed54444682523361bc1a09c520c8dc636ad0618d07f513366f1c7360f8fca2bd83568db883cb88f30636ad3b04c121fc701a09c531d7c1b709dd2846170a8c426a7b6024fd7a0263d320fd965441115146343e07ec8fd0ffd6e89795b09aa2bd278471e0981d4c5306944ad38c685f635ab63c54151646d8e3886c120ff48ab76c118163417da65aacf5e92ca712b77dbf2506c2b4953ecff73b027c9fe4364ac517095a5664da0734cf3d9240a81872cc091f96679892da999e1f155b6c77b93e5664be215a4d1603a4c321b339d8053e92c845c07e516420e96d22120382497c443b3d3e2b673286c4ab369a347)
closed1_1)
(br 96
(br 162
closed1_2
(br 76
(k 8 16 0x7b57cafc0b9340200a19393e7398d13b2bf1d8193e57c8ec025a1ff27e544f8049c0be7c7e36065ca7cb44f80cc23ff4c9c654390080e06dc408490c02088020e1a10c8c6e0703ecf242823110d24808b811271ac1e023701fd1c8886879011db1cb40091ba97e41070308c30af98ce2c70c713d30d9d818fde803a7c0c6c07258f8041327c0c3c7302363178dc77a61e4306ead0f2181e022e005c46e1574dbde2ca3a83e550b82de51c1f0fc02f2060a214ea023d8730f3a808fc1412258248e16008147d241acfc46299f5e87e73429d4b6bd1f4153)
closed1_3))
(br 88
closed1_4
(br 108
(br 170
(k 9 20 0x6c9a4c82c074347138632b8890c4f1a219c80256d76b9038c40c1343058d84e0d4b8c4e403023f8c4428d818627f018892e540f0581e0b14ac813044fac72cb0c483c7d95030d20982417efb2069d4b2bfd5388b52a2701a380e3105807314997d0c0f2189dc47d21994d234879c812071c89cea065fb1641d8da38270906eec0c6204ebb037283c24b20580cfce63cbb0a4ea1d40c864c1942486758f3932cc40711870c4b65f16cbe05c9aff42383d2a06111f416621789616be361841e310b398d2502549e18748eb98701841070220b97239290c0f2688472e31a3a9f4421d8fa31968d05c990cbe4690ce409098186539008012d034022286e200ce2258d18803851c8437213119525cb62b836014b8182c24009a51617032183c08a8b208864165a0946827a5c248726650b4ca3290c174a3993ec0a87cb888681685308628d252b8572c88868b88d591d08713ecae17488da352e7f07088310add81bbb913a93e111022297329d644344e0201e5c0d8b4ed2e95408943c029e7d03bd)
closed1_5)
(br 76
(k 9 17 0x1492715e87c53923c62683f06430be2c08561f0af8de5ec134140ef2bd33c0296061a4e60643017038790c0c5b8a3981409a9c2e9a1fc51842e7304677fb4c3c861726e28189a69059ccb6040289c5b76e22a21861170221b3eb74c9385a5284a3cca171942e929917e8c230bf96d8a7f90877a710c37a1f271f8a9c807bc818550e811e47d860ab0c4e1fbb08c5fa2989f0f818aa0a171d5020eaffc963113b9857078e89e47149a3fe80acae4376117b13b884b33d3f2206628bf4864d2d1b17a4e4d39a301403015e61c7943b4d060652a7f92b1242c7915f617fc381809a678c08f8cb018ffe138110e3f0504db87f9cf5701c3ee16d82cae01159e40b92446f60101e46cb0bbcfb8d83e3740873c2438030cbca049a3e18e05bef5469cb0872ea385e4da3940879e2637287c190b9a49a00c561f11b0b85e7dc6c1778a1c068d00634997d46d0ec631a7c1f23b2d27c321f00c0a1f0e80e3d9bcac38070186422097b43b8473022d57a347)
(br 84
(br 152
(k 0 0 0x0)
(br 146
(k 8 16 0x6d5d029b21f01e988a03f6b9ab3c8281d6281306ba0e8c118aea2e0c1d03797501c095d0ec2e9f054f20d164ca79174e172108d07828243f063c819fd780d9580c747553a29cc0b15a9c0614e310f1d22a7cac394e259b46d028d80d4f5e922e4f20ffa28754db1a3426b874d1af2031d34d240369b3c140b9519456b12a8268d7f1094e4f5b9b5d410b1c240af737e51a1e03d3cca232f89527c183c2e560a554ca170583ed49524875cf849904fde1af4a83c0f46abc14177e363d82fc84c3c9bc28d1f7104c4fcb5b996751d4831f02fd0f03158e83842229be79e11765829965d1e5965dd35b9965d05990f2992e829141213148ff82752381)
(br 82
(k 9 19 0x3b2a88c234fc81fe1588c9f25ac3b140572626368f04a1d8a0b830240e0563642461105a1d8ac23bc84210389a14174e1584446089360a239935447120133f18c49eeac2085f20a0d18cd8de7bb98f4ae786362c98c40a3e43a3c1f8e85c16071e4ed2602a4c7669831b03f458144cea9e4af7b04fa32098b2460c9664c931f05b099e953c81a88510f8d29f902c390e0d83c16a2439373c0dc3b147c791e41d362886c78c8b545995630e060260f0681e1f3c3e0da9526f1378c8b111c3819f8220308d179e2e8fd38322b0891e510b6287d84e426a9514d21b5722ff1ca1c3c6924858f23f0321c720367d391e0592632030fd88702a4fac4f17cf3d881eb32b6c8c6cb4250f23f0075641538a40e424b26129e4fe41759d49532464ac8c129148c00c1c9714c40f2580ef23b62802f126b8f4c9fa54973c1458ad50ec5092e425248c86306268c44b4e56038100f26310fc146e0326337fbb16048c7d4c83147bcf6131c272310883e46821081c143a084747ff1582e5322820c5a282c1e6f2124e152c4b7781c769e12c84de0eb181cc47201c3a3108f2d453e9b05c501229c56427593084c5ec1d1f368e43ab69f4f289511f53609945e572092301d7b4dbc9492829790f8a2070c84ca67f2316e1f29099c83186ca52c4a073101c261d0503c96b975874de546f319968958a1fdce143aff4da2509a23248482e3108d346f4988c94ac2e8484c446e1d864262e8652a13911881bdc082687424d21b791e40cbd87f4363d83f91b6325638dbea038742abd87f5bc4a9b544f639872da3)
(br 156
(k 9 17 0x21c4aaf3c9c203578dc84250e838a74c934ac86753f84a174ac8625078103a732b4103c4aaf452317f202ebcf2421282c563a8748232a681e575e0e818830e0e158943246760392c4091df80cc4108a4460b1290c0696be09b141e229ccab209f9087521905742cd79be4a0320c28ba0762cbb567f31070fdbe8f0512b4e19028c20e3f03c7e05af2308d1a193797c20ba83948424f08db51e6e14a143a0183b843a876c42283fce6130f1b46c8c4109a0f228d91b14c40367e2696be224974617ed5e2136dc22fcbca546c213ae78280fb8d710f64ae109355538e864c6ba8b1b86e0a0741cda7086c52f63083d622283cff3e21d5358c27c9158a0282713eeb247023e1a504921f9e471190dced2a798fc3f60a518a43f14b8af91e3fa3c1cc41f8784d1a578ec1eba4d8a40e82461e4a47e230ff5e9b07fecf479f8280a23130067901fb1a0a1307f59f1746e2e80ff711b90858a09d6bd0e25478b50300cac320b213b08482752329c925782c0682255f09)
closed1_6))))
(br 80
closed1_7
(br 92
closed1_8
closed1_9)))))))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000004010000400008005000000000000000000000000001, 0x100000101455d5548000000000000000000000000000) :=
(br 168
(k 7 14 0x12bbb8d82990b82a9506cd8921d10d9fe2502c021d2fa5075f372afd3b362503412b185cd69527d898d83b8184a860690c5c9f61d5900d19858b877440556684a75085c022605c4d3c0be440163690045d0c3485c4e7432325324359099522e167a34472166907821171902d3a0f0c83e41e9ff62101130d20e608083564444b968bc7a59816b32d0e84c44259d09)
(br 162
(k 8 19 0x134390ba84ae0e325dd76a13d0b5162f3087a5381c7a369a0d8a45eca459c848a13a9e81c120740ff631785d5cc22601a0696c6c260222611944d15cbfe124f09d38730107f45e07f802b6eb72318032cd0b2984538046e7a3504b98bc32088bd0a16b285fd35b08b858a59b0d4c697328c273a52d848364d00ff8eb6f140d59010993cb601dd2397701336d12db6d2e211b00d883a03e41d01a532d38420d17f654440196f2da2db1b85903b445e92c608b280611170b0f05a592fe8721697f42403661e8ca3d697387a6926822b22e1e806d2261e9840e162e894d650a9c210081c2c26221e26c0c2ba68982c070f4f4301c171305cae323b857df286e5edb4196f9d00c4b96c0d661259a9)
(br 131
(k 9 18 0x1421eb4a0c1a3b8224a0d01aa79b2491d3fa50e4a6922694181b6f250227782a92496c45bb825110e96c6c6a095dcd61d479caa725043a8049a2207e426a96104d52736bd0cb8ca6909222b132e48b47337e8e76fa907fb64ef9044b2252509065ba71c9766f61329784f1b748e4920df6bb9123968470b79576368923f4948f925c1b0096f049392b90e403524e0d55c2fe83fb0647036576139e0c322f549dce8524897b9d1665308583b008723b692d03e434a2c6fd488982627290ecbc0c01b985aa129178581fd9d072c9274ed4d98425289f61b6d91cb52e6935aa45e4ea0db603e5a44fb03f22bf75c02a99702ff034ea3806853a868988225cb4956c834bb5cc90d20884d60473b1d4fcbc50620c0e844d341b4796d2ea76b8160330b6cca5e2b984ca27da5cf1474d490f)
(k 9 16 0x3968b607910949a1b068447a0f5ac661169130267a77a91a4664b8cd4e471d1288906a1a9c660d91d841ca1219ac2e21a9c66a108b49e866390cf04ee2841fa214f2d879e4a6d241c6b1091c50927246c132d8e644f404333ba946f1c904267a27a9030c8b2a93985c13068dc82330311d0c290685ce63919810948376c9265030925a3343110523724942335291f05c6060e30d53b6d12a60d2224b347e0741ac8925ec2161a4742e9101a5a9930b342c3b8996cb202198344a32088941ecc2f03f2103130c83d8dfeabf349098846e1626894d61326c753c07478011d13034250993c75b629c3525340b23c3a1a6903426a70581c840223e8ac8c35393466260b2480734443c6f1080c22109dc0d95faeed6b9068cc2709484de22239a52662c88d62e7a26042a734898d8bc64a71dd48d6210b87752198f9d))))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000004000000400008005000000000000000000000000001, 0x100100101455d5548000000000000000000000000000) :=
(br 168
(br 100
(k 6 15 0x13cea1d53834fe19834f42226178c87a2fc80c033b313e86d1300c2d97d3be8657ca312924ae0f4741a263509076066b04cd61fe90c1c6b09032936b0487fa22a721)
(br 133
(k 8 15 0x7a06430784e39078e81e170e89f3412538359a006ea1a25c349d9a021882c860f12b344c0713804970d4f590b4508350e8d17399a40c86005643c27108257e070e84e5d0590c1e09128983a2507c83fcbb2ec045fa6617540d95c011c96acb94b773922a5c9dc721389ca816192d8df64f004ee1d07fb24170183e41d1686607c83fa020300c029577130b44e132791aae0159b3)
(k 9 18 0x3324bcc860026606252486e01368845c2ccd25ccd2a01a4895f4320d9fd728d0cc040bcd25c363f07a9c744c168085a4a3fa482fa9078c449108fd4631030947e490b1704c75640d562d193368c44c02068b833168325925930cc4a0f109645c0d12ca807968b8940f2f490b0e88d2c84c66e3010fceaa73f84a0d0b05e923301930b326a90161a4919809094e973f892160129c6cec0b718942d1d43f337f13529c9363104c3f9718aca781838fa348bf2b10d22f2de3010bf25905cc362a754af8355f32a442f260b9cd1621004ae428d9ac9f0ff50a37d506fd57109843fcf72a16e72421459ac4c2c1bec265084da42c8df18082e43349221b46e48e519ac5f4d25e008fc4269132a409ba4ff95857c108985a109d41a0113178d81aef2606189d54ea903fca903a27d204df4131bf49fed925a548ff2773986c016689859d86121428c4c9cd138b93f04f350e64f412804b572294940b27a48197277248c65429494b486d52e8352a2e026373697528e80ff46b44c2172fc02d235437d92684d602009ff6731dbe8433ea3404c4a13e9b818642f8199486190fa023709f21921170c9ab6a808fc1a85189bfc730b8646a4280643aa7610835842cf4542502602064aaa51a010c54a011c90e5964bf8183d98a972a1494c91f4b697250573939884b524329a9e8720d008012d49b31509)))
(br 164
(k 8 15 0x178242f0aaa6fc52689655225b987285318445c02548486a5e5a148bc02660f6145e1307e4129784b358401478e4166a8e50a2d5fe499a4a5f8a82f135949b099680afc1a91c5cbe6e961c53452352c8025a34df88a18022917c01631d84891c7238890ae52fca92a8d648543323e42a2d122152d42dd80ee8c739004c65ab9072732d5c848722f2d805aa73154ad480d8542452048d57e145b08a3ce42f8ed628b09089692818c539468d18d0ac991c021642919250b91c02961ca6d1a2509f647a30082d9d83fa2f390c7c93961d490b1a2fd18041ccbf53d2011509031ccd21b4ec2619390e619018a808026d5911b304a2906b7572b3134791aa70a846cc92ae54612355f9d)
(br 152
(k 8 13 0xcc0235549f430d4a34310f171258dce1ad129e0107faa706eaa541c570082618e4862ee1892c48d27d2a4bc9a667a1785e6659128421cc9930a851f244ab20c55d04f40e163186601690b8328b0f4052a160682c32130ccb24d011c8792607c966cc47a64ea9519806cc65a7e3c320104e9c3c1484e54026b049c9594a8a5dc2c84448f3584447a646c4f479da381d08bba7c84665f9d)
(k 9 21 0x47841a1a341d19b083c4c16a521d1a1b470c838110beddc293aa78f62a0ecb80b2951a5c2ab3c95d8ee973f09029d58d0da3d2c5d9f874667a45934826923c3a7a1309fa0ccd62604e6ceea9830c875d4920e27a3c16133f2a4a4c447105f4d53eba85e6308a485499a8c4c9e5085e921611070e8314117936950323c44340303dbc19135703ce685188de19898bc0cfc0f45ec68b16a94ca0600e774a3589892654a96cbc2c0b04c6d5c5412f252b0a178124b0cc2a2c2c625211e298738849520e1d8267316a461c0c06c388d98833086b54072916ce67eb205a8c110d0662664a3d22132bac9f8113a868fd522a1a506260b29433904411039888659149c87e049c8c4231a0b40f1b468f56672151882496964e46222038a50dddb43044c9f528d194748e634da2b8d88f4616521d01603f5929b3b1a818169d1ccb63eacd3aa53296f2614a405e1f90f508182d0a7e491f4e6da1202f0309151f806d21d13cccf57c0ffcfc9231198342ee1424661318be87ed5038c41a1e234243d133eb55d404e7afc3d03812131d572fc66b123c3dec18be82624890ea3a098f0321231038ff756744b1ea3c357d4325ccf248ec8e978f2087349090ec646b131121))))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000010000400008005000100000000000000000000001, 0x140000101455d5548001000000000000000000000000) :=
(br 152
(k 6 12 0x15b75dc6a430ae27c501c92380106bb89c6ab70b09c435759c8a8c012684c3aa3479b40a022eeae8eb30f)
(br 158
(k 7 18 0x56011a8e4c2bd03d0493c261757f75fb74012fe311284f257aeeb913818173d0d44d0c6c095e81c9eb70b84c6a1a4f50e448520c6f4210b08592609eef8a36350086e3501848783513c4b2601031585d02cd46c2ff5b878e63c0b813c9012782c6c5b2e8c49e2506f924bbbd736ed18f0f05)
(br 91
(k 9 19 0x1580c631b8c5032f4cbb8d4821283aba411502e5301837148e20894d7261614c54ee319548e174312482169e19fa350d033f526ba35c96ab5c628ed76ec35966d8f1a2476d8844a1d074f11045ae5306cae5a04222ae47c511c221ae22aeda00b1561bb97f4b4ec1a18f152650986c2631101cf561a9c46443b85714bd740b17ec31b0444150b8f0afb03533501a166e121726d7b16a441ca16d99582911136c422e2b85da24d00d8c3998c6a2f03094907fb7747803b9bd0222d3b1bf5a22e350d0ee5329c2524115b86a3808a65c94c5e631d13506820d5ac9e03f4d6bd27ae75c1c2b1b46a3a29b45042b059045c2b3fbc424630b88908121a1a808992e2f0889e6b03a4160a98ab7b12a7cc83b5c3d855bd9fec9fe1d8f0d24c6a294de609eec7248e53c55b9725a0225c54210bf6dcae6e0a06a3cbf530dc0e17f402220eb0c7fb052db3)
(k 9 20 0xc6b10f59445a69cd84309e9ccac3b0bf955538884f6d1aa2c252990f5c1705cac841c97688d64a5200d422b14889382e6905057038a4aa27e958b8d4861a21835752f6840c0155422564d3187a2388c588e6eae4590c2237c92637c90cf7550e7efc6f6398b127ab9d542aa305dc5c37e8d58c0c06307e9bf5423b3d03bbec80a4f8a2845ff1ee281477ba24d54318d64c0a060198c87c6088156e4e018446a014a677df57318220527c504fd5502eee1886112398c474d18dbaa5690296808c63188ac54a6d9ccc64734b08f161044e68edd3158cac246c174595477049ba0c1aa2d54731390c1aaa85c0411459ccab0a92038350147c288b6eaaa957e3673370344a490ec5c013d17802120b9bf594b43d4b86a2e093181a370ac24c6356501a350983a11240a44892973f8b868924586814848b048ec9c17f41c4e2389c34e5842c0b8d2360fe8180e865e8033d5b0344c041d5ddc6610307520af45d617703071aa98db0e9e8033d13af40403534f0063c3b834227617ed994011ac19a4b1371741c241ab2954868303984588b888583d00bb8e6ae27b391))))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000010000400808005000000000000000000000000001, 0x150000101455d5548001110000000000000000000000) :=
(br 91
(k 8 18 0x34eb8759582f5c7e6b6d023266a04e4d2e2f21285940df72293215a5561586d3b7ba1d702baeea60d39ae010ab5822f11783503158a908e80b6f098c115350d143ae3f369ac178441b4edee875c02a701cbff78909ac7450b79ae8f3f9a86a68b612ac42c0635f2c0b6df50da350e9cb6cbc111a9b4d69d4d4901ad74e8e96c22159ac4a128a6920ecc85a254dd76d0eab73d8694225d71acda0b2da99a8ea6f0e9621c855bc23a996c4a76da02d7fea53521094d67f3f410e5974cd080fcb2d4f42498f35884c10ad26db116bbf8fe1a190a53bfc0de2319583822035383704322a17fe3a0e96e853a6d2f01b7b3b8554c5ac13ace7690e888536d6b054bc2f01ada085e209296cfd741507626c1c7ac40d3a2b9340fd4937)
(k 9 17 0x44a16305d1d1ffd3516db610b42d7330d28c1cb0273b1aa6d0984354ba8c45b62b934de440c2746cae1339a08162bb99492231942616f18cc2a327034d470c637ea4ca12bfcc29d914d1484c6101802994e984614cd3894318340ea7a13585088b1bfaea686f9130916ae8218cce9d4d29472b017e40e9ae709dd8dd1b271dc5bbe069d09cee0b46c6a126de7b1b1ad08de27a7030a626290a53aee03fc0629012b470ab489d2ba382b474d168d42a0b24c50c9bf91cc23d4881863508888e569d05948a1488197b28470ee28766d7b1a9ce7f26802ce01ff3b34efc89424e062ba849133b0cc7120c8056cac17a089402170639a3d16418941150c5898766f2f1b8c6a11842d9b69329cc5e2a126322a2f488d46120b9a0c8e650b08e115088e2451c6f90c89526ae6713b689958573299cac6f3282dbe06272939))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000010000400008005000040000000000000000000001, 0x15000010145dd5548001110000000000000000000000) :=
(br 152
(k 6 13 0x22c8e272b21a44522f05f90390d542b91318369161007fcd7922a83fa8eee36336881feae261083413149ac22332b178c8191a98e3c0e03844045e0ea540747131549e13330f)
(br 91
(k 7 15 0x8341d630161a37050444a00b7d2625073189e3b3201895329b294c13075c420a108896cb467f874cada0226d0703a63550ce0809571e10aad829eba34a4cca7399474d4a75883a0307369b8a81a370d47fb07fb0d1136c78ab074f13c163502c1cfd040b128643a60b5c294ec6f36971f96e3c650b052f07fe2111dd60e244741a053501a066d168746d473b13)
(k 9 21 0x5614c2223d5082a21208f4dc6ba48346e853581a8221a45062b21266241c068b84a0e5e1a82f2e029780a199cddd04fc6b86884c62855415b11599c1ca4058bb040b492d8432b9098c3a0d113680281c37d90a8427b74d9a8adfc67e8ac0fd10a489710e4a6c07492d0f50ab7323f81c7f2d8f7047332cb81605d72f0d2860b154ae2182ccebb3496e48ac1e9cd42178b59c1fa0b075b3825dac4226b9741fb36062a214ce0b1529010747a0701d0415b495506fe2b9a4632a95c44840f47751a387a47c515c95bcac3395b4b683d0f436d28320e2c0cda588444e2389db4acec0a0ae56e7689a41636e115c1fe2d91c5f913b3813909a4041ffb44662729110d66ff24407e859d9e86f93182c3595904166323908d6520e2e0c6830b0e84462aa2a8759cd44c0300c1c560560fd11290063a07139080536959f81135019b522a110c0b828061107eb05dc4c03fe3d7703368a80fd2901d36430acc867d9e81466b715c911d0862d5421290a958084a371489c071989c6e3d07e80e05198dc4e421999cc6353f0b4f1840b8e82c920fd184021d0d0850b32404c2060ae89cc8402c3a672b8045d0606731a82826008571721899040ce60997977227a5085407e8ae11508f45c1d6d1338c4e52571e0225b012b01c4a114901422009590a0c122ae8e6b04a8e33072d8b60a4585c44ac4c158586d00998c692271244e138682c5b2117348894801068b8920a3d0ffedb1b8842c29008ccac54052f19)))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000010000400008005000000000000000000000000001, 0x15000050145fd5548041150000000000000000000000) :=
(br 152
(k 7 15 0x637488aa90d2a3304ce489f205554791e10d8542261484c2c0701c764d13426afdd90f771b06b1327bb9981fd42050e8d8883d54520701c2b06c3c4c53b2028e038452202834074146d06332b0171d20958d4662226033770466cfe26292b190bc190e8fc4c920e954c60d2e8881c2382a78422f0849a8e023509eee661eae01fd75898498cc7fbf71789abbba3c6a1b9d)
(br 166
(k 9 18 0x12191d069d058822f05876e61e0d69a620b4e8bc8e3220c4ca6448c80fd0b156026086803ae3d85e1305dd9090fb0d934fc3cd42ec0416abc11566e9e13dee54358903512bb1b88ebbb912eb86e530bc3627a746e320185b782a1d00dd894872c0f0c912770d0bc7425536ae614e8d52636dd179f9821fcd85404c10984d154344210837dc5eae01d280635650f06a651787858d60b158c80a9dc365a1e431ba760601fbb381ac3762e0262e360191c2c1ec2d93538d89ce82ec24e02a022f0315a7460904343f2f0f01e5e32ba508ac0ec58062b1722c561d4d5b864508e8641fa1421e4d648eb78084960ae8172ec2aa73b0f00a681d1d8789d042b0c8762c342782b35a5c4c9d925d3f96c04c16b819490aa689c358c00c59745501a84ae430e924d42e868656dc291c56166704fb272b8d44c5c06336f6271306a684957428c948612bc58020093aec5c05c744c026a0095dcc172b10ab63225d4e3a2d8683a826d0f2111)
(br 164
(k 8 15 0x304a7198a73397ecd65c424d949821965aa14c8ac6dfc1360934212eb04c15084c3a0fe485545637920214834030f6520d1bc912859de3382c208a65c166a5fb5c8d619c5cb626020044c17820d65c266750bfdb9421d5424d551580a7407e85832d09d404520b4ea3f426c866a022905db8f64a9e02602aa9d1a9241a06dec2101068b8941a8da684266321fc067524aa8ac55249fd9c418bcd4018089334aa8ac9d611b0d2360023a119b17e6dc2fce48cd9c5c4c3b03b1799418ccd4e6370b016135515a74663204a363a0bb9c22088aedc04370b0233632334f05)
(br 200
(k 9 16 0x2a10d3a14838a3d8d482a70c572d626108542630575e62e9acdc7f3f0f03fc042bd38ba492085684617387b38ee41134aa9ff1a804263b805ae44285fc1aba0d40ffbcc2a9abaa6134303c02151ae613689b583ff298ceda01211042a8da259c2a01faee03f43b3241074543c7f6087fa6d5080ae959960ac6a2f0f00665429205c3cd65306a25046b4592858160090c9a9905b38e71b339cc9a004d43a07f9bf55549965254560862b17551ad34432d0d4588ffc7e1d0305cad9c055c0d2c43b820345dceba39a5dacab3d8bdee25208e6370bce74e4ba5406fe42a65585e5b4135b5c4a004d40782160fc021fc9a8341d8bb38bf2261e0783426059f86287905120e0b09b395d841402a9a00c1fa690f35ae8741d075a704041301315bfbba652e428e80894b642105ddae12eee42024d0d36c5b2b0e92e07ea144206817040d53a6c743d22ae221322ece6d959340012103bf8c454263f0f448ac2102e010f1517ae996b9d70510ad6d72b8d40d211119)
(br 133
(k 9 17 0x1ac4119fb2ec11a85484742101a2e05c84ba4dabe40c6a367797429214262aee2bcc8d41d0ee061d1ec1a8e2b1a8def87fc2a9fcb62b5089a152db3ae92e1360887326ade14382751d2d8cdb4332d8364404169862c02cc8520d3790c06ca6319a44d432b74c3be035942146d2442133ff9a8b82e6d2b0b02a9720eb82a351985cda021d35c4c1501cfe912d85ddfa159a6843aba058953a0d45416de6d0a7971a8e89908792e27d862ba17454979b6a8082a4a0c48207405745d05a4cd8021d9712b6ae46bbd80e3047542075501004a4290b07e80a5b66c2a1583f40405ca47fac13a8c40e0f1d35d244ac60a5dc6607cb81cfe01854de3501214f08416028085b55035ae010056cda5a2a130c4666d0c62177198d5256e521096c62d709ed7225ed24b60d1b484a42db683fe2a1317026d20d2483c6a574d19)
(br 139
(k 8 15 0x9e822f058412782c33bf967993c4f0320b6f17d59a80f0587fb562f17010df600f98b682190586823cdadc049e1d06a541d2388e1d068bdceb832f71fc1d1517905ec535ca0d56410ca79820b8ac0fd0c9a45404608a9dc35748302a1902a4ff19eaaba944fdee8b89e535d32e5419058343a038260d05e582a026a0549e4107068bd75bc84730aadece1991d2a3b81a0ce6164dce802692b8bc9a3203e42f0b52a013fdef8427f042f601151783f407178d6a60cbd4429e9a1e6e269541ff0ac670d131cc6a990b1549a1319890de174852f326ba6bf9ae00904ee2087fd362e2606e77072e8784c4e80c6b365c99c022bf5dc3fe2e0ac9a131bb78ca781bd8b74d4062506e06671705c6a67830b3f)
(k 9 18 0xd436836eb69bc570d8d40c3ffa1877368da471a906ce660190625d43a4e8251b350185dac610b99c368e83a8f3a4226034d4d23303a1ff378761537a6d9ca50afee0b8afeeee1ff0d5bc6c0c040d42f3a1f819c6db01b043a8e260dd344d348dc373489ade9fd0d69e743a07f466f5035310c8e066d2ea370ea998c88da331a80e905b6ac66d600cdeee153f908fe13068d66d17055c10bfdbc5e2e9244909e185ddca51625d60b7e28a818089d931d80c30d5cce199aca982250ec371ab785f7c0c01b783ff3b8a5899c8e01f71b413a3a016f0324e28215d39c89069d4c3c4d8a90c8e4a8c2171726b1d30ceac469432e5ae95009041ff367f130a79b1d06d4c2a6f053576f4d81801c510a1b387e0fcde5a537b4191c370b818aebf2642a1ff378d6da4a05532bf79bdaac99215d054213491e75240b8d5ec4a473f94c06821e5c95fa3520835cda649a4a410f0089fd53003be3b229e41854d22a8d4cc4fe8686a0da7264a62917a48c83316c588b55374898c19ef8b94e2f6111c210d48a0c2d41a089955333537cde1d83663338b834d43c17238bc4a321630a2c061d8b849358755c8e02318136d0a80d16022b8ba6d474180d4c13018fcf34c9a4c6131743a33016d1767057338ecc69a0cd353a8ea622c4c040635a746b2fca84c32ea08bc88420051c214e8ba2c4c2a6eaa83fc2ba744930937ade223a74ecc78a378c7ee07ca74aa251e78ada369c6c136b1a4405740d1747fb315b54c7e1acc6da022e1e1accfb1324a2cba005ac0689954846b198a8b8c8172903d1699410b2b)))))))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000100400008005000000000000000000000000001, 0x140100101455d5548000000000000000000000000000) :=
(br 96
(k 8 17 0x19a844c828d586a11705c33131797c620bc147bb2c2b31ac333d1dd122e3502ee35541a945e5f1ca84390ccf4e7178bb0caa180cd055486104d2b35561285645c4407caccc319b88e2a52f325643c271997e740aa86c28d31928453e3504477718d416553a789997c029a2695441b75e2aa4d3482866b326808a1555983d3a4d5f1c92c1888a74be52044e5c65f02a7c6a015965)
(br 100
(k 7 15 0x8f0885707bba3cec8f098d4962b8646a8f738f4ec228e1da344490daa5327fc6c666b771ac82d50df2d5469fec6617dcc89e894683b135b83d1a8f1e2a8cc9c147700a262f6cb74da6c8145702bbb4634cc12898a4aa6abe17833777f17aee35ab2584433051dc350da389e3c430becae335e89c6b320d4f447119f21)
(br 133
(k 9 19 0xebb044c5212e6b8b0380bf8c4926ab64862b18486c706a5921aa91c6c4da4154ae726118872311b1305b187993e5b2aa2915c352b9855468a2d548eb32b984d20ff1321916612f4b2351715c6656630b21068335532b0d66572c9cc560ace4415382856b318984055717104726345ed8a42b2b98cc269211318c6925c982719cb9ada2690f462319be5b619b4aa8161329170d13318aa814b23d6537536c93270d34d947018d029c90b964ae361384fd1c8acae938b78812e4ab8e45e3432ba95c341b03e42655148588b2585e349a130eb084e2aafd66128047aae26269b6aa2b002d12cb292dd4af1a00859164d61630976e77128521325a7c03aa237cdd44b35b090c786d8bbc472565932862136d949ce5511d8602596906875011882d8c2a9cc87328f0742e31208951ed62089c66524322608057a5392a25212f58cfe2609b2402b201d1cb249328367c18887cc17edaed22113411548203e54e2b188e486a10d0971736a7d2a96420e474212532b1c780682c7805343c18cca8c06cd62e56db23825258155c84571eb19a44c494d05f2f3348840990924eabd99518783cc02428fb996d85866492919)
(br 91
(k 8 18 0x5c4265269243a0bf24b1b85d0c720b00838428d388136582d04a65394d3c0bdf75c724f20b95240b068e43a0e8ac4c688e73d045e06664969a4228d324d17b9f3cd654774d8262b8e49eee1d2c928d429c84d6ee35a98d654fc3b8ff239529ac37b23b80fb1c8bc398d0e967649451e497ec70d9a8e4ee07dcac799e47c8a68f10d592c0b1ff871a30dafcd69a179c4d287659f0523c05e9518e46b51a5ddecc01208bc3255daed1490984a4f09b5acc1417c8fc3a96034264f0500a69987a8e4e2aa1b9539cb22ca0a8c69331cec83a191645d8a78fbab81934aa9c43659bf1ac53412c99262331c992020e6aa5acc2f8283f92581c6c43689c835d587414320701c3a19bf4883236ae27ca60a0253904cf948804cc4c258ae0749050148466014d47)
(br 139
(k 8 18 0x744c0b52836d1dd02dc51aaabf0be730b158571aca1a9ad060108e2e24c8eaa1324ccb1e0135398940bf59e8e1b590b35c1abf0e8f41d012b087328915856d15990ddca39f00c6ab9ae0e95acc2484c9eee01e649e4b0995ace340bc26efa2730b33042d10df28fb1b8bc37cc1aaacc27e55c666904e3f10bbe6546aa564d191a45617239ac3a0be3c173482e3a56361ac5c994fa1d64e616358cc59208f4aa73313e82c779f524424115d282e478f8d0ffe4b047b76ac420d471981d54ace64d1911caa2fb36107414cdfa07f838e61b1a1975)
(k 9 17 0x2656195991eb322c82162096644322f3d25807770992c3d9f0d50c16218d4130ea58ae491b87486353d27dca77b347c50868e255982c27cacc260b910347a4d128c9d82ccecd3422e1d2683b2a9a49b427a345a4c33649a6eb44f5543d68b2c68c332c6955c403a7d7b1a911a80fd17a7c6fd0b1ab1a56ae24d22711314d99981993e6f41997b1a596a93e5b2565ea3c4e1792038a1074792f6450898a6cc0ca48f43aae04dbad28d3306d1a332b83335bfa3f64072495c5366168e020b9646a39b28aa1862d64260da07e8ff04d45c630b8346e37e8c9e9a2650aa01355e9a423acb458434994927d8d4882cccf50d7c6100664ea11c0564774f8044c552c8e9266604c5c8d7f4d20847551592a398ac268eae5eb052a39bfb08fa660d73c668216298041a93894037a4d1a49a6615936450c1becd630898b89a3300a1a59081b0c95c66262c8368d2395c4c468cd1c642fcb1caa8d913d0aa9157315a27f1e8968ec271598383a3d13926265912764042fca6c82068e9cc2b9844ce6971e398c40e5223b9c2e35159a21598cd28e0107234c6691a804874d95cccf493008c6333d914339))))))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000000400008005001000000000000000000000001, 0x140101101455d5548000000000000000000000000000) :=
(br 184
(k 8 15 0x2f0590c1a8bef4731690ce912998d4fc41019baf82fb01806a6ce3904b06370dd160601886349e89143198f40642315367070e40b3eacc865349106b1bd1fc72191689484cc0718b5c422601e729f29818dc0e824d0cca631294b006ce25142ce4d18868a4444f05b2d761e90c831cae82a3321b88d4fc6b11f26b19c2854830f0175d79999cc1eab0703dba07da7c218a8d41e3fb339fa983414330f50c061b986353dbd1c84403f4d60a14e7852224f8440c08d8b750cb93e93c27ca14bca7e33a7c6a693d08de968f6330d4cebf29a18a56611990bc0b0d7627e0d43598a129111527)
(br 166
(k 7 12 0xca7a72312242f0cafc352c9c828f4fc00c6f92fe0fc0c033142995040b07928f32486888ce9d30802352f0d5047e133dbd01e0a3d1a85fa07a74064bd55e86a673f14a9802c9007544a5b96c732996f54391a929d414d530a8400ea99d0cf53a06852a172db81576251127)
(br 164
(k 9 20 0x123d096092d5f0242a290b84c7ace048f5841904984842d339345f269b97e6717dba1a7a861c4f6211b2f85674374e886ce395502a6e174ed987a610727a1514a18f6159d0723d2d0992c2e9db33b05a67173599426e70ce2e50ac8ec3d99d89e80801c929894e9508054e6115178caba009ed6e5daf67c309c804c6bf174528b337f1294c29a527c61bd128da581855328d74a5a0681be6e51b86e0172b3ca6990ff8fccc1b836e45e350dc5e352ddb05c83b1324a6cab61e8befc2697ced863916d33c2616707febf42984e20645f322d99d722e710ff8cc6ed520c5dcb8df6717f16eac342ce71ee14c2bf0b4c2e65b3a86ed533030dd760b4fd99ab3a2e9bce2735f8ba5b3996a746a4a0a05466d22f5765a5deaaa8f6a15d81835694580e9c3d2845c676609484ca85008029a121e95434150559c174fa14820d212911)
(k 9 18 0x5dae4208593c41048feddc2790d8409b082f16a1c6cde73770305ce6051eaa83ce46a02c5e133911392b93dbb826890f53c422084d33927e5296cbe52661d9c46a16d2e389a4ba355f3f051ac0aa52d97c120ff4d6bb2f815dc8406b5c2cfa09148220d7763f1bc19700fb932eb97405bb0b4860f3f354a664e454131881a331718c62429ac249fedddc6024b81f2314f0318cb9208b46c4106d2a9ca573a482e717f0b05a2e248fe1a53b25040cec199241719a081b3818ccfca72313f0080e1f8dc026602c0c86925e328264b9fcfd3e3303411941732a1805647d0bcb2310b01d2a58109246e16aa2f284ce314310d660681a242f85c0cb26e2c50c820b4937f80b5f338340e02c840e8fb32b0865012f99da43701c6e41031a9d9e88b32968b22f079957cce21091dc372581ccc2a0919c2e4b0497cfcc9899d2149e330925a67108485d07e41342310d01aaa284341eb2150111bd03c16094e8a443038fec6a00664b2357b1723f0fec42b983c044397f51f2c377030760605c94061e41d50210f2d82905be0fc420a2925048e6038bc02370508402123996d72f6062a00baa36b73540e7c33bba7c1347cde8be3100837d5338b35eb5f5405dcf66a9dd1b3e00a42d7133c7720e2a893353))))

private theorem closed2_8 : ClosedState 0 238 (0x200000000000000001000000400008005000000000000000000000000001, 0x140101101455d5548001000000000000000000000000) :=
(br 150
(k 8 17 0x334aaee0c1225931b92c4b2095594688ecce084cc82fe530717082fe151054c621054c4a968f1679e97272d818822f99c248504c3a916d208380fca154fce85d33258240d128da0e4b391884a2984c4a0e42561fc4291066fe25391892e9e676894c1d0c4f05807c8e5a30a5518874d23463d4e1918dd8684a2d964e4ce1225db4b667d8340d852711026cecb4a8946a270244efe539fd0a0319cd41f64aa5c07ca095c98d0d9f0256c275389)
(br 100
(k 8 16 0x298d57cce2f99c6207e51e31613484c340c8d4ae155514c325e0545e6ff7d1f504dc1994e3f776d469fd960741f94c8c5b4336581a983f0ff6acd602b362513ec1f2d10f29a79262bafd9c372784cb4641c270f4322d17af84833071b8bc3219833178b504270ace0c85c6ebe1986ea68f314b0328936a789c26091100d1bc39664adf85025bf126d074124999c1a09132717c626700e1304b772cd4b4ec53026c33234855ac430d14cfff370ba3d068985e7f0cc0d4c9921a78389f134b2143a27068882f5f0904ecb131f41ea72f38cce019a968262d0a9b5dc0d9f3b21)
(br 166
(k 8 16 0xfe17e84193008028516e48683b17964e49472929b4ac15098643cc542d2213031cc2ace098543f1567df32d8a9540c2b89954ac0464808acceda06efea76bc59923706864562a33aa98801851888275ab2f3d0567e37017d818164a2ca483cfc6fca1bc2809396d00c79924b2067e136b9880b9db9cbc041790492a71b03e4cf64b5cc4e7a5298ea584a07c84c2f1f8ad420be14ea67488ac7d158fc5e2e6ff34584f50c1d00e342fb048954e494480ac29a27342310d11)
(br 133
(k 8 21 0x851174e3346838c41fcb63d6748998c42845d9c3a0f328135083fecc54198759cddb3074f5549149a9456b33283d6416e5ccc621fc966631131424ec9151d32e31017dbb998989c271e974541f200da52e07598d0032b1d219ba0300ceda4330a87965bc046b80334eb875ac1f94b81cba7502a5a3f9acf4c4040fc9fd6c92c60b86b31139d43a0be4cc04273a8ac967f062a76b25a5c744c010e9244a1e42309a40e964d247d855d4663d13d0904340d1089c21074b26d1b0f1e8622602b778375c0e2a5da1055ac960203802420d974f01692a71987a3301068c872a73a8e6210c832d67f4900856390d0902aa13f9d41d0ac37db4aa99809421925ccd2a1a0e807310a8cc5c1a4224884020d09d1)
(br 102
(k 7 13 0x4662109fb637002922fd03f491baa854266625c847f2a2e0c6a52d0cb6d0620b286848851b8b8640de164c62cf902f2667613d33c010984f95f0544e8d508cc5519a157e26d23eb08fa4910859ea18aa0a8dfe0205834026204d84843d1c82c391709710b38985c172a0e092b)
(br 115
(k 8 16 0x1702633319bfcf437f8264a4b4185c1c05e025337f9e894fc0b84c9c920bcfa6ff3d29c5d1a998f42e0e35d741997c5d065e0f0d42e0e04c5e6ff3d3f0305f213fc26332aee83d339a85c1da4199a4f403132b04e2e654b849ab17cdfe04d75a4f429988624a0e35c5c62429ac01309a4ee355f1dca6627a00838e4058d929fac87f2c8b83c35cd60239550b839b95637f9a47d630dfe2f098e98ddd31c982e4fd384928d06a02d2be178acd21367164d2c23a8360f4999f3c2e558987f2f0b01f96910a0d429e0e1a1580d4206aec5c1561462030d1590aab178b8d6ba6ff0855096cd7ba6301691a41ac202f6c6e019586a3746b48d6068590a021e0342c5c4ab48422e974f0715)
(br 103
(k 8 18 0x116990c8320f95d9fb5c330a82c1cb3090741a65094458983f2061707390692b8cdacf40e751f8333d04bf8ea1a01d4c7f560b8d223775162e9f3337c332b81c5ce2508dfe2f93d550f4126e8c60f2b8f41c0c093a80c9c07b3591923bd0b54f41a13cfa7a4e75150129c267514c7e75ab164590b9fcc80b0ccca48723b128a6ba4fd8d62e0e0989c0e150e4942419caa1ac299198065d0704bf908161d00834660080d66255915cb21906aa904753f9ac662544ad675131654c1cc41ca721a4cc040e2e251319202124049c8225590167d29a0924ca62094b)
(br 94
(br 156
(k 8 15 0x1752a330725a244e21d3e33071b89d9c0ff3e691331d5423f492e564dd0e8cde63f124665e3a925653e9613e4aa154162e2669179e808aa074044c820d8dd5cc2330271f9be4053e334b5f10ece952b87a570780eea2a95c1f7602098bc02553a94e7507771ac9666420fd2c19a58f4bc2f9eb7426aa1eac8ce8262007d586e91d830e3476ee021d0392d6400e7ba56e9f27b3)
(k 9 21 0xc426124ee2d8c456acfa0fc87d2f4584dfc49179f67cab2de08623305463568b07e5ac040133b8b9cc2cec66690102d163b3486908260983684827530ae826508d31a24cd80ae43bae008b10ea2c04621bf59c010545cfabe6ff02c365095c545e413b055a4dc35989fd4e1d50aff96198543a0d0752e4934b587f13ec0ff2e9be4b24948d0916c11aa856221dba2d60aa91a33b1df7539cd2c137cec311e6eefe390b46c2a59870f010370150998343b1b908f31be4b257011fd2e42a1490846b4e160e2e8f32e80a4a9c3717f28b2c80a34008da946e0b3fd9894e1318eb8b21353909aefa961fc3ff93fa1631070c54e03899f52e24a50d9fdb620b3892359fc926e42d58090a261b8d4843185816e3588942716a5390dfe13348d24217a84261505f26950b58080262319644682cdfeae02cdfe694884d825a1bd88957c2f8161337e9bfc5e696702c822f099980d098b9545e7ffbe813108c45cba0ac5b09e89fd1242ca1538d4023a41f266253f8981682104664f95cc6802bb44b946ab7591254efa967e059a43a6a98c6a91284d67d17d80a240b9a5acfc411047a8f94182c01208f426d60ab5c4fba1070fc0ea70413fcf4f9d4fa01248da595621004fa3f4b974f0fd4e394fc4c853a84c053e05860d080a141626413300083e4cc4d3c011a90426fa02cea02b204c0466598d27))
(k 8 16 0x29f7c4e37e985ce2f0050a2bfe9473a1125fc6107b9d9434191f4fc64955241a65ab22e842615c92378b1547d2d590fc6f94c9246e1b8a83464dfe168050e338b50e6a2b904b3597317c852ba66cc64eceb388ec0d1ffe2c62c27a2ca58b2b30792c30a5c247abe25d166509391641d366be5715ce454392cafc969212763125037e9683cca360cc05fc015319c26421fd24825312ac8646480a8532370490bf6ad1a330124c021a6737f85f3295cdd2d350b464ec1924cbeaa673f309e8b94a591d92d2e0094e33836d8842c9c92c9896010694cc64699c3715068c86e0d3fc586b492094c1ab2054cc130d211707)))))))))

private theorem closed2_9 : ClosedState 0 238 (0x200000000000010000000000400008005000000000000000000000000001, 0x150101101455d5548001000000000000000000000000) :=
(br 164
(k 8 15 0x1ba2d7786d968f23ccebf3f04b672d0dc7a4b13f6cf4ce587ea7361ec7a4b2d8f3523c152aac41496459c49672e64c8542fc85536850dd247d99418292c640b8c8bce69f1042ecabf5994872351351a67bf0d70c8d338f497ba0059b5192f8dea6a1a935464b7d0996867358f432656e1525825b889bd4aa7205d84660b86813172e8e83a0db0f74998371598294e13309243cc56653e39199f83461198741a0a42561f4e54f9fed9c858f05c6e0b4fd98ce1b169f427ba19acc1fb0db9081815850545ab71ec3fd9b12e4b24cd9b44396338e634a40a02b5c972380e8c364c8869c150960659b4c2884a44c2909acc2953815479e9f8f0725ba14428e4d291911)
(k 9 19 0x2490457235562a314f0c4220881c543415069089e41108c496520560a07d70a484821e92582d72f8c40a160842e3505828f456320853626967e0c40561472c622210d214a13d9dc5c099c9ed121d07ae8a1393b8c62c6a7f1e5594e0f4b0aa6718cc9842a56688bc07e95828960f4907b057f01504338150d3cf32583fd670309f42219768c33b30cc8627883464b67853feb87a410e80b4133876142093d545e0b566b80603f6653e240f0ccaeb3031042c2b096da871733c8f90db88e247d1671ec975bb3e65562f03d34820a094e22e4c9fd6eba199ccfe32ee04c05df5d03c661d49b886671599fcce2e2a094ce03f4143c829102eaa07c8645e1603e4c0cd4840151ffa2496baf6d507ffaefe05ebafe159f2af0444cc8bb56539fdae894317815176582a6a064209a861d994f31072ad1e0300b62570f0160a0f3987406029081c217f1e8ccbc9117847cc699c0c078cd0dc5343f908165521b3816965f0842f0f0582cb83d508746606050cd426d431fd6607ea6c1d174141c3c54dc033485426190175701bda1c4a4223bd40c80f8e1d9c1092af8560ab58bcc589310853721369040b43b386d1ff8dd0a620e399a2252ba182a772b18aba085b935bf874548f0e1e0a2b80d2cd11ff48e252b95fadd01a643380c0e1633c38324a2a6a18817189582c2b19239e9a296448648e73082e6472b02f1284c6c0f957338077341a691c3c1415239ab880a5f36805078a91dea3501c38824909b151ff8bc15c67cfc03508ac350c854949205a090a4999c82ae43210f6250bd042d662b95862f59f4b2953))

private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000000000400008005000010000000000000000000001, 0x100150101101455d5548001000000000000000000000000) :=
(br 156
(k 8 16 0x4f81da1109583a5f9429325b9d075d275398bc15a153a7a2a57ccd8692a808c4ae9b258da3592cdcaf3a660ac5419398ad3a124b19929ae014f8da014f8f513361b4c6744a0b070ac196a8941c16199b8190992cccb2152b82c0414571383229449ce6c4a0b89f2d12a83a526a8620980b6ab95a751c17c942466098bc1c6e0e8bc040b83874210497c0a4a2a029943ac33bac878d1059cc5e056025f3d15a102986ec6a838244e1b8240a1dcf89f0dd20bf207c54f8054293cd894cd761d9545e7b2c9422a824131782c3965dc0449c38adea5f45964084249d76f53b338b25b13fcdbf5011503)
(k 9 22 0xe49f1cc238e4f010646609058148cc84bfd2f58d0df61426fbd70060b049cc45430afe0fc809850322e1d1115cc9de732d83f2da06456221d4f01064160752f32035b80a7ce416808dc1454025a4453a0184471199b5a22b1b4617fd5869fc913cbe0b9a456d167028193481444067522c322b01898bc046e1fc5ea1048440404e093ce4344b8ba8b559c466262f0112e2f0125c6d380b1780c96090149012ce3397fad12f864cca407f4440768d2fd8095837d808ada5a34206f96968809690a665f0f5c267154192d110e8ac667219816d60a0be19338d02ce847db94ef359773c041a04d9ca47333975162d0902818acd8030880b25462f80b8a954da56098492c691104c2b6d6880cf78285125745e03420299c72c2468044930b596e7c07f98e394f81a443b0ec44658616c1fe1948f4b44b6ec850286b0e9cc5fd247678262f2cdb80826c10eedc0d2a92c4b2917cd8b64917dd9ca8e3c7700e8bee6cda3d05ce20f9e92b80f2c80c257c2b35908145404c1c712c9161738c6abc48116d15a315daa519dc5267860c8425f7ac68149c02a1605193b4183c1bee6d130e07412710ba12da2a3311ce252ee72034422fb043263102a270c1d6aab85d42c49130e72278f25))

private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000100000400008005000000000000000000000000001, 0x100150101101455d5548001010000000000000000000000) :=
(br 200
(k 9 19 0x6a39a659cb255154ce02c7a092e412a908e620b395704052582a9b31a2cda0209092130532ae412251ffa3dac1ecd5a27a092cd086ea1258e2a307e9323ff99542412cb986a3d398172d672af781f894155426096b8502a25550dc0a6a168c8055541e8df81506555cc3925a7c2a0a84b5873459c5640519bf612fc05b2536025a1e85c4b420084b1e50a9e7867099a964d29150ad8673502c5b213e9ef7802bf0041b92c5fb352c85a445f132d30b5a1812048682ff12574721503f204b18e477825092d4ed602cb049174b04c78260982a34120d2504c5a2f06d422d85518136b05fea30db38743580a9416bf398d4ce5a0a3d84984308d415422a4283496099f04c552d068bcc20d82d1a61730e90a614fa586e730921dd03039130686424393d02853058be4dae60a85c961d049172e90cf455710112d0958e20582432c112219550190e9c1a0205d22021d259241aa305c1a1606a1b3a3c0e215cdb58a8089684391a806145c8a8e44ff388121d6729c1aa38f6111)
(br 133
(k 8 18 0x10f840af845d3f6e11637db9d7472fe19c969946c5a7b0497739ec5a0ac0f9388df7422d6305aaa0b0184e2ce15d1166f90df7ba2b69151a69c19959a4960b199b265421c4a72d46cd809431e9104e8c01670ccd6a350866d50147958029119c6b609d54e03ba0619c668d05428867474713a80b01e385a59493928ca30b851080103388ad9c1422a0b15809266d469fdd19e74240e9becea4d8ace29d09001711ccd89634051299e8c34090e68d6e0251e136b02cd466150d25a8d479c86a0902774720b5b6038b4883903338b8642c9105a3d0c190492217939d859b29)
(br 100
(k 7 16 0x8d095a27a389ac5347afe34320a26c4c127600a37c9c55f25abf6705c1a4b554e3263b17c1fe04d323d178292c645f910640996954e20a169e88f919406552d8f673503aaa7f2d9ac074b67de7258d1acb6251904c0fd299c4d6b9671425507f845c297dca6d688e96e340a671acb625193d154f82ad10c827cb38541537531a24b858d33)
(k 9 19 0x1a201048f42f68839730b948042d209e8266c4a6aac80d2081f21a97cd9644a0a03273012f8e66c3f250b4c30d837399bc5e0d2d35418de0d179cce437199b05c941554374548e172a8c81986cde881a0d969c565842396866414184cd16507e332d0c8ba58321c968323568aa86e82133d0546b6f1986a333f0df26e0d0d4665e1bb99062f0bb082b3816017c26a8d269654c2a1f9320f4be4b1945c04b42d5f8cca7ba0040ff1e8e4b4e1836ee8859a201618022f9b6027bba398d9b1a4164a2c96c7f2221532756b2643147e6fb03e497a25a753506a630106984daa100fd2d1a46ed66105150e26a47469a51e72ce8649a340bfcafb4717f4363bb96ab0c1b06f0c2fc8743301fa9b1bc3d571067c2592c4c2296193fd360995433e44deb62831570cb24a721bec86c7048e2590139e724a420d81a0e91a2e3d1651b87aae22517e1502eb683238ef55c44a320a05424961e8741a09688d63323899ea334caa9c22a0234b6ce60b97432bf3f1cc321a1d05054121b1bfe1370809548305711cb39583533808ea05cbc05879ee90d98414e26bacf178084817fb384c360d84dd4c20a0ba146a0b468cee967829980d219ac7f0105508a8260b00ff308982c5ebe2485fe2e390a53c2f0981f204c1633171a91f74179a93cd64739d889a1505c8e260b671d82a44631d8e5ce2f39a2c2a5f091250a1ac5c8e0a09017014b0fd820b9e154d6dc0905d2c9273398f2d076124482c2f0bf3c263c394697ccbb9152247e6a1a854168d052503))))

private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000000000400008005000000000000000000000000001, 0x100151101101455d5548001010000000000000000000000) :=
(br 156
(br 80
(k 8 20 0xd8520901c62054c82427e8df291049aa3ce86a0f0082a0ad13b80a1c21e2f051527f83a012749d991b51b4404c04df6bf1895f69d21b44553e25d0a423721a74211d4f82f19263b4c8211b9ebb8153e0753e05e13547d503c5617cfc0f7e576182105158a8ee897182a0e5712687ca2c0f91b2b92cfc210906a4f8903ec2a13c820a4b3f148266e74da4a0edc6999d2b81e571580e4ccd95e74da4a026744ff028ae0e8a412579d0424e9ea3965ddef549bc317e815011d81b0504dfb0c0f4189aae10e19280f0e824022bab760281229730f40a6a1d1164241688b64313fa37218282456ed9c354aa421282aba9f44828dad513fc4a620e44ae405b689fe4fd53707a9f0649f27fa693f54aa0200a492b0593c057b0dfb1a02279b84907896733)
(k 9 19 0xd937cc82c028fcdf32369d00a32370486e29171f8296f1eccab89d07c8148657f934d4351b8a7d51c3521d1a9f1aba51f2df0131d550fe4ae8d1d8171a809ef7c05014023a0bb5bb82f92eb646a573380b9e7e2a0668a1c756d4c87b7f3abb86a7b02eee851edea695506535fc2a4107124dc071e8dc2a15c051256038d330acbe0539a246a6adf847a84d59c508249f2355923e47f35a84043d8084ff01ceccec22a6f86a02675703bb1ae4101aea5c96156b9755d208286ca7575d4c5120d5b43a89028c53c4f208060b3d085038ae34b22a47314193b855c7b2ae15bd829b2028ad5cf662174ae8b6f9d03fe6a7e5c8820e352ec0e8b1a818740be42a2b3d00fd2b428eb582f1983c1c6205430740e434b0aa3a1d83b567484368acee425d1b624a12182d3c8210a5949126d076ee354488b572b93092745746ae48e431166d570a8582e85c1765728b25819c73a353f055767b1aa247e44a7484476d0915c2a6b4c8853a351b52caa43295f25))
(br 166
(k 8 15 0x1ac3f50a8c2a0b090e865248743512224b05e1e17c9920991cd40beeed92ae2e15c5e343509b8a2e321e96d749d5891ee414890a84c2f9d0883d09a9e7475760d218220d048224b499304c2f0f159cc220a1933a434b04c6a7a0982f9124d6ed720a7e42068353f178ec1a7a1305d56770be414c43ba2456ba1e8b2131ed590ae5a118a8c340a28cac1e1784c561109068ee4906a8c5484432851c5a1d078d417c9741db14182f90e8d4c67aaa116060f1a968acaa8201a0cbc64b3c6cee2d593f39)
(br 150
(k 7 13 0xa70ba824910838425229d3c018993c667d048d484d729c1249c52f814610490cb8210702856610af640659394e801ddc6642310287f55c6a8e06852cb016342cfa831206806120883c06167d15)
(br 86
(k 8 14 0x2a3fd91392bb04f0b049f82e713680f91115b91ecda11d50a40c838a45417c9fa2674132584466448c88b7707849b484750c8843329c678a059e9f9882f2ec26c9e33f01d44899f81c9eba13c1c4b09816c22bae6ac0b3d279f8b84d418834f449f676e5c414174160a05a59f9121a2900d3a120f4fc52dabe1591c239598c1617418cd84509585467622c8cd94eb238787e15187d45e55e1162aa2fc339)
(br 56
(k 7 12 0x499682d2c80c4c320938bb856430482e062d04c5e6d44dc9c8d41942c432605024053d01c7e0504cd8181909c9814d4ab3580ac51dbbdc80f054990c55029ab882c8bc2452ca0483c59064125a774a0241e6fb5d837daee6c0d8c3987b89c8a8960bce40a161902619773f02c724b2903c29192133)
(k 9 17 0xbe9e756d188159227ca7402a744c922f8141e42a24da329e258142ee40b048ac5a6d9a41f9458c40c0f048ad1c04af8c5c53a124240e434e8c49e192118a2e5d05c2c0b62b882bb80a316b93c1d7242fb3696a253af61582c211e8df170e9c414059d0835526829b47a3205a2c2715dc176d8747a0904c4b4d21b906c4ebb828167b3d0bf64b0f2e59fc605b680612beae03f41d2d1e932267658c3a0f17f6ec9b0260f04dd969fec03f645a03f65bf94293590e4827cb6cac1ee106b494b8596b68165509ac5060a0865603470e9321e01a240fb15eb85642158561e037518cbcdb0e91c1e059e81407864ac87c2ab727213db53a6a10573c235c82396b4c82c991924bb82b130860f994f07f42eb0665422085864050ace75c2487a0fedccc9ad3ddcfc7d2104139771092ca4cc9d2183487e5320e0ff088241104574071706cd43c27b685c2c3234834fa1d1b4e235095f174320b83a264300b07b94f02c9e2b2e8d4d2327e0a0221a1303a9c3c1307f8641600f7716ae40c257c0a761481fe159c4765f088489e09158440a1e158242205192102452d70ada40b0c84c7d0910832430594bb80f098881a194ec0bae290b0440ff0782c42861245336d51681e580b74844868b2c96b546b2e8741a06e0b5c0a1addc846eec059a45e09098375c430030f358741c6dc3563590dc87a22c0c86690c8bfac67309874971c6c5b21e0590b32d70981242078c60f550484c3a9e05b93f3915))))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000400008005000000000000000000000000001, 0x100000101455d5548000000000000000000000000000) :=
(br 170
(br 160
closed2_0
closed2_1)
(br 160
(br 96
(k 9 19 0xd44a8b0ca1a349bca4441119922debb3d0aa17f78c6a0e3d9e80e0f516eeb71ae180c36dece1a8dfe31718cdf17031dd7a0ff7be6f0d192155d06a688832a845bc7be1bb79e808018b6477c298bb7d666f151a8060207f66f0b00d28fe4d2084d4bdca846a1a2900888de435988603013d0864d05dd85fd295046f110f1b3b37c55319be2efe05864aa2fa51161a07034d28200b7c1aaa13244de5b29111bcd22f0065ec93b099e9c82141ae9041997f62f1aef9bc2c6eef8ba6b13a0f6eef93fddfa35905ae3d3f9ae93626e0df25a033a8ec10b5d0c6b9781c3e646095fa1f1e03cea335d609addc04b91b8040d41f55bd3c35c5c2c0ffd32f69e02cd6d7279981fdb7ec506690f379500200bbefae4264b972ab60c7bbf4431042c272a1a209fc9e4c9045eba58a94d283268941e6a0e4d2c2835299c5cfc1465488bd061750a753920c6f459cbb85402060583b1bbb819941cc5e63a533994b5247719c45343d669d090aa1702e4894761f88299b7649c82e4d1543421924b4227512829a8431122dec0ba85548f4ca18bedc04b96084c7f609c99938112d509350602cb47a295b65aa13488aaafc432a9b62ec20e45cde630093516691e8dc12ca044c69a1f98c3ff843b6222e004debf0d04b2878a70893c7b16808173fe4894fe643f0092e7f06db82b72538f0518cb6bf1a87e25308f50c8b01f26ab91327b01c35f8893ac81b7711e3d771a89f2e19f18283610c6d541e13d9808db528f436860f599c801273bcd)
(br 92
closed2_2
(br 88
(k 9 20 0x48ac91078958c47498c8c615a745e327a1eb483d5e808642bbb852027b471dc3307e9840c474eb5cce2b874470e95c266f9348b41c3d2982a130919908a449149325a0994d7a6602da4a8747898cb57e16aba7fca130fbddc583d130799c660a8cc70a4deadaf75302653336707178262b8f4321303dd86877749699c7b08874d24ba651c66da026899d869305a6402275220b6d0729171b4058a8bc1c669d064163d0bc241fa6e004afd110387a0701c0f93dafc45b53a0382d22670085fd0399c021499c3d3daf4043ffee067a804ce04c6eeea30521de13933867dbb8a492b7016d4706fb393840e1d11253b03733775b9ec01058192639338d91dc7804b406f7bb0502c8f3389a645e370175189b3998168f248bc123d3444c458bce66406a2c0a16a845c4c5f6e024e0d2ee66271c87322045120d131481170899989c641dd5c0e2627998782c774b8da27688d64f029a5562177286dc4c5e2901cd)
(br 168
(k 9 18 0x5d2492e150b04cf46bb68d4ea0e70f347d4545e2b26466a53cc3da2aa92160e0f40fd17859b8bb1b81c552e2f00fd53835dc2a058ac0b5c9b5dcf4a7111a89908d6130848601b442cf4fc09904162ecd89f6251e838166e2642a1303a5ba227d8947a0e113444fb4c90e587fb77894172a9b48601b442cf4fd3c6d04299338fc5c4a162b05caa7a0ba950d6b8a84c4464d702f1984fddba07626d38c33136e8b8e52d819b5a219098bc4334456d20b214ae2f0577c0f8cf4108a9a4260e8bb1579b5c3415214ba97bb210bb2d19b3b4f18880d0315974198557426220bfaf11700c545e7a0f42a560f1747a15116dc1010cc01198662606098b8665d8185d04333b90400aed2a3303899cc5e2e2a82c64331dc669103691b674f54c1289854253287444c31db7d4e309045b39a2c94ca1612959cb74059943d9c2d48a0c5e6a9d09)
(br 131
closed2_3
(br 90
closed2_4
(br 102
(k 9 19 0x1be4141a45a680bc2c5677a8d2576e8358a6615dd2f6029051ddc14bdcc80f2d1a455460dc3c322b89bb86c0796c7807a0ccc8e0e2953264261503cb41347b903213059691c192088e52213d454472c0b07811577706eae352d0b51c05bc17199d4b60c8562e9d058660fd0c432d2412902a411719874842903c262f1d056021b084c630a8c025a1e194d0221d4d1984c470795864172a03cac55238886416924e98a1e1ffc020ff004643519858b93a14cd42e161989a54a70584ca69e820eda077040d20addfc620b4aef6472182c029e1a8825d6f053f06a0109865341618774562e628260f951d15c5fd0ba1ff5f8d4a7ea1a83c738784c165ade31586cfee0a0aef6021aaee355bbd9092a0b63c4a8a909fec34448f1ee35677b0642600934ca0d0b8ae350fd720213050f0d8221aa6d720a03a08342c0d0282c26865a15c04f66702cae130c83c778f953feabe47b16802371ab780eb751a55b45fb764582f09b391c03fc6613550ad1d3404eb190585fd618478a858d8642b0cab80589a65b51c1b9d173d0ee669d2fd1c3500858771a80554640440aae8e9d0f0de682f219a55506008d51c264b4c2330b4e8b85e32058ce69334e86447b73d27)
(br 129
(k 9 17 0xee225b10f277c5a2e2a9ee3b37ab8b4bba1076c6628dd54ca9a063982b114d47274563b2180c5e30d260615a39273a2f171362c0ea84d62f0321b18005e23acd4d01aa99a45b74768ed2378ec06696110cd20345b18648555cad3a0fd3c0a6ff1ff27600b0d2663004ec0c5c6c4c03fec61703349cc11d8c0cd2218ad9419854ac6e2e9a2ec4ea11344486631718da46eaa6b90d0aa72a979ea4581ff471b9a4ca0ea148663174d3ac9d0e8b8dd541983a0817032197a984f07f5a4ae3b1a4571607edabb5096c6656085b6745bcda149c08a86ec0c5c4d9c0857e07571995a7411cd0aa6fb2d9d417559553c1d4ad547708ce9081995a745dac4c051b804b103a741a3755150cc2a636917934642b6d8cd9d931d93a1a49a57478b6709e56ef17b24860b73bb6b3898bda404328ad353a375313a5701dac4c5e4d1903aa60d318443215d3c426b046744c5e2e01d04aa2f2b8cc0206f7dee265d8b81c88e605c56426b0054e2a370302a0600c042665169545c6ece410b)
(br 150
(k 8 16 0x11e0b02cff6d70c85ed75d254ba47a6b5c2a97111745d41358afd4f14cbb7094d5c8e04dbd9c339051f916b2decd6544f0c8ac162a0e19d06470b4e88e325d854822f238d65dab924b43c0c82d9c5d533b86f931a8a839b8825d5ca450a42a44d61a899041c03f42cdc076b8446e4d19890d7538ac1ea61917b24261edddac2a0eda3d86e1906b5c190aae84112c191f2dbc570c82c20e2834531d0fbb04c6e0b8900fb53058da6a0188e7f571a94c4c339fca63513278cc329a41172debb098a83908ceb94293c3219c5c5e5d052742242a853af647864130582b39a9380fb00f4713c272aaeeee5cd)
closed2_5)))))))))
(br 152
closed2_6
(br 96
closed2_7
(br 168
closed2_8
(br 184
closed2_9
(br 88
closed2_10
(br 164
closed2_11
closed2_12))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, false), (148, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, false), (148, false), (108, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1.result

end

section

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xede9e8e7e5dfdddcb4aeaca1948e8c8a88868482807f7e7c7b7a787674726f6e6c6864614e47372f2115130b0905020100ebe30703110f0d0c19d1ecdbd506ead3e60a04e108d92bcd2dd71dde2523173327e2bbe0cfbf0ec51f16c91abd181bc3e4cbc1d8c7d62910281e203512c8144131a5b1da2a39d4ad3f3bd23d22984c321c242ece2c66b726b8b9ca6058d0385c75a04bcc469cbe43c03a9196a63cafc4b59348c6b6b33445694dc2529f9790b2a9a395999d6b304f65a4365073a24471a8598fab5456bc49673e5d5f518540778757aaa75a92ba9b795355b05e4a6d709a635b9e8b428981628d836a7d

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 4 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000400000400008004010000000000000000000000001, 0x400110400101455d5549041000000000000000000000000) :=
(br 72
(k 8 17 0x132de3cb65e99decc15bc196e930d87903f795fae55103d3a2b24f0436ce122b89456070bf9bc4512ffaec853d96c20849ecb68f9300b08b7c264fcc5ff1f04c9a852a42736df174126d5bc896f2e214252e47f103027d88edecc6b208447cfe0440c5b1cb48da8201aef740701dbb3916453d01e03a913412036700a4bcb03ff23836099c67090bb14076e45add060302dcc034188ef8e7030281c45b156f82091a80c22ce7f0b8fa88667509a670251edcb7dd0508cb8f639addba12351ba3)
(br 198
(k 9 24 0x124d5b8b763854ce05000ae48d6e26dfed3384e2807e80f6fda1da0f6e7a0f91c283b4e8540b8a3ffae84706fa6f884fb5e2d4d613ca5788d6e1301a010aa8c260576abe14420d91f2214717e6766c2db81a05417d3b4ceb7c5bb16eaf05ff762b8533976af07fe7ff5bef8df7d23046faa36eadc1405c51f42dc14d2fa6785728f58b964d1fd826a30cc26bd119a4af098aa3c9a09e2848471f0985d3323c26d72e83f4a35b8fedf4460cdb707029dcccaa3ed788c9a360dabc5f30a0481234804270afa7a004fac5092bca35b8519a697d111460e2362dbb3817cbeabe0ecc0340a125d856286e27fccb09f6e88ffec518a12104245f269028548c571047c10adc4c54d27afa6584ebc1ac25f796a4df068fa1d050a803c561506092382fd690d0e306c10491e71330a82b746e84b142a224a049e95e0eebe158a56a204905ba051da00ac4ed1fdc284df57ac11e612025f55e3fbe0e79b7cac209477cf402842c5410abedd812dd0284506054038a5191d0ac509d9a6df48c15f3a9b4b8ec045aab8f5be220edd02b3cf9be01aa2b30b10976cf5ef631c1159c28688783f44c13395b37666057d10abb7d5eabc053eabd46dc09812664702beaf48c579442c8f289721d092a9a4b622016703)
(br 156
(k 8 20 0x2452ebb23d9be94603099beae80202bd46d9d7a91b307d33dfb6b2c9abdbb176760aa59056219d76761507e8987b05070a08dbb5eb7f956e1e00d229049596b1bb05ff4516682b13587bc795f44204feaffdf53e4765ac5ba1e365d82ec0504d21ef17d02cd382cf0a06c3cfa913944c213eeb8825ffa90671b6baedbe1e9a120856d5dc1f287d47e65482fd014164f658d84cdac18502cfa3e998142620d183c11b704c074d79efa4425445100d02c047c0a00a659d76d70f518d81667df00bdf098757a3e2142b9bd82884b3839089b9041ffbb1e2ce6d28e0a45464d04c66016091d364ddf0da1ef1b703)
(br 144
(br 88
(k 6 10 0x5887a47672d48eb10901a0c41518547a19c8e8328c5ff5da9071d40aa3035dcf806832fc1f1a80c22cf469151)
(br 84
(k 7 15 0x244241d6ea163a8684952e51326cae03489e4094db7c2c37f6fc34396f9199c58060342a07279a4aee5418d43c4c00dce470f51a9884fe0278e0b06d4b4a4424441ae0e030d05c591c3619c268edc1c56e15038789822715b91ca9a3728480f130348e1109ed73)
(br 218
(k 6 11 0x146c548eaae916e50901846034f4d8ba09602ba91048d45d85e5831e3ca1f6f83e471470adf1aa4794cc234894766e6139f)
(br 60
(k 7 13 0x2442a1b2388b27b39aa0c3902806ec354884f8b4b8543c5ff20eed743e0316227f55c3e0e924e63f80a08e66f8062f8c1c0a3d28c3e0fe8f576519181ea30fd98a87502b148d0a67030901ccff17fc351c844021f0e4ae4b1d60c3e7646aecbb049e87c540d1c99c0c3d5da78a56d050f13)
(br 48
(k 9 17 0x2b706e494b5a802462b85c23a5ad6fc4fbbb589da741100aec45d98367abbbf175764dacd633a91134f0048e1b05275a40f6c44ba24ebd436ba0dc4e3c12808351c47230c202132edd8ea14dd776252789ab8a801339b9242e9d95f8cbb18e5d4e86d488c542db3881572d9c82cea0ae37cd98f425ed8548869fcb705072bb33398440e06c3423529102f2da96a2b96f8c015df484a495c802b9e35d87eca3078346e8b08f8c2aab5dae9ae0fdd8a084976e3229fcd21327413ed7454167f01f6a5118041423f1370164eab8782610b1cd3610d1501a13072db480f43c56dc16d4028baec0b070841216c0f7ebb2e87f48232e80bf97626825c86e3de30dc2ed72d8f5762a8d0d82337175db7fe29e6a0eda2a3b33a402460982676232ebc5466a9709423e320848fe1e54a720d039cd74518d6651e1fd245524bca2d407713b4b83fea304ddc18b70821a0b02d987a0c399cb670aa9bf4d8113988c251eb7184d3669b1303)
(k 8 17 0x38140fd815ce4ff0be408808340b5202c8e881fb0bec3ff84ab13583e5b1585488028b41d1d72d469453d0820bb3016a4111eb38193a113384a4708d4a2c6691df39ce71ea46d48b00a09cf63766b85f2736f8e6ea0500e07d83f6828b1e9140402eb8f6ec8c3331c0922819a49e07ec55031601c066e5b0b8549e31c1a76694196c46bbc1d5d2e07ec549f1622019141f1b93d064180c9e158b113907c12c5ac42482832dda41e9aa353cab229045404391b855064f05130d4de1a84c17160501c3501fb0bea0144c36978f0ec36973fe6808256a85f26e2085f3de22c6c2f96f0902415b51086a1d9a40b7e0917ca389e1983454123493c122f9110dc0a4f41a5c12208208483e285c5f24602a4f358d4281b20c28d4279609bb5d))))))
(k 8 17 0x3da2dba1ef12e837d9bc6af10d2111d16dd510150fc84abb210249a1fdaa4090fcde86e158a1f05fed50f9e80c073c8243b40828440d05b989a0b0f82504361751b701b1ea59056e976d018473e510f43e971aa683907019ac2b0e4f439209a61406461c9fc6cdd1e946dc259c1aa3e7241511348273b7c11448ef31ca9d17e5cded160741aa275058f439333389b6e121456e3d0fd4888ce19934036751c1df)))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000100400008004010000000000000000000000001, 0x104000101455d5549000000000000000000000000000) :=
(br 98
(k 8 15 0x1ac16068168d12b18f4d6a23eda81eaf0680c3e24816dea2820dcec163cceca85a92a343c722b83d2ab55c8a26ed2030aa38c50388d221e1a48c693540d192a03edcea2473e9ce252db481ebca3ed0b643238b6479528818b607693ab389f5a91ab454441ffc955e952556a5b1156b1651e30952a5b0bf516d206d765b8b12a08e61b15ead036114c54e4931a8475a671108cfccc4d4880edc7f129643d46a55a451410a86e088d6b32a067182cd2370171a6b71a88bb0b41af27)
(br 92
(k 6 12 0x472545a34cb3d3e84c9d299fce24ecd86c62be899a859017b19ef64f5b8459c0e5cc02198066d5eb23e89857d18041eca9a1f4fd9c0c91578053ec183)
(br 88
(k 8 18 0x9e1ce7a54a2c307d2c83b34565a9133a981d4fcca3995590b70c1ed1db87e3b0b464b7a34d3e84d08805860ece0601c2d27d49536f3a03b3c325171013df476199d38f883f693a3f6730c5303d18c30c83f68a91954c8e064f61b3889a9ec2744f90cd9c1c5a11c318722a912c7527d6a4d520e1593d865afa0d23e8399d7a8e0337a893e8c1d8b4e300492d22d07595180367248b546547c0923f1647a320af41b939cd472a9f1f53c1ca79473e0c831443a638cc2d95278f817060239c86e53da0d45cc670fa0c9c0715b0c48859cd02f65c82239e90a8180e9f83471472a6323ab4facf9af0d225e9378dc2a7b8f6b245409f4271f114765b710b002079d2d9c834b8c1c04724f4919ec3ed57a4cbf91117f)
(br 178
(k 8 17 0x8c360751488ee3f917e46a16036bd521503bc8a6a97509b1ca98d41cb10f968c83e3fb0c8a151b82a1f19cf04a175eb2099d47527c8043f0683fa3751c89112d7a8c2d02a2158ea0d05946c3472303872219a42c021ac3f28fda5191d340ba444a1605835cec78faf1f00baf67a89660dcc1fdc45c7a250b386a33f002161d3a83902720a8533c858e5035e4094e8d34590966c2789e3f9e0254a68c87eb109f4a9641f3c660c9c0b20c3fc340968e40b275a42b461f86156858047eb232662d9d403d7a39a459330e73a808b2664dad004f47cc31967)
(br 164
(k 5 11 0x79530b00e6a190119abc3b031f801037287e3229d1b3ccd2c96ebd342293)
(br 156
(k 7 13 0x659b01cb6234702cee19a74dff4781796a2814d13a0fd27522fa261042d02b23e91e7d7304a170b3ea04cc2c859380e223e2087fa4085fa8b511043eb240898344ea884c4e021d835e4fa54807db9cdc0fc8a542a7ff0f03cb4440c06691014d01a2c22a29d09d115126d22fa265983)
(br 151
(k 7 19 0x389dd6d5a491dce245250f9e4534e8650f5896c3e4f20a54b43b35071c80e06b20b406465b0560e39cf4d33c9ac32b8eca20c9c89803a04b44c44038a2350cbdc0413c32d3e8fa3503e251fd92c351278607ed569351c2c06b2663a8c35918667a55864ab2322c9f60c38e1b3cfa07350b0882d1113102b2cf3927)
(k 9 20 0xd27e070a8ec28b89dc9f283054760701e6d076e5a16e15190788c9e0e3494c4f95faa40a622336572cd80de6d8d949e5fb1918a350704411ef378724e463efa9302e1c7b4221e19c31c4c2373189c089b9a466717a88c6a197d14536197b8cedd8a0e0b8c21a388341c1bed9a696188c447106838786427db1c0f0f8a823110ce1e286e51144540c88e1dba9968010793c357d078300d09e0544333603c4f52bf0b4532d89c446736fa062616e3229bac660ca78541e5a93070cc690aa0edc0313a0c474893c0b1a51c4e5ae541eca8d1a688637638059d43cb5e6e63dc2c72660100427cb2c435b0b351ace2394e9da1a01129e54c068ffa537d3c9d47230c9f24aa6a38b93720914de1bb083b19229bde42578c1eae25464dc8a921e44c1675618929e4a020c9f437011cc0b1b8e65546820be47a9ec333d2ac325270023f4e968d4f307f3a5a27c8d5f4cc1c53036fac34e8380e63619296c11808079d389a802cf1e8947c2308cc676813a93e49ae606a020e191c998c61996d159e1b27150e47e5b03832350e9d4330c8396dc42d0fa1f391907e5a830c83a06747d0ca480b7d4a8f43e2543e02b5618ca0c010fa0c9c95a41da8c9cfa38a74954d33255464d08b2a4e074e26195333f1ac3a3b01254726b0087e010fa387d3f03a04324f9c30359))))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000400008004010000010000000000000000001, 0x104001101455d5549000000000000000000000000000) :=
(br 86
(k 7 16 0x656b8f85c0614432265d02da68282cc60682e04ba327b5917243590f822b528bf8051c8446c132c9d9441d9c097bcbe191b3183f7ad52f576bf3c07c6e0336acd7cf83ac34065d1587c8c375e2eb3855994f8070287d9f3ccf3727c0d668ce95e82217cf83)
(br 82
(k 8 18 0x191460907fc3faa2210797403fed5250b80dcea217ed340fd108ae029ec64423da7cda910d0432ba8a5cbe0913068891ca882732a97455576784695211059e5d1f5925eecc6108946d0980a2bb36a8dfa0d21f9048c8442646a20681408dc2a24a5b15c020e32126542d0495128adde6e2ea04239ebb31de82142af97a0b20fc96deb646fd07f41ff048c83dab2a1f022120f510032f81d76da2fac83fa090d1e4be219e4be162988aa8e6952c83dd40cb681ffa8ae424b20a20aed18a2430581ede03ec0459afcfb7)
(br 92
(k 8 21 0x2c59c8509a5957af8d80b83966dcfe0410b93f434022ff319ec260d82e2dbff73422cb5e0b6173db40fc9ed265d3184cb23de780e6781ff84c4fd4cb3c1d5eda460b9fcb2af1b5f2bccf02abd66056ece168e94b459ce2e7395d048d6e2cabc2ab75f212dcae7f0d8136d1739c3b67cf029e8073fabc63db9ec365d2c96e59416d31b28bece33adc845bb3cceda173da30f19d46119fed4246525cb27b74b68721113132935785dec147a4bac4175f1d8b5fc32b682333ac80f95bec89fe0ca6eb53b74b687ec27e40f9654703ec1c07a092546132a2a8343f7516413b284ebc3283f2b21308b39b86504b3da8ce615f03)
(br 72
(k 9 19 0x39cef3d9b586132c875b91dabc3d433487ec1b42d5e9f57348bf4595793b2836211f89b11b9e65529f108f59c338d8847ef66c9ce57c9b2372be5ce76cfb09cd27f81164d25a119fa6a3b3c1956552cf671659e174faa48e9b6210d947a1b10c06d7d98f53410b29a40fb7b01f6cf30c4c672686c0fb7b37e82e1ec2651256c84bde3d0fd8339f9443f6960fd0ae3711b299d46194475e691f9682d6a99ebc12ebd86cad508d86ce1f97b0843592b38b5de4d59470f0dc55430b2cec32703ec670b9349bec8f565868e130308c3481cfd9d5e2055c6c09ac43f07739fd5e975716ae777abb482e0fb15c2ec3195aa4a8e1e239640d7c55bf98415b941ff475119c3249069453e0fea08338647aae276d4f81e4717cac80a2083fa9faf03c8e1585675073f8bfd3ece1451cda9f4d01d185b1e86d5c4ebe1204da6b25f6786d592891c0ca32f934a2030919e1295d5fa5fcac9b442147bcb6125fafbd)
(br 102
(k 8 16 0x2f8160fd98c7daa0f5184d73408073f9d82cb5ca1da0a0b40975863e32b2118cc1f2f9e43409868ec86220f43432aa06944320b0264a150b8660fb2e98404de3707214232d2f965c2510ce1db813a90b61f07d4952b74d87f69a0ec30163b0702c98792d86f250096d72320a14c944e375c8ec1d64b90944e431f05a4c0056586be4bc983bd9260581c051f078cd050081ded72b2a30720ebe4628805c607944324a12dabfb380a90c010c90e7c7dc25f1398daa363283fa512189c2b028070c57cde80a90c7d34c6c3d97b00a8f9ad970c1fd0be57aba0ca36630142a11251f07b0c650be57aa22616227d8cc020a56866012315547721a320f8640a895023e0f0d2d59af)
(br 150
(k 8 18 0x18c1cfe5d4982463845e4aa2b04fd03409396d0d91a881a6317af00c2e93384aa510ba680d510914c2e0b6e08886721bc8e1202996dc0384d486d44b717671561a032aa5c6b2acf9d564751d54a4f8cc0f9070b828ae1739054feaf1b03fa6b078120f6f043289748c120e3606cc7de0fe8161fb1c486194783892391bf2ef1c9642a0ef35e1a042b7ef0da7cda32159555c0575b905c06b939d3e0f0480c34af069581a6b7501c560b568208c0bfc8da2e71286d7ab2b704edad94d0b58d94270d97fa9f5e98c0fca7ca28fc22e8366d06d854b9edb217c86c8d94435e0769ae16d10db9443b28b39643c0bf60b4d6d5b99c1e630337)
(br 60
(k 8 22 0x10c00fddca8815b32b42b0a3e3717ef64121e0ee164c5169b280b175f17c13f286571bb297f6412322f8244c054821a3e3c8ac0a0085bd8dc122b844a27b93145a6ca17ec3e06805ec64be048991d7bb433b641b13230512f80816671ffa642bcea5c03910d898648ebf0cb12f8241e30c9c0fbab0856a8e03dec124d0c986be0a8d64d3387ec76b55bef03e0fc30841e0baf152320f4d01f5e07edde656a8b7c22f8ce18259c1cc308f865f04b381ac820b3841853d854060aa5c32be27230646c5737af28b68fe59358543e2b83ed570995643786513d084267b3297c1943f282b237bd)
(br 156
(k 9 20 0x14da2dd743676e90992892ef2384d62ae210c636135b9b556211518c911d81a05108226710a4cecf64617cc286d0a8685f206ac80691a595c84b4692bb9dc36e0458c86366e134462e372c40fb17edb42f90050108c28b43ec60356e1154822c70a1f72aedc886152b8856e120b9ac06bc99c12aeb71de3e6d03ecc6360f8b4961b4282486630b412ac068cbd83ee50c83e193b8b85a560f90a1e27f8388e4307f4072a81f392b195c2259183fa1bb2f601af6ca26360780147f81f605c34022b2d0c8f802e107edb9b4275e81667f83fe2104456efb730c9b941e12a201a462a132886c11fe9b5d318882cb2172ba1a17c91c564208a88170a944361a55ae48e1b11158f9685a1099cc6ca17c8677781cc6ca2d1f2e8c80941facecab13187f840284c7fe19308ce631584e640b0f984040b02e64c2e6f7865b86c21174421b15172cc1e3dce6229915836e101068648d6f86be077dec617cadcb2471b4264b0aa1611e902e5d6e6e431d2674bb28aa19594984f0cc35103)
(k 8 17 0x3f073f84c5cd2b525108b14badc1cfeae2d42eef1f9541a3ad5db91c542bd589fe630d91d64265d422930c84d7c16dd502f64083e6b751e878059ed6c0fb23d238b4ba13190fd02570cafac956ef08e1f10ad48d36930f14c05d96cc424612e88983796dde3ebab203d757c917983e26932f9640edc0283e472610d25b5a8320f3f85817020a2b4860fec96437b0b75099d205409d4fe6435bd98404612a83e16750ae4a13588843e5b19332e4b625c1f2160102cfc0c333f861013a8acfc3300a643300a648d6a720b63679018991c3fb115f67c30d507fc421b132351)))))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000100000400008004010000000000000000000000001, 0x104101101455d5549040000010000000000000000000) :=
(br 139
(k 9 20 0x2eaf2f86e1705d0a09e9250dfe47fa4827d87ff5e130957ca2352d424ec091c23eb15a95e95252898c4d5c090dc5f9513431d64ad69fd5d6c5d2f8d44a83ecc65b09a32641bad15c3631ae8c61f4a84d1945d41a9b85ca21d4fa7f3b1f946d45b578588385d7df4558f43d8c36510c89a785f31ad52235548ecaa47951e85a8fec8fb6301f1a47d91e553e73ae4eaa24f8e20fb7d090ba1f04c686e17630be40490f1cb6fa4a9f43b319f53af2234faf898192ef71a86c37f94cfe070d87c04aa0fbe8235faf0943e171b80f947807c51f1e53a06218049fb2b85b9b0daf9193f45b2bc5b5f0188a972d836fb8a3e4e1913c306f2e5100cba0f4068a66121f80711be98d2a3d0908b2a7d09d56b96ffb0d7c320318c250958b0c32b626124b6235f752e46e99288c65b09a3032a618efc26062517d6d55a40995cfe5f2dda89ff10914943f1f1156a09a8c864a7a2fa8c5f5196ea65436154d64712afb142741f3d2b5588dca22d8fc8a119f55ca23e265784f2f0c229458661af87a7646468f422caaeb2ea42884be8fa1d97cfaf261ad801c77bd48981825e70dc4abac30ae095f15efaa98501899625b5569930bf2a5c96c8aaa5189c8eea57a8972517d1448a1d138087a16d0aa9a3750a913ca8181c04fad229b14357d49abf0cc35196b56bb4fc1)
(br 167
(k 9 21 0x3e9643cfe711f4b271608180e25cdcb66f2e8197c71498b13c9caf4ba8c714a97d46973ba7c0d021fc93c61b81a389c242382655464f19122b2c33e9ecfe3dd644fb3ea8c6c0745a489256a3bb95ae2ea09f328f250d97cf2030b25b992f9efdc4caca8d5e8b3cceaa986f5308aa47619ff445df9f5e47d2cbb83c83b0c743b77209846c2f83986744e956127b0711856d2e272176a34d619b4fac60da45c4af1f0b21766928ac51b0c948c1779190ca95e50adf40c1f058329940aee55ec05ff5e2d95564364b83ec646327d01d12d1b1ab41d0c95564e2062a81632f64e0a1189111a88ec3b5fd83e53ec1014f25b0b88c641fe8480a17f8ffa530395e428384be882208cac87fd01755ca8143fd0f20d782085c2c735e322bc94b247d9dcab41094526c8e7d2fec32591651412d27b07f12859d514b63b0e85b37a09a42e72ac86087e6ac2e8a24e74de3b0b83d7818e2bf0987c130f975835e5f816b271030e4161d3abde18298189d0da4aacfe6901838e5868a0eb8c2f3ebe3e80609af1d54cbec20222904fa27654fb321f44e262295838022b02b452312b04394ea642607599537b480b0ff4362b1c9f5154c0a3a82dee7d1ca740a2b25dee4358a74fa394997c568e07437d26f01c313b0a03513f)
(br 188
(k 9 18 0x7cd44ad30273b712a80402f2bf81ff13031fcd2130288a061e0084fbd3568168be5098c8c6c70f82cb607735728216d94640ff45486c3de41c0a1906c1605f58503e369f7b06fb128ae55a47f4eb1c4104a285c0b9d9fc8abb16f043b56ce838183e1c41cb625691a4140fb94da327796d764fc107e5405875de0e5b0baa4167c064e16d54122b3052a09349392a451383c5d80e95542e66bc38f194c392b098450b9fc3c044e314163f0f4f25416126bc1e71455cb481f8648ab9255d8088109ba486713f27035f0ac26598ec269b06d523e0d9a5ec05190260e2b2b58c2409b185f20602048640fc997bc2e03271a412b48f8e7010302e0a885b34944a6aa0301ca66b309fc164e9f9a43b0314d3a2a81aecd50cabd82c65b1c82803594a85cd24f2527a3)
(br 62
(k 9 17 0x1b944fa17177261f2e8795e8fb3d8b26a2fd82095118c42512c4a2630cf19b97e2e28864121f032b13722acca85931beba8399628a7dec2bac8f8b26a0e9bc6e25c1c305c96b92578c450b95f0d7c1728804289f48c28d94be27d9fc0251219183f184a1707aea12e640e8625b78941f959164be930caeb2c058fd0caf8386619c6c30712a8a4a2a8045c6185c1d7c0515c966bef129b22e3e09af2715c07f654a20207209019513ae84fb430ba43299d9d40be4975d3a9287c3663288087c581630f780f04aacc27d1256586559241e960e228722c97484e38609fbe557c040fcad160bef9925c125130a041398ca2e2212b9c9541f9849ca2867a048fc7d1b97c1f3d864be0f901256901e9502c4f269f09f057c1dcca4df43f0089c2477b0cc33f8380d798624c7de26b1d8749c7d57a548a1d00f99561808580a3f8ec041c9d00a5cea713f5903)
(br 125
(k 9 20 0xdd76e51a83fb0781e3e3a9a841228df6ca05048c8383e2c87f91e9591e261e9b1189d933a84c118787fa9d09274d415a743c7c1df454a4c6d223e8981b1cbc9d84a490b3ca0fd19a515c9b89c1ddc94494b7c60e82c6e55388c6b1e10fec6d13e456d3ff9c63d042407f6b395235896c123256a6c854784974324aac8f8a22c9153e17c86c3c22a096c0a9f1f0140f0071fe87865140a9f2302cbfb5930c7bdd7819170231704a76144e98dd24b7222a3d2c3d7c1ffd045c81c0aaf59191057651352fbf807386bc1f21141f21b114c6b2f6298148a0140e26b2116bdec853d8394f915eebc27378e41c1f23e1ac0f947ac9a825e9378842e27d7f635a29c85fd9148cfd7f0c01674e38607112d49523fbaf410915ea21c5655f863e254a20a2da08ce08b2c33d8b930bf88c1e01216197a86ff57af2ca48248ff4afdaf77618fe391fddc92960e03abcc21d1f8121f1a8643fd571dfd4ac71428135e950c964e907cb0c94308d70c611f92c8fb5ca28957da424c1faa90fec1d8fef040960b182ee260e18ba5b1d9fc1ebc3f02c77264aae4257c3b1fc1c0a26608ea130e80bf103e412e91d8ff6ac2a89d15524a0381d0b1fed78fe6b5caf80f91fbbd73860fe468a613781456918cb0c263b9d04f2a3f85824763f715903)
(k 9 16 0x5c557b6082ca20b96c5682130fd5e7d29412529c42c7e761bfca63b75024422b13072ed1a9f1ea5463c12c9742fa8c24a35d2cba86f7790e74ea7e063892c0661690b251c35497cd212aed52aa3b13b2a75289f47d08d7c6c767e12aecfa07c06b386305d54a5b3f9867d0c83b6503593506922874172a375dacaa82882c31bfd1e30c853a7d3f16456710ec6ec60a0e2a9fc06018dd823f0b944b60b4627b1c1212aed56bc0396cf23f2b30cfa0a529a55412720b67fccaac92a0b8cd79f41740c3f2b466187d82713d8e2b22caa4fa5103350a237031c45d5576186366d389aabc1f278fe46af22d2c1943591bd868fc105d54559312c3252816bca2f6348485952af039567f308c861b18f81d6c718dd8c1fb2aa280e2fb0d15c44583848c2d2724fb27))))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000010000400008004010000000000000000000000001, 0x105001101455d5549040010010000000000000000000) :=
(br 96
(k 9 17 0x9108ff39d5586c23da028c821154b86c75488d4570a1e02a146b40d6a447c911a8dc03ac4bb0a03f4ba3e02190a23e19111307e4c06034d413e43de24da98ca27cbc50a46021b83705c54164f90f470468e3223ba52e208588e32062b8517499b346e02261742c0b3980de4fb261a96c8e1294404bf1cda62a17f4e61fcc780c324b834e60b24c26024f92304c027147826f333026babd0ae679b36a6225a011150da548d361e26c052e9d0c8970aa14048c5ca5c04326fad4884a0b0b854428e00a14aa912381aed7803ec9fa224b86c320d251acaab12387cb5358bf454789c4943e6b37bccfd7c058dc7a15768280a7e17cdfeb14985ff2d0d01d5a4baf8b479af1957a0ff6cc0c04012b84e8082aac327d168197c050e80403e43abaedc51d6b41cd42a8680e57254de1e031e4dc044c012b894f2039159)
(br 168
(k 9 21 0x865b3e9a8973b009983235130423fc94cd4267d0eabe93569346ec50868a371c4d4347e1b80e98780b8b02c666e49064b60205805d4013e89a089a098ea1a3f1d4cc27c99f66b2a7d2d0c50f4d8642c2ea2aed4c05839060f255d9b8b44303b1907824dc861d0f85b060e17a8e321f114d6b90e8085b064a0fad8320f049eaee54255a6079b190483e8c147d519362d3a998d37d0104cfca3168281f34df546555d0b5465f332184d4c540f9f4b4124d01966faceb7a7d1907cfa6a175f53a710f168392a8b04a8c41458ca0d6c3b8d47e0592434ab6a53004012aa9a65157da40f858820953aaa750cc1c1f2090c76a6160fa449a192188e550f9221326865142a8c806e4950604c9a37c8c9b828f4b3bb951d4de0706f2a8305a30ccea137d0307c0600a0e25518cd5a321987d065a031e606ab2a3340e2ff0f069038c96cad038ccb5772a035e43f4c0391af)
(br 156
(br 84
(k 8 17 0x77c88c92ad954713fc17d81b056b01f61dcab5c0415730164a2b93cb3e8ad4d48c186905a3b5c410bec9607602470891ab654fb9607f55603904fa171e5c49723568250e9c6963c148f4888c342134ab46d0d0395c1968026f08c9a0b5341fd6d07d818037100b4700868ac41851b1f0471556b64da259b51a1b0fcb286b829a40e5b064a8192a3e323e8f20ec8de6e207d68280c41078ad260d60a76194d488954d030d08d7a071109)
(k 9 22 0x1fee44758382e074108c16554641ae43345c8e0a20c8c343f1e6f023128c87c772a025a1a48c2a7d56a6d7cb34881842c7c18ab1f23b280d8b064761fb01c4b34929066e039da740505cb808325f1ba3ca81d854340a478fa310b065f34b7f9841589aa0ae76d6c85d07008edb0a8d253b5d0da58255d6b02c1a050dacc5d8dc2a0b2a0c3e11c163765030140e71176cb253599a37e83804471bf486370a0680fcb6a2d040a2af880ebd54984b464094ae830b071f06c32174950619455f22d720ca043e5a11ab614975f2db487156c287dd20fd481ca81f5d5d83b3ac340e1185c14652f2a5c875020b0f85c3c0387fe179500b87b2ca972170f839d83ff0bb84321f028ac2d1a6825a551cde25ab4042d56828787c4287cfa4a06109f47d830f816be039704b490f1f4f21a551f41ffb66143e0a2b7e34c8b4a86d46f207602ba950d8bfc9165be91647210f12aba3e02aba95009d86cd9e1109f5222e904363e838501db2aeca9f40c0d41884079a4061510aea2afc985d00b1c55221d818760c91a441527cc78f505a0d22025717e025717021234883b0d96a44ae0553602533495efe143c3203370a64a0a9bc79993a19348a38515551107d250d0287d0f80c3d065735aec193e9b4147d78a54f21901450fabd0f51a5442194103b07b6d4aedc2210c9b8558b1a61a19abf0a6623ee451448bea54dc5b231109))
(br 101
(k 8 15 0x1ea677248b424eb82853c72485a9b9d02feae96998359deb15a090f4983fdeb8ae3715b34dfa838510f0f81e260ae75365a07b0a9309a443c24ed1925174dab6145b43e0937f426063e81e1a5b2a81222cdb2a0f0640515725521c1805f4a04ab6a778f41e07bea2ab9d2490e81a1626c12dafa035b42fd95034922255255f117064320416195f9f526067bc19070f8de061a7501c92230284a88490d007020721925d4095b0240e43409254406838f55d14074590d04190fa125d750297a01c362d4401c64a2053a8ffe54dc732d94cbe1155a3)
(br 91
(k 8 14 0x758122685025d73a6987ccc0ffc7e3a984ffe1e130761e9d2d350bf606a1fdabb0b574846d036099687865742d43db4328e2cc3c242dbb37050a2093fd81e6507f47a61bb0317403478bb0f572a51e5a2604cb4cc135d87c660cc3d766a19144b4040f0184a984a268b95c12c1d74dc3e29a081e8a1cc2e2204818fdd4190f875070480c3cfa2391e6e570487c2e226654aa82eaecdc063d20b687c145532c3c6d238c87d468c252a466085b4753b87869847f6a1b7adee571700d255d01eba2eb5030040aa0d250f5d519345d4c0f021473b2481a28cec0fb331d676497525074c8096987c02810d064fa660cc35540d6b53455f)
(k 9 20 0x422982434665295836859bd537e0975038af485d2bada958302627c834edd21b044bab10dda8da2d159d41a0dc92ba1f2752c496589f236e90103fa966aeaec0d1f0eed5bc94369da7406ead24c2ae9d4ec043aca637851a9db7c1805fd38abfc7fa7521325097d0a6761b1f8346880b2292674a61a3f3b4d035bc2e62c94268c6d0480b17e9d41316430fc3334c262d5a757d0da83258fe2e8c1fecb5760d1f8244d5c4de88b47a090d8236ba3844ea8ba35101e333b07626faa30588a1a430081a79058213c86416bb2a02e1486fa22d183b109f4128a17378760266008fc12264a04838a9a743635748243d7438969990c269bc12190da3370167dad0041a248fc4a17c132a831291b6c59520fe8844cb6ae2a46a2d130481195fbc347f46a3c63287ca2092e83b58a4c27ae0907ff2989b848e098f0f1c404a99f40e3d515c82fda5d777a6e172ed960914412e21f9512a710f0ca0d74b6254320941a2972049a242e2d73712b06e1516da3051769d4b92914125caed064322de8227a16c94128300b6502c653aba45a18b8223d2153207118c80f2e8a1eddca8115d0340b72095d8958f419ac11368144a12029565d168c0903c3e6b049fec30da83fa3dbb7d12685048799409bb0ffe26b288c34c5a9b2a3204bed19b88b089d4aa0fb0f8240a36825f5440c0d1d66e33010655c6a2e9c6741a87848fc3535cdce9bb0496c1d5c96cd6370105012515d86818aa1b57412510d073491b864341c7e03eca25d1eaecaa5b05a341))))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000001000000400008004010000000000000000000000001, 0x105101101455d5549000000010000000000000000000) :=
(br 102
(k 7 14 0x6184c9e41d34b45b3573014026107f6053ab34d5fd4602c08c6f1254c60a3d2e8ba2a0b92e899d4041c0f93994da0a09814353c318026d072fd80f898141a0e0082dfd3c4f118f454b5863202834ba0089f6a34a97fc71868144fe6ad01fb56804145cf1a54afb13ed4aa328d73dec30d2302ff0287404662a4643e0640434664613004610d01f1d34b41cc023246817baf)
(br 156
(k 9 20 0xe4f1be47fd234885985a61d02caa067b3ac9aa315a3934caa8d1e0502fac1c555281cd2061a40a83066730b3fe874072a4a320193e4d1f0ba4f0107f2eb06814b46f118b4064304a550600a0c947c2c0e56c2a370d808021a094cc490d218860366aaca8b627d2b321b4612a7cb60a325884ce6f20583a5b5d829541d79099384a8c87404aa3c86aed5d041d864aa02408ec344ebcc7c4c1f0501aeb3ac8c71d3028c8f665788fcf8190da3b901fea3ca634a3c823bc149654641e08c65ec2aaec2c720601bc8080120882b6320f12a152092b28bb458ffa16130e819984fa540e324ac082871298943632953b2940f9309e41f2bce894363b010993a2902731d8b307ece62763bd85b4c323da44aa3902c721973698698ef500d415b1dc88b6322301619372d33204e66506a645a271321014271299838d69398ccfd27ec7169869183e1918d55ec1f0c819273bc048c1f12c886632858190b2b868e6428e132d08c321303c3)
(br 144
(k 9 19 0x1180c24b9b481cfe1391406be38a04e6399c40c6a5d924e2351520cde7124b49f8770c8e51ec717d461935388167102a87de3923070db6a0f058dda429e18375a0d96a44b31a42c058b4eec729a1924765fd277ac8dcc349d0d894a5218f2a64bb4a8c3b3799075c71ce992ca7020a3f80e3f826ec1bec7fa5a6a07f0fb3298a75a6a01c3fd3c87969187f13cfe6902838952e6e18d94425b05fe0d253ac1d0432a7dc2466945190cd75c34b82c31eb446ea0d1fcd47f69455f0542d97c8f0d7261a085fd4bb4b8808a6cd13e4073f03c3e25ae5b425a9a0435cc3718aad66b1c1cd2c318c248c1917c3f959d6a453c29928bf65b2f87c0e5a021c5cc0c370530c2303f6acc0a72019533aa941c9e0dc3da45fc30281ec31f019b00e2329a5cfc011b828beb5229c98604828e40c9c4c6d2f8644caf96c0ed2008280cc74c834e601598164c299338f369d019689e21619c4a359b344fb6192819633a8ec0d5192804011b5f19a5f1fe9d4e20600b0c2f815661e1203931c40227d864b74c1ff89f69d038df63faecbecd1fe9a87f3559a6c354e93a7113a710b1c818562c3f733b1d6321d88ad33b8a8fcd434354b8e43b9fecd373a49050fe3f4b9cc7fa490d5373a0852e327504a4c7f271010867587fa6fff78023fc338ce969181e59bcc3cc8a16fe99355b66837861ff48c054cbcd9a232d9133)
(k 8 17 0x750e9284a5b270824a373307c12034663e09e30280406da8c6491e23d4fd84808cc573199fa8e5fb004f6630f0e613252bea8710284cec7597ec268048c261a05190c61d19792d070e604c1bda5a7b3a9181a3902ad81a0102a040b408e6f25a3abdf78ea4b38984160e0021093c3e4775237b14ce2814d8475ded1e96878821d19fa2187c3c5a7490d6c8cd41f09acc0291ccba609968cb66463386042b50f075c84601dd4f202551a84da386be01c07ca66a7b0b0397f0c5b12b0caa128dc14530fe4f2133a984751f0583ca808ea550287a7b04864f2251d954090c8ec1654be4e17c2c7600e02270b1d8070b09d760a2f91fd8eaafb33004ea050645a014880a1535c347014e5fc7303b248e48c121a0e273f80d04b4c1c327f33a3))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000400008004010000001000000000000000001, 0x115101101455d5549000000010000000000000000000) :=
(br 156
(br 92
(k 4 7 0xa9723918223b035892e3b08824be6321)
(br 88
(k 7 15 0xc80c0337e9ce01814f25b1d81c1f67789406d2021a40e32510bf606e601c0aef128c83aa24e1dedb96030c8480a6900a0eef190cd7c068e7396c8601f22f96a8bec1d954943a4313c6a8c97008647740874324778d4afda47b5197c3200866a41c7c971a47c0086954becf04806050481d1c0c809cc4e3f52c35d)
(k 9 20 0x430496c34260348c361304998a20920c125d2d859849608c646665370106676130dc3e17308644a022186b981f57008450d0098c94a20901a326e8e024ecda1d868465f0b667c9085f2331825b44c440ec2f0a6e25024850484c4d09e38bf5441b1f0102436218ecae3706d8cf6ca128f81a330880442a28e1e12c6d2206cc64a5b2d06ca25d190487c0ca2822c28583a510f8c85d193287de49415897bd720ca2b580b359e494566e20d443e0ff4ac45c0419918321f631c96c9c143f8ceac863f9383a27515c81d22999521fdfb8ac00aa4657fbc614082c3a11cbad80ce584cda168644525d24a088cca21d0a21608c2ca2320754432224a6ed205d62510486cd62b1290c34535faa812b61306cba1941846126622c3a0e9b9ac3e4a2b0752eb61230a2d510c87c5c0406d3af201390242c177581c640b5faa8168304846431c42e3933758c86b9805588ccaa32510f93a09062735aacc60040d089aee48e4a273b03e52ee9134122ec78a681550470490404cc3b3591c27ca290c2d23e8d34348c6411b1a0caa31a0c1f13aff6534237398cda120683187c04e75223251b5ce094187c0fd1103f929888ee744d441101aba4ae30762e973494407da29ac2b270123b28181327d84402128040cb2938842267c81a8f66198ac020c75aa502ae8c82ff2f80cf60b11c04332e4602804221189df8f6131bc3)))
(k 6 12 0x1e2ba13598c8d4098f8141e0796a4f3c8b00825010f0884e0f89d743213c35f209442887864828b17e6e8c2f84c6a090130c824e47518e4c3117f))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000001000400008004010000000000000000000000001, 0x115101101455d5549000000011000000000000000000) :=
(br 102
(k 8 18 0x43fd0327204cba6e1f0dd2c4a17010dc761d8dd7202178be3034850c88363308ac1c25f083c3ef612d8c3eba02174361b160f98c2351134f003162a97c4c0380916530d196530d098d918a8194f3bc57043906a043386174ec3c80e7901c3c3a028b4d1b5e8194f0ae0b0c3894c83930100cb8809c8761f0d5d2333304531d2285c142b6084c41a8c4ac60942ef21fb050394d190da780e3582944038607f0d822a4e3186c855486c32c147af83b0684efd521b2d3dd529d5511)
(br 96
(k 8 16 0x1ee32b165b04261b0d1ecf2723c9bc391ec1c358ffdbe743f9dcaa53429e6e4946f0561522288548dc4257083a0b3cbd8e212cccf24a5a6e075ec965f1b010631300d26510c918849fa0b6691089b190cae5503ee90697d2e55b91e42e85370d8083f5c2c1110f601150d8154b919ed8c7b51016ba320c6ba4606008f89d4b86442babe18c2c432234eff051c23318650fe98dc21187e47c018c8843eba16e5b04510f898011691a6c47150465c36195f27)
(br 88
(k 8 15 0x3ea443469010893eaa002ef56a680eca320480ccabb2ea7df40381464120b5fd19b92215c7f91d97a05a903cf8c906fa00d52327d5f07316113e8047d1401bc4797af2af40e0163cab5232bf0090d1680d8d3e5d7d04e3cd48cd1a08e7138349bcdf23b0107dcc2c6fd9dc340c2502f780a0d2b3ac4fd84e0647518b4cc0a8305fa3e190ec122b02a1838770d1d814d62abd80f060cc0a0e3e1be483224080a76577a7d51)
(br 56
(k 8 18 0x1d8762881c51410b1c80e5602086451ba8decba289df1832bf4f0ee32d23ac5151a68ca09c6533d8ee7b730ecf25710cc8a8682fa99d8023a1d908980f513d865511906576971d0511f3e0e68d343912627d95e3c34560ca3876197348c2906650f8050682a8b652887864dc0571a4442825a1d8657c1da14325d1087c2c3b159c8020a12662985a190254404079443e2a910c8688a20d44da5a2f84898881116aad621e5f419edaa212880d548ff5c6210e1230f17fb55079603814240520bbc28d59ac3c7c0a996143e0dcf23a810b52222a2211363)
(br 84
(k 9 20 0x2575e581f97b1680a2c2e471542e199ec0385cb4f61a55d92b44c7c35b29b255278f8c8024713c0e551f2b04c0fd23b4c3e0285c092b917d0121b0f8280c3592cfaca1d647cb02dec5a779ec4fd4f1b0f00a1e9f11c3fa6d09014d204be9041f0603014c8d6410e4adcc22008644170e58062b0a8ec830df20aa3038ac2d3b4d6d4990a037d28cae4703ec02ea9261fd36be849988e0580447cb4d0640b0cb9a2dec418cc063241c88edb4fa1a3d80cd527968853e6503cda088340c07f64c25f4362646329b49e3ac0546550fe9f447008050bf404e7aa39817eb54040d73232d005ce4f7b088794d1683ff1d841d51e43fd6a91b5d34f625cf23fd2d3e8081fe96b98472c3c05a2c8b23d502d4607241010e42fd20c5b693db3aa6c95fa8b0f4d017e87e5c98182fd7380b0d0e8ac8fd739697e0628c8c640691b9dec7c3c8fabf3c86c7c06248e808f2070d9f41ae6168d2a942878280e3786dde8d328f8849c0f3489cda009540f0d0dc9c0dca1b11132ac0280c0fd0bf75426095563fb03f5f456abf41fb0dcde0107ecd7af16358de6b17eb98443c00c83aa133e841d5099f796adb47383f7aae922c3fb1a03c22411fa30963)
(br 150
(k 7 12 0x118c82c17f72980c91bd97412f206caef2f70b94c54340d2b0e2720b0ed2e5d630d846630908c2341a458c230d8b80b0b91884dd1ccc2b96cf2462d03fd534985c34aa2203763052787c062b230a62d828ac3617239f27)
(br 81
(k 8 16 0x3581a1606c64ca1f0bcf84ea445ae27f0ff5f463358065b710b08c365b2a9dcc633d6244130a1f4f9221304be89f03a6aecae1942c8c2e7d155c63cf34f934360919330e4c6171181b8504be8a54ef49542c32a6098fa1c456fa1b390c8eee9298dc2c04aa0c95456131542c711082c1ccc1506412fa3c9dc13235d8d94c1b3e8644886c8dc4041b0c974210f8a8fa12661a04812390d3281a1f5881f2970d87b1c58130b8640363ab4831994cc3d6550b010ccf2210c9542672174672202d346c46151f47d33758c869c62507c0c0142816064b7d637300fdf785d62bb1b3289f093287c5a037d27)
(k 9 19 0x10d064f2b9ac34aa00e76192506c0601cec9454d614de4c2ae0209442917d0d8797d0d86954441d86e143e090749941e4a9e695d2752e26719a5220f097d632ec56244beda34c94d69d3ac565a91418785f8d1f5d02a054d0c8d80615006915d74b84aebb27a0c3c129ad061e2d0fbe86c8c5d8028e51d76834d05436ca91850be8e6f27a0d22fa1f0f630910f87a3e44e1b0461ba931a0c8448d8a7436c21986c1da45f4461b0d004154caa2606cc6850982c1c0a038146379408a82a0f1cc4e373ef62e25d3a26bf1a416e54287562bff118c8e854884891098e456fa7b122fa7b26886c4089184c714f0289d33022da9e052d109d80b0293df65c028053a463580a0681442665afa7913c260261a052d7d109d83f901aba9323108131198df4b4aa222a1ef2c426d3e8f65a5da2c0a9a3600e198458cd60cc56c60535c291b95f4243c2303605588022a966b851360c3e8160c267c1b0a846910d8261558b4d22477d00a761b09a4614f6c64f017c86d3c8c1da4435960abe89feba9605cba9e056b65022c6154884cca044ca46bf044110f130ac25f4025f4ca473e061f5b49fb489949a1b049ec1ff168c9b81708c3663d9098fab14b8287827fdf4368f90c94c541fd7df432d203054be01808794e84a2afa01da42ac61b132a888550d9c80e792a88cc8011592a0c3fa39a644151b071a69d824361f8507fa495dbea458c150e4c67d0d15812190503c5315018ca1505865a4048ccc3180d7603aeaf814098f8143203650723b230714723155d91f61b9f2745))))))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000400008004010000000000000000000000001, 0x115111101455d5549000000011000000000000000000) :=
(br 144
(br 92
(k 8 17 0x498248a3a8340e143a43d833a3f1d9a6410928c0d19cc8b40cfe6a1ac88142e96875159141c2b2981c28073a8ac021e278860c1fc04561ebac11fc244299816ea02dd49f22b0335bf039f68ff5663d0f4f96a5f208358d6583b17d87e2b351bf522cb6d27c83f0702c1ae8370acea3db520838ea1b9d6cc220600c825677050144f98c8e5f6d03fbc0f3d330021e5f3515092306e1e090d4186ccfcb4734c8e2453f1e84a1263230b51b894c61e0ff994be461cadb66232d15071146e24dd21e4600d2541b68f43d3f6606218e61a39410790fe6cddab10d8388c069e0513)
(br 88
(k 6 12 0x12d6a4f2f867c4914ba356606a752ebf86510d4248304986b513e49e0ff47e11279a835c31f41826fcd3a95d09c22089a94722050ac2708af8e62d089a86a1291ed63)
(br 98
(k 9 16 0x7f6902d1878ba0898d3fe2511fc111982609e29bd567ff072ac421b1fde7bc010686e5d35d99583fb689e8e6c61e03444e6a301185d1b303352a49d0c809cc056d27f01519d7adc4074fe02a32b089a9223513004061302c98e22b13eda6930ad32158e5c432d205845fc3f878a8320ca39de0b27053309d730c9a9c42639878321317f85286405c46a0147fa1c8d4bf29966998feefa61a5c4028ecccf346014943c27220281fd1e87f6479f930e2058bfa052287a986407770260e0535c5ed04207130ca8c560c8ac05b98d602110f3504c5605771cc013ab48392b3b8288e37151ccea06676646349fc128d5744e634f81d6cc3ba925147daae6307094d663530f3fe980c0b0084a5aab87972111d42766060b62227133a8a6635c808a82ae30182b26b57f0cc5683088fe634520caf721984402250f69235f)
(br 198
(k 8 16 0x2b2cc0422460bfa77235fa6cc6050443b61aeb9ca21dfb566d203b18141fa2632c3fd235fbb45aa3015b98ec221a460551bbc280d0291803cd96b840ab0cd2226337bb8c70384605edc554bc898f8068151c22511dd670a464da144e0c23868146f27fd6613e4e299399e5064e26ceeb3ad119e4444c0c0e33a771c4ee0fb13ec1da441faba1e07d987c8c31a8c8e378fa0c0151c3f2c7915a46cc8c631a70ca218c1c0a1e265ae506f4b9b20d362b23033304591494c676e90f08f0ce313871073f8787c5422ea92e2b7487b0da42106c0f1100822108095cc62a1d8549c1c70b0c43eb233a665a41103135f)
(br 158
(br 176
(k 8 16 0x1451a8b31b28b9654f97ec15c34dc920701ced660dd8e539d25c84d5361e028e4760703cc7c3064e80e03791c55203eb03419a94881e1f41f6a9b99d60ffb0d3e1a42a6365e118c7fd1e552691a96a6c3cc33143c91651c5525a3e02d4f34b683c18a6b314d661e2d0311076038b2a4fc0a4eb1d06031a88cc876010710761b280cdc749fb7817228187902d9969a53f060f85113ec2232ca83392730cd2e1418765307034e2394e94cae22278541100f490c724e0342336a9995f)
(k 9 18 0xbeed0f18fd65f19cd85feb0cd48094e31e510d865b57fda9e17ec1ebf0ec6e21976fc1fac50116ff88411c7eb004ce6cb4bf354010d9b26c26c7c1fbda0112541d69dae87828df8780f06ca2db53da9e1c805043d0738a3ee5168d4be2f86f1bac4043c333786067b4ba277b4bb56175ae1e6e03c3fdaae07c44be3f8f2ac360d846a4d4554c58b684e8f0dc47d683808e64b2fb7902991ba75866a0fd0fd2e5a894549901c4b36a91f0fd2f06bad206e3bad353b4221fc8046ec7791e5dcc71a9e4cecc9b0dcb40c49488d4f56900e1e6e064753a3f0b53ef2a62e86fc3060d7b4ba174b4cad11f019625d4fc193828759e4a99b014c834ee0e3946a654f1875bda2d0acaff1c4935a568d53c3527cd481a2b41d3a19069c4066d4c1a9b49ee606778920e72108f5491ff53a1903a993a3903bc8d4eb2980ef26e0a13c8ac365018ca28b0c1fa32b78f8caba01ea536990292c07064e14c42713b9689f201c3da43f62b94532d1ae185dad76817c32dcda78f3660425a73139e41c0dcba1e1fad3ca98011db0c3ecc540f968a9598783fa6a06227fb022730f1383fe2fa7a447148864916d32caf96ba2c5fb065b53fb408d68076507fcbf6c3044a6991f8a6c39119825532d94a0d4583869532d9bc0edac52d0f005d203f7aaa202e2916ca40844a69d62a7ec3f52834dee162878f80e3480e02db0613fe224c8a622052d0301ccd0ba2c4b08a2a99329d3325c224ff9bc0d7c029b482012d2f85ade01995c26e2d57c5a0583279b63))
(k 9 21 0x3493ec42b2104715b103c28050d93c42d1b11e9a8ae010338b5f1a8153c3a8091c668515dce47279aa8c1fa1e2f8824f350d4279a9dac43551d1830acf2042ea057712e3b0506959a9fec13a662b069cd948c22067eb6997b42b51804ca4f9234f1698a3b8bf22feab453c59d02c7fa00888fc320560385d3cddb6a4028daac028daac1fa61a3b14237e0ceac7e110fc2a4f2ac1fa5ab0d1cad11230ac17ca7a0423524f9350fe9e1fe6d7f868b4b89b070b04f25b683d481a0a8ead316c330d1c2b27b55f02b011dc6669039f81ab91cc5612b7ae5b4ec069d63306ae4b602e23b9c552e62a4602804661fe747e0e5b159a86c004660b25172290c4f1b748fcd27f3594a088045c0106a2800c28d4428e1b27998a86649089161169045fed57c011d403a61bfe2fb0d9ac9ec310c366b450f11761929ac08a38ac2a9839808aa5c366a9117d2e912d8ada40da5cd5460457cedfc0b7e1e17c042227f88401139bc2722c5b280a6f2e4d64f37817748381586021527c8780f618380a0ffc7e0e6a03c6a0e0548d18645a05834220523c51f064549aa913b2086536692441ffb3019b89d8fc1c324f9235f8660cc1c8c33bfa306305078fc5c191083c7e0e39c2e214fef350389d8fc3235118b9141c8b695f6d06e1b8ef8f541183a44d21eb36be973fa440b7e1e9f47835d))))))
(k 7 15 0x51ed4c0381405dc0649c2a0a0f279ccd6a40f0c873072c63ab9a2c3c1cfef74607c7323844658aba0107e180e7f9318a0f91a8343217ec5ac32e80d3a865cc4e051fcf130ea073f8ac3c24010ad46cf3302e630f4f93d9eea3a8ac02cf4f82239157f09946cf0984ed76799827364d5307d8ae107ba65cdecfc7211b3c35f))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000010000400008004001000000000000000000000001, 0x100000101455d5549010000000000000000000000000) :=
(br 156
(br 84
(k 7 12 0x17e2305642dfa44b754b315d427d5896e5856070023a295d0d8f8cb936083c425e59b245e9be102a2b231bc02d5558ac1dd1fa026f1591a44212f5d0876517eb57040c4886ab43a0508c445e0e8455b2642aec5e23cf09)
(br 102
(k 6 10 0x1be40e2515d6c1b0a8f82f85bb11044522b0ebc85e2daec46041b308bcae068bc09851119)
(br 92
(k 7 14 0x61090d8d31b6580d7e5a9b508037940b280607899d12d3cc52037947a069c150e82fb0fcb84244b80a3d7614090290d02968269c360a4374e918d1265d015f01be85e035906c2f0a50a77650b0020fd8a4b5e40bd95220f2d42c08b2851d214eeeb48be8bfc2f068429f43d4c332da0486e2018bcdc54198bc051e032f824faee5511)
(k 9 24 0xba172d83fc96554fa53059bc34592042e1f0ab9c064856436f21a06c2e4a210506ee72b868142d1fa708433293082e091517a3e8607de4fa09e90523e216582414aa8201f29687588144b4bac42af8ac5050e1621cf2e70b5054eb10d028bae81e87048212504d8c6a3806290d96c6176874bcd1aba5919448b242870df38ba590383cbf6216562bb826a83d625d0902d8e5d2302c32d3065658243854d60b5d04a0807f31e2d038c8241feed0d83646f21a01fb0a230241f2daac3f6522105dd16c0e16cb415825701cb61b90c0ec2160156d9b022250e97165042c0c06bb93f2a519232211182cde065f6b0c215029bfc16b13757e00c0e32ba09413b8b8468f2cb04163a5e12a1fd111975228e3b6044679dd0f21085e9d1d020a2f0e958c2309ba94aa0b666c2032512e892ea1c0dac5e217440f04b0b05f417f8c20303e4aa163a0fa134a1d02c821d770614386c7874545c15c8ddb4e094eb04b20ba75d2067d0ebc80842b10f88d0edd17846791796c790b83fd4997d3ab853153084a1545066a62f30f482a973bc2e5a2f069b8f23b97b58081a2f508b49b7700c164eb0825613b996061280c5e2b4fe71e05c15f70c99aa60a87fb3a6637f89b5d2fc785b50e680c0d29a04571d542530834533880c2e0710e3e2537358a8023a068c85e69770901247f13b837f81b1de2aa3740cb60651fc40e76bb9783e0906954c9031791c15dd01c111))))
(br 162
(k 8 14 0xaa871286b33dd22fd150420887bc47a3ff3e83494551eaea7d12b5a28086921834b178bb50aaa4a258e255b52c5030e4315470440af7034ea976f25cd4c4009d5ee97550a462d24b81c1a812b4449740acb0803e41a19f75d4b908ae08835eeaa03fdeed218ad487041fe880e256c97f20ff6782a43378aa0d0b8784a936cb440cd7315d9bdd0141a0b9d43a110b63d54f73280e47d083fc5ac20660fc84b0afcba2e80d039e81f97129848bfb5370a009142b06b081f92e91c47588491aad31ed7dbb)
(br 102
(k 6 13 0x222f0248d5a146855b762b59a850ffc6d12258bcef3a17a14bf20085e038e8a72c2f0d8135ac3eece01d9c4736179940b40cd865641137eb4015b2d)
(br 164
(k 7 15 0x1d17e4a64501149bcb3470d82207844020e984426527404224f90dae9a86b0d6c2351b1e83dd72101238f8cd03808444708d381bc42963d528fd74a202471fc11ea0515c9aec1f111ab04a2060743c6b0f9e80c00c2a45260f5d0221e2ff80d44d15380c910223b420393bb0903689a72d84d1e8121c36c1358cc874ba18580a81609f824c51131)
(br 92
(k 9 17 0x11e794e86fdcf72e946044385ea25f90d83623218a5cc870d85ea229f50771eb9818a5eb3a811ad0e232b8a4a728a0cb8585d098c4369df74ba0414751d4bca2a137c468f179be7517b2f442f510b3f06226052ab7d22013a8263a05fce3cf302c4c75319724c1628c881fe4b9afa801288c42d9aa646a15960b94d74a303360584c7e110382247196472d052741c3c0b32826228f0d51c0c448fc074780c41a732ec83fe261681ffe6d33106e0e12088343f01c0406110976acd3161a11943629238bf2e8086c8e0dc02160d239a87853838148e1e12048884729c04261f420981c1b0e8af1405838148f2eb4c6a97220681a6a130d837e75a4b8743609c8d098f6be82febdc5ec2792a831008248afa3a94d5c5fda9b32cae0d4138e9d1694c080669aa84c6e2f0c47dc517f6a6c2d10462aa3729c785a16aa94c2d7181050d40257028741c09a98bce22d3f01e4711df6cc148f40e010f007b4a69b350020e986ce4c065e2d0b59)
(br 84
(k 8 17 0x69a14351f23b7c9d1a9e4462b0a8fc5a8ef3783f63c2a060bf20b216ca147727c87808438940c9fa191109f21b475d08ccb0f80c03ef2600c4708864064f90bf21fcaac561f355d49d69ae15568163f2744a0a02018065c9865d62cd27e86444151bf43e03dd130cb2368b7c13e48577dc1590c087a3fccb855f7058f3f7171582f021f92f0d40f1f87c1fffa8091d220b91348818091ef40054c4c8fbe199b184331b81d22021286d75262c4521b49e982fd0f0d4851aab74f04263e1e4021e070901f0a910c8758f4043c4d26039b7d)
(k 9 17 0x5d0e373d494cd2dbea4c6b0b82ca15b02c2e2fd015212d0440af149ad81c7c2c94cb40e6a3344cb2d31a90a350705a7d42a9d688c3c5c8a8172e05855d2f7f50154c358aa82250b0eac818080a435686e9520ad87a411709447c832011f9f4742d1134c5d9fa65f1499aed16596a2a41015640c5996a4cb2c51a88c59031ce5a2e1e8e3a83b5a21df461f3599656c4614c4c0ff02d0e3f7d171e9e2bd68ae4b2060f65ca68129c1e03593507e817b9f4b40eb3499647b83c07ce410d094b6190b9652669be82a388243904b2061f118420b018bb7988c2159f902c16995408aa84de4b62b0bfa27c8265df70d2905c7a21334f22a310ab32068a86c15618503db23fc8163f0aa260b0d790161fb0da256c1ff42068814c8584433194baa85d1b438ccea130aa135d2fca5e3c970c8321b0d6f1eeaf95081fef54b80818cd110c87e2fc86400aebb8b96c06f9c094a3f308581613972f1a58e348358fee008349d04c1a86370db9826358dc620f906fa85819058ffe5c8cc9488890366ab4039729899926689a44a10c94c5c08e882c03ff44c56e34cd19a4403f3006ba5b16c1fecd13212464e6c2f01b442a94814660c96c17e62f1740ddba6688c4f20c82c0e0cbc83fd26c501908320f668320c8a46242b60dcde0ff2e8041e0e1052a160523865078c74c26215d039b59dd)))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000100400008004001000000000000000000000001, 0x100100101455d5549010000000000000000000000000) :=
(br 156
(k 9 18 0xc3921b0b1c9e61b06de60fd118c6f34687c37c222489647204636a21581c2a171f05c3e15a70106cd50d85c0f366707f39219ca20fd56993c212038aa69e11f15abb6711b242b4e22f62466c4b9d044a4b216c5b0b80888a82e3e5a051ad11c911a440082201870f34654ad009cd8c29954c22212808791125896020b4466c46c60fd130243f4e00ac81807cc38771b05c008885d9dc2651d03af6a3620e8f6090e8d93a3d8246eec372b6b004c20d8e812a24a0886b4394c464c2988a3dec0bbd834b6bb81048a81279d686c0c5ca04e41ab25e1443ef50b1c85c5aa711aa70490c2c94bb0b89472d62f0ad7d409c9640c129ac0cf6129486d4e0d8363e0f96a9d2c5e22008e23d89406a62200c865b117921cbc2e55f6225b8115270a54a02c6d3611770374e590f94e148fbda5825c6aec3f2f13e87c3d97a8d891a1b2885d4e7d0482e2d28964123e2a33b44ca1f2c81a3806b10367d0a87c245aa701a38ce1b074d6034ac6b648715824568eaf7254451152f007514f92c068e2f088025b1527c1)
(k 9 19 0x1e3e0790256b142c7ef6004264fd0bf48e4a5acf053235693802448e27e4e5a0607b29119f86c23011ec2615272396836508acb5aa1ed622e936a8981ff16a4cf7821a89fbc1071f02e3a1b08b059e5e2b4a17b608bc5fa1f1380e610ebea3427b4117b82c0b2b58411150f8223f030fc110f0f938987e0b23e08110f2fb3026a10d87fa8f616982c1217e409c7478fe2fce682f14018c4163f0030f1882d2cf44c1246ad061131aab43b1b225088e4ca72391403cb046a131018bf4c16d912c121e53a943a40848bcd6431fd422f0d4123aaa0a41a010f4b034aa621546272063f09c0e01188bcf5933b84f5a05bfb09eac8ca9300c7e0b11ca5cc288585406660a42c2a03270fcbc0b0102c1aa10187e1fa844cc48e1842c9c5e7a059f5e6811b2d0fc062a8fc3f01628ea0495728582585a04f405808748e81a70ca3a062ff0ff6010f7ea812c862a6290b164167e5a07404a39e2888cddd8088e86c088c41e033d3548848051a9b06a27110ac22070103501938fc03ae471f198e9475387f3e63822590c7f792d8e4610d96c4fb311e42b8f7ae36c1070d54c060200ab4b639074127aa755a1fcbd8380ccc6b2e4b63a0741c6d82032f03f97ba7406660ff53acd1280cbc5729009f8c2291159a3a008fa8a296b27452ae138d4fe3ca98bc2c0751c86293d074941856a02393d4b070187b52978a4027f76b207207ff0eb51109448043ea702c723328b08a4f45102212a75894543aead1b1383f36144bc4ea7c11821b0b59cf67))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000001000400008004001000000000000000000000001, 0x104505101455d5549050014000000000000000000000) :=
(br 84
(k 9 18 0x26710723a1509985ec613d968c22d11ae8c2120783a0fd338ce09e13bca641f51e42520b395818e3ef0b80c4b0af08f82e9b0daec0999caa650b7b1687b1b1f184244b23ecca454d8040c018cd320fd1580400818852c520044cf62a050727344aa237081d1fcbd4aa135e808d5132ab1813ef0b8f83a150041ce500f6313ab7a9f41fae1030cc250d88927058040c559390de44c030361ff83e44c8cb401478aec26b14846676481a3424013088436008199f2e104868897e1184621c907eb84e1384037af50367256f61589cba0bf44f8e098381a06c389602110049c1fa42f0818061b3d8360314a58367b15017ebd97596c42b2af08f8251d08b8c2e1af1d3ee30346848c90087c36fa555e95c5511158cb09818441e1a5ae6004ffb87318aa3084d587ccb1505536bab1174851c550889416308085a2fe4ff61fec01230887f40107eec8aa010888c150087e47c2b8454b1e07fb118b9bd56391587818c90f6111e390f2102703efbcf6370f15130ac07ef1284f8addc8d920639c860d1584cff6c213ba25c7200895dded4a04402ce5504593622606ecc990b1dc44a50dc8c4c84448885c42109ba275d8843c4c01114964c542307ec09abfc6c1b1dc04572e3a2cc843aba00a4abb6b0903a67e92e81c2364b2c242621032f)
(br 76
(k 9 21 0x961be55441331b868361f4380c1272051ec4b138bc12a5393a42f049cb094a06ce0ab0a4725259041be45cb64e6f1b8413fa1c5c5dfa9050cde7aa5cdc0c1f21f1ce6128143f607290dd4a43066370d8bfa80ff09bf92d84952985c3e02eab32062f30d5858522f016520a4aa0d0b99d50041a19c124337cb1d84534a03e5a17338da5ab80a034c8177f2187f1b4b8a45fe31a3cdf32165701636290d790ee1a27028cc430068627349854c2c29258365e0254c5e552dccabc0840bccb21a890581402ee03e412992a9dc4782c5d021a409c8188fd13ece652d504e2f0bc1a77730b4082e72c2d66495a171f184961ec6c7c9909c7178e777872b62e55c6e5382667542777aec2e96366f905c970dcc894c24b12c4a090117838ba093241c0c2f069320106918872ddda2402371b7711034a67b099040709b080205791746e23fd1f2891555c3c89c0eb63e04c5cae0f9be54c3d96c5ddc445704cf62f04caa6f93b8882e572c868160440868140687f486552ed74443ed62a3595c132a8881e722da5c4395c1fb8e018fe162b0283d280a0d098bc13158bcce060cc152e09a7c441a912301a5eb2ee03f426e5058b21a098344433052ea58f60d0340b023d8e41af21be42e1f0bd26135b111521)
(br 146
(k 9 16 0x9d588959c5c072dac40b8de1ddc4427e44404dd8aeac4e2b92c0817086166f2a1b1c8161b4100f8e5b1c938c61b20809570b86c1b574a06a05dd84039280f0e0d9387f92081c2c11139c86e1fb0b9670583972611596f1c15e3c0d281b9282e725b67068251b8104a17890686c6e22ee4208444eea5024ee27e54e377607ec360da7402ee891715b5992971086c022e6b4b939cbb18363bcb975049f40a5c727305825ac08ae59ce71b8841e9f03f6aff1b1fed2f0e2d80439b95915a23159af1cbb59891d09d0e5b2544a63770241184a26942c5d098b8c65d6b0370a421acbbe22103e4837d59120fb6325dac632ea5e1c7403fdbfa50b3b804010858d763ab206208eb1986e4872071d027e91c1f6c62105c129729a748639870246c5b271101a1d8f1157289115eb5809d68aa53250388403b288674b622308b9655c1fe4b4f6034aec6088e61f2453108d81ab1478e436bb2ce35ac6b278115)
(br 178
(k 8 13 0x252a81cc24e9652e4b210b8e255098d85430954b6162b9912dea1c87133bbb2439c7104fe55749ad7f73e3a0240fb2583c2616c20e4bfb308e8a8085b3c81cee59384567717390b636251480f0f83f44ca5eb3b858561307867c899dc2c85cc6364824794381215433483f93186c124e0fd3858e09b9c13bb0f83f4b6aa06c4a961b8a63907e8e807e898a8090e6b128d2150d8057626477711)
(br 186
(k 8 17 0x1f20216c909ca40d61003a6c911861270a93a02271a00966c40b0149c840b204290b2706c561758974047c0d858f20b8942c044e0606679019858c4caa2195674230277e238d5887c0649fb9e4bf749addc36020844bd10098c4c1b552043f900954549c440283456790582125bb83f60b27cc6afc1190b54232ecb0be43646836eef16880da357e5d0d11bbbc4869c77104f24281175120d0361c36165f9f436069181fe22063448564210dc2201a71f47)
(k 9 19 0x17442bf0f80d2302d64fa670301a0f99eb754ee610a84807cdf846b33ea9c6d226109831b08c23b621dd922e570d87494c90da943ad601d84821b439ac542438496f5e7378585495208b8de198b8547f1d8701faf5709043a8f1740fb438b823eb2c8ade444a752e0f97ab3b58180481fa13851d00b9332a0a1c8a060d874170e83f5ac0e85cfa0fd238a86eba3e02599f51a4aaec467d1f6446b0bb08a7cc9702c8c3dce6442a89094422607c7512039247851bcf210acc3f92183f9550b3b81c7d1f4ccaa390d158e26f1acde1fc85816071702c0b1342bc8081a010b81fc8587e450a8e06e60182c330b8840da598412160fd13302677883f62942e4a4b10aec2d54528d8540e030106b030b81ce4ac12c2a263e204fa368d09052721c6e2702a4ec6090a6c6090ad0b8858c4a66795b0250cd200c1204d6ea88496152707e87f90e9c4090182a1b27f70cfb66c286d4c036685e740e818ff2ceaa2243678b1c032df08a92f2434677aa3c1b0e9ac35ac42f922a33bb84827fe499c271283f5c20b9fdd30e04b24baf50a955ac0c6b25d38081503a035b34b18843601854421737132a8e30a95a97aa1b1082eaa4e3c50e37153582e1bb106cce961d010c70b8abc4242ffab59f847c5d06ddc96554706705887c43a1c98c1fa060e84a1d0dbb8f5776b258a61315010031200ab4262a7b88f4e5d850d2311))))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000001400008004001000000000000000000000001, 0x100111101455d5549010000000000000000000000000) :=
(br 92
(br 164
(k 8 20 0x708368504cc8fc063303c528d0cc0c4c0a10c2c660918e059bec0f8f1569d128786c16509becad8fe54b6684e8f31819a28d0daf8996a408074b43a944a265d8f31829894a0486c1b31018cc2c1398c0c972c88cc4e55d066315949af82a38628903d7c5ae88c436121880cee08cc58a093d0dc798c44930fe54a668e8b6336101cfe18874946a1fd0ba83aa5318fe96039fd2ec20e86e357c3f984747e1b0c41e7fa116d7dc4041d318f25a9acc44e720d4f43a61012b)
(k 9 20 0xe61f94c660d029685a40bac375a0ccf2ae55b7df988244713804c5149acc5960543a090f024c4527a4612e34145849c3a15130f4274a61d2e2596cf44c366203fc3096c3cf4d61207aca1b130480444d43d0fc02474684c3c22488343f0d968734bc68747a0684c1e5a0ff0248cc68418b2d56270a878bfe4f4f82314816eae7329381412c3d4ce2613104ebd7287a4c241882c34309889c26b66a25b34e20212cc51cf5640b89871039944cc5960c4123f08e691431558acea0d1d6d4750132d1d8475659748647184252f8e713d5f06286ab07a0b1a8d8942a4e0fc6299cd0bfe86668549dacc61d42c1985b349c1a0511f20f43c0ff3f448b22fef49881513bf83ae202960a66a26010c41246a11107b560b9fd5631748dd043086c2c3d0102a588d01a131a3d386a372b90b4e63048096c87a9c67c8dfea6050257c152f8e47f42020d4b25a1b84a3846c41d148e62a39834022204c56720186814223b91e387719a045601350fc1a0981c066201594886a910096856fe04d2ee623804cc0f310744684270fe7a770a9ac009eaff94376a1584d152ebec20f4bb6a118069ab947e053d58ac9751a1e5897405185d4ff6abe0dc14c20d030041f89dd402730fa70fc02b1c3d9a622d4fc0a4e1855c071b9863c444c0697c1e5d53a381a2f9ce3c8e220886cc23729dac07bc010043c476ca34365d0884d7c068a962c8067512918a433529651a0a44a8d0e988444ef239844635a260d4461a8199bf80e4702806114b9d436593988cdc11b98440ad67f770bb3))
(br 88
(k 7 14 0x11da669508f8910500cbe351993e0f80d1c660a4e1a9261b048fab48512885d4e52dab50a2571010e43952a5c9c19734d526108f809587e9101e96d74d53e0ff160415432e0e814ea0dd1c7f3acfd68586f2192d76d4c4531167)
(br 164
(br 155
(k 7 12 0x149ac4a19a366a23ae98c27320d884e4124e8721c90f1879389c8e80a3f88c754a216b128b6f55294af53761010747100474c30a1c8488e06660d814120420387134f8242913ae87879ad1aa74ba028e4370e09b507fe9f2e84c03639731)
(br 90
(k 8 18 0x748e6b0f93281308d4cd4bafafe4050096d1e3d25cbf008be43f33e0d8df3e4087159058385c38b8ed416b73600e1e961105d99a2290d8453e8105a5eb4810521d871b8f4c60b4b0845f24321d2eab1e9be7f14468f51e9f29a06b4b2a106f8703ee3c0fe83fec63d0447e439fc50321c0e2fc93aad08e245f99703b0e1b15cdfa2970fdab357c4c02c6d2cde6b1280b77db84de7a1dc6cb26a098d40c710296a355901a385b7f028962501857e96ed496250fe81b8196c2e3aa525b183a290da789c692e2188206de0181543573f4e628b6a72125cb514894fc9601f2263502a5cea16a0f9134b8d57c975b3d6061e34350890c962516a7e25473d02e7e59668dce53a96e5d857417cd404bf910767c1f5d09)
(k 9 17 0xfc3eb10da34a2ae23c12721483ca3d30e47825a404e685c066e2892c09871ba194e8d25b18530581dd40fe4b2935051c8d8a53184c148414829c442396b17c1609250720e293f8d4bec269afc3531ac84c0ca5218f2cd35318c6217f4084c3a84c6c7509c485843a510dd4210186ff515a91604fc3a9f848e664612586c692dc69443902d4d3a9766c784a4b6318f3207118e424449c3f0744d3e1c8fc3a1f875d41ea28a6cd1d3096c46fe122b5d79a073c94cea6a2c81d2203ba90875289a84c851a824ea3a8d8fe8f5b0bb08260dafcd4847c596683a21230243e61a1710e4d62d95cd4174683935e6a5d5c7437bf82ed62981c4c84b50e84c940dab5fc7e3909a292e1335b0af80802a70a2455395c04f4462e8ba771e94d847c0761c3e631b86e143086cf49c251fc266f0d8e809d4244e8fc9c8109829d40c994e8bf49a3829d4210d89f63917e267f4b0e8fec20201dfc1275235f33)))
(k 9 17 0x3763688f4de4e0742e6b010a49c136394f157c23068a60107ecc6138845d2203a6b8737ae4057c01046a101139b8b7730a0fd001b313802635f0238f0a261bc50f0a513273785fa698b4210bec3c045f3587ec3785c363d088149c1a389fc041317e807153f87ef147c3881d2e6e233f8443210c4c9e9c4b02c3a9a51f22ec6086840b8aba52e267385cb6e22d51acd210882d2f1e02a1d198d63370a486de07fcc60b4b9bc0ff93fa11bd01d320a98d6a0b0d02c1a21379d52eee4cbfa04f117fccabf1b0e62008342fb1fc115b0b83cb25a050b6070bec8437d92eb6070045e8406f9918f4210696c4690876844673a84467b6a6220bcd2221308b4b20a85c3a2119828c8219eb54942a630023a170bec4200bac42938d0f0eff128f5cf9a0949cc72e3d42fb0500835e36a62be8e00e0226a10d8f405d4c4e3d1348968260848f0f1e899381b84110086c2051f23737eaa7d620075563920440c3c36263e0e8c27e75038ac1a0724256b0898ac0a4e13646274d4f44c043550a38bf355082e1e08807140b8dcbf61d50be436263e03c8e3a79b088709404c2270f3d09ed51))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000000400008004001000000000000000000000001, 0x100111111455d5549010000000000000000000000000) :=
(br 162
(k 9 20 0x34c268116cb2110e918d31102955038a25dd59200ff972e8bdd4320f5ed02192a8f95ecc04b2e5b750fcde2e3aa5bd80a3f4ca5c57119b0c91ee83a6b12b844485cd49c228c85d9e0c9ac2e053ccc83d0eaca4c126b0bb04bce4f513af65d7b852b97b93aa85e179549cd46b25a5562ae2287cb63aa1c3eae0e25ed53a87cf42e4eb50907fe9d178ba5b1793e08576ba3f40f915e3c5525a3c0f4bf44421f5727131116c2f67b84130fe8ab9ee4ffc7829270908f113097864567213829991e796b87bca994652783fad58d5715d5ae58f18496211f2051a9947bdc144c0fb5aacb50ea1cd61f55888491b82621ac2ede12c799e1eb585ce4ae1385f1e3dcbcea5b56ab95404eb55cab0222099ec7540a585e72a52cb0ee85ecd5a85edd5a81f23109cb1d72e909c4274b07515bcf58f04c3a223aa94c223cc4ea962c58a5e0bf55a08c091e66409389c684340899d7748dc123cad5c15dea2b89979eb143a17eea942f315637e790991ec15a80f248d239925c0e7194c0ec23c84e64538131093f09c08abbf84a666f1c856e919989ac1feb1c252ba99fc96a503b0897271886b1d75a97d4052b21cea53573507e27129ac6bad3d25a94f1049ad5d14059c0560102854110e8c5baca1ef6850142f8112e550f228e87eaeb3662bbdcd6359f8140f1705dd4050fc0b965d04862267a0d5ee31111f9744a3a1fc0a7a023a831133d0e838092e83c747f449e9c8e2751884c06962180c010383e5ae09a567bb)
(br 186
(k 6 10 0x16cad102f4c629fc846a136eaee6c32008bc6a7f022f6270cca6c908834bc2f35511ba37628bc0f0190ae800fb9cc320f97bb323)
(br 168
(k 9 20 0x18a7725874ea0989435813a938068162a9c3a8e1bc2301a1b58947383c6a4b31178e8521f15494b7020eb5c5e03e44e356b190f53d0fe5345129bd740ce568a595c7f40954d63054d2a350a74482964e160708fe5fc6e4b2112d5c04160e23f4ae4b6b88f2a8048231e923e5820c81c623e0a23e4aa439056a6f2b808355d409385a39d22118572010ead81c7906e6b0e82fb82f0707d6c2729b508f565d2a9e514640110955c5027201606ba03804f299d10b92113295d4065e1785e07614c85e03fb4e2f75d740bd9fb3b645b0cfdcd4b818b66233c9bdd9e0df32331886631b305068c84a37184fc1a0317229671c83465ac750fcc209670cab8139e96dec1ee6cce7a0fc95dc06d61e00c622f0f4359a7b1c8fc3906bcb5864af020f87b69928d647c91d98aa5b670940a556093249a05dc323d67078de6e060095c03559b8de575514ce702960fe556c12b912c10395d1f28e17ba1499a97179f9141a3b984358fe5fd2e0fedc45d2783c9c4132a3833f391e644133104de1220995ef741317fcca22b3a98556f1847f23f730b0557b1bba82c66828e416fe0784c5fe008d59c0287e2671314b12c0b1ca0a3805aa8cc5e071fc9d5ea059fb98e88a2f068fce6184cc55730b0960a3f0e4bce6471d8129cca16a967e090f42c29f29ab385fa6af7601b2426d107d92132b84fb4095cc43f35834014c80dca0927d541a163dc08bcaf67ba1d1ba62472783c7b2b81e2ff3dbb0ee1dc521a1)
(k 7 12 0x2f4d824713f874ea38874a27200944221e84cee714a838e7d4118e7d45e5f90ae021ff8f71e17b8401089e5d4277f09e5829ad1e89587dc076b9caea8502c390082cae277f05e220b5389c4d142f138ffc07615367))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000100400008004000100000000000000000000001, 0x100000101455d5549011000000000000000000000000) :=
(br 88
(k 8 18 0x6fd0fc86f2f654195a0185a6e0bb33387eaf06a68af068fcce0f59c445a061ad1daebd1e8b76d953e2bc3fe9f0915e0ff904c60a42c4db52080cb5b60df42d0747a21c6e9a910da98b512caaf1940304abcdc540545aa18b2b8fc3b6667035391f8350687258f737bc8a0b006cb5e8250abc390750e4b1100a28d6829f4634ce4ce339f8d6228dcd62fd23ee8c67af03aa3af110fc498e406ce5ea114c066523eebc5a520e40c5a08a3a6b03a30ce0689af1795e128219db62f65168ca41448b6bc12b6c0e8d3e54268bc5fb1aa9d3c1125a8c7fb15cf)
(br 164
(k 8 15 0x2890c94222c8255e57bdd28b27b4b1a8aeb13b8947a1b0a6ad493d8e25b52bbd7978049e8fcbc274bce4f6530cc5e3a4baf164dea17d290bcd6090e8d64b0fc94c262258d4520c4d4123349d0be8121d25876290486c974f5e82124ed5e5108afa951f43a3d4a84888074d538cc620ed0c662f149d564fc0c0fca2492750e8451f8e9d4c4a10a4d406074ee6aad117d12a651108a921b1c5dc511d2f01d7a787a091a80126874120e48888195e3d018727e820c5346b4218831c51994d5eb2114fa307ab2af14a4b04d8879160f046bcb252b7cf)
(br 156
(k 8 20 0x86cf095a72f6b1d2720d4086c0c0da34a62e0781b3c544186f941b0f4a80c790b8ed131a069025e03402553b4081b2d981b07326d8a7af482150fc89eda06c8d0d9dec44a161e817b0a42a1d0d804da5e13c4a410b1c89902295281c3a2f01f961f9068b4020689afc0d790300c0b1c998161480c5f2e60185cf20d13408be0c731ca0c06134f84a880389a8afc41a8afdeae504d2342062b5674e5e03c5e9e07149eae11783c2250c46e10fc9b40f138d1508b43150e84d477a13fc0e2f368a65217cc18c71351b3e85ec0f09110020b8d01a4117d8d82e0bb68368d47a7234360e534275aa109af511bba84b40c0f08c9a2d0a21f2289278a65101a2456360c2941ff410a8446c0623097d)
(br 150
(k 8 18 0x492683b493790d9e4b4a26add365105ca2491cb096e3d25830b2a52bd98f44e24c394acf25419442712b3cfd2c1d128867d8306c0b1d0e2867e1ca8a5a0821d2e54627a4a8f44e6f4088a0c4f5f506cc07f66b3d0d91add221221831a1a50661eabfd4ab70f4b3b83d510bfdcb064888ca63a1cc08e6391f8ac66fa9a027dbacf5f47d1d3910cf2a104efa011d91874fd640c20a0f3408a349afa3e807cbbced34274304a095d12269ec5c3c092843ca96cf34f62e3e9bcf84e00cae890f0360f03ef4122cdc2eca01a24179bf71347fb35e787a0365bb21e6d1a89a7b13fd7a4936cf6db060bf4231d409f40d44541a8063507396843d50e282ecc00d0a0dec05c4e833980cfe3c3f1cbea04330b4d4f)
(br 102
(k 6 11 0x5b8bdb42dc3db45fe7ab12884c0bc3d3e7a5118c980a8085f24317b84f5640b1b4c41a048564c2c8b23a0f0ba04bc2983d7a5b6e0117f82693b14d)
(k 9 18 0x17fe635107a0f5e9042c0b1db32d542d741a1c5e00edcfe1faf482e22fd3318fe074e80e73335080ea101d42038d8f0be06cd340d984061d0ec3bae3780cbff46f982f0f93b3a700e2f2791225a7af5b545ec8110c923b4086896410d859fc3b0687a3f20a949e1681295fd341d8181caa61204fc161988c6aff662618e772d04f93fb0b1f34d439894dc17226281e1496836070aa783ff1d819a8c241378f6869c3f0382c39ce82dea792902c7fd3b9181501c6d0806b10760eb11c82c112912c069e199ccc2c7158d37130a44ee2816011996a4587cc284cce65b265fa44375f844623da111849023c9fc0725310660d035e40c33039893a33770761b31034479ccc44f8a2d03531300c1a0345a3f030e8c452966b07e062a0ef8aad1cc342fe9f818390312a78062a1f9cca4f48ce743804a246b684e1481dc4160d0a63f039698898031486a4c7e0b4fc027a47060e4cd7e05834e6a6310da441f878c48c2535f43910452c71b82dcc7f1199804150fc07c9942b166b2781825629f0e36a77378664508a4ec20799466720613c5fb2d184160d0f8310e7c0f093d00a689ed14f83a1b00c3cc209f6c207319f8040316a79e83415cea1de51a838de39069b83b3ad09fd54751fe05842f3fb323c3f06baa04773662b20be4a26b1c4b3131784a1a7a1f8ff62fa7012c2490bc4a820e994a43517a794e011f80e0ece49fed3078fcf40c371a8bc430e27e6b039b2246a090ec0c096b00c12016107e06091d3d688bfc0186a9ea107f8bc2f3443f37e7fb5995))))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000000400008004000100001000000000000000001, 0x100001101455d5549011000000000000000000000000) :=
(br 84
(k 5 13 0x1e17c8ab278845f2062ffc049acbaa50125a868c091790b2c0114846c6dc9b63)
(br 94
(k 9 18 0xeea50bf40e090034b3b04bc85e0d2781a3b3d826f4a504faaac2f068255c593995c1226550b034aa57178240704bb88922670ee5e1d3cac8258272478245ea512cee47968bedcaa0a049ed4a0bd1317d88ade640f90151c1a048aab27b4c8368c55028341be43b324b148881a1104addde4c5e0491cf60680ff9d1121edc17ce0b2d7c9f2fdba262906b989b42afc3cc6c11fc2346024066327c283d7ce6244703b99238492f740a4f0990f02a7d56128f2251c1d06959198c459ad0e06a641fe1d09b717009dd429ec4c4b0b22d07f9ec0f1300c8f7434475398d969f156061611d4676890d01aee121d330ed2e592ba3c5942a9c3d820305a1a05552140a136e4f87b04cc898ccc21da1d12090d730e54ed2a5c2c1a7733978962930874090262c1e0ecceb29bdd99285cc8f2f3941)
(k 9 17 0x17cb741263588f62f591629a0951db96e47de09ba6eb38257ad14fc80f05224650087af69d820bd9c790d02e0776942c9ec1deeb387a582e0f4f0dc74c5a1d124a006941f21d202432aa1d9d2c894b996ac0909946c149982bece558354a07c80d4ea3fd1207c8049504092aca555868ac7255650ab56f567373b11da265179540923b44c668a7e5dc4467008020d2a86e4b318048a5517b3b442d021b88b5818660ce85eba512c6f90499c14b10480cca6739899322533aa85892655699ec16eb582f04a2abc09e4090188c572a8352c44a404859ac9657088ccaa0d0da1610c2e94ee0824b030485809541ab26314a2f0685a04236ec25980ccaa74286519d545fb68818cb4e2f918c1bf41f2a11fd9b45f62a80b991481c0105a8c0ff2a92285a707fc0cf6052f93d9f04093585f204d885fe01ac4551165b71d)))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000010000400008004000100000000000000000000001, 0x100001101455d5549011000001000000000000000000) :=
(br 102
(k 5 9 0xae1a5f23cae1704b2c3fa17c82f0d0883c3b0882a076e85f2030aca51)
(br 90
(k 9 20 0x3c01c78bc078bfe96e2a20bc3a5589596cc656ec6805ada3cb56517d994d2e51d36d4d0162f02fcece9c2624895ba21e98c2051f86ecb66b2034eaa1118d1932c81d99468c9b6bb7462b2d9f081102b28241542d35ae5932eeaf99cb520c365fd228d40ed34be66eb308d4ea161d164e2093f0ee161ad98a34226110f47083fa3d0da9fd4a78a35671b5b2e92bf4926ca586f0986e2e3437929e8134e11b16594d832ac3a83024de4a0d825257c4540b38de298dd4e927383d1a831dbd050058144ced0e1b0f51b4c28868146d8d52c3d060f43ccb460aed4713448e61253781f61d228783d07a5a268db49d1a81c2fcdf89a68de3d0b60a9a479344d9c4714d7aa31ba6ac8187637069848637c18ce750b32d0f3381c4c09a6a9d4c1a89ab57e03edd22d81ce2456d09a6869640c418e8244b1b054105fd10d144b350d01416ea06ab40505a6f58ac21ecc0c92088f4ca862600d420a7515c9a261167297d)
(br 150
(k 8 20 0xc0300337c97f4cbdefaaf2bc076faaf4b3b8758a4d072c878de7332a3c7d0d088a6aa0604453af0f08422fa2a244423b0ed0e212485be8290e43beabcd6126e2981a21338180e033787f6590f01ada7510c421e36c18078d9342d9a67037d04e8dfa9a061b2d42884ba5900c361e4ecd657058680596bc2fe95e9706c7ff019b9543c25046719c3c65034021b90d2c09874191a4b1360d0e37050f21c7a69812834d50b6994ce11030244335b04140682fa01d7a2836115f61c4541066d31e825f534a726b28b8af1b21482bac50d33d2ebea68c71fecb5422e94c2f5f0619756a15d0360fe87756825350d789d4c83d3b8edb63dd612fccccce9afa0669a45428500d2210934060a417d0951)
(br 84
(k 9 16 0xd534220d01ff8fd4d35ea9101b161101a73628d53404ffe0e158d4a40d9b23d4181bd95e9ba69623d4787f6270a0a1e01306c591e146a3f0d59c221f4200a61cb3d6c90526830936c07d8ed6a0565048834b07452c70f4986b17e5268a1a0785c5817f42a1a2fd730444d0d8f51e0b088d4121e6567030cbbd05c923d1f87828d40b91617ea48f4c23f0f1c4c282469b46e2a0e22c8e1e5211c03b2364181a3b02a584b6f1ada8560501f6b565d304fcde8f76c23e46ff17d8f57e1be58786e2c33ec26070d1da1c56e6065a0e88b00c287f43b059f5622590441e158a68daf45e96ae87d0f02e4c0580af48eba2eb68bd2ee582ada029842a41012f4fa0adac1a55411843c5515ab08c38c78ac1a552858455154da52d83107a6499c4aa530a9045ffd888574bc25259dc5e871b42ea5a94da836f2840ec2b17969b1e2f0d0884d6d17aa8cb47d854d607d8d63b411b6ba6d531063a6f36dac1d1532c1f562be903b560e975ac6d308ab28081842bd03fb1a108761a5e8a4fa23266d09af)
(br 144
(br 164
(k 7 14 0x21f85d32a5a16991612d1406c44b3bb4c6c0394d322908a3fea9a674c6d3428414756a29089e8021b35104458706c4249b5090f2d4760fe86c8b4b89a0b088d9b89a358714c26974104835a71e9266b8f42c6a8e116503)
(br 106
(k 9 18 0x10aa7048d40d0586c0ecdc2d9a96b52fa381bd2f04420a0d3d00d3a8596a081200ff5f60859841397062740d91e4c1ff8e1fc94259091262c848b4de67a68f052ea0d350f114609674c0ff056504282835382422ceb3429054761a6a0903b2d2c85c7878985b3b3590c3b0da1d4c6b2197f42d0380e966e459ac12874502c8b12068ee795a90e6beb0b045458791e3c69ac86facdc4ea2a98284907299dc0f4581f60360f4b389694d0512389040e5fd13a0e8a1a22b44de259136a4ea2858c72ccc9141a6e22a9829988a114dc14c2560b60c0b378241a02ced0468859248a09370953a590526e450506b68590b730f134d11d1e6f3b91625825b582509d6330fe4165357f9d63a43cd6c14d1b41077851b41a1d15121b5e0520721a3c3c4cca3b19b0aadaf11)
(k 9 18 0x41a26806c427e54a36490ea34023d04402ab21d8a28ae0ee146a4357a29660c2483e46a093993facd10876221aa1c385f3302fe858fd0e2e454d0348a1d1d9a9d421010426e250baba58252290ddc7a3b8887ac22ca48421dd2494ae962cc9611135c524424330c1da88307fd150eb51b842ca27fdce0481c7601872c496ab218927e1f88ff238fd7c03068745092451153f31624894030e5784d8b008d886765903666533b8ee152cdc0b24486423fb50f05094b61243d1b422b80a5fd7681a1169bb43fe6b2100ff90b1c4906838420a1e96109ac0ec20050e7521358c235124420a11cd074458784886bc051acb9b8e261438c2ae3706ad32bc22a66187044c2ae66804761b3715eee3d090f358b84707fce3064b32c48a859154c9bc9a07a19ac15490ffa57868443aa143c14dc470157c09a18acd51432d3c49483f90ec3ca61bc044184c6a4d2d1843a3b094428e0ba58799421419850c2c39a18ecdf6a1f90d420d00a28383b1f884b405fe0d10d56153452e1534b2360b9f8843d4e0a05f62153878486f9069ac0f432900172e665375b6a6a9c868348878108280e0213497321a6629c6d82218f0428e0d2b2d14e210f09af41)))
(k 9 20 0x90890c0ea55dd0b5965c485c0530b28ba090172d4d6d6bc2809152192cde0ccaa3559148be6c3f890b908e203a052cee085134a1d1128707f5b4865d832f11f6292097c07e85e810197c9485548d41a1cba0907f44b208842d59033d14d37956242c59791644289811048f17aca24a5095700347854bfa2dabd1b57b0a2585421419301d642f964841fd093b0d05e825f4482e104be1741b6968244b01a0cc21d07f998f2ca1ba241dc8ff0fe94f7e4de13b02ca63b1ba1c0905b08b88f4904ab82e897906c76140485108345e034863b852aa28dc6398f363b5ec2884232997956fc37448743b2aaf4362f2109110de0d04908dc5f44934b2428860c9d0841d2c2c4904acd8e218f08a7f98108ae9c703912912e9660d0e411d0350604af8161d084dfe9d3290d050221525146eee041dd2109214bebd16a3847852c824431e760a234dd0e830141690858747682042769b855305ab29342b28960a8ec653088905c2c1a35345c9d2ca980d0b3c8ac021d749540b834b43a7682da1951a17d81da1d4f86145eda00d21414496ac8aa2f10c98d8bfebcce3d))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000100000400008004000100000000000000000000001, 0x100101101455d5549011000001000000000000000000) :=
(br 102
(k 4 5 0x125292f7439179eca4dd0e8f69e5fc1)
(br 150
(k 9 20 0x35c114ecea0eb2a11347a01e446d42fa04446dd1b0258799404161101e510108bb8c46c111f86df64c2091455ab001c51b0f4f9f42c2490d32367eb26e93a7e0102f1534a7508c444b1b44f4140c3b04a37d8054e2ff7742510b751c1c6c06e96771b1e83c98141d4d85122ee4ca077411af3e8f4650ae1c6308becfe087d4391c6c274393442173d30422af0d8195677076367f00916011d359c836609285f26b0b1fa08094821e0e493598c7a36623180c1f8966502363d2c8ee9931dd0900cba1343c0b0881856c27a0440f045d134f582114f00c005f5fc7e531cacb04a2366a0193c0089c238a8a170491eda019b4998f24e242eca2c93c593692c09dd0fd3c1c0662c10b2363f08d24421f8f4420a1e80fd93104a2422062c892210dc7b5d3c03c17d5f)
(br 162
(k 9 19 0x7c8d41fe433d09905038fc722113edba0108b8a58021e8049e3a215a8423d0e9f8e41becc6017b018bc440ffc149e290a6046a205d664008189c22fe171229a642b2916622fe070754a3d2f3845e1f92acb23b258f4e44b9d6955a2f088ec96024c8741103e56b564b0a4f5b514028e4c2451ac0c02b198734963796c3c232d81e8f4b318e99a4b23dae0ff4bafe56456ccb15261d1d47eb2266ba5da6264963d8911f6dfb20e89bd9ba2903fc0e98d4a4f92f3754a99178a48c241d87b74570ea1dbb9a049244496da6219ade29219e8de052d81c2902a19252c3f134ffe0e9241411294510c430510ca40da18952c10d34ffe92623a4871221a2899b5448c60a4e4b9fcea44874494505264fccc8927c4c441e98c923f8ac1f21eb29676411ff1a9a07b1e6f31b9c3eb53e2611310303a2e84c14421e31b2d3e47030847f45189123102514220624c260611293d2301b4687a58cd1d528f4062ac962901ac46c7ac18b450976a219263c066222d94631223c4626356088a7be87d8d318119925874c63608a48138e8d98cbc07c856fa47119484646878a4147dc106d821106c1c0c1b3689687588ca3617cc78aa6fc14f11facb07f5ae01b7436c61d83f60f27a6e7e26bc4780f947cca0413ba12c1c0a4c92c7f91eee93fc991eb341607d90e211a83e487178744f1eda6309fe0907aa525ee89c47e82b6988dd2292ce7118241103e4164b99294968a362289c74048ec091b6d210faf0447a4b248e51e272b874470061c14c6fa6e86a8f7d4f17)
(br 168
(k 8 18 0x3bc1238e711d29dd95047707606366d3d8781304cea66060ec9cd5f4133a89ce5639989a3fe8bd3a7f2d59af703a1ef727ecc89a3b7396d1e23e50e1d632a92e046f06e0f4f819051c6d8193ed4c6409263cc54f91be9887fd14924375e3f8c7753fcc8965b8107fe81af7b05314ae25ba9dcc205184921228216060e848455294c2ff1d874122f1b6e87d78710147f6230f7d0101402b51d852a70dbe83782c0836d3408a5f794dd0dd23eebc3cfbca9f091023a268772b84e6da61e2349876bcbc551d9f40e713539002a5178cd2f2980cd4614f02ba83a028a5d4aea58108a76570e898767502b8836291a81c2ff14c46a751d463131acc8cc0c14a291b4301f28d53c33237d3f)
(br 156
(k 9 21 0x43a1758942d703e49903e4841ccc8820f92383a0b009249edd17fa6b680a1111405ec410b87417991041fd0843aad1243a9a7201334a67b116d2f1ae3a449143ff7b930e72f11428552f428e91e010417b8f0fcbba969cdd2082c4a428ea945b0589c2736a28940b82c8a8e8203904743f2121bf57e0fe8d14d58e5a9c2aa6a64025087f442117b4b1264b0b088021110b74254e06708964ff094171b8e45f62ff074eeb376c989e208085c56f61305313050ba4cf6292081774889043c725e1564b012a8589c2213035102702904530a0a616c43c4291c440c4221ca24f3f87822510304e4b128780d042609c3cacc72389d4e0a294e2090f011b1271e6f11d35431afa108520926fd0fad2f03b4b9bf43e1446b28278bc6878490e9bf4218d70cfbd80bcc88a94de4912ee83a24cbdea2b65c79124501015bc25c6b2d1ca50e9ba45129043f2126e91e09a765819c24701e022b7b0bc0626a2361ffdf48c2914f7e0e83faa71b3d8781e514686c2405fe1e36824c8361e8d08c23390e4529d07a51b53e1186c3ddc825e0a61b0f4f8bc2c0f110303b03238a4374bba7d631dcf60300282931dcbc072e4f044ec93328720034b2e8741070168211449d8826544a78fec0b0883fc411b8481144818ac0a017dc1)
(k 9 19 0x1a96d4afe97028a67f1ad892c3f9dcea0e050040b6238a59ffc8d1a8243fb5388d8b0d816c40702804050da3a58e8051d1160107002ab588741c2462361fc692882015692e7f1a812158720a0985568d4ffe360fc1c0a3a7a1d9dc6214d9a77258d851c58d07490026a4ca7c03e43a567535498387f6052104b43379380a3a8acffe538fec431334c0fef144a567509f29887e310747a566a1129021394c898d4fe750091ae50da14141c899d40200828d41ab14040a337f410261b2369ca7e5311a9480e01614fec50f14c98856689a346a493f80452234226a3c4d1308626753f04886750b0792b408292e793f331a21e2160a9cca4081ce209cc932667e4e1bd1e1bec536f47b6f144c4eb96040bf50f8a762b0f4613cbd46f918c3fe0f8d4fb6c4d3542620288b4113e5afcc10fc9c1632db23d85336505f932a67067c05728acc54e0fd561e128e3fab53a14c535a01c539b2623d4c5262262214dfd0218ba8acd40c7a8743c771f844311be4de18b18c66f9f130301f8e838143cd629037fa88483fe2189c4322888791c17f9eb8a6213844a2ca060180484f48c1b218940587e054b6f331487a12c7a866f29029387a2240a644312874f44cda9489a8f3a8386f8da13106f3d688ac1f94d23c4c22060fdd47214874ac226a04594271a8ccde1103c14f))))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000040400008004000100000000000000000000001, 0x101101101455d5549011000001000000000000000000) :=
(br 88
(k 7 14 0x841a036997d946aa10d4ca59058539aa7a2806028a9b87f352c87f352c942332ce6f7914168200c8e11455f05a1aa0c128265bd1fc56054f91004030a99624030a9b82b350de450435014ad3d35f404875040b3b8157a110a8744d2993c0a394502a1b438e95c7900c74850595135ecf)
(br 156
(k 8 16 0x202c0fd23c985cb59651368566e90c56011384615ec07f2668105884574e061b882a13d90848d380c4889ccd164282879f0901d3b0a819ed0a539ec9952818daf44d0291a051cb683cba01af42544088117b01868d9b40506a954c8429c78ecac8c0d8e5e68214c9141e52167805808e4ccaaca24c841b0ec8bdac84d872416eb2c6cda020501edd4dd38159614068d0834e473290b3c32c241e469b5163)
(br 144
(k 9 17 0x144f41098574a23f1c493a1188a718c389564a22d1b06c026110c1262171f884a27a0c442ba27008861713a0c427a0a1e509c54a5900456fe24c46b25d0b823592e88414831682e5927d9e5fcf5040fe4e6c5168f2892fed08fe2d351e4f3352f8248c351421e36669ba2564a22a1b4620ff1e944360d439868d46246770c4f4374e5ff30c542d3728210d6241fe7ab29e0584910a9d230e251692653885221e2d41071645a3b0374c2d35030225f00cbfa1e2a2f8b2060023f916998adfc5da14f09e92210a8451b93c3cca31350373e3ba789eba15f31428a2d44c98791a879e69f231a02c5d0518e022b02bfa081619ba834312289e3c4f84514240c75528e68b592e82454770a8be45009940635188160d3a8046246b218aea791e9902a84fe0311b142180d164cab7395c0615438485c3cf4489a8f4a11b2856457d9e5027f234143140d294250a085c542d2cbbf98071ed0af40f0a9180cb207fa44248d1e81fa793f8acef279b66057223b0e9447e264ee4a6381cee960a1e11a1cdebd6898c0c16802c88fcbe5a0e1e2257c0e0c059561a2b03350cca6f32f89d0d009a93a053957c6b062a03dce511899427036d06d8318a48d574032b4f19abe591a83fd3fb14e2039fcac74ab02a1a0533096ab6d21b648a6201f21ae6344149c8b069dc621d2b030e23a364d4c6090327b5956413f84322989cc4e064e80454030087415449049edae306189cc020695b08811d8e90c1d219841c208ebf8122a4f253d4d)
(k 8 16 0x1fda6c04c61d5423fb5f4285a85066156542803f40c633e7be74e2643b562b1f83f915bf803868747fb3422aca2223dca2ea7908868abd89303f45a35511ccbe17c04e64f9a5284510b868ae649b034b5565f1a80c547aba2cc8e6a99073a723a098e7c17f8dd43a7c2a0e03b33d090eeea0dd13af904e60ff3d1fc01a09e97e7c2c3b2a9ca842853206d1753f1853e3995c2c72076370a879a99401139cdd47515c061d9deac2c7266823f9d542734cc4908fe09768e27f2b874c41d41c720255a1284621899443e64617f5d655d30ecf7132163b9b0376854d45fe39aac7b3ad086245530d59))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000001000400008004000100000000000000000000001, 0x101101501455d5549011000001000000000000000000) :=
(br 102
(k 5 9 0x14c96a2dd328769b08f742ff07544090792d4a52c60a76c0ff5398c2d17fe08812f59)
(br 88
(k 7 14 0x2593c0311e4c5e823711442111049c0e80954234e0754a774502cee8223c848a9e152f11c02568e73b85c88bc1d4d4123c3ae71bc3818c6b327afb29a60196ce29a91015338b138457c9e08e0a4f4180cb5b4328474d508441a7606011dc24dc0327a64223b00a282136e393c29c180d1403049b95922a110932831d80cb455b5c5a06ca9f417d)
(br 80
(k 8 20 0x990f0460303fc3c3c8a89824a7025e413114194e834997e7f46fcb103a17e132d3824220bb4482892f14ecb7087847d8791c22651508ea7088799524386ac0f90f32af81e5f0300dac973e2d1b368960456c3a65150ec258a8145e47418257e2482420f68fb32ac43c120546d1a659f16858b288413c20f1311b3e2d32c5a9f112afd0a89c3c4cda06a206d229b00887fe474f7e0e84e3709c6e2fb4d24e9c6e143c5a0a62a1f06344ca1e8d108ca0f108993eda07ac978bfc0b8a8026118413a54185816ae8129d4a093b04c46177420db4a7891b9945405434565a5f4f8185aa2bd7d)
(br 168
(k 7 15 0x1ed023b00dc2f44de5a83448e4852c8fb1056672825120b21030e4f22f028550b598040a093b0cc5ab31087b1190868bd040d4080c5f1217a28d8a61d868e4037a06c12163b04ff033db285e0be47b0183c8cee090b0ec348436c181a131b01bc83b028045e36108f69b0e9785e062a9db29b8010300c01178745fe36bd451e5020b899f)
(br 176
(k 9 20 0x8b4e4b8ec875725e0c3b9bf40db43c121ac2a5f933da9c2089c1fba703e427151142e7b3787f5ae1e360bb1c110ea45ec031685c5fe14e82297b2f857fbba944ff0321ce241150bc5fe53d984c8d20b2c0107ec2e07ed069c3c6d7aca12c3c2a08ff0f4912c544d961384ad717d92c0d0b87422089781fb62b0224b0d158772dec279b92c1626365d13db4790bf0f7b112381d7b2eb885adb0603a14b5925077b1a1265a0c658d0bec121581ff078164b93012349e263606a225d3a28a7cba09bd2f0d8865f2953a992f074961b27104361728b9898299f2880e8e17c8925fdaf47bd9a163cee5e01cef3a2b1d998280b1bcae731ce3d5fe2f1b5ea24761a31d3a5e1ec5f8e570d0349157d9cc122f6ccbf1e3dcbcbeae2622421981d419c534044d2b099121a045243a2103c9a3b3fd83a054e8a4870e8a4dfa29dea2a257c2b068ec1315835bc8e06fa244cb0a16c166f8f06908ae224ca2c244b089b896054102617d9b8240c7320c483f94480ba243f30af6091bdd)
(br 144
(k 9 21 0x12e17448eca7308a42a0283fd10d3ac4b43c186143c240f4d0160d1481423cce2c2201871142fb36a9c4d5396a580a4e1e0421f0e6b0224b0f374484c541292c053b9b83a4b9f4d51021169981ae63452c2ae1538b4044b270f013854ec870a2d1081f2e10f112212da7470989aa28204ff368b53442a70f4f1b021138a93db437a7f49602a191c1a0061c0d4b2389c5c490bec4ea21f1a1041fb3bcb9d697048845403fcb49b12022972889894ee1e47a849a2a4f06861489c534610a9c5b41336a8a24b6360c210849cae8309d060a0454ce22115084769e09c3a4902476712507fa968302878222b0695c8e5226874369e8a5e8549e09891ad6221874531acabe01a36cb6d04d3a20c353a5fa342672671601c4c9c03e16843b4d03c02c1a761e9a5f538d8491a4144812414481fe42b98448d2090396830dd0612661a8e31d3a273989835bc3314c450d4d138442604c169627438268a13a8c6c781a1fe83fe1c97e379c999ce4c0a9c9968d0d4d03512be0dcdf8e5f9341a165bd60260d4a068a46e21392b03)
(br 162
(k 6 9 0x84540352806d64b13a28b1cb0992d0e218902c760496f744e02c2215c2e5886242b1d93c4a6d23562ca09450f)
(k 9 19 0x3b828961a66738949c255980a2a6889c5f68e0ab444ff5885f60213fe020d1581a4fc82c9607a7ece4c2943728f0b282a1e4b9f8503082471789c27e1854685e00b308b895940b208e4c22502b1ea7c2094a7c22fb0f850fcb682e611ba7c27fb4415438ab410fcc98271700dba821f0a122a8172d815dfac058176c55034aa3f915fb9ee154c8afac0b428ad4e3c0150a1b1e0bf58ade4890ad1517298689d159445c1617a7456a69a9981214850b886711bbba04a65e329cd0253551360d2a8fe63c442251e5e0a991278e7ba058e5e1a0342dccf706ff172997844e38a92c342f06c78890bd966028a629550961d013dd563c5602c08a622f6079ca0fe8013b9f79d38ac0c411061420ac43f2251b9091409c6f5682879f09910f69f072023a015041fd790cdbb02268a69110b76142fce41a4d41033b07099c5c29ec1fd510f001aa7c21e21853b01f0a429ee7de40843a4d6ea09143c264e848f374ca9a01a140f930994e73b82b3de8868b817b344b98c29906a0b6a4c69aa91e0a010bc42930da705c0d008ac3c5e0191c2edb3282103416d49a8968120525b2c0fd92282b17b0188265048bc04a080e45424225a7c10c58ad25ed888aac4ca76834228d328bc069e4103b020aa226328761d738aa16058089687208ec161a1e1e45f64485d56dde1168bf4c274f82c4ff09cdc0b27b68820b0cc4e2515f58045f6008ac1a0f3445583c8fc2cb0a1dd081e582a8ac021ea717b6df800ab4a3969a2df3066eb0682c070581a6a9c5f2627a7c4ff1086f927ed3e06262ff))))))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000001400008004000100000000000000000010001, 0x101111501455d5549051010001000000000000000000) :=
(br 188
(k 9 17 0x14dc4331596b143c2b0e9881e15090cc566d83dbc314704e1e120600bac560d14b98389983452053b81d01068a49e565aad0ac05158edb2de03c6e312d470302b069687a7e4c2b3b97a29311cc052b03c58d124fe810a51ea600c52148836c81af636057e621a1e4a605bfe3a5cc20d33014337f0380806290a40d93b89c804394f06c9229052b5f15c2b4090c8dd721ce31ea61f86f6c394682d7e1b00dc738cc8ffa395309ff1266039c405299d81602c521e5147f96d0c299fc081fa9b5eac8901949c93852713080e248592ee2308486f6c711281452ab0076b7e0a4fc29559c816349cc589074522bb092436059c4c2498f533127532291180b294092512077903c2e415302c3f4e87e520ec3d04b406a9918960701a798b98980714858e42d93b098e5f8a75ce6a614d1200d4e04c4030db9868891394c72811bdcc0c0e7f330a4c23703a2953392b0c2fe0701350e43a611841c520a645290f25a0e1e1258a0a29bd0e6293120cb53c330245aa77e1b1391)
(k 9 16 0x9e37ed38a3265a24cb40f093d2b41688d4d5c1ffa0e3c1f8ec3c821f94815bc2342848980d09c591cea0111ce6a7094427a014112e0e8847237998b008280f4180a5a027308bf8723739844a401fb7f0a098216d37df944b53e8405816461e3d28800858347e3b6d1ccee2b1fe5c761e0fe291bb696a7eefc1dc1a0139a9cb5cada9ff30a41681d0c761636afd84730885b7ea62604cfea70843a5a8a9e87b9424d43b15856c22503fc39230058a0dc1f2ab8d04a48260e8fc277e234114c1600fb8d0f491f828a212924151e0e9192231cb4260ff11d091a4b354f2f49e3cd7a4f8d232444707f871f323a10f28637408acd4a4c4008a9242d43066bd132e9e8616d09a155a66a668461149fcd6fc248043d3e108a4723b219e91800c6ac47a24a857e851e83878921d4f11ca514991da743f1d82805009f8ed3c2de68a8b84503ec16bd230144207a0e86fc2409890353f3b12674871faf4146dc6a78ba1316cda6a52028498af8314f1a8090f4f81e624f0e62d0f93a11b))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000001400008004000100000000000000000000001, 0x101111501455d5549051010001000000000000010000) :=
(br 188
(br 170
(k 7 15 0x8d0b08dd7ab03e416294e4169729270ec167494cc33a638ec1c05a196cde526209ca67e0a42d3d62090a8d8309f8740c2a077302c0e2944829052070fd9b34494c36298a604c4408186b0a818db98681fa64344e531c8f3021f85446530eb98181c890dbf9980e20b094a6e0a40d0e8d9ad4ce4ac0d985fc170701)
(k 9 20 0xf209dce615048d8527103a6402be04a29c715feee792c8dc02fe2f8a42fe8a40e620139869198e1fc55c4ee2f86c2f9486cb262010d14c03148527a590d86c08594086b9f5829ac86a5c0d01abea66181006070548c361ae31e0385a07299d8040ec0c92159d27fc0246118712303b1c0ca6e6054b97c3c85fe1fc87fa0a710a6298d9857ce604d3014025a38892024605a5c1fe95f602615f7f331c4cd5314839710ed0e2922a98e212060153a1e3894cb4559c80d713321c76a6064f2252e531a1fcad0da289e2e06d1486171dcca983a890696c02e2615f2b00a01309582c61970681aeb71bf0bf1abf0d8173a1590c7e028fe3daea6318a40b120281c638181c3f0e9240e155ec6ed86c1b06f1e243f056393d035f8243689712647fd1ca9998b2533145a592311a921d1247f7a0a2d48a4b28b44f45b3882c831ee89b2df1a298f5120f63030748bf2591d8e28f379681b940a1e1f9858cf5049d1f9e4b225d7d3fe1fa9a24a4361242ca60fecc5ff8954c1c1e93fe1b44abed6a5203f40d3cc414816340fd0c663b07028a43a028a53cf431658d80981529c40a0646814d5a98536a8f3d390742a290140c1bf6cd419881856358c9c05bd4a44e8ffa66990167ab223d3216f20611e06160706b1c8c030aa15ca7900c535a0701b323fee383656a6e626588f23907e49126f4b4141ca99484b55924c40bcca0506272d4f8d0a31a3600aa6613898b1412135991))
(br 204
(br 115
(k 7 13 0x1dc266a59043352c89834565204cd42239966640d2900b133113968757740a3818ab14827d988520727199e8980456820132c8683b98a40f27008a83301408adfc1304924b2098441a060997e590da7456625203fc022b7f06603b5155f09d0d354896c03b9a3c820d3f808750d1c87e026612c071a2601d7e2601111d45a9119afc02410ddce1d5e95c82291331a1)
(k 9 18 0x249962d628700a7c2b00cf436014fcb85a352f8378988d8a350d8243cbfa0d6054a77159ff340d54281090f3593c5a5fd317072057f3b8151e879ac34232b09c3307ed8e573d1341014c70b51ba6025cc7f2f809a8db5d2307f28f2b8244c541f8043c0715814020a44f1e360c4c86e2c22737702a6a2d3280c152b93f20ff878cd218780dbc13904ae1e659f3db5092b50ce2414522486c7aa51f8a5d431278a4222942206293d00c0489f74a62270bf222f20189f627088a6b44c6b0fcd6250ea089d433a94b986b18819240e330b4168d40e0662850880627d8448c4c3a9984c232e07505cddc750cc52750da39a60639842070ea38a43a999cc0c213aae9a8235f117f0b07f32290cddc3513844522603fd4e9e86d0413290bb992201a348c9d39874526afe2d41624a248202e61a815fc1a9bc3c13999cc351100b3a08bb859e89908751980564ba8d5f8465f7f0d801213f80dcc29018984e099fcf4021b39a08062d2f8e6240383436660145c708cba204140e2959006fc0373007fba88d657c0fda3cae2627a9c061b0d4825f7f0d4230314b9803149a8c52481c795c4c2cc52c2343a1b3575028b20fe423422912c92a5068441dccc539964ea0d4040a66fe2b0626ac516a4c33509dcba0f6d2306f4b0ee1d0b01c45b43cbab10521e588853cd94f818440381452de0fd844293102d5db6344c12e9cb61637974ae998b0091c130191c022221c94d6b531bd37))
(br 162
(k 8 13 0x138c42e4507442431848a1d4b3d06a864b0fc768f1a4e9d4042533ec2e4398d62920691fe7e5a9083f10c6de8280508e68023f03d1a08b7ec020f6a89150771a3d2952c5e82484920a1c4042e891508bf84b050683f238d0c20db544842530503d592dba838083f93087207fdf87f012333046da220a60a1e63421acf4054482b39369ae649c223155a974387807f9ade862ac83fe844b23312906a07ac4040f0fdae83287a0cd51e262192cda37845142e1190826a1893d4f)
(br 166
(k 8 15 0x8d0147a4f12e3401084e27a27c6c1968725f88ccc2d8d235065f965c4040d034bf1e80a5b980162807f96c6dfa3878459743cdb7ea219a3c02ac83fc2e806fe146c20d84a6da09f20200885b54e1c898780684c3c36c20ff04c8cd4bf00a811b0b207fbf809cd3fa04a6f211b472888c2409166c43f0e8e50201ff0a233339804f45f8fc8e01358d9f04cc71187f6028e4ea8e66669651e232d9fc04038fc3ca2e60488c9839129246e26388681ac2069dc6cea258082d591b9c496614117ea6370501a7553638aec2712914c5b53b9a5c2ca5c081a8f008022923714f31)
(k 9 20 0xcd2304cb635023a8122331988424e013d14cee3604cee4607a9c3f31239e806f402c42273d0d89866831891805040b48cb23f329e82b804b5642d096132d238d106091c812512700908c47503e4178b139cc742c96b0a14f40d759dc0a01629d46c3c711dce25a07a5a9f0f0d898430b96a0c8c8f53804637a820e09804130b506e22c9cceaee8507001cd2d04a154c5402bccb4c51680a5384a0c84227a01c0a5a528071402a0c123a46b2fe1f8de1a6283604e60dc861ebd398442ba490cc62cde9884b86c2dcdbc4c79946f499398acc5bd3d23290ea3f1319817737756a0402c9c8446c53c84409b094c22e67286fb72ba8eae6ee4c8ed3a560e088431fcc8444c117304c8c0f068c4e6633095948208ec2c22660e6fcadfcd43722c1f92041a3d46a5b6837db9a64668f5f91e595f9e804208369c7a028fec6c3c14f984603fc0a2314b7a3c4c14e046e773884e9c6696802e200a59eac9880ff0dc287a46a5995ca0fc80a89974843a2904cda7a1b0f0bd0d898ad0252623290c21218748a1e31334290f188dac9a99a4585c86450087813cb115cab50f8d834f)))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000000400008004000000011000000000000000001, 0x100000101455d5549011100000000000000000000000) :=
(br 176
(k 8 16 0x36c4e9f6c817ed3f29f25a1b643f6f6249566221e78db33988039eea03f60d430089c641606abac81d4020a0c8698b3ccab213f61a3f2d26c10f6d1a6203675f0441fb00808c6edabd78999e07e86264fd0ef5593f5240a44a1fb2493f50f6db26d851432b8bec06ca12465362d1784cf61a2fabccacf8d4f1121731249040e56db605158fc831e8627035462d04c655e9c7106708bb8643f2f60b01a9cb2a32ba3818d4b3a7c6da3432626dabaf8865705ac8310b9e80c321d4570fdd6654a47aa4ec324fd0bed9e8c0ec2d72af5e27e8c8e4f8147e86820f4ae114fc86556290f55629a52709)
(br 156
(k 8 17 0x1c66a257048565b2a834e40a1c8e21a069b426392a4cfb389545e1303171c4a6923bb54921387e799212760290a5101872022d3b2b88609012a676570d790d6a525a19247707e78b6b9609393cc11547686358e7511724a395c340350d125b77050762e7709810dc11c3db6a2371397c5cae04f44242cb91b9545e6d8b41c0601fa47169dd445d121b85c06920baf8862797ef3c1217ec2e0304a08c813030bc3213055380b9ad5c4e293085848af936a354e0293f4c2814905c0b1205f68109a8a1817a08245d820b94456860c8bd825b2fc48432f00a49c82e853d97ca92f8c8176b304124e720128e7932195ca2417571ab32b6048081749cd83f65b60aa8ae51038dc96d5130073227e81f27621a04b63777110bf6510182c51db0be1911574f67)
(br 150
(k 7 17 0xb21907f82e0b24c459c4304834563d018018882cea7ac71581f23ca3b059c5501cd9482192407663a8ed9c32b29e166aa010b004722b1db3bf8f6008241a9b00c24e88eecd4a195907f90e370b80209ab16407cc985d5c014118202171cd08b27e6095b38382181cae47c16751)
(k 9 19 0x40839aa985354ec11fd9a6c2b1984cd16d876261940b6435443b0081f6e72a8f4d68902d5c31178eea5cd07ab4649940467470304f3f98e89920f01a6806cef225a1c8e8b0ec16ae178ae0ff750715c574702d3c2b9791c820e32924bbdc4b3abd4b907d90477dd2877715b9f8e2730c8bc17da83f8ce4ec208285b81390067232d630ab807572a89b8203fd3c350c57034161895d0c4e7a324ceb93113966674105d2821e0b38f5dc0715c0e62031909590647e324320e639e9d82c431d82e6c17864265ff04ada7a0cd383c12dc83c254359498961904a4cb21624d242e511352659430700e1251608b61787138e53f8bcc4a2c113c993c4423f40aa15b024ace2193967354ee2928ab40e0921416320241d26ce53ab66edf3c178259e0b02c3d34490c4ea124b15516574301d98664d009d464092b9a249048180f95abf812924c59e16433a82817ab814ea03432483d315280c24752ba59f8fe0501182cf18828c80b492d90c13f48f93f059255c1c02a1b34e431138249273b6c9f92493c2f895709d133d9d664cf07a5a18ab82048c888130ff29b099f97856552747f98f0502c3d4d95cfd4c892b8945707cbf816cf1285eae0e2ece05954012bc280a13695aa07f92cfc22127a262c10bb30c4b2b39b1559202c15340e5319b75f))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000400008004000000010000000000000000001, 0x100000501455d5549011100001000000000000000000) :=
(br 162
(br 156
(k 7 11 0xb0bec7905b78bc5c608bec55cf378c95c16c0e2e121293cd69bcf0cb3936071c8265522402095c978895c1727b04ca16028239e65339bc658c648b95c3e7b26864165298cde0b02c331e67053259e671323)
(k 9 19 0x9f90b0a90c755982e24051f85e07f9b592cd4b98dd4c59e5980ad6cf3a8c8533f0cab88f1f3583f22dc091ed70b064e419698925b6d11335720e432b2871282607ca5c48961949312642f4c8fc0eea0960ab23214a642f4794c0f5222862655a5523e56a5e0054a7eb20b36ab84e4395c4ca3ed724b09c78ae07da1c1f20df9acf3d813133c713ffcde0a294147205fca07f9889974f40e7594c0f37522e18d4a5e0b1bcfe073a8bc7e2d81c441617c098e08110bd480e3f592a6340b32967041889c4a011f87c16b25d0b878182e59358f5b202fa9176d0f91e4b0390d728901ac892435abd80a7f018582e3f3790fdc032cc98aa03eed40f826366088a59e1883861316781c0bd583c293900978272ad5cbc7f27a02c5c979d40eae220bc0e626d3f0b65e7332215727e391482e94a9679742fb1904e220895cc42eb50942f72fe0f45d6a0612ce1c87f0fec4c2c9f6281612174153e0b00e78ca14cf59044162f02c0c0042203fc25521eb50cbd8121663663181727092c8125935a188905d98ea012bac926a92c8041602ea4b25700d28985e15c7f90388a9432970593f424c4b912a3c160900952739ece014b2623f1641e1605ab8ceb3188b80b3389acc1f9119b231545e0102e1e33c5e15176d2bc280a011909402550182c3ca7554073f24d8201f6dac1030b1198d986d26988310bcf9b0542f1545e0ff31118155d9b11b7))
(br 156
(br 102
(k 8 14 0x839072f6080fb5c92c49e3036dc2706add6cc9428b4530d7900f0e5b21ae4acec124ecf21a67028630d338145f60a80fb3190ca21a392f1702e5b1590a2f0f04a68a617330ac5ea51c6dc2b47ca242dddc94522b52854f2a61a16cf22b04a68cc172f398103f903dc94c0553bd45d561c4ce9aab2a85ce44307e412172b42ff2985d9c2333c298c5f609d6ca21ca7dac3b49be61265318b972d94f2f16ef55b0729a63172a45e555bbd4960464219ddeab60716c63c116c4caa09ab0e4e6b91fc86f93b81c4b131711)
(k 9 21 0x5339a1d163e128ac064d2f39c653e07a7c13f5453e3e0c2a2cf0e6e39c6e871c89c3c1c8f8251c8f864cc81069bc97b687028720d2f1057238a1c1a39029d86f8714ee5dc05879c40a0e068df2b919ddce2029c41cbf64770320e1a42aa887390897bd802c78f86f02c7b5ccfb603ed124b552951211069789a88b89360a242485805169a0345d169332c299c52869788924b06146632a2ae094921711e011f1395c372f1307866411c814ae128343312c10144a012ba49b679038144d3544543c864aa3b511c4a628a242e4b2e4a6ef025b8c8e2c75c847853da9bca680abd42e2b2f134642b0f510501a3b0b8f2292487cad44c10c819c8570b4327b1483a880c450c15448926107224ac069e09fe3359b25da2095c23261f90148607cdb38987554a050580fb028ec1626acc163fda6725016b93b270e22f1da6984166707170d50d2501932cea50cc561c81bdb1e3b09d9c5c0d7189c2d04b35096601f655178517e885b4381c0a3917105ad34222a1e1201a1ff8b8ec3d26190e21a2b2d14c76192f09cde0545c161925869220d2b008111737857d8bb1dee1a0b9580765ec09496de2e01448224d068bd5c371536cf60d16a18994e059bcdc0b2ca9c021e25288035bc5d444c0c3b38844cff01c4a37858a5676496c16012a41504010885c0b721e120bc4c9a6501a7919ae0dc141a57058e45cb66f33fc128910ac93382c245c9ec5c22593705c06891b9383b3c904a62e1db59123711150f63))
(br 160
(k 8 19 0x5e150c83fc0b23344342f1254c96711526514c06df903fda2da1a0aaa20fb43994330714858463d40c5e0711a7ec4c378a40e130b178ca680ff07f5a20f54cd886153660ff1f6880c5b039eef21a15c1cfca51241f2403135566e531959311555203ab446492196c53038b8ad1581288a4810b824fc07c808430b9cc3464290b02e4d342d2b4460fda84b31e05aa84a02859bcf0445e0700e5e32038054c6083934aa099367)
(br 102
(k 9 16 0x16c44958bcb65217916288c4861713f70632b27736655a22495de04143d6056cf22205d4489290b1025c8c8bc020a0ac4a86373082c2252a6178e255813945e720f85826841febdd72391242e3fc87fab9193d44c2f1d86e021d812ba2f21c878e01135307c493b0b95812089475c86b90bba83843569e9ae43a51452c7f02bd40e2981c73520594585de4c1f27b5d3ed503e0f7300e3971058482f278c83c7aba5305c010b0ac644d34038982739090240117da9832092e92c2d9c0b2e8173117e44e8903f931530389cd809038159e9c03e4a7a96709544c607dde3d1799544c614486620297b3898720b091dd42132e8ba090b4d930fc5e328323e9a2fd9754e5a4617e40e0096b95362641d5a792db99fc0fdcce20e5b4d9ff2403828259c051b804ba00d4912791396d5416c4b9a11a182b38c876cd218ad0ab587c34793f09c4a3f9b16c76cf025c8f6b9218296dd4890a4dc4ec10b59)
(k 8 16 0xd2b1901c160682dbf2260055232008345fb23b80e6fca889a682f0bfae67915bddeecc1900834960ba70ab92268066c03e794029967035b65500a3f679101c7ea62618f943e3d1ca723f29e4b99423fb3015fc0597099071e8296c769becc7a17f8684a433f1bc54a64ce4a55a6deab300d6828a1b30d07f2993f07fba89727e99a551d9c804cd00bdd6b6610cdcaa633587d342093f40f90086f208280794053587c0e9a104ded67b88c9a3f67c20765e1f19954e7d42aa69ec96630d2240a2f1241c63259546e4f03155bc070dab191e44e95494522da243c2d8a495124347e807560a5984a872d87d35561a1bc0689050b6cd0f2a92c36844931a24ea7f0218c96613f048532a8a4940e1a5b575931)))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000100400008004000010000000000000000000001, 0x100100101455d5549011100010000000000000000000) :=
(br 156
(k 9 18 0xe24f105ac6272581b6c126e02d5a2b2d048031d82a3ff2d375c8f802824518db673a1c8a4f8d0ac07af0629c06cb4096915942489e3a0e5b053b608904241d2f0bd3cdfa009055a2187724ce274bccef6ca44905f4010891c148541c566e41104260e7c459389a6fd0220323a7d141bfe1da4034103637f888741d23bc904ae2acb463b82f6c888182f9f01a342424474445ef62443a060b0bc1c117b075a42f4f0445e4f00cf9bf41114a7c3a019dac594031d825e22d21c12f11db681ff518225a093dec8fca8590be45a1129724bd4e499dd9a0093a22f6cf9e0448627290090407008a852295242a0e2b004f2338443a1b068381a56157b1f003167383fe6d8acb4208380257461c81c3b0eda158b43e888a4db7107478300f16149c852198e8924a771100b0715948449c05bc8d6cf0f83495cc2714a4fda8c1ce6250b06a08487651a3d0227159f441e4d09c8341d9c834fa2d730f53ea871c337a9f605b4440ca50163966e4999cce25691fbee6780e41db2507672561c99c9519c1dc965e5032f51)
(br 150
(k 8 17 0x621e94cf6f14f02e84121f9246606ff3c81c08b42d2b7b8cca424fb8e45633071dc668201fdd020ccea0e6a2a4e81c661481c66960115b48f29d0d65575438e4c473124fd267911334723533a108600c7fe432b53169ec1605998e6331f80e17423e82ddc5300c7f277169ec2b029aa219a867e1b0863fe9e4449a3337b3ca4110fc093b88ca8874523e4c4efd703a222b1fa8818a539089ca665b025124b2d8dc3a3326948040c6246e490e824447e07420c4524d1a8fc03420301c920184a8a093a770a5ca1f8447a77030484911199368545a4224da27953eb3d3e22334f67)
(k 9 18 0x3a8fd0707432350747a433497ae4fc19804c54313c06d2ca097d508f669148691497b4d72cd27d4e78fa01c16e205512facf1b313d8a5060c59ee229bd0164a8a43a3107592f064248c8525eb2c93da782fcf598c59342178b60b43049242f3101980504520f424f7d13c299e4b6229327964a42927a4e7b3cf869870ac6b8e05865346a8c4f5b6cd671ac5e038acd4ce4dd30e5ae0da7b0eb57308a0c1f90acc5b6188bc9a2b42739e55a2b02456ad690ac9844a088ed21531148d22283fe52151f00e2bdb149e43e07fc626a930fd22294dbd0cc19852a6727906e98662908b38180edb41952350ff8122503f58b261a41c4aa9310d406719a552033119b3d0beacd4437a246c5291224dea2670523ecb0d452ce5b690c43e3f43834c5198a4a93b88b38188ec54987c5483b481e92ca262330300522d22949b3d086d26b3a7862c50fa4c31a103a621f0340d263ffa6dec683ecb40ab59a409c4ac1a9c4323ecb0548f0608287bd158fe0c4337804d4c4111f95dee19004af3c3f249bd9e248ecc6841c284e2430b1d8641d02038fc06fa3d8673d3413a660e1fc0bdda40cda41c821663d493a2b7b82e840b55b32d)))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000000400008004000010000000000000000000001, 0x100101101455d5549011100010000000000000000000) :=
(br 144
(br 156
(k 9 18 0x12294d1086e41228e22094c0ce401cfe730b4d9d06c2a238262c5d27053308d03c75ea44ba1a5129aa12f4ba129110e06bd2ec795aae29b948929e3af4ba671612864ba91083ca5dc75eb98ee373c80d12221a6385722a6975729e0641f228653524371992c6c1c11535243a23524d2da09250f2711b0e9156c04073b834008e2a12e91e441e0c4900534ba0a8c80b0a3e004826925134332687fc9fb070902ce60722c340d441d4c9cc915d0febd0cd460c894ebb851094b97cee3ad2008e4764e86c768a34885043b5f53001490d8487c69209743b06458344e2d03372b0ac0220b5c0202c4203419f00c560120a889201690900292292d8282201a289e2901826257d9c1d9ac340a010024f7f1c8020d0a4065653b5c124bd2014b4290c80e362c0302a494d48868c9019c95cfc481227c0d49f116818742b3781f6d2290281d23e41dde5b028a9b916470061ff6b80e039f32868064f9ca9cca4716958140c8241476032716c5602823791c4900a8d49238a5947c99238440306a74563)
(br 164
(k 9 20 0xa51cc4221897dbc3e02c220128838fc24ad0fcd51a108148723a186e8b3e4c88e864e39dbca92282d4e7189c45d58b5583a22eab8d2d1c73b7aacf46f25c0e6a9388a968e378ea9713a39f9a87e1d9242dd21f96d3a49158eed41e874ef8b2ec609f61d050ecea166c924eae32d8ad14028feb65e7cc4713a88e491089c9d5198828fccc03ec3e0a016ca4f83f4c5bc990584946664c95a892e22060ece23a805041c051bc8a1fa08a41cd75b353c46611008f91e710ec9d5199c58440483fe1f8b37a8819523f9d4713ac88a41cb6208a49443da914759f2888e11379c4b6a328d48198d086af54c83fd039c4fc7f2908862331398c9722a39323f19ba88e9731958440c548440693071becb742d255ad5d2431d8fc43751b53e5fb27c06ab2eb187e450dc7816ae4786cba57330debe0300d1a5d6921938e291114f)
(k 9 18 0x332d0025b520a016f43437108ae39389dc1c397f1dda4ac151488431259e81d691b829691be986e5a169095821348dc3e5604bf97eee5481231218340ba6320e6a0f60c12092e61a0500b065a0e93014fe4a0e70b263e02aa4f20481c6a3d0d01dd4c6848d1c42b1d348fc3fbdd30668f04a040d51033f81f246f21856016923c026202a03793734a04e20395856eea25a6a849d71e9687c3331068121932b2c620491419668e8a4090cdee9926189fc7f33478281cfac83a290a4ac19188380a0d3991631638db52733704b3132a28da529b959fce6a603a8f9cd14b18187f15818a45a4311601451690c126e1ccde0607005fc65194b09ce6148741d149c834ac028e9dd3a3f076951116470fa883a62ba6a5a9157a378d4d209310368f068d45615388a4055309683530599c581a015159a193f88699148640ee20639d0687a91b445072256d8c03b19ade86d4b9140ec635835c4acc46f279f5f1a41d41248de351f0a406773f9cc20a246a8bf12fb18030598c028aa601c64bee33e9e0c41227158cc2a15b99a8660c93a5f0caacca62333514c82e3318875f0c989cc3449219146379989ccac31599f0560be593165b19140c036f21f2860720b02c5818c4267c07065d722d701a8e98923100a710707a4a0701c04012b1913a1fe8a414026aa25a0325b04de80d6522032330d03009a952991982c33052625319de82af8065f1246412563fb014920742a438b2088a933e894fa34d)))
(br 84
(k 7 14 0x6d8bc0e19052b8a4638ac7e060c8333f8081a841c91638cc7fd7701cca1f81a0d18561511c0215073b8d695191241cf39accb490a9cd16274d108191a711089547eed82a65b2a4c2167030490700c0e4147ea680ecf10d59280eae006cf533ba6884acbc43149c6028350c1c059cc6e8b4d030018d1b8190da685151faf)
(br 156
(k 9 21 0x1ec01778c97c3b3590512192f0642406038b64482824ae5e1d81806292a85e6d13a788823a2818e2552f0f824059c06554ae860113c6545818a5145700c4ff451ba486e190909e3b228a4060b550e424ae33e40604978a4f755110db450481814059e342f00c24a390c2da3b5b6c6e2702e57c46401a38044771c58d6054300143e581a486b034390cae01865b68e2aca0902fd31dce438bcb00d6d3f61bc1be58195d964c2a8262ce66d2249d7c09224924d19328b667fbc5168a01a445e42018bf6450420772095f639f00cda0480f64412a80d9464884aa2b018fec8e6533b1d184324f88923797843196d81ded941209be209193c69c56c7da0fe8529b9466539ab808575593f4446306c58e73184804144c979542fd01207d95c0e0d8d8b2911417ea2d952a0bc459c6bb398d7d4e9e0244f3ea715cf)
(k 9 20 0x519678c40b008c445049325fa918cd6453119030c59e0a9ac3a6e0c8198c650be43277070747ebe5e0383402093cd081fc042d02062a91d0c120c8bd240702c5a2f192f825b79eba1168a5b028268642d1fa4b0649756210703014aa212f1c82fd4f00a430325cbc52388393c6a7e1f894524e1b607da1cbc264feacaa0503ecd6009576c0fd03a73109c3e0b1dedb2f1382d5c43458bd543689d3c5e2209001f38ed56290bd5492a6074504ae85e04e87030483f5b6d504e4b24d48bdaac665014523f1a62bea105b2f290b65e8b05a789e561c8322b535c8041c0e979ac4e12a2c4e2f428286216278ae0e19115f0112902b34be4c091c8d4021498801d74a8c64e8427b5414960b59cf01c8208802112a9955f21742c6311ab158fc9904f93132c896526038d405521f95bb818956bc589c2b9b65516275515a782745a78073c2b8246b2a4f0010304866932abad7a1a367))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000001400008004000000100000000000000000001, 0x100000101455d5549011110010000000000000000000) :=
(br 156
(br 98
(k 6 11 0x6e7613788220b1d27e0c4fd8cb7ce501a0b5f7980dbf0619692ade21c8eac54a52a49ca42194117202390cce6df2144c44422715)
(k 9 20 0x493b0ef252e228140601c2cf81f1db8aad3a0538c5f190743c3e0780ec21db11a40a450ac1809e2371122e692b9162c1697ccd1c2fa640c52451f00c692b8143fe151486e9e02865160c03228140399064835f0f8085f1514a3cfc683a61249be831590e1b960a434720ba272e64e507fc2e2293de2835f0c8be3a2f94d3ac21f05c3a619f01c90cfb050f20ac9338aca4696137c0c9c06804b43227ec012d1744803494485c3e199f1724b42a260c3e068186725cd34030043c8e2d3ad7a832782a4f209689e1d87c55e24498452ae20cdd26348a3682c02279ff3a70d523835360c42a712427238a9ad06a70f0dc33569e26f5f168780e0d0b83ce37588a910d1580ef1876d833c4762db11081f4f920ef4f01ff0d156a8b8020d0c854dc4b5c82802330a88c9a1945838d5d05cb6070e85a9d2762417249b8882a892f85c5f21271162e977886114b482e2a4590c189e21a70f81f394ba2807d93c198aa2a5d16bf3f1a2becbe14888e40e99bad3a0ef18845ca2938a83a296c8e42910cfc481f23921c8340d349252e4f90803b6b4a1cb62a2246a5cf19f07b9842150543c0a8842f3a89390393818988a00a3a9a32a72485f130ca9c7c45338b432423481e24904b45d5f1504c3f22334225337191251ade2f864872594ad09c4cad2d4985a0991e486f0139ac4521ba349203534a4b47c693542124c699813158683dcc151b9a4422b6f938d249034548d4f10888180523b2b6401328f8e606320b9acadc95d51))
(br 164
(k 9 20 0x2782ee3258f4c5b2d70783f038a58a31eb4b6c59b1eea974450780e9243cec1c0ff44a3a6138925a57c35db5a424ac4020e2903bb27a1f0a348520bb7e6c1e198c527647c228e9a87a2d92c4b1eae98a782892414162e4f11c074dfe79292488707c9c40a493b1596cc4029889cdf640d3469359241acc67c0d622104ab95f0188562bfd13e3a2513e24c2032e81e2501b483e351880c72427ab208b541e019744a08447f81cf91da27ab34e1184d00815141d46b48857c6944c2824cd998f40e4c074822e0cc3dca5f4910cd93246108fc4a0f1244a371083e2524a0cd849d58d050490f9b0dc92b9232907452450c249d504a490f8521c226f5c87e5d4b5f17ee6c995c91b483a3d124525b09296be6215a625f1d1a494922246bc4853c1a40b363d108fccc976285fe594492e4b97d6b3aa53f2744ec69b8cc92d10b310b5e90f4b8ccd107ae4149c0de7fd2613147e24d48667acfd3107e6f311b9c4424ea2189a42eb914d020bf4c3924534b874a26e2206260ccfc7201088c42118f19841993885322d8882c0c0f1180cef516909)
(br 84
(br 98
(k 6 12 0xd234aacd61a84c0997fe1e3aa36f8640d34ef648ab35648e984421aad44e5192846e322dc61705ee43d460613a8c18b79840fbab0728c1ed239aacd203874d3d)
(br 74
(k 7 13 0x6901f65a0a9be8f5dc23bc6507fc63cfaa32c6b8724a32ac8eef0df9f54151bb9c0f653401b566f07c90add1ab37c6817e8682d368b0305c748641f60ff81924446f00e039b64d5bbcfcb91b84907ab610fcd2459340c37135bc92d126d9634944c13044b403ec92658dd7b1)
(k 9 20 0x2b43c62d909e493158c88e605159967a00a2faa5eb6849070bf9988e6311e4ee2adb262734389f7a61a399be0dd3330cc14d946831c70506958181a02c0f90687fd964f030062e252b8a447d93d2d231fd3a0c5967f278181d2e138a447d93d0500c2e3364868030d7307a3a030741e9881ec82e696d30959a80f278c40c3fe85fe3109e0632c0c627a5a64c291879eab641c2e0f910ac37b247a62371dfe2e06068f47e29648a8fe3b648e9ad18029bb2c7a47656c8369a99f2d3232342a2b1e9993e8c27f42e4b096afd0becea93c7a621ac1185fb1ac9ab316593ccb348f5b29b0c4e63d0d0342cb4376c9bc7a26c7baa1a648347a5746063206903b8918466b0ae487ae83d5896842372481e9a07261bd949e6389c720890ee74587fcde07fc6e0ae893ea89d330d21a872488a78182b8f5164f03968885a56854d50ed8a98f4046fd91837d81cb52266779a46e6f2285c9c3c30b4a241e8793a61690ad24ae660cd94718b54c7a1e02055561e0a9aa690b8781938d21501f249203fe5a138793c0c0ff81a0632e69a3492453118f4041f838042ae60aaac9fb4034da24030f7683f0343f2705a69d40c492684e49159d40c460e4482c2a0a1ff00617e107a78060cc0d120c8140e9bc20fb0748d1e80d411f84e9a0b0312416ac42de0ccabe9108187256134ffa3907873113)))
(br 68
(k 9 18 0x834703f58a5ffac4da0a8951624854d232088b73e47a702e256909c6e2a0acfc1ea817194f8348b925b427c5d7f2445160a41745ae449371080b6c197fea74f0540bab378f4b6620e8690119aff434a28926915231680e83ed14d201dc4695f158508c753480fb1535af8b90a2641c3b276d09fd5fea39723749808c403fc66be91178304572a3a71845c929643a088a9920d05c18234e0898838a48b114dcdeb9418c5a44c3c458667e0b0bf46b9019b092290ae4b6415352f8cad2129ac87152384fe9acde0247d91bc7ea3068d7243c290784a451bb8c0a0b8946ed223a7cda2b360468a1ff2fe5e31b07aa0048e1e1911c1713f48e2924cfc1eb8f45fe9b22e6d649895613f4157324c684fea8c5cde4b3296c7a620968d67fe5b45aad71b67c7b066487a78fe4fea0c7a120053c016ab5e0cca09b14d)
(k 8 18 0x314193c53be1c41cfe053300a0f938a5cac75140293c74311594c48411583c2a3f0081474c50fd7d221920b08b8fe0cc620f5f0539c9ec9344de83468089e874687c599129999520f730728c07229ac8d064f314be4f8d2b49014925580bf6adc60fb3852e34e312d0e8f91c60fb258f50646c385ec80ab21c9c54602abeda1a3d0f07e16cd448e724c44e8a81a1902988760cd7c0a1931118be2ebfd00fd0bf4c42b1a8e718fc0e119bda25b4386b9832e92488fd07b64c49e5606448566f29014190650e8346a7f4960e0c8a552530295a488d0714d222ec20de0f17ec871e859b78c24879b416a668aa624c431449244ffa743289170fb9818987e01a0cfe6f055dfae25c8c506a30184e155aa3fcb7563f8f47e614182a830640d838b03c909)))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000004001400008004000001000000000000000000001, 0x400000101010101455d5549015110110000000000000000000) :=
(br 94
(k 8 14 0x5f8dceea921d7a7a0d3b70e1b310c86269529527ac9124628a460881e0b3487ec07839a404b41fd81fa258f5941fd8c9458cc7f66a1e9e3480466b718a846a050d2022710e2ca50701dca2d37f8dc3dbc1ffc3c1123fc668b0096835c3fa5d2d0f6f03f960c011e93c47de8542e011e86cc43210f7a620f07e0e172d832f4724103002372d18837deb865a49e036f0de0a80f1c024792c2a01f33103f30619239b)
(br 234
(k 7 14 0x4915fec93b8d45ff1b0dc154c8fec86219bf1634b41e43fb27add4f54d134af455eaaf454150527c69888a691b83fb0102a692dbf2480117e80e6903f62b16278d0f18a310f09e77348c52d18a5a4862691d1a42217350358b3989c3cda1aba4c456348c17fd3cba07e83f6d107d883634ea97b1a00adc2a1d8d20b37fb8c7415610f3d03907eaf7541bfc2356492319)
(br 86
(k 8 14 0xa895080a894d4d8f21b528c5ca3882e631acb07dcae101c2e6203b9a683117dcda48221724847ea93ec6ff0b4634c41fb8aac3649124de6943874ea83f25a17fd498a68181a310c5251207e49f96901b0193755625a6e008cae1268c5a4310db7c5ff0c5a4ca40aadde92960098e2265709bc68a80b12cb507248ac13b6c1c7bda9b0bc69886e03b89921b3280e6531ed4d8c83365cd8028451f26d8d31031d03fb26b5d365a4d9355611b11a431490c4446e2a64896e209c965a35ed4d84fb46b2437ed4dd888a22f6a6c23173d1d0f)
(br 101
(k 8 16 0xbec82811c924c211072c22b11872111d2e4e60b0bf281c94d350e43108ff0798a4a64391aa04740d21b99028f0950c922306268d41d26924b43e6520c3cdc8fb90fd83a14c8c56078308b1883f9c23b583490342d0789f922dea4839531d370101a7315f693449399040fb1d2d4fc6d0dfe811c85c74f43340ba43a494b20c4b2083525023980c0a1d37256f1bc39611181fb06e220e2b4905d42bd1248c0e2a378dc755c07d9143a0e5c43a1163bad9233061533acdd08d41c439bc66753108a244e08e389d2d0385aa6c74d1a8182708819349107274d6b46ba986639ab4629a06018c40fb15006313da10d4745c2488a6c160121886ad7492c3aef870681e195880c0fb370347e336f25df)
(br 81
(k 7 10 0x743b0d8b80d43a0d8436862de2c11c1aacc5241f10c2ec22ad24861777878a83b450db9c4917219d2430b0537ce2378ec92710d0c41ee9659248a1625ae42703eeac170af787ce43122857e989b41f6458fa1c611d86f0f39279b03)
(k 9 18 0x2292184342200bb4229bad1700d009f90c729af24d8e49a75cd1b61f1e86c373080537aa5a20d843686158e85ae13547d2408b086c316b866d72d1705c741157baa771f498d0dcdf64a0c2286308a7363b0dc31835d087162fb0c4d7ab6f0c48661529fa48ed4da98441a0b1bdc40b90c1724cda9b086137f9246641a19145352b79f9287e3706a113ffa28de754909d5c743cf53a89c0f1846e3e2a4b41e0fb2b8b80fd188012d194312d8d078f95d24b94184436862a0e1e4450ba0d353692205e41a4a0ba6dae364302e312ad74de926b8d90c2c2a36daebd0cca69b4520d1fa6f0ba1e9b174b4076f8b4937050b48649047e8fa4c6892110f556873109c024d2d0ecd43c0b1bc04ab24a6c490b1d1f828c7068edc40f0f81f66e0506a114d8784e57ab1c4961a03ecdd4c548c1c988d50661548b7418c446921c82c74c21e1881f61ca6e6b521c8342e1e07ab88ac22a228540b1694e3c8b37d9bc143086277498d0b708a2c583a7a1891822c21e0f8cc178f1841eae18918a82485c79bc166e849d63a24299861cc43f3302ac5c75293843a99d4e752e28ccc43e52939161fb76f06f490b8580b07d92c3687311156e8718ccb7c23fcdfd0b33138440b128442b8f1e1b8ec7e454393a61058e24b6386c920b5303f8d12661293feb513fee3079b75236af4948d1cb8aac1f66fc39883e0a969159603ec0a014dd1416015bd262c3562aac531bfdbc059c4ec9352636e1d9bd6a8305fd3882ea41e3e37cc49237877300fb40aa4c245530a866e21c4660e31d1496a67205274d03))))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000001400008004000001000000000000000000001, 0x400000101050101455d5549015110110000000000000000000) :=
(br 68
(br 74
(k 8 15 0x438b148549169a6c9f2269a93c1737d08641b5b8d392850ad8a9a0cfd5483dbcd82a4601fa2b350a75269191bc4e0281c5623a9f30df6e255faa433361486e271521da434998af4d34b40dc942ad2ca1bd721b1340a29370dda4946a1391465229ba58b7228a4dc543f543562a6c4f0074d343721b2d8800a2d24521725069db4901ca5ce6e0b80e935614854d2c212984d30f460284408e8cd52d692a6f47f34b08d2073f044a41baac3f6417498455b420a48022b14985a425158b83)
(br 82
(k 9 16 0x13453478a58f158d169cb4d2d12c228ffc960ea13cd187e4ba04326d83edc4d4b9fc1ea323050e57e4d2b1376e27c83c163f7505f2d17180f17c83e4dabd6d8f434c43530afc3379ab45a320f0d5fc1d0ac79192d07a68250b884666c10892d2467f710fc4d050541a43ffae2e658a6cb859b6db70107769308687452125a4fca972a8c540d0e8a47e62008ec9fa0df6d2293c8584612454496901158d71185cb57a310786a6b985a230b4466201cfe46023b11124212691421011880b4910f38565226846660a1e22f19d2823cc6a421da48a97ec95b9924d230c457e855b4220e9b83807153d698b052433f887463b085e7422fb07f40f51db8ea51bcedc323ad683a2928cea050cadc1c7723360deab1beff5c5f65185c0fc3edc5b868ce8c5f7369a0680432f32305442431ff2150a42a42cb348236d34d1eb952851190a219ba13d47)
(k 8 18 0x146e5d50039291057d6531996df8de1eb285f2a3f302e2dc5f2156988cdc8faa08fae5b62168da681b90c1c5f22de8491568bed1c5627008470bf417f8be6dddaa12d18e47ef0b934d43903a8e110089c1ff005bc1cd6074369a02c74d4145f9292c02271482f91486cd51401148234d2d4911c47149b84417d9d22f9e321d2da40e9a41c5a350b84403e41fb1734a38d3720340a1117248d847b72146b5a1a85c364f90fe8aea96e2de2c662700df88c351989c56016d96a6c843cdb5e9024a05025f3bd08d96ac0f1e77f7a159df8cd30e471e7436e5e994230d05fabd0a83dd47991808250fe9b51e6c0037a2a42170840b10aad942513f55647fde93dbc21268943a8e2a52e815193c5ff053a8345f80f6e799187fc1a4f9ba13d31)))
(br 188
(br 160
(k 8 16 0x1cea6430a40bc71a8ece21056286450dce836b1773ac5a920e22c2a86f25299aee0b4ba74530cb37ac1a033361b22c3fac3a350d41b24ec8a83889d965925e40d9263dae03ffaada2e0a1f86f05068570d029bd241c1b054920af23a4b476191885ae31d81f07d36d170de92c9388fda4cc19348a41497f43637478f2e20da996807528a62dea170e8c403e2f2cda31d30d8295849172b86c3d4186c49cb0f2084387865240fb0e86c1424838140cd241c0bb22a0544bd2831b8eb198380a5692d202065ef68b68836d038f76e140384b6d20b49e463a38e03c382d1ba8db41e310d86f5aa2db5960fb3d48f9748ee6e49690c61c1406815b462cd3c8d4081ab77a8c7d064592da5b4621a189a417441262d1e0a816f331163173e886e87052b03)
(br 150
(k 8 13 0x1f9be1903008fe4a068045c560f41a832b034620101a030a009683a014689f6c92b2353034028ff5322beb4d87e0dc98103a0a0b0340a6cb7b7c711d0de5a3f8348b4137cda491998330e82bb83123557a26f056385fd18c38e60d264ff3a6f3300f4a7300932039cd323a563f8823a6f332307a3b0b8ae053200e743a660741456ee5a029cc76010797ec9008ac7ada9e6a038ac7164948744f158bfed78d1a9af060b4cc323506243469695833710cd06d19b17d991)
(k 9 18 0xa4317f52e01b89a503d607fe1a01036f20b1e1e41b163100bd51e6138bac0e56015b2433139bb8059d01bd10d0e984adbe158089277c855fccc379c8045ad30c47e010d5683903168641634864fe021bce606530deb01c3f1480f7c725280c340a188e21a01029ebc846864141a124343e47d93102c1ae6ee34834721d01883808e54c011cb8a481a73758140c348141a6273770e4533b8e8ab3902819e958720e93ec1a3f0bf27f57d82c0b0165a17e5cc0e740d15f69d169f875c43f9cce2022b028350a194933233d4e60d08cac027f34c86f32780d00e2b4d5a4606a95064f2741a2fc9195a99d617158a41a3f034660401a7bcc8600c575a2fc8df3f4ee291bc8233965b1c5603ff309c82d4d03ca4e8ac4fb00c287e73348c40d993f8c99e483112c169ef281014cc45348e261149a74dafb239d023ff7582d5340a79e403a1d023ff06d0cf3b3bf2232c3e0230b64c40049f533aeb3ff28176d3c88d033c93806790d8101c01c088c35cc0ea99fcecd93972cc20294d93024e9e47629e4b981b2fe81b05157f330640e9905446e6204e73ad20f27f0cb681cc4140b3f8ec1a970fc2fe86b9984cddc01a290c43cb0fe2e57358a487ce0e4a427e585c75a4690e801391b3705c911e8ccee1aad612b35)))
(k 8 17 0x1991039dceb246dcff6330fe299169b7c6fb02d47245cbe706310701de847df48adccd27af47fb0ec4a0d1e85da3e6298942fca620ff62e3e0447ed27528c340e8442838a42a1fdbe492d00fb0beda25b623e4d8054b739bd6a2bf42e258707e9d21fd05415e973c6815b56fa1d1c410a8a46922a6d6e05433a69b5b83f43516efd682fb2445adf9bf31fd505cf201f71be66905a850be494d346db15cd212c38142e1f0f48ed117d98d085a195180421509a81eab5aed2291a8d2a34102e9f9152d2b4de0ff98ef8695b83ffae31d11af423d15b54d735f44b6160c4705a855bed91c0fcdebb4435188bec379687e60c2b00a37c928ac7c3216c1ea8bff7a5886f912103a0e2b5aa1c2e6f310329215258f83e1e87d0e1731a14fed)))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000001400008004000000000000000000000000001, 0x100000101455d5549011111110000000000000000000) :=
(br 156
(k 8 18 0x249954e13066059b89c5c0d150985289208344bbeda152826b1b82d367c058340bed0059c5f601b720e0501eb899256c9154e1996db24507d8e34feae4921fb41006d94d33b7c9c25538742adf05c921d0aa9f661c0cc0a4a27104cedf2feb8783f3620dccf56b15381e4101a9f647c01a143e7f74914d712c38d1250a8e5568202d35aedf339387ac51c8b008741fb739568e309cc222adbe2aa707f407160b738761c8f19b7c5617271be0115b5cbf0e07e4be4f6200ac4150cae78d4e3f3e1206412da9f4885a26028db520901b39091234e9c1e2a064437e9109b7cce032feb8248849fa5a19044021f651343c01b283d140f885be5a03898d4f)
(br 86
(k 8 17 0xfdb440f3695c8a033d1bcd66d2244fb248923d1a9bd129a4480c0edb0d4160599a78d3136daa3f2c82dbe05bf80c03219646d4d052705713ec9abeda0309fa6d03a035f37b943f438d3113264df01a29646d46a68433101898b521e884fae1c81ff1ebe66518d406219248a1ab6ef8bead6ba141d638380c4c441bad4847ad53296a372d5363508b399f20fe423b0e928d4e7e3074de968a0899d243c32a77883d6d16e3c039cd2534540281cb62b39a680fd5383f66f65435d)
(k 9 20 0xeb3a8a8a45a910f00c03438df8c92105147f3730d598a5f1a89c0a2adf17c345073417c1c0a660d4b2ac2a4b8712cb6290aa386f073fefe98b2048dfd359071a82b353bb4c14051581d7c115b4bf6d10144f9a0d5d70e414735bf8866f290f0fc81051597c0291457b30e21d4c1619358681837c38434137a1ea40c4e27f899880d8b15ad43a6b186cc6a0546e9fd238333e7591c012f8bec0501456d40e85414030e413587e9ae8b5340f39cd6358591207d9b4276f2c95c869f904c6b72d392fc4131ad08414b81a851cf4471482e05248a43c9b16c0a2b25b7c0e9c0299a2921ed9fc4715804520521e98784b3b1581852028a49b0f1aa3b6a687713a94978a07fa6c2ff08ff37807c52fda85fe0657129cb427a65138d033470b138c4e31e8834211dde4345548fca53b87447d56d1e83aa38fc9492015383f255593316b700b6a084a4722d761c2509474ee3db50f0bf63d310701848012084a6c0091c220061d6aba0e030287e0313ec022e804012b3b82adc226a1e02965940719844722943c04994980d362d9b4066a0abe0ac0cda5497ccff1331216700a0fd974ae1643cd59c2f90e272087cf8d106e129261c25d10f20b683b384d882906878823511dfc5203ecdfbe0f50ee3150be482120dd166a590997c0c0662b073f87e9ae8b53420988a40a53634291c97c139bc034a01f146a294b5d210020f4164fd0becffe0e121e18ae48e234c5326a850a94c8f43c620e134246894420903671f)))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000000400008004000000000100000000000000001, 0x100000111455d5549011110010000000000000000000) :=
(br 150
(k 9 18 0x1083fc07faf83400859a841031d87607eb3d7ccc031e92a108f4b206f16783f48c3310e4a9b494a501aad2c1c04358a5148637110fc06a53f8ec9c0781fa0e290224e06216336c12cc844ee1e3598d420fd0902c0b1fa54064e6b88a3727c888225f17ce4cd3c4a92a9e17d8cda4f904888044f9ece7b8ac0780a3ccd422840d2736ed1aa2132a840c1fa1242e061d80caa198b1b652a505806db3f271aa1fc0c338a07ea28dd9e0235daaa10f0cb3c0fd356736a881e9b0a20089493424b318fc561ea7672c807b388d4e4263194e6de520654e2717017d5148b494d6a2820025aa11aa8864b22a209ac99359dc3c251c018040e960388d0a1132aac54ee284066f070c8a47ece0783267030a8463b8566cceef930de332a99c0c5a01b145a1b420ca022b563f51678a5088a4072a3f0861c529f92801074109b7)
(br 84
(k 5 10 0x3bdb60bf3a4c5a632f2a5263e6da4d9c1f36c3f5293b7)
(br 162
(k 9 20 0x458f41ac0a1e1f0088c677f5b272480a26838a50cc609164aa2a27824861ac2a954f218244f9e05e3fd670940112c52cede42cf2184605088a8259b45ece424d679387da85b2722d0c12150d647e8fc1a8eda9083f25093550c430484f21b3d49344d9f230fb9096b5290a93c3200a5d8a37804fc162c87e5e4604a0ec612a783b3f05874270fe2c0f9e3359166b03259bf41d96cbc56128e84e87a52590b38d50bf4b6b2338012543a34842ae701b3db5943c1d0a4070a1100d64ad31a943192aac1c120228ff4f358199e630482206089cecf04c781f26337ef181d1101a95fc3690cdfa275a81f252ce3280ff0f006ee4b0791874009c89eb50188b39081207095b6090184202ce332a8a0d4aa0e92d9c849a4916c4e86108487e01179ad0e0595446149fc068703a944a013592d9c844c8749492e30a92d3d14478d4b614805148412432a487090f93c2162cd9348ee427b390cb6490481e1d01916ca190010fc919553e1c89eb51167210ced6128b2b661082731b54967e0b03045a52d97838d601536424d3f93a541289c871d21359787e95139ad8c3c2192c3f3c12cc8e416660bc3c0f0301f25b7f110164e111d2431cc5b3ce60793f385eb34fa2c75114901416110866c9acf0a89918b83f09148128a052180a2a2185c650f87455088bc6a150aa8a6f5c874043c841fcf9bb7)
(k 8 16 0x1a84b031b8746a1f1783b11978b46a5c93e8a0647dbb8064507a4c01a283c3a7e3967211ac8a5286445b8c0c6e161ad1441373967091721f07874942f01b3800b289c0c6a1a87a2a781e07a2a9c06398bd3c3e094900c212be4b6720d13c427e539ac9c6b10a3a185e2700a146a3989ccd0381ae63981c2c65260c81f191a8bea4b59222ca486150f93cf5344f13cca1f5b4084e75b981b027f79026710e83a04f2090585e6b92218541f0158d6c290681572f2388743e0b07190bcb68105a2f0e82c1f266d640498cdc86004562f070f064b91129138192f4f172432f1559a631b90c9c020a2984402270285837050590d641787b8c021480e0b1cd4964dc0a16c450c0527936729c12b112c5204f19b852d6152590f1f15b7cf))))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000001000400008004000000000000000000000000001, 0x100100511455d5549051114010100000000000000000) :=
(br 84
(br 158
(k 7 13 0x172d218025e1082e6d730bc96458b48434138b48492220109c6f1387e5140c2945a4249218340ba24774a490ef19780414430f8bc3af61d912732e4e60e72bc85cae221d98c427b0b8bc10819722e222182279f752c086972371085c14541292c922e0d458042a430162e4510a7c0c7090c14060d2f41)
(br 218
(k 8 16 0x12a0a904064b83ef84151b95c0405a94962e572180453157302a412f4aa3b2856818662f8d69b280a998fa1c0a2f1e45e810a816017702d48171fd32d016ee37b54149585196d0521508814b49b1d98f523c8477db60603406ee85768cdf8da291b76d961bca44390c7c173197805059441149684a490b956467a984aa862af61dd96864b3788d03f285cb13a698c0c0b81c0a32c1784cb034d06f0b904021f9cb01afe1464559af841c8154d8e193887e4e70ff90e01e38030b87e4e40219054920ada5fca02904490584542630393)
(k 9 20 0x3a430ac1a4712c3a8a432910caa0138542558b2589c543b4c8047b99ae4024a2a854393321db607da242a63012182a4e1705d12430a9dedb0a80eca68aa2a835cc170399caa2215b7c2a4e0e82a6e02f60589c022185402490558f64b44c9de140a39138d62708bd8521589c525506a680420bb8a5ed146b23f50c016e6110d777699caa420ee3b3313886db2d4d3d8842185d36042321a4c44551c3c0721e52a643a8a570e50c1c9d028bb3867a50e8e5bea6076728a050adb286038a83a3b0a8bbb972a50a8a417219dc160431bb82ea61a088740215895dc771dc3aaff4e805041708b64821a0e45c3a0baa89c8681157b12486298cc34f7265e0d64b011b884df0e6350854df2490e632f05dcc0b010a85ee71bd146e15d94d2adbeda1e4826d17a6844013baac968a3c82998ccc340e76111507d866db0b884da1dc082f33c98893818020508739019c64b19a1d05cc1c92d049c0a111738cda29570369d819c85c0b80f7c443b0885d543b39a2c2246b68174d330d028a8157399caa2b6cbda18f802053dce6111701416012500c2e112b8aa160502a02550b8bc0d050fd8022f13414f20e7db4d3d8445cdb250fdf29fe41b80367450a80872eb2ffdc3406a54821f47e95d0c1242ece014d05070cc4d052a8f7070d00a2e077b97968014d0738b914e4346f014100c4a1980ec22131868a83086844ce8fd4310c6e21057719)))
(br 80
(k 9 19 0xe45d95e22a379242e0e0e994168204c4445038546b172f3440a9b9144fe227f84c280715358151be144c8eca3e0ec16c910457c42e1f03029a24bc545d16384262a09452b82e06be1167303fb0317a080373a21202c240a4900816017319c2e6b0e924bc47e876018711370371152818943a0741472114fb654e6b17271a623d9048370e8081717ec8051e145fc91e47b8921c026e22358741d41273875c546705ebf3d8259f5c1503856072d8769c0115ecb5cd91654faace092144ff3d8240ae14f7c2099fc9230670585cd7b2d7e15f32a287916732382c2f02492058b0088733048ec02226e01406390583a822e4e4d87cd60144d1a4b1202c3a825f14a255c09194a4820f459502c0600888822703b850f796c8e60b08bccf327a7394ca9f13170bc490ea08a512ae1ac0c5b1f328110b91894115b02201e132c39c68913804143c540078400a9787648dae06b0fd9e70e43a113302a926b870997a28bfce319d4a06b98bf40915c7e2c2d0be94968e1184c95126071245f139cf21ee2a031316dec03551100626550b5f11d2af16504fc24732a085e27059f2104246c91146f960856e9c454d0222e45108153c9045c334910e5b288a27f5e203cb3d8857c0702a2c0612049141a210122e370301bce7929009e73b024041a82138049237059519)
(br 70
(k 7 18 0x2f0bf41a0104a1e41df04d17ea9ac1fd5c97217c9016850feb6a553e2e5b52a821fa205c11438e82e058442f1baa09c4a17450fc87b382f26a7f44038782c0b051701781cdfb1a1ee3455f3248214efb4784411f0e1139793e654a8891c224765e1fdba20bc4f4a8909c3f21f0db0fc8788b38890691237a50e979a26727050e627d14121)
(br 62
(k 8 15 0x282c5d12d705dae2501c4a430e6c8ce1f35cce2e12028bc0bff5c0ace0d211143e21166ac2d043392854170459c2a42036f87c9c67058840145c24423e4b003108b8a9161c15029be12a284b5839031085c01b3a2a249e34138a811158340aee3d8c85e3c868e40a2a11b449c2f0183c1200b0fcd59aecfb4190d6f61e037880b260923411ec32f10199659019181fa96428716cafd00a4604882461ef12105496212c9b40cca3f3e38d4e86250bc821f0812f0fbdb2ecde2030cc7b2be466a70549b38196b14816ae4b0bc073e4668a7c448403695048a07fceedb0fb5a9c329f0995)
(k 9 16 0x4642030b6ae0081814528713c48e2571082a02c8c87c5040c9b412426e2b9ac4227170051a4d651143a001b905c3f22fb07f7441d0fed9267059a21707dc68f2010880c03370b8efab1280d9c9e2ca71282522b6556bfd0948a0105c6b3c38e3008741627d10344fcaac3f255b8e7c008cc4f0bda1c88a16ceda8208814296d855146ed6358826b7083b410e854964f3e2087b051542c9fb410c3f2f60902fdb6e1cbcf12711f0e27050b64e770ba246e4b116d670130e138ed169f93ca5c2f04a9dace708fb0547866164e6f10d2c896cb5cf919082e210420505c580634d60cc3b02884962c43b84da2e8911008a842051b46603268ba249c048862c4b270080315138424ada8202e0b0310814cc210e9be16e62ac84061d2702c042133804df2a807d556226e3e1e1b84cda059b62c251b7463c6b551380417aa95c0fd8ae039f33c583e3701d5d0e4f80e2c440791f6418f0447da203abb6908e30583829308bf5c60f05c760b0280401e3a503e07d81815dc030f8c9b8421f29d9622c44060b00c6b39361c088143b56172727c014fa2c1bc60ce5e050ef395c02270cd5a080bf146b6cdb0fc88a8b0887c02ee2f8c872051d6b0995)))))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000040000400008004000000000000000000000000001, 0x100110111455d5549011110010100000000000000000) :=
(br 164
(br 150
(k 6 12 0x1ce07378793d2a4203e51413a784e9fdcf2246227da647e011127a49549b4c52121ebac84281fe527f2645247a6030907a06296580fd0993)
(br 102
(k 8 19 0x12a2906d5a9ad263e62450942486270f15c221394a0fb21878da2521852ae0a4b68f1109e32f1720f0fb5407e8dfa1fbf6d3d8c5e3139b03daa2907c620490cae1f2907d49196aa91b4bc4e138bc07f47cc6b5b93590c141617fb63113898ae270f92db4453c4485c4a9303ae4c4a512a188fd5a938c6129895cb12708ea8621881c94b20747a17311295f8c5744894a4bc0704eda933d964861e2b9480a21ac997260bf44ea66c2d516ef7398c743e4a16d724f5655ba4f417a178462276b06352b54309d52162189d6a6b112a4da720383a6d2d89fbcae0b8f4fd105f0e4fe8c61d82c229e2709e2201451300a274f3d41c5243b6bd99686038631331930761e23148bc2be4561e1894d480b0f6d0905e14b684c11e3450bc268605b1d7)
(br 36
(k 8 15 0x5a80908964bd149e6580663138a42403318864c55a2ae40b3ea57ca2ad427549e5ee13d0bf91480c9c29219ac6b1ae1cbd16341109f27a99084bf9e17b2c4cd6f06b6a1c9541aaa94a2855291e81f2f659213a4b61d3784a739bd145bb52f0913d25b41d0060780e241fe7a216d97f2d10221f948149c2c9980745b51283ec1f816d50c2d93a24920e9bc920a07630921d8741fec5ad0f564319ed4a7898891080a4f07fec83fa028b60b4f1314bd852078a6d4ca8709ca52d9641d8737879081e92da0943c4935852a51a9fbd4bc3d07f231a1c4a0e1e29230931)
(br 44
(k 8 18 0x10894c617804960453c428657950d64b1eec89e261ac2c7601ff8907c8760b18e4cdf5226064a98c4a818987c845fc84deca903802d4a5d3c06268610c3d2ae303d2de99482ea424c41290c24427b81f29128482f09b32c8f13d9731b910cea0b08822091343cbc13ca8c41f0c4862112ca899ec140f062060501606053fc8062f3b00e6ea54c710eacc3195e54f60f97f2543f05929523e570717021259509404846a4fe07c8b82504886541fd37988793db46f0b95c314365015cf43a5e27009f9fc079798c0e220743d2a7206a00bd87b684d2a89052102fb1095cc29507090114f028844c12876a2783a132f0bc142b3bc26572f0909a6b12988240cb913cc419128841406862184c1317828e4130b178f)
(k 9 21 0x4c166d3185212279189e420493c0c0f9024070584e8a2503196c7aa2e07d8c9e29014535203890f4426508fb952909243136cbc4cadbe3021a5258f4bff2a8222105b849352260feacc0c13599b414814060b1317fea53cdb2787d52462d98dec5fe849c64f228a4248e87c2e9a6d98c61032fcae9e37ec7dca2180ca44c1f09d53105db21ad2a64369080c1f207e49e1f2489e9b520b90c3f0580c034a358c43e6d12cc8221ad0e3d45129784a5b0f838c42521c866b0e83f68a3129a9090f094ae4f0170f0184b649f6600a1df70585c06620866b29310b80c26a4036c83e49fe22a244544ca89fe44bd886db3187c31044b61f0280d0cc6038eca9944c1f92c46257e8947ada228c6011d218015583a5a48f636c3c067a0c65401111d0c90da81e7595d8f5a024421e3a1798cae0b98cae1f8ac2e57d5ad05e0f4fd8e82696190444521988f61e9e0e0744cf62f24c9fb1793d527b31078071d0c849180b69f8b2a2f070182f3905a68063f1895c1612218adee6418d16547a95a62212f0f07e2b17844274500ca8640c179883caa0b09c0fe474860331134f53084d609502353117248620f43058f)))))
(k 7 14 0x96681eb14a825147e0b0bc1e0ea102a76450082c0c5513fc3e612ad0e1f6d02c240b03b30ae62318243e06cf193142f198a88acf188041c52098a42c0b188181225c2a4900b1818e943d2a7a121f710ad520bf3523a8f530142e140e84819814f4243e164bb30ae023191f60a1512c16521acc43e09031923))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000000400008004000000000000000000000000001, 0x100510111455d5549011110010100000000000000000) :=
(br 186
(k 8 17 0x54110e864e73307064ac0ef18f40315c7ea14d3da587ced26834546169a0a1db526204a663102198d4d037680b489c4a60d14dee6c9a71998382a5727935fc8d1d9bd12cd019b61f1e8bd0898350cdae35ad0d455431a27a0406d317a6d98ca27a1db4c61ecda3d84c74f56213fc9e816a91e812f4ddb01a0eef1fcf10c52cf0a82a110e82c148576dedb527462758d4a03e4afb52b881a5e128ab7380a1c1c5626aac2bed8e2b0729bddbf21a158344d008acbf65ec009581f257038321a00a37f8eea40f93f85a5c0e0d4d130020a058163a3c81dea9e87c2c4d34d40513c2a028541f23ff0fc02310d13cd467d8fea45e02c6a3132a7a6e780206958fc2b0681a0f47b3a323)
(br 150
(k 9 18 0x2111c3530a78875c2ac0ecd52230c806019961c466b21112491390c43ae4503fd3c18d4e7c68628d6304247f842c6db2189c0e540f64a846a1901becdfaf0a1e190aa2b0f508fc32524205b9cde571160ea12118542a949254e13d454f0c43235cf6d09e323f9a98a0325207cd390586235219febac82d8882cf50a1f82c227ff0026e450952a8e2543f26243876874718e998c1c311e98d0a0af5f8c31290f6548c0fc17321948ca818459280d2a57188dcd6020fc0e633203899e314c29fc0667421482cfe00522356dd707f663654edbafa63581e38c4a3107b30046235d76da11180d0424128487a6246e2843439e8749695e30a11b84b175c3d4daab7ca4091886209d74114a2725c68d107a569d9609229e84e54989658c0e4ced59b2419a9904caa1384936609d168aa11fb381b7c4b318640fd238d4038046a193f85786cc4f0acd862db3dc0731ab004e6563f3341773a10447e1528466390c8a4340c53ce5ae0f1f9582a378380d9ec82a4f6bb644b0b8544924c8e67961e3152cee159b18efbd9b650835d50198b6d22961d9243b03410d61c872580fea7edbd835a14db6c3277992190721c1fd2b4f676d51)
(br 168
(k 9 17 0x18a6797e4ec2be78583e0b8f5984e4122854867f1140a3a5701a52cf3f8142b02015ab2a16b615c528162b941e028356cc4c9324243f9ef2054041a630f5becd229fc26714b85e0505403939e6792c632a76388e58a3f6787d2a3a07f79e160e6a8c4390fa54cfa93705205cf0b00714e78599e3114f58623ee2254dcc230ad954bc03804fe05154bc970a40ae2a92331d31907cca4518c1e473280ad6620606fb4497814927ed508486093287cc6055b01472d57903e1e2f2081f20fc024209132db1eda97b6842c66107224b63c96c72869e04a5e0f8a41e9e6200f663d2b978480e1d5e40e294f04a18051f988d754310577198979ec120e79493180e0381fb1ead4d657093183f5744a3978723d4f21952e4278cb4c1e4ca045ef6530752a6a0f53c0f7201cf50c14179e00e7939211d80e1ead8e8c6496b2e41ed16a8d61d13ce40701074ec5ff3d2d50e210f43db7843b07a21038cb7c76721d8283d2387fc4a3bea076249239108763f9c8141eac0f319be0f319781becc65e2671214087a07fb45d4c51d01c071d7b10cc681353fd767)
(k 9 19 0x10a3501c0a3214ca80e4294854a142878487c26138e274b6c2aee2975978d404f538f0c978d535360ac6fb7305f1bda9b23fc021f97b0320ea11780747bd83f21f188540aa61ed1ec5530f67e1905a78d473a14d03e2a4f9b13511e479390c9d42913048445e508bc2f0902e682f009c4320a1c94a6c05990ea1905a705e17a3cc65115a78a41422263a8721129093d40a4144ceb8a0f27a148fdc1fe4250515a78442d8a4bc1613020d414221905e9c3c8adc60a2f0889824508982475028aa0b13310894a98022b0265e458441fee2e024e4ff20150ee456a6d4226a53d54a561587916523182c729ea60e0524b04988045e721a8645f9a448ac4e170e913a79586b9a0a0b810ef1a8a414acee2f05e054c1c978e21c8ce6856a60e9ace1dc3ae20fd08c603c2a1231c90fef84c1286eea3b2f12c7192828985e111c87c2f089343e53bea21c4262239011071c87e886217b54442195c1d5ba32a53ac4391c46331298387822520980e390f044725353ae0a45f9a08b445f2afe08a88a2ad3b84a27433d8865131056793))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000400008004000000000000000000000000001, 0x100000101455d5549000000000000000000000000000) :=
(br 100
(br 166
(br 96
(k 9 19 0x166237d579be6757bd9be2131c269738be8726b57c28de4711ebdec5927e78f80d133fb04d43506ad61a5a0b41296c0d15b32c8782e7f0684c0e3efa1d4fa1e350f659748f972130087f6ef8cf0b429d27f1f31c166a461ec04c1472144285de87d785737955e502df39730fa1b2387f726230e20a87d7473137d06ebc3c21446ba1e6a19c05ec6f8f97e6a07c040a8091d755e1a5a660aa3c733d6788c3a4d6faaf0123855593e85d0123a04342607c51f244ce0099c8e1e6a095ad02471b83caf40deb7caf2056c4adf0b8596db8289749fa3e0a99d624b88c59ba52ebadf33879a8499758356f15c93f48e3efa07d783e0f04c1b664daccea130543c791adedb80087afc4ebc278787f7cb444c16f84cc11f027a29b306dc2dc444f7c068aae9680fd238ba2a2e87c8e91975bd78b30b579f40103efac8183d590265b6e6719ebcd500123d99fed6f5ecf11816812b99a07b757ac8f8ba233381ee801088bf36e2b0d847110d8e4aa1caccd9ec10cdb04f75e0428eef678a86c8f3ce6d66fa6ed795e53388bf208cee0c2803011586c720d03564017b235f)
(br 168
(k 8 18 0xf750983815bb2a5d85fe0497c8c7573a32550213d2a6e92858b62d57411e2120351a29ca2e9cc3426d321af11e023f9d4d2bb02c881e07814b5262612e02269918a1f236641b14e64f926415398684c72050e21e1a5149ebe02462f81e262291cdbe807953e8097d1a42c73da629e45a9aaf0196a3705a381516cb446bb72be80c3a874163f2a3ecf9ec077cf517e4a6548dfe9917e7ac1a41abe3e17fa8cfa075d8d20705f6abf1c3e81c795e2aaf84082c7bac16552f85f019e4043a3f2a9a0810d3a88654fa5a0901c882ea7f496bb168780c75074141b2a276e6f82a57ca54340a7b006cea6b9a0407b70349e6cef96807b71becb67b7988cff63e5fcf)
(br 162
(k 9 19 0x395985c169a36c10ea2e331d5148b3882e06135b43e3d3a8aa7417a4a6f0fc8f572bbb5578bb269295cd68a121a75bd51e4983ff8f57a6e1576223a9a4060d81c5c1f1ea28597a0b96c1e71071ba5b388390807450bb74f457108224917485823d4569950542145506ba3f9f6e76b04ea2dc02dfb265e40393c056abbd600e0b3a8011527fa9980275eb5d06cd8115b8cc3402452e8060f16a3b00848fee7e4c18e75a9096693d83da0676e16dc4961115278470902a4f5d6d690d132ebb705bada8b14f84956b50027506bbc3c546d695d0eeec068a13cec83bb0d87775071014f4e86c2bd60029e761b13c54cd74062f0afa03a14ba33d3e950b1f01c8407683012ff4af7edad749934d53d115321f0902e022b06ca83f9f6e01e22c182e6f4f3b4b801f10f8aae87501016754533097d23)
(br 102
(k 7 12 0x3472f31b2e8f83c41a696c1e268453c0944c9a3e4f81c4aa22bbe004da2a1b55d7add73878d92e8ab740475c54364a3e6c8bfea283b737412946146a053f822dd4f3d3daed9c135263eba498981f19805ed47be628d6dc0d93d74f61f6723)
(br 186
(k 9 24 0x6f4781b81c436a1ea080a3b4fbf0b34f02aead40709d8817f4ed16ba05e90eeec6938aee5e0c25c826a91b300e16012bf68037600a013537d9ae80ecd20a2d2e1507fb1548d49d2a921309a43b00532b34e86aec0bda1b47ab3d109d0108b6aecd89879ae45b4506b70289a8807eadc8d0be6cc223d26c0d6883c1fa055ba889bc47c015b73bae99a94e7665106e832baeced2e1501c149b511378c99a207d87c8e5d9777eda1bc4e6c0df409c691c3fda448f7612e2685012ba43a026e261eba030ec731348ddb68061f51005d337e1e5133159da6d1e91b72446ebc0b9da5c0366904e6175106c26d70180d15ec9b49e0505fa488ac0a696d0d87edc260351af4d00c0280ebc22753ea8e083481d3544360843f6e0076e79510d0885191130146c1b01af95026fa0991cf604df4056e1a3d85934752398e30a8cdf635335b8030f9f55e3aa3b9a2c3544af950a2e70f0dddab941abd6e260181cea95c111df)
closed0_0)))))
(br 152
closed0_1
(br 76
closed0_2
(br 164
(br 160
(k 8 20 0x21428fa8383e0941348d2c5029766c8f0fd363344caba94261454e6c984d8a3794c3f3654e9c5857fcd8ba1353698d552c5ad1bc162b710718ef5070e30a4ad21e14704070996c440a060243c3205d5da3aa47a63a5c29443c325b3b16c14113a9bcaa0503013163f0295407c8244ab6d3460dcd79a2fc86ea61ab04711f02a381aa98088822078606c1283e43e375aaa6146a1e1906c3e51c3cf)
(br 102
(k 8 16 0x118c6370b879e2d516c3a1712965469e4e1b85d4a9448c6a1f172c637129641dbaa5878087091b1974a21f6084a171ca793838e24f18c9e550f82819571289c63376096c5688c64f60a4b964367b2142e0a1e0227ccd786a0f2f982b52d4140ce0ad4729e4efe2d9140eaf02c5f9158e40e32352f886e95797e640dabe141c83e47a3e352fb04070c0364a6307c80a8c098db0cba93518f8c3af5188d1611808c8070b4580dbcb0c1cfe02be039fc0eb897c567f28c9803c997c9e7f0b02acbd99832b170c07cad43d7d460d93db41b394534b8eefd7c32261c4fe57ce9470e4c2b8dced3b52c111)
closed0_3))
(br 160
(br 102
(k 8 17 0x1b43e0b04a2e4b04a51193701034230b0cc26014b1bab906b5608f43e5f6f02c96c114d0c6661064a26e6a0ed01750e84494851e8220b518fac43f2ac1a3f21bc8741621889d52c6eae06844ae95b541879ea1106f90d9d9e44a3688a0479430d0ecae0f9e434253caec44195913095023f2f864bd2e8899851250d8be7317c357622aa0651a07dd8b04ba3705f352bc5da81e4a5117c2e308081e225d1f0701f5d0bf4ae430d004a21908982be665daad78a90a154be2fd00aeb04ad08d7a5a263b4d45a5d0cac98259afc3)
(br 88
(k 8 18 0x1f0c91c014591db2f116a3e47d52145569807220719048caf11faf9500e052a8b406320c80c7c7580954770d158320e15a14320a09510e20669e2a0c6a34ab40503818c8470ffc14021f2d594d0bafbda10464121f0fe805be95e4d654181826ec6916abcca16844691a81c039a4347e9abb45955f01c2a0acb60c137a12e54fa0fa0c26acc66bcf1033c40323fc2acaaa268335e0336dea284b0b632790d02aaa080d8b259068e6f1f42426974f232aa6e3be51603b884d0f4342205032f49a0e4ea4ca75e3ff00d5e4d068147a074b51a3034ea552364423c147e5a9100cfabaed2f4753f46afa39663d2886b0ab891c4a83f57a7107c8f808337bd6a97edf101d7a01ef59564ab5e9c4b4be6a2febcea2d00d66073511c3)
closed0_4))
(br 168
closed0_5
(br 72
closed0_6
(br 156
closed0_7
closed0_8))))))))
(br 96
(br 160
closed0_9
(br 152
closed0_10
(br 156
(br 88
(k 8 17 0x1f4222719cefd138180217e8064e03444e6be7f910299670aa2b00b2a9c0c1f210022b2fb3ea8362a19c6c565f1080f1f745f0149c0d11044041225807c9c40cfa161518ece21089f41233815e63208a855a5d5f9f47f100c967b088547b048642a1d0507307fa38190a8241ffba010d00a0152b38843a560e16c7c9940b38d61901885643396cba0a23e404095119d1e0d11477717c32210041ca207c842b02804220e208250fe28f7a1642c2124c2c8664a8839e22b8380ea24a02c02062171094274f807c5ac03fc73927b1688806512b8a9626b16412ba2ec38e86b0e8840396eb7b59cbe2d002ce2c4bace4fd00d1c6f21bf27c1fd16bcc06b2ee084bfe8d79842be51bd2f0444e01109ec770e85fa358849c1b012f4f)
(br 86
(k 8 14 0x585cef6b128680e233c9c816391303e0f4b1aa8d9f1d234365f6103af60f8baedacb1469f4ba0eaf9281d7b78d380842aa8041fa1188436f3a72041b1d0c83619857b05cb6bb70a9d9c253096c3ad131d76aa01c1fe2c658874c21702d3a4a0226220954a162c94512391d03aa50b0bb0802c91b05ddc1b2cb2452ab46d92710d036c97b5681fe59e1811763a173b82e160e82d9225691ed4e5b10bd60a9725c2f859c5753b840125dec97634397474010d96ddc440e8bf4d9e1778ba65708b96c0b964341657344bf92e8e86c94172d9948464bc2f3597c8903d4e2205ef1ac952a688f96c2a89694965b294145f0c92cb67217864192886d54448425087a432058adace1516127)
(br 102
(k 8 18 0x2541a02ae270287300d892c1280b5abb17fa648bce02f48726e228e6ac7419290a7741b064f2290d17c56bb0513b580125cbc744368839072f0465e1f1d14b381b649789e0405149541a1b195124c72b90d2263a730cdba5218c5e55ab052f557e921b7467275b06ce921aad5c8d259158dba26d9c9d7c7b6b2fc260bff1be2070c60f2da54031a04a1d44749433abfc262906bc8960d01fe17c6a9c76ec44718649419719c64add6338da4dd25aec0e092714c14c94446e01634a92cb23a1780de73d50c44722b6b067bf6e8ac2bc95d84a8b0805008c90f871d0380440592ef098bc3d4c2f88aaab846551ba88221d1b8f82717a24147215d1362790d190551117a9815122ec444a4e398115)
(br 162
(k 9 20 0x1391dba11658dd3086eb434ab5cc0f1e550e9baf71081c54990852c3a073740e2ac63494ddc21018e6bb2b8a43a4500c9e24dd3095454e44c4d8ea743ff1763a366697f6717a8795fd87fe7f93b888220a80d7f61ff9a41c129adea22574501fea5a5d7e1d11610100cc23b87fe1b392b224b6253099c06045dcae03d28071115131ea220880d7e2eba4398c39132e9ac74bc2a8882242a5055f511888231e791508dd633318c86813888041de65ea220157d9a45547bf044f21f132611114f68f27107f86cce19dd1aa47bf0d80dee9ac3b1e69639e6ccbf47874363e0386c111d6ea94020dc787fd03fda48ece198cd684e4389c54736b052ae19dd0a4308b864ff2c73e868531380615ba2f1ff41317f888e497e07f8eb3b8091caa15444060883ff74331b85004f27d0e84407e9bad50d08c2e483a57420e9f432648ce53131109fe7d01230905e3ba94fa1297610340d359dc2e1f5323426fa038463c540f95444fa09dd822463614c6c526306bc8aaeb1988cba33e6178cc4fafec2e1f1b1491c5d179081d2f14885ac131486c2e2f00ee857d99c0f91b0c6fa7917f6453317864849c14050e9e4028e80936222b09c12dd0b83add0a85c7c360898c1531ee86c0a4226065324e10cb7364cbdc99893c89888421b050753e4530bd4059c0d83f5baf31ee23364d9083dcd2ab3622071581f1d5280b3e4814854cfb3b89888ac0a1c814744219237b)
(br 154
(k 9 18 0x7c0a6711a6b128bf425169542f62088946110a7c5d8cbc6988c1fb25b44aa5a6703bc51c029544a7f9039380b96cbd840e16d540add23c886c1b06c145e1523f3034aabf034aac60e491118683f42a87ede60e88406f3632f17e81782221632a8c20b0283f64f92da70b40de28e1c8445b3cc0e721085978f25b07c84149c2be41ab91281ac54e0190562a72a8bcb41ff08ee2532a8845401b283fe15f3dd5d00c665b34d4a1be40cce722d8b60e153b8465b1d2b9ac0fd96c46070b2f1e4772987ccc5e1d050841056c84ae0b0d978b666ad0726621179187130d6993eee61a17936dd2d9e4bfe1fe4e75a3b9180cb5642d9c8e70fc9b34e039a4dd5b21820a95a61f9539087414690e9842d94bdca028e4b6070ca39210d979380e98594aa1fb3b886232d954e5cc63479544408cb6ee07ec2c0fe45cee5b052f2aa6cb5ec03ee9457a0e86cc34e5502a141ac909)
(br 166
(k 9 17 0xc70b01fe150370a9103fc438e1a5f958c21b06eec3e15c94c21d15cc21d1502c91177709082330aa820ea9f39bcd6160a87c6b19c170fca2e062d81e160faec5dec04770a95c359585415330080206721e502120ff81fe40e33648484d022e570f0d0ac661303c34840f0bfe01671bc4a17528ee07991dccc0c3585c6e4b011dccd847b2d8cc842f743c9c834169721592148764c24130aa013b85d9aec5515a164dec0bf41507d8991cb6074942a43a887f4591fc2c6f42bcae8fb7606e603e02e62aa38aa0dc4dd6550db9ee8aa2a808eee6399fcaa662e3bb34aa8f18496033b85c173c8a80802553eb988f3ce38accc34b44bad9a434c299f2125711e06573092c0915dd11e614ecd8ff20195c895b5db371d54250b9ac0f1930a2e03358a98403049129704c38e80806093b8ee2623d92f3049dc559a610106fb109e454a201826271c340378ac447a700574d1048044c01c9ee8f8393487966bb090bb3fdee9ac04ef576d3338787c1faaa04d266b150e80bd82ac787901131983f40fe4198b96c566c07ba03f42b93fe21155b3c9ba078e11e339b0d264020d13772d11)
closed0_11))))))
(br 144
closed0_12
closed0_13))))
(br 92
(br 152
closed0_14
(br 72
closed0_15
(br 160
closed0_16
(br 164
closed0_17
(br 150
closed0_18
(br 156
closed0_19
(br 102
(k 0 0 0x0)
(br 144
(br 88
(k 8 13 0xc50092ebd0147f9ada0e5a605b1a684b3298cfe9a0a750327c49815340c240ee7f052d48b68360c8107a06ed0ff8b4ca3352e8209019085203052073f9344206ca2d370fe5a096285a8304df83300a28259a2d4d533513a66291393c0193c4f3f2e27806216d32821032780ada650a9985b0327806d727815953e4f6a2acca250308f053a98e028ad34cc0e2d1422be2cd7c6a9100a5a16ac8240b4d5060976b4c7f25fb36da1)
(br 16
closed0_20
closed0_21))
(k 8 15 0x8f0ec3a77d89fea7350bc41279940a2986a6898161ecf96a97448e63552912ea7f0b0ac5e05886271c0b3fa247f050b82eea0e95bdd98211adab2c011ebdcd89a259ecca7f17d9a28ea2d4f8ad163917994c57c01178bf9178e624155bcb6490b0fe163f02954ec293f9a8bc0e82866750a4d40149fd20ff4f9e88421030b890023b2a83fcaf91fa7c5e1db2a2d98aa1b95455b53b3c8ee3b8923a03a84a1029ea5bd80a6e612aba8f65508c6aea2f30af82a8e828ec72fe09fe2da24960a0d01ff42aa448abc755258521af61a9f8aa3f2bb0c0845508942676f71141e27fba82602b88e8a53184cedee31b45d445388eb280a0d0141aad27fd981d1d828e5fc0fcf4e94b6b2b874229d87e39438e879d238b77ac5e7f0fc0acac63894c5e1b022ff3159)))))))))
(br 76
(br 72
closed0_22
(br 150
(k 9 20 0x482c523f018020b5c8dd740b3fa45540b0c8e4cc3d0641d4289075a10c81c1fe2a1a4c844550097d92ea1d4aa2979036671c2968532071e058cd4c83864525a49d0998c747a8432774c818c704bc94e980a8b9ac75410f85b70439f4c838a403e5320e47c82cb2623f3ccb2192e825320601c7a161bcc53e02058bfa85509d99852a55080f5d1881869e64286452125d2b2300c2a572f82cf323caff034c82c1fe03b24be17598435d03fc0edd0a03466f65f54964a707e4be62264deca2185cba7a0103239b264563b0082e310b088220b0910cd60490512370b10d723744888be9b4c9e4090b064e5543f2b959486e2442456972c988250b8183e4111b8e4ca59990c42e2b612e475410445ea41c189040e123744b686212476123724cc41e8400864ee990b02402724485c6e99117f01c92019bc89012a8acc7059c011896466555b80113eb86e270f2a4fe6d50848165f218c564073fe0b3e7867430b8320a80b24562b81a83da02c222b068b81a9f410f091720f171299417570aa2415a4854dd8c00d8e9c8edb448241fd36e08a10d1599c021105c462c9d8bec0708e38226781cfaf0db752a832c50c55647a94895a1704f60f4968f0d3a804011523511120330819f72247ada3b31b36780d8b1bdee4b05989746567b266c8c00f06244281c56e5708bf6339e1d8e4aa62ce0325927ed9b3cce610b574dcb90a9240b23f915d3b07bc4b9f5e224de466d514f)
closed0_23))
(br 88
(br 160
(k 9 20 0xe068acb650f92412179152691509ce0fc87c5a016d8245b178276406148026f030c807012d2a80e56051b6ad4982834065ea29b5e17a9c121d43aa52f53824a4112bc965704838ae78450288aba05e79b5357c0196612ea80ccc8f2b14cbc6a3790c8eaa1f67a69880ec92f832c9030fa841fe17ae416310c85e0b296714206018247e124d60602556757d183487c6a5ad5228091c0ac1a3b455f00c5601854dcd9412d1dc761243a8920968081b83e6ae4bedf7a5e8d21501c582a1d2b456d20201819455d5ea2d1a8e2488406a74111d1abd5765af03f469149940e3501c15650baca3e9304e980e29048143201c64528504de80a829a42b05516020f06348ac523e1a40e0a3f058f464b41f1d9966622c58ac2d328ca1a1f354981a1a4141adade0343e3d8b09034d1e6842e9375c2a01cf20533054650a3e01d228f2d42c180701069580fff98481f328681d780271dd7de0f62c140c022d3340d0387fe061d33a3510ab3d03895460a5b1583412699a66d8f47f6648ac7ff7a1e40e6a6f02c8e9740a963c030380e3d1ab7e4340ec1a0e0681e9a8ccc37e834ac039f84a6a898814b48fa9cd5348d6842882105358b23818a2121bcd2db1eea8d5471bcdfa1f07e0e12a22a71574c59df4045a4960e0315811a11980433070660e2a691482dc71f9921b3b460585406569e4c93c838642b9e0181c17465182c520d434d1722f0707fe56ad49867b42917edb6a7188642f188654453669464c2490c1cb603f90da8a4444af92681807a109a367df)
(br 152
closed0_24
closed0_25))
(br 144
(br 80
closed0_26
(br 84
(br 98
(k 9 18 0x73518c48ca9488d425711b94ac238922a9133b864848583bf06f90df6e903b09284600929082541df84b923a0048d425f88c1d241b8b8378da408de40407499277ec93311c4e0fdf7f0644e3104c32691b826192124e0efc1402c74c28eab074c25488d7ad20cd14d60a41b6ddebdc9a3004727f9309c8661129a4c91a88b21398940246df8710e0fd95ddebd1d30886ac18d08d5ac3cf40783815a6830378e984871630c387a0ca301e3a195192829e81792034811be4fc946b929c472e31d690f2052351864a3350f2071f816ac71029dd4646df0c9922666458e4309cd583f3d71b8872d64e41a1c0d368ac2627c9730303fb6f8780c01a0c1ae67f008466392929a0592442309240202c741d1f9289237ab30df809db7161e3a613d0355480a647e5283f422470f0fc0282420e08cf456058047e309e928468920908012510a4b48816f87c9c165f9b67a5ca1e24162208956f53f3303670fcd318b541e0421d0087974627a838b1061a3f710708546831e97a1e248841f1e0a04a1d8b359e924029883c35eaaac6134a1cd61e933dd34183d10b53263485f60ffc4a1ee7058b36818321701a0e8d340f1b61e318b045c40e92924422b6924d1206cf6e019ad062101f910bcf9461548843c8315c982708879b493078867c0c5f60b8ac4a0106805a7e4ed06df185be0b1d0c818bd1b41fb6f87fe0c32d21184c8724030bed7a210f21a0593b7af)
(br 156
(k 9 18 0x2e3601f64a6b5894a86690be583799c589cc20113092290a8bec2f9006c437ae06c52612b3391e1705c93aa1599cdf2c530567353bf6489d680113838a4b915238735a0e8a76d742b06919be1d86c341583446bf213572e2c438d9a41708c8575968e1d9020a4e1841fd1706eba8711a49b6cbb14686c04108d3964abf111bdbe2102d021d90c2baf36c922c79731393bb63b91a689968ad648540a6d2780992e6b101cdaf309a4c2e360682cce052908237078b90c370046615efab6fc0d13c0e028b4d1b29a1baedb8f277134908d6d2eb89a48e2dd24b71103ec9e6e2a1281c7903868aca4b47c2d45bac3a212386f479689224b7a3c4316473304883984b44279b7007776114a384622109bd12798b0d244462dc0aba872b8789fd128b70737690b98434a14e28929a484454333c8e8096e61085127730868a44b9b94c531d238a4420a392b0f226a4fcc3f224d23e61ff078020581c891d04454cc010d2ddf05a3481f2c1e6634af42a2d44984791d01034490e80b993a79207b41507ffcdb6bf38d529144b2cb4446f729089c180e49128cb32a7a6ccc2329402b73acee698f0048d345296df8f24e9e59a9a91119dccc14b70054a716689443d6330ccee460a535a64585802e221790d1902c6e15088a94d1a4822102a6f22a6b6c58638cd35b492237308868220b55a2a45c70453c9bbe670b5129309dbe72560382c1a34cc8f23cc7888de0d0ab7cc71a63c441f06b7c22dae60a9854a2108a218f11271303)
(br 164
(k 9 19 0x219a44d378362e23a19a49c0282c7425139345c7e43284e2256932d24cc6db4d34521747e9a0e2b05269250164acb0fe926368f6e07534363d44f92695d62920e2e915623d690110c49572c47ad20ffe0a9b0a7aa0e02389a49c4c0148a01db1b2485f234c6f549b5d03c7a0fefd443d091a7a0aad1321c96491145db43d20a6c4dd49bd1e0a46469b63793e774ca1c1e6c4cba4736d5a71408d8d3248da6c1bda42e1b038c71d3086cf66db627aa06c5d549e89d080a172ac9625c78384922ef8142742348a469208a51f4db44b1e9bc3d2485c24a2a7c1c4cba9fca623b892e3209163618837b62290c6e0e266d354a4940782907a53ba4a2409878bd5ac424904311705de414523088217da48a41c18a48a48d2c6103f657250b82e3d41cb717133f1c8ac2486c4d260a26ac51c24a283605719069406c3d247e9603b080c28f81e284621e42056011d294843cca31b75889e65239e8c21b06c29309c8d3424f31108021b3590c0e9dd4a6b328020f9d7210375a962ac5ddeb11f1889e7abb7e0ff4362900a523fb08ff0b994f4ba310fa7a69a813313487a1b858423f0fc42266608c0b02cdff8a2662276f09337051f884691ba4c4c05158050ffadf8a266269b954693278f0f2d113110fd1631350cdb229df03)
(br 198
(k 8 15 0x4d420be436a10140226cb2502769133d31c264686c527f3488c94690a84cf534a13fab66c1d1460a0d009c61b169bec1b2dda4529a4b0a6f8b48eb71fc52234d0d36e1cc8ca1b7ed4db941496ef96e16a84468e111420a298b5d15ceb199a4460273394444c94293483f0e91a851c69238a4ba22768ecea1300c28df3c84e85929be53d830145214a689a750bf4de05008d205009126902807b49a264a3e1482685051c8461e89b7c05b78308d6e119844c7c491c8f2eb29052492d116d2d3b7050e5fd34ac5bd084c08919bda22708711028e54aeea104493a26f334cc4e3c2737892719a5121c939cccce322924d28937bb8982d79868ac493484d86c15dce23b114d2262b6f8bb74d03)
(br 158
closed0_27
closed0_28)))))
closed0_29))
(br 68
closed0_30
(br 160
(k 9 20 0x110580f4208c9c6829188222169a847f2a31c3c62290cc684d182e150085953ec89654ed05b2ab2425582e108ed16b11b8423f66db1044ab14dd1117a2c90848b0e10b440ad61f044de346b0687c2295c34329a03c3ff0f8891821b643ce2190d5188d043ba0744461d0c82ca8480e2900ca6ca8323e0fd886846373ebc02b443edb14c1673170d10d1d8152486218a8380c5080e3c1f01406a1a91574dc4e746979a2056d80c55b534d735526230bec5e9b018e3db02c3e2fa94fda68844c54bc8bc0a8188f56d32b9186e415c90c0a9bc92d121d9a389202248540b5688c43176da3ec82aab0093f6931f36877038ec168e0108e010d2a8ac7c2903455b4b40d0281e0d432b457021d0a7b214ce21e1a2e5e0a83d96454386e550b21c3e020601c02c2550580c77c8bc028b9241f6d8a90a06da5a329b5e36c3e9a6d87ea40fa4d96a94d2906293548684493650f8a861065b617fc53b21a9b5f9e1499c230099c7e4a154de8a1503a351)
(br 156
(br 102
(k 9 18 0x2d4f23454151c8257c4b07dc615791b90ace025e4355ca90a8e82a630b24af267050ae51a78240ac60a93c7c18fc434ce9627a9c124595190afc6291ac6e010241474056cac52a1d85d2aceee15da24a09fde31285c1c0ac6321501db9250787657ab15cee1995438ae370ac582fd079dec6596b4f2f2143217e8573b0c8a4298a8a5e49f164a9ad620742ec6b10485784e6644927854e312e54fe76770dc4ab14a824c64f05d0e4f2998e0414950b9dcb67485c640b928ec8a03ab8a6a74f8f0ecae17793dc8921b1def17021a18c86123c9c4ee0a8e86404e4cc21824649b8780e394f01c54ec1c9da3c5c292788c2aab85c8629950343ea704a7d2ad606833014d4b04a4b35a78a58c64a90c9ec33159c8a5e5cc2d8793c3e4a854647915856042e1d99cb9630ec1d670f87854ca8ea784f0b8ec08c61d2d94e9e320f83f3e2a0a4e1ac7c4e71a2c924b0980107148cc266e272bb18070935634c64f89d8817aba1c25898bca78c13f5143c4f2a688be2b8b81706b6fb6347dde2a1941ec69512c55ab0bc1c0fdbd907e4779947c33916ac924b9512d8c4c19d6c0f8e55408b4334e9e222789c52458221a2b0442a4e33808110d1589eaa010441a0a80ec8fbd82a0385cce6ed971817156ce9807148e9dc27358abd83b265e0f8bd923bc0439bca076c4e9a5a3393c5e0a8b4c62749f4a770dc54bc14f60c6aef281179ec2e1a12ce60e1709e6e2a22260462a292797bac55138059c2f0bbd43412c4a1507012a8eb07148bcee1a22c4ed9e1054d1951)
(br 150
(k 8 16 0xb8021d1581ad937f6cd040b438166ba0a1db59d92111922ad60b9b282871d6c91591cfca8660acdfd414a8d63719bb4474415a0a2c037b887073b11670451e331655ce13b1591908aa853388a096f954213902434ccb9228250944a09ac3a03003873b0e8a80e2d57010d6520278c06172121caa065ec120f45448a9de173d90e126e57112a49f4abd8f6672c87a9d1d8ca705b0e036d11572c60080d04010bfd8d7b318b43c7b6a8b4db2a9e2a8a6951c9b40e663680d260b80d260385f978463ab2b8882a88bd916956d4701c4f3680c2393208ad14033d9560725152b80a88460756c561763164160baa8ac213382276016f8ac24036a9145b15630f00c56174f9054e0b80c12c72a0543af60b2c8b52a9e339b4f62b1ec4416175127)
(br 86
(k 9 20 0x162db0f92c2097814565b1297d9cbf92107f49a1952d4e0959f5d142583a9dae2507534545b3086f21cc985dc25134f22b12c0834bf1270994428b1a208222545b3804e3c445e2f81b38045f0e80c9a2700eca284e0506844269d8462d0c339084b2133aa89c9a73a2c868a01890166707c68740fa680c566e43490dc01162495f8910858bc36cbc2f0fb389888355e54011d896e1588672cf6509bfa1a167162d39802329a7b0f8437b0d03fa088043c5a0d3ac150500a69783808a61016516998456505aa99c05594e4bd340c0e8fe8a6b01d029224a19c89a0a3d86872ce560684402085b6ca2d069782a491f0141a1f2b0021a110547de44d108189a88191da48a2289be43a3b80fac229cd24ec42009ed162715c8aa226161d8f6134bc020ed76d85e0c90f2c4397bdb2a8802ab248742f593dca876672b390025b169799627ecbe2d3287e342d51135388855838ad44499500cca1f6c8017b1780d444d4e590d230c2430acdb12458d01c01088dc3e430340e1f157b134ce063d8ac460300834225e3c8b48b10c1f944d477ce91795c8a227c406028b08406ef511143c074a2021e2a4a821258748a4fd45945c226a71163)
closed0_31)))
(br 162
closed0_32
closed0_33))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, false), (148, false), (108, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2.result

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1
