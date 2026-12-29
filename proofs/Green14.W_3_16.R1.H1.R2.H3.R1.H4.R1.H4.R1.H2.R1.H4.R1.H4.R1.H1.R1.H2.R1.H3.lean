import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,false),(104,false)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true),(170,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true),(170,false),(148,false),(172,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true),(170,false),(148,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,false),(125,true),(138,true),(105,true),(136,false),(116,false),(108,false),(104,false)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true),(170,true)], by decide, hq⟩
  · exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true),(170,false),(148,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,true),(170,false),(148,false),(172,true)], by decide, hq⟩

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1

section

/-!
No extension of the listed partial boards avoids both progressions.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at three more binary choices.
A frequency table shortens common branches. Each board uses 480 bits
in the parallel checker, with a gap for shifts between boards.
Only the search uses heuristics. The proof checks both colors of every cell
it branches on and derives a clash in each remaining case.

The search, encoding and certificates here are new. The lane checker,
its soundness lemmas and the conversion of fixed cells into bit masks
are adapted from @bigdegenenergy's proof for a sibling, based in turn
on Michael Siebert's work on W(3,15).
Source https://github.com/lefttosolve2/open-math-agents/blob/447c1230348e167c34a4d588c1a9bc79c8c933a1/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean
-/

namespace OMA.Board238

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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcbc9c6a68a8884807f7e7c7b7a7874726f6e6c5245372723211f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100282425ca20aa2accc8262f2b70c333c1bd2dbbc0c7c522312999b430c2b732bf3539b3b62cbec4ad2e3d3bba4a36867634b838bcb5a8aeaf3ab141b9b2a5823c4b613e8c9f444c3f9e9b944658684e64ab43b0a79a965662ac488da35a6ba2a96a537d42a0a440495093679c476698654d55605f92698e915189839073a1758785819d5d774f595c8b977963578f545b5e956d71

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
    (hk : reject3 e 238 g 3 2 2 4 h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000040020004200000000000000000000000001, 0x111dd149100000000000000000000000000) :=
(br 96
(br 148
(k 9 16 0x7c332ac77044951f7167154315d3486ae3923a17724510ba3a5a168cc1cc4078f17194650b0ee315d3e8f85d478c45c572ea3d562e98aa8e898b21f84cb20a4443e0f817c8b427eac23aaa044a4ed74110a43e6a026523a76fa0cd3c19889484b3f1f07034707c0a5642c131f6702e16111542229230ddf4249519829233e8489b471c40a3b0cca5743727918b74f16ea233297d110b4267d1f031902413d74c4cc992663c5c3ba7838038c4d69e66119f4240c01ae80655199c53c5d11846a211b2c145d990064fd289c53ee4315580a38bd81cf888461a862119a80e54ab01cf888c727cbb6e223100d3e01e598e625a1355024af0385a135d7701c7709ae988b8e85b04d74740e08f2c0a6e8f1a8b2047242632844cd74132303988cbaf255f41b8887574cb18a88ba073f00ee239d1c6e22093303290dc713524592620991e310c55ddce20b4275a370a4052d0998e491e370e81ae823a5ca83809aa9b80c55357d1fa50744e16474590ed591e16474c45c2c8e8fc664e0e1181c170a41c3ab20f80f5a3571a508c810c67d64161f15c4e98a4846b656aac319f0c45d64744c0ce3c5c132305c2c5702662461dbe8e86a4f0ecb29d1d07096d)
(br 156
(k 8 14 0x52338ce8f2909034a59b33888121a88829250c41d0c4a41f2189a88d28121dcd4440cec111ac239e2682262be1493229650e89931113b26462293687e3c110c8cfa526cd8e6cb8f016324c8881a02761226d1f4a32e9432125291c76220601613528f0334a0fa381b38b94a191964d0c8482e3e6d5f0cc0bb687dcc6d12c5ca504746da3687d357f2e3c33368526203034da2c8c47404c0b3dcc09018c8b9d8176506437a51f67130473e338d69918d2846120959c67358c69474250246465a51117294a50cac924cc67d29c4050b8944f0c98ac82e31096d0634a3f560082422558263e0f80622189531e3a2e05c0622768e16e131d0d06e311d254120652338069e9531426ab651f1940d11988c518bd81aac9d3711a5c9)
(br 144
(k 9 14 0x2947434fc0743e5a0699d2809198c81af6061743377a50babf2b1e148b2211d03429111dc7694290eb6838b80324998ba490da92671e044674a2e89d1d0253c2db41c9c034243e9a048c8da3687d744fb69181f04a6812321ab60748c92198a4461dd6c7704a686b484619aee5c780d0ed28d6658eb683898660c8b924a516c2e26035d0baaa1654a5a130b426b62e951741652824065a223a4a824950301119045de94125a048ca0908d280ccc2303acaba1913293b294da0b42e5504c8c230cc35ae940bc1812d6da0f89e13030241f0681e0a6ce80e04a68ca19a784695dc08838941f198121f134d0b0ccda27c4c8c031940309130d00c9466ac04844a41d0422907093500eab1d0a43e06258d2d53f0215d1d2d1705c1081dad544d1c0f8467d2a0441c3b94918521f5d2d08c1117d55740d14954051488bb9f8652901c3a1a1f13a5c9)
(k 9 16 0x370d6067e13a50e6139f04c34af2949a1ce3c0676ba0986cc876042ee26aba51d170ecab1903694529394a069e6605c061a069a8cf9b156d73a0766c2306ce8186617cba51322e0d28b13030b86a684d17658467d02c26330d03190915455a50d43f4a86eab4b92074342ad28a70735c9030060d99035ac5c5d06e9afa5286ea74d0d0670cae837d47333864dd544c7c250139e4d01216998f170094799e583a0e176648f1d17270d6aa19ab32c99173d4715d3e8f8d6478ba594df59f136d03a0601c9c713d88e3a066a1b8464e868486e3e93a1a12e222d3d9e470fa6a3701ce8e8070364bdd287b275589d71034ab4f7b03190164e8e9384f1a93aae95b43d91c74330d3b1103e061ab2c4a030fe481a29044ce6a4d02e1f690fc441d3295d9e940d148070301eac8f018b8ce268e4c87c1d6f1481d035588d28078307d9c226b8e0940f06075320eb78b87da40701a977052730733c9a070298b4ab89663c5c4e1d88f1ece0b9b41709ab63e0fb3bb8cee2260b83e22e959c260a0443e2e0f89a38180e018b81f00c5d1cfc0d23c062e197528e3e2792ba0e8240a63db4294d25d1e0e2e0b8ed1e0127eda0e4e04d588ece0482eb211d9d5716034243b1e0603a2e00c74a414c79f4a710838fa394e6580a1a129a4786e65c78e80e3eda26160b8da090f89826910302eb61345c24290b8980cec0341424060480c3e2756026b66e0585c3f560367194b))))
(br 92
(br 144
(k 9 14 0x88a41c1fa51543e06014db26078b9560b8ecda1e02a98a41c3b014038646125284aa61485cab0b8fac8590b838521fa50b91f1485c954dfc230ed5605c3c41c0a9c983848114f046aa170f24c4625530f81bd83e2ac2e3e0ddfc4694ab17c5c20c5c2322fea608a541d879aa2e1d96f261bc7b293a4f5ba4445ec0c8f4992217559560b110ec2e29030f14c2e103e67652463f8684a888f01e299d0709023098f0a41c9c1385cee0e2880f912741ded7c0cfc2e938760687fd51b5643c5c36a793838229f0942252558693eab4fa52148e23ad926ab1dac8ab51148ba253bd50a326ab4f2ac9355ac821912cbfbda992605d56160baac443c7f1eeac34293d8f66d17138db562c8a4a6760e12238529e27a7c498ee14a4149baeac85214a7816a60e144657b7f0dc6b7bab0d1ec293dbf8a6764a06660a453ab94e1e671e19848da3324c76ae3694c52462f86e19d3d5868174f8a5646f3f81276af060aa9e53149182e1af6b60b81e660d27c2e522e88c5d32c8e9c11b2948ca1a2acb6ba3f89b561a66a61daac463faac34242c57068af4a689463c23ab8356c0f06bf87b1fc369c8f1db283b0524cfe5f9f6d0a2c33d968bac8f819a9a39941713ca6294f99ac8532923055095f025fc0932d58695623c78a6290488eabee328242cd687b592d172148eab8e1e061ec34da599654e3d964a4242a849b43bd48dc06669e1de0c1a06848b20b33532dd86539f9064ebdbf86e14ece9c9e1211d542e0647b64176d590f0713)
(br 152
(k 9 14 0x383f4a0147c0c0b9641c11a502eb616a764ae20396a8b257f5313c59488784aa606f63d814110a60a0e7601c16ac8f2680f562e245160a2553dec0c2402d4c19491530b7b0300c2e127652800ac85a98111645dec0c1709ab510d51e038249a8f17052a60bb2c251e0453c290907271ec7b91012f71e2391e537b07033f0140907b957f1f4254cec7b014f6122bc25345dcc0da987c291663b14bfb2c0a12196947cdc0909faf2e8342c090753132a7091714c71591fab042b60bb28a72b8146c2403a385b07a75314ea653ac8fc78122d9666fc71641ad69965036701a298f1b4129a4780a120b89aa6295bcb0a61481a1263a9bbd4812673709eda068494c09914d03c090d15e81054f8121aa7561627852172adb564185dea409ab5314c0d29d38c3590f8f0723c1e298b20523c7838534799ddcb207966040aba1670d161a3e0f86ac59645c3c35a7a9802c35ed3c240d03ed4918b650313)
(br 148
(br 88
(k 7 10 0x26333d80913046127e3f8259c135bcb0e62e339cd4c05148a2467d091b19c1bab83d4453730e25b57079ea5b59131f19c092991833537d2c8059b2892a17149f829172a89878181bc2a9c7ca60f0a6e20a43c0cfc1f298b21ee60dca4daa72982e530f3307)
(br 80
(k 8 13 0xf87f4a39a98022641e2e256bd4c1424530f8985b530a43e0fd294c4c0ddb8481c13c1ccc070901d4c5329c4ca7591f6701c3b53164b62606edcb6070900e03aca994e3e0384b3d6d48121fc12a23f01ccd4c6f048520e298a42c35a8902523ece06c3f6e2dd9c1c338d8a222c20a322a6070981f6b14b38583f53338530b136f7705c731f816a2a61459c7c0fa999e64298d80982a985b787e1c694811da9b9876510911ad8504e0e1487e9419e58289dcda947c4c0581c24048d9490a28d2881d9131f673704e12a51447f0fb99c6cb3f531021201c36fe04e5a98a6711f6735)
(k 9 15 0x7705369ec2435530a61f7b032940e530f6a756e6298a4298a41e146e13ca60f56025c432cf8276199298282cb0a6ddc056b2903331841f375584d94ae8524606262c8a61333bf8351b848d8fe530dc6aab156fe1e12222b46aa60910a5904beb385809ae9f41eaa0f9c4d40f8cedcce7b2e8f6670b3b030ab090b876061e388142ce0424ec031abda98f673014767b671f070060a40d9df4428d4240f2c818b22142406face1629837852054dc4530dc7cdab201485170f014761abda9848e20507d54713507cec0c1f0c1705c9905090ee0aa64c94c66062983e29130cc76062145c075eb2019cc42aad4c71028ec3b29033304f6e0f80ca44d744f8a43f4a530ec3b33037d00c09199b53c04b886609053da9853731f075b8306e661aa995a198a4dc4cce0fa12ce16c1f0a119aa98d8a2289cd4c7d2cb38369bac83c4c7c04c28dc0de947c1ab5a9968537114c3529093f07ca6e60e1ed3c1e09824130f5500ef61c52adea2039f8e226a60dc12a20781cfc339183c4ca43b03c0ef61ba6d441d9ecb4a2ce2a898f9869b3389929828ed6c52cd83b99299956cceba265847609c61855b6b5914c71297d3303bd0a60e048883e81c1e139a2e1f07e335303ee2ce205320f17088a60e124f8a66d070246c073384c0f40848b87c288488d6c280e289b467961119c55a51644c7cdc0fb88531165849a867330494c36368a6010499838e209110b4a2131fab0e23b3d968e20883ca6f67e0a61f9b33b08c267cb0f78e670b5101e2e2743d544c551d8a23f6b33035f)))
(k 9 14 0x29036521226c04d4ab8d8359115e142d4c529c614651be154c7c0d8481ac2b88f8371fcd44447dc8fd284d57245fc7f048d804abc28ae6a22058a4ca26cd4442ca142c4dc288b88b257029710b8547999291e3da680461495c4d47d4cec7f022aeee26d5c2b9dd489b574d5315c851115b064295e442c240902cbe15a3efe0957856707f99250aece2ba64246e3c5c1113622fe048e20facef81e257f0b22c92a982e1216be0dd649b328e6b24a26c5c12371f560ccda53048534d91071855332b3ab8da530342e12be3283c1a2e835c40f1340f32cd8530aaefe3f852763b81a76ca42b883b854781e9a2e1da3d56dab23e261d81a9482e131f1ecc291533b0b0b27607ce3366afe09846ce2c8dc9d6719453224f8d66dfc0d148a6e20994ccceef407c88a6c20f844660454def7c3d83e443d9a81e9b36fe04a8e0f91cb0b207d65ec5961ab3381e252c86a4f0cc954e442d7c23a986e12338ed96096d436ff320a4252a148b817131f0f8f03))))
(br 88
(br 148
(k 9 16 0x2ad4a07818f81d05c3e7415db4c30f178103cda078b828481d079b45d242987ecc530f8295653018e816070245ca51f3b9b132da05db424a6528f8ab6d1d14c3a0e29a940dec09154762e2a474164291c1d4c3b03ae2563ece1ec8e024c70c0933ab95615b3ce87b5319c2e924d84d4986576f1d0743e1708c3b1aaba984c9495848d86a04d286e148487818065307c0f030b94ddc04f59d85a88a60f85ddc05a981c038f9a8a62b90a0e3f4a6d710da0a368a72c0e82c3c5c243500e2e290fd288e12a52133a1e067e049b40f0d8e20ea6078aaa53694a3b530243fcc3dab83b571b9901eaa24825b40f049d92dbc990781302562e338b2079b456fe2e531f7305cc31d0f8520e8b8b23e760f8aea61747c02d45dc062e7605aee031d0faaa387b5b11d363896d5c7e941f8b8315508f32211705d6429014998117091d27caa170ec28d8bb92ca40bd9848589b05d447eee3285d647c4732818787e028ba2cc08b8ae599f5b29c590487858319f08caeb6028633e175932caa568b5022e123a15ae2ae0f145647db44c0a59cac596d529863f0f0a62e5d0db867b590ecf6aeb61d9b4535d052561db6ac9241d8b94c14ac96612261e164282eda158ecda52216954c2b368ec53cb0f0719403a99d93e29a50333)
(k 9 14 0x8b32655ec05dec0d927e29c1c21cf1ed6cc901c5898a604e483e2620424fec9177302199171482e075301c7d9cc9558f6d205cfec97b950270bca8180f927e2c8b68b171303e7613092af093fb245dcea46781c7e26648922e2a85c527e4f8a49f0f88e2e1f94d489e58120faca9c5347677732d2a1b45dcc923982e1485ed44f96261245c2602f96268e7e0273e21470ca2e1f0e95b3ae8ab1b45c7612298122ee65788c6d4913f861e26817c3458783e17476907d4e0f04812f58b730253e4fb685c3bae8f8771729cb130122e65938da53398ef9607d88e6cb45a3899f80ea9cba3e5347194121a8e95b385864898b8062e87c06762492207e7848bca89504c7cec40b3c16120acdf9f922ee651946ba14d1c2d9c1489806408499c0f238ac496fc91f414be89925dc5f2d4449198135f0da4d1323029369189a58582e3245cb4648ba88232907e512317068480187a9ca5651342434974287b236504948ba589741aee068482147174ef245c4c5585c1716c4dde940795c4cfeab4d01f565612974525314453c30f17452b67666d20521d230905d2425e4bd81df308bf32f848b8551192fcf24fc528acfe2e03924ae2485974eccc12c24be04a49c54bc9170242584879749276a32a1dca2123685109368a25247920e8da664e2f811879369ddcda1f026ec8494aca46521b57c2b924530f4d773313cb31))
(br 84
(br 144
(k 9 14 0x3444025b245fc3683d264c1085a5292108443cec4985276924e248158ea48221e2e0799836ac553683a2e164a4591d04aac075b52485079b4245cb47703402123682d57d3d5452124e7e108ec04878b8423b0bf5ada4e660e094ab1d8ca172d590b40ec94b43c5b4d7f7b0ec3b06a68522124c76f61e122acfe937b0f7569a05967bdb4879742cf284494eccd4c194a646120786bab4d7b01a221d89aca171221e22f60781e1a12a20e9ec7b0445c4e0e7e26825533b330301c23111e746028a4da3b230903c4a298a726461b44726d62996c0f9288a4cedec6d088da2b11926078b88f8408959b5ac1d0784a2276f6408ec7b230684a886d2aaf8da467b17c461208a1436af8380e6e2f88c268c149b41c364881dec530684b582214c3a1a2909d553c2a9183425dcff24090846490aea38ca248b94c211f0b42369174092324b58ba2393293b324921547425b405c7cdab2035ed4c29076529213dac3425344d10716fe2a82104aa8aa2923c79314c59048b2060b45c53cb26760cda433025564eac550354c06a7b2c27243c06d383a0f1727db45336ad8aa0cda43c276d4f11c523317c5f9f6dcb0713)
(k 9 15 0x92981f3b36898049ec3d4c06119f7241f0b8f6a603049d82e0b84804d59d8d54dcc1487cec1700ca43c04d6b6898566d00cf511bb878e2232146ad60e7f8603eb45d078184ec909b68cec92b0061e6a09992079f45a7153350a48e0f01e5a6a07c23e81c8e0a44c061e138aa3894818e2a62981cce3e6a6483a29672b04c13471a8ad6ddc298263eee35154552d0303e261cc275aa62987c1e07ba29811171a80c1701e1878490a0b87cb6ee3512a71850cc268e0f03293b830279221554560e90aa66ace0499c2b368da5a024acfc41aa8deda275a07c12ce4287413921f8c967e15335c70663f530987e0e1fe48130a615541d1487ca66a1643a3e049495b38428983c89c2b3aa83fc90cd4c533ca144c3c096494e090a6159cacc907d9c3f33a99ae3bb8014a43ece5603ece5613b6d683f072987f920a4acaacf0a648521f6711d4cd5ac4284c7c130b466ce19c263e175104c616705c672929b78121333e4c1bb82e0532453675d14714853243c3799c230aa7075a215c48553353b572ac389aa99562604d546a061983e39c083e173fad0cc3309a38aeac47031b422530f9ab58422385cdaf20b8d556030f2ac174a88e6606a61f3b5f00c07350da0e6749164ab1d0b8b21c4ac759c5585c3cda1256aac6aa6038c77b0f032d19c389aa98566d1a8488e0f72a1714ea93c3c0cfc0b8486aa6e65580c096d0425929bb8ab56030f134b))
(k 9 14 0x271cba198744229770127e33270db8a658cb1d0cd3c3353a5771314a5a14694cc921ef1c8377288480e3699938663d8aa4b268da1685e947b4df313f4aef06b64184d5b7b8b137f05c0e049742985c25dcb4170ee534a07174117753331dc2e330cc5207cb41f14964ad17f30742d290fbb83a290147d760d6c4c3d92f1c021b824ef4a164ee660d844110f095305c6626a2761d8760e03938da0da0f0fcc19d82e0e049ee94a65a1d89c5b1b4523b113dd2877a51d81ef6a6278a43dd2a9839981e122b799113b07c7b048bd2822198138e910fc8f646a6a2528aa3b368172913dee956c529bdb45220cee418496aa8a520cee760ed3f06da5a2e3a27c5a7f02e655b5b945de947c4e4c4aa7c3b931703af614cdaf6b63d817493de3f99741485c05149184bb8760740e120e87cee0c530f81cc7358eca96f1d7b932d0ba4679a77144f00a275514e5bb9f81f27ca42f060ca09a50d07b23092908e962ed20f84653962a9b54a3b06d1f2d7b03aa56d1482d3b17839313c9)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch15 : ClosedState 0 238 (0x200000000000000004000000040008014000000000000000000000000001, 0x55d5548000000000000000000000000000) :=
(br 146
(br 148
(k 9 17 0x56271cc88880f036f104210080d0c031903a0a0c81918056f0150cbc3788abad822054440632108041d03432b8048c83a37432b88843370543a32064600a3686218897dd8190301509c2874275b0dc32120a044321d48bb802b60c848b8ad770040b6a0602404050f908e23904a096633110215bb50387183760a904011d050740c8d8433214856d370644c15090327a2e1f06e33271846f0a1a86474374086e0a339135c24455c030071e00ca41f21d50980a13ae0a50c220ff481232c20ac723e098ac5c0da184c16443c2c191bef16f0c88fd75bce87836370e4125b6f2f16c56379bab8560b484126e788470316a2e03d20a9bb790a090ac09012d40fa41d10413320182454dc2c15139c472030e44e035b0e40a5f0a848cb0c68008182e1e9e06dbc5207dacae9cbb0045c270d8f4151c158480b4247cae9c0f09ccc011a84a3f88088a4245e38824751c420886c1d3291c294f212739422088482266560a8ad151f2d42387f4825a2e02055cb6a2d2346c278582d170ab28de29470103e9042010f2047a0f85c042c011e998811e8210b0780a791c390e40595841eb88e4211e806750e4407818061603cac473283c040ba39e81e078a51c0165036129d520b0ca063d0096a08c2a3b0848c83e37e3432c20743e292fef40fda8828391ab88824777ee144e4391ab884e2b950e406951637a8771059904e66032ec7c71184b71a38958333d0901828a81f0282a1f03a316c15a383433707)
(br 92
(br 91
(k 8 10 0x167d0c4161a088160aae6e822008350d6c0f317902206a1ad83a0300c3cc40b8b4021f1b6e188ae2388e02b600988886e03ec628e65031040263ee9024100815772882d78580b1b818af152f9e8b715018d6111c1505462b66e28d3a274e3293c1315d38e7a70dde68c3d074051537b7a902b3da73295e20af854dc3131c5c72214e57c0300814622a8ec24282b83003b21577a91c4051539d44be0280ddc7731a30a43113610b07)
(k 9 15 0x44074147078329e8056a0098c887a0e2e11c6222328842c1dc636e3e9488815149051c856c0c4451c1c9c051a84e35234167242088226205052422e3282e8e72023b89c0588e0eee2e0581614838bf1a8ee23e81ce4f614429083c1502e15019905117050a29f170a80948b7070f47244a20b5227a011714428ccc89c9324e0041c7718c88ab281831351187a2b15036562e26634598b484071b1701cc49c210d87a0e03e440e270373f0a221eacc1f1a238ac1b03614845ce40e888841e8d194653d11a72468b8c43ea40aadcf4394ea3594390b8712d310f6111a5b6127644834e8528e0e16069e00f03988097a313b828a862188625603828a80a6d4a8048c74154782b8a83c161415016141ce4d91840f1a020adb0c68e24107bd16c16ee0a07a4171073127254272548c741e290e471059920c0ada0041cbd050041e073115033703c31055dc011081a0f1b911703b988086277051527c5102c3c14e4211e8c20d01178501e0b91908466a3a0588e30858b8620b5f0466e475b052c20f0842790b080a010f0b91054f737918e81a18160d839513b858287a0f0d8757637ad8913d0b171c420bb86988160283a02460c4840b9d0086861369887818412a46c7ad603c04473d019480f0503c362e07819582a03029b85b018b8543729c9e0fdd710da4107b88c206be058be156177310713))
(br 156
(k 8 13 0xd4bc0581cc44c4347a340e17e021a161200a54169ac352ac24ac88180a0480e345746812030b110241d0501230b1070240e910b11023b31a08422094785a344f0097c1c11919f244db04a3c6d88c8858aeb1070248f378d051e4861b92a11910b23cd71a00d3c021580f4c2b01c88be4f10c44dc1c7ce42b83807618d11d1a2102c422646959068d034f062072642c8722223a83a4323403652351d843b8eba8381483484870a1d18f4674b08483b8e6177d0603070b0117)
(br 84
(k 9 14 0x3432bc8482c2570129a1c89d05f4370d472420a8196a11cca066d15130e26e4e0e1049c131398872188990e07270e41256be208260e158b87ddc210ac29030f09dba1589c39035f870e4391deb4544efa13a7c27098b8da075e1a86e21390dc336f1326415370307ae2d11990e37032707834f0e40f8f41caa4e3108c610f9384e474681a58562307c9c0393b88e4230c45637e508d3c0d7e54090e47a0e0d8e56c397505621391eb082b0f03f88351d0d424061581a5702406c2073d1500c562e0cd5c313b8d47ac21a8393f481b2705435270beee730a0d49c2f939c83e98460a9ddf477571dda613a14150957a30ae2185054412b93ad806151388c74356c83e2a12c20a97c27313b8ae120e6e11afc351589dc49d08d04e40609f04c4270ac4ee2034b00c7a00c5c7223b3015234f0cc82170e59584ac230f45c850d9c88633030d7791110062e20714156b76c1cbf2b424075e2a0480c4308824551b81a0f9103151bab60912246062e960a9885a0860e2186968b80d2d016b4545506854b5051541ff68ad45c8ddc0267c091713c0c8c211dc741d031bcaf2ad1848310bbb83e720c4842207221a04c2109d700e443c093445c049084c9d773113c26060b82472031f075f01)
(k 9 15 0x118122ba44e46cc509e54022bc72860ab7c18180d011e486720cd5c9c7c1e8048607bc8a988032da681100878751f1a04c022e1d4045411359c49c150544ed65f82406037a3a8263d01b581d07ba8080609115f070447921818035f00c2a8663833a2144e220084e22f200475bc01186146b00c44750c0e86c5c061f4884e2b1c9a626358d80d6b0307227711f4f0543e6b03a2e4881918081d611846e1d570ddd4308470205579115c1e3709b22cb3a238a0dc2442010bc6c20898de6b1b0460d014bdac844d3c85a23430117106017d004347c6b08c049a4c9acdef200802460d4303000b0b790d94215710cdc572686e873a22b6388062a03e2b069e018f5622184c560a330ac05211e8ca06419040a3752158ca2e039d6b08c0d0ff82b1505152091d0ac526f16d0d945c078ddd4651b9d50c170dc56a47c0400c053c3a652b82343370726e578521465d348ce888389d110862a020ac06136b274de01a18894e1d075bca743010d1e43500a18f21a8050e74bc010062b1e8c226d600d0c445f11cca1d15019d073177)))))
(br 96
(br 139
(br 152
(k 8 12 0x1640407848289f38a3884064a1280a06119641213e440c041280405244040c2c642501916488585eca0312004060b270e178840d119e8217744928ca4591c1085c8bb87a120bd9624040683c144625031504a278440f3c0100c03019914846448280c442c08406ee4a62a2208971b1ac3283b23488bd3518d88b9740b285bd329cb3462db2a09081e0d03364d98703d0185c590f26148cd8916188c92a385199036652f6b18ad61902e4e1c14650242f655b034912f1b0148e210b11cb20d030113)
(k 9 16 0xa84f075504f03155f08c075508c5b059288e650715770940845495dcc41951032b60b0189e41590392101a783c983b0b0c8228b21c551ded858642101c4af826622d82c470d83bb88e01512ec4a070ec2c32311a45e2741c55dccf03a8b28018def96c09b291c03548d83803b7196f9701c4b968192611e4c2101a883808f93a753792e0da081dac231102c6453918841b03010073e97130467a2113c1e1b0302c04543588c24cf39018a33a8d80f3aee08c420301088581d80908d61106c040e240040c2c657c2f8d606320048407126c9a432014f8099d0c806025a1080c5a9080c0455dcc40335846031133c231080c2c044c8442c033119510d21c1e0e83c1c29156bc1e8703eb601a6404220e1605a131dacd881b2d82f6c770e11cb2b645a8c2ebc64af5f95e122083c5907d796a46569ac346519404360e5a2c40e56868d65e36069e87a2f0103c0d1b23818a8ad99065bc03868bdac4ddc133a9ac3d2c46c44cf0599e4381c1fab30fb28083a309643bbe16407221632a2039473a02aca0e2c83c6507830bc0f3ad21781c479d911765b4708e2101c3858850dad82d640b0f199305))
(br 90
(k 8 12 0x4a2d818120301150043e03129c81f3907c062b7a04c5a7227806b609808a988051d01801b5231c8051b074f41b088186e022a348360e01462b201d380898c232838721e8aa780e390b206071316c37071501a9771523a0880a062f8ec6c410140c0d828ee4b03b71ddf0065f2508c4a3a08c1472b3760a84c722dc94263a0e426309da38263b055911c6e098ed64b71d03310363d1bc2837251d01446418c4ed64051dc94008298898d334cb20a3a2c894dc0d6c644b0c83b050780a5e360ceec611780235198140519595b110321e4382a1d23bb1840e828cd656c0c078018717ea90e8e4a8cc0f040040e1c0e8295261030f19311949e19d1806050b60aee1e8041d004dc143703a9830793)
(br 83
(k 9 16 0x198492a5e020c8568a41c240f5781d65a45e0a00a629333094740f6fc14198380848931b12979d9124d0e824b5395a4bc02794b60e0486845989d4f20f692f1b014188142434f48716c95890700b0e18829bf050f0841f24d6efc1f0286c1f028c605dc1b0ec16241e1443858323e205761f0fe83f5a0e120840ed29f189123ba271405b3e5ce51b34c86fc14bc044a97844028840777850108e3d10b56043b0eb546c950097ad802ca97844210ef544b029780c4928a84b4482809050b2246b772880b260e0763a0a1456444f42885e370b0513c1e0e0cd6444042540454078887602b234a54749502ab60ac48097929185e0d03c040d1121c460d084025f3e2561c5e620a82b2a0d2512e1a251f0bc010f068831b03c8429010725c06eab48882f9503c5f2e620a83494128025e070bde431066f4ec543c8ec6c421a1e8dc02792926462370c844871080878288f1292651073720c15157565c6c4707808fdf8950c9b90e251b4420f06344542d0ae09885e208287e4eece43592c3401a33775b1122a2901690700e3b179c92c0f039688e66042b64bdfb486988620a9a56c3718c582a0aa5831210d192534c320a82a230d20b586b28b4cc8010f2245476933107a34978e8720097878d2190dbf1263a410f2728915bb1ac1eb5b487677550776641358c87a4137810513)
(k 9 14 0x38580115195e8160540464c44b3888cbd189cee872150541c02a6e02477bb600c71598702a0611232546a050045405132f1c52a1a8cd3c01018a87c1e4c188a825150135e960a98858960292c4c38c28af375b06e02122a32097ba460024a3e091551025a8b4837110382c048c1b9280a250b03898004240191110b07a220dc940a1b8f808380a0288494251780988abb822310452c0506e4b7a0dc4d2c0531193b014458297859179a82f3701110f8b216414bcc40842584011a814265e1601f0905210442909109a8210b0551c3b08ccd066e020f2702238844710c383987032011304da4343500978d8108586a370e0377e6a5e0242c1300424ee36059086988462c8245e2c8248c042f08d642317849a8469508d3e4135069c88831151c4732a088041100ec91c04e8a79a8121313c227a04cb26e1e84809991e008d8093d008842c341c1b80f3aee0d8026ea21a4c46e110540431088dc1c10ca8043911910b026160886c02388e402430a0081a0131591925022212140777011503602473901c1a123e0620e251501602961196a231505496234f9501d929881e74311b41e4c252646d4f070b330649d19891b3010b0d00b010d0021693071f035f))))
(br 121
(br 139
(k 9 14 0x701d7c03904140086af8c46da68093d16c12830620902052084b489a04a080a5858030d2580d311042a05eda5b080a2b896ec6f5b0943d8b37858d6029583c18c88b970d642358040c561a4b8024583d8434c401003523486199010bdb4b890326fdf2d82fa30b014421ae9e5c1cb11282098b48681b4d4581a310b01d10f31662b7a74323c864798b15c4adeb637952548dcb81e0db7828382a1e8faa3414b2642a0a1706344d2198106504211583a812084868d63c8159eb484c58d61519050553e050852cd935854b40585dc20c380c04e2115b286c8e17020d832b60be642d042b90934870b014b017ae02c660c194481682c20b26068822b358285621268566b0d2042b694b4f0f49a1348332269585c98524481cac03310522bd311cca0607189e85a15868c26242068560a1632014190307036169a0c81cae0692c62290b210151)
(br 90
(k 7 11 0x2513c0301077700216128caf80a039300263ae0586a0520bb82503bb866169e02c0e5ab040ddc7727c2cc404350741d3d050146607262089e852c858940503196103603054941b0149406014956c07a783bbd481b2d828a9bb2d81c996e0d80c0525bb2d8c93e070540c694f9a80e251ced50183aaa4ccc2bc28b60199064021980c76b63a41050b83)
(k 9 14 0x8299041352f017121a06cf8d80b01274c2320e34435510b2246c058080d6119073101c458786e24189e8620b03b68c929062b9f4018a8b64e0e312585872150c4d40e8560c620a4b191b40b419303715be8965e0d02a16058dddc155107692bcee3b9f01c12412580b1bc18c80199770da410b9312d44140722c6c8b2783484211b8c92c0802190340d076908b00a389e64190e4061e7c054052c79039980b1901732d24582c04340c45908334f0706c1a324a0381941082320e6a3b8820110849164e8c8040c3402c041cccc57e8c51258345512e6e2a0d891542a2a9022a0d7705544190661707760e0b62444cb816194481e0d03bb96e88690e96b080ccb9c83544c40a8c906318b0462a9603864318b042076b054c404b4893c80aa7d383998420b046d6694f1ac96318b2752e69188c868180b00e2c840a8356c0d054cd3c1c0396ddc1c80d3d45e419ad9ac0d1890297171200c5423204552c189092e061a324a0383bad1052c6216055840f0ac18c869008c42c1f1202d04611993004324980664624c802621e358c4327aa20f4743922c025e1e0c62c321b7e24c741949a25043c9ca24070315bb24c258c80eee936101d262d81c6407025042e0c0b01c4b0b1901c16370151810565)))
(br 131
(br 104
(k 8 12 0x2caa0093a0b019281c09af15012804576e749500c4de93e6206806aa2082704cf5184175d7164120481b08599e0561faeea20b3c2d162081e4a20844ac0b0361895f002122b02c0c0300c1202088291856094dc0456a24042403824041bc7a7818aa8889072c846223782405591aad20513ab8d5691386e0a0e7a0483a0e83c54570f41f56fc0ab28441e1a4542444b48dc748c040a81f0a08938c23b7e0dc75c40f118e269055915ca2088d21e4161892b0deb20e8241d0583b460e8022acadec21bc3d61a7194c2a337070393)
(k 9 14 0x1189c2d64442083e8f261186e4e188164eb2221b964041c062561e22164ac4137070224a011384f112b0b8901c22039e88b116782c9d0701116220b11d3a0e56120481c038a80e62160164622410d2372b0dc566a0080c0300c1ca86e0e8dd848c1e4c0a84ada3b944f41c07c542cb22201e4c461d9e8511501e4c76020a82907932b09811e44e944c63c0ac744e1584a08910303424442c1e80c2201771dcb2095100c18849583a224c9043e8f37930dc1125104113727044ac17d9b4f4850f808243b36a441fa7030b075fa32240680ed606257701544111e81d11102ee0e0901246128632bab1202004ee00a89187a1a008a2777908c44943109402ee08a883818a93a1280c2c5b22406f400c4582160184a070189313b082110381d070b830235e2377044110731270441887c541483b48d25d8891808d21101c741188ac8160083849581686e460e824a8b446224e08c87118588a24551a4442da708cdc1c0e4d941280c7706094ec4e62128020e1281497030f4072a4a889d87a0300e593d04a780413ac8243b03115f17c0957c4402094470584c42c104ac6e311d07a41050b1a4591e8dc142c89f7d843d008d256158f46e0b060e1188e3d2716c743d1588c24311849d64441eac82a239482b060e00664523291c44473d6103936f))
(br 91
(br 156
(k 8 13 0x16070880a158047c540582a0e3f261ac226794616021e80c02321a0bc0ed211c42733e10464c4d4011c80e6a0d1f5f0324080828213c864140618814f49f1881607258287c06022a002190bdb0f9c80b0382803071f936515c41056160ad22b8d20e15c2c0b2b838fc98970307cad3c07135139e572045767cb8b30db48285888cf07e0c1c3c83ab946cf0222b694bc195c31158f8d29616020c2062b31002223d070f4022b0ca7a016100c020e16322e078062e1a45c732e10822193d0c2320617c47a20f02c0c0434196782a1702cae0a8bd864f9c0df3c04a306f520e61190172621c2c6e0211d7db05004690641430858080a3080d78a8460c828ba5869931c80b03866a40b0dc65840fcf0324c21171f41a071503c191139011f8d)
(br 151
(k 9 14 0x5cde02804fa2fbb02e5f0d12f1c050097858320097c68010f816fcde1e86c022e008ca1b8f63466f4015f05c0b260e2584262028be4b01890621f0297e06ca01efc5e4c35816232e0f5ad266f3145c14cf3791244ce8389621448580893088043c012f112020dc164c1e376f5c2f8d83e8e11a22310d3d0172e01c66340c1f0b9581886ce831b71d8be3107190581b2f23444310bc582fd70385c480e887249808144f85c96021b91a023d05af11a0a2dc0b1a021e02ddc0b46a7d765a568b4723efa084320b044de1d0e47a425a0249856469b84f011590d49bc01018ac42163e49864936f06eee930dc66a43d0087c0101b2858283c18653d11a0640816198d3d0d00c24c326f02563e0f9940fb48e4ac23994640c42f387603653d204936f0320e3d3cb2889110ca4e34dc140bc18c5264f85ebc49b485c8cbd49be86e1beb9e4691b82e8d01d94660c14175e8c4341d05844893c8467a2e2b8aa370b0c82f37898d4b11a210385831b71d8c8ad07931f0161)
(k 9 14 0x396525c5d1a038731b7a06af81a2308c11353b036113539c122c0d1c88804ed0146a221c97c04c4118146a220dc8c2e02961a82e0a39830b06a221b0024639650e439018d072422b12c4b5f011789234961a8340ebe0ec4715af9a80581d7cd4e74435194011705014e60c029951a72258b86a033b0e42b239aafb08c82e1f002de1d9c4d62e8d0ca01d185a340580b08c902650822dd9a248e35326e0a0581c204143b1f0b188361d0c4bd025f07a301c22de6b264680c3286f1a320a01815dc34e0907b64ea24326dc18c41f16c62076b776500c310b07c1f03b5bbb798207912078cdeedc69c8320cb5816439ac6414af55097211540764230695232b090ade0ed6ee0061aee622e02219073503227b3c041c46aa08c8907410043c071f3900c6f00cc5a41e884073a05c68888d1b1e80c64108580632892273c04357c0d42c0e310f86e6905811540e0398af95a872a8b80f208287e3407ec060a0080c5c0587cd5f4030142c2087416348c692f8d21f0b83e0bb60f8022e0510e633a02a24646f18c6b08d2350b8d20b060e2fd234460ba34de3783e1d8d61076b932d)))
(br 81
(br 156
(k 8 12 0xbc59179180a498f83eee2a2fd122083d6a72039502317888720ed2250e4c4d4951a80c0101894540c8789447159e45b8c8780c1ce47d7c9500c144b1041e0305230940a008c44a1f08432790382df82f0bcc40467809280e0b124880a038ddf818a803b1188952a088647c4f0940e32114a8524389454f20f0501c07838c9620712888fdf9cb281f95254590182c984492a580f1d1959e060a464a802251f04402008782856178c4044a2a61416240701dd59e61031533ccf0a8be4b2a0c2076787b4a3c2a0a066146787ac82b6a97c3c060e8f1f398d)
(br 151
(k 9 15 0xe19448620ca24962c011887cac0b2143a03190040783db0142700814440e3080a0e07260440e4b044423b310b03e250280b061d98c28c80111004560f2604e3fa2ef020e41c07031032a626881c01032500e563ebf460882108b0858f29d084220718858110b0020f050793d71e42217843020eee2b88413b08c8290b0149c440fc986200c99dda41d6c311287c950223b0b0c5063277050fdf8071900b2a62039e60eece41125ce44a12831d1950106c621a41c4a8398808424a6d92b02bb05850449c348c4044a5f121183c4a16e55845e8c455932d0c5272a03cc84ab4be8aa0e377e4e817d8385831b7038c8624b891f4c24a83c9dd81b289500b084a4a81c1801b4ad8c2023080f060180d4bb906c10f421074f0972a10b482157835b01c610381808580701c05a4622380e020615cf4691580c1c164c1f1283e620280ada16094a30b831d01f02b69a606c2b632de3098aaf830851f3a07444088875c3a02074851e3095c3a22e2278451e72075840c2c30de8b60e96c0d2cbe0430a4a2583a5b830528cb66103af0e4061c80ea4b66107191a3164a9a2025f18838960092f14951d4057f5c108ac06138ac069f2a050bd2a310745e9602c312028839501c7c2b81e141e0b7e02b883e80b0c481e1bd6c1c5aca87c99056103938d)
(k 8 13 0x2043a0a0307401038d6091b12772f4328524101c6c19dc140447c94c49c6ee0b6c051887c310162219208fe092a2ac18c6ed94310187c1677364da32de608b20f0c2337bb71a720781c460787c0c22444b23c83a09b22b01878075b8274136b08c8f9c84687832890701c2709c074632894692e893a3b858da59038c91b12c262be01cc439139547c05015c4460f93c08550301c7c87078c20e62be116610f2082871051c88220d9939c255031f8d1020a316d93)))
(k 9 15 0x7daa2f108364e0371b12565f82207771ca241b22444bc041ddbc5680894569a8d15a022705d1a57123606c0ebe8d16c72de7a4997c691889604190f42d2606495c4291ebb8e5bc230d8942901170df260b4f44ae2390062634847f20164a221c9ae891c859580e0eb54d58922522162d8b6ee39196241c44040e4b76e320b02d340e0642b51bf8d1944e2682c045712360e865910b04e4a360da4eb68519184011885a341cf74431468398d0b90862170d31e4a834e40dd3c4c6958110382915c28e635a4854681cc404238895a3b9780884943c834e8395f191942f120856c21008384210a2404c5dc084942f2b00988be0ea2f22440e1620e549632db08432079323c00c8858910b1924c1619075f034960f44bd26901c660c8349836740725af5a20581e0c071a44a16a32e0622289d1258a20b12e265c05940d89434b50d8f877972d06c420442c07f44594b51bb114808b80b1b03a9d49c584a0f002c23a164206c74641083a3316a78901e1636c625f8b1903e4c0dd4a8c784a1b1e8ca8f212a4c2750f078d03)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch38 : ClosedState 0 238 (0x200000000000000004000000040008004000000000000000000000000001, 0x55d5558000000000000000000000000000) :=
(br 100
(br 125
(br 131
(k 6 10 0x12a01045b49a0188cc20e80c4686428237204874090f072540e9b808122246be4a989d8764d045b49c0f0c51a564790c5d316d01e28959881286ee2c80692159b474230f3b93)
(k 9 15 0x391906c119d81e01469c888722ebe028ec590ac6c022e960d432be0b8221e766212c5c4b8b02e421185e2dac118ecbc4f2a922585ca5af89500a5919789a35b686a6b3108c0f0700af9c862250888c0f073b0394d1daf8c46b0889a1607804252c5d0c1baa83d722e807049ec64da624e0452a358140286ba2e4240f433111a0e3491b0e46ca87bb57ce40083c0300a6a181900aaaf8922a9dc3c32622e1888f0f8d248063517b1a310f36bd8da0880c3d0c024921e620c4221e86ee06256127b0071d6d436b0dc01807326ec200cdc22468c43dec664cb40042e7c11b927c146b008682b1a8680b110091978be06a3db6ca8e822469ee543c1583cc7b41a2f91ac7b95086af6d15888ba3104a34f63372068095f1ad0c098d3d8881a9f01233909a861a4239e088042d2c0c8792419098d0110b248461297ba0c81696311ad241143770169a492344d158891a3201095f170c461bd82c571a0ac6a6243770c51ad606e628d591185f47e68f6910498a343c664d441c5761409b90243c0724849715cac80e49234221e13263486c1112a341588ccdc80e8d0d86a95968ba51b91112879c8228d025b93b0242257320ae34d2114f172221a0141c49a5c684b3b250d2122584a7772221e5e026341104c085e2e4b256362e4ec3217958882664090ba9a5a0ae4c1b0b5257d553c0511b0247a34ad44219dc98598881e74b30d8942d692c45ab302155d6357c8d1642caa094b0f1773))
(br 104
(k 9 15 0x17462af1246605525ee4c490022a42d600abc4909ccc270dcbdcc3919d7ae80d030a82ee601c0ccc07495f0161b9275c138d82d84541502cbc0b17d545c370849217825234137d706e820d88b093b984617514b75094511cd7c5c054dc164c398065a0937094441bca844112f4de4f84730227357ae944735f2d044616bb985ba91801bdc9849199cd740ba49cd7dd554016eae64f458a84f088a84620afb9978921642c125573128b824b08a81605bd98abd6173934b0f04e421381816a88aa962e13c3c0c105852c9c170381b171384eb21643c0d857c5397a2d13acb0c9b980f2508c0e2a2bc415f2d1cc2aaa72039325eb980a59018ab09464c24d048c5f498254107730964a49828a939b86e2706e2a1d0109c2508c0e9315370781bd818a4c1c40b0888d822020548c1a0f1445f49ad838721cd049c0124c145584dc2464279681ee6068d23a6603466b2198152a6e5b8aa0e362f8c4b45407875ec2f96b3c0b57bda892a0506804541687905cce4bd1d4961602c44953713c6c54952f92a460d8aa481a0143c0337bd08c5f11a58586e1bafaab99784b0b0aa022a0f64f4b0b01cbeaae6258015f5549170549d2b82d240f4782ccc0b4b01e0724828cf0c6b1540d8046e2a730b4b1cc2a32c21685c370513ccd309b8c85ad6a32601d04f62553c192580f2a362a088ba3a838b2224aa78d837d50366e0e12cd26e5e82e6109746208c0eeabe9333272b)
(br 139
(br 152
(k 9 12 0x10021600bca4802120af3c2b310062b4f088560216a200c56250d16414921245e1621c0b232b09011502366048284a921ed3c1e1e6ce04b13e83cf77236064244f55010940259678443aac8da0b980d2790484058489e12cc8d8f68b2442d0534731ce1c0681924c43c3c8780c0782926921606564694f2ec620b911b2b1302682091cc358d81282274e09dcc0a23b660212221280c0512a49322e46e1c22e6249cc739924e1c4931130f06c0208814024b8040500965846dcc051a4a7731f65c0a360a94404245989e2cb9cb8142c4b955cc6c0553c2c05240282c6c439455c3c0509132b07d80bc042cf2920900c86008480292a22489227590860a363d92849b10924d0b2f011510c124900649b102486d32e2482414252cbd8752f0482aaa02219241282e614484790580b2a9e5ce6469310f1365)
(k 9 14 0x865f084108aa4988654310c92beea08242262897c62127b190babe2b899ec3497c6c82082d2baca869a1689a26b98ac0990924390a84caddd5c8609c6c5a085540415002465a1245805240a8c934152b22c3201551306400958ecabb6119545627825340f209de8b9875732a8060139a6855733b435f1ac550f04ca27b19002920c9244cac493b31970ec8f7b1041e2607a484d2d1ac021339aaa181e4902426e103cb40f158192b1324bbab8d673024663c4d43511340792424ac024ec3c9a2b144640495937155c4d03c4c0f092489a24824af163c03c24ec0f1682d350e4c140ac0524268589a5a860c8869a2b1303f6b515844021763c646b0248622010251e0719775102a0188544641509959882345806221e00206860900c4d340084835c89e4844c64132b5f0d))
(br 83
(k 9 17 0x149198bc722702c6e0f130aa6d391387537178e44e3b73001750308cec4e92138953980422467666079b44f5c098e44eda088c8ec1bc88320f269c89c33399dde8063726c7bd834a686eda55391b45b00aa8984608c2efced0c01018ec209280c76208232581277300c4e01dc84902c04144a0dcd201051e44e4b02bb23150169e8b398060a9e4812093928c8812500c4ae6059380a2ada2696028326d031b40096bb9c87b6d271546d271ac962a36e28ba02d3d161e01c1e8b2d1903d0ddc4c0281f2b7eb90021249004cc15004cdec088282a02860e7662129cc25858084919ba8331e4b0317200918581c7309616461883818a8b96d0348cb903802477e722593c8125b9805736d03603cd244c412e4494624237191351016761680631550ec96161e24806961b82b68038f0455c570b4d0bd0982ab8268d8280c171e015b4098241464c54403c1937070dc4e077a1340e3c0b026db769600c3c0513b684e013b0060e3262f613404e60d8980b0f06c169ad2078051b0882db4dc371240236054041e6d0701e424931554393)
(k 8 13 0x25161d81313b08c9b81e092492227eb8989219841237324aeba86d15998e607c9a49d84fa089825342c9d06a56320ecea9224a0858730c89819905a5cc32561e1cc3c560bd05d4398480492760b584350900812024ace672349cc9c2682326e0e1583201cac9ca2153709c972089cd4352b0910213c346a565e3693e6a4e921b8ac0f03835a43913aeb989a268d231199709ad6248d2e6aa398c232561a1b82d3e970ace66b26a09a898d922370ccac1cd646407b986a2337392d0cc230ac35732f750bae69a199d8581b730bcb31c81a6e4673350d48b19010e4360105e9e16879a87666561219866da104ccd44f0489e410b2b0d841353727111cc0885998e67200b350f0166a82e65e1b9389a1936836d6331325)))))
(br 88
(br 148
(br 109
(k 9 15 0x4701c14072a8150501c7db50c21268ba4b4e85849471240e67860de741f471b4766686be3592c072b3693419838f49a0dc146619924334d5d09ad2372acedfeb8376d26a7431038ca88038c9b8327a4d7b6511c491b8285624b6934cc1783c0e1ba4828560dd240eda3b33c303ca70e89d49376d0d6da3b17554962671e2d1d0dbc133d87c7b05170152f06e2a92960de8caa4b0f0b4e6275440fb983e2b4639a59b8d6a303999585e156dd241d16d3c2adece83a17ae2cadc330b814d33aa21245f6ecd7b4d0dc079be68150f0398986b72d8c5ecb74e86f9a026756e9aa2331a2488ea707d3d34a723b683e4708f9a290b0f11a1e5a96a2d09878bd340701dec66dbd21688d0f4b03c924b6d372a4048e8129e462389e375d274b74f8d0f0dc1c64fc049245527a18786e7b190468600aba87c23d8cb691a19065b5442f014961e191ec0a2325b69f80e0e81247293b1640e496d3363)
(k 9 16 0x3880a2a920f9c5cc0faf8b6de6333066c6f616e142136ac9942ca488e7ade19b1a181f21318e6635503c7a321cc423d7b219d8ac029e98c561161b1f73134323b0515c3846b2814f55c168143e422b0a31ac61e28be87a4d03c76162a9341f1a92122e3e8660e490e63307259356c723e9242411a566e2a0a83e26c6c384803a39042b8d1f730140e2cd363416923298ce35f03e571a660a85d038fb988d233e8480e8d330ba0e0b13635276f5c4087c8401e34dc547d0aa1c241f7307d1a3687b7e0e6602896399d8581d1a93861347c0e134423d5b135644909170cd8c0e6155496049640e322c95c929b1af60e5b405469183d17134ba361f136355c052e89a4b0b0249b1a9228cd66a1be8c211e847f16f6b6d0dc7a320e7e4e21cd46d208295c055d1bc6f3307aca0c9f86ede0a3a1c51c823797ccc6d0a43c711c4a524fc38a48de5f33310f46559086ca3f0f0fde2013334722920a162e92435204168c2482b280514ae9f8d87b1e90e041907a08812085a48ae12d043c2685a49f82b83aba9a3613564ae7a04a084d0b0f05616920a2e260d50c41268b9166f0fc269a0298d0c740905612260142e96029a8ba172cc14ad24090144c17494d1246a051359405171cd8d0c2c8b04c2c3520481052b49081051f98cd50c6c5502c0b371c5245543a30926ad611cfddc1c02cac9a9206c925624828a8127b1341e2b0503c56c6e6014c61e18cdc165602a6a882707a5872494d3f8d2f))
(br 156
(k 8 14 0xf1ccac324897c15a5b48922343c9ac62b4f17dcc31c68360dc6a68f464240c83819078d0ba3263468326346dc8193f46839c91a27b19ac16a78dc091b9ec3d1b9fb299a5d630246e16a7c68c80b2e9fa35cc8c4d3b80d0fafb58bee63c87d3a3187d1d1a11a8e1e120698cca8d7b1917030d4b93ca185f350900e86d60280d1a3911a03bd00ee57e548d1741631818c40ac069abf1a2f900c0b8d230d41c25858965f79174f00c630b97c2c0e2fc6b9978772f9892c20968cc5f3520405174b6902e3f7713a5abe4b4f0390d210da1e210fc2e9a3a3c8849a361b83c05194345c313f0300a0b9c964238b8fc0c3c41238dcf41c641fae8146b2589a2b05177313)
(br 144
(k 8 12 0x4c694aa2f1c2f0fc9c2e134bc513d2a8b026da2b0fd568d7c071240f2a765182603cab6817491984cac331244c028985dec0309a19dae85f130a82e15198de1713691bc2ed61544c130b02603999d8261e1998cada4248bc5e88d6039bcc60601454bc07968b86a1d8d56ca301b3a5d5b6b4589a184927092aa261384c12d249c491317eec585e4e898492701c4cd5acfddc039380e060380e4e018764681838a9b84e439d85a06af8ec5c24157b01c3b818b86d5d06ebaee07273f02d771d9ed942e0781c01e1a742115a086af801868dababe208f4239b8061e3d07773f1319)
(k 9 13 0xd87c33030b8d60e0d26b0d0b5557363171cc0d6b1bddc0c6b092199e80dac3d6977079d00395a339534733b1666d09d19dc954d254e6773204e8ca33b370b026da398e65e45a54e6061355124c61185c0c73134d0cc0395399dae89a6b046028ad786e4e3239806d605dcd34550bcac3f0ea68580601c0dcc0700ee6150337046c60d090122e1185c0e067e32be0b89c4d00c5e0f939ecadcc7e09af649198fc0c951f97d78230325524273300c563440d54108191b984d733f5f5d8d03f35c7f1a16348bee7722a11a16468c8a832953f0541a0ce99ed1ae646028950b4900cfa230c8825c8d87c8d035d7308c03490c83eee388e201b9af892410cbbae9f9387e2f8d67e17c0dcd74950ea216900e5454272348c5d085a406bee6165e21886d2139f8034309cd67e209645c8d9240a1f03735d12486150924e7e1081256d22c90e6f158491a06e61601806e62340cfc1d81bd82b1e8a9cc273180c363d3f09191705b1716d0da4158b87e028bb588236934b2361f85c0dcd741267d7c0a51c06927e268568209d7c2f8601e2b415f1345f6c01868bc1e374369344090140e1c47369b812028195b9858ca3f17c5d3f1b17c2e9edb4233d869f8180480f344d5bc301e8e73149acfc3b7b1719134b))))
(br 94
(br 104
(k 8 12 0xd6358a8bc4e398acaa15802aaea0248e06d6be1d4730e40686755f550042f0821f7327c50753abe56ba05ebe1d5cc0901230f2bc3987a022fb61cc7c0f1b8e4bc9d1cdd40d7cad4463178630323002121384e920129c6e07320f8cc54b709e0f3121435505a1e1f006662fd0cc9217866066f320e8dce200ac86e062a56168cc011c8bc068e19924630f8a4023f17865991487c0d84adae4c4702985473d17dcc9e1e87b26f624c6c1e24c634e7a122085f1c8b2e6388e4fd04499487424dc24d842a6e7a4e0b2f605584f68e7a00951230aed847093d85218aa8ad864c39baaf878630f148342f87928a25f498a8b6991263e2aaa04e151f592b370319)
(br 96
(k 9 15 0x1a8037503c06deaa0cc4c6f318340dac3504a9f6f3303d8c010d3b1466e1d06c5e0d81ba8d40de8cf401553b13c2d0f88875550f80878de018d476361d003754f1d404221e0b8c275633787613a30ea6f83358470d1f1c088e962254713c021280c396376888783b4707b7cebb8731184db419b48072a00cdcde757306eee75015512a8e098ccf40040ccc0f73553b5d00613008dc0f1a88bb8179b9081e009a898990881b6d192a731a52a739911d466e1233ac64aa468c44ec2c352a800aaafd192a1e889d8262568d54333b5d02e424f0bc2117010422e264044d1c04c05543c009bc4cd4353186619b582b06b65c857c7059e888151a814c60a978493e153d2641585238ba1eaa0276ee621a8e6771cc350780af8986b01e6e6b730ee1e0226ca03c8c233b8d4bcfc3987c735f13c221f771cc8c3c5d44210d8e62d631cc92189089e9947002476b1f0741ec6aa13ca3010b58c3c330dc7c6300878f68eaa2a8c6079181ba71bd1d568c3f3798dadb40c08cab46024fddc3c2903ce6de049f8e6c66a5e0126a01690d4c40ade9320f09051cc060f5f0aa02398120266054b20937056508e0634986a32383cdc1483350f43a590d4023d0911c0ccdbc0b11c360109054f45c388251c716d0aa06090f398e20901874090f33633b93)
(br 92
(k 9 14 0x17a723088e013685af9f82a7315ddc0502a6f7a1babb28095dec4e6727e27473411f92af89856af0240a014563a7e0ac247ddc010d83a723dac80c1b00d3dddd41e8983d15abf1c241e8987a12eeae048721591c240b04d1c0cfc00818ac3473158faf8b8c61b5947e2a318122d0566a3d16cddc4fc9c1b008a49e00474513595954245c28b292e2e389f817610dcfd6c4c0e25a293f150b42a08e7e4a630540d3c51348522a318e848b85396b485430856a21a2e07a9c8e710e8362a7e26ee0945611c94c6034f11c2b318e848b8821d0a86e1d09024091c504dc091d369f9383527238413500d18a3370d42c090fc306c09018ac34090d9042b0f35610163d018ac346aa27889c0103009a306d869c3bee85fb8820f53882e20d86e82b6208342435868040f34fc4d7c028a80a09cd57c0f17133b3107b65051c4690298c3eb2e600436e60d804ca0a11c46735f3507d8c242c86c2409371cc410e876e615370743b1f095f02d0ac09b8241d8f8140f9bde8c5840907d64375b1648262f6ca0e4441f09630b6395d12b066dabef414fc9c0502a567e048fd8ca9194c63f0b5b1947e1b8fd8ef447078766e510467e1fb185af86e1680a1dca8ab281ec66206046dc02408ac475f3f0e68e1b0fd8c069e0047b9a20804593d99088c662f62087c7ea30ad8ca905ad84e0086c8e2a550f43e633b15f881f044560b065120cfd5ca703d1c0315a88561f0098c2d7c6331091793)
(k 9 16 0x27368e2390ac245e119540f0c3536ad80ec1aa83a6a07c84331d2b36ab846005bcc30a9baa8991d109a8411987c7442561992406dabe18c562a8ac5e0c05485546ab6092562eaeee00a1f153998f0c173dab895e31941f173190aa36f0908492093283e2e6f57830d4920fb98061f3083f8600f8c1f3484c199af9d82e5b628ec510d42a7e1a8ac4c0240466ca6f3b04c023b158bbb837088124236cc892332894c08054a9d9b44909ccca256ca16855bc2f2613954151c89d945f630046a6d6f0ac950540554a21592a0980aa8262b066d295555d0ac6aa2be18c42aa124b42a335d83b06512b0bcd43300d25b64e8c02a51930095948092b178e83182a02aa28854ac5c068a856a25e420848e9e4c83c046f004fcd45626ee17506b60bc0692019997654832e44ec231975ec4443a485471194c72ac583933b0b31))))
(br 148
(br 115
(k 9 13 0xa82ea20286a22920552c00898e60089c8818d19a80a561282028813b351ed4495008120a2a384d435319d803c313a5b9888763789c6a2b18c35293b5912c56158834602e39d848633512c6257229212d2403248040a2a378824e3502b982e262fa884b1715c012cadb7bda6858630b92202848d922091100237090305cc6318480a1731c88580b0a760e826490298c2c7b2089104c09bc7e0a3631922630b0467302d198c2444d42a9d81118c0c24318d8c623238a018deaa0b822c722ba2041406633105caa63026ca1731e3842130b98e442c3c0b8e87e17030140600b28e605170b4d4300263118795411124e63f8b28dbcac0883c240d844021ef62c80c120a812e63f47054e63f2b6f21a581539925bc272480c55017b12a0601434d08ed63da58122380c02f6434d5b8d)
(br 109
(br 104
(k 7 11 0x10e8c42b084e154900143313787aa8661b37958de434b092de03c93be0aaabd83a24c581f3a869a0def6b2048591d0abd878152315b081e34855643187c3c750c6423b592c669b8f6de0dd54152361184b2863213c3af6048750c7b11c7a9943594d5b)
(k 9 14 0xa1f199244a98b2892050247c5c19ac85929496f264da124c4cd8c3f00a76de63092aa7712ade633b8304249550ab062a80a68731f3189208554743e6676be1bf84c63b958335d03c1292aa0285d650a5bccc4a99b19d989067b0aa9211d25bd7c01127a449551712421e93f0927ec6978e06cde2155368221ec44deda960a43e424a8145f3308d8c440cc7433298536b79d82e3f066011d3d81d7b596f4d5b07e2ad78c6761600f5502426770609a38120216be04c13163dd48123f1bdec2d2c1f18dec2609310fa289ed643f0f0fcc66fc3bd2ec3f5d4b0b42a1dc3974153785c51630f31b711c05319b946166f0dc051315476fb0600a013785919f80b172a425d78ec2d943f63165bdec119b8150fb28edec6b1d8267a8e19454521f01615b19154320c95774b602a6eda1b96466dc049983c0fae8c41d9561401198485e38b215134d64b11a78aa3eb6be0f82457ae83fa45d03a52163212db45d19b71841b874648d6cfc09964920f4b0367b5bae82cb69a23814ec8b2791caf358ed841680ac836470f878c82d078faa8b80136d38323a132da55a70a51c331e91c75743b0e85d550c4295d3b476111c0111c7a0a32b2429b43304c025915164a51d242c8c83b47c5064590ecc9540c9571d1d740cb6802aa2a8120a76621ede2a8bac2028a564092dc9e148e82f5eb22c8741d3f5d13c3a4632014b46602c748c0e828d65a5c8a48d6414aca4b68ba3684441d68c2a2521616944c46f03ecba310772a98c18edb878368e8a5649204af4ad550f0126d23948236d1d333b6343))
(k 9 15 0x2495457925dcac490430210809220a56961252d34730f81ee1d68d3061eab92c1473633b0b0a222268f422b604414990880822c60e9585822028d881110104416570e1598c3c2047622c6fa321d8441911cec31a3805656c3d064042c8cb18580a7301534028d9660232029dc38188f9082228d236616c61e862582a4319086b29a318b20f1900a0f24c0a68c6aa0298ce6976f1a2485bf88887c371e87e9a08fc4456c3531190ae91124de631fbb87e966a1988252212b1ec7b3d074a3b30f5ed6c3f3dc88c85b7d0cb067b5905c0a929a5680a46105257cec2c19aa8ae494b0fa6e5907af6c208cf6dc6416ded64929b1a4e1bcf491490826a0505a27411e8245c02b68246c459bd6412c1e360a316d07e0a17039913f5d4d1d190663505415644707a8e048090e820ec247a0a20934b5645c2d0d45bd20541e5a07a38c862050a8d62f224897c050b9d848d8660c8280f3111ccc3701e36320ade2087a1dc88d66f1905171d430492194b29bc353110c320f37828278110c921e9255c9a0a29c929a022e0968243650cdbc2d118da29393f082663531032ca0c9f8574d6f050148201171d134249983b4935310493b26d989a351588c7448d989a2b3f0f06492820a12415a4879f8320f408ee812b31506433b0512441874b17090b13)))
(br 142
(k 9 14 0xbbd8c7488f1115b06c7a162e1221c145925094028584c080b9f1280d7c2c80c130e4fa1ca45c4c088298c020847a635b089cc2c013191c3d0158c2c643798c442e39ae8ca39b18e62e165e1490f6e2327c01152e8e648888580d8583e44b2053b70e154719170304a091900a1216148048cc38289402c32120a2581650092e809ce647300c12330e438125b1080c64790129171310ec611b989f2e8d8e619250ba36256f06c820d032739706805644b06848b8982202e0226ee3983af2555d02ee63188859781e4a836145d21c1a05cab1e283a004cc345d058ba0b190f230d6190dc04342e9985b190d6f13004c600cf89243b1878261a2e06be864fa5cee0b0c88618c442c8719170cc4fa5527141744ab62eca99c28222e0b854640cd7402c28cb789543e2b1887631743030540d846142e920a81711490b00242828a817318885863875d432f06f3d5b008822ead8586a03b7e0aca170d62517bb8056b5d5b006aa091bc2eba028621cd43925882155f82b285b410360a3a0281b78520f025041b008b209414b17191331)
(br 70
(k 8 13 0x124464288c64551581647144169a3989e5988b187a180215398010b3f063b3610341e7e62239cc1b0091c439882ecd8d0c731581e0b3cb1a88c8b80d2b01e473f0fc1fa59187e0fa88ba7846598b848c8a3b91341f6d1b4021e31e284b720f90da2d0d0f804773580216c53f851341d058c8320b4b0784202274dc3309e4202161cdb43e8c4f06874010f63230433a06dcc02ba23a88969d008583607c3c37a631ce8152783cb43e0787d8d1c63011917430328c4906958d4083a2634e1887934161ae7c9f2e818064a0481a0103313f1c4cd2d82c240d00818d6250ac3544612880d00819f988b8c84a03c646c0d0310d9f0b0021a36121cd749d1981e0216078c818aa0342cba9a104021696408029600c35ac553119174313)
(k 9 16 0x1b966dc8d231913423770b29b1a0b08f6e18c34b36613886c63a322e3b827250f45c161386c0d170913420e68dc2c74c33087e3a0931191743725064c41e8cb780b4d084645c238d9044d0d1b432de3a05c64460053a0b350422e9a1885c6434250c4c0d368da239b5ac0d31b05340cc02460d5508c4aaf4d7706911c05dceaaa04ed446556d0dba609a382e47014b096551b4d5d11661002ba8e06d1aa846256d05c266d4b3941731cca685a18aa30485341990ceaaa21a58e610a1a6aec687e8527c3e5d128e63f1b52a1f068da9506d78050e14e4371cc9a87578349506928adc8124300801151b4af00a1869b81537048fc8d431d2310c9d00858ea8e2e11d2c1d239683a1f9bb6837150e8083a374ea5c021a263206098d404a68553f5d8d0e61b0040c9504c34a3054c404845d75550621889bb8411331859a8c6791051a3a01a3424130b4d432f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000004000000040008004000000000000000000000000001, 0x55d5548000000000000000000000000000) :=
(br 112
branch15
branch38)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch61 : ClosedState 0 238 (0x200000000000000010000000040008014000000000000000000000000001, 0x40000100055d5548000000000000000000000000000) :=
(br 90
(br 121
(k 9 17 0x6a0501e5d6c07003b16b2a882d21a19482b64505074065a8380b080e0365eb60d83b580605451e4061d46c1c04fc208051d65c6c1d6c3a8d80e2f350ea360a1d6f435141781a2f591b25c1a060d8380a186e188fc7f189a8415b0d028e82d8683fc32cb8971fb283c04836a0e278141a4ace1a80e0a1281e5c038353cd600c0e5a02c23f81b17128360d92bf89e1b079701cd4094f62c020f4943d575b06c1c160c39c3474651941d6c03c141a060d9941c050c071029703c0f062e9e068365e076b042371d0546e1d032d4620e8d83809f8151f86220bf9a81420ad868e8ae07a78382107a791c0a0d2567a915c7a4ba0d043f1fcd445354562e7f0d1e46700ab828e806cc8744706a79e9285a2d8685a1680a38c2f2060141ad6010780d02a5c7eb6012f2dcb686182b65ef2373600e7f0620c847d18a08d21a188822e7e9e038474f350287e1a8a1f8341f814312d61069365e82074821b050681a7e9a0b60c033f0701021009aa787a015709e42129e9689e3481594ae010d670b04eb2570682d02b383f416119c7e1a62188d47e050422e0507ece621a3a214fc1a410c40a10914359c2c06a18d80f3f02aca1d079681e0a1fa6c1d430d030b633dd8a8653d0517cae1a4a3210c3456bc8b42c83cb40657cd6861a624d81a86fe3a0040698a1ac8f2430f1b014010cdd80ab200be8361e17cd6629b1fc0c8e98a1868188621034f494413286c348943d3c47278345b3a8fc6d140d83f41e03c6c8e65030107a1)
(br 106
(k 9 16 0x2c87405139b8b2039bd188a0380a22b2128967a3ac22c84220dcacc744f59972b3a3375b094023f86a118e484562222884943f821084b66008943ed4251147c9dd40101c4baa2cacc142c8887cac593a93ab86e03c5411809f8233d15804341198976fe6a2fc7e467f10c2a5a0d2b828e83521008b237410f4020a8e4853c01214f55c1c0283c04350372db305531c40a014b41a3a7a0e53c06f66a7c60a3511d660aa79683a1a424a008590100e252d072297f5737050e51c0f15c24ac3720938fd48151f83fc3f1287ed41f2714c3e34d4c221f750d47e158fe021a3a3f8447f1f29c10fe41239682b11004152b1f0e4953e0c2148e0a7a012cc0d1d02928029c8794c7c9909c56b61588e4f6e42acc8ec222af360fe7d35028fa7fc60856421252d16c169189d852c392f846393f0f442252d0d1c4150e9682a274b470b41a03e53e0e908bd2c2d0ac421a1683a2a274b610ac42b3756505a971f87f6006d43ecb93baef8617508c2a3a1a8fc1a151c9085a15118fca7043f2a80225151c45212da9cc188e114b3bec202a4627c55b4b4f0b27a2ca9966121e804742cc9c570ab613846238a89d2d846aebbaab8586a4d8088a011e92e3525834842c1080454572143bb2428a8c28a160a1e8040a1e9386e6112d641a4208a020692c85842c3508c350d2116a0523011d312cc6a0b6cc1416b88a60a7a0285a0d1d011529e189a853e305182625a1c8543484942b0d41a3a08a3a022a0c414e429271f19)
(br 146
(k 9 15 0x158f4109c57c452f350a4e436104845226d04191d2b2708c2b9e86cc10d808a90a1b390f43611d5cb4713509e421d2b27bb11e7214d146116cdc649c04614541686c5474112f2b16c021e888c2570b090501419429681a06c29c90a11034e4ac190af0a227a15814d30682416b088c1a3b6a0204461212d086cc4d8c844f49c2d82dd42b1d1f4390d210141e0d17a184e2b25cd78a03406d4272b85e560b36362e064026e0e84e2b050a42a033600918211b09c52530506c05f414c4453192d0550a2705046578ada80b080519014043c9b08632011d0d0305c2a1b9383a151393c4d9388ab85f479c878020e444f30a0a8d8374526c449df40a9580c3aa29c8be150e80868f82a051a81937270034e10a78320137230440219006a43c43054465f14a78643407406a4bc10888220a83a46022f89c15bb19b70b46a0508c040110d485a2991858be11938ceeb098845350089e0f83514036a1d514394f01eea02362b87a1c90a78ea3708c7406a403108423d4f07c0a4703a7a0f90a7a284f851888815b508cc406021623ce44f0b4440301003525b0915a107)
(br 96
(k 9 17 0x39074144b12cfe0b5e2bdfc3c390287205a10701402cf80a3e720767dfc94970460e9177c5f0e89c64c4d4273f8fe7139a116c00bf8e5147f0e8a40c343107c2e29010450108d98f23a4a0086401a9034b00c0319006843e118bc4f024c8363a04812021b178fec8b0d89c5f60da0dd85903164042f1b1705870f4119e8e8d2428c8883a060145c7201404821d0146c71028880a070e3f83a13a082d78314110474064b8881127104521d3119235900a3600ac232060480878221b022b21d3d024110dac8080a061a2787c1e285fc3fc1866d4740e92d4262e213829281b8300237be3286c9e1102406841cb40fa284e251b0071b9706c340c0687f141b070100c0301a111c251f7105a1b0fa58063d0d508e87aa11680781d092c04a42d83622013852e8bbe2d8041b3c96cff37060eaa52c1d4d96c2530dd822b0f0988c88a18b083c450d0448a0107a10515)
(k 9 16 0x70fe42271d0d81e071f0840c070048f64031fc6203590c43c690083d0831711fc00b0989084e09b2313d9c5a9829292e05258d6c200414721c8291f057f8301c3a028d205395b47d092e050bd2c0d0280a014b6102101171c8d44b2655c160c2c97508d41a20834f208ab82cd86b6103e07390a5fe0c0700a0f0625804460dd90b01a3a105fca4591fc3e0c1f0f4742b11579b0c411590443c030d10ab60f425a122c48e108a4052c0738cb81f7d078020f4200a36a600237420e6e0025e9603d08483e12a5864079f68714013e8563d00ab83a009092858ae2a484ea0f01070028943eae7dc515c5714c5805fc57158041ea47d128055310ab81c2cdc010f83c1d0f87a010b570024fa9056011d214014f210b07098302e2501da852620960c218106e25211eb28328e3c85e42089480a588a1d20402421a1c83252008014b0b090517622006ec0c11009889e188083d0b0804b5a3d1d15c1e52025a609625687b82023a1a0055cad1c8c8c25712801297f830511c3e2386cfaea0d8363d5715ce4165c1f0d804c20f86df40de29fc3c1fc04741b050da19b15)))))
(br 139
(br 121
(k 9 16 0xfa820382b51811f5053c28c080ecaae109028e0196c0e2d8b7165eca2d81d05e457018ca0e252d02f23a1ad95c4f2dba906438b22cae0fb15cea8b0ac64274365054820f4596e8736361042a0e06d342b790fa821083de440909d41e0d3c2d17b58822b02a7aae188ac3c4127829b518a38a9a71b07193f06589d12258403578950c3290812f21eab90c1e9084a12c5a181e82170625d625a588d8fa1ec585e9f026c93c2f3eada0b48474103f640dab83c5b611500c03c0ec4c40f09d64a50c03108f50e00ec4c494652c0b01cf407430bd5a25be87a15c6ec55a25979f56da40250c9b0e07086365ed6012f306448b6f2c20483c5a1b06de66caf00c370e2f438b054ad06c820f43870f5ac1507958c8285fe9136438b97014d910af93e3166e5cdb43a5beb48979d05e0520bfa689d074b8b51690b6504fdac288280c511f9087204818861c0701cfdac01884fcc4511455c153f2b190d05a4b4307416820745e377e0bd02360e45e363e8bd0757640b05e36f216829874b4303a381b2f0bc82fa179c8283a1c9885a4b0b038816ca58165703968fe4208fa1a5e02cae072d2907e90a1b15c1a690a87e5eb623838ea068fcbc75e484470b7540712c1a875e438b53e1686af85a01c6ccb6229150301)
(br 96
(k 9 16 0xc8181c65084533a148c81c83894847f0a948ffc12909445306025a1af8c36150b6165061c46076b2d00601e3005e4360d9ac22178a404791641e3632a226c74aa184b20f29412def0518b4a4861c29518b6bca30d83c1828012101402fe084142a3f81cb5ac211445ad61fca24a3d03c0c440900c0a3603de1a3aa4406c161c1525470793a198b03c5e0d0820209c0f2f051b3ac1b91030332275c5804861c2d0146c1a22160721e9e472440300ba8d839228b078b2698bc05228b1d4236e36199b00b62028344a7210ea8363d00ae45425270142a512f042720e487542a009783b2cb835da85ea2270221e07044bc146c1cc38c223068721b2f0e41dac138e61c3123068c9088e0781c7c871b00e8e9b6b01e5a0d111364761068472d0686c3c640c110b48c1b0706422210d3d13cf21b144588a6bcb58418969e48c4f0529e42470a594360e288310b210d13c21028d97809f8061280c16c231219911b47ac84a3d06484118bd049c74bb0050e00929895e018061c4ab68e6b80310ad84a8e0bc9c77ac0430f66d23ac8406320ff5d623220449469188a4841098a2405842c1089c06628903fd5b0f41bd62cc8402c217161284e051b03a82473d1163606ec4529e12a3818410dc481647290107d8108d8251f52108154e8b1900203871887a037108d442f0505e023d2901366b9208bcb9310b47a1780949085d195e009189421a709c3a7a0c404bc00a3802461e82d8ae4230bc9c13d788cf42f0129654b)
(br 91
(k 8 12 0x1a65c03158be02960e404340e404ad1b10b48021b1d06d371e0a188060187104024612ed211419084203b20367432070641d07227bd844381c7429af830390514b4a3c3b36d65a028340d028055c051907c1d3482c1805beb4cb86947e280b3296a202823292d0b40c5607c0e7d2b028d85a148283a0510869e88910cb92c7a022a108af0a818ac2c2107c0c392b4f0650e8387aaf522b81c07659d15e6dac15e14633a158f437361c80a0d3d0146c2c440625a22148143c0c038d9589b05afa3c05153d191846119065520e088a21d10868a2c20843a51a3070b013f)
(k 9 13 0x2c7f6b128096822010747d698305e22668c95e1cc38bc06646115a3a535741b5828250284a1b91111ac024888ab81bcd190d0e425008f6fc111e80f69178d8281991032441112be85cb81496908ac0d168182d06818fa0d2b1b084a210a58420454442061a4a0386c420385144818d83a6880e242301a888d88a212d9624bc10a5948081b158f4021a0f436222900c7a1bad0507cad044a4160c010d802c6efc064aa21e811571b0502227018d8ca088165e3603132f362a108f223872ca0ed61e9e42757166560189cb4724289cf42c440c48474085e4742d650719414988882dd541097b215210b0102721570041e411672285210b00c030b40414969ec29662915829150131054212d274707b0a288840d9464b511d5aa2598625a03453b22d435ace4841b0d643664e058511b01c7c1b321508c1a1083b58180742c322207995e6cc0fc29c81a753c81a11108583a51191b2b0460d2116dd40e9086de41d0e42d2921070846c9088d041d214231d0a64584e94ba4434441d108a4a21481838580a78f24100c569e0f63c82538f46dac05a08085713b283c0d0b09c5605f7e7229d68ad445717828d8882b018788e028d8880f93d1322935844f43d2b1956a1ec2818053d2761199b3f))))
(br 83
(br 133
(k 8 14 0xe423d9166841f2512ea11104436f2031e4311287c0632113700a06029e889975093e0a23362a0885b2950964140e988140511015661c05014448c4b0293f421e454e4313d05444110540ab64b814e47c94114b2e559f19e49f408d8297a18fa08cb4c4810a92812a1a28f20ea050cbc433d20828981917a580a014bd0c17a587229178290858233e9089f118b4a52c411485414440a8161cfa3ece0540b5e02c382246661685e362086c6b168ed98d62d19c1ddd2308cbcc40a4c4b47d21dac462d0505a422917e8421d2b1101133570e5f47c045e416908146584057d033f)
(br 145
(k 9 15 0xe11414f8542161c2c220729036310f05632830701fb20115948f84a26c87125a0440e42ce629f44a1680602423e8fa2f9b0365e87122a094d6111f02a9f1b2c4440e250161e54833220e251fbf511760e031289cb8430499e7c1b0945e0fd0bc45259b0945ef22a0881c09178466ca4290bc543c1b856c44a3e218b41f6710d362d395e4542d4105e2a27760a0b4031509d883e130443ecfde19cb445018ce422b2e04c1367122226751ef04a158fa8d883608c45144233898289b15045441b1d4841b2288a1856216709cbdf8060b0b50c8900c84542f4540c4a260fb3e086882028781b03c38482d8927c3fc3869090e0d0501a4216c4eaa3c210297a185a01c221b01012f20b0e00a36d20d809780607fd0ed2110d150b41a35c78bc070b41a060d80c0e022a2742098a43625c46422906d440b0d8a6ec443cad50485048bca43cc38bc54148f084a213b9084261a1681a260515032c46a8899c3c0b05414520e33855f41444514062b0d1f3f)
(br 151
(k 9 17 0x4f80ca5b39885a22168343108c0b480e03979a697087e5bf69111142199ec4bc1783f4670f29210248a03426b443b10a169432f1b0535443452243a03497059b15a0a893345110748a4b835f4842125814bc94050142c45110142202b091836fa1085a3a1b089363305570841b0906362a1028e868860695a0b3601514cc94f41f02486362b88c0c6150c94b404ab8ce090b44a58ce430a4841f1a44b168894ea81fad0901c36108fa291215c860b2110e252c7e14829783f4110584d08d689a8a089e8e80c82cc52d4413d145712d68bd2c2fa189d10fd42051180a11610367a4d08ab82d02d69284a1b2f9b2b429050c45242014214b0b0d81cbc3c28a280f42046bc460e91496b4570787e2d0729330112c0a269091625c8c48551b071e44b06a8412331d12d4212a84ce27441962916fe0663a4a1602c841e0c330f23a210d01e846b1e6b5420ac212834259702c0a0dbf5109425330a2c1b10947a661a568296e44becb82205448feeb4336088f46b1888c0708c0f76312d2101f36169e584120a7e0600a240d008a48406908e85707d68f45e0a07a24a114a18f4230783fb150869084b068150d125e6207952210d14e8a012f07e1a7d17aec7d17bfbc8190f2b94e450d285f4189e56c31012f891b1a40d7f13c3357168087e0d40843ad10aa83c6c0d16e5c01a10c4fcbc1c0522819815391484188c9e8f24b1ac14bc9416998461a00d080183224f3363c94242c38216943a23c8966ca161bb06e30988c9e41b073f0313)
(k 9 14 0x451e8a6fc141a268447c0500cb4dc06c161d9b051066929069680a0d510901d2d0d05a5202114070694df8af06df90f42ad6905008474b685a494439286938c961b0187052f4300a8a1e8042405a0313420b4aca5a40727c9444cd944340ccc330682d17948081a179a4a4ac7d085a43d07412537e15816025e0ace00286964d80cf24b12cf2860a129aa0d2967a1e5a484750c34814a424b40be04146b24444321a128622c8bc69090b814b5100f2e588b42d3d15a58a208874b42d2b016110e969e868292d0044b5116c081e0d3e8a6fc159c010182d297f06989030d0a44114dd82998420f514211e804323a220e816191ea88110edc909889e0f1ac342d1e804740cb51b83a7a2d075e414fc8c00c66a131251480140a58b5546b0940e03970c50e9601e5c03038c42684523a8a502fa1a078346ba13e8792f1e4798b18886363c978e906ec5117a842b7d81052b4aa128a4b46b0d0520225117120607af14220be82843093e86843998342c0e52d20d252252d394438515828820850dac43690d035547481102860a349444e8386ba109084a50c34bc1081a2f431d052022f034842cb51883b3bf81499835a40210b386610c16ce108ce2c34740d0823d07f8f3163a0a1f841674b0288912d0cbcce2c40ace16218640b0cb38e86988663f85312312d16c3f02b0bc8692918868380d6901e331e03484740c0f5a4692f81252313))))
(br 76
(br 154
(k 9 18 0x3b1251149132e43854521692d081241114943d159128a22228240c0ac49446c340107422561688c0c8928929982208ab8d345790e4fa363ec08286a0047401890023a525a284041a2a1280c02228051712008023a03293315c410e9183a030d8688a1b25130360186ca102beab47a0494b4f2806818486e2c508283a6a09868cd890999a280d12d081e52037e0043cfa00624208e812061b130d0cc012d22434364abfce4e81a055707a4d08abcb8115704c724a7d8308601450482609be8dd08ae970ce0a0494c1856149e88a4a348546e860408ab829099a872292d0a4cc8c410243309a08e86c1d4487a0129110d14cea1a80466a11d05467121325c15b036ae00602521e104d45a09803c1293323004260995802107044ca420898d67a1480882563a098d868ea004b41a331d0025a338910c36264b4e04ce44a2094829110a611208047441296700451e0a0899a84622d9df41408c4b121289846538266118941b08abcb8221b22c86b20a81b8b137d0cc264325a1bb1e405104cd642285a72821b0f06c51028d51411218e4525f01116014d21818ce561a1154c3619889283753089355c17c45441b151047983677d1f)
(br 84
(k 8 12 0x4e098d8114f0dc4eb81a3faf055160a84da415288fc45f40d0860a48c48d80a8284c6e2c15718821a158d80912198147f4645a24346ba45446c449fe0443472288cc08c286c3309c486af81b4521436220a80a0d1333bef0882698d80267910362a677d970021f01e020686228046c118341fe59c289c7d1b113fdf0b4661a9c83e2a008d21100c48ce01130d041d7750cc2b132e17c463a2ecb4a411184040c00868f9fe08a345209464f11054270a828d8033f28c5a270528c5b0ec206c3502c39cac8151c8887e061f026821b050f07c664d1d43a02390e5020a4a04483461a87d3c459c89f8c3f0d41f390aa884e0a131b7d83)
(br 174
(k 9 15 0x90d9ac52339b812410946cf41f0186c1b13006661f0d8a8fc15c5e371241067128a2b81505bf1a8c8324167370ae0a1f4640c7d1b06c05098c929e942190362a3f0fd9df41a44e725a3325c540d5c40a8a1b0bc24fd5c47343d104f23d050cc37790267a324a0a42a0550a0a0b454ccf4640c351982d390ad085716c48824e0a38814149b88ea61248bc80a0a948c9f88b081b0525c543502898cc4b9c92e2b829d014230a41461392d1983539028992e2a3202839112c894b46630836fa2f151e42f1b0f4944e862c05114151c8260a361c8140c055987146190323005a31b2f0142a28d14051b87250cc0a0185e227e0a80c2f0512d0d78208f4b445790503a8a4a0120b3e048a874151f82a664382cc81833151c4fc3f0d4792fa105116143)
(br 184
(k 8 15 0xd5430e034945e26720982203128087c1f00c3c5f42218a14f110f41100c490c6c34540d962021f150135b1b0947ce41f09422fa6a25c4c078bc893abe8d87c5684078189e451d4046c45a28ea36f2670943e030eb2e3686288356700919620dcb804544434130ce2b86c452ea26b15034ae5233a0c0789cbbe82f15a1114348bc2b6222348bdda3d1b10c4e2f03d5797155b0347ce416fc2884c34133394413a105034224b928ae3e2b021355cdf2dbc85e2715c5e2a361a88cc10d8365e72118e2564e1389a8513ab8389b93bc82a27178d828881e151ac0f450c2f2220a0a88c040a9c88c340c010a2970f0681fb0abe9c8717d271f3f)
(k 9 17 0xcc640c38a88881507d44341ca88283f02860c837078c81817b88fa4e0a220721e0d978281e0d030fa19f86a13034f416d08ce7e0a1380da7131443d150199703cfb431226d23e85b42811f828d86a270a83f272908c56a21f65d020a89cfc14440a8d8364487a780d0294c3c4f0900a2a37160a9126605427121a508fc15143306814447d03cb4610448ccc7d508fc141b1e84f3d130d190301119c48a81b5308826332e1991227424a1f8541519cfdf47c018a2221a33072a23e4f80f1906c570c9c88a88280a110fc0808a883ebf620880c14df82d78220519c7df60c1c8a26a27711f41a060c80c3d0c8d8713506cbc44140f04e22ae3e7e4f9cd026aa198261a2a0a8220313c48140d10e7c0a035a42a060c90c944e5c0500c03290345e0a2a17834fa348181517c0828944e840048c5213030f80c91487ba7d1d09a1157178a9424bbe93829f82a39164115712829f42909dc4713e852130d0315c1c89d5cfa2f110bd0c1408ab8f9f93e56c1e85e13e865e263608cb4430c88ccc0c3eaa122a222030f4022b0180243004225a0ac44062533890250a1b0f805457ce72284bd0916435f691b128a169184d6015f03130d10ea21ecf80f2d0e25b124f83429a7cd41abea2225081e5a2884c340ca1144261a4a338225f511f3902f431ac4e84036a30ea62dcf8221a1f392b6041471046560c9a8e4391b510b40fead46735d8918d64e118bcae0021e730a168e49c442f438ae2f271b0501408864860500e9918261a219359a1e0440246272641e02a98cb08184e1c878721a571f3fef)))))
(br 146
(br 62
(k 9 15 0x11186a0c83ace453d71054843d1b8462db50546c4c710b4022a52114a62f05e455171351445e14d4514513d0d4848c05a885382288d9c842292705a4e09cb446420b4e44e521a86a4ee3762208a8642914642d0b6105202fa04c22660e854048c1d00423211484c2c343302a9e00869081a068553c4500cc8dc4c712907031f45e0f46e361c88ab819610a66e1d2310cbc210d839511157ef19c573d032061b370dd0c570dc3632118bd0c46ec09104a68ad308a1db54289d8429a286439288895e1d06c54255c2c229c474a12286d04450e8e5442f0363d10ab91c431c9b8a8163741148461b8f5c4363a120e0a0a89c0851415010e44e2216fa02c042a0442c5145390d02c27110459d5c0480c0404515c4126a0840a022a1150c45111c41122a89b9c838f8011513801150449d84370a80a3a2c4d5029e08832ce8210d14090a9b8c2160c8e809180622a88020321002422a1143aa233804848c108cf4e320b130d0223380485e4370886d0cbc09b88422a8541a26be009e4130d235b8130b03a461319510731)
(br 41
(k 9 15 0x3513cf456210e4a41ea78674e20854d629b51305435198048c3579054465a3a064022a3602c0ed6808ac5417949c93a430e26a335705ac2164e2201c544e2688a1933858850e9e8841bd482c241c1e8a82a2f391ace24e22ae298522a2b83c0e3909c28224e5a00a64014d04c025e03ce42a1cc285e4e220e875131c878562a0ef20bc9cb116232721301c5e122a360a01e262a0e8547100d8aa7874644eecb413c64f2c20983826466604c4d08d0c75ac221a02c34ad1502ce40f1b8323a46023884e5a06e0e2a1ba98467d1d7900e2a360a0603c6721a90be021b88ce80e90b59420222874b622c2285accf1e030a2979a8031d2886af805074d4365e4e1b81a01031acce3a4686218dc138880c0a819b9158421538ce6e004dc0c01098dc42431d230022b150048c2608848588a9688a2905030f1908c032450c2625b387802670d104230690813eea28061190c88c82a271108c05842c05888160200474521304c6a01004b42179090525a792b004232f908a453b58986ce8052f2f8568402474d41d23074522a00c46154f0d80f4f104374e1d2d131907310d42a3c938aa1142267b1390f0ce03d9dd5e44b09c6c2df4058480b010300d440d95816022a07822163a94514e4342b4043475115c410ce849a8562280802362a2280c5a1b9d5e42b0191434511b39071f)
(k 9 14 0x351e41202231c8162630d080b452a59d5c279e8563a290375204a79844c640e8bcd4179ab88e2064ac7aa2212308ce2516082b8be45446ce4570e85a5215c16191d2b270271d4313cce370cc42c2ae1c4520d804845471149c8c8090ce455c15c88386a471982a0241610bbb110c2431910c79190e761190710c26368e184640f3e8d81ba9488e71961073703246272840710c3c64b4271b086b6f23a1384c6720864413913f18b436161849a510f442090b4506c646109cdc0b0e4642444078f6a59d5c14070848a0a80953221088a37df0052c1a804be856d0c2781e863c08a790cce228023a130d104026084e9622c2070b09c11096823a228dc41008ee99182b008e833908e89868422b00824261e10845150109d04008489c45843393c7427d48560161092a40d27b089838c9881b1083d3cf20053c1c150048c1d0d2840247610035322868f0669e0a8660d130160d1419b081a334f1451c44488683c151089e86c207010b0dc860cc023a19a79184204c842d0da18e82c344f06287221e11e441ca88a450d489a783801212283c1499804dc0f39ca51ca10696e669ec232060680f4d0041ca9439109c8a6b33c7825ad9b84e014f0ce1110cb82a021a1580414a79c878351c8053c1c2c2683c2237390840b1127571f)))
(br 160
(k 9 15 0x45807548e6a1845e624e0340c0d011503405868080c509693a0bd5239a8488211138220d0301c04cc01c321a02239ab38ce01c4a2a020487f18e0a0d0c071c83efe0c98b39a8860bd0c15048e85a5806070bc0e011501c2f0398848620743a101c4a118060eaa128ce3a1287684c4ced401894b41699ce46731419a80189464c4cc30dd866090723c0e621141c16d998a1d08062504a2a01848c22f00c8a4a861696e20c49db211619316103d087f83250943e0309462038b1e4061a25a84dc54188c20f3a0342d35610d4fa07830b090625a038941287d14b233720f84b0f8361c2eccf20540401a1054008aa79687c07e1da40b22808681a18961893a220b4c4941d07351de7f250893a85071886b39086a18998166706616021a1a8252d114cc250748cd4c4643319a0e838c85a1b0b3583510d49645bbc348b7f0cc1d228252c411e88485214249a01450d0021a06896025efe163e8aa352f10c3405be8bc7d350d1450b0d9f0fa0d178590dfc6c50bc8b406a28860221d080da7191b070040380d0801152d00f0603d09987fed0254225a28128543693441b049150c04340c1342c0b190550d2c3d33042d2670d2505903894b4cc0d8c887826a2199c190589d1905a1e086861074785a0d00c0ec232038365e251a403010d43a13113)
(br 167
(k 9 14 0x5114c228fa8835290975e69050ae3ea2120113d09293300e1228815140082944bd0c1f0d44a4229828039e848025e52cefe1280a0096848cc05042096900968cd0c111a46917808388a710b0dd2c0b13d1412259b98a886e12d451414bfc588b05250341c1906a53824b31672308a4a188621f0111445330f831d14b255101ad20386c627a01da42f1b0bc443e022c52c1a14e8a863e4a421e88a02218d807d161c09073706c7a2f22a1d0828a8670500aa5814943e8667bb0942a17a185820918945e861083e52ce624e23c12454b10a7a09208288a009085e12417f0051e2f1381606a685e86d2035a44e2197f6886323604904864f9a48420829b859279e89e420a9543228664a14f69451fc66053707f81537218d8384293c6e27191b015191b1e47da14f064d21a421a415028cc28160702c8a329e993d2513)
(k 9 14 0x1422302742fa2f1f4052f0b054460abe8c85a05424260a0b44e841c0125a840940e3a20b8969b8154b046151d3896848233f8b5423a71330648b05808d4005042c32960cd089e884b350bc14031384e3a250f24f421040246a1092d2848e2580f42021090a327903806231781c8e038084828a85705908094f024047d0292d1504f2129420503190d40a0082a33420e263c82a031902a5a6201c5684cd84062412d351985a168ad0b88011509c7215a108cd4508b282d25090464231c8253115012d210bc1c8be1c22938bc467c251f1644687198bd043300e3611a5819e454140cc58dc051988e37011522c3505414a133451fc8717cf88a2a03320d85e168226861286e290a5fc430c9880846388a4072089969985a168522fc123074421301cae52fe6a334f4425888c4a6e290ae8b1ffbf8e223310500221cc44c3123194b67))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch85 : ClosedState 0 238 (0x200000000000000010000000040008004000000000000000000000000001, 0x40000100055d5558000000000000000000000000000) :=
(br 140
(br 76
(br 121
(k 9 15 0x362501c0a257115a494f22879833f01abe02408bc450d078b629a38d216b5d68868a22a48ea792180ae8d836470be8f3a8fd740dbab4a78ba6901070a67d178d8861a298bdbf408dba8361e0bde5c414490687e7d038d21ab619835141529c3c1a0206aa17887977d0de436b0083606d3c02aad20e3e80140e994d24298256c020e0041c74491a5f47d56924a46dfc0f299040e2094c99070d35a17b580475e443d6882536b16e046c14d400575e40900868d925c9e8a1a01543bb87078435b5d86828be8f16d6eea148343a06af89d0d746c59078153497d6c6f0bf7e87761a16dbc5f7501b850d078750d740c0300d7c0d391727213969f88253104a65a7910ca6811b06829291e1b94e1e279ede81b2dafb080af3b487e4a299041a0a037507190b41a2393dbc05411545f3f0f3061e74c1ed2fe20d6c8f8b050b1f407c5bf9160a278ff16922d8553ea78fa8215ad7902cbe3082d6c291e53c8a2e8cbac48d85a0d0360aa7e6832c3120282afa0d79032b)
(k 9 16 0x5a039f4f41ea687a4381c6c64143502a3f01c1d3a8896a382a0f9fa2b885a2380e322a01cf4bf1b095341b0f00ee26a7e0a032be8a2b057760a02c0e6a8604420828c9b82214c3a0a323601159680d450d80e1926808110d2b15893900a148340a9210c04b489004a4cd3414999580a038f8078ca381e9e0c81e87124f8342bbb052d2d40a01e8e4f1903c143ee27e7205ad2ea4527d120222434be1f41a7a6f2bcfa0d7505a05af06a1ad87d22436f416d78350eec5e828a5122fba838c98a0b18a0bb10f0156a2d01405241f02a24343d34bea682daf3e88a028c84434ac540c050720a861557d24028450512479451135710114701b881b5305393f03ac480aa80a0be160222028040d341101814ac54bc0d87c230e014fc94298461cbd7d0fc97341b0f87e2202d78debd7d16a29829f92ad8660f81406860a475055304a86067eba033124488c38bc710f9f819cf8e93e11897d1f40dc4a4bf861430a63692438922f111245e24a9b59f829a8050b2987c59111140611490147e5e2088a054907cc5750e8536b053f2504a8a1287e2c751122c8a1e5d445fc8f1d60c2df534150b4fa150571474019f854a41b168fa6615892b27))
(br 100
(k 6 8 0x13318b134ea479d4e44fae024e44d0c9398a1380ee48a2a1d5541e1913d104cb77f04d54110f0360b390bc4525274d43)
(br 88
(k 9 14 0x1c640c4e1380d0313968484e108649a06176320653154320e6e29848a81903139980c7b4d2aa058c52c3119d10360312dd81c03c19cd5f07312ec2f0c4c49066d26b271140d95b489b284e138486b2293a484d4514c07862a13c0f01dacb42b0dc3136f04503ba8d642be129381a815142c360701454bc17835546a0a42c8a25b4c080d078380e319d1041e078485af8980a2693896450340ed626ca248940aa2818068181d540735136f430e44e2e8c44c051c8fa4d2700eb89a98894351b2f06c55388b4c44a27160985e270540d342f124fa4e18899a83502978f226aa8a0280a720380e62278dce40c018dd74fa108dc949c0b40cc4a93a80f2d315d00a03a93a8387508372625a4a26322e8940e06207357114ce4bc01a4805352f129749c22caa625e109d4aaba1c8b4940cd488ede7507136b3f)
(k 9 14 0x7e0a8cc31129f8c835870fd740f8c92a1a282a25055bc7e048cc13ae894fc654c551bc4256035550c0e834dc2a1b81a250b3a998e27513d0a4521430542c8941a3a86de005744a7e320600203550e27e6a865e34b7412010960c2b1a82402de008ac4a7e0bd540bd04c4d401868d5bd0c3f0023f5d1b002ba219bc340c2e8d8ba5a21886de1a620fcb4962186928c8985e130412997899a883035bc4cac26a28de06078d44c2f0985e6ab686fe094bc1fe189806278042a721c804bc052e83cea002ba2e9fdaaf8be2d1943cc44d5402884fc5e02514d283009464527805bc05189f899a80ad188a016f5503601a307824915c4fcd4bc4c8d8024c8746dbc45054051c2f1484500cc875bcd406a28ca6f010f134300a7a2f8c2ca168a4bd18829f8180515328037102414fce4bd184c40503c8a1b158101b8603f0c5d1280dd46c4f0e98af8625a8d2151b05ad21531616520c1d0ade8ba255f095d416af836dd15313f131907))))
(br 144
(br 92
(br 106
(k 9 15 0x6808520a108340108c14050090a58a85a0a48cd40a72258128e9096837030348554699043466053d131140a096e4842102a4a1f453b0dc7a2121c46524f0200c2309809681280cb44ccc2307d141d213500c009b8061e3a198061a42198d4ec01874b47a27820988a031f04c0666babe0283a0d0100c11818ac023a1e8ae0096ee8280203819481e028048c030d07a06dc88ea72dc72521150e205571180a4a00cb43d01b888e0b018ba23d30b4824a437229270069e570026eb6108960d8fcd00e5fb0026e215b11c3d4f03a901c42010b15c4f2108f521e05b1e07a92b823929688ca6215ba701c2fdc0109cdc030f04b4e169547484539280cf68c4cfc0d0280281d4bb123211641a2da040a467a0388cb528d882d85039480846029140e12c148ec40696dc818a807012c414ec871491400cb61c9f084b576e416948148c9c4b198141d07854b40f10912aa0aa399aeb0b046822c95c545b0d3db112c032d0b4cc411986dc84208d6cf44b1693948981f07c46072907406265a20cbab61f5d829cb283f0d0341e1d2d00c168340c45011d148253f1ba01234b069081ea597e43d290b47e11a5ee828a8e2149688e20dc514d3213503f46570741e231654cb414e4209680641710d43520dc8e4841f2988a53390503e058705a9646524e20cd41f5d259d8820102c571d350f4ae0a3288201004869c279094c2c47108e80a239e8a747210fd0494651648e1e1d032d016025d11442033f0d136f)
(k 9 16 0xd3083c615b3f07c2a2e9985d711c4812090ad9f87e2ccfc5c46124e198de710de9e3a04625cd37a784e1761213f04a13c849c2e7e3085c510919b1c8a98860e887041a198662300a1ae8a67104a5a63068ba0d1299804742d068cc3701213f10c1d03c87041a308c601168cc3a21435d13ca67108c1a2d510a60b08a788a23431d09e5a0d1980d07a180909fc8818660dc050919818091bb2812336327d106e1bb18183d09175109409170429e3706e3a0eab849381390a780d3d078482add37033f8f0f4c601594c6478040a0b5c4522a7e06048010d948520e92852069e0ac023a127e2e0e0182a6e458484e661c89c2d13848cd8c00968962a40814960787208939b96803370899b1b086e029c803f8c24e58c4b12c245d46248107203635118c0e194146a05aa44b3563870908a0e01af8120181d85942eaa8a65d0563330c6668702f0e123785c0e83d1487176303433b036c13510c43c12d002866f0d1840680a1ae86e1d058462d114121a82118954cfc9f1c861086b7465765330d6de6a1e8141b23904022e96760b8669eb2e88ca0f4345d441d2781a250344b16069083d04cd1083c2300a412d258b530a75320834942d06819e9fc782704e68dc1e16c581e0951002960d288bc480a968058330aeb281a2e1553c4f0f16c9e550d49e8e11834269c0aa79e8034f1b8738e84d394e7b520069ee21ba9d7c03e49e362ac22f854091d0b3f0713))
(br 100
(k 8 12 0x124460519834390e44d7433908dc1b2b81d0c573c8030266760bc72861304c664b4f124062589c5806220182cae0988d742489a5b3878925d08c49099586812c5a48d22624c08921341023011522c0a8580a484cad2c5c24902a2085140266760bd440597a48112713ca25e86049240b08a8c29a90e2d1980191978e443049445a2e9e0142c174900c123085a181df0ab83b0b4b5119a2812330cc2c1b848cd844b2757c463302457e1076176148a5a882e5a86221e014240e846747916ab8afc21d8122e96a2332b63)
(br 88
(k 9 15 0x661303a7414914d692330342e4710492070b9589ae8050918c21148ba48de238b8a84717134b01a89dd835068b44dbc2e19b1f08471731a5e181e8b02492018becc071d1d8be2616066208f44d75a433098267a8a0e84c09aeb485b281245a4896262e0163a9e1d8cd158f440fab8273a0b05c650b9eb582e29b18ca068b89224abb1a2f0813651a4491a44d145c115245d8d2d4445b78351db48a28ac6070bc260b41a26d6279028a154768aca04d15bf86743798cd40ba782e63450f1bcc62708ac62e13474b05f0d1312cd68e0bc0613690bc268a1e2d866d618e1c2633453b5d4300f63170466a632f01d555f149385324aa8980a17178b3471a938462600d3c363888d5c531384c497111a5eec584e2f0987127098ba029784d551c17094bc630281892412a89878861d0ae4917b883a02877b48c9c20815c44cd514050345a028d908ba260e81427210b44d1c230f4a6ae14c8cae3a38d7d724210ecc3a5e17834a64908e426f0713356b3f1bca93288e1287c3dbd5c21218431604d541e3ba911c562b9d83b09878f43b0344d0f1c131d85b28135504c3c76deba07e042b0271f43c705b281e01a382dbd2c21028b15d130ba4e2f0ba5a2604c545d274b472cc3a0bc1f57b310938a606908deae4582d2c4cd400edc4b2115006532d2a898250b40c8c03150b4aa154b40c4ea44f12c544b130b0f3f67)
(br 96
(k 9 14 0xcc9c119f866015d06818bc006de01c12e868980057c4c35fc0507e5e168045c841c098680a0689aba0c2f1944d741d0284607178461a427ece00206135d05d21170b41d00ae898383915c4d7487138ca2696ce8e12c4c06b781842288858c29c04fc2e630317c8826042c62e2f09ae82114b18946302842025e088040cfc1c011fc94030faf842250084a012f046470b00205150040a4746067e004278e0148c420298f4e4b130b650021301cc8aac21948ec25a8969f1c1fa96f670f1030e11924fcfe08874b6230918c29c1258e27e91162054e8e83978b610e2317a088a0901382021ab6be0709d208070400704345efeb60783b7898119084f042309a58232908cbc1f278101e099b9177d7c7103a120ebc918412317939f899450134599155843c4711e643d0480a29118bc70dc8e11dc43e1f52dece6a04b7212a2b3972452f1741ce32e867c34e9aaf8ba2e9ca04670981c00b38fe260083ab9e4cc01116052d94394085e131fe0cd4009782a0f63a2800bfe3b3a5b780d925174c2f8102426821144c061e1240c45134704c5e09a3808b8120300b0e5e178ba5119a38e803512901c050301405112042201512f0f633b)
(br 84
(k 9 14 0x9330124e08819f8660a8242733c12e841089394c067e3a048022a139984e530ac0cfc84068d704015d14c82013f1314c5e299983557090ac4dfc1c4427e09270c66a0d87a981a004b41a009f878ac0c1504206533315c2421004a5241a88a8bfc8812130cc120ccf40941135b05d0980c1266be0492435136f007904a64a92249044d2c5c109981e92c68a0c65ea21140ca66601445352f0ccc60503490d437828d4c70e0ba486a02b19784889d8031c8496317210de6a3299866c676004565a1ab785c4c0bcac76923303c762d85cac0226ba0a40f15908182b1d0f44a1580908b82a878d53c5f034ac5f2eaaa28230f1a80899f8380f0111c25018042949108785a029197c52562a049240a1288c47b921149382922a488e2f99aa9b1034a53c840f15cac2d470713014265c90866053b0840e0a898ec491784d2d1c03818469217854b914ac48c05392590829490341c4c3c2105a0d7f850e41c6290944520e4845e0a460a41a420695c1c4cad94030288405068981a098bd3cae6a3b0b4ae2b9a84e963b476f67)
(k 8 12 0x26198c612531784cd46318d4c5e130f0cc1bcc622925e0cd8d4c1eb2906de41866837f25872a2c63192c5c2405249bc2e26760aa172b1318c2e05cac4c35172ca66633b8307a470f4ac5c088e8450895909788a6f1a88a56267e0e0ec1e222a8d4960f8460424098ed741c3707e2c71458887a0e63a2c350a4ac2b070ac7c3b52120148c250e8a8a6261e7e098093d01cdc2208b09d8221e2fccc96051380a721312c790d1e414bcad94094caa435259adba761a80a76074f4265b9a83e053ba98500237056a9243c0089c4a13a70e36e3b09cc826388e8151d1fa9476f67))))))
(br 100
(br 125
(k 9 16 0x20408804e42e1a0d87622088048a0b179701445178d86a0508cbc449740856022e9625842d600c2993d2c2dd4170f4549005171ca68290bc882c4e053b17402d345c3405c1a0f450d4465ced7c0f0ba2685a29d811009197800a6858245d2d0c81002ea1904455028e42cad742b023812053e652f08c05d47f02958580500ba8180a32918ac6a22961a84a1a8ac44061a00c365c2b868641c8595ae84f814bc8c2b450bc75451102c4f4508d943206970ece0e51e439d022860a3389a860201e1222010d59c17550573a088794ce57c078b82e0343014640148c242703c5d0c441950c5c04b900c5d11270243a030891b3a59681a55056cefe2709cfe2aa6c1105b3aba3c27029550cec0648a3703550adfc01b88877f0d01a06aa76be6621886751126c16433ab385e8225abf9a0dc8aea8f02217e35f7f9d00917450b4fe221c85c9b7f4d00a72172b05cf206bf9dab89fbd0245c3521c6e1b99de4120a4f85c37078189904a455cbe225a720b9e4ec645ba44026743003bd62805391d859fd14118745f360d4e50c440b01c302e129da280a3926c37912f0ed0c442f0d44456ce05cac055c373381b8e82837392500a33cd03bd19e113e0305e9a2e435d4860b6c4090d314125eae220bf0c86314a65eae1672088a6067602cac094d01e3b05cdba8560ac25a44d15978ed5c245342d0c5e5c129d85c04447220284424bc2284402122f8a028040899c4d01232f08a4a760936216c08b169974f264124945056122201170b4b51)
(br 139
(br 152
(k 9 13 0x4e2b8100cb4450ac2c04811380dc3be836520a21c6cac1195808480d96ad8012d5d11422fe02a09054509406221e014849e1089e8a82349146c2c8d89e8a029a8610c1e2c42cac5b1606c20b085baa286baf8454f1517858ac0524058781692279240dcb857a70243a08820f054511e27d32084bba32048840b02a285622ba8812b4f1b0c2438b0fa4e3085baa0b4842450d82122eb98422a79045e9216458c836212651534044c4b8186ec0a5c6cac2b0106c15270540a1b2b008485222c38160ac581602569203c9aae17da402160c8092495c580217b60a69c105142c3c0f0488a191b05e0a1656c2260ae042d97124120a09924134d13c8a0102444af14494b88a110504c0180a7a69ba9702804ac2d4404e65141b20888d3028d88a22a2c4d04018d87f2acca280a6a183ec27018040a48c1a7d4d0908a2e82c05d524016b816a227a2c3c5119130220145ae81180884b4aa275b0a5fc1e27a2cb73aa28fe0b014d4365)
(k 9 14 0x321e66c0109218014d2d0029a2b130d0b427158d8160206cac1b27008022a1382242012d0922c8a0580a481915c59d4750781a564381a567519611309c9213802925a2484e3601151d4320f0b41a9a273613854260796a6d0e5c432b86400958450c8789922568a55d1e120793439169e5d422878fe9aaf36005350c0d888492b0104e3f84142b275a68a028ac0991110fe9a3c95808220881602560cc7f0868018066d340887914165630c3336ea0980213450223209a68284d132124892029a47212049e44cad5c0382e6d0e5d4415c14ec2280206050b06c0a017f4d09a82689ac220a085d44c93c6c5941328534e9a025a2a8ac2b8b0770e8a568a5ac2aba8165602920081e2b2289a03ae0c88a1b2b2f81eea0c8aad22757610365622a681b1e505a44e2f00a55691780ba81e02959355c06a6824aaba88a9a02bf36005d41e208d2451b06c55a7014d43135d))
(br 83
(k 9 14 0x390ed243b139981e028c8984909ccc271789ba89aaf3600c640785ab80f0b8f0042480427aecd0b09c4448e38f271866461a4fb0b41b6e06eace09800898dba8278719802ce1c9243301073b0260a392787222670f0045e349ac02729a861981e3f80d34340bc573929050443b670dbf0ec191381006ce0290c44333b04402574d04c098286e3c899280519e681de8cf080a3a818322615d3411038c9c8068881ce406772ea2172324e08cb42403002032322baa48fe2502da69700e085d81896c4258108a1249050120b232280e88a8032045714b91d89e01019185a88754504a46012f0448b22a693a1820bf8148402178920297938274900815212040a926b8097918582d271125c0206119242211818782d908dccd750319670068a2885b411146d0da45d0182c0401028539a036702c9e8b102fe0501b38794e510347915031044e792519134b)
(k 9 16 0x14024900361196706e320f00c16052b02d344c7f0649ccc15b38564d13c508a6b00a48230d00b383600c0f320b3c868791940828044c2d19dfc4e660461ace138360d0b3c89e2ba9ca0f0c8138d958ce131d878220fc8cb08269aae178e44e0d898074920826271b7509201bf3a9d89e1282c068a3888882ce1e1284c02079140d350c00432ea43351fc0cba95ce414752189aae1a06c061106c22033f82c04347f350526a4d0c82f080a3b0320605153145c8271444161a83c07e414641ce65c17828941112d8822257181510e40967cf2766600e121b3ca89c69f39124071b3c8225afe6a4582c86044240276004cf86059e41102c04cf866aea458068a1c80c441280f0d9c3c250993a062282c05341457616222283545670225a72137f14426331159cd606561a2c9244a098b461bae684d15866640189aa8324d095b1d41e06c037e5609a6bf8fe1344da401a68ac4424878ad9c02161a40904218d82e7c2d848725a6711016764a16916261056d9dfcd40105876271101656132c2b632065e8b43b0b250dcea1a83c448b059d4adfccf041ca087649002065a09525c62300c1602ce0ce164605a68a7750c934044c340d01a132b7f09c26158640d542b13804eccd740092574349a869191324886020e005d427009d8130361da4d41e0a837613a898c8d80233805d40d0f034029a079321526434dccd7519030545a1d88c046a08c345a061f46446352711975f))))
(br 96
(br 152
(br 106
(k 7 12 0x318266f7f05ec60a109040a321e88a2308c3f37a2979a87e23b78052365270341bdc824bc752393b188805098b66e3208c261a118847613015f0461a11809f98e0287603460548b8e8e1b91c1e4f8e8cb780280575d48e1383a4632c6060480c3502a280622808063d1140434544e3e00c5447272e44e0c91832148789b285e11238292719630b)
(k 9 15 0x18c64318cad802246cc3ac6210b02c0b3f0465d129f83e2ab602c5c0b23092713c3e11975d40fa288c7411416c61f1d51c5dc4418045cb14182e2301a32105410d1a280163034a301212308eb371175d416cb81602422f22060e8847110d181d0b4d18c79004fd75d4bc9f0121a068be7cba3606904942d008340c993a8030187171303c23055149c07b7801291712e05008bc881805451184a05008b806251142e0a01152f06c061143aeaca1d514022e1158e360b15241108e8bd9412c18029a2eb626fe318dc92209283f80a40b185d780b0db1c38c61a2e1203514006b4a42762db80f870370e1a8ac61a68a110d1382a078550f620a11c540414b88910b04c3b18b819026f3184a2c8d8b82a17010946a05194c6058ba883c92b298ede028045c5514bc450c8411934c1e0ca0a2928571ba28584e351a4021abe0581a4a024641922928024504eb209191b816504a10475a56c1356cebbe698cb2e69c734cd25193ed332168a08e8af214bf824042d858b6ea5b8bab652322e26762382e5e2717c2e0b9458c0c252e8166f1f8180514818b84e2c37846c60601403108a9448cbcb10b57c5c0b16d94b108482be2e26d20ec4e1318c5e3f09a6ae82a21c741e16fadd4bc171f85e3f0148e2ade11e1d8c0c173489e382f5b0d71c4d2fe8239344c5cc7a30bd8e64a3370b458f))
(br 156
(k 9 15 0x68f40f0cb198a7f134321a360d804c631b88880a2107632c61689a1d8cb1b8858290f1ac347c29064021a02e5c54837f20c660d5f23c710fcd91e0785a3336467e0161a059f9fe440d3b00a3f4535c781e27914029a0f4f21fdf199b17099088c8584c8a42d363c278793adf05a68c24f93f7c666c332b434ed8c0c1140211810b82802113f0060b26c448d8c028e8638f4d8186900cc80252169a0fcc71e0d81b79250e38a091c5e44417366a0185c3505d8d141c869366a078e2253563110241286c2336f205c35fc04ecbc8f3f87622bf9282c8f0450d7f03494ed944d1341b1e12e8a1916236021a762e12834350281b010c86df8663506af80617719b130940d5f0441a0565006460642ce4fc089a85a9c85872230720d451185818cb18fe0508cfc9f6308c0d132f8ea377f1f8722f6325032c6064fb07925079ef111282d7cd4033f0190b39094ed8dc40d1282c0a66c641acd8782ce422a6cd5fc7d9c05c14670096802110d044fc650f85407d14144a2e0080a011b2f014012d0686c4e043c2f1c44c9d1781a26be1c829972f0044e6c1f179f9a82e0d92403360442501812f99871811acce358a40423366a408feca088045c35a284a351e889a66567024173d01ef05c499b970d3b07)
(br 121
(k 8 14 0x1362505d0b1740d545d1283dfccc7f35154761905e0783aa88a2a809d865bc079d82a320a83d566c871fcbcd46c17cd96c9b1b004920621c46164388c0ccc9f0e85e366af21a8029a1fc2e1e0ba09c8ce06c664a320b808a8925d0465d030bba85d1b0041c078081b7aa9680133b4dfc5d692667c0e0c99c944529c828b0d4aa8ad21aac482d60256c6460bf81c046c0483fb49f10b48850490b580f236716c4507b381c040c5d0d49afe251fc372287412b6065183c228068d342c008589407808791900df8333e070a1e9fc609a9342c4a2753432071600802f21a864246e6c04804ec9f0240206211916c0d80bf82c013b46d75345c1b06c4503851d455008d8fe5d853b01c4b905a46cd41d0d8943c1d0f28a364e81f2e0103196f0d)
(k 9 14 0xaac611cd4c6ce2a8fc1a9fb1978ba43848353f2f273dcde069558c0d0bcfe141503cba2f5513a9a2e8c86cd8183e67178634d030b8062f00c5e6e01b7aa86a1f1760c059ac39c83e1287c9c4107914122e032bb324f0f819f84a2aae8cc7f0bd0e726a0ba078339630943e12938820e4c63e0e0d98c245c672d8330fc385839835d033f1d05a0ccb81813a087ce42f0021ff005bc0d5574970bcd5fc00878022f3506c9e248d43e00e0d8d14036701e1f031780aa83bada827019982d0300c5e4a00c65be5c350d5e4171740cb44f85c064e2f635518c6a4f8324e418b47d74129740e9e7907d8c1f1516cb9c86a0c8443e4e228320f090e47a0e2e032112d3183e435a685d0785cb42730b18ca781822032f3f7104a3e1a854721c854190d25671780f85404b40a87d54cc1b8c807119680f0ed21551446070108dac340c0a82b6a4a114949c5e0083a320455b014d02c3a00c88ba0b6719870741a698941a6719370661f06ad81dac0cfc0d0e82e8e87d149c5ec6268453487803014d18c1f16a0c0206330e478bc010303c01550700f3a018cd185e2a83b1ba81a0356c2323839fb58b908aa3909cf21041e7236de09e1c5c7f12469419bd360e4b978d90ef26a039fc351283511279b3c998030b8d61c6701ae806172f20c663a0b90e72550f630bc061141c06020d492359146c1c3fb48d2ba34cb81c381e8e8c65f3600c13460e2293a0f86128d40de8c1c06159c630748a09006141c1761514076303330d3b))))
(br 92
(br 152
(k 9 13 0x23128e2278b9024a7e0a8fe3c118956d1e058ea0b90ad8b510928ba2527094b527318ba79fa981605ad9771e11d6c478f3f09423151f8ec5f318fe3cdc0c00c2731cb22f661d5b0b06c4e02818823f288bc780305a2891635309c06631e90eb63180a2a2058d442c5cec2403129747e0d89c5c21f0cc22e2e8ea4a7e16114a64a0b1d416be2e8160a0e9649406ca02e1c5210936dc138f4120bcd3a93e52b62e766194466e894594c32d974a22e0a45c81669d46e4a7f1e26194c64200b78de22b182801069944c09c0938462700476276f31cf84e2d89c4c451654dbc0909d4c5313a2b182858020288a021a008146f350a60a3e91cd58cec14c6ec66f7d271f03a42370baeabe0ec26161191426ea0b6422a1b82c4eed9403d1cb42309868152116d2216027e0345927b90ea2a27b730c7a0e85918472c9d45515bc45174fa4e0e8529e28808451d0523630367)
(br 94
(k 8 13 0x1f0dc7a3aa2b38e20d5147cec2502898ce0f9c8013319c1cec914dc126a76034944d7c3b07ce4350e4143b1f8300c76588980f00d887ce65c530255a0fa39d8e22702198ea6a0f8e2158f9a9c82d0fe185a008fbac1afcd8261d9b82b0b004ec0b135700a06018723e1f1eca478c347818021b036a62083d9ec4142980ec494e4769c80f1cba8726e4a267e006025a2ba3c791e87e0c3907d5c240b0243c413d13051ac012b848d6261a0481e261ecd8472440e6dd41139c269b3d06c2656af2e23a6c9eaf02c740123914360dc89363aea04ce412ae059d4472285a069ebe8f3f17)
(k 9 15 0x5c3887d5cbe73363b09b3f5f030577900cf66c4c0f4943eaece06c3d250f87505094fcc65f119b04a63044f4751b9b03c15c45866d1e122e01ec27e2f9842d0c6737a1fafefcd81705094fe3c0c371e83a0307a68f2ea3c80a25019e80a9b1e2605d5c13350444a0333066a603630f9d83f27d8c260a0ea5a7e319d87e6339250b40a479f91e3d3ab18187d9fbc088d88f4d15cbe22c61c86cac0fce58c0f8cd8cec109298c0f098f0e407c44e4d48a122473904825391f111b9b5305cc305c4a8e099b0140d1b0141a2e14cf21e21258f1318c0b4f27e63390727e638f051361c9f8783963212523c3e9cba8fb382689b87377a0359c2e33b18bf31decdba80d198c62513c5cfe44ce044cc1a619fcdaf85a0d0140ddf86b289b0526c345c0f1bb184a0f1ad34427f1e079a068fcb54297fcea0c24a173f530fc660600c17318484e0c0318d2212135f3b10aca5aa158c050f8fcc6ae2e446534296a8575635f670b)))
(k 9 13 0xbc2e2995e23092d02f16454905e0365007624702b78922d82d1c49051715041690b328ba02905a45c4c4909a2e2604d1429826922f1675c705c4e4905c54178b13c2e0189c5e3a8b98d24dd2689e2f268b89a285e88c6131247a4d1702e120b898174905c4d17342f1a44c119784d943b0a649232f630ac09099f5a448a8d9a75491a44d145c2d441242c3e4e1388ec62e3a8dd270928e0613a900c29270b84a2617162685375c733544248b80c49270849a751b8985a29f8a2318ca49148f21a3ab1d882a27470ac3ae3b78dec60a060062b318d71e1c050d04eeaba3e078d413470f80c15dc9724e3a902052b2309e2f79136504929da8924eea40814ac1390e5ea68ec6138ec151da2966279956c4ec32b167d605e8fae34c8407d76a1745e7deb27756f0b67))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000010000000040008004000000000000000000000000001, 0x40000100055d5548000000000000000000000000000) :=
(br 112
branch61
branch85)

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, false), (148, false), (172, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.Board238

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := OMA.Board238.result

end

section

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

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
def choices : Nat := 0xedebe7e3dcbab4adaaa69e99948f8a8886848281807f7e7c7b7a787674726f6e6c666261524a48453b37270b0907060503010008ece5dfddd3150de9e8e1e6c10cd1ea131f190fded9cb110402dbc9da211dcd17e423d7d52f0eace21bd2260ae0cf16641a122d1c332b961e14d0b7288e3125c5ccc3bdbb39322918d83d3510d4d6c72ac4cabf2024b5af5822412cc6c8bc714e91a5ce463fc2b156b9698cc0434cb8a25f9fbea04430503ca94b9c5eb3b63a382ea8349a9b3655858dabae8740b2479d5d4d655451b098975c93777590a3736763a74283536ba1a45a59493e57898b926879707d4f955b6d606a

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000001000010040008004040000000000000000000000001, 0x40000000055d5548010000000000000000000000000) :=
(br 160
(k 7 13 0x4c88c4fdb8552ed21d1ec2ab60dcab320327b58292e152d84eca3507fc1e033f0333227da5cd69f8309c3a0e9a664155b1651ed611878afcf208c5063593decdc932080615535394f2eca26156268934a8c1ff0dd7aec2a4f21)
(k 9 22 0x230d83fc8a371508cb6151ba1e945b11a5c1c070f0181a45446c5351eade1cbf4380c226e1198a1d0d46f0ed237324c8ae991506a15992ba9714060f092a503918f88e6f2202a9f1b1b87c0fd992382a23c52642b1388f162c6fa94379199459cc4f8b724463088c542def1ae4461a5c52380c940ff9a47a3d83f41527894a5290555c156bc501cb8048f83ff32c51b8d6b7155b054561e0a06f142b8ae43c5054380cac18c8a3e4107fc14430a83fe6b32054b6c20ff838b61e7e19d6e458598a7e56094ca11c90147f8b32da2671486031b47c1ff0d894c469e280c1b152d98a1b0e8acc4460e70a43018a8ac470e384362a2b01878d324958c646a56d2118aa63903ca639029683e41d38161f393142a0aae22c821d32e2a1c2a9e09fa0ea2ddc7c9e1b031175e232490c0615091348f83fec2ab118142a0f5b070c65527d147c571b2783fe0141923ac9558a3e4f07fd950f4a3142a0f5fc58070b28b156c05aacc6b74a0b60b4a0293ce4068b05ab8b6038714f9e5bc1a44ae8b2961c2a8a6e29d844f89d14810db18f904270ea5c3e1b55294829e7587fc4f2a83fe876507d463d01f28175b18556e47b4c2a0c894c615d11fd922074392a8763832dd14826f32261585415870dc2a3d18887141e0a86a83158847f0e0881cb81e3d0143b76da62827ca4c7a1219359b899169ac4ef7795283d4e0a032b35f061a43ea7611e9541ff43137f))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000010040008004040000000000000000000000001, 0x50000400055d5548010004100000000000000000000) :=
(br 160
(br 90
(k 7 13 0xb9228444a6f4f88f2287d2a8e9f12b98432dc8702311103a2c110784cdc5421888220f0cc64269109c436604534268a3e922483c26360653e15c54f086333b81f71205e296c1560b946e0b4d99)
(k 9 20 0x16ade0bfc05dbc36ae4b3a1bcee4a927f094b28b014423f1947e29c35b56807dad8515b5aa5cb24a4308f2e01f68e3f2511c54b2952fd8b83f149bc1422591d0307cae111548e9f11c7ca21b2727865611e9a5ac311b93c511893d2e8e2e358dc614a9ac6e0a0a8b93e440d87c4fe1b181c146a653f27c6a310892a074f478fe030ca7d123e438a056b43c6f0ba4c29c14d22a170787c6eae0f4742e930713c8e1f5b82b2e1851d7615588b82a57ec889e5b6ea44c40bdec182a470f82bde0742a53d98c6f6ac212791d8a7a23b45849432227086c9e0155c3fb2393f9c370daad1e5905493de09c8e4a914188c480e348610559d5d39223191c942502c1888ee09a6af1380b89476f56a8e190ae2a1d0387c6e160446c3e372786fab03c13901406110167c3301aa805568d6ac663606444663e017143332b38c233911cc7d3ca43f05781bda5c22369127e189e151f8b8de030798c91479ca0c7e3a22c543f8f2ce2bf8cb0c888111923a3c1c1923a780881c16e64f01a39fc5c1f69a011891b434f87e0530f14666929cee2b85cfcb96e6b1384f21adf04226280f94146603ecfc94628e87f69304f12e6a5c92b90fec543222758fc66029e89e1f0644a6e4f928e081f69a3b8fc161d0221d1f4326adcc806cb116066e1fcdcca0e8066e17184aaca160f8826e01b2e0cc80b990dc0e03a98865aa460d840bab0dc7e190dc56540d6c1e0febc4cd394d644a18864bff0dcd71e5907bfe280e1f229322a031ceab2bb4ad43a34ad4ae1dc501a644ffc14d13))
(br 156
(k 8 17 0x3717fc921666316bd825ce2ff8d87454051ac7e2d5737e526072b0dc5d3437088148b144bdcf45ab4540b038baab038de0cac17078dd163a9a1585db4ad43030925d1e50e2c1bab87c3a1e260ae17d608e18120b07f75a0b8ea68c20b0b4120a3f0bb682a3489cb31c89cd755538d84191425dc7c9e0a02af6b957fa0cdc4c6b3207e2a310cab8a4574c8a51e2fff19c615568a674054446e3fad23d2e19cf02a9a85350eddb6ce34329d8e3130aec860439f5f2e25da60f8f951dcd227591660c4c37078b55a3501847d83b84322d1b8073135bb6dc5)
(br 76
(k 9 20 0x15308b4d210c956a4e4f8a29fc3570049c98f0e7474c13081c5627c955c272b844591de34d3949a1fd86e6f45ab86e3a16128f33a27cbb687931904140a9e4820a362e85c7cfc1d55944821138c36ee5ca7d8ada33b943673209b52e01c75176a12a5ddcb53ba183e41c844b2cd1d3992e9f6eb35b44bdca7e4406d7473ae411b8e6224a4f8442eabc7411bd4b9284a68b917fc8236653f0dc4a054290d163041432517b0c9552686c443fb329395c2c9510d8ea1208122e8aa68fc94252b858123f17fd2eda2e060360f934b6b0c3e452783fb3513d941ff9be2775b99823fb4d046771586c2a0a33432e41d45da82c17fa7cdab5771de4a128aae49f4e10c9a0b5d55bc904408289a3e3f05b289a970c82c5d26a5c1625c9188881a48f7398cf57208af143945feab61185574e07417ae9a41718d816031046c9eaa01b149a3e0a1346b050c9942a06025dd826526b19be392698d3c4ae7a0c3e394511504dc371f88a271e9e46e650905412720d858b8622717412e3c9104ca920d8ba05b94f85db40b649a654348fec821f2780ce51b5107131341b9340d73bebf07d80e351561d051a8061308892110bbb83ad47c0304d160e253703f64907c2e6924a1b38090cc4a048c5d4d5b)
(br 104
(k 8 14 0x3e2d02c82e5a2f4c3a5645455a6f2ddc3a8b32d07153ccb0a98a399346c26a7c4f8a9e1f051664d5d34c2a9739059bab88b97079dd721dcd23bb9e985486b20e057055bc5ad48b7095c163e9acb04365c4b94141e8b774905d792093e2d6a05a8554229845fe3e45838b51b53ef6570e81d848a47372d6ac0c058383cb5629b8eb0a10b051b8bfc37ab031f14ee10507a485582c7c6e06c5250860e0f2d18a3e6280c166e0f575b)
(br 176
(k 8 18 0x31844b207ff0584864440e2891d65469a8b16d0c0f2191422ae46030508f75d34460e670295c8656022ae2b02a2b27eee80c0b02416049c9afdc6a6bf39664570814ac3c0fb4d00a56da044160715c29182a07d8ad0c6c019647a8b4f8b557436f1c28545b79dcac63230862ab50f8c7c26a0556c25c6a2a1f6f05d1ee98a8c43eb69a0311250440a0140a93f4159703ec4712de474d4f)
(br 96
(k 8 16 0xbd073989e6f1b95837bd17344540fb2ff86e0def45c2a2e4549f61b827643723caad842ca8bfe39470dc0a174580aaa2aae586392ff82e3f02a38a92a1351c2a6b0de573c26a38fcd706560dc544701c5c071bc88473c21831f98cb813b8d1d622ec905d3097fc528e6217fc55721e21f17475c83748828242e2ab63c8ae2b2bed1c0a6b5c82a8285d8407311597590841d42ad4de212546b649bd845a590b1f9589304adc9eb22ff8572e2eda1343e223f0dedb1bb142dfb90cbd4d590dee4556c8b29b2e0aad1503ec2c938c28e27ae9d2592893c143fc9b8ba531bab804b7ca8bfec503ec8226904ba22239b8220ff0ba22b3378de44bf617fda23f698bac7165b615a347045a61f91d171349e632b25)
(k 9 19 0x1d5e74c293c1b4943fb1709411038fc6c56b42cd6abda634dcc00a0717048d8a8dc3eb205c137e5ff4d4a9b43caf0881f68f05c3f1881d3b0ab5568aa7c09a3717af737914432788645a78b24635ee6138756a09cc20a0704424448288e2e9e08b5d361d5ab7a6827a366a043a03a3858aac8239bc561654970724de5348b1d118a575e7d3a5907ec8e5ff3242e0a4d42e1b1bd989caa0a85c59d1824a35985815a304b75349c150f9084173311113e3d13b84146e69088c1570887c84110a9a615dd03ed358c4fa84224d153986cb40acf85c0be79ac9c8227cdfac920857288a8723a22370ffa2e07da6809c9189ac0fb214f250568105cf85db7146d15bca168532eab8a88d966485c829e0a9cc278a9cd3416221fe40b08ab9b9292a344ac46398efbab4bfe0b82f96db8b1606e5ff458a9b4118424a2a0f6584a0ae0b2347d3374d08c0fc62af460945b1c1128c62ae59bd1505f2c12a2c559617faa83135864ae2ad337c518c0ec507851459d28b4d1707d78fad89d238b64fe2ab928089556e7425472ff8070bfe0a1737f28b6074701ccb3a4d5943)))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000010000110040008004000000000000000000000000001, 0x40000000055d5548040000000000000000000000000) :=
(br 176
(k 8 18 0xf503ed869ad102e9a2f5352e27d12f1220d707d83cc402123f0ad8a6b1e1c914189de483174f2d10f6d2448f13a45346d5e9746d26c88620ff1f0bf22747a0d226d875901fe0fc0c0d08805341e15b1368c482439b572150da1245310223e052b0bb08c207fac8d72c8ba0c560d2f47e792c83ec2a01431b11e1705c1a511a822351901c6c8f1985c1f6de9a108dfa061982e58a4422de9f4d36b381b5aa68286d3ccb81f6b1014f00aa70a85cbf217972a74d27023a21163c140fb0ad88610b9e41e411378f45de5983a3)
(br 146
(k 8 16 0x9c724f1b82f759456c172fe5998fc0a02804940465cbc9e050fc64499c8c51e5f51062b7333387a68022533814370c44e39332a8143c078040c3ab7a68dd447b192315a62084223f310f018643f018944f01834c219973ba8c3817e44a62b74ba689a0f4b9ec32b70b0949a35135cc84b11385cfc4bb781c1e0a47a141e59231b062591b0c80ff30864aa5f9700207165744f055103b521c1a806e6fc07e4bc512dc389a362e2eadc451caa817e69d6346b71b0504a1be909edca23121389461b09d4c8a3116e47ed88c574138b9ec4a7266860c4d127ec951e592fa686f0d83c9751a30506c1e69db15c560f26b9c0d13914caa2190b0baef21865bd0e4f2121c0ded92b5cfc370d97c423f93c5)
(br 226
(k 9 16 0x11422a7f9894da176456212a45464209111b44ac20109e190389117e879796c4504a9c6f0c889dc0c0201dbc5e5b044c2030e044c207f81e28a6356883121610bd262281888940286be0e816a10ff444310cf0c3aae07fba208e18761c6523c9fb5b03ec3a22c2a180ff5cd353c1146e62398f78a0d8e309168c0c13c78bf2c70c44f46338ae51b1dcc0ff5a28a0ffa8ff30b397a680f0f8c5c65048f5111f2a89e111b02ee61b07d87e0b03c0e3aa2689948a12bba18110253e93072da6a1c454380c2c65108cc112281a1c6543d12f1723a4d0ca62932e412b207db9843931954413a20220845419056d0e061fe82ab081a18063dc5672b0132ea30a20a4f1e9080b4e555c85f093da0c645f0b8ae0257cc2666250824a331489081d20a6b14652f81a7a286125d1a7cb112de9640707c79c60f6d137149c8c4f16405c6910d)
(br 90
(k 8 17 0x6c03ec1e126ec507107e897c240458b9c961f538480c17b74882e660e17c24c73688505875447c6e1b030382867ea4d4e035d55007e43cf29f8321998846459158052e1eaf85c333292cae6218a0c970dd882e095dd38014d4b86d56dc056f8e4aeb70256eab4614ea1b12c8080c2e2849a4b09329880a915385edd44431352c1e0d83c0f37328190a28914d4f9b4c70bb085a84b3cb2020781d1954012c424a61974576bd17e714945e9b51e074e799354e10495e6a70b81c1e06724e3788a2701194014f80f3c1a66019345d00c027720a28ee4ea2018d8287a03ec360687214f)
(k 9 19 0x55219b53e775689a2f5343cbc610dc3e2f0245e9a1e24445445311412c222a4c450c0c1f818b102a8f44dfb53ae50c0bc50100fb4d3680453d9c0e0f0d4960fb4d2f02286c5078dc3625418ca0fb3683751a3c4445092e8111b896f5840fb211f81804138393c020780c028a5d33310cc0498e166e2703fb398756c9a3e1e410944d1107a881f0ff5350e363285fe1b439bc0fb084ba222681f6160f9281ece860246cca45288860f8ddf8123fd03ec2f84974fc4530ad43fd5c8296e112dca211452096a11090b01f6652e80612930ff4cc040101f60f9112603008026573310906543208dc36065350908020749a1c060f1848a1216145350e32824ba1e07b399979589153e78e41204a2812db80fb75388425a2bac28305fe332793b1cef2e9848a2ca3c824f465181eb221478c236129844ebbbd28d066507d8cfbd2dc0fb5ee1ba84e1383a0ca30c2224a9113a88a3611b0301c5d47a8c0c8a479b44a4f3d03ec51af5846c7fa174369a09c25a2931feb1cc3159440ceb6a63a3c2730d184e139784f46b228d846d0f8c5c588480c04c8a9c8212818820e31592a8c7a7164152c410b8d68c3d4f0d)))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000010000010440008004000000000000000000000000001, 0x40001400055d5548040000000000000000000000000) :=
(br 88
(k 7 12 0x15814461704906279f436825d1c98eb11c8b40a0d9345dfc34128f9f40905278256527824fef60b8ba39389fcb434090688eecc9048833f4a82472f60d191d01a02174c9a4428f94df41a804fb322b004a63a16048ec1a465b870c2a3268942e3a094fc068199132127f2b20c19310d21)
(br 100
(k 6 12 0xc790fe76e301964b4343fcd85a09008d958f2320bd16361971cc812cc834bc25e324476027f9d2fc763171)
(k 9 20 0x5e9e434228f032331f9885cfafeb912a7f278dcfa1a5fd1f466020fa4a9291062ab2d1782404fe560691839312c4241a068c4b4b21c832fec7a33bc8a7f2c4fe9e2c4245ac2a32c4feb22a71db60fca3c827292588625a2e80a5d2d4982474b1188cf1704975521a18872c7328694e657b2d49a8892b24a0ed364a7f48812453f8340d04a6c947266069fc22c90c9081c8b494fe1a0af2588e58e2a464120d7d2c5e20d0b8580d4163928090d050358e413884a0a42360603139bd4964a452a453f85c58d48ec0cbf868222e3607e037f248ec342e1c824d2fa95a32c4f232ac42262195cb083fd8a457752710741afab20482f33a0974cf3930c2fd05fa1d25806f441f781f907fbc85a01e310562b2921a184145c171125022179fc14fa5a02994229650838041088876a90700819587d6902d3ab4d4bf89493084162207198040c2f7199194b118888ec024ae48060119050a9c94760a061a5d925421dc3a291a181202562410d2c48a43460199212454887b410ee448a5a7fdf0ba06410ef01a4d88942522c9094622e8696c085a13ef451218924a061a248edece4779947292251cc3a073e86ae45c9285efa48c796ad83ea085cba4a1e45dfc2084a7fe10d8691432989fcad225a1caa42fc92a441706d88043700a44c91896c44ac034737a927917e48c261c413a9fc07114ba6520c396cac3a17152925b12cc9f87221589461f87e6a377f0d07efe391240c395b990927246b9194d)))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010001010040008004000000000000000000000000001, 0x40001404055d5548040000000000000000000000000) :=
(br 182
(k 8 18 0x2684e7e1f89c12421c8fc6e5551cc862090cd543d1b8ec0b465d9bc0187c506e126d28c647fa1e8e522054f04f9559c40c6a438bc31599083d0916858423d711fe9ae058de8cd9df4d0d49b8a051f8d90e49268ec61a65bc14092a809461daae2805816a425223b1fea18684318a862245610c21227a30c4226e1892434049ea78b84e0905c3c273d1463b1f0ba650c275503f5d1998664672407934221702992176bbd9bec91146e3da321175660ec7fa0105c3ccf91ed193c6e0ff58a016b8c4114b678dd5a370e12599e20f1e8c68c9caa67a44a23d02f464e370d09c62090681e3fd2d2b0aad7488d4340f4349c9f227e44e0d33e68ca31e84e1ec51759)
(br 88
(k 8 16 0x58a8c5c6ff0c83227218d21fe90c7c0355007aa361a0ff4063b15968853ae1a64b20a0a6036ad184864844ea8cd3aa374c988f6f10124e5d0c8852b659d7568c72078bbe9321907456ba0d056175d06ea906048694363ae0d4c478d9824ac350286c34030789c765717a33f0c4ce0d86202070c52f54008da842b33a59f8b4139fa8c6413e4da3d23ef54323f0121702d4d182d0d92da59d2e1b760365c1e271aa6a072992da41b07a5c5c01078370e7e2183c5734a5c6c1497048dc9e422a90c4315486d2034b0097b6902614a615412f60a1d4143253271b7d151d4de73338ae6f0a916e6670e63b2733d18d8e41a8f5f403dda2c0a367e0f4d)
(br 100
(k 7 13 0x870664b27430186787218d9344325c092136c387ec07e53a863d0c86605392680e3880d0efa21269b4c4a3c99907a6d330db0e139b4764f0d1b1b40c5c07018788b2a9b4241e5681c968b0224b008481da50a8629cb2ed272ea4443092d2b)
(br 84
(k 9 17 0x18e4f139840d371a4760ffc2ae6aa0044e1a1542e09872b4c854f4592be58ed71d4760aaab5cb28fb4318f8613cd8bf23b0f02532a907b381e2702dda0489dda45490d46e11bb034ee3c0d50acc11068ab09154ca5dcea417e442551506b38f513879245f959a31546705987248e9a8440703090c25d590502afae95684e1e089566115279e8ec1643d2e2abb27e180f23f56e0e112786c745c933e87f6690e80e647681caa11090296942170881d2605c3c062caa8a8b447848ec5a83052b0d40a24818f4762480e6419ad0ddf0322728e66a51e2a54ef62a518c4922e4b91e4f0ca4aa434e407d49d4c2bb1242a9747832091eeb80f1d3d8064f46fa07865664780c5c0485cf542561a86842070b80c28a982cd4761c4903aed2621c54561e21a1c762b0109c2e09051b3f)
(k 9 18 0x2b4b1d0b87e2b0b87f21d178a91422856154b1d490849e0d0ccdc02111741a2d15ac23315550298bdf6140fd729b5243d2a19884921f41c7207d68fa17ea2d2c54211f8ec34640c844c52a0f1d82e15079252a0a834668c9e595103154090445c3c0618822ad3b0083c6c210d8cc7d0f019587b1387802a3033f0c4223506968d2308d2962d5082e66fa59975e2175082e66da069659232619a421310c8346c310b834f5243e8c95438cb9f4dc2e3d812279b3481fb5fa15f4530fec6aad0b04484d72986cad333f0f15870fc49258c8331b554a80154944230e491f805188a824a21906cff965c248d865f4549fb7d2a556d990340d0ff5c6c350682e0d778f0870fd1858bd3a8319c619990ed306078141a43814543a16ee0d61cea030168d3b32056b30bd1a74768a8acbc3c1681e1c76038d8d23f039c664d6b4b319c07860d8542c0a07b48765e023d83c5a150342a5bbd82a0713e48581e7b6499aa8b347938b403a3162a30919a0c4f948eba9d66a48f02496024ba2a2b18b5fb4311685c2aa70c8332e87834ea1a805870f3a5535c0dec554ea9e64d73fe566a7645680455320a89927059dd241e99cbcd216914030a1e360543cea2a42a18aac2a2f2b0f4c9d53f2960b81496548961d1587979991e173b7d431141a0155b52013eb880b01038d4a17d0620211d987bb)))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000011000010040008004000000000000000000000000001, 0x40011404055d5548040000000000000000000000000) :=
(br 182
(k 7 12 0x273d8e5a200caa4e1a01ed2970125c0c0d552fc88462f0124e972297c0c8423178129f1ec12be970306f9030ff4598b7152fca59010e4aa0087fa1650c0c9c341409168641a5f18874ad0ff4160d873b004ca0f0720200b0b5c8a0f873f)
(k 9 21 0x1e03870695a0101a19e6014b80c6c034153d33e52b4697392ed49533e33c541a83649520e59a8c1ea74f938a34307944e40ad483cd1391b7b33c460d138f6270741a7e44678dc314515649540d9153e35156482a9f2a43f23a0e5465922ac4561c778c6a592079652a9f9d27e3c9cb37b2540600964cec5018a86848274eac97c04d187fa552cd4c19520f4183645f42787a0daea3c21be86cc23a13ea2ea7c2a3930bd81afa9ede272b12ad195222ac455927d478599952a0f7b1564a3e74aa611ec617893e50678b245a6a1ce7d1938b24f2a83eada1b143fd12d42030dd193caa9d270caa7277797c7295150d0502422316d1621109489b48a0252e5f188a80c8254854090f209b867aa42463626d1b3deb80941ca9046346209393e0d0a8ad81518d8653c138a815069136b080f09638ef3d9bfde2cf271897e7484034ba3d5216974015081efa99154fce87a67975670e7897c625ac907a72cf048549e8c3443c070e9f610c41a45a1c3d010f414553e367e0888c0d0ff48ff3bed9e37f101647fab68c1155278dcbc65108dc3fd1fc384ef11697c5993828be7e5198809d842351f84e228122795cf116b5f4c12846b0e25829180977938950b1f8148765e1d496c057dc506c423f3e8167c1645765e66d00e1e7562be80150cb5d49e150d314fa3d10c1f2221829b48f8c0fcbc4488ac461dc507b4812da150241a153550291777d08c0d6488c2306c084f461dc50a828155d18424091b3f01bb))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000010000010040008004000010000000000000000000001, 0x50011404055d5548040000000000000000000000000) :=
(br 146
(k 8 14 0x9702cf67212a2158859b89f357d0914c1277308c5620b3f07ecf3e848099d3958c389c451cb648534b0c430e052cc772705be9343c3e994243dbbb6c9a1e255514c532dce9650210802859d34c3885590ac1a4eb782aa90a4b7d1740e110270537aaa1e76d50c2510c1e87b11544d670c8fc9e01c3caa3f05611547e4f154149f22783fc051f80cfa9613c3a0d051f43a250b231b)
(k 9 20 0x5f0bb0872079542e1101b244ae48f42e3fba3478c400dd80c1f624e1bc0a5b3ea19444e984861718ac49c0e18b68d8e846810d83643990ed769922be96e1c139149d433ccc83c06420ec8cda4e9366427d91732230315c9e277d0040123bb324626d13884e53b79191e35202a44af92a4b2a23129c0b4609bb0fa09a748906644f02c62a30480ba9e4762da8c4a750aa191dd49d4678d928249f6e3030d2a5020109c13c600a3e1fe86c9c1d639741657c9439589925a190e992580ca7208d8594e4d86c9f2811a944729a1a0449440868e404ea9931051250343ad899f141856090ac1418cc9a92aec430edbd06030d8f435f4b427254b4274b0b80747d0c82024a2e82c979987018f5090c4a6390ac24b4930b49603078494c724efa009c916976645602018783407171b03e20a56ee8d14038b8b42b5a93404650e4ca02270b9280c64848648a3900a071e13e385de584fc749f59a9a270182225484f6bf1e10c9407f8d8ae7b019dd7f442f93796d4b10c9ca1a9f50adeae7b97084ae4fb114c21f57daa1bcfabf1e11486755fd1e35d8cd7d72878e9161d09fd2974d07f50a42a2c821f9f46c0cac5d83cc1b52d9f49c031d00c1e1b57239f))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000010000010040008004000400000000000000000000001, 0x50011404055d5548040010000000000000000000000) :=
(br 154
(k 7 15 0xfd7e04862c22d13dd878ec053e09d3e2308c642f52970301656230269c2e16c060123068c92e7a924b8049224a74f50f32250fc4903dec2c3fd4125c020ff2df2b3a85c3a21030460607008781a5a3b1b)
(br 100
(k 6 11 0xa71ca441e07a54aa594e9390e034f16d8e1b268361049ee6c31781a7487333e05a990b97a5d6d0e0b81841031b25)
(br 163
(k 8 19 0x154d0248b13946a46e062886e068f871904f94781a7c8a822685129954548203fcc42e063600a2aa9973d4e95a2589542009a49a2a99874302a2d67af815220d35a53678ac3809005da451bacf0c3f7896619071d53814540a84a4c8c8331f505b4ecf41bd85ca71893878ecbd4b8ec4a8f012b353ac552026795c2cf603fd4fda451501fe62548d43ba8c4a87694e8cd0c6200a08167a1a2083542272cd62a3831749)
(k 9 18 0x31b8a8c44214613765d548ba06aa53938c81a755b80c0048b7a929f01a88642d29b3ca700c3423a1510c85a082c9391455228365d3401c8a27090f612191385c42c207f9889682059740dc71595c82539849d540c6c248689ff208012494c17ae29a080e73756f870aaa6f75b13f687273d2445a310c96eb10a8644548d69061c2b47a4523f3d06136200b3c5d8391f53d83f4891424f748858a68279bbc9149b1fde9c9c05ab40c0902e4c824e048c44e8a0b88c8b224215d235a4102477dd3bd89d543c30de9647bdeada44210f5f8649bfe9caa9127d5a4a0784f06add59d0aa964dd0884b625baa06140e85ef75b12de807b1489ec02229387a693a77428c21d258089a2d258048a2a998702b0e43bbd064a30883a9014cc8801a912a64c2aa2ec3d1574175024b010d09c8a4ec3924010bf4945493598346656055241e210cd5c4a2e990b430040500886010193de89e05acc124a451da1a3d22bc63d24ec3502a83069b8db534115232aa063d02a020b4b2212f6a81d3205fb506ba174041299879d430555994c54665c032a8f40b2ea19d8562d08a8621338ad9e408cc5e7b5d2842c04977dc212d8be6b4540245456164e0241643159f13f7a06025525e22d4f9ead108a80d0e0281fd159f5310e0fe8a8bc5700df84ff03230f95))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000410000010040008004000000000000000000000000001, 0x50011404055d5548040410000000000000000000000) :=
(br 192
(k 7 15 0x11ad81bfc6212bd5ca7ccf4f93ec37fd3ad867284156d542cc245ab65f008661b2210a5ab72a8671ae4920109c565f6d09c542aa444e5e54a48ba02660a8b855152483eb61797d5249435a8287952b50588600a4fb43992578d6c1e3fd)
(br 176
(k 8 15 0x1b4189b5841a2548a982e9f36889740ff2444a0d04544911282a9f08a6a19b4253d2449f6d0b9342a1fbe2790c3617412df0e3bc08d89141fe1241bd09c5a25298f4142d229bc8735328da323d27c320d36a0859222b188543c20834da062286a756f33a644107dea6806411e83d6e930b178102d0d035ec24489b49a061e67974f461268146a0f27024da322444e1e990136291068540f274d075dd4d0193ec4fd882e31185949c910d432f02d910a9760ff1e84904ba4a1688aba37534cc17c9042ea6ee84b7a6b0e189b435079b48ac2598346a0487906454d6c2767837f89f68a22895741146fd77eea68882e82f1b10244a0ffa3)
(k 9 20 0x859dfa9c54461d0ea27c80876f40d0438136b79d43fb235a97e534954884f054127c9143113682e01aee251545eb6170507c5e9f07268050c015105c05088051e9f4336ca93812c38055f55431509caa4f896a61135c250cf295450095b012be4d168285c771100a1b084a1708934028103fd055320bbe81551be4e823614612b15ea186c824895444268111296853cf0d430d977743fdb907ff531aeb65f0910c4a365d288a81a5c85c4a11437986f6f8c0c04968bb6884ae5342e9889c1209d55aeedc12dc6ccc0a009e4062299c454a9b436073e28c04094f952b95b799b40c9c005842382f5368c91812010125e9a0080c2701ef9996c671ea122303051d0328601056310ff4b402139b466e78c092fc1629d14ca7b0519938127b311b8a730939ec6c095c861a73d82aa8b60b025727b02554ce1c540548a6d4afa848b64543aed2a4e229764f4606ffb11384e362a2f312ec2af679170f)))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010000010040008004000000000000000000000000001, 0x4050015404055d5558050410000000000000000000000) :=
(br 80
(k 9 22 0x6486072dc0e960c80d2a072a9980e9e020096d1e075684b62192a93c39a48d9a812708d4360732a4b38dc031c83708812423f03198d45f013106aec479a9dc2a838422253198180602b7431e4224a9d9a4b601a6a88d2ad1d81a425b1f8041682089dc113b81804193f0dc346c0182cccbc7402d664a33010e465ab1894c9c6e018047955344e52a076721b01328dccc4232488020329938dc336e219dc0c90c9a313b3c80760b7bceec0457d942020b17aac9668985141ca68ec640050c9c0e360882c427a92129561605864846e198dc6c0c248c2d04855d68bf5c1f03934fc4d0380c2c040b2981cee049096c44116719403b05346602048114d19808f84311824044253328126616673d0420e01004032d10858fd04113707e0221198d958860d0760d03d614d184ee3c65a907088ca3d3ba7a4809110382207411b86e25088d818b86a0b844425fd00ab4012302c7e4a92abe320881ce6398e8d90c0690827392e9985f328892a430b0dccc2409170861d013985cff0c0e64ad0885f010894d5b9a17e4be32138249e4b934394ad180865091c9b818652fcea8412a66b50c4a2b517ad05e3e74d4188b865038b84b380e9d012844e9d1353a21250b88a184521a6ac5c2aa0485c270d30239091141633170700eb127b300e027e00f9a1197731b15)
(br 192
(k 8 16 0x1c5e75364111862a073717adda99e1705e9c11a4a7cea479786bb20b8443ff827445f92cee4ed844182c9c0200b38d4a32e88ab42a57aca09cbd52bd83053b5326f0a89f65689782fe97c18895a6ab64a33fd9e1713249351385c221185cec940254cd4ed1109d060a1d80b09c9ba2f5a822b300a7f44be9900e123f16876178f2fb0c881793e251113854bfb868f01eb408b3d84bd31cbfaad17c46024a0fd49dca8069ec04998041c3ffc79387b639185ce4ec6c1189c64560d0489401051981a05168cc2a01455323ff0555aa1b75b5543)
(br 176
(k 9 21 0x8406991197b3e0ba64460d108d4bc010230b050094c0c229f14c960114c72069f2f0bfd4423fc96062d07fe771da6417e427df031dd6c5d598b43e7eca2cc0dde2720ac60c1432a47442a771a277651c8f8885a1535024c3119cb55023f059663f5e8c4ec050c6882942930ba642a2267824225d0b834ecf4091fe47e3d87c8f1f894ba090a87f62ca138b60c09450505cbd198935b199a5dcbc1c053b48a9f128b60b26b28f8883a230aa643f168541511ada6744d47b26874ea691d8540483008fc720097854640085c5e154d0ffe3285cd1153308a4d6cf584611f834022cc04225981201599042a0a17088192801dd0882201419d812a729c82170308929396258b08ec4e8a0bf3ea7b018090500ccc8c620fe0c5ce46c7b3c8b46a538243a2d010ba0c5b009e90635417685580c1117435cb0904d1f108a867b0226ff1a9063e9c9c6147a9c30fa8030da18648c1a412fc84e41789d85ce4271a8642e478198d78f7534828a04894250e834bf227011ae22c92298411679878e0ec68c07de5cc0f4829ac173993b8410f8886466060886ac34799d460d4d459d812911d8085a0d13e4729f054f)
(br 200
(k 4 5 0x680a44d12a864f3155b)
(br 64
(k 8 18 0x4e0191fe12170a95c8343a170343051a8933d0d55a05430b4bfa0544e77f8eeca0b74552bd4fb260c142e908b57227115682d5b8299c672f41032c65c9423418441d655683a232e5940a171f056930b8881c17052f1ec1688814be3111dc9d8070247c0c22329702a6611499eb089a250755213f7aa965250c8193e41a8c10786653b90a4c4465199dd560a4f9941d0c433b945040cbe6445048b4274885b52e15885526a10645a660e138b7273b489921215110740d4312904d422827a32eac60c05819145e76863d4b82aa84f8441d34764f91fe18a553e0867e4d844f908a8eb4d8181239611d998c8323b412893e034537)
(k 9 17 0x10a3084f1bcfa28047e171c8342a138342e7519a4a02769a0b52623069782e230e8353c6e168452a10d588c4f8e85cef2b11979949e3709c02ad09dbc654f5103410b41a068120d3b3d55194391d80813ae1c91fe162390903153707e110300c76113925c2363460e52b320f62a04a0c839f5f95138be723f03254627628874273c9d91b0812139952e06d8adccc1c994223a0d1842a036f8e46e66094d551904572451840ff150b8421979068df3c81a25ad0e8e4bc14edc9c123f013b07e23391d89e4e1389402495e44ec239072f20ff0e4fcc4335b94c160a9e48a6e11550445c150241a9a418349c9e0a0324222010b8fc58938284ff47ab4029a82061cd6a5a9dc47cb3202bc43731199340e7c6c53498be4d050120a4216824cc2e28de40ec74f80a17568053e5e0561500f1b7ab465028b82e3e9ac21749f23f19e7b6f4f858270d0164e47060494cab25a68fc16022682c4116824c983058285ccace194161884908b5720113889289a0b0c8243a2cd06010542494822cc124aa32704a4e3f269c914142e0999f25229091e4e171107fead00838d962038ef2522938280a4b4d1629aca0e414cd545b8021756d4939e4a93109c62173911feb32ea0c1605acc12139180a0b1d010e592090b9959c01350ac5990804241748938892822390bfc050b98e4a831c9169c3907f8d81132acc74b332bd856329183208b3cad5a4e31b92448a02938465f7718ab5e5840509c020729a0277018cc644a1982edc8c1660293018cc164f6e560d553b43))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000001010040008004010000000000000000000000001, 0x140000404055d5548040010000000000000000000000) :=
(br 162
(k 7 13 0x2f3485614d28f4fa6909b6992612cae45b8850cc6f675834263d52b683b1c1e09852612110c522b1d90f4a1a3181c871dbea96dcdf4ca4cc631528c939160d14a0902869483c0c1303c068556a34321b8688a86162183c1209834865e09ea80e1cce2b53)
(k 9 22 0x1b244675a2f0df47d865651e0e416ae891640705c98c63bc14d2f3b82d25adc4e15fad9a3e0675f05a4532c87f606dccb271831a8e68f049652cbe1c4c8709a122dad429585c6d22e34b2051b51a42528ee143b22c167d1d9585c3b029d4fb1baa0b8780c98835b5068d038b6d2cb8871b2b0b8298b8dd507d781e050841edb733a0c83c0789a75ed221883dd9134282c5d2103414ed38e0d2dc40d0c9c4078ee74e2363d95f20f26436e2fa01fe7b8303ccd9a3b558d106c93093b1c1e0c83d0a1384e029607a1496f7737a028242e4899a134cc6998261984e34129619c0ac2a93b8f01aa73d99c7b52548260133bda46e4716383e3476a633cc2c72707a0fdf52b58149984c65da20c4f5213557b04c37f99c887a3378b25c60f09594301e76064df0ffcda26d5974e8ac1e0c8ae8c26884672413e65c1e2ec20f61d7219098530f4b8c23733a6a74664f915a0f3b0ec9b2e3ace84e3d0c83cce8cc46101acba75cc349e623c46609974e8376acb80cce4209ab584f32719a500f3b3d85c9c3584e553d0d079465a621542e626ba5c7114220391122261b54e613d82c64d763a8cf6056b970871e8c8b5b522059d0785ce46929a940f92ac0970a58af54450f1927a0d078287a051cbaa260f1582732161e8ac275289814130f2148b8986012c9aa0f06ae487278141ab96b024c4aca406b24b2013649f66fd84f903d64c22cd7bd88b22e204a4442330b8c674ad3b4379))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000010010040008004010000000000000000000000001, 0x140010404055d5548040010000000000000000000000) :=
(br 139
(k 6 12 0x4b894268f315b82f5baf84c3c8631a780603da87c571ff486ce63a6869e2432ac8e0f9d27894824e2758c064f1e9048f4e8cc2693471b)
(br 84
(k 6 14 0x24dcc612fd7864d65e304bce6b500ff2f93e4d615d825e3e60ad42cf44189e01bf2f5a8946c6322ad43d1cea2a9de8313478c43d0d8cd065f14b1adc351299)
(k 9 23 0x645a9f57ba8fa22c6cce05acf160a45be978843c3706b0c99c596c429f2f3a8ea0f7dd522d3a020af8f278b1091e09f02ab9c432fa2f8162ebcbc3c4c4fbb952fabf066b49102dacc8fa0d87b4b548284e38814df7b45d7be8ce3d8111454c18cec9780b4c65f4f8f896831b893307b1b2fc49087b1b198aa6bb50501c83028f49c832fa440bb25e0b44e3d8f47b592fb4b0c5bac4ffb12c7a05692710b0ea624592f88419712f7d0af13f466d2fa3d88405712f5b9904eb23d8c954310ca5af6185ec63b3b62623c625faf0c2ed64938842d4997dec620b46cab53127609a75123b02676ad05a66a4050c4c83c86422904452627b0195e20c77025301908a4811980c099994c064f00b0bd8cca85a2fe9ce19e24b65a16864c6138997f50c630142644a74b4c68732244279a05010e2638b030c6545f47a5c2a9f436f6833184e6359008053ebd88b16bd8d8312d17d8f65c4275ea3ced0c05168717b5187b3b3e93ea9d4c73a95af0d0045a270d84e2d4e96d0c957890d6a5206e747a0c836542768a550e0c0d27489d9434a8289d1ecc56e860303332ad73212d44e96a566406639043644398ca915a97f42d5a86d3eaf052f108784ee4371d81b890596cbc262104e9f2d4f6645213e371613a7cbf56741b1986f97d2a47b2d3b0e76473d184e55209685fd0fe4fac61a1312c369f0c4aa6620908b2fa16c633f3a139943264263b0122c0c94952f95f2410c56e4e1347)))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000010040008004010000000000000000000000001, 0x140110404055d5548040010000000000000000000000) :=
(br 139
(k 8 17 0x1e6120d3d862833d85e11091e8340ff9d10e0880db61e12415f0265c27592c75e1101817999d54afa863d254af903cca12be18cbd4826c731e74be31002666d049849e1126994f4824a4e80b664f51881549082c665300801874307a94241af203e576dd6a14b651a545fd024cbc65ebe08bc85e2056a5f0a87430209741a07fd7a3cc43166f1b6d7c95790cabd27a6a1494f4612e8872f3300a056a0cac75f1297831429793ed4f674048bfa4f00adcbc009b57d350a01f311ca0ebc029a5bb3e19061a058044e5d1c0d139040d2089db40e68cba35790380a4ec7184ba36af44e4ff1ad398e8f2283fc828e0f1b)
(br 83
(k 9 20 0x373ec5a1c7d43ca93437ca541f95aae59a856d87d272b82e2c0c130cc0aab4b40ad456aaa04041e87430c16692c0c7c9e97388b5a542aac224f114625d59a5845009da1c425b81268b6061248b3c59b287c9607caac3fa630d006c2638fa1fd2719c0a162593d15aca4a55689aad008b4a6a74ee0203cd2183d0a3e244da33310055a120b0790e1c4d569b8ad4d1080c1a9e8e294ec42455696c030b3e8768952aad0eb543096fa114b2b95b5a82c0d0e1e07a6cd840beb88663e8cfbccf12cd5acc8afa5078a48109a71030f21be810889951c760d0790e1c672680c967d194853c8166ad66402938060d21be8420309c0a2109caa783cb50182c430e03e1d366d044ff0ab48a01164e20d0869dac3b1b8dfe110183b41a2894ba4db5a75ccc4029f52c6619c98443343d68010ffc664a9aaa03e43b4d3e88a421d914020a820f15a37f9d9a2e266cc8771099a149a7d0309dcd1d8a4828fb0122c3db4156816b4d729870ed285018715a89884060299bb800a6b4a147cab1989b4a21ad471b)
(br 84
(k 8 15 0x1a640ff3080208aca04723b3112e5f3a8ead2260fc9ae0d871d9e876f701b0e9901cd81a368206b7b6106cb80c760fc8c852845d65c063955a7a295f1d84f0d86a5c695c87a5552cb898ec947fe2797a4b1f104f46d192c50625208d94eb120d7c00af81fe1e8cc6c3386296303637d8fb84960dbad5c0f87f201559046e9405f23693e17306d563c9147b06bd48802a52298c09319ae735706695260fd972ac8a093dbbd23c603f42cf7985d663b971af9c627f9cc31ec9cc1fa00a949e364a5e2947d0e05a4c0b0f9146c63192fb5134717203aac475ca2ac8962d792f0f)
(br 78
(k 8 18 0x12a931724eb12797d2e10f54940f7938d1c2b8790536430da5c477945d90d50796afa3d2a4f095e6f2761292e3ff15d968e55ea8832a8b1e6d57923c3808196690624f30ce58ee014a9b4ecb74a1e4269d028253b0ee1d1239432f04c3643a52d80c4b2c84a4f4a89814955b2380406067840221cb73a0307e45b4709ae4021fda50919b1302ae5049c25674870e17a386c89658980d8c3406d4be697218879a269d4496e642a8a52a472d80415330a03e529b238be94a6411e81c862196849bad1cbd16228790c4c2f9922c23a94bc348699078d8060f370b)
(br 76
(k 9 21 0x3e4f1990807059f5cc2621e6cfaf71f48a631b8bd0ee6672a3e8bc084c4ea55af00812318f44c9f1ea3d5a420b817104a5fceb0cb3122e81356961aadc17030e5b9145a0d10872498248ab72f1089842010b24e256315efa35458104a2f56ce96426662dcbe1f891783442050584c250bc6316c3ce84ccc27229f4260b02c224509813dd94321c2652a8c862b41c427d52cd92e2f43b9ca9e44787b13af09c16b2869736a582693109f4b63ec48350f5f4caad3a82c42e2870260931aceca1c08c895369f4841a06a0464618f81d5aa511486ad0cbe84b191955a7a430f9a25db4439f5cd16571b66e540c3c90a94fa1305e0b10a3dc5127d1f7650d9a0d6008ea5b27e4be87af59479e5c50d2c6d2d9e40d042599e1d6238b0ce60a1c30f9a71219cc8409fa1fd61a1be8820022d1306b8baa2c3a84c1621717303d2ab0e0c16ad12c226703415651ee2871864500904a50d01a12253398b8a1f650da4ab015beee07ea2c36a2ddce63ff0300ae29d4388431915c50fbe22c5822051c50f56438383931b8a0ab764bc6c6d1b72a06712d8167d8112c06712dcd8e23a8959b027a4a80d9a129ea080510a941082c0d4b9af27d1b85)
(br 125
(k 8 17 0x148f4f2253e9a45e16570f59c21b59b42ad0cbc524a03ab4ca6221a94e52c79338131f208eb0e869b53104f2062b4ae1d91ca50e26dd466940204b1caa11c25641c1f02f07c928ed5c331d82f1c6243d583e131795c62ab27d285912a18f46257dbe93a59639b41d2c688172a592791c1f0cc8f0e4f253e948187a070b432070b03d2cacdcee35e961f42c62914101a9938ab4b1565bb066e1c6a5325999f42be406661309c074a4b573395a5280e0c41b3216306b0b7103876da2aa085e03355b56221deccd8c3d8980c3ad54f6594e8583b04a1be8af3d1dc18820ae2146f6069d1047a9d2f219294ab16d2706a4233055092f20dd4da258ce94a5050193a3809bc91c9cc6214f1b)
(k 9 20 0x3914ca250153e2d2281cb907edbe45185c40147224ec4a3e3659a3d3e1156428f3c9c724515eab2722a7f8c02e2b90bf5e8e251f4b0ae05108946c5c886ad3e5b9d5152e6cb72a86c420029ff7b938e21b12b187603d59683d2d108b20e01451f1149622968066e040d82c6b4f82f2d5d122c842ae16914760ca5919af22b8a7c4a96860581ceb2a13f7c430d908eff721abc0be8320b0795d36239752a0591cf44b0dbd971799cc1c3c0716cd8049ac4ea61e214aa5c4a472fe97832027d01f2ab1e4766dd50784b3193c5a4b80eab88038b5c25773af6912cf6db471b870e2ea3b038d638c9dc5720912a186b22a7c8617d5cd813815e56e439b8110c0a4f1b4109e1f1b5b8ca866219ca843bc5e46d968e0efd68e952187919a5f54d2959b136474b09fe2f0b4a90f04375e8ec44ba9952d2a3e3889cb7e13542c424f1bc08cd285a39689dc1848a8e30966bc4a39cca450398d2c5903c0c497ec89f409784540866bc4a86957d0587981e2171d908f0f23b8b9a56be1c00a573282c669687b2734ad2ad88703a4d2c31a593c5a571b354362d2507a36190d154b8d7ae43c2fae44a963b48ae2b912c09dd0c0d894b4272fa293de4bc1c50c6b414b1c45e16870c8095e6d03c84d7b89b52c0d93c6e01d9810045e16ea1a4da7d812989e433b958b)))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000010440008004000010000000000000000000001, 0x140000000055d5548050000010000000000000000000) :=
(br 86
(k 6 11 0x123f218161a1f8148e56128ecd2e7531fc0a0b16a240287c9e524701434ad2c3e91d36112b26c5c72050e40a16061f40a52471f4c61a238345c420b81)
(br 150
(k 5 11 0x3c9c51a0211bd8c49a0b4e4aab10b96506109745a621a20c4b46390296dac7d19)
(br 84
(k 7 13 0x358e40383ef2de0684f039883626bc175681cb95e0306b2c11168e61d3e87f206ba0140c2f48c04060d971dbd8633d91cac23cb91835549447074730ea38b86f2d819a55ae92b2c43446b22bc32a9974780c8f548686f731d006e6012be3d1c0d008ab1f86c3f93ec4836bd5223758d074f2a900a69af3ec68039549e1b2e7d8b7f)
(k 9 23 0x395e4767d12c761093c2584a1c5a3b012b2c436bc068eab67daf0313d2608df481459567d230b8fc150e0d034d28702f3a717d39039853e9185c1a160b5f41a354ac76a1069f81a163e0216cfa52029455a5b3e9c516630d0b86f3ead81a1656024a4ee17069080a02d48e40d1093ec2e7d01a0ae23a064a4e8710919efa63761faa43f58828123f1f2501c1d1cbe812170e19071d1009267d16c09594c830b8ea26bc3ea0c5a56230b81ca8320d3582e0d750f66b251585a6217094fa75318681ac8a2230185c7d0296c4a2301948e25487ec690fa322d008946c014baf1f4e225031d00d5e311d802af41b18680101a7a3c4601a3c9ec22a9694e1ad6039024b89089a417068190c691a65ba996023b82cd106a340c00a8ba50263279be40101814563e1e824e494530eba4075149964697500a21290e80fdaac7d440d6d1c0618f09189585ebc6b1423f23d1823d16b0e40a1a022ec1a3b010181a6f9a92500c149a5cc062300c5b2c214f8d05127d83c0d64bfa38965520349f6b67d025c93d91ebca30e4c92569791daf41d1dd48e2a1952a48ebd12c680a18fa052d8122523094d23b189f47e5609624a60315856893ab7908b6013a8fa251f56d8c3471081691d87e25d5ca861f6bc0295388312ca344afa3b38a3c0e05032d84f3ed789624461a6bd76016f1d41fa5894b712e5431de30a40a2106aaf31d1985067d0ec064200e2c71438d1d0f67e5617096210386caa622d02868390d0349e3ed7c681a8b0500b46d52b6b7f))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000010440008004000001000000000000000000001, 0x140000000055d5548050010010000000000000000000) :=
(br 86
(k 8 16 0x3e83fe024f0a3c26f0fc48ed2469b441f2181e25248939924ec8c293988d0ae91ecba7d0280a92073b2b1247607fc34346c41a232c47312253ca4848b81a237480d114d69219733ebaac81197095626b0943e072349068c6250c8356428d244a123b068bad802b58e5246f0886e7d2f2b00fd71848b818b273568833da48ec5a0a37008d6359f40276932b116490d1701bf8ba6307c523a87d448c091ca0d2243068b92201c5ebcc4379307c0e00c48886e2886c14510586c86231f0395a38e10f9a8dcfa0f8b4bf61f47c0e03b98083fc8a40fcd94512023365b99183e3e8042300b9cd8bfb13f41a362e01b366623149f56c0d119781ddcb44821a89ad87)
(br 80
(k 9 18 0x36811f91e3c2933b84493f8cc5153149a8dce404864862d3ea4ae4760d5247e590b47e1e5e0e1f41ff070faa7398093ce4a707fc07b11fb18725a2485d03fd24c637d7239281f903816e133944ea1fb1b98735a1d9b8f20e524fd2e02fe28cc64a3b03a086802508042c02c2476931e0161205b85cc76928f1b9f4e41d8b48a3184a4838723a858de010747230fc963b3acce351db99a41a805cdfc03fc063b253f96896c621baeb404a2c5a4a0f238ec6914536e63300536764349231f0e63b3ea48343e84524756c1f84404010b1aeb40b07ab4671e1aed6b12c879f4c6375b063494b96422621ff263b12aa4424194247e9297470708e2d5d1ccd27e108fc62078a4bb2237d70886e1d88a28222300858f86b03ac524b29112a09587d391f8448e7f0fa0e393c84a3f868ca7e19cbe698863251f9e62c284347e725b648c647118fc7d4447146632da4d88591f649280fb151c1822c918bc9deb1390917)
(br 150
(k 8 15 0x1f85c015ac3223791ac3316d321879061718cea1107ac48a118c8f84b83588287e0e80d3f31c483d62453107491169e6f3e84494045ccfa4a7f3a8fcb47b07bd324918f6550cef98cb4250f98c34910b994fc7b3903a8907885cc1187f12e7721f8365c1e340d318447b0c8dc0e1ba241b5e06abf66e42f11736510e94216e6850bca3267d4900e2b0b9f834d72e35878d60d595b)
(br 156
(k 7 14 0xc8f6923b1467e0548dc8af9508fa7e3487d78931e3d8151ed613c9fe35d7a3c84319a8dcd6050dc923f3900e623955016c4010052455a9579660c34391258f066b488ec3b319f834c65228f7b0731d1e7263b187a353e9fc686e03418fc761a3a17f63f0c4aa1e0d1f40cbc2c4ba8fa36b1541a5bae110b64cac6328c02370d17)
(br 178
(k 7 15 0x3503aa44a588945141a04965b030787d1aa4ec44bea3a24a8c5fcd894946f6488c224d54948c92478319263d8ee63a259198e4f07310260c5529d722503fcc4928318644ad1c589f4ce4a471053cb12c47cb60720b195434831e8550f1b9f40a0601592ce7d4f1f5061ad63d81aaa6b1552e6b3119)
(br 94
(k 8 15 0x728d2a8f6c25b096f65d50d78cb0e87e402b672c0d558da90341d378193c35c6836bd5231c1802292798986338ff25e23cb0c2d66496c0f90cd880ab12d864192dd4c68063b168321706c69e283091f0a76fd31fb1ce5ec193185d7a3f2bc347b6131c326139049145085f63a8584866c41d2451148d2891ecb64b51278b6c61a13fe066ba4c3107492b186ea2523970ba14835540cb65f9)
(br 160
(k 8 15 0x6b0685c6ba32781a17089886400d457a069792873675685c1a9e5c834df2c3598c5a3b890b893620c7464f308ba446e631e064863e1b0323e370106b01255192ca70d968dc340d308045c1b588653dec028a46e6318ccf2c63088de3c1900a356f257b01596370de6d5a9303192050fe3c767b5fc8b46c050e63902b3d5a4c6a9e3a0c829238dc2c6b9623de86b2397c786530968646e8f7b0657b2d10892323e2ae3d3c8c351ac414f168946c5c96881433505a4c8c5b6488e4f0524c0c741aaa032490f479bc7446064c63a23931ec7c934ba3c1aaa238142e3f29c82620c85d842d06aa8d82e230688e7b18834421924e2d5a3a0c8b48e369e04464c60d3707)
(k 9 19 0xa392a9940500eb8f602804031a8075c94831881c6c1977a7a498c28b9cbc2501038729e248958ec405318e4aa016b11f88415dac727928e40e1b49410424b03b08a50601d86f51e48922092880bc84f2d83e352da4d8d1c2f009e4ed124a1adec4217af4024a378bdbe23895be0086e086f93d97484168945f21151458f88e3d128ec529e92460c601492509bcb2541ac4241b28a7a4c1b2490c4a9300434c44981f478898d44928e0cb1e622509210238f86d849e920e65a3cba0e5841c47453f002bd2781a61032529cc672128e60c279298ec41468361b11c9a6011b27a48484af2f62e1920f7349128bd49078dce403e3c25063b0756892b60c605228b4d61e75492d8497317928ecaa19f840e03945bd3c8c650bc360e4dece9e92470e58c6e2796c1c34373cb24720f2381c0dab59dc25d2d81c340c8b1278422024094925030a29b1a82dcd5a360700ca22f458075d288d5bd5a3b4f171d0018f8bec49e122d35806cb3c9ad1d220fd22b14702c940fa7804dd7400a3a445b6b0583c091ac2c09068183e374fd77b00900d893fe111f93d252237070447a638d8c2f2008445a372398c95542a9b8920f260285b4782845240e0f412b))))))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000010440008004000000000000000000000000001, 0x140000000055d5548050011110000000000000000000) :=
(br 86
(k 8 14 0x40119bec48362558df5c43c9ddfcfa7631ad8ca83068b4b106894245d22994b1090680a5b6b490362f5591fa073fe81f0103bd80302765601aa21f3bcbb025b19c49fc762e0ec7c521486c146635094041f0b2305235039a4360a3da042c5133470665b05a38fa672a43f679072fa3b23a4906fe631b86b243316c3e1b4d8a5f48e37088ce11238343e370b2b0377b0dd1ca1199480a0b2d909283ff828163e7678ac45a29952303)
(br 70
(k 8 21 0x7fda2c0be9dd855975f40e372c83c09113fd49c51e079c5e43b14884cc0881c360f3ed4c68070b199be51468161b257d0cd56c67f0d02ca2653e81e12a8c841a122e234940e0f13ec254786c1e9701d02253288436330444a160f511705c351c0c3f91c5a5e2aba9f4ca030ab5b8f908cc362a44a7f213e8061b0a3a084b606795d9d41a8d1d8fc19c6a4a3e8f1c9d51c09239841cfe2e861c52d2a01a5a7d3191c0e5e86732b)
(br 96
(br 83
(k 7 16 0x1bc9b252245248c41d2d06849218941a122e58a8d062dc74b4520d04ab6c94b01e36291f7d0f22d83c0f5627916441a558d849082d508f944ab5088a92435b1ec520d12d6eb716661244a55974aafa3722ad805ac10a4d4251198f83c02174423e4b074719e0a68d4392170684871b78dd6dac0d070ecfa332d013e20d034661748c78a24307470b)
(k 9 19 0x8aab0cc7dab1d10c5cd947068af3e8142e471d125561a23a5c760ea780a7d294991827adc23563a048b8359c078e8bc2f17438104a5a090bb3c1be56e5e8b2799852417d03c22293ead803494ab1f4d9ac1e0a4653034811c9185df47d3091c0d5b075d14c3d8e40e8e2e0f9993e4c471d874ab1f0cd3cfa8aa2218141da48948c2e4ba4d1cc7290ec5a633f8687617f9748e25034532e8e83c82fb0200ade02ef978a48e01504741ffc14347b90c8e2923068480a0f208b83f0aa2360eb34230756d1c171da8c6523090ce12fa025958eb72501c6e03b2868c90bed263a5d03cfa46670380b8ea386444668e8bd3c673e81c340903c0e62c70964c1a1b6312ed1492ea54f204d1a2c089105079f47d292d882220c85d8e075d1f4c28a11c3ab6239307cfa0f1b5121145260146cfa520b65e4a04864ca3e070ffa811b11b168511be802118f8bc367d255de33048ee2cb445814ec86011ae5dfc341c849fc5c5184a5117094685b04a0494ce7d039fc340928a4c1b3e9fc35ac845b218947b048945c2f0d470b0e2495b10a1437c3a3e631bad868b62dac9e48c68904a214414161a31214868c2d198871c279196c6ed64a1dc2fb0bfc4f81118342d07edc4a0d11c28e84620474b70a420121f90388c1a3aa2fa094460d5b06c1442330ef5e0b7d8d08c920f0391286ae914360a09634927f0c4b6250d3339cfe010b8b4b))
(br 92
(br 156
(k 7 13 0x852c163a1f9585c1d0b844330702bb80fd19f814042d064aa6601508f20291e1102b08f9541a961f8643116839e46cec45bd87e21748760f07235eee40798bc95e7902b8ec8af248ed2d52334a83231908491b8b4a8711b0b52c763416a4964e23b2b0bbe8052281d8d0c80a1ace96068142c3c944144f92b6b)
(br 168
(k 7 16 0x212584b20ff92a910483fe310cbd8a4a30c83fe424723004b63b0d146955887636592a849125b2d068212f00a395829329698c050ff8a124c456cbc6a6380ff868ac460fd1a45e8e024a01b124a01ff4ab1864c4120dbb2c48a9218496816322acbe85a633e83fe01699ec7d148ca1916a3cc41a7baf8d)
(br 60
(k 7 15 0x2fc4a3e3505a632b008761dc19852ca100a88286307a49080d02808581f3b3cba88abb4a8040f8ac6d024b18c952476fa0681e008b8341454a48942c035dd25f52a720548483fe617db11d8170682f5cc2729203b121ec3362920d7d59070b25a631d81c1ff0fab11cbb85a073e9be447ba0f03e0529959f40e498ec1a96158340ea20698c2111812f5b021112547)
(k 9 20 0x48941fd93ec4b0ff9a42d2e91446235f47f6115b00b641f7dd2422d901e35109140e66068440f9a10088d078d85f6a17d1f00efa1a9148d63509f8c6a1218103c010d984fc422da6cc6073312854dfc683c31929641e45bb6cbe8497d1f686ad2c17d82fb0d3640d10be96c1c2d03a58669511ff1a3e8bed8c2d31e084544bc23128740ed90943a2301d1aa12f0080e8da4a84b2fa3e075241e284bc3a7e149085e1d330b417f8340ff8ea483df52c118c60722dd8cea108c683c8e5ea2ee11ab17d4940846bea5a04743f911b648eea6f8843eb1863518d079984a0f3da58a10fa54ba4b7d1154243039a1695422044bc9416f223e072d2d802070047e5b35814ca2daf610880205089142e8caf6a32f612aca83502adc3f01089792dc822a301a5a118d8f045e4014343a4b0759a02112500ac92db44968c4096c0e5e015ac0e45af7d00a56171185a117903a3d8409118d40a1739493b16c02549ac1a472d9788c16c340a92172388d652a24804940146a0f1f409f4bc491285c46023c9d492010b8883e1706839df280e8347c1d7d2f0bc441885c1a2b2f070d2ee0f4b002d22500e634954892250320e5f02fa039825e4b330edd2235b898b))))
(k 8 13 0x134c966f0c42582cbc021219bfbb02322052578c95010bc0295189e4ec6369a24d7b3721ed265e0ccd6932fb95b2e4f245472483a17d4aec1902404b1914c6bdc405c246237eddca8d629039ecfef10b5ea32425225e46038b80cc08e98ac8d657b88132a05e01af8d2d8b004a594d023a620e9449328ac9ac8c3111908414185ebe34315883fe12cb402d65603b021b6f8a614e28d8b497d)))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000010140008004000400000000000000000000001, 0x140000404055d5548050000000000000000000000000) :=
(br 115
(k 7 18 0x33d02332681fda8cc92d3a1bf4d735b1ca672247d584c66d0ae7b10995662a139531cc71a2fa348d09b1c18dab21e1c9acda0f1b11a95190246c6a0c8323635614198842574f0c514074958cd63141)
(br 88
(k 8 18 0x3c86d50432ca2c96bb0f13ec54e6188665cea9985294364b09c4332e242b54e66d031a6715f46806322518e2d030f0cebd118a4ba250338828d45d0583d2c0f12c5a9914c0629055701533d625850b44a993396d0421430866a363a0aa149ed503c05cf418645fca08ea995ec681843992170c5fc9775427026e80c4e6a9d6ec418f2346a13597102aa5f10ea15351907a0c82a62e80a0a974e257f1292082a1e472a71865768d4d)
(br 84
(k 6 10 0x1eeb34699c0b148c8526112bb4360a4c634d40a1faac360e524d50413fc74de850a896b7058554aeacd1d42acd8d43)
(br 76
(k 6 13 0x2f4a82ca525a750a23046ea130b1903a1b469bd9a131908a21710fe52a860b695430e92dc596a26a031659a8d05294363d44e43393541)
(br 68
(k 7 16 0x6139049745105a040b40fbe7878a1652b83d0a861d61fd7498a457028a7dc4e1e2da18492f8786e0c17a8d6e1e825607f283235cc0b40c2904bcd23999c0f9611a2983e7975061e1b4a91a5241032196cee3a0bed969523)
(br 92
(k 7 14 0x654a07884ca07a5a04ae5e669bc36a53ac28d40c83ddc4087c2e181503296ca35045bb3a8bd64bf4ae22610607852d9d4758d188d2851509a58ea360bc2fab0f878d604742dcea942d228d84ce20a54acb0209a94825d4b2b)
(k 9 21 0x5714e792c42c3039d3326f4cfa936d3922a936f6918c24b13bb4ac2b02b5b6522b0abcc414947ef0a130477e032897896451ef63c2b604d6cd749ab884c4311695af8732fab88c071a4685f24c4c06b6a2469ac8d5f02ab83157f94e9656b21184ea711e78843f058a46426d2c16a69372884e66d91f2333687d0249234be6705fe2314cbaa34b9b2b81f9039b6040736ace581822e59fec6980cff6b22480d7d6c5915bc44b070f84b04d3bb42c1f908db6143c70994b22ca58dfa2cae80353558a6343c360a3a1096d4a23678155b17944260b2c85e068d2dc272ba35265fb2d0bee512f18d6f3c3c332a02c744296d1b5e07457b68d03698035f4996c4296ea48d1a768c4ad245b3188509e9ee85d2d3180d7e542fe1474d3a715a549279a9cba23249895e26b21e152595f9184d1a1e37060a5b67253099068d15ca85b5f2c836850e52c2badc091842ab81c7e02a8c7e7296290b6854680d4d560196ddcb3023a12c464e034a8a4ac2f9ca3426a10b0f4100e81169580b0d8ba565eae65856c32f2da888d3397866232c95f94f72b85e230acd2bf97c611c28578533858be7708ce7ca1cd5c2f119ccbb97c62bc2c08eb78512f02b0a5b230e457311e20736c28e4debe01424c72a01c9c316d4aace78ae2f24c4e2ef08e56d2c0de7944462910c685e1bf4966f94d6e090b852d865f72deac96932046fd25c290a169213814dab2118b72305e7c68e8165d02d1a3a2b0b4b2494693856329689d1ac246b1c1ce8b62f9024b0c6a60b41d31d35)))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000010040008004000500000000000000000000001, 0x140000405055d5548050000000000000000000000000) :=
(br 164
(k 8 15 0x7abb4ed832e80125cea642c15008140aa34149c6b0da04ce5d49fa836a11df69c8c6156482eba649945b0fabd282a5098d934a6a19e84c6090da4c670f8b94251049a9c988c60503a392ac2a9b0e8d348ec041f0286c3d0299d242aa12d0142aa1a5291be9b055980501529482c87098fc7601fe1a3b539398ce50429198096593234263b0ec146c5692c821da6808597487099420120934ba0a721689cc61535551066b09d5424822a854134a32424c4055e8e24146f7d38a1ab1a4f512029680a6652b2008a4ca3d127eea20bc55320b0f9087ace0685e2a2d14e4e7b2baf45a62ccd28a4bb420a815898711f6765d3395)
(br 160
(k 9 18 0x4c1e95448323d4fc832f6911d82f8918a2a2e0102eae0285c7f320fd68f617bbbf1b1067b498fe243a5700a3d0cec8d8f6449d47a9517da88eccc339253271a9075320519d55ec0ea641971a924c18ee754ce28ed2c7f074ea4b4c838bf664c998eaa72b4defe6b24ea858666f348743dd4abd2ca9579ef64951eac42e7f44962d2138f6ac16afa442e318f5a604153d83d2c1322f3a4ac4cd862d6662fb1a47a070f657515687eac5719c7ad2360666c171b33224249f808552ddc274e9ac0de2d7924af06854c50ca9d2afed2160085c170b3b3907175068da85024905a360f63a030233890a9482e0d0a8ecea0b99abe3ba724c170ea263d762a862552cec8bec0f81c921e163b7f17d1e02805ec810bed5405152919a2fb0321e010b99b660d0b004ea3b29394d)
(br 162
(k 8 16 0x61849141f130c82ecd1c5a48b3242868593d8b4025885ea4246a89a6432857f0b3de19a7149393a6942a1c2642e294e7b7104edc54132d952c63b329745a0f06513c3954f63e49b5c1f90ec1d921207edd6ba02038045a0096ca4a307ec32ba2a126c51f10c48bcb69d0f4b62a108d40e195d9901a2a2d1ea4cba290b42a3b090c9c83d996a804ce2d0f8581f33c480d1f0aa64351313312ad45e2b8a14a32298ec91a80674be173ba5812942f44876ed32150578fe43fa6914454eabb89870ac520b438789909c2ad22e0bc549fd5787bf837fa3c9c17310c8ea073f85c628fbb3b33)
(br 178
(k 9 18 0xf73acc99c0d6f8f956c593033de3d511565707d57bc4f9a506445499ea95fc52208340ca96ac4c162cd84ed0286566a7b1359540f310f556c9155928fb1159292b32709214ee15d79240f0c4323d490953861714e80a920da505c19661e8495c1a2098c1a4e2e364389c1a598147532aad28ce13a0e8d8e04816cdfc41b3814b364bf9060109aad8a67a56b00fde35a4aec27db3a94fe8a06b5f1d0f4c8358a130b4b3150a2a89d2245ef1e8ce1f7b81c7b56498f52c2ad0994267be241c9625aac7e94ab1e87a12912901d0ec50027a4b52c285c084e139e923dab12a80e4b319620d171a9890eb1358c82f348643cea065b6d30e557f00a120699e62934a07966752abf8580a89293321c7a2c4d662ed488a13117da4b4c2743aa864068facc920507cbe0557291ac332f9490e91092a8584e2930aed0f4e29c540f4555e8fb85719ac3231cc3da19497f1ce321eec4d61563989128281a54d)
(br 84
(k 8 16 0x6b8384e4b35deaa4c6648d78f76804d62731068bec6718c340131959483d37bb5061ac901cc62e7201d7a3d1705a31d74995bf81a170a41b4e0ba08642c5b3a8ea0d2d8830c9049cffc77b4a53812292d9882c090b9c862a769c8962910f63c3346025bbdaa71896d848917d28a82298c6719d7150494e18c5432af7b04aa812010fc9a619af40e8f1683f203d782ac27211e5262589c82514ed30a9c82ab91062022d0aa9c2d410735e1ed6920255a020f8a4429bf757a1e6e8b8963d0149871aca30e6bc8fd4798525c6553b5f)
(br 60
(k 8 15 0x541aee0e249fc023e5b8717a2d5aa516d0eb10f8855c5d014322a8f158ec18f2414620d05a3e8b1d0580257528b81e75038f4162a9236248d6191682c12455f1754a2eabed5610414ca8a560058a0b0ca12d627ab0f514057f225ec546559814092e97c1c7a1a9625a84a11dd7b74120f4ca3550c383c2e2b81d0716834f497ba9271042baa111e127a26d741a965e12c7caca1a5294bf44d580e420e45c52713d17c02965b1581)
(br 156
(k 7 13 0x312a864152f1e8190644fe22609174126202974c20915314263f07c78d8325520d9f22a81cc40f028245e2a04c7a581e0c44f563b174c8540b95c4219770597aaf02d28ea1529078d81bc3c7f2bb14f68641554a0cc4173b3315312991d8141e754b49)
(k 9 19 0x1a6a95680aafd91220a8b4aa120dead151fc9c978d371b6cdf8b7b108a4332ead89645198ec482f0be7607943c990482c450aa3c009145413a7122625874ea05daf3128824e4155516602d60082f9009c955aa28825d676261c15225aa45ab0847a63224e4891f2dc08050040ad65534d16252f1414b065ad6189ad666139229d829538c6244153812298f2f54e4b1db0aa41d86b24635e4e3097a61b1519dd06271d876272901d62168a14821509491f4fab3a1941f068f228229dab949669d0b6b13a1e310026229a120a9c778483c5302149dc88620f187dc3225a3c8f6115fa5f6d9e86624079da7a83272f81531919d1d97906ed00882775f004ee6b0cd7a8cc22912c7707e452be0685ebd460ab0e687ad5308ccb3028f4c203a580836438fe41fd03c62efda3d99aef064385ce802bba3c1626350b9d9c8026313854a957d89563350948a129639ec4e13d895e00ce8ec34c49945a04de5b1144e76834a9229c12be0d648319158802990994a0189179c81235826acf45418afa28a2998f28c7a0145427568f22855f7cd8eebc524e0ca05a9a559a3c12008028f0707e1d3d539041a0a41b0c020b9301a1989673917c263130812311e8a809d49ca0c9c308147a2ace8f6b01939af338340d0955092998f0ab1caa17dd975152c5883afc3d69a3d14c62e8649e864c6be910f2a594544c97b15122e97c07152a576130e0212c83049c9398c068255202635f116ad179c852355f15a58107aa503f898c024e404c41a5d2663c316483346614e8bc3903abdec5402976a4768f351b71))))))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000040010040008004000400000000000000000000001, 0x140000405055d5548050100000000000000000000000) :=
(br 164
(k 7 14 0x241fd0138a94c71a82a0953118c65aa1002ab508494c5a5d279e9123d1aab557144982a0d16ae804010b1742e014193d4cf44c03414730073c2d00814355a1f9290309d7a512cd22351fa98f411e28340682954ca06520b41)
(br 88
(k 8 16 0x1a4263f86a0b13534080af53d84cfe4f148c629811443a7b108a49ea612052a101109ecae630cc0813a52ba99f8aa0ce7a0c1e0c8e675013fd4818510781bad0a991a4dec34c84e040ca980a060cb4853ef9e019a542598a26e1707f881efe5bad132814387464527f3521c429907c48a81f02d28124ff904a4a50be5262a5285402160093d4a195382e137f03c5453426488a658f0648f150ee385c4fcd983e0aa614865060f20819383e0f0a8a4ce516a86a012e83226428a8bb15ad4690a82a68921cf68d49a9452148145456138ad44af0267ab48271a36a4b20f032d0a49e2784a1c144641ef6290261cb42d07c640feb0e1eec2b4581d2951078a20f44c384c5465419041eae1e83c8aab1a99e3539864a41f40858e60b678d50641532723)
(k 9 19 0x189fd4a0d0b89f9228b4550c85a3d0b5294c5d008e566533a52b8872718faf01a7ec700accba370de94012a5cd0fc99e7b138841b8e2d1511858461509e4e1559964347b96c541a59ad0bd510f8ea140d0ed6856a611835660b8b010a23a0d1196c238b050540afe52568343a5d2c5165dc70342a0916814b252aa0b4571f98a8c4ea6139c5a619a50581df107e45631290a50e298a4297b05a8f6cf14186696a5040c21d4cd40243bac034a26c3aa6935280c6e350061d16161ec2b46a906965441b832231fc494d07eac70687e5a18c03ea210ac7e8b150533c127f388149cf40d13c06658054c740d49977ac228149c2aa13d550a2b25f029ec32168650e750196e94721685819288a2870fe49d4c37a509c352d1c85d4a08989309ad80cde850a6a20b33c582b760ba678b10c08ce5b3fa8aee24a72c4c65310b6e93f757148c47a0916c12032119fa3f1689f9168169dec408a62c8a51ac58e6337fbbc9f3c8b274b21727234e2597b17c2659310ac170a5f84e092e82e2c465b429fea60c571f8e45a0b1024e29058e6a50415048ff60a87c2c0554d5c843102526290a42c542fba515e8ab01408bca6090ce4c2d412b3fd6817c3479c4bb048295db0c8d030a8b0109d4e5101c8454151594eb4098242aad5319bfc387841cd0a84251208642b420387fe4152a84fed210a8306858c8390b410399)))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000100000010040008004000400000000000000000000001, 0x141400405055d5548050100000000000040000000000) :=
(br 192
(k 7 14 0x83fa232995c850b19e11c2808465f369a948165f189e85a0115f64e1599687236d0163d852d9c9561d17bf8c9050c4326b32e380b4631c6412a3319ce7853af9199e5980bb44fcb1c3616722719ccac73137e86b00c284b35aacbe2d05c2958d6911c8124e46108c78e093131c622f061e99)
(k 9 23 0x20c5e6216964d6820b82c8c320640a3d0646a3d5b45a985f61b1047a16046b6ae52148a78323f5d409538a56c050b832c2737a149cd3f61042c0ff18a4414ac984166a208bc382efe19482ae1b06c24413900a2f946904a4fe067880c59191e86c3d0280c36122082436195385832874594437127f13045655994872820c4727f38994167a5e82c728227b63a1fd8ef6392f8242cf5c8c46c882462c34e3d042b70498922bd77d391fda6b0f61653638c7b1188663d391fd8c8658f33e5de37f8a5227b05d8e05039086232fa8157c6304f691a6ba76123d4e57244a4093590d194ef7188a6a73c6b01566ae3589d14648048ad6499149c2409198fc264d13426778d0271e8d0087f67da35a29c98633b9e1c5e228e9666b04914ac26fe0e493071d08a3a9385018cf5baf8fd5c26169622a4491139168c8d18d78ab6b1f948270c9f88ce422afa44b400d7c7e32f70f4b4d6168264a9c12ed024d6e2910647aed5398ce40b208dfa1709d7816c700accd635d3b0b69de1736ac4710a9151a04e7f69adee0d61296cf33e442e25b3c52da623f8c51a4689c677f4b192f44e2d064a505640905914fe388fe31bd7b17dee5316b1c63ea1154d2620bb42cee76904625633635622e439fc4ebc46bbc4e7b33d7c654e63a37b58423208b119208eff39f50245acf5fa306b138c919fc561718905660c3c07f85c23328f42f0e4880c056b59a1cb3131acdaa718b0a3c5d9ac0a135749a784103245946217db1d3b))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000010040008004000400000000000000000000001, 0x1141400405055d5548050100000000000040000000000) :=
(br 160
(k 9 19 0xbe0fd98414ba9ca6417d8c43adfaf441189ca99e6d3a71d51652459d5fcbd3f871735797c2b1606018f48a232a6f43f01af55efea7130af95f3b0052f2a4f631179fca9138c46d363eec4d3b8527f8911e2806b8989ac311fdada446389d42acb3f8e54e064c8ee750306e24478a0544153828194ed896239d1d06c162add613a4d02231b572f0e405a989feab4b084163e03397a7023a0e51e6714b347436211181ecb4d21fb0eebfaf39148e85247b6bb8902125a2446a396570ee28290ab643f8a4b44215db3c6ee26b41d0303f078102a6b0c8eb394439c8a0fe89938066209b58d83a0ca4c2e538a83876171f0b432261615e4e4131d481ef98edb6f7cf569063d7a0c8b57c7b075ad4e3b9d39449125316005150cac87e19188f475277e138fcd6075a4c41616854e512290545aa730dfaf41935afc59fd343c0a436af0c9076c7f2ee9c308f44fce168eaeeb429817eead028e83a2f9e1c9fe24066ef3d1246318b5043c0ae0b148a8b6fc3cfe9b1e0a88d123bc767baf11e7a0c57ad15f1ebd7f9d03a6944a643387ab83a7f4580ddc9ac38f11eee1d5dce88f144885e4d0501dcd533f83878c64c8e93caf8a0dfe0d578bc4111baed81ac8f69900c8ad60d03d325a4d5f6f)
(br 156
(k 7 15 0x36c0ad9c337e0547f2131d02e3f5a07f21fb0cc282a2b4d0f03f1441a9cd66dd78543e1c428784c0c152a5070e43e2ce82a1fc8ae67fa24f629498861425847a585fea149ab8a947b99582efcbc4c8504c3703a8a152d430e2ea0d5a49813bf62a1da58e960303c0f03e76a4b2020c954550cdd8853109e2854d475c43b97)
(br 168
(k 9 20 0x3bab54a18db6778125f0802055747317daff487c352cc853b1cb6d62a91245848a5bf68063ffbb459452718ea331244622747f685d51d4d395227359b675cc6b3698c645ba9c322a6d0555e3f61138f5af29d651454b4e2c4607de24c3e531e984646b3d984764e7203f0a174465709eec54e6b77ec5087342301fda888c54e61fd1309c758eeb77e11c2ab807228494c5357df0af7edf3d42413916fd0ae6565e15c54465d057155f368fce401d161402231453685ab09874b1544e229544e2600c9ea60c09938720b43829272295d7a0804af98ecc8b5f88b573d8a57d2287392d825eba4c5441270d914aeb43c2f3482c2a0641cce290322a17020d9a71446228d217e8bc39810f8320b8b6287899e24b418f4a90aabf5d413991ef06150c4be1565878ba090c89818ba45408a4a6228a401628a9d48c066987013429d50ec55917e42431849ac45154633d14849ad7c079e9ac82b35e04d483403db994b7a70143956a982c0e818b1486cf5459e8a9529935854d76c75098299b56ed83c1b3987f207c96c77161df2db8716c0615079cf2d16461d84c0bec0b021b568099cb61092c12230289621cd6d84621132d9d72ccfb8962bb8820caac8245351549e41069af6cd3178fc121c92cab42d6a4454832bec1529789387e2c8247fb5b2f8527273450fbf1d)
(br 178
(k 9 17 0x4b814a4361720852412b9de41350be285d13334278a00ccb0647b124fb13af0a89113628a401ae904535e15f30c452512082a411493ec31194b4820d1ce030d96d489816d4f1854278a2bc4d8b0e62dded8e84e090a922812b8287cb60b4025657063025b1df30465a190d6bead15870a3270bd38126705c135b626d0026637e81d9f225398c625b0aac63daffc545ff938aa013189cda5a1961bb02789004af8a87772ecc55d808e8771197ff761746fdf304b4c556c4c19002630aac595ec0901d260515059380505406eca42909af46102ac4b101bbafe314c4eaf096012b2b8774c48e799cf776699040a89c8b7e5b11417e7de262884d262a8387c64bc2a848642aab80e9114988575d19d89635a2a14f7cc61500a1f33866fd5c41f78c4ce3a5e0657c1502ad64536ac57c55d3af5d862b16361db1741d47dbbce76b0963aad03a3f9a95787ec0c3c0fda1c36864042a2dbadd8358c4ab8e31a1c9c5485bb0de4e895b1d05abb6d98db42a51488afb308554a4b27cd1ec4e170745fd00c89b47b1385cda6397645ffa06614d60395522ad15870b496632b8143e6d43ed82a00644da1793ddf18aa2748ab48514bd76c3f6d30f9d)
(br 174
(br 192
(k 8 16 0xe0b2b99d5a2a01204a70ad904b27f4de725b2aa445417c8b4eb0e8052d070aad8705f20511fa6478be40a72313242a4b578ba6b391c65f065a0851d2d2f00aad59b5a44728b678ab08522bece4126d6343ed8729115432a91ea794e3132a844b43a2cca09188799e4f2598f665b19116870f14aa8a872310ab18d6392a8c432530e4128b7686462551561c503c668b438438c82574ab92529681e29850665a5e761527a1952e6a143a2399)
(k 9 20 0xea8b6e905e6150fcee090a9d59a1f91078c0c1780caa12246bfcc4c4b79a2c8b09eee2812553244fb0fc9d8627b0f4827baf0aa4fb1048b9a85031c65204a64f4838a358a42a550fc9668318992ea0343984523ae29ded8124514a44c27ac19ea0ca9d5e2a293d9c95e5a19e574fc814f6f548a9c54538ab588915418c83d39489475e292df3073ee58aa56d8a16c578c2a848af7b049cc48ec0a8c644d61915cd757bd8c63d310ddace7cc4c6bd398462191c83ffa887a3981429bf4311c9552c25d9896735a08a3ac510abf2d0a3347596570bec5202d8476ef160e87ec460600d4e122c5ec2aaa0a80cf7227a954f5148f5578a6a59f0a2a6b98d5ef6049d9ce98c2312b8aaf6778dfe7219e09b135c8a620e88a627b39af06fd568a98c574537fa7e441ab9ec37fd39041483328c47204a455ae1328a862c263f52fdb15562311cb4cd301afd0a2e9cf0a032faf0e42b9c9bf47a8a57e7231ad0247e19194c58c449c82a65312da90fc84b0bc288c191c8d6394b488d277ad1513404c2d4ab4799c9555a2a1f96dc38781e0eab4ae8566afd1606585de07ec461f91878c0d33b64d0721ea9c526fd0f4ba5bad0f08fdb0f0cf1f98f6376d9574c03429a5168919fb68bd352e286d9486482060a8229780f341fb43ed8060abcf662c3cb6058da1548a5fb61e1fcb64b7c619a2b75acc33b65e170082b6b0c834291585eac2d0b0326817033a87f30e7669806870f76c3dc60687f2d3550efb6338b5ede2a8a4cf3a8c7147a439d4060a8c87f22faf97))
(k 4 9 0xea6342e4e283552239d))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000010040008004000100100000000000000000001, 0x140000404055d5548050410010000000000000000000) :=
(br 156
(k 7 14 0xd21241d34023b02c3a0841cd76301d36b46ba6808681e0b108cc9a02c9a021100424ce00b5d989a0e6909a1b01089a6b4ac0f3649a2683848010580c4d1080c024fd08d989a0f222a135e47a951d80a8ed8524b21fce8386203daf528f493c9c8764d1f17)
(br 64
(k 7 14 0x284ce5e8a65d0bec0e3281cba925ead3503c5e56198a621352145e348bc4231916ec766a92461ba594d06a0f4d6aa049625bb1da48e8ae348380e2987d820ffa63ba926a04d08b84a5b852a10949095423b5b8b4a656064124b0649fd35491d0b8889d91409349d119288e0bc247f92397472259d33084960b8515)
(k 9 18 0x1bcee210187f62245f62895e156eab6080806010b096bf0588c24ae82d3404426731868013422977013f0df429a330ca064d198599cac1fa8404766526ba80b112b8d45c0d44602772985852424b19c0c6600878e8be17c8a066907b0822c11826927eb78053469269f8694e80c76ee4195704cc488ed24d2710cc061d7700ae8eee50e96e1b0685cec9a690b0701c0f5d0240c63018c6ca4234b541132bb858a7588ef9c7a090112c065d0b824fc0f00802078068c2923f6ff9c07088921e01094d035ab008842421110cc6a1980f547e160442c5e0306a987e195d5117f6331094c268085aac7e0184576decc6906850a487846020d49653233a8f80e9a5243c02ce9a03e9a1e6f01998771379c7a11a88741d090101e3e510042fd1b29968230d1f818583f350081d2680858ec05b446a3a0d3b998381e184cc1c7e57018c16703809441dc2fd51010782406070b171860f76805240959854951e18bc8f22500a397aaf478041f92fa2889c89a67134072d3196e090387cac0495038842f03b880c5981ccc42473880d7c2103b485a9a2aa54664d2889a474e8cc22724a2a268ecbe034e49403c22515ad981c173a2a5981b6c251f170220705fe3e3300818072685f20f0d4447f22a14c3676c3751dad)))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000010040008014000000100000000000000000001, 0x140000404055d5548050510010000000000000000000) :=
(br 156
(k 8 18 0xc707e4bcae508f4da161f06f17fb4a6d421a87a1dd70be4229a0e058130b2bb043e662911e59368382c0be1350ccc3229ac5735eb89c18454c1d384ae0b1f8754c235a5687c19d687c7e132b5154c8f0547f8e0c8247f660e961989aa6198723f4da681cdad573024598fd5a5e0118472966639b9c1c1699c88ab38b336c181fb0bf52c775120cf4138398d4c049aab457fab422a6298d42c5915ace3d4d1243f6662a361342a0b3ba841cad074eeadab149152c224203842664e8dd4c5717804423fb01609530f88422a9a84420e6a01ca6123f26c18a621418dfa791f8d81bbf6a884d20c424b29b5a2e14c1c5a10d08044d0f9980e218501ca629b9a14439e086847e332989b73134b39c5ab30487c4211ad2b)
(br 154
(k 7 14 0x1085ac21102c66021480409799344e2d5b94ccc27089098801491686c074e7cfbabf4d130b45304adc2c424b02302092386ac6071c5e285cb5912c0e73088d8afb038b4f16308b0826e1137baab4d5f97f0a2ae142c048c092e8260b2ccbaa1d767808465d2988444cf6b002115d20eccd6026749d2c5d08a84ce1ae0d9e11093852cb455412b05907008473c823517)
(br 78
(k 7 14 0xb2dd4d49008534d2d8a402249e5b60166998857c1f092f35b0fa98723621130ccce11108bc11b3059a14d10839581a80884222c9a53a1b07091717d72bb428134ea16ed248c5dbccf39649126149a8e1984c2b1a84c04c25725fd532f95)
(br 70
(k 6 13 0xb32b0e998b6dd4a9dcb21b3885a173b89aa32d8c4bf952c9c54c362f9088b3389cd2d2a112115)
(br 68
(k 7 14 0x19a842f0673aac8a962f95fe016c255711342871131cd6c2a3a5ba84261517530f3130717c5e66608b56cac2b0752d9c17e4cfbabd374dd4b4187fd0ea6ce60e18c8bae1153610394b8f0085f2be9a09c326b53410a7715ca6ce60e37534cc56291b)
(br 84
(k 8 16 0x3e0a8b94201092f60d2201ffa24747bb4cc83089094e272587e9109a098c22a6398a41604cfcc6b31cee8b3038482c075d1c80e21558c46b7a2f91ce45dd11ef4310c774cc572594ca42d319aeb86a0a9985e73070100445847327edba690bf445008126a2a4d959062e411b1242f90bfadd912f484317991cca5588848d226008b6332f2b17e3f310c4724709170d5665e95fac255008a8d9332cc0f220089811d92b19e358f008adc85981da26a13bd2d9228318914d63923ee774757c358248c8e088225f9318048f689142201610d40236518c4270980462c37a920f822423300d7bc84e5523ae46f14eb915dd176f418eb849ff460eb9042336348bc1d17eb9040a8384e977ab6005bcb6691f59)
(k 9 19 0x5f6817954854e63980e021504cae16215fb892c1fc8b20bec8af140aac1fd3bb88eef305f64bcb011307ec74de2c9c556a93797dca1648e9539e59361d14b88aad873071cd2417f82aa75e038246c4b298a4224206c4c527e1d0455b598b42c8396dc407a9bb668232c91c422988f6423715b022215b0b04bf31fec75d6ce2a1e7867111ad99c0ee79619c167715bf0212c9a8a925bda4288b42a0701c02370a84918154b0881c847e2444273a11f9586a010040e163a2c85407011f8842722804d45e1411416c2a92fa480aa58550705a98c129854b696422625a3d465f0840e2a6a12c4c7e020392d7e3bafc5456011b7114c0e1d09342561aa845e1471009967100b9caea86388d6dc53602ff0094e07c85fee3ba730704e07c8f5c26f8be54c46b603cde599606ca6122fd05fa693b83823cb14c0f22095b0b02c0e5b16e0e4da491c165b91cbeb61a94c0fe7962e0bf40b3386a1cd1ebf137161530d9f86b599ccb37e4fe956af5499ad93670c02be63b05640b7909c021d2e8ad2c734d8315f48a98cf5b0b608becd399cf9e5998720708c247e28e847e1f944d45c3f1b852f1ac5a07284a61b03848770ead97c3e158386cfc271498c3a3512d2baa23089084193856840556d22275310807090080ea221c10d9a8b9ba0fd83a150548c1fb379ba20c8c1fd770e8c7b32f1fcaf802073792409eed6cbd640a918b69b3397ca999423f04804489ad84c62d9543781c5f60135156daf82a010f80a89cbd6c3e66b2138b9e40542c240205416aabe17afd99d)))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000010040008004000000100000000000000000001, 0x140000404055d5558050510010000000000000000000) :=
(br 64
(k 8 15 0x208a4211f864aa0ca09a8113d1a8b8be25370f542290888c67508445c3d3712c15208441a4a0a8245f26a04f963353286a65150d46e63528445d451c37034565e23528254ab98613503a4a95bcecf31eb44b2299b6942a0ab8839f99242fd511e8813706eee3507f5447a237147132a4925f1286e552991c15951eb8825170b44a038b4535f2a77aa178af429eb7b54351e85d44111592c11af4a948231aab5be967429027962ca6b984447064691189b44760e29089ce450322129f39148ee23097496592086406867744fdaf442e651d11451d34d4339d4901c32116891c1941ccc550c964514735bb151d)
(br 70
(k 8 16 0x818d49a008cc0e3b1a8be9a5a0c4729a3347a9ad54ea5404eafe0f4d6911c9c5e53a189b4122117c9d4dc33618847f1c8948260a9482e76f0f4528e9ac605fa1637618521906f9b2b6628b9c1c0080ca4323d1ec72911f80ee717c8444a8e9a9d150040e13dfc448205904220886dfcecac01938fc0711c540108bf8ecf436c110bf43083eda94bf608e1a381a884d048fcc42a030554a528483997129b40d1c82362e1bcdc191943f236864a28e369fca4cc7f1b4e68b07c80eca7e0c81fe039157c442f9b51c5c32998fc2e19808aa0dc1a173303e5aa03c13bbf94c2219859d832651486d2f81c3f3ba1f86e0b1abc9641f97f0a82a25474d1d)
(br 78
(k 9 18 0x3a671d8448d937843b27f4960367010043b308559c5120bb9b8773600536676f110ec2794a26a101cd89fc206d3ca101cd85f29a2893d566a0b80c9a156701036a241269bcdc0a808d4457fa0f4aa528d9d9a45287a925f0242fb4707a1b0d1594a320b8ad1cdd1d27eb7a68195f158342e350c2de1d4d019f849479454a4fd3b9083800899b99c0e111a8421ad506a1a891184cee8e379e4267705c3fb009d9e87e008986e2e07eb1bc195588430404ccfcec0113428e823333381d4a3f268131180844f4198c845566c530199c7e1f99c6a3a523e0f81a0e6705602963b99d374a370563503809f844304ae1d334a87c6a029b132acae3f0fd041955148180e370440ea53b4283e2977339082acd70d4a29a9434be170046e560080c6e2b338442ef26e8eb7a6d9822771f8ab6e9946e0181cca379b3319a3a13211a81a7e3381c6e35098753464018345615a6afcc12301004446a520233602770046f3b299dc1c07f47402776708d0a1d351b6d)
(br 84
(k 8 15 0x5ea513fe1a410039b19551e8395997a946c731786fb3d20846523588c73755287d4413e44f611ef099c2f39839b46d1c4102d36726d3440601b30026a3d058dc7c2d38536e6ce29404d2370d4028e0e3484e1980b0f9cab199a51d9427f97fec34b80ce6049ad22922ebb47a55250fc4a8e2a39a94829b1fc531980512e67a0222fdb99a51c693d208d8b86e0704d94818cc046e0b038f24734a150282e65600405e08c94a0708a080e352d18c1b52476324173799b23867e8852401473d01a293980a2419008a444160082d054401038a918a239818b44919866362311f2cb688cc6b36018d403dd81070226a08cd46e03cb5b94f843303858510bec6a89731cdb453198d6cc448db747e9b07670e4c61fdc9646e0186a220b797f1d6f)
(br 89
(k 7 13 0x1a1417eacce6d1d54e874b70b37184331d80c1d37088c9047a0e1badc520b088f8a1070880c8ece1b91c3e67038ac2e03868a46702c8d2a07410f4a24520812532787c444f228dc2269670474a11350663a11138f46a41073b6f)
(br 139
(k 7 11 0x75294c160125c0e03b781865232989e013b3d01d36a11e94c6e351f88e338d4115303a885a08760d0893a791b8460cc71f81cf41e8346f120341c726d03470ecd4671a844023f411b)
(k 9 23 0x4c33018c474ae0468e1d1989a8a6c7a0c8f4d2de12cfe5d4ad99940e0c9dc2b258f83e0d048e4940c88c7d42da1b0df24b9b465421b07446aa1479e326550a0e566ccc651982fdab12cd50727a9447363d0f41e93c07366d5989faaf21dc9e0e6d5fa38d872b3638f43613c661b0bf5dd968ea203e073305f21f88f04ef3601c5fa8bab19174f4b335b0c6c741b5281cca07ca0898a10f945bc5e072274919208f59675904a23d9513009168f9984c331b209581f0313f403e4a23d1fb941c522fd02315c480ccdbc1b098a6f43309866131b1584fc10483bf82b118463212aa95fa9d33039491920892afd1e898be06ee3a760207c7e696f01fb17cdafc039b51c3a6093c5e1d4b1b209454a266a328ee3f609062b068481a517f32a94ccc114994d22b5094c1a350a412448257c2941958520d15b28d4cced9c950675536a5095b3e14d97a2c070f80736350d8e80f91d8070fa3a2c0c7a2285604561ca5c2abf23037161180c1f2c31d7726d7ec12e9fd4a038647aee339dc5e61229d82f90df6574de08187f589658e0e395983c8c46412fe5b99d85b46cccdc511e8a23d0eb787e09558cc0a9aa2f65a17ad3606071900e0d03528ec52a23d2840e560cc06bf131b0f4529b2306de67f65a2c2f88c64523d42b2cec563a0f72c3617e85e06754714206a5038747a130da08085a1f7095c098ca8404a66a018191e8080c4c0d894ec74d62b064cf131a8a81a0cc3464566b0a944a63d7f37033190d868ac2b069046a76ce160e81ca60648c0c6a1511)))))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000110040008004000010000000000000000000001, 0x140000004055d5548050404100000000000000000000) :=
(br 92
(k 6 11 0x52dab804014425ba375099644a3e44a742e9a6253a3a0284ce22a02af5d46c293492c720f8afa40d09077710a896244c2d9383d22250042526130b55)
(br 78
(k 8 15 0x18040937f4e4a6147ac46a110949b47a1e9458c2ad8247c81f2355105014840e3bc1402390e4da8ff4781c2a194d144a34f9084d2660ab535bfa9e0682c2a3149996151301eae6d189a4b6de4f184ba1e83426150ca79a53554279a414091f826250fd80825098281c5407008581881c2e6f9015680fd228802e93956a3c0f9a1a844af860b84db5346c052d8df21281804260380e0351058a49e0690a25bd3e224f4c26d0698251068080d34af851f)
(br 160
(k 8 16 0xd43934c9a7c267b308d37a779ec7e138f14c26a127ca8511bce9a5422a8dd2b0209ea20a3f4b17fe691b098a82909a586c14313a32eed8322426b203a849ebf5e04caaee052783f602094b62d87d453e0a06c94fc25288b67303eb61b513bb7a7c2c370343aad1f2790818de9f0959613150625112b7a7c0c370123184724512d4c190b0e51e17110a40b3725d84019ba3f4b23e488c426088542631bd49aa8461d164de1e8ee0ab53c03fc3f2e1ceba3c0287e5d1ea202eada6013507f2ed6360f4a20a539ace40137278a7ab098f4a735804e46c2784dcc023e5f254d)
(k 9 19 0x204a63f2680a6d030f4a2c61180ae228d88947a024423d2598d455a5701a29b80751148e2289281c9c37da8c4a3d6301402650a442654508d8c7a5604d153a8fd1f0021205268c40f0e8947a2609c4c622915a280a190aca47ac6aa028122e1ea694c0f1a87a0200818690540b04161f2b9180f1a8042eb20e1b4141e69008ac7e3109a5938a72589d4612171755c520a414ad146c31128340291d88c30e8981a0a4e1df464b051883a26008da28ba2e04b04ba29214f164e220c84010b1d5357c51a783c6e2ca9c7ca71b17003008247d1e9a0505c0a4f0700c0e050b8583e070f53c84ac44712c8040503b6c9d3d0c9341ebed306cde0281893c3d30f92e252c9b401228580fc459310dc9e024140c3ebe461675c4f49b697d220f9b404ebde929ac073f01222160940da64212ea2092f80b4c14ac6d24c019280425743488446a23d13c3e891a83c7a0a0483c7a7346348029ff43f469a3f28c6a163628c9c7e29c9e38b8c625d34ee5b510589aae2d8747c1f55074329e074169a771b13610e4008740c11351181aa1089c98d44110ca3989130b894b151829b89a4994865542588ca62feda8865c4478ca2717444140e1356a8884329e3781c0c2b1516f054781d3419388940a7e0b81405128342e07510b24c514d131b1508446130060453088042c1957018be1ead0d3854088e4c52135082e1d5688c0c3780c7404045cc2c0a0109ac8f8032b2982e2b0e88c3e131b804146988804f4524a054ca4a17149b4291eab4ae42134f95))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000010040008004000010000000000000000000001, 0x140001405055d5548050504100000000000000000000) :=
(br 156
(k 8 16 0x152653108fd424d04c3c0529a84f409c58c80f098499e831904c9a293d04d265a57a740a96c231ac816713683c06a4c32f20f4d1ac1ea601631071a8c8540a1d597aa452116642056b4b37284591140d0c9b8448bad0e475e5340fd18da098be7546d6321024722e0351a15e94a82a78793707665120f0de020f099d5167e4ca2c7a1ea9c2a0f270f41e134cb58c738bc86828da510e8247e07008f4150ea14028b290783a261607c0a6f12e622945b999c3d13b18fc5e8f65cc272f21fe43d346c1b4a83d42458f5422b4c9aa152b81f0d1a938ac6c140d2981271034a1d5a9831a87503868540d131b0b354d5291e9e41e2bc1aa113bc9641e26079ab3a590985a58b231c62390d1b4c63230a8c246f4b8c4ede4e30f4d55)
(br 76
(k 8 13 0xdcae1b8344c420bfc740e084a22337358b64c3dc22f26f4d0da126b214f3d0b4a2028fce4019e5bc6e1611412052aa10243b6a2f89e128d369bd340e83a0eaa570b0a28d046cd7d0208a7908fc64098ae5d2504c9e120484485427a04c9a6710e097422323e0984a22028e226ba1340abada1722ca2574981c621903a7a195d3f068eeb50e8027e0e89426794d04c148b1584c790ea6aa84805271346a0d038ea2c0604c747a0d510b1b)
(br 160
(k 9 18 0x99da441a06a2f043fcb48d645a242a52c106828292f8281a19189db7826008a4a2f607ed1613108c85a453188b4b14aad84fc553186434028b56a030cd780746590654eaa00cb21fd5eaa4a49c7c130aa442e0a95c1a6f45e082a0b84def1c1d0442a324506908143922b59b85a1d02a27105ad16520a1aca47a19214f00c461ec16e2458543c3a2615fe0aaa516520b6b0aaa7270d0500f1302806be0c31054345c2bc5a4c52030285c14e883c04fc6c29c72bd2fe9844b2de37008ca370893c03360285f3b0d29a8422351183f030a8d4163a02c0a3b40e2cb47e3e20a7806a3188443e4f21292cc16b1c4e571a82854230b295500c2e13037db975446158b156d4147e011b0dc9ea906e4fd373395969d0113a4e0d1684554f4946f0e546823d54b655e07b455f1e5904ad3348a88c556980c022339ab5165f0f0682355929a5760f114dc251f9646c9e3b7a5d894af900c2ae91ac46eacda3974d)
(br 70
(k 7 15 0x3a8947e4d05a414d0d0ab030a87d127505f2c706e06152572c29086d160c42a4a5901b39818549775347421068fc1290a4c0e3f152b0f4d30780c3d4d090f4fc2a02a3a0f4d348d8b82e14ee8ea5967d976cb0a62f5489268f4ea0184b031f00c6e2ffbd1d5b)
(br 162
(k 8 16 0x4e2d762f88c263201426a6b53d0267a0b47ea69302ab884730193d182a7a84c13190a8e83c190994ca23d04c1c8a4220c4632ae6e00b6cba2100446a16f1b89c94008c8fc22311594883319ba08f65d048321d1291422032b9b81e3eb2578a40380c563a23098480902949bc6e5b0987454790188c2a131902414849945414e081584c62504c82290a96bd81d0f859092b0b0a81f230a8280e5703c7c4c9d5451004ea074585c9cae1d0451aa8952ae1f159482856150446a890a8c95c1d6d456127a41214f)
(br 164
(k 9 20 0x618765d0b594021a16c9aca560b6764d511d04e6d2bfc9d0740de4ce0a4d059180a420fd4446054588405570b42a05008ea982d0a95c6221f7114480d0e8088c408499444008e83446c611b242a012d3519401019e49d4201a0a21030880503009a497163a89284ac7c613882a0d27368be0d3241ad6f25d9740913ec766b3dbcb3534b56087c853c0083442124b2b9ac010b422a6216f072c6110463a4d2b8a40d5fc8d58b66a750ae2023e1c85c3a2e82e6b794d044853cf40d5082ff2b845264f2732897790ea683b118ba2d1ab6828562325cdef2152d4ae6f1d4d31c5a15498746a2b118594aa86e291f81a2be546396f27088bb36e8af4d735ad416b201bc9685f29089b4729e82023edad66a2812311f21a01834d709a745829a403076151616028445a4f08c57133482c093f0fc5c04f48b1ec529d3f3130c563d15c1a18656e6b5459487b6137ec7662f21e965ba1d8c406290a9c87a7e3a9a14e39299026b23051a938445a82098160d09b685d2b1ac1feb106855342d41551b)
(br 87
(k 8 16 0xf3a8c43a9a130680a03f6c212aa0741e130916a2992b120b1cc2d658985465309826313098c1f31a68a7794ec08493804938a704a21d0b0a9d33c84914ae2d15d661d6b0698eb3309053a4f06279621207905664e2e102512b94f56bc07938343d5777037692b836bdca238b0e81e5393c4c1d319587b148752f4e2a15c9c34290690a3a034ecd2130ac581a150568c1539570564e0d0ac0b5828350180424762301ee513018a62c2c0a8c47a191682a196139016e4835e4620283f968d3a4e0a8c41ad67ee20781f20fa042e2b09e521a0a0380c2e010b1c5ca231306179976e839791d4d6d)
(k 9 21 0x1ed4e790198c320c8eb338640fd1d24c1e3521f502a9ec41a1209984761107abe7b0684857130e81454e48a04c9f90932846443d60854320a9c9b41a6241054ae451e86482d60688c06d7c5875854582a048b59422048b4d5bc09369b83362160461e3d2d4ae8b1d06af8910583c09bb2315835b40d0a85f138a878f4562ff1b828090aa6c824e190df6f60d0e80a3d0e834dc4c1d12667018e95c64456b068f6049e65cda1d024be3b0365dd5bd355458a0c247a0d0c8020f00446130181eae29069c81f627380c030fe802524ee231994051cc260084cf4063a028aca413148f484241184ce4623201b4c0368862b311b451e03dd71270f58e0ac142719188f5c4525ac2098bf82113180a133d0f6726d19069b8be830892c014980c622b29074f4c71394c11932e8461657148c8521a0a5840a4241411c59144dc4b5541e83424132d14ac8f806cbb4de40d0e8544c024eef2db06854ca41290504c0142426db1db1074f2c204de49c6d83f63a02a6de6442eb20335e01792ca5c5f035baf29a0752c1d168f8ac15b4091fe472353d95c1a1d0d60d0ab04f2521305710a236a581b6a369ac1527a701ada270aaa94ce9626b3889c6d038da079b2b8227a1ff5608e2821ac2abe2b05214f))))))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000010040008004000000010000000000000000001, 0x140000004055d5548050410100000000000000000000) :=
(br 150
(k 8 17 0x4fa344472710989f35278e4260d075280a6f3a82cb625de6d43a319fc564f874144c027a3a93e0513068046f00846211f84cf69aa5415102caa410f4aad2b50d5e679b89a56a3aa50451aa311b720fc9072eaa0ea0a6866134446e62028fc264d419f1b0b35d5a898fe751b9cc229a16a6607c4cdd353e25ce2263dcf8ccd413a5db447343acb946518cd25e4d19f6db786e210581d3e65348e6490d422d18d2da689285b51d19016311cda8eb4a5b9d112bed9114ca0a15505690fe8aeee3f5fb8a74715b1280a0db4ad446332dd28be251a87a0a07cafc250b8d40b1a0f4156c66004bc4ce41b1ab94e5235ab34b6130b04eaa66b640479171447ea1357f43)
(br 60
(k 8 17 0xea4f1bbc9bc3c844de1d4938cf9e81f01c1f2125bef2123f4d1bc124d1b8bc7e16054221206e2fc3036109a129e4232388c3268189a5e17f86b033700c2e9e38d2cd806591b8c84d031a8bce2e50bfc9e26ba8dd45043527c8c7705a97742500c9ff068846e93104d534059fa30038696174d40237cd5d526028fc92010aa933be575569a00b68180a4f1a82e7f347ba9534050592402008be4820fcda3241d16d81b7817c819c4022149806b503f40272a7c05033481fbba224f858e8356d0581c6e3f029c6746c3d179d2510dd044606498d43f6aa55b)
(br 84
(k 9 15 0x1088c0249750d746609083475dd28d262724bf88a3324c446e0368cea039af21984c210281a6b68c69b9bc4981ceb1a131b42ef29e3a5b2942218cbf1a0e5b074e4fe165729f5fb7a4c5f04d64f2d1039372c8980dcc74bc0936a4c19846e40cb68d16e0b328e89aa8220303a6a6724844063752bca78c1976e9374a0306e1133f5842332a84d6f3603791f19174b6050aff258e9bc1a2368e0822013c858b600fd13049b9945f61b85839372d87ccb820f93e9439111951021976e8eb4a321ff416bf069ba26dd55aaba31ff9563d2e8440881b794ab72e804220887e68cc49702c2227297752427d3b6809a37f197901c0a13f63f9111640a8d08df80a1ffafc2203f222bf79dd06a33190b1d00cda09f6c20183fc970898c7a4a6d17a39976c84e0d27dbfbca3402f39151a0300c6a75111d551b00d42354981caa0e8060e978de6c21018dc9e79510c86c44089780a6d32a79360e0658cdf04790186ade1a8d8dc2c1b4484cd25ba541)
(br 86
(k 7 14 0x810f8fc162371249bc1f7093d3e1104cd26d2100543714e8952e6d56aa8d8009bc6da5442189924de5f924dabd1b4105913002551319a19bda413249a4876a8910cca353f04d7ecd21190dc028f8cc2686b55b)
(br 90
(k 8 14 0x13613c9c6c6f0d93d4421868dce407cafcea2181e08f407c80f93a8d4f68d0f66a034d8fe50c7aaa116de43031e8ea65028f67c02a1c6998e9509540d7e9f3a9beab288d8ae6e2f0b1bc0f889a4ee711866a1aa48fe50ce604a7111430322237d9398e160889dc6fca6d0eeb5252f9b46e0a063693ccfb398ddd4841e8281935029950242014e405015942441028897ad8190395)
(br 78
(k 8 15 0xde8d02207031ae250d2e3790c2210c0c1cb632089e4de971b2b411bf9d044da350440613432fc059c84635be7c010fc49212cc4e7c1300d129d46ca84e0b552a4aa9524b94ea12899a8a921058881d0c218dc0e724fa6c86370b27c45043d0db5e0609a18440e0764cda07218586a3713c0622432119044eae5044351982db433bf9f0944c092e8fc3f0fe8c2bca41f31bcd)
(br 140
(k 8 17 0x6c1d267739b2c3898c0a1b8f4a29319cae680e25ef87c711b1d2f17c26024ca25b18544c2135af92ab66e096265f319b8447c9e26c420a0982c0a453727a0863131982c2205208d819d20147e33c307ae5051346978390d979a42e979a6547a01424baca348624222479a8fe50c16abdc41b8c99482050301a8457f20b716904c0a3e866fd916e747774a4c6a3337c228f16526ee0d466093b8decb49d2335b89)
(br 48
(k 7 12 0xd901442337714295248f4360a2f998ee7f08909784a59549fc550d8fc42e28d0ff21286d5c42ee02a4c6a21014bc4a03e5547f08c6ecb4802886a5fc029287ee93b8f9c89621110d211129dc024e411f8d86a012aa1fa10500aee5f3f71bf07c3307caa0a7265194c2152296417c854ca0662a63389787d667424ba115b)
(br 92
(k 9 18 0x12c260150815c45fdb7c72fe028fe6603f52c1a845c6047f2199d6013281fa26e51947411007c8283826caa1e92bad8180546a770d7e30dd32a311e8cc6a26258f40ad22046a260043235133880dfc325a2b379718329226a90900c45641ab880a499df0dca0624d7b86337287b7f9ad90d4ce170184405338d42217411e9c9286a22a6c56350504cca66408cbb235695500c055d04c551282a34cb62b70df635108880a7109895656cbc253f87e5972955563302201ad0cc7402978baae3b8ee19281c0cd2756f0cc19f58144c055b55902ab0981c7410d49243f250ccba01030c4ca408ac7e3d25809564b1e82817d999a8984a211f8059b15a4c3fa1198d435713289df80a330cdbca91d0043519e18744f94310c81cca01996c56e02a4c441e828d5656cbc7c0fa0dfcba0b19c6cb3a6ca2721f3f2fc3a12042123f13898540bfc4c7f28d38cbc4a9d23404898388a3300ba89554820a469d4420d0a81c3903989045cd91780c820486485260b1104420df875d226024225d10b88157f0c4c2112e885c4078dd969351b)
(k 8 14 0x6c3d093f8710e8dbc8127f951fc3e77210fe711b0f475258fdfce23e051748764198d46c560510b980020b1ba58e8c8ac330a9ec9832a120a0402d2ce26507f5023226e0504741c611b87f25854dcca3205a0909be3f028846a035ac932105a8904410737e0b2a904d4eb748281fd07008e8d9780e8dccb5e0e9941c671d60e9b3724d94cc7e054fe3aad24d94844b1095d3610a88584e1b9443e4f3690888c826092e8dc0e113a4e6e556896131bab41b9a4682602111d045bc640244c1c01ad0882d5403fa3aba0b0881c2e056d1b13c220c44a27111c89e96178dc9f573604a225e4f1c9b60bab25a88166f8e51f6e31b4103))))))))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000010040008004000004000000000000000000001, 0x140000004055d5548050410110000000000000000000) :=
(br 70
(k 7 16 0x52c91c8fc0c0701a6802c426a8e074d018dd6c1d82cd4ce01428fc2f5b0540c6e23886760301b21bf9a994352d018dcbf69a009c476031ba08682f3f4282c660be7f434d9d83e0d824440e8e299ba69581f834ec16c665e1f2fd83e568e860ccbc3e0b01a88391997ec564114e5fb15806728e362e1d63e071b894011982a721f09e7fd071b13c520a8c84482de8e5b89)
(br 64
(k 9 20 0x37585dcd89a2e54332a88ae20f88c1ff0a834b2ce035bd420fdc4761fd499a23b228f866166a0c8544a3111022ce0707fc06b1d241ff1299c06b22e09a857b0307e5763b3882817f8bd0ae203954300c6a014bc6e3fd8e2b51599caa2f0345ca88b05142b20e110ecca1322aa82e6a26a4c96130185a1a08178571d826a67018441a844ce5e05011c4d3bac2ff019d41422538b8460333845947c338fa58f60182217610179c7c2c3aa85ec6a671dc4e253299cb21617994e2a1070ac45550d1c030270b45e880a8eb5231be75208d405508599dbd54431ec14ce029a4ce563e5233844ee7507fc0e3880e541da180c6e02564038550d946eea111903fae90942659329789a63299b81c0d5742fcb254f8dc440fe81c6e1a8dc0e6317068440fc8140e563e8e00c563e520194c0e4711c2b1ab79286925a187fc6e82a2028ceee951a82f0532b783ff07caa950507fe6b06519a2de153288877230b0a4aa2f35c7fb23aee549601c0abb2f2a998ab230b599d)
(br 68
(k 6 11 0x1a2b0a41a16208cc1b0a80a5733bb8bc2dbc773440207e8de82951dc02d20a1dc1ccc2fd8337700958de01150b85a183092c463e07e8941f79494d)
(br 144
(k 8 17 0x8c104320d0b0b8cddc17bd16a7716eb5412a918299c050148c563ef2029d655bc1ffb5406eb28869a95c88251af128089a742fa25dc1a814fc5c0307f48c12cca53098156a1177bf0c232254a858f8323135914394e8166f0ba16f404173c815fc11028a60541250825fc8281218d189405c46c1d47c96812b8080906ce91414131199456163b994cd54208281c3e112f4302a86dd43e497915b785c2727904ee269d6d0aa310d5fc220b9284a2344b98aa1688b6bc8d61385c27465f0d2562309929840992aa856137f014d)
(br 84
(k 8 19 0x10a29891040f868c85d4f29750e74ff8449c27868c80586c644d543d8d93d07345d2f88c1fab0368a0555b481485818866ac347c34f3914521ff11ba859098ffe25250c5103827949443456231f0cc1f75371750c39d5ca28155f082e130b0ac7c6d1c230a85c410a4b71ab2d6ae9758bc0aba02c52ba1493eacbf61a6881c8c0b88f45cc43188a4552401028a6ae27a846a3308c6a330b834e544322b8271b244579c56230701c3613d756e071381fae7409a43451219840e692b0bc8c7c070dc8c5e168e2c9c2330d3845c8203e6d2fdb2d5656220bc7c169b3703065074303464822930419abf0aac3e1947d0c151914a380a292183e0736956e68e8523896f)
(k 9 17 0x2982ff1bb4ad47117eea5f95c453a93988719b4179082ab69471b2540f93fac340d9549e1f7913e54957f1e5249c328f81c168e32348820d75511d4aa49086242144904a6e207c643ff0161f1928d78940102f337f4198c64aa6e0506e05510d88d05e4199a45917df9062465c48054400e2fd1f5ac482c07eb0dc02a2328eee00360a072b7107ea15a41b55dfcd812da41fae2130b036ab1305afc7c304140284c1fb36022f04c451b5a83892221fb3865228287f1194c044c237e0b814cc098340a36331561371235aa140ab3f456d216ee0a8662841466bf127f42b781b60828ea7700aee263e33066b542b483334eca15bc3e0e12b38de19ad704771f2d50a2334ba84c2d1d0c129183426371be429086191f428825e27c7c5e4a6f915482260c9b83f0510bac2e1184c6e4a3620864171b6d0b094da55a6cdc4267330c29519828446e5a8a1209fece6461512e461495888e61132b38826e00aee730b19ccc413737c9284241198a48e149585c0587c8c662b1b6d6f03))))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000050040008004000000000000000000000000001, 0x140000004055d5548050414110000000000000000000) :=
(br 64
(k 8 16 0x32714996e565e7315c321d0c433363b9bc85240152cbdac3d160bd2282958d46316a8826330fc152cbc4b752744b3ffb38d3715c89405495d0cc46119a5646901434261711ba85827af4f85c2505d1aee5e72866c82d5709fe371d19eb286820c4cff3f36964be6b0f10c1eaa1048608a5dea886f068754c43234de371d06858920f03b181883d25b444652e9a208742601ceee526a144e630894d241ad3ea6332b2f0f04e11490492f53599db5)
(br 92
(k 9 20 0x1c961fc1f298e66de49fa579147f510580e0bbb8b01e09b24c6eda61398506b11883cd6176f5ba7e920fc64f21f85f2270c8be6cd6fe9a0781c16655fbb8013587e881fd73917653a1585c66e30a4d22085e25242608a6202835ad62d3490075d05b3c4ee404010836b188098d26757c299a472264a0b32b010e8d41ed22fdf87f0f7771623011307fbb0bc4d526514938ae329b2020f9b0012d773f83d9c3f83cbad2a20089b5a7c1402bb84c940e83d2c36130041e13230b0a1208299c52077721710147b2a8f8ee7500ce84e0d0c83f9ee2029dd9d6603a1eee132ed7202fe139241e190e88d6a2501e3f2f80a6858011a8157c4a008cd34a45f1dc0d1184c04955213879cc68531b2b8d4353314c4c130706a5e1300ae57c5e82acc3fde09d7a57055987c15836a5fe0c29188208296c684c1e3f8a5ae442e06404a9099697dbe139dc025f3a906feb34b17c329f070b59)
(k 9 22 0x44966333e087c5e1495944141d3302db4e3130ba0b130c60e05cd994223a851915d8661cfdb9a6bf14c220a62963732f8351913b6a4c290896733681472d61e750644901a3225970c4aa497f05fa1f60a241775428d820a8b04bdd2751360b13289983fc976253f939744c92379a08435422312e4fe9cc8c2eeadef21f884ca3f975ce321c9743f45311066d2f8525e9b77cbe9232460c4fc465f2b0b849450088c1f91fcadac3c070665231045e5d410bc96592231b45d08b98492fa99742221073f8c86d191f988dc125a25e372c97d2dac3c7414b988cb2410b24e29844645f3d9284a7b2fabca7441907e62ed01cfe1119105dba6297306564495f0f186322497c5336031a9a12434560682d19288a6344a4102e1d755fbcb78a61187edd4b8d944824baef9c272ba2bc89b6d3a678e4520098cc424964260987f4bfadb03b64db3e1199cae51035678fa9b182689338cd2c2236908165d08838c99209809b4114030a922f4b004e5ac3c5fa15e51a9d0042f0b33800a4b68e4cc0e8d0f1b4d2896f8bb5177962f008498a42e7c330a8914c2224e1524840119b5862248c802d69f17d3e174497821cb1ae1496db6a8b77)))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000010040008004000001000000000000000000001, 0x140014445055d5548050414150410000000000000000) :=
(br 184
(k 8 17 0x4900c9e370a5ec247e288a5ac4f25034640cab8a46c0cbde68ab1991544234f195ca333a99c75531a45652158451a0d749d446a23e148ba7a28a043e293de89c96e0b1a4ac120e3481306b48f93c1ee0ba4bc642b82ca2311e4ea3146d18a584290983fc1f2b234563a9fd88da39120d1d84f01835746a035d4356709084062b1103446a6018ac1a230b024228901834e45d18606531709f22b81aa22e0881e25cc666900b4602048449e1a93cbf65e47814a6332b1b470052b068f82c79630028e094f09e238d670894892591296225ed4681a298029ee617ed060b2b944bc318447c161793c1cac2e8f81d020b23473d0a44f230c3ae630881d0641818ecac1aaa398b21b01d8c6e1a2f196f)
(br 44
(k 9 18 0x234051ca28725a1115d8233058c12ba2ccaa704b187e4716add14223ace338560b60a59745a4988f088f2fc69e4270caccd81211229b9c6d30b5ceab33c69e4048448c562709ac84e1108c5a8b10ae635cc7c1685c231a2b2c99c112a635cc6c0d5c966396103d366e0bd0c19582092f42918ac3c39219d8f93c2fec16860244e69428f87ac82e23253049e0dfc41a292186c2e04b3b84e4d7057afe20d33cafbb90354609693a8f8160d7084c9601f722b0896e7b2e8941a2bd727e85fa0ac46f6d2751f590bc860d1588d86113aafa39821d8fef47b5f0629b1284c5f17c647e25068f9ce451f8df6ab4b2f2a44a368609a38230985fa8ecd026d20ac903e1ff54c225e0b8da18bf66735917c2e898b8d010ec2e0d238e503cb42f908a193c7a088ec8a4f1701e86831d9588e1a3e18c3ab219a3cee6c2f91c44363316858b72fd83bc228e3b2f3493c7c821df095834650ac3c7646020d446171b85a310bd7bc804792c8ac391d4783e0bcd4707b98f20d0b89fe1d002120595c0d738fac81abe8eea5c85abe3190c9e1c96c79063f1db64475f75023a98edc83a07a3c7b9862b714c52c62dd1d3c39a390c462f0c8888e190f598d6f)
(br 16
(k 9 19 0x36737293d2446030c2a3068fc61069c85715b0806aa135f02e135709fe4e0d8d2f430564e032299c190199c09d300ba72289c6aa813918cc52032d14c42633f0f71a291905292121480c4946826321698e9cf2f6178428b2b8a426d23490fac10a4bc93f5842f3380da619048292d04452331aaa3e68ae4ae31358d71a6e538e469e72051431170440256008adac17448e72282c4d1316438d1b0f17fa6ff88c490183794398c4071a008d4eb0f3ac69398ef4584331a8d93d24494327f8898d1e5961587a3417b0852351b27e82b06e89e4040117a7a490cdf21a2008fa6c16928d37fc465e1ff9a2e6eade4d82c22c10245a110b412c6ce358451a31450e7165f4d9e40c16b4e3c2f5cd1ea61105c6aecf2aa358f63147c69e4dc0ed24063993f79c0517d54365ab705a116700e6782850b05a095f2b0cb038d2484fec780cea794f816f1d122a61d48cc203113be9c551e8a40711e07490ce35bcc434178043c07fb0cca45589026291493a8278f8753692520f81d1152c3c265e0e84c023686030907d4e5d059cc1b2e9980e84c1ec425663200a8a010f2781a13030badf0d93c144b2293e8d244b098261967a9c2c0505a6ca634018d93e05ad648d089249e031ca368d1e97866350193fc59431ce02968455c674d90e041486c82926a0b1d0148f47cf2560d6f09a2c2b4d99c1a868d0125)
(br 198
(br 164
(k 7 13 0xd542434724adc04544860897ed1c08b38e82c56370320c6a1a9c80656232d144036714456e91a88c7c473c9ca786255218861a1705e9b03f4d20b431305c6a1785c2669433b2049e47f954313cbd9c88b178980c0fd8d01)
(k 9 18 0x13916c4070c8c4011ab58d68a088de0f3d85c35413260c9c016b22d18d87b6f86401159f802a7172722846136b11e1f229f98b08317b0e8a4a73c857010245c521d1ba304e1f090f45c4d81c361f0f136139102209c8d41700bcb7a788a310c9e4008cabc8a0cb583201845ae1e0c809c8ae26116c4c409804ffe7b1f6103b1613372782d04879e401bc8342183c32ae2906dc8081f1e69e8aaaf8030b4188479399b8ce072f81470974f2e65f1f6117d1eaa51a3c052b3484c551c80c26f23628d1e0647a7816392ebc8068f5f28c4f228c4ca831f0589ef203af97ec1b1b8c262b90dc8f249841d7c478b97d72794f1d0734797e043e9e462781c1602af9e46502844035f09de5063e56de8e1ac1fec703da6475dd3886030d00cbe0f0044c37e924323506b4426c469bc9ecbeb12488e4e17d1dad845f03e0f99d761e8e0084e044909e484988557b068064930938d6453d48261490aa125f138374ebc6f4783092a32e8444930915761e8e08ec2deaf2280c8f3caed8f4e4e768be62d153d88861a2eb2168442e17818320985c9c8e11a2dce131f6100347171b00e2d1301aa87eed4784f4e3123876aa3a1d984461709a3c8a6e17f5a23f3455e76238c63c475f2482239819866b06238470fb08740451c0c6a361ea7a49463f5f170be9e2f088b427a9d1c5c17f7648e7310c191b78a7270a627725f148326b85c6c0e23f44e5f14b08260d1ad7d550c041793c741e0106803470083426be29c3130a9dbd1c020d17598d))
(k 8 16 0x17865492f90d1c09fa6947978df6896111d62911c9b81617e88e02049b8ca3eaf551a62c2f80a6c473056619d749abc6fc826473ff8fb09468b114ac39130ac26738f548da48781095dcfa2e603f4bc12a48ed1e5f3048f1d97a19186251068b41203d67ae4780bae07089ae11a31f0c482111b27a495b78e6699b86c1311886a601c5a658fc10fc8e163988978c3cd125864d986cee712233350c10b981b78ae27608bea74721808891f8642e1e0d8b8d093964305c7a0d0f8ac2b6f0c66714e8e7b090c83f44923b78144717e8781a09ffc61213432f0ac2b2bb35bdcd640b42b2c5573012930c9780d86733702c85165a24317e87846c36892512e5cb092470f73214564714566110782536b25f036f1d)))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000010040008004000001000000000000000000001, 0x140004445055d5548050414150410000000000000000) :=
(br 156
(k 9 18 0x10a4c01c16911636bf03fa50c190aed32e4574965ca1447a9b2fcd0bd46271167e34a4de81f1c9882de419552ca18e178f38211f7086e0f5602a6ca2373a4b2731faf229be0b41f23ee1144d62d0b42c052dc04c7cfe237cae664b03a4c0743ab0e44d81cff2e949b9b76bc6b1f824b20746a297879d44c610d8593082cbfd018793c02d19f938f4273d8854e313d4627a122e31827613f0730f2f2d086df0559b584b008bfb2e8fc7c6e0194c5e16070901402e1058ddac2a8243cb75c1380607f12285c0f2118849425a01a844207558b77cc6221bace4cac3502872aa1eac8592f2342639550113c17daa8aa6a310b8063b3725c550324892b26387243310c58eabae02f21a10b36670cac8ce39550938d6722a58d6190328367612af08630cac9c2aa6a47954b2161c964126e23ce6550f1b844068fe3ce62d352c81a13ca4ba533a9a81222a2038dcac07968440ee90b6f1d)
closed0_29)

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000010040008004000000000010000000000000001, 0x140000404055d5548050415110400000000000000000) :=
(br 68
(k 8 15 0x2a01416d903d136826479dc54670781a7611031d22303f640c2a207a42dbd542300d5419818fceace074260601918eb3a11ca8287500cea76862e1d88cea2042ff6a847ee4b3b0585c0c440b0ac1fd172c2be3a170f1f01211129048a758ee1e0d11ec81a74dc290781e511f1b8521a078dc1a2e130dc4a3b93fcde0fa8817029bed26029fc08eb99c217f8326e2a8dc942b75947640e88cdd2a269f03a0669915b26e490fb5)
(br 78
(k 8 16 0xb8147c5e0c81a050ca3eca54309441fb5f964f53635545366a03224063e260b88db24fd9dc26bb0c6261dc1fdcb018332d4fb785a110380c276f612b2f0f00ba2d94a91c2f498ac662301898472b1fed76131dd2a5e1eaa075a232254a8a60f0bc1e3509631b206223443a9302c440c198c8141ac69608c561131878341c1e98826030946806d695450ada263258a9b81f292a8646e933ac52050a494eb2a02894491046fa21fd125dc74290ca541f1d03a882d1185fa0fd8bc3a6db90f3b05ca2178dc52562128452237785)
(br 115
(k 8 14 0x8a0931810a54542216731587c5e6393054ce212298ccc4130914ea228e41609318ae6337d8781c0244b97a63a4a8128a1d9b132e42f94f8616531e3874211985c3ab9c11d80b0bb4506b9bd1dca82a231dc46661d3185d64771198c2ae20542726d5022963e0e8555c9f0ab041a110b04cc702322bcde710f05d04ba6084caa41df204565d1d02c1e41579b0ae6f8be5021e054503)
(br 157
(k 8 16 0xbc1f25942092f05238e12b9bec1d6f0acae3e6d1d859421514c12290f9580ff2e85e8a960881d1a0399cd4a61bc8c1aea762587446693644a811481e3540a4c1a4b15cca0d8517f8a87f6168603f024b17847cc099c74644a6b0685a6b17adc21a068c592d5b86827538781e8125c28a82907ade04ce5bab8e8280e068b59c16bd8942a05068a422163b9104416da0c147129184a2a1486858169b672dc1605810162a47068935b918c41a2b1f4b090302a160bfc5e890787245151a446150b430a4ca57498ae0d0a81e071f4b0721ece06174430b0a95c2f4b0f10c14accc12d0c3a16411c536560454b07f4eee25e12d025d97ce3e22fa2a55725e461e1748a01f642d0c3da1978ae7502c0c7c1bed36432f2b0501e933a978740b433513)
(br 104
(k 7 14 0x72e80f1140e8603d712a9f01aca0cd8f70f06ff7986fc3c4a0701e120789434b06b8677039ee77890ba0a06a24d91c530ba180c0a0292c08a10b55d261e252381e7a030b04ff090721e5f9a80fbb1cc497802d2c0e0496979243c49398740f9b3523144c22d1cc5d2a06250bc1ad3a6c0ffc4695030b4485e5611c8b4e968601a8821233d051f)
(br 178
(k 8 15 0x13b7c96a60a0a99866ae932f04722451a842cf8b55c6fc9bec6aa611c25525309742532f3a8f85e08cac961f532515c851f039d42c0342b3a232f144454b1a856231f09058a42b0592c2a4a6686398a25d2fc8825e40944ba53148f8469607c14ae2f4981c520f8926703825826d12b2958472f1503e151782868585207a38c40910c3d2e05d93999818c70702894829b0d50a090a8ce0b030c6153502ab90a751783a18d1bb1ecae8113a180c090aa491c23979e61589fef385031f0f17)
(k 9 17 0x26c6719aba4c02a6aa29b088ac0aa60ac0a390d40a2a075133072533302e2153573d430be151982a16230f0381e2103c8e2f8e0cc3c165a0aa54460a060f56e1fc980a6686354b274de19a4cde5e49022a107aec76468d076227700a6a07c9a7d4233232f0be71051abaa188e3109fb953891c921e058ec223242ab8969f288ba490f0299cb70cab8e8199e430b423da248160c211485e0a8a142125d1122846032d0b2b00c1681ca80a6ab30d0ae0a111889105af878ae0281ee60d0e81a88227a2e2485e1617b390a3b0e8b41795cc6114f9aa4c8c1c8380ac62d3300a2d33149ea186704879946d4710c7604612b728e0bd8b867eb118e926338e969362b89c5c3a2905030be23468665e0395dd50c1107b1c0a5d1181a580b8bed8e2d030ae1e6605124066d11a5817d879458e0e0cc961e17932b611f01fe270e822051f044120d0a9c81fb158342387445bca43b045ba67953291c08aaca6ce028a44616de820e95c565107a5a6307483471485295d346b640c7c42c1bbc632ad2d1a7a412f0ae20f4654825e364ec10bb462bab76f2ddde2750c683a10eebb93e4f826f52aca3e0183ff6f0b11006a6290531a83c3072ae3f770582f570193f260b1107e8ff0ec220ecbddf5c1f90f42d0497d4a55942ace189bc40845422dc32f0cd022315354325)))))))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000010040008004000000040000000000000000001, 0x140000404055d5548050415110410000000000000000) :=
(br 68
(k 7 13 0x548d3086c1cd214807ca98a66c05015541c6e689b452220613c6e33cb1e7645311b652fc2931448200bc29b970ee681a14040e978b431cdc5d2f1d330b8667e1f8660bc209cd80e42a49a46c3c1f8cdbc199546e3a074ecda37149587b38032b4981e650899f84098e80cae25aa82603012f0ffc86005030aeaaa82a9d8797b781e6f0b854226e0bc3c3a151b0b)
(br 60
(k 7 14 0x2eb0c328d4bc0e1ffb0cec254701f050391d7f120380a3e209282e3fb014bceddcea01601c12895c051b49658dc0f88c14020253ea60ae923e372321858e85321822072f0d8282c3f0117044ee0736a8c36cb21003845cee9532f14936360a1ac147f666d2b0f)
(br 112
(k 9 18 0x1a606875e79007861f490de86cbdd1bc05a7c7e06cb07d27976d7c075d25ea62300899a5e605c9203124ad7c2bf334c86261a47c2637249126f1b1360509e1b94165eee65819bd87416472f00c2609bd8a4051be4268eaa7284c1339375f00e6ed200c740e818bd85276c1f82dea292388626018041fb21f2af87f7340bc02b295890012ca9978dc462c7453e1910c432b122607c0e3f0dc48265fe66fbb2ed96074cc0449378aa1b87f73446060df2c4cc10d81c56048fc261fd66c4b6811430aaed4eb4c2669ddb09a74f1e2edba5781c233a5e03008aa031bd4ca8aa3736c5184c242ab0bd85a453100c5ad6ee17e1806bd7c1b0c8dc27cb4d8411a91b6a353b4c22c31e3380ac23f950b52a2a8fc26c3315fb90dcaad318886170988e55e42d0b426be1b81b69d809893787c0e039bc0406658040344dc812551b958aa2d219144c09accbc6ed69f5f3044e4f81b686d2fb6c1300bd884245c6d014362f2b03348af979b4362e8e0188e632cb44065fa705c5e89118dd9)
(k 9 18 0x1b1c89e392986c1b298c87f52e0aa825e231588e3f1b06e2fd190b14c664f1955444814a64e6d1f8d8a6233aa5556328e41653551914c7a0f4377e3a763e0fa8823c12b874691783f46512d043e1907e3ad51d8d8aefe6c59a981fa17e8ad1210a3d2e0a109b8e1751b924bf2287fe2489e052b8914d2639cb118089b0d808dc2de41183d252bf4f25927a241fa021188417963bc72021c8283e337e3a1123653794bb341d449447c1f75b04a2cb1083621cd1182a3bb80a0b039ad3e3f384ae1f02c35362b8969e550fbb82a7507d2c460f9982c7e021087c44a43d41d845d148e407615184c2f6585896da3f01278796531a7c0e099c9b4dc46a5c9214809bd840114a4ca667a3172026f55b31bc520b111911f2c30bf40fd658330d4d87c66828fd1c0d1907e0705410348207216f5103053465507eeb0625328290331ef8aa6500d066c9d0fc03df1f0a86636162340d7e02c7d7e2f27c5e42be69124ca8d4d8ca5f019542cec441f0c4aa76690d8383f2d2b91c2b81f21d03255f85a0d3a9248d0694824ec3f631245228866e703e4742e061fecbe4915054122d639b08fb24491c942b9d4b4ec224761a1d2f0acd9a82a4710835213b348882a492380d392e998fc5d21164aa47108ff94332a8668d088fc6c191889c7e427669070f63b1ffc0c030aab8ae6a07caa41329d854d2220e9543669070b6f43))))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000010040008004000100000000000000000000001, 0x140000404055d5548050415150510000000000000000) :=
(br 157
(k 9 17 0x1c8a41a1b1681c530688c8d2b8a41a36a11f2845d0486c82b79b1045720b3a6c570bfe85dc2d1486c3c07c8747608c1f2ee0f5f9522db95b8f815238083c273b074b12c3e03fd5c41078d802070ac88571d4515d1cac1da544689409d49cca4080c9623704c1594a93f41c712099409079b20496cd03bbfe907f52a2986c960feee8fb0c3c1d938129681097825d0705f4b0d894e276bb9b0022f07f5023e1e3a07675028080c9c1e0705e0f0511abbb83607d3641010383e0a5e562616e4b02ea808e200c8c567f0f03f6143b0ac76130f2ddd5dc1583614260e07b2802819d48d6eeb1e82d051d8242b035ba9809153ac0b780a069dc018a5c4fe0da9098480f1f03c182080938142a4a11a71338081754de85018028d5c9e44a4600475fcec6c03e41a4132e18ac5fe161582c3b12bba8401a586c1d3f92c2c3ca1353283e0f258de2f974fe76391d0733)
(br 164
(k 9 17 0x7c8daa06573bc7a20cd9781979d56062b168f82c742d0a8030d8584e65158f948065586c761d0985a08b7098f8551ddc0fcec26032f0bd0a3f04d2c2f2b40812135580c56811d1f0770a13009cf3b238e858051f0f48e2d208597a2e07d027e51238483d238a4dfd1f3490a23649aca60928859822e23a09c8d87e0143e712f0eca8968200c7ca4161f8365341149ccd8085edd4691c14c491d8c0d979d82605a147cde298d809a81a0f71a36811780c74090a8582a71208f51224804a4518e8342a8e0e91e343b9c56e02033b050047e009c42a5e6a0a98c033b848a4841456e0a0ba708e7e17db2542490a8485e508080a0663391703f1d1e805bc5314884063ecace27ca6a15727d425d4b0b43b1b2b37c3d570e4ae768d23a880627cbc9f5d42adc7cce1947a531f4199ddc840300ecc4a80614011d238f85fe1185fa0e80f5502471b0b11)
(br 178
(k 9 18 0x95ca23540a866c2257a03022b3052c1c4b4d8d6cc00c3c03360701c1129cd9580e63228f4ef414b0500b364d84b04a6350140e962b3302fd0f3a9dcab0c6aeab0f3b8f46b52ce0046a1d068385777b30775100875361217e1d2b6f8366c0e67831ac8e290360d5c141d098a90380614261d0900ab32306c1858b94d88c161e35331453635144220e81338470906858b8d80b8acbc3a1e8d3a804160c65e1e666f87a0a33c300c0fd5f813120780407bd8c84a87ee9be037700e7c1a1de24368e5ec08480fdf002778947006069d865e004968109059fc740180a9898f82a2303c56812397805bc530188ca2288342446a98252c091a95c565301c06ee264d94c56660a92c12220494c0958a7c04d1ae5144b15b1828b90e919d423030b11c1a311711c1653149d42e35331f5f)
(br 87
(k 9 19 0x3da4c69f0044c3f0b8157a0294621110342e16077703a0b6128ddc4c1e538023ff834ed07524e02a0da2310b8fd3a0040a063507898a6511e814ce0e85da4028fc042217773b0530a1d055a42e1300a46071a85cec2ce420938c405024044e351307a28770987841051f8084dc291834262ac0a023a160083d15ac0085c22a30d402f604674c3064e09cc20a356b31c8217189cb790a53a7426089891476197702a130b0283fcb344f5285149f808621947835bc07b4892670143e0d0ab79787427066f46f02958599f9d82c750a1501b9074d62d0b81a171a9381e67089883d1307a26a94e93826850f988087b130b9cbcbf80e5e624062685470fc130281fe55d91c742a04f0cd2359595ddc29024c5fc0403d1c4d144202a1413728480323648b4fe3f8695e2af6160253e6ba905f91354bcb241b061143c6a1114f52bb013b10a1604c13663ce48473c849c8ec040b11012026a00cfe110abb88e7b538a476020a0467a41f10c8ac0fc8e5e41b07460f41476a0c27358248e3fd1479780c3c27239ac6b7708c2f0eb944de4042ac20052306c1bb4048a8342f0e75c4548d7a97b0b91c1667e05d59d389d808eade318042e6730cce013781e6a0094466210347a1fd4999c32eefe0f80f99b0b8847e6707c154c070c602771f01ecc1f3500e3539259999c4382109a51e770088978061a9999c0a02822395eecc18de49238b8e2010bce8ce053b238d)
(k 9 20 0x4201099194c17db042666199a80e531a8be238542eb35311b3821670395ab8350381e9d055100f5355828420e5601c264edf0c884ce6c5fb344c1d84d4c12661fb391e0e498cddc070ce0777099facc1305014b046131537e138d8f4183f029149c925f2b83f09df95cb40529868640d38b3d621244a38083f84e34171e0317c26230182623bb011d00a0f2f03c0a9604c0602452b096bf9018be0a6603c0c5e4200d3abf230b03a235f82b380a0b338b91a172342f7e08c2c8a314685d7c45dc0e809d4058bc021e75bf02d062f08e2d0b77255cabf010047e171aa2afc29628d0cc058ae44146a5a019d45e2491cd51402918f52a3363006ee02aea84440e8ac157e02de3f812021599884091260d1a0a0144e094b09d44e40c8241a4193e780183b70b1dc490145004090682884a7b767012274b0641609e24fc06cc2b2fa344209c92462b0b0c8885cec058bfd361587e1602339a84419838447e0f17234f6090a41251470510a089585c3a063d05c46055301ccc840383a961e0b018532f0e87f8e178770404f5078059400979d4d40b24ca602352d03c771e979d4951d00d1c144c7f0094cd51c8184653950b4a411ca8130f791497c24048085c6a00424652d0f074a5ec5f4900412792f988f61984c067f0081d2c536700c262321088c708f9f3c09b70b193b611f)))))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000010040008004000000000000000000000000001, 0x140000404055d5548050515150510000000000000000) :=
(br 90
(br 144
(k 8 17 0x226e4550d8df61c8647c551bbdc37c206c962e867844cce0f99c4df878a2c10a21a1605999ba2ec795617ea3fa4ea4208802567906b051adc804f3d21ede0610d96916fc0051a5f7e0fd88d2fbb893c80c3c7917cf20d8a6045e06de10207338ac6cab27f8bdbc269210babb872df8957c36810bc0259b951e009ca04da730bf44c3c061ac8ad35f5d9b4f2288ac66288ac675633a6e040dbc0086d0289133780ddc17a04eede0d81fa2f3989ba877014bc1f816f2244d2474210c80a2de9dbc0e011b16e0717f5bd2ea201402de95291b60103b78e85fbf3685fd1880a0281af9b6e5760644e6bb9010f85)
(br 60
(k 8 15 0x1d3607d2d4c52350d8bf2f944bc3e1b14d422d1ad844e179251c521209c445a33ec1c591b8ac886a930a8b858a9491b91496151242a36420860dda590141636cb6d182da1ac2a19b95f06ce452020f8bc2f7702ca48d8dc3c0f058acea219503d1c1107ca24103d241f475f6fc31440fb99082c95145272e02770ee8200416de5202ddc416f1b014822928a3e18166f9250c36fab0383e42049044a470b00a0b08804941e362e304140d89484963e1286c6e37c9d52616378590f0b2b6d03)
(k 9 20 0xbe510af0481352f0d8a4152386c470927c8e7207d457e3a1783e36ee2b854accc370887c845715cac04da0e4bf7e07eb2c0e511465405b96fc1fc9cd02576b12c470b398163e30c02aa73259642feee06270405b2c5f20f9681607c157f701f04b98e6fc0e0b1b1c289cb5111257cb5cb7e6c3c74e581500ac8a25e21890f4a77e1b8857e53810bc360ddf8842c2b82c9cf6aa22536029f03f49232978847c0f81c39108fe46c1ee91bece30042a36f18fe4d3058540ae20847d03137ecb00e730787ec0fd514702a730fd9cf963ff773a84a234f23c967cefcea897306c121f05fa7581bb38807edd80a07e806fc734480fd39dfb0821bf1f18c8a39059b8732f07d95543c890580f91082c0105dfd589e891d41f7f02ee3a2636b2c0d83ddd1c3ff4a84f03f41f960fd81328e581fa0f730fe4740c0e8ae04a21b037e77e1a98ca63e6d0bc3a6505e736951159986a0e87c07efcbfb2f332d0bc2a1f1103ad20e493685822425bb041e1d15607c9281b254a83cbd2ea20d9441a3e0e4ba3a4f014022e97c754407ae8a4ac97753308ea22903e8e3733904524a0c83d7c671587c1fc9cc75b484553ab2c4a27f84ffab2ac8217d834845661a6c360d884560fe92f0b036f)))
(k 8 17 0x97170712816221c84c0adbfde5c16026181cce3b11c4705e6b641986151408aee4742e76de1e3380d6f279081260944342c03e7805067e13191448101544ee42299f822560687e289584a1ade16134116eae5103482510485c1e154b828376f2106e553b1045c2a16158122b46875bc4717e8071b9d86998661988416050790500d381fe39416f2509ffcd131b1ee5f0f19aee0fd959d43a139f03b1b03828631f1b95c1f813addc8420cd958ea1d8eb861a068af86249d8b82723b0c3c8256160d9cc16c33b8a62b0e8420577110a63a0d012585))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000010040008004000000000000000000000000001, 0x40000000055d5548000000000000000000000000000) :=
(br 102
(br 100
(k 8 16 0x3321c16ae071a49520994dae24701c3722c7f5556b50b19d288b53338195a425290ee6295a49fab52956e050140ea5018bfe8a2dd720a4d34052693e8b6d01605732ba2cee4a03f52e0b3680c3d894066d05c971014da4d09fa1f26dcad99a9f5f9897229495733a667590c36a5296acda1ed682d22e4ae42c070f322d98c79209283fe074a80ddca308def5350e6d2ff842610dab4ae87974711c71b6cbabda24a061e42664470da124779a5172e445cbae42cad3315ec50183c245c092e45ada4babce20f835681f95ca19590e0189f68721f5d26ad2b1ce6535fc670da7d8a774580a4d182e68b3b95e2521b4cf8934d0d89dacef139ec66642e4b8930dade5c0c4a9d478d)
(br 168
closed0_0
(br 150
(k 8 19 0x462c83ed4ade9a319fc0852464563f3f85c1fa4964c4d62ffa68785c964644a378cc1e7e9b1a08d4ade19066365c29a49fc4c6d022572fd86e8b749182e88c5d4693fd251637dd1d4d08d0c1f36a752e77a52941e5288f2c4c2eb6098264d7f6982b09bfb4cb4014952f5ed6059749a3109cf802c2974265617a50941fb0e93516478a24d4a528fed34860d4362b1192a5c9715a9446161726e2821bc92eaa41051e432593f9acdc4df586c32f5b2c75160e260984407218c46a7e258d294464d6184c25775b99225166703e05f29b1149231585dbc2c86adf0fd29199d5e175b0ac2e08464d6461e4308aae2612a94137fc508c86331f85c26119987)
(br 80
(k 9 19 0x33b142981f61e9235026a62a0a9481b299f9b40f132d09a2e0f10c4d21894841a86442b701dcb5b36acc1485b984a690c8d24b12844e0d87a6573094d04ea22e05ff4bb2424bbce170bfec951176cc844d0789cb11099ca297b325cb24d07b9c88a8883388c441e2a2b1b9122b3f244860f052a1298b6447e2a2b0b03c2a2b330169a950548a6e2602227515ba3a6c7e0899ca62a2eae248dcce410ab1426ad4f02c3a4d0a98207d972150c859b8da36d688827238885d11211f809139bc446e2b0b1709818384cbdf5b409ab98dc5082c6ee607d9c96e331096ecc4081f6429b328f86e5b6d04617eda2595b35151b42303ec8e5b5906e3523791725c2a06132145989224b2da09a5c2a8e9dc5a5166d61116adc39598a265973490c06121585612b717368510f9a9f8cc3533ad803128552e6e27321fa44121455c5a6a2690d2e2210c44e6670793aaf9119f3a64112780c74572b20d5a9901f94d0f15d4a094c9a8b84c9e4bb173597c5017188ce6d4e1226b843d8e59b59b8ae2785f21fd9b81f06262693cb71f80c5d3229675760fc51584c27a96ec1d19376d7f)
(br 86
(k 9 18 0x2ad348c17159b4208b99c564fd0afa40c491b44206ee2681f1a81d020b66a6a383e51458ac0c1f6036cd03f42c0d121a45657891f1a4420b0718c8a250b2d2bf89019b8981fdad5341b0f8db3e4327d946f089940bc6d213c7727dac9e4923b9737e69e30dc378329c3e2527954650293c1ce137d720a689a76641a8b86fa6a742c8c05c2d56214de904c1365208266d23a5c1c2344b7aa8738df607e85fa8fb4496f56254d0634d01bd8b8185dc0c144c5c89473a48949fa9a13994e8f8170880c2a8edf0c7c65ac480c4d7e029ac22190a9455cdd6c164542e251f8b5a4058ac3e4a312905d129911f256129647c13329146aaa09a79382b75ad42c26ae04f04ae348260507f9b85c691f27a38171893c943e42378541515d672d3a05cdddc0987d652fd207c5c272ab6014944f1ba2c5c690589c8e132b0b7961b8144eee29590dc8f3a05a5c27320dc37792509cab6e28398f82d7e4f0d828dc3102cba4f2aa9c1409189acae6e53a4bb82e370adb42177338181f6087767310617d371aca5c4c051bb6e293237357f)
closed0_1)))))
(br 172
(br 152
closed0_2
(br 150
(k 9 21 0x23f5464d197b7a8b6221c4bd8abe4f807d8ff462490cd0c9f24c28be370890ed419498b4629aea4f86486973885a0898a4ad80a4f82cca0527e15ecae029e4336a4fa6e2cc8ca11017d4f63ca7c926d1f4669e1119230fef60091a64be4c84d1e98a4aecb61c36ada6493279197c26b3441389aa4e642316e641e920297d2e0f38a451458989ed224507324e226e288d3e7c84588cc6418a68f40fb4b90c32920467497045629103ed342d03ed0d256c03ada325548895343fd87b913cca2e81f4642b93d8caf55c8ca458748954b4ac831697c2997422922a915225a560083c861b43dc6439f231925a4b6e171f43148954725a713f8df03ed62a30ca485f95e8c40e190d4aa392d07586757f8712472555b4d14642052689f2392ec91250d4c47f4d2dc50d00d3f85c4a920bf6927f348fe6942958761cbb3c835c42538cca1842c198874325f0b878ca7521a1c1e01b500fb309152e1907808560f0bbf8b45dc38e806ac4c45a2517e4327949994d3f)
(br 142
closed0_3
(br 156
closed0_4
(br 168
closed0_5
(br 88
closed0_6
(br 94
closed0_7
(br 178
closed0_8
(br 100
(k 8 15 0x9f79a1c5e8505e4ebfb52682207228b8ec1f2e53e1f27f84e2e3c978782a89e5a9f2b9b0785d044d66824216fa2c0c5e9d439063305d58b99884a7c1e56129e45c6c17c776fcf8ca2e5e2e4bf8c573a3b008f21e861690e1212b3a8701ad8e4cc035696c5e9a254363718c1ac4ea9736a1c870921191cc10cbcbfb0e3455a0b268bfaf10d929e4ec02031341e9792bc73a4a887437082c7b52793b35486020305f2410169c33b11b270d)
(br 154
(k 8 14 0x25278642d0b63a4f1b82c65278046e27bc925bc640c06ba8ec5a27248023708a78924a00ca6626f9bf4c9068b44eaa1d88cdc6401929629e189ba0a691617f8dc796102fdb9668184d01ad89f23f0ba48794e111945fd71bc03058d5763a0d5506a0123f52674008e9b8c80ff538441889c1c222d610660e4d1184612a708832092699c2c043c2a9240233330e118143708822423f024820a198dcac3f208b8182e07f8341bc06babf05ccef8114f1764c6e3525c06053419da85c46730080c3c7702c042b118dc220b0b81902170e835be9a0385c222d0f016021199871b)
(br 112
(k 9 19 0x27c622224c256e4e0064e12193cec53e312f8e827c8fd8ecf27588c4ac1d81ac4722e008322d0beea49223b0c854f10b94eb53919433d53c9d93872271dae42791f509c76b96a839155f050544da0ccab9bd1da7c2a4eb6198145a390e53476190d40695270b462170a8046726ae0061617199de17050460c9cbe090136e049185e47645b1d80c5a9f2dc4eb3914abd8067958ae4d92542476190ed3e4e39230b80913918b4069a328742e16c8804bab131002791e40d3e4e4f812be0126d88657ab1c0c9b225609c42466b845623f2b491f6105402cf176b92f8a85f9f1d85c4606ad5aca8069f63846441dfa9ece4024a6423b0300612660126a29b8f22282a4411324089da0c8c642a0451416e41223ca3b73c918acc9188488a0a788c60c9c3099a440a599af6e15091682a2da7024075981585922d1f02a12bd539b84e72f6aa0a8df03210122208d98143b410c29d0915006c2331d8b88203f601a34f849193902f55c8760931134767927450fcf3230b80ab353bd8ece47b7396e150cc0685c14995c8c07c25340a56aa36198040088a01095b8b4ccc33f109889a0b0e69a0b07016210916d08ba090b41609012992c4900a29995801348c83e774a88a5f4a8392c220b0beac240919b1e44112123003b0a8c229a922e0c833726797472f6138bf213b288a2a9886b566732a694203bd8442c339994c4611039b848536088a0e1257159424d19a88445c270dc160e112115a0707f5ae9d3302709058e9a832b31e81c3653393f1587)
closed0_9)))))))))))
(br 100
(br 142
(k 9 19 0x168d842ab4b40a186725999f41b199f5ac71198b0b4c6b61ac527fa912d683b873e8d55a010f866178cca7ce160ec2c66053e8180133d580c96c634b1caf3c9da0ce2057f0430e0b2e85a02d5b885a1fea47ac70b1fcfa2100d8c7c2d0498d2eb4054f31c167d16824e247070b47682361a1ed935225094368f22a3803d491f1c821a57bf81a7f79170362135842e6adb9128a731928e40d929fe0c578b71b728f311c60300929fe8c033f8e402213aa1de48e1a3c8b8630b8ecaa4a8f0908e4a093faca4d343ab496c3a9fc0a4d1b15689691f0d11c5c633f8046917870fe750d0b8531687adc51c4239c6ad8cd73a81506717f066051dbf98c12471b01f91d9fde45d934a00c030e004063b2c9c61cc4613d98c0e2db4aa28b75dce3c05318962552ab49b92010bd184a71b1090021b0192801928db18685afe06d4a0183d64f25a00cd23b25012b5169e018ed14c77f6b102630393c5b03732ac0e4da532ce2020d90eb51cac2500b0c334d9792a9b030f5220ca1c7a0d7d00736069e90b880e06b88e20300cbe6cb938a54c603195b16e427d1e4322d814312c7a0e58263892d998653d999f53a4a030b8329b499d53425358f43293218d31c9a7d01a74ea714389e4381a948a4201a945c324841aab058f5c40e4d091b99)
(br 88
(k 9 20 0x841ff755aa1d361dc581f558d827ff0517e64e3989f2e25871124e169d755c425b5ab81213c9c5a9f2ba1cf436809cc64c9129c48a2d2b89627d9144a4eab5ef2349dc0502593b49dcaee2ea251b0fad50c3aaaf5512432d86e4fb50dc0b034a304165771268d2388d864054a4347087192380832b50293e96542d9488a5755884b6154140e2143a190e8296228850e5b2967cd643098de04050590c268e182d2ad294d014764d1dc9a02031b2b2b56a2b52a74132182e1c4b269d56a031f13406751b00a4d792191c29ad674264a4584c123129b88f21a47d0e4f096d254b98d922a63b712d4a64d14c361326b992d78254e93ebf8c26aac763e4f1346c320603a1c018eca40eb51f27d293871471289e1f1e908073d25a3d358c342d1080bfdb621693bba8ed0cae12cd2ea399a4156a5b26c4814c5ea886910293404ea1a04d353ab52f996733b863592f8680a38ea0129ad48f2a01e2c2113a381c6816570690d3611d0e7aa521da926135280ea5098101a1d44a7327ad6bd1cf5340636834065713904032d43ead0198e0ff27c8d51cc707fc7a3554c68d8b83e0f61c5a2b02eeeaef222dac1a0a13a79d5518684c2cc6279167507c8351b2784a94034020ee2a54309e1a8b0248622cae364eaa3d2763414d51d81a099c46452f243213549d8b42a942616960ec22ba9dd0ee26d791aaf22b9081b194285868621321a344e2ea606818268d0640e547b036261115dce5c76ad4d7f)
(br 150
(k 9 21 0x5a9344d8be94b63d0040b1780512e7160f4975e0152904211ecd8e26d1b874f8c6455795ee28d0326b26d4bf807cf3b98787152b587265369d4fe1392e3ff8b3d4f813d35ed06c29f169b41a82decda4e4bbf8a529a2c9fdd571191ad6e9f0c87fb0ffdc4c4391095d0e2f0b48ab927d8451fed2dc473458bc2d040c9ad3e8b4b5ab6c3de44c8b5c9fc1b714e84c97855a94a9f2f84d0eb524c42190146d0a9f19ad6773664590eb69990589a953a876a83ff3e8fa5e792c87f6015281910978046926cfa03a6d153e5e5b6689a96241f5c40b1207e93a458738c4c1998ae51a198c8074d915a4fa9f13d966cc838cc84da4fa15e671935d4c1bfa5809c6964e2b33187f4526702a7c0731a942f593c85489b89e6647b4ec6c185e011c427328d251b07f4b1097b5416a60993fa4fa76654b6a854307f2bb99f5ad3e32a7d4a5227c4ccfa29952ca60f4310d320fb515402652d0d15a90ca736262910c05792cb89341e822f504520f0015a95d2c14a6612e8cc218290b58b50e365617)
(br 156
closed0_10
(br 160
closed0_11
closed0_12)))))
(br 142
(br 76
(k 9 20 0x71c8678611009ce3f81c2fb06ef8c23340c58de45217d890af7d893fe696c328d4940e07f1906d78244b12578244a5efa649d4fa870b1187d0712840a5625f47c841904a3d6dc4a10a20e6611008614954a54026f9456e4bcd2bcde950d6cbe8674ab184484115b049a93ab4d1eb98903f4a90b844fbb2154bc1ffcd7f23dc6341b3194401398dc720d250dd0e3dc046e0d97c319412170355266a48641c28b7c3f6cd00f9cd1d1f0121f158bedef0a458823a55975448b0e8d9cbe8321c90c43250d0e46e07034824317d8c112848b8a23e8bf4061c2c03844faa2434d8ca171d5b1fcc6198dcfa3205cfac90683862173ea88dcca126b2103074511581d26d207d561b03ecd1aa790c56bfd894581a87690e48c38a14e43e031d7d1a43e853b9cc1a0e21f06d0be81d2c218f9cc0f0207a021f1d438340e367e1cda4fa1f1f40f02438a3281a8b7d035921639864ca373e908549cbe8fa438a08b147d1280ce50c213e90cd210e283ae403a5cc3730362c3d6832b90681b2548efa4c0d62b7d360775e087dcd1ef157e563184947974e423608f868fa1b08a4f7d443853d82a1e91ac070c9adfc0f8d7a4e692237504a4f970fe29923f0641d1e64b5c6908ea37199f56c6fa8ab53649974840cab1093d26351061749070e62d0c888dcfa2acdcce73390367d4907030721a8129e3f949750e51e593ce296c753455a2c071cb4c4855d086df40d288fb0207ea85a446e23bfa4460103f9008d904227d066ab038fe5a435088042e05849f5d525340b01a21659be05a7147d5b4e8fa0187a5)
(br 88
closed0_13
(br 84
closed0_14
(br 80
(k 9 17 0x4a80422792c8797f249642e6208dc48303fe6b231f85d24490bbfbeb6403975f407531788b024f14c52421b1258e793311e1f1f41cb407fa3c3efe370d0caa364add4e8331170ccb61983e0b19ca8e404048cc04225b0386a6b8f3ea481173792e4de793b96db34a4676348840e8907c1f817d004811094c7c0e2f3b1982f9298cd6c1cbe8943e8cc760e059c9687d072db187e0b2eaa45b2d14d8c16975f4c621891f0d0bc1e14adc048c3eb181b073f12822008387c011c8943f121212a38b86910a594c66038bc021a01c021a7d177f43044126b478dc0147878663b1194c238b6844496370863b2d7d19d8d6c31162b67d27804c63f09238384233009f44757f831090b866c6073f01219b08eb3b11a74e25a032201d0afa1f9d9748e8a08c0423730b1f2a48603b1a840394df4225a0d005adfcac71068ac0e1c9185c71118ed2e2b0bd58c26b1685e44291877a462b0ba482d639aef514049d99d9220c8e670badc120dab02644c31d9f5146e3e0ed921247069741c84674781d0bbf824979525d64463ba3838524375ab4c90c88c2eba149dc87563e2491cf2069f463372539331f472d133a3c0e678cc0e3b0d969fc3e8dce43e072391867f944420d09238b82216cd9f486072b0b03)
closed0_15))))
(br 94
(br 150
(k 9 22 0x9c648a4110432a20bd4c7ce32c89492360b17a25e39f0c62d3ff89768a789149241058d816319fdb34c3f02dd89f0c9798402be6d0bc461788e7413ce9c56c260628a961b1f89b25b34bcae14324ea7d0a4f8dc58ae01459499e292285a4826850322b310b84d25fc1c8a577126f03a2f1fdea483297a9804923914c5c68efd3f8ce0b369443e3269a7457062a60b1d014ae14273e0c804a413864bc455d5b590274904c922b7f4b2f91602d61e279fc35baa941a0693ee741e1b51a3297bb0c63135cea94941887a0152929fc2548c6ce969c60f9fc504fd0ba0b3d2511a2e743718904b6c59f1742fb0589cc8aa230c8193592d24070fec22a4c1802824b2b0b878fe5b458044c0722c16854ea98a4e1278b40f4b0bbf9d48599198ec38850d4659a1b14a24fe0b49094dd66a48e532553f9667f298d0fe4b1042d261c194397cfe20846327f0b84e1149c7ec3531498a48311190525ac0fc6462a639149fe343d340d3589d3e2917a7f33d28847f1ea8a647119ea4e4bc0b759a45e7f18815bfb4a64bf203dfd4a5b0343a992f59132fe3914c685d2f75af998f6d301c8a0169ae8f4899d2241e1305a485e89082a9a54f82e0d64a909cf73a59248a4690b028e6340d171b0ac1e178504e1aea46306fe5f06a947209d24d65f450e4271ce484c633e3f85e3a0b06a959d2ca55097a3d0c52c5eacda46ce4ba290f4cc940b474a45e3902714a84c43292fe5d052924a1c9fd121d14c68bb66a6d0ad22fa54d43)
(br 140
closed0_16
(br 92
closed0_17
(br 162
closed0_18
(br 164
(k 8 16 0x5a4f0081214d0f5e0d2d00b3a09272783a2301c5127ceab4caf4551893d57b6262e89c2753058c766bf4d3d18446bd2f80ffdb0e85a7a3757a5997fbb606acd5ade3a06248b40906de9d85a0a88ca616a942be34e55034aa060a074408a95d4adf8a6a06f952b7b343a8b0748152b78f6171466022ebad660bee4c3d17c8b2af5eaa47a3176c6a6948d3468b4c659031a67e2d1de2842171a8f459b297a6a21291c85a7e0b12413018fc7aa60b00c1a491694ed8ea083706904aa291043f172a8df6c74020a474e6992653a4e2d0082a0a8b8d40b378acae99014fc81f1d45b4800c29a4064e778a29974162d0d316992e82c5bb6260baaa3d208285d0323714e46b068b492da208fecd123b4d1b)
(br 42
(k 9 22 0x64b7659bd7e249041fd2707c494bdf2142e8d1c4fe5f1301ab878e14b0587e0da4974da57984288a57c37b66d756e9fc770494cba2e8a48256048a40914d588229452a5760414a49c4be410a62941db5117452af960617e8005ce17f9166c0f94b3845e1b810589df8db23e57f02510e62fb3a5873db07ec26bf810f3ac482925bdc82920de686e20975ee2947c83e4b208bc1f3b62ec9207e9fd092eafa58ba290d75e29a4af85e04311081d5c2990552208645292be16124179a05124b4ac3e147416ed9b4fe8d1127fdb11e270ca35c57b761f5a16a5c934a1f8a2195787a9265c6dd9cca92495c0c12c145a560b4be26175705749cb5f8e87ad8e20757d1a572f17c2b2fc4d48e26dbb0a617c8a5023a47b78561d5b499d2745a19a0a69548b43603db5d881019cddcd2e27f2b0247a0d548b812db549c4e66d3f8980300803521fb001e71f2b82dc4747512c520d864b4033a069084b0d570985a448a59b1e5f0b403523b1b8a0ffe9b20a498c7a248a42e9dc4ade74af55974292a8df6c29228beba0b13abe6d5d9c4046e7607ef14742087e0fc8b76c753a4e808dcac8f138253a2e0f79d560197ce27fcb20405cde5ed898ab4b15604428bf756925599685298582981628cc057c1889ea576114fe96770594c4505aba497c02318ff64500c0898c716974fe9612c029257331feb482358b604ac22804315749170f87)
(br 176
closed0_19
closed0_20)))))))
(br 80
(br 88
(k 9 20 0x2bc4a84a60f0f82b44e095f2c3a8b102eeb51dcdb361f03f8473cb0e84716021181b7723e62425e0a0556b544e5897162a2890d021f1586c1f59ad4da1b09039741b65a2c4c06c0f9076199c52430100e1b1342a0452e6a1af0ce53357085c024b84c1e3883c02a13947b984b131aa056a5342a741c0709a554229b3153f14c1a1703832511944c52e637025a88b6d4e26a0df448e261721a14556c2d0d8a4ea3981c070d158973c894be5fdc29184dd604f544702430173d850c99c2636021a4d4260e90cd2855322c19298484e0438a19cd0a530384c6c2984852a103a88b426462a162885c1a1b83cc6114083a3f2e8352dcc07129a40484dcd66112882d4c1aadb040e27a84860709098977112d9a589653218a423021a81c2643256cc11128dc0e7fdb5152100eb8a14da6a010b279d6a31f8d4434b409083a260091cc84e2129a849e0116d3628a6cb61fb1328427324aaf4b25f4e8a8161082c5402520ec160e4f298173629550049e3240e425b2642d4452820a82c0105898268116c26721f1747a50d40f2109811d50b0a694609448426038a4ae210f00e570f218b85a16370b4454c794c8260d338a4a67e599a4761d85cda6a530384c2c6c0f00b54d58b4c9b642b242a1e1a94d423b790d65c0f61ce8d2867e078a429c925c1c860c8a6cc0d09a6452da4296fe078ba23011aa3269a522dfc3a9914cfe19168536d08dcdac7a005b46c2c04d4c294b191284cb6a594dad6a4252ad8fe2e1ff)
(br 76
(k 8 19 0x3b908c8a221411e80417c9047eab1fce2011d1b03ab2776c9cda40b838044203805742206c3f9a3bb78661b1d1dd8e333703994013280e65330e4ca7e12174dc84da288894237399942239ca9bcda163206772ba5704c2c13e15b8262e82c042236aa03e419390082242088646e1b0b02cfd040c179a80c2201058112f0082efc1c9e573120903e416110664d99ca366812f3503af8b7035081a9c9780cca5d3f058cc94a1064c7661f08804509a84465008fec918ee3b87e4220840e3f3571085d64b7f0440fb2d21a86a070897821348fc4a6ae2b6860886e163f0444f190847e171b6d85)
(br 150
(k 9 19 0x510c9046d04a0fc91a0864972caa8bb428a233730d80836034a2e736288a47cd4531a8342e16398459c05cae66036af2de38894a51d6365e1985fb6a1993f54822379136d8530fe9140e05db8a60b03884640f837e21fd0727e8a623982c72d6154a611058a4423200924dad6460d96645208c4fc53108cc16d65633c046a2e1e0c5867e00b580217858224246179d01c319a8cf0c138654c3e390da27491f97c19590707ece452cce4195d14a5844339988433268384433c1914b296fe114e5c26d6b0f1d0d4106d68a19026e66d2704d8c22920cebc92111247211732f17a2349590f0cc2680bed34d41632a65d1e8bd4d319c43c2d11493a8e8163931846754ab60be429419042c249fccc741981cfc466b2b1a56a85052961123210bbb8b21280864674b04a0b26808022126b38fe1d351f0160f3893404e401004e417008581700988643aba0e2f85c462538a1448af5069217595b43)
(br 92
closed0_21
(br 112
closed0_22
closed0_23)))))
(br 88
(br 86
(k 8 15 0x2890e15160094c0653ae85c566f91d8761a6d10daa9b139441f558a3c213cdda898be51068a4c114a04816f4caa8dc0366c07e87fd0d32e10348e8155a65366e2610d9ca2533f04ca2290a43413471f6910c04566520656990b8d451372642620ea84eca0750864509a8aca1113281dbc6eaa104536a2d44d2c3fe1485c4b430a6d40719098f8580e1f12d02034c94499eb191144ec90389e4b03a040736822856a269904c4b9b410ff8448d4bede4a524208bcc170af1a7d769d02b0fa8b784c325547218294b4294cd20303f62594cd28629cdaa9121ffe9086960bec0ca6b5348fec0ff85ddc055a9bc0e530841a139b375b)
(br 152
closed0_24
(br 150
(k 9 17 0x9d08506c6234e252488c426a2029346c7a4e284364d1fc57bd89d7faa61edc4b20d5d1e65c4c07089266d09938264d7f1966484752e8456c932f802d526a5c4c132108858c857791a2e21ddc4dbc6d32c8e88c0c43a294b01422375e3ce98f271231b565cc10a5c327b37bc85942b88ecc813f30f9f06c7a291dfa711ea0cca4e2686da641174e34104c1637333e4a3c9c478a7c6dec4695ca4291ea88286d30ddb1c729a1c404412e82976a9189e5340520cc92879291fd3427221383e521e974b691519d13a792c9ccfe6a913681c19148f81a111b0b2d0653e0e8d87c17dcc8a2990a64e2d130d2e2b65f128287f5391224d299429fc846909827336a17430141e06a840985a592651b504a9ade37010a6433d079542a859746e260dd2d32428a4e96802990d4265305265345a0681a5a190b1b0294d02cb9c55e99072251ea2c63922d9d4f0dc1e09835320a0c858a1a32112e0f794d7f6b)
(br 92
(k 9 18 0x11617c568909808b621298885ba10994c022fbe90840a1f8840a3ff0ff865bd51d4c88d05034fe1622af80694c9c140d0b3b2d84d2c1088d69322f8ec441f6a10814af05d4cec26098a6d44b02adb08b6135927415b4b883c775a8073c9395d664c8e87c041d5aa64d44c048a834b89fc72abfa898acf4b534948b2820a0693a4e2ac8a5313591716a26214d2e2591d0d4341cad2122a3f290b0c48a2d0882ec718ce82708d7862026147b89d84b0694c0ae3695aa2400815c4fc3f57c185cd5028f42f3a3258eb518ce9c43a8ea7f02eace8f71eb5af3b8d1b145428101405324a8a1c399b52d801ab10802a6810c7336a27ed6f8c5340dd857089496a9d998d05c3a760df7aa07477aae97b3884c210eb9427323e07d8e04812a720a3ed0b66110121532b50a8282a2e1eed202156702c3e6b0b8a2126305d328d0ad9932150527476227200a64826a361ece30acd098ad32891fd928a132a5943325981c1e35068d81e8d92c041e3e15dce69039152cce03c28454b2b3780260f92707b5ab8342b83e4ac6c06c05321d84dd49c1ea11f0504a520709826a606c0852070980f023d29852056f0facac43b54864051d81f24e410384c1e36163283c573ac6c27c105014826507858160e0157d323e1952b5e776a0149c8a570887cde01c6a65098bfc543fb5b55)
(br 140
(k 8 19 0x2a21027ed153c8227341352989a05184c61318c6a11190785406051d0328d1584d848a1521084267b308a66508878f48a620d103368d464a63d210284c0190814260e639504521110284cc6821e8225d21074066f4d1d42a4d01ad82a16050cab9b85d03d79bc9350b980f572e81842191483c068fd00e2c0281a2c8c2908c3a065618cdcba111f8f543323e03d37574c88a2d319dca63a261d2823a7b03c52ae148185414056d0a4a66915c5203791e4253c9c8fcb23a9a078753216475342903e9c294105270468b294c86a0514827aa3f1d0b1b0eb853a95d161f259480fdba9dd32260a4751f36daa84061e8a52c1102a0908a1970445205af01a684a6d099942905274f)
closed0_25)))))
(br 76
closed0_26
(br 86
closed0_27
(br 150
closed0_28
(br 84
(br 70
(k 9 19 0xcb0f4bafc6a2380e4fc1458081f23808b20e23a080103818d43519c0e1b438d2d10d1613e4d58c12ac473ae6e1a00c11570f53d1d765b8241fba2780f471e90f4efc4f1a8f65c338d46722a5c24bc3e4f7913d2649df80e1f0789e36970313f4c020457e01472ac061e305268e3c83c846c110080e5c013d090024aa32cc7a367928d14fcbf620b0cc63d0d30c0f7300d3303e0836ae03122e0aa5eb92d87c6e0f83e126b2dac8781b252f85f01431047af2114ab72d30f3b13c2e4307c6c520f0a41e8a0865e0129d099a9e14c3e023600948881e07afd2e5e4f3686e4c010949f7a0f0da0a3959862251c0e5b07a344f73add26b2e61281d8caf9644a6e0ecdd660d04a8e2e364f09435dc894dc110b8d93f740c74430b566c297048a6210882447044071a864a329420be47ea633168b2dd930e48e59c1127ae561e4983412213781e7e32244b6d304a4c8e1e070b8935304ac8bd531cc6a181e090255444239cacc6eadb39297823cfc3c6a1107b662f1a078b2250bd981a5c8e0880493470188fd1fec3ce48d4482e271fadd1c1719844741c6c4785d2611395b8320e9e2a1f8739786c3c54da57eaec76089422d2a87622930f2b0686e0487e6216c884526566b8e43ed31b8b84f058dd2656173b07ef36f030ec35e4150443e1eb20a84ff0a876861d27d49220dc482a3382e7e39310ee9d0c631f8e80e3d4f244223b558f09cd619548cd6634311e864b903977f)
(br 64
(k 9 19 0x531588415996a63dd1056064ff733490c3d1996a731aa380aa1348d4665a8cc6a8e6f92193f446364b28649208f43d734bf480719b990c1e8c4661903a49948c2d40c1434110e60b32a481e846614819580f902a045703a180c0594d1c86a22e0340e8e430b422472316464d4695a88c01c06c2e77a1e3e2ba4c0ca18461547209a88615a08283d2b2383886df748f5260be5445c3502ae84a4720864c2208281ce40d6f4251a98a18ca47191e814240196504320c9440aa89aa3858822e8c3253b0540e178d4330ce68f1e80e562f8aa3888a70b07f96bc797d84b224832471ec8fae05c98f6475cafb087b0905c2a652388ebba72705643096398acde87979960a6435706a2923a1e18a83446d2429d7a4062c894ea4707b9815238290c060f118975981502220fe93a4460e560881c1f6a399d46a3aa383c86231f09fa1283c0b7a4696775369737dbc3d4d86a5323a14068602878a8bd0f328bd0f59128cb0f054b9580a3529c122a46968697aa811a4a991c660191dcc860896429119047ae643044eef4052e8d7746721adc663174995c214c1ee65a02994860e148886211a079c5ae9351cd86e903551d11d162e8c8952e11d26329f03c8e620797d2e299e8483811afa5c648949a880e253d05e8e1e2204a4c0e0688d1a320640ff1d049547b360c9272ea22f87b197a21045447a1ecf8a2210880c24051a8e4ae036b4537)
(br 140
(k 7 16 0x128d286055a86a430cc5297619e59a435aa4c491c27a3444ce37029782950b0c662acff2c38d89052f39706cac6a8e508cc6ef2e60dba80898544671781d3c6aea1a90e242a46066348ac9fbbb12015d4bc8e1047a0a470b4d45a9a838cec1331b017c7c697ccc2235371d)
(br 78
(k 9 18 0xf95434362a83e123f1060f950b586d2a868c8ffc3a8fa6c17158d80f7424ee8c6011bfba5a757484100e687ac3971ba888434dd1704252032346485551504233039d80cdd4101c5aaa562789436630073611059585c158bc0d122b8ad3c2493f484010bbaeebcb781219ede5e048b84c829233ac866070199e34320088be70a6ae8a16ef899822e0307c26cb0190817d9bcbc08828046c6e57ba1e178561544b7845018ba2407c85f273a0423cecdf3124fd0ffdbf750c0a6432f85468780c3b1680c672bf48175224d22f3a9d80c9fa8522c6e131682fe8c4bc6e19b90ffacb0184d64da1725f5ea92ab4c7fb5dc69822d18d65243f747474828d50a6305fbcd03f5d2028d5d41a03174480e052b244af0513c5f92aabe3d862a387dcde1507c1615848399c8d1e79a4f93598275615301a3e0b290178218826ec57d90b8ac6c0347a3f82152b8c8150adbcd20a08f9e1cd395101471642fd6180b02e084c56570bc4ff6195cea3e8e02e3e0b8559d1c2f015392f318d0731e5f03f4ea5a219d402766681fa15e96fbf)
(br 146
(k 9 18 0x18bd51a0b0d67f4689c5d03a7051fc530be5361322ab8b13fe858f61d2b0724432faae4f6014668b21b383a5f45dd4918c055f5931d660b2f8e64c0516853538381704731a0b8e5eabf4709f20d5cc0a073f3d4e4b2fec21155c05a0a2343574982466ce2b708ce2ca34228a96498c23967165142c04b39cdc21ca4c2cd5542b94432471ea9816a1072ac0f572381d0c315c8748e15c3c8e0b06d58187a01c19c14d8b55c160503057138781fad6621239ab081a9a6248e2f432987a291194c1ab3a1a887a17844468e160100ea8804151d36290325185ee3d0145a07ea248e16894f536860145a53691e83996060448c522d5ba8419048b54c0e030b5526c6b838194e0a35c0d8403250860d0185b8536aa5600852a111829cc430599ce44491d0cd443048143d0488c1c9102824d406ab02de0f41919d451dbd3c5502a9cf53f01ed1d303dfd8e0fdbc610f1e8010b29390a4728a6b0f621148d409748bd0f5c9e62920284e1e73378b13085a6d021208af5a776878c45d64588a46219495c8516f384de1efe028927b81d648a0b0f2f031acb32e00c0ade2f399287a1e928fc2e2075da26129ca71ad98b5ec8f3dbb46235170f19c61013797a592fc04943117438d0255d349847a1329828ae350d6ae8101391794e0be574222eaf4e702530701c9e6b0fc1e1ecba8a0466ce0040f56c301c1ab7c1289cc26168e3991c1aa38fc8614c49d4148913888088c8f6c44a12030449e35171d1b)
(br 154
(k 8 14 0x8585f24b78376f0b25804ac1bc1e562173118f8010f8b22c0da49a4461d0f07610878f874ea0ea84020f8108c2dbc37b441e3e0f86c2ca40f378816f458e84c0f74e11692de63749813118ad4c69471a93d9a020083ea62127818bc862b7474f816fbf13c6e190d846308dc36112b690c4c66107ca4069c91c642b1b7900c650d8361a0081c2256230c8f8420b88c7a11bca780c1f0295c082203158342dbe5c0d27804260687c9e96045261207814b41a56098f4690f01a176fdf05ce42ce58b7f)
closed0_30))))))
(br 70
(k 9 18 0x5995998fc420049407008dc36290b01c6e421c8fc421e1bb24720581fa1e47c304a14866cc911f01108766e071e42a471298c6c340d8083c191483ca20a8d8ce1d8c83c3b0c94452be2ddbe341a3e289041c84c32c8949e1dc13968b6728956de2deac96511f19c9651071142a0d1fcda0236663a0608add2a59868740d23ad44e3e01814b880ea46c1f0d8691c54c291c1e3a1206c041a033b18c3611a7636031d3f1525f488a834750df611339940cae0d1f039085c8f8083611388a8ec3a6518c0d80c0474fc33888342a424a14a84e2210887e1bb301e07c80994420b1f02c42854703958162159812361d0b50691cbc543a2d35074ca0e1f0bcfeb52b334311db6210238fb0c761e420733808b1c84723f0741d1e59472093d44db0dc663f03a39041e1851c1eb2360607a511b408088e8b570ca4a060703b111f3382a1f355081503072103cc22b01c76351f03cea03038ec8e360a9299a182fdb0c4a129b46d1c9b4106c8e06cbf60e671a8050c1b64847035a8f8783e371e86c1ebf8b1580209238942a6f1d0b172146618c5a6a4981cac2a0945fb1ec293a251df18545c07332f01c03ddb4c5c2aea178541e85154ea76d20491c7e12c28ce370d1d80d7309cec7e3a1f8eca76714c687fb0244a7622065471382c4494329281c1ec21c64fb4712ac8166e15171822b82d2ac167650071f2a8e888c20a9b8446453ba060a40ed40d3289407110a22a3229975b)
(br 64
closed0_31
(br 78
closed0_32
(br 68
(k 9 20 0x74ba093d0c87ae3409c545b21fc9a61040545361b08b021f0d8ebb8051b158260f90c2a2411b8a3d628a4c740f94828fc044d80ea2570f94cce0d9051f20ade1ac093baf8aada15050f03026966f14e51008f42a07b482b3846ee728ecc1299d4e90e94c3c0fd13182023b2e94c5334c1f21e3d14828a603338fc96ee46888535b81c1595c3c151f2c23e22452ae0d1183ff3b8ed2c0f0a804ac4b15807e913fc3a653a8f8d33612bba7101298543c7b03e5dc4d54508adbc9604c7e0f900ce93b9c44c7e3e0f9a47f36029ddbc04010194c722b9dc7615c051f20ace142de77572e8892803148289b13019a43c0733bb8da183a28904044f0049ea237078260f1b0300905673b8ca1d8ae0f925476772f0509928252f8f4146101878463d771f0761e2501ddc6d0c5c4f0897384cbd0cd21e2181c9e0a1183c041a639b876251442e06018f40c8f8f5366e2882bb85249019b43c6c2a8646c1a0f6701b1b89feee5d3f80a1b6d00802831b928e85451130ecd200a0d03179d9a5dd0d7e96174da2587ca20f368099c360605052de652e414268656662081a41510f3aa02b78446c1e0d84c5c012903ca20d14958263302806690d2561d556f072ea8bf61d01379940e1a19958062e131f094030bfc1e26110e8a403075dc3411171b430b)
(br 92
closed0_33
closed0_34))))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, false), (148, true)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.result

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1
