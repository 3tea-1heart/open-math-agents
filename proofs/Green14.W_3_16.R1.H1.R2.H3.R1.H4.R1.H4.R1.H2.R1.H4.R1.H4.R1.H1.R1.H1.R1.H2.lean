import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true),(172,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true),(172,false),(170,true)],
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true),(172,false),(170,false),(166,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true),(172,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true),(172,false),(170,true)], by decide, hq⟩
  · exact h1 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,true),(172,false),(170,false),(166,true)], by decide, hq⟩
  · exact h2 c hr hb b0 ⟨[(120,false),(122,false),(114,false),(124,false),(128,false),(132,false),(123,true),(130,false),(134,false),(118,false),(116,false),(138,false),(140,false),(142,false)], by decide, hq⟩

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcbcac1b4ac88868482807f7e7c7b7a78767472716f6e6d68613a372d2b29282726242321201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100c5c3c425c9c8cc22c78abd33312f352ab6bbc62ebfc28c2cbcb1be32aaa6b3393db7ad38b2bab536b93b30b0c0343fb8a53c43413e4b4a518dabafa3839f444656478ba84c9b8e9099538f9ea492a9a1459c499da797429348aea06b508781984d96859a587d916c40646066945f545a775767a2556a4e694f5c6570597563628952735d5e79955b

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
private theorem branch0 : ClosedState 0 238 (0x200000000000000010000000040008104000000000000000000000000001, 0x55d5448000000000000000000000000000) :=
(br 139
(br 112
(k 9 15 0xf24f1c6fd5c719d1e5969a368daea161e6fc861184d6608cc4edac4e958e665135703e7359922773a57b29683e014d09d189d9aecae61d9b90ecb1225a7655b289858186e0e958e20b0059f9da88e26ed66a14479030b174b0fae627861b2b2c5de436a7b383e490f595c4c35795f52f626a6018466792cec233d7d0f6269ec0666e64709ee27b018f8085f438fc8c2d2f9e85f23274655317c2cfcec3f0fc8c735f0dcc4e45c269f803b10669b961ecfcedcc4f2585b961f9d8e966274167e766e6a0a1685a17d95345c4d3589a0fc155c5ce4328140c0f81808f22b97c5a062e7a39832969345f2c399945d9c1f549ac6d437b2fcd64ed48ca2e4303131502e666394cec5505c540b9c956350b998ecfdcc7113c2e01031c4f65485c0c7c3e9ec04b33b304c41434b88623b0081aa918766b2686200c545d5cdc1712cd4f6358ea05c1f20103573dd98a53e93ccc2eca319ec3125b59d87ba9368154c74349a9ec15ca6e29e3596665572681d5855713d9e64f5481918ae53171321)
(br 100
(k 9 14 0x43a449b08b18372d0d25a1724c044c54168262f220089e1ce40b804544504c7400918a8053512c9c2e498d40611bc809cdb9f811790170e81b8806960d87c7e17117704c059b089241a938924b173909c2e2b62be04c74b3118a8e40b5c41301c16d1dd7c4505c132d0142e03228eb8846020a8390ab39b81739034bb726c0209a484e2492c5ce4270b82f224b046f21181808ad8ab84b0aaf8bd5f0dc3b825a06cb43a018a91a38721ad4a3ac60ac8802390147467018a918c62343b823914c8a1513916d013355308e6a0a018d49c098192c5cbd0b8d81d099691a018e84c5c4b2493a2896053046c13795e8366afabea24182627053514b1705c6c134504c61237d5f234488b9b89c171c54c0145132d002258dcd5ac08d667e6a4e1aca67e5f17393b)
(br 88
(k 8 14 0x30828be151717cac5492c2e3082998d896258bc014f16a29d82e0b958a918414cc008a8b8d89e288a26501eb8a909180a19817523a8280a5a1a85cd9335f510ecb3212a40a0daf99c18422a02c1b13d52172b5f51014b4275140657060148457349c1112c8a5629814966a0085c420149a0b175f6105609c14966a661a804ec68e0954860c2f298220595a2822389a829684e1719c8a2f1345c8455cc00968534b3045a2991829a84b018b914ac0505d66aa05d548c4a958045305c1211d03a46311681d23169586c60c189a57184153c11aab0474c319d94da2a4207dac3605b080088aaad67f062d3b37)
(br 76
(k 8 12 0x58ac1b052d0ce0c3a84613030106c1454791d48379b709c263111999c81db902c0a028e80a0123074350460c4b032cc2a1e6ccd4149c2308809cdb81327c18222a02c44e4028060c05008adc999f82b2d07484279582c4c028e86c2d0842e3a560b89e1626c60e82a0b133103a59939581b5500c4e3e161689c1d168c6dc14e55c350d82d0ea286c131785a1b332700cc21d254ab062e561f8e4089189c6c731560c13b99c8534b1d35051a411770e40383b10b5f)
(k 9 14 0xac2150ec5f0040c171a829c80a2a0d8ec5f2d1669d030f806355f390ac8938da1148722060185c16c8a2958062280cb4431154ce42c4c00454c4050085a5611436160980988232b1d510ba0282c56ef6e1682a2658924e5b55c1f0b4ba49010499d2a83a622e0a1c9842cec1505a01c91c875442a9d406710e5dedc2286cb42a0f9cb6ab8061f12404032284c2e1677220a801032586a0a28b08262a460158c210982a9082b1db8e8012f0b8d40b00aa85613858040c1195c5c6a0a720f80c9d01154519d096aaee0a04e0535390b3b3f370553a1b0d67e110fc746090842151ac421703166421745135709c27512b815132bc882122a6842f6573f33274f6172752c4205c4c91331fa29d808af21026ae13a44cc6e85c9d7c2115cbe10a44cc9e9c0c57074774e86c9ccd2c5108877511d09d2748a8998488b898724e1d5f04c5f0993ad41085c4c6f22ae8a563585c13066571317076921a93a761b05c4ccc1711270302e760d8073a4e960ec369d8e57c360accc2f3a4e0ae562e268a161a866020b83e766e07d5c9d5987c5f173b0777a3d8d5cc0ec736615bd39a89993876011b83b1c8f8ae2e4e2b8aa763b6a2b8aa3a02ccc4402c0cf64e27808be3317391dcf62776c7235aa8b8046d8e49c2cec139d84e0b330ec3a0213cec21258eaa8e63739353f0583)))))
(br 125
(br 115
(k 8 14 0x278122d0124abe1298a492a610ec120f904a3709e713c5a02060ec3b1cd4825cc17da51c0f0e40c4728b9a48924e81c19380f41d58a24330a542b034f184d20f9a40fe533a4a5428d88ac83289381af929981eaf9841e960b4be562f9481e4e921d8ac4f060b4ac8e169e8c42d3b37170e45a090e47a520be721688b4895019ca49382f988792a98438f5a4b41e1e9c87b830f42711124cc3c27199c9f87a088947ad234a6406251ea1886022562e070602e0722019f8270f250e40b888e6444a1685cf4110b9fd8a4af8019427ad25a0127e92049e9c802690f5b4991e9b4dc67490f00c1e15a1c1ab8009eb48d2009b8786d0f2180e0cec00d06667e03e0c56171c9067722192be4f33250691d96c8936495f3d5113)
(br 133
(k 7 11 0x2b9a4c711c7aee122107442075dcae125620c6c1f018087e2703e1c4913a4e060da8c19582735bb84e368e558d63a012ac8d27091dc220920c0613825458cae561252abe364a664a80e8e40c04750185f4901c187e5f2b9c95ce815c74851c1d3d03aae15c74846628af95bb83d0f49c572a362e1c8064904e2b7909c5607073a0ec9c4a04812be332b772f)
(k 9 14 0x2d0af82630905a01031505ae62e0e8ec511db19561d07c022aae579a4da36ab94491009d9689801030aae62e3da449200c92ae02270600c24a623446df94db4ab9d091700227151c80107dc6dcfc3ec881d3ebbb892a7b0fa4af850c8a0e6c924a87dc41d0a80ab81e7626860f48e239987a261e1980615c0cf44c740992a070e0255c912f95c5cf4e4131682f2e4ce4f130f18c2e1e9b44cb55c0245c5e1e5993cb51c090aa5a31908b803210af82125e087279fb1db8aeda263a6e04d544ebba18a214a48494d2886649571315c674d2f0f092122d1092ebe11cae122d15ce413ceaf8b8022115c24720e89d7cbc0b8249ccca9218845f10d5c5c4c0e0cac271583e2b09b48426900b080204a98330173134ac6d690f04bbdcd8f89c4d0d808ce7b1b52e031f69150744d4731992470855cc41ea885d248783e27008aab898025088474265e6e03e12c2025242f959987a260084cbc3c018485764959994c1fd08acbc7403198da0315cf44c0109978aa187b470ac7b095f004422384812be06158f62b090f7563d86c0f2b5f1ec552400d8800bd849384e5606662ac450e559982a4f5110c1bdb01e249e50f7c7ba6555f09c490109d56e933571303a4210c1e66561389a7b079995c4ca10983aab33012f8325)))
(br 90
(br 112
(k 9 14 0x147b259c47b0507848ae399ed8c848706e7599e51b30e5f0958ec42b9b88c3a3a944970443b482c2b9082eac960e88f4e46ba061b90e3eaf9390e570f74abe4a921d982ae4681622218710c652550c0b1189c0ec492be2e438467609d7ce4171384e7203c064e760780c942c632395c252344e25e1095257c24573861c870755f04051f47c570ed98ab1d09632c54e598a9471f07c673dc6828bd472b84e09190a98466b01215231f003210ab1982d602704046303c9e03c11f57194922e818693588c85540f1829e0183c56aca96091ccc39560847c4e2a80ead8cb153919d82e05d94cf4305f86c4530a824530795607e692be260947c0f0104abe4e138ab4d3885c5417048465f2753650d44a0544d5c01e0925342f93bd85f0189a9a18126b2b83e1384a9a59782e12c0b2a6a07c028795194673db9a99080185d3816be11aa74e0f93d1ac6424e0a6c601412c64e6b211d2cc3490854653da983e0b0f07f8860f954432984b283e0949df0032b9089aa6ca4ab3d0c0901a4d58160069ae60b43024875f6517131b30e3e966cfe90137a04d4ecaf80254a34240955a6e08064cd581e098a825ba4b51632533)
(k 9 14 0x6023e1c873125f07c5e030e00c5eb487908d41b06c9ccc152f1454d1c07c06762e0d8024903002492d0f130065a019c827030bc4803d5401034f13570537509c2607620d54c2e10c444ddc66bf0e2583c35278244e0603c9ccc13888d412a68e1600cec3587d5c07ae81d5777249d8b813858889e42350361c93af9982a2f9561e328a8465a362f888b8720eab83a0d8d4e57d4e1c0f09e0f0aae8192a73139985aa68e0a1089c1d2f848a20f4f144e228855ec510f1aa4821572a55603d769d1c54e4a882a0a9682d0aa3c3c489ebe06028ae420915c3c5706c168e01878036525a8a7857211d0ae0a144240a9202812ca062a01e4e1664ba432deec8bde1234fbd2c612328d60f0b1552c43b0828daf99803150aa034c87952030f8aab8009ad948c4f0044e169b91e482a66a20781533651dc668607962031532545257c4c0987c2d055701f490f1243ab88296a38e2b113c96ee07a483a0f335f5309c2a13818032109c4d211565021874f0ab36871511cbe4e8614cd427154b2f25))
(br 83
(k 9 16 0x2c4e9617c947b1900b4fd34b9cc19714b09e7e8612418e48327928e27b19210be1a89ce52c110524cae1380b029f88822320892af84906191c9082147064e45524734a91c1b1cd2c2c28aa91a3f870d25573470050e4197c2a7e920a10c247b26802ae0fb19080a090a87635134e6127e92320250c094b10caf060755cea06d7c2ad20a12c86120e8091955210dca9060d98212be15c14b4091912c0a1b00824552494cc65038d58a57cae12860a924ca135944d494aa18c83b1952a328616289c4ce1685a22169e87aa50642c2594831eaa83d054368e1f611c466aaee17c9c0595d94fd24142abca540678e540a82b383205719d04f2a3639a0c0497e54642c2ac182a9f89e0c05615f0aa8e3d15ece55051d11c422aee962e248122702e09571d04eae72861a46c83210ee13bdc1a18f6691c4577b4315250cc46119e89c731f1a44e1a58c463e420f6d63d9387da4542fcf55cd219a6b8c6936ba99e6b71054d61a4f49ded0c644c350d5ec7b719c85f870423a8e1189c23139c86a3a7a9612c6769076be4ea21cda4b42fc38467a72160275f4708c4e7aa250a345f28919684b35108428e1a8ca962f889e8e8282f88b281dab0447c124a4055f113f0c6339f8893848761108c7e1251718583e0ed98c639119490826bdb983e9733b490c1ee78f6971f19c677b0f65c9d944c654c30e1e0c3a270745783210aa6e3dc190e370bf064e862a0ec9c138884c12ca3d8c255371515c9a09855ec651b44d4d0c640249c57019d15e2f8ed0c9c4197cd495dc27194860919534b2f)
(br 146
(br 119
(k 7 11 0xc03079b826bf268e50c030045a1e0ab289a13bd82713008aa19280f04c12011589c0d5c15650e57e05c4c17334d0be1984db49ded0c64090ac09390722e09008af192b9d5713c2aee534b)
(k 9 16 0x368e9609d1c140da589e1b3d8a22a0a4a0aa23828ea183a33ab8ec014a5842ab38ea39620eabc14ab0e962e1083a861a84e1d2b00a58be270d26a52448e828111c938585f11a18ee6bb4a583a5f0525635230509c15879485a384235042d2020543a6a1f95ce41415d1c3c5a168244b231d0fcae72560ec3c04a1814e42cdc3b0e7341dd4844218729024763a15d1c3a2b9c85a766e3221c4d1d890750e3213624da8e23918563504812050b5f2510c160784e2b1d4b08c1e1d052fc860b1941415878aa3a970e2385a0e8b61cac0aab91c140f0b370ec2d05c897c2d108153f395717e1c645c0b51d94474b09cb313a3829429d4386b522d3054e1b49d8c1710856447464090b51c1516d882b04de802ae2a4be121502968c929981817079621cdb9321e06860c67e461d0fe1c2113d0c0fa787817711081ab9b806009c6463b0f10c060f910ae1e09c2e064307e461f6e0183c86bf0e1606d42d2005a43c03079442e87ab9b8e20a90b2899368aa2b030f00c550c94056643c0910801a10489c3da4693681255df1e4da2e861c42aca69017324c825a43d740785942d2651a4254d05a181f89d5c166e388ae42ca05a1d58430b2bc579d21c2d945c0c644c5f018091d4706a520d5a47c1949ce4171949c9e2606022d24e29470b0365a3906a72520e4476e14c48e836195449c52024d4219a908ea38280304814048d57c26d25a088789650896be47051828e05210fc3f5f0fd825f47091d2553))
(br 76
(br 84
(k 8 12 0x11a270989446014541a844140a899289e1706089c9f83609ce66a1b050d43611194d22180e0c4c2c0285c96e66c8860f01b1938060f132b01e328a898c601958c6d636385b2c6224abe1c804278992872562a9aca60a0d8e4170d84d0f8302e9e1c93a1827630da59581bc1022560a8985637b24a08856111b0d4951b550d436720abf7202c440f2b036160d84414053657cae341586c3c052d0a91805e9878cf06150162ba11697c2ad24e1420d92d7c2aefb20585f771bc125470172b1a84fa429d38078e922a814061540a1e1381ae8b9032a8723505674d19)
(br 72
(k 8 17 0x1aa98bc65170998c02e4918194d25a4a2b058644c2d02cd54c5e03cac25bc827c67a2f820d49c219a4d54c259a978d2530a8744e262192aca2687896f23594dc42b05aa8b9f8958304c258e8b8bd0c8321d8bb83e06c1e2f252d0bc3e14f064a3d1327005d911174901e218144ea1032b00a36a61acacbc29b287a2f83248744f271300d2a7180d9400ec594771f8bd0c2b1e86527d48302d2c0b1e94256158644d0f4c1951ae67a1d1c6ca1481d8926245f0c55154fc034b03a06ca5c9560c27134fd24328d864960b46c1c9f9a82806650b53162ca12822160b8c9f8161999131944e079584d49190aaee534b2f67)
(br 168
(k 7 12 0xd42e321d037a2150c82e2b1d5701e8e0b9e8dc4a1da10034d3d94c5e8e00c645c2f0438d05531d2103c061945456018583a0a018c8b83a25531796819350b419350303a7a0e958b8052d0147409607664232a6c62581400828844f86028844e060165c6e4b80c9d24028e80f94e8806b17085293664ea612cac8d192f39)
(k 9 14 0x543a6a0102a193d17095061f294146534924ae193d2d004254705c640ea588e4a0b8c818ae018303aa60a4205c4a0b0315e0c2d05c022a7a2482e061945c49153d19130745302c7a26058142d0e958bab8a61577c570e9e898cb18021b80c5c252d02e0a250042e353f15056e45505c143ea7074151f02e0a394e0b9f82e0b8847c0a05474f704648c01898bc7e008ac1aa982dc83e608e87a052d5714c2f30446076209c0c0a3d4919390554202854b4773d8046a421e87a2a1d0c86f420c9688e2b13464845c252b83a1092a3864bc3f5c81e0b8193c163d5710c060b3d8f692055ec3d0f32c0d34644c1694c2b1710c4305c0cac0f0b054f44d5c030854c07cc80c0ab290cf44c658c373c8f25a151f80aae8183a028a8b83aa63b97a382e534b9ec432a9740c0f018ca05674d19230fd82227898d408c18b83d131d04b3d158b8713d13c2c4f109589ab8111a818d21ea1898c8052d0940a2a088040b17558034e0d50c4a17a58349a8e66b010305153f10c060185c5e6e086963a15774700610a98bc2e00da486261f90f4691329c0443173f192302903271788626168b32716a98bc168589ab83d1353ac42984c9f84643d8223e132704c5e02138048311b35284b8d54c5321898226703270847a0501233f39b7))))
(k 9 14 0x263e030b0cc760a1e056261e1fa880f135700c130f028e8ecdc28446060f2f1980653092661e161794c7701b08491f1780c3d2c2103c2103230030b0db083ccc1a8ea982a38960508e122f6108c0980c8d441312e0313015709242298485e0323470f0096553084bc74944b012a65e076a65fc619842262f05e1213537114c530597024aa04a48aa493308412a62689a562484978334927825324c9a416aa261e194d20fb1a6842155015660b24d582205848ecaa1df1a580a272a85e123287d66194cd548447178ccac573582b2769085944c0115424332b1ac1e53130b2303190aca1078584e2842c043292ee4a2560a05c8801051587651146447b12cd4fc9e0c1b418ee1b4b1cd420f0b254065097caae60a8e0492c21076aa1227050244b8d4149d24a115424a155908a14d27031900c030fc3a570f3703e0c348d84e0486a1b376b030ae3b37418785942270caa246078b4832757252847b04f4271b58184855a1278d200b989424030de649c2ad086d2b270b0f076336d0195484644c0183a128e1a44c4e09cec12349aa3858659b19403492700da49436c6806422699424938cdb40b284ca4e06260789eca2ac4ecaf625996342464139c8a1270d25ae61a8ea387b46848bd46848d613c68e908c80dd9a84033b9257cb4091d2505530842b879b8060f8302b13c18552d04d5cdc3c41b5906ae4200c9ccaa64a1349c1ac4e2635849b8782717a4eca12a6320044e2b9d3b81909534b2f67)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch18 : ClosedState 0 238 (0x200000000000000010000000000008104000000000000000000000000001, 0x455d5448000000000000000000000000000) :=
(br 140
(br 96
(k 9 14 0x32221d525060107f0f49116eb061602b260a88a482896169842c0a3ac1a380d94e4c830aa3a49e88b75062a60794f74933d00b3f01054919c506f823d1841e0f120031b0f0a82a029607c8bab264074e1e16458dc03c2e2c44008aa48280a6112c0a22c44eaa70b0f01b00c5828aa382e1b0581405eac9e3e1d47c2c31050f0704749c58a8299385ce405cf64f162ac67a4986f4e02406160783ba8931182e0908c3e0a7e160f83e938584e7d0902c3e267ea6221ac050704d4e9cc4030d423218b18e421507c161e261fc9cc118908fa120590a031f13530fe4e498dc4c120ec632ba0d8143a878eb0616058620600e74051b1f42c5c830595e32262fe50370f0b0281b05a5a3816153d1ac136305c2c65744b0c82c4b0c82f4c7b0642c04729200b4f0602dd46220c7a0501014269c3c05190729)
(br 84
(k 9 15 0x2585f110506c0d93a58360a1a0552c150547045918286816058220a0e2581a86c8c221a0a2a0aa0a3f858681ec361a46110515b13f02c0e4582c344b11816220346c030b02c2878064b046118705155b01605630ac0a4284c9e16220889605154901b2b8b027311b4b0fee6851bc1b8b231ec36220a15837167907f3a02bf888586a88d61b0580b4b01b554b12c0605738b0d3080e1b06d2c1b214ea0e0a0d9242a8d868e622161e258f6194c316360a2a8eba00456ea110be230e1686c530be4e369612c5cd62d2b09c8bc924c1b115f0b0d3902223844ae0c8741811874195808c1dc838030ac3f343108b9a3c58491067e22be0061e922983c451c45888228ea21612485875f0ea15a48443c492e4460cfc02e2c454445aa91a0f310fcde227547054d)
(br 72
(k 8 14 0x14ca4140894a242e1c1ce246787d4ca41411844a42c343c9c8537908948c8ea4b0c82247006530505868f62411064c41b00d73258ca9bc81605868ca4b058cba808ce9584e130b8339b105e53471e90611065d4e40c8f4453423858a60a02ea686873a8c88f065382034222b14d1d2c069189529cd80d5387158891c2c088ea8e061f4de1a81222ea1aa60a418060a0891c2f94321e85275470ac320b00cd553050270716229a7e09c1432089c8872b0581118b78285625ce86c3953b91bc0b0f0acaf04b7c1a3821049be260488e42de05a4c2272a632524383f110b07e220a1c81e17e881e12531c844f407854f4220fc45bc16e42b03c2c2b83470c5260ac0c128e14f4403048987d093f11194d49)
(br 168
(k 7 10 0x28180aa68e048ea5a0e03c140194c14161a07c0c2e13a99e80f3703c732d148281e0194cb452160ec606c348e4382787238185a00ce792470f07053102c31c904e160f8bca90f9521f53274b8712c530bb18092985c4ec6c90d3d39)
(k 9 16 0x1f2984cf4645b0246f3d19070151e82b1f048f4356c3d3247a1aa23a8551c29068533d11195d2312687190930a3714a38044f4641d8c47174648d341261c0dae86e48035b070530d5b0a61aa2960a41c8703829075bc9050b42a4b0bb16530a41c151c270988c268baa6420747193121c1a3d01a3d5d24ad81a3d510530d5d2486249871e8c9c80c84819920280a6e7e2e02c0b0e0480c038305c0f830b029f81f09c38034b029f8c8880f04454fc044240c26320120613195d3d024558305b1f1300ab6121e048c839061f8c809c5444fcf41fc1e11833f0121e4984414641d34058161c2582c0aa67a00c043184414544b00c2c34458a9eae80552c0a0dc5ae86e48350b264371581a5806045bc1b1abaa982816050566eea0052c1601828ac44018f62c0a9a06c023d4b00c7a098447c2c0a3a9594878061a8252c2594916227a0040c0d089362c1454fc14c4413635d0f64c0469d761c130170b2b0d012c60484d4c172984c6f07c140c1700415fc2c4414c1516229a02b0302c5d2c1e8252c0aa6ba527e32460357415052855d0d4b1745d23050141c0ac38340ac38295d0d4b0470e0d0500f270507c93845311908537911899b26309c8b13e111193121c2f046ba02de55427838b0d00b89de62c34f40d02f750d08b1794df4036f0d5d9310c06793a827458bc26eb6222c274be15d871939b7)))))
(br 142
(br 139
(br 108
(k 9 18 0x1581d8c0bc422e4b2b0bc6602070d02f170703e2208908281e1c806421a1ca944404fc0042a05791471400bd8d456fe0541e053303b6df84b07ca86701de41537435ec15b66c05054161d59416f45480c8836328040c1e575e24845344b329e42b32d78791712c6c1f2a1e41f6206cce0a66dbb6178492b170bc3380cac5d2c5e9e45c544b0190876058881c26a484d17332b0f1344a9f81c2ef20b9a1a866210d52d8c05cccac0e19944653d8bcfcae021a2752c071f8081f55998f61f6f168288b99384d212584e059f81c4b01456438ec6138ac2e759086616facfc0457630d0067f07e021e4e294be630b008b8842d00884632717c5cb51449dbc14442728821008780e0adaea3a05c6a070e9f803368bab8161f8281cec239f81c2b8eddc0b3f03b1e380e908288f62018138d90828f6078159cf2196bc0c04fc0e1a3b82af219d2d555e03b6ba9b85480d79340442c02062e0b5fc6c670184d032b210113ac980cce021385c2c2721c5c57012b0f13)
(k 9 17 0x7422ab9b88a059b1158407110f408ad838a80b1eab8444c0b86874ae1a8443a0a42109c2238bd249c111d0221e08a2822163d135f0797500a45510d03444742f088ac0b95a286a0a0443c6e8220d172b4517ef608a882ce83505075af0d8781a8a56be18efc350569b0d1b510780680df945edfc3d8885e0e2a4e1e644006bc3c0bb1a2958a2160713330428e09a48561d00ade5507055841d2101c05898fa3d938a9f88b183d630f48e921bc1416470e8162622be0148a216589d442724c4d24932e4a38ec63f816be038e82e0f0289efe4e1f898899a6800d1c9c269224d6c13819476caec623926473ed7845af13750840f4901601271440226221083c071505c226104c0515d5b4ec229f43cce8ba5855155fc34bc1705c6a0a0684404fc510a2661a0088436ba834cc92019452f1c0a8016b0ba28142b4bb706e540d39bf936069081a66daf20840a6f0345c6f0682b0e67920022e210d43e6f00cf3660b6e0d82cccfc33114fc336d3b112707e33511e421258171d8cea0045c4217cfcda0a223a0f29e110b8187f0b1b06c173d150ac1601398da111745130793506c35254aa36f210815ec340d808022e0575b72880300a7ef21a0b95477af7500aeadaae3b3739))
(br 133
(k 9 14 0x350d86a2a2115c7d3a914fc24350d4842b090446a2d9d48a123e065c8423d15ab96cc909d5c110f27a05153fb717056121dc0a6a971bc9d02ba9140c07a5c6ade42a5df48a923e00635477706a22163e9d48b3a3a828aab90277d43cabc8fe75031b171dc26cf5dd2e1e89c573a125ebe4a80a2293819242701ba8097702dd48a095c3797d06a164701ba8020b4517293b0455579216743e8d61404ab8ee5c3fbc879859d04efa362e0347f110ac28a20dc53395274360b0350506c5e152e52922d90a0b6121405670ac86ea5982e568b3a06c9c02229592a3502caccdfc951a8ac3a91674362e2d9d47ca40c2b06e2e1b808120bab95ce979c8560159cb72a1a8b656524ba14850165f0c295b04430ba854726a92008d4018718452b6074565214b0ba818f84b82808ac6a1586c2b1b256be390a9ac287f3aa898ab63a092cf5e0154431837156e541ac2839956706ae606e76156e1c0f316140d6dd8b0a06fe0d6bc920375273312b0a0084e0195158192a239a849852a8c50ac0b0a935e14716559c33c28935e1fb16541a9f94adb786e2b3086a2b7f03e353f291fd5e57b16152413af8af273f0b71bd793b180652eeea0187e0d1ddd4dc49124225b672c52a1f034ac0c630a9ac28feaf0f98a08b1ca8c66a3a8be3bbaec98c5b248695938bd0f4280c3e16d2401babb958026a530e2e1bcd9a5199a85b0a5d4443335270b675270fe753f370114452428270d1c8a56d2429752b2f41)
(br 131
(k 9 15 0x56038022b13178787e411729a411d83828663b0860f0701c164c05410ac6d0cc229a861287a4e048385214a69587e9807269980e7602a080ad87e5723956248bc9d7c660090c33274d10c1e078a81f0f0c212869a410711cbe0480649110045a0e9a255664e3d808b4571f3908e020190a08285613882021e126e48e399242b16a69041c159c088380eda0951c11634d034921110c0aa14d3310a2a2b022660705415b6f0d45621098b60e0ac8425135f0214725022061f8981d8c470ac0a0e9f9424749115f08e4a2fa842622669a2184e2a2b0b429248447c113305390840d330b61e0a56c541c0096c0c66158041c15061c0be4a12922489a4a26124241c6d139782709cbd7c9a422385e9a104013b7307150823b0113476411044a66ee2f8014d2b99807013b49057d0122b250ac09134ad7c36808af92a69599a485f0123e9a4a10812be085bd34572f9c84e4d332b030024939125b45709d7c3da1a69289a26998ee2d022869abe13524c61992ab95898129b308862230847490910cc2116311c22669a0869e1ad4a09a701293b0745)
(br 135
(k 8 13 0x12214d1c904853de188a7505841633a8280f051fc356b83416140d1d1f4674d25953335c212902c2086b5c159c20a14ac209582e55fc0d1481a3b9495a28054102c47051094ba8b87e6d18d344d3335c17009f8ea8e820da6ec67505c360d8253c7d3a91404a4ec1c4108a42da0a28215a6998e403a780f0b114accc452163c7134823f85eb88a1d808635721291041b1053cec432286d453304117430a515dcac4f0085ba8572f9088a229e57ca22b8fa45934d3325130cc7f0ea9e1e3a8aa080f048548a527a1149a23b6af81e210a9568a0788401454d33252f)
(k 9 15 0xb80c262f2481c1b844fd721fb1fc95170423e2b0300b113f2b898bc1ba781fc91f8883db82e088840c0b158840e858ac444c09c4c12de3da2a488a250ae8a565ebe0981c421444c0e220b822260b81626922289c23939288a565ebe19dcc08a656e54920984707111d4de15a2929799b68010ac84252f11d2744019684c2b210422d4749af09447492d84300838ad142423a4b680b15898564208a3e7e221b8441d8c170ac0c26018ac840b87c0b133f110ac11252f1a649b78bcf42295813f1179e8955c22128ad1d257cb92881384d6fcc133f4935cb928e3b183e13028a21604d6c8e512b11004011d0bcac010f8b45e272f85f42de238b6230e3987e9200956565e8a4a669a01c9c020b044011386e110b130dc922b804a41e9c491484c8e37022061b44d242dd40701c16268a7600d6c8b84e1d2411c369c69af91c4d5b870bc3a13753305a199581833089385a2b4f0b45606588de752715a4898582716888ce0200c921f8880600ca8eb789211168ae1c5c270e82bc536934b30eb5e4d2d03d133050561ff6987e022785c16d3c2c57a61265e17152780c38292f13c2f295b1dba829010b5bc87378059c6f05c056c0375050741)))))
(br 146
(br 133
(br 119
(k 8 14 0x1c8c84832392b174111d8945409094cc2712988cbb833012245256489d89d09024ace55c006bcec85004126e7209c041a008d454350044e4a62428dce4352b99837010549cec710784ae835034ac8c00928d4c4193b07e0d0139033ba1aa1536e215878494b490a290249c4aa613cd411054d49c330aa6e2f908c4e57974871f9c9bf386e27a10104f470a4d40d0f8a1355f27dd0341e39032b41)
(br 129
(k 8 13 0x17c06360357424411d06a3e0f85c367386cd40c06ae84c28ca1b10a066a329366a1252079396e8d87f85149aaf87c65072ca36148cf0a6a061a6147d46b38526a328526a06124e0d4e4111c81a6bae389270a1a4e76185351f03a3e1c80bc2ce8f99c9c439c4a430f3c29a818290d10aba896726c9d030bb3603851f03486aec28a4d4242c429c90a123506a72161047485392718405938278535390e45b2917c73123b0e2881b4114a15842905d04751c5d208360326db6ce4e0847117411d07fb73920a24511fce46206c2ece82bb0a4287c6a428d66c7681b294868286a61184c41d890845f11cbe623601fa7d2b8a1406ca12036053f0d11cc42189c8eee34a1c85053f5f352925)
(br 139
(k 7 12 0x36069195e4e0088e4657939d82e5519c06108362e3082e2e68553f37390ec8a55132aa07cd8a23b01b55510ddb230030f9d014549c0f08436622a9c806766eba49861056736c019f98ab70e07a38010d8062e7e0191c035b289988e2aa8ae86918031700c3c05af272742b817633fb70d1dc7e8e3a0f814060181d1767553741)
(k 9 14 0x57e38d4648e0c9d82892a7809251508a3527128cae827158e80a278709e36354741162762bcd412052aae861356b83a8723aa83a2a9859c15041a9f854208f2be0b0e4717dae0519291717405410820b0a0495c364a0595e0a02c240b2082c2876390ce0a826e2e1c8541e2080b20b08e64c6134872826b0a1d8e4826e3e9242954092b82e240e958d41a8ac257c129a8717705959194842b303242aa238048719353110cc21b80b0b122939084b32a808866a004e4149f8e95a08764e8159fa1956dce43f23861470dc4e326201614e40f308648a853b5d032370649d8c608e8dc0c8e486155c1d8e4746e850b890840215ce80a0917485a41d91c2232ee4e812860f0285948211586852856106e309f80871219f9a9c8ee1b82c220d3f1d411f0b61a471d8ae428d9c8c2190564a8a5503443834840a721548466157409d0a725f2dc381d0109cacbe5b0d23a0998522f88c6656154fc050d0fc64e45587c64020e8646f229c95ce852148e85f2b948cbb856028ad8413b38ac3c154fc046732939c8d815868480d23844a57c00a1a6a3795949183e55064d4c41f13a611f0f0e83f1f193b0b04e16d84145604e010e8aedce4dcfc1587c385f292cc561e2f88c751c14ea9666527004dc2942828523196cae5f0a4fe1c9d452b0d411703))))
(br 139
(br 148
(k 8 12 0x7143018010581816bc0b02aa81655154155c0155ddc6410818362a0f8ac161e00884140681d5c0106a891c09b055cc6326206484551505c55570842e32062b8641955053908f322bc3c2a451f05e19bf05416038083e335e0676ba4c85e38a1818021f4c876074ed741582dc41f2380db818ae470076e3a0b5e006360d828f21f328a8088a152f0471d0aae90aaa082b098855c06a442eb86444c0e3a322e9240f0ea3a081b0b0282e32720b6448e22882e207a48581e0d8a838228fb183e4791193b6d)
(br 99
(k 8 14 0x390ea08669ab60b6da663d8b4171b3914f5e2bae8a79308b69dc880785436ba462b96cc4089f9c81b2333036720f4187066824d0e52419845b403022062e2fa29cc88430b884030f4d11a8a72114e41e830e56268729210ca6722e9d872079db6c88710f176c47101e9a411c88819561c2c3320815279982a62ae19a4c824d24c22416d5b0b41e2183c54ec1c9301c310b110161e05818da369340de45c331d8ae62078063507cc4766ddd13ead8c4d933c908f21084df7008783fc7b10c0c36c887d580379171519)
(k 9 15 0xf3520caa51401150550c1b42c6c561e198da5f2a9d84f0f218322a22185142a67411b4aa1521bc8b81107e725b0113465e407d904411505bbf3920882ca36c20a208570102cee44412f96e1cb11083629814441b1581545741f8cd6c2a815754504344300c55151702e3e06c555484171546c2c186a41e36218821e03171540d41212b00c39550730e474d135e45b6105cd2314c79050766d2386d0d41452980d41055105f3a11ef48a622f415320bd1db5043c0302e825629858bdaf06d7c5f310368d5ec380b5d3686a0829c89936838bdaf0f6421103a6828a829908686693070011781839d81e57288222a0a998c40b0a82a0e76ba6e82f07d7976642dd782a085f054cc2d99a0868760edbb65881f32178180e4700e62153b00c0a7207a640103cac0c0a835e10c43320b407a095c391c0f070310e7223988873941054d0ac722481e5f3a068b6473311d240f07410142f2b8920f979d838ab6e69380a2f9541601912bd3a02d7ddc7f0e0aa050d51238329084464c487390340e0143544791933044160a842c60b858c9dae8010596e1c330707ebe8e548541e0091c8421ab00c5c65341d8c80b8a8cbc80e0a8ec64448eda014cc9a1583e020b18c2b05804fd5c331f866dab63681e051b40b7e2a8159d75443400934fc2126bb94e019bc8c028088435751c0305d540a0b1851c6d5b07411d)))
(br 135
(k 9 13 0x170d914210d85c8aee052121b712245c89148e4824206038720f8704117048e8e5dc07084e436898a43c5bbc9040789238e81a184213cfcda8903d041c45008824226208e40f0e80f07418918c231cab904840cdc2f0bca41f0472b94a240c04c414a02362103650da1e02474210f07c022a061083c03808a97a1928262f02f0f284428b323e0380e061ec0e765e020a47206560541c21130ac55b884854130f84f130fab9081b2809071343777130a40483c480e6e1981d1c0c1a84e8435152f431909e860826e1e0cbb838009c8d8e219064dc3c134da9e3227865dd0c4c27b886c448e8b8321b0823b10477123a2e2082e1b893dc04321e6e1c402190263a4e94a78481e38804d3891d1743030b0c499148943c331bc474f411d1043120c48a8d542848d464104dc8e9e7106a321d330823a19077705)
(br 137
(k 9 14 0x3b686d414904eda2900eda264c9b504bca109847274114841098270e9a6dd300253320603f1206130bc571311ca48c11cbea454a381a09b85e0987b2b8097ae826033107c47090183e093380ccc470ac2b2f5f6d490ac99019782b1781a689215818be332f6d43250041b808f81f9907da42418cdc07116d03e2b6921a69320ccac3ed2ba26174dad21a424bd498f8380f93c4826daf6924c8992715c0e02ce0980489991b4cd4d691f069136d0664a2189a69581826045b49abe0949b2601c9c4a8e6601c9c2625311a4092245f48b693bd8499384893271b8f839d978c876318d599310324e763e1fd044f29268e217c940e221b8442e32da0641100865a5b43b13c3b2719995d1305d448f9881f37099d9041304cec13416d490ce495f03b14b4b5e6c3be71f022d2496d531520994c1f201270441d309889d273b04c37170890cd7cc9333a4fce3e04c4e9234a676c118ee443a6ece00b0cd201c44920980939681192432264e099045c365606160458ca10a9982789239891247410cc623d99d0433a09b8666d254901c17335847c692266403904744d25612d0370e80d782d313346e824e1197c1d30989042d9ca10c24652038612917412b0305)
(k 8 14 0x4e1f07c5a558664e3a12ca06a1f8494868f62709a66311f09c840909d7c626a3a864e8230a1b72c06098d24ba605db4073a0489d1169853505c170308a034f09650b0526a1a3966b0a2145c23e58311d25429acd87929224bf0494c280d9433a8836795e9c842091d06a8e439c836218d11c2404b28bd090d8d66c111a8850c34a4138e91c47658ca4e1a04211290d11c7408869c9babf6109184f23665b74d6141b1a86abe310669a5a0662d5b2389a895f090bf4a2d1b6106631091d257b05)))))
(br 139
(k 9 16 0xa83d1cb51f91c7aa21901e153f0f55c0e958154432c623864a21ae382b014d47aa210a383a32d600c0a42f603c5c7e07a38065f829558ea2361a0281c21058041d8700a421a03edc1d5c2a87c2c1b07caa460206c043544051540a36028d6573d8f9081e0e8e3c8d413108d6cc4505c0d9464c42d0988405491181d3080a427e5715c7a1d0b41cca32c607cc2051841d5c114844f0715015851c550280aca32629a01cb42609a481a098ac109586805435e5ae5a133d5701522969e8421513c4215131d038cb1b682aa1de4ee0b81b031e8149d8c1cc960a0daabc86db87e0920655029f8f575440f5e4341f0421779053102703496d571749200ace1881aeb283c868c576dc496d19390031abbeb801030281c21228f62a3e058141530838f40304ddc641f12c32060c82e3b19363b40ebd2401058c21f050051c0f00f4f1f150702c07a707d8c64c5740703c64f208432bb8e1e82c320193c1c5fae789742103c9c03c88a97a4b69d81d511d91c2947472061caa9f80f010715c073b1440a1da5e383f1d1142c17050541de58c0e40cfc030711cf6510421755084470106cfc2e0ace368845e03a5642238cea202aa178ae4701af035d04d8a80aa8c221009ccca0a2a8420a02804fc65008e665051757006055d51790d004164704b5106c540554b10355c0b6bc0d1c140b15c760a2e08402aaaf02a02215d1a8f8154709c2e153b07312e46a1a8f85daf0301527169d8340d4702d1c81c8abb690e0d1930e3f57054941)
(br 133
(k 9 15 0x5635108ce4509024a52b1a99c09152324f2b1aa1421555d230aa1201186aa420e864d4c45d064a44ee38a45d14ab8ba336e359a416510c8120e95abc49c8432a8088e148e9583a219c9aa0822a78d4c41448a850565f1d8c1a315d12eee3e8569e971a92e209a86f209aa1e1915c4a4d707241432a8631c9050e1ca40c918e47603c8c72de048d5541907812350d855d354a50850441389a948421092a77355503c6b0aba62188138c4657419293b0ac3a828a06054d415054c4ec511d92e038939072060c4e4d505247c074030db73f4483d7921cfe4503570341ab887e570cbc80a9aa3865dc15a19750e2abf8194918aa0360b3b9f81605632924be8528a760687692630f414dbb78f2faae009f46ce403472360606e243957154ec143b278742c57193100c620a2aa050568a85030d016a2078561c1a62ba579fc8a31d707c4ab8828c34322819483e07c561a390300d2b8715c76620a92822e0126b690d0046a0a9e928ae0f474693b9581ebade2bbe87a349a8adfca41511c7f0f4aa097d22b487aae52760b804321e8de33a5df424492b57175ae1da25247d3f94b49c86b8f88a06520a4ba021740cac341a8f81a390349412f)
(br 135
(k 9 17 0x2a0a86456422e8c4438c4d43af6008765c141ed2ee6322b094311d8c90a28022117464350488406848c9482b210c99c23944e60f010041d289590805849580465748c210525d470110c5d011906c2cc403a1aba4235475141682024425241438560c848121084209192320b78430eba008ae420b02cca04e18caba3262004424a1942462149d8c882568a3e061d82281c4804a45d148e4340e8821a0608ca61c0194bf81094b1810ae86a0a29581e67194ce33caa78ce1bc3dcc04141deb8060187948c42c5c010430183c1d454f0523a42c656148da5d438060f4f6300c860f072360f01310b02315cc40431210f250061d88c84a44d00cfe7d2903a42428de060f095d6315c940908412e6358e8ecc4644c049489437b689702d3edc9a7e025742d07b781e2d7f22c4b18008a82d5c0ac493d1cc40d0fe9e1e01e9ec60d4517431170b4102a52036621e167602a3a3e8fa2a32a29487d21848fa2a0f22a6b18fe14be8528a762389e228269d5cc4641c3f9143c2a1d9c8343b06839be8a8768a523203c2a10854a4194d23252f)
(k 9 15 0x236f43914138a494c40d1485202a0c380b3b20a283b053101605415c86221c15059d245c2b065cc9218c76ba0658c293b450644f13c4f47450b311f0ec636f04a634d1db380cae5ccc69a3b4503e8e2b8c98848525ca49123f0cb18fe453b3d0706416119040b3b290ce933d0273da73b20a48e20853471292b0995d36a79c42c6d1fd341f379fd74658c13425ccc11f05d4f1f0b310ae0ca68ba196d6315c194d06402095d23144a90fab864c4944c231d8568208ca4830e04c2c418701416decd10ade8704a32463b1f032464108c830e56ba4380b5e8936813493b092161245c15059c0104c2e009685852618a48c8256fe02894010285817ea23814130bb311217052d00e4989014a405058321d82d49130eba3e6206068d23f94918452394925040391d241a230f607493b1902a134906852463f914ecf41bc3e030115c7f37a39487a9a464a5e0aca42b0c918293f2b8143272410020a2b0cae914128a84dc32e828319284a2882d705686520962432ba20a28182a2d11c24090a8de870539054ed247c24d0854250909a7e1b454658c45411242d090a94e45114fa2a32760e15ca4278e4091d3f0250e9157631b4494d15ce40f0a9d9e85d369d892138a9c82b0fae8a58c64190064e2315c5723192915d34944c6f085fc39490a4720f80d04347d054720a9da4834f4539f4ec7232032524d23252f97)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000000008104000000000000000000000000001, 0x55d5448000000000000000000000000000) :=
(br 138
branch0
branch18)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch43 : ClosedState 0 238 (0x200000000000000004000000040008104000000000000000000000000001, 0x100000000055d5448000000000000000000000000000) :=
(br 112
(br 139
(k 9 14 0xc72990cc2e22997410b09984b3383790542d274ec5c1d210170f9d8c6667e6a118542bd59ac5c4c109f82a173c8987415028848c04011d96a420f866d63a548842e26620600c5caa150141c978ac696655244ec5521084541a8842b22663a15c3a3d630537d0bf0c88398b81d18ab2100c542ff4a8c03911733136d1944d010d26a0b4b02e4ca789a984b019a47d0bed9f84f671a80dad321340c036901210046a0048ecc010ece80048c3a9e4b67074d55414171ac3301390b42e7a02e0246008e90996670f4d60103131551014131502e350525ce86a1e879cb33898a968171aa58142c1ebe83a2e1885c4f1d2132c1f4f1353810166a20c043e9d9a8021d9a8f8282181898a8350e9f83b7d1a8353fc76b0e203135726908578292c2ace2be0c3e054f0fc3b91350d45d9d07ecaae1d968263b0b031737)
(k 9 17 0x1940a1e634ca864b002c24b1507e0107a963e121a52c86010047c8402c250c5705a58bca83e1507c2b06651cce23d1c47c38b5908d62ad23584dcf35e1a1898860d4120a04a5ce86132829681704c28ca0a1e8d52c2e04014189a860fc711f35cea59783c80a0b6751690227e6b19cf502962f8240f82c0b090241444fc0fc44246738a5c14f594650fe145e86a6108020a10c244205330124f4317194863283b323e0cd0db405c887eae01d1daecc8767f223e6e06349944899a187e1a416573f030c676575d371307c020ab289a862ba59780f1d85815029682d940905a5c0ba86e1ba58811b8285963638151094c6e8113e96527416534bc309e29d0ac881332990902330914c2a40908465737139904b04ca8b92a2601412170242a98bc170194c09826fe045f867543054a6692582dad04d8cdc5114e040bec0d026e12d3c29acd08546318c442401b4902a643b603a071208eb54604d8ccd471e647c1bda80746330ae96432f4705e8625a8896438108d25a980525a9c090918a2631a574662192e04745d2b4c7024095a23031737176d228fa40901c0a18b50258e04dc4dac230249e0340d68812b40c8e8c66219782b93ed48c25ed484cf15a3130131))
(br 100
(k 9 14 0x5327e0c2ca0e6d625882641c0cde1a1872590350fc247604671c9643a2f3696122860913142110b06b3e47942ce509433e6aa296a6d21652c4307d84ce2e1c67c594313370b4431bbb83a5906c6ec30211a7c4b590b46a1682594754c14010a2726a0e2fa264e9c45135cf9aa98390108c48b59c9a89f532d0527d02370e83a3740b08359f0e8069f2d510074630bb8ae3b370c33e4b51390041abb9467c97062e1ba050611861a3185062f3ebe0442f3a061f7179f5f0dd07025a360040c01168d82ddcc3a83817923c7225abbb97e030e4c62d73244261f95117158b184a23914c01136928c060ea9806ee04ce42a69c70020b81098e41315b1430c20f090240c1f8e43b362e814b18406691dc06a2044c201ab05443130f90a5b3703060734677510ec0a97c5c5a1680a886d1581db1f42e0139d4fc880544b4721445c28c8844b4289184c0456c416c0826098047c012d51838b03a0241874246918c241607968f9561d0a8c68f22c17225a2e009c43b630586d9b388a281012d133745)
(k 9 14 0x8a31408f8391b17178812b8c4541aced144261205222a3a392745a1b518b0741d0e4d403161d896620e5c4394b8b1cc960dc8808b8e2430e4891d030ec772c8543b02fa2b8ee760e818c21d8131054a23b8c4e62c7c14078d82d078f8912d1143c5cec0d2028a5a479027607f1e8a314f0c48a021e26188622614477221a9fc59c8585e953485e6e348dd141d1b9141d9b89a3a1317072960e8e4132d4504c55cc1c9f91e5737006ae00d5c544c479f8dc6951408e90c582a8b83b171f77074c265810d46e0aa7639171a9f81b3b06d5c370d47554510b46b3e3b9b9cb5896269f8a23a1f944dc062c140445c1acf99bb90a4b02c08723b00a6b2d0d8d67c1b0b89c58721b008022617ceca10790c4c7c370d7173e008996a285c18690da886a03164bdd428998bc2f23311451417bb84bc2875dd160c1d48aee1b171dcbcdc1697da49b08a66d2a20d2065a0f12c258bba89f25a797cc4349da2a8d880f17370b27ca2830ec3741bb8b8371f1998837170c42e33950741d370375050151710835908ab98373ea2348742a1a86c1d21114e61d0151c70846a050aa423a9f0c1211d4fa8c1906118e8b4361560cb315cd6aa3a008a9084896a88013f833b378b47)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch47 : ClosedState 0 238 (0x200000000000000004000000000008104000000000000000000000000001, 0x100000000455d5448000000000000000000000000000) :=
(br 142
(br 144
(br 125
(k 8 13 0x1b0ec1a6e1d05a66271612c242602237ab096506e120450c4c7c0d04d24b44b1e46ed625844661aaa4793c11651e409295503fad111d09ef256aee4c3f5688898195553cfd1e0d3701070ca1f0d80454770389946650966e111f12cbc24733283a37010222f00e6922110d73e5ec6618b2d3d076422d08408a6809f843328480e02523290e140098c5a7a3b8b4ec4780839b80e6307e1201111d190446537098851f06efe852d0cc111b8f4b59c3c37044752c0983613339b0cc76198d80612ca1d9ac1a49844f4dd492d9f0b)
(br 139
(k 8 12 0x1e0e1d03d3e1080e2e961b670aa0e9e0f45c25210984a2f0780c7873010d87a49139302e1d014ec2b8a838051717c783d258158cd5dc0bc27339a0086f0a80df86c174a1e6e0345a360586c6696128a93e150d805fc318cd2c3a130f67c5c4212c5c369304c4a9e1e2239874ae1f87426020044c33251b06c2e3fa482ecdec65a7a5f3e0d4362f7f06c0b17334b1f412cf67c5c9f2f27c1ecf8b84a037e096fcfe362a0095c054cc946c8403808a5cb13efa762e1098d4a6a0966163251b0579)
(br 83
(k 8 13 0x35b2894173e008a8088382233868637c3f411bbb9e40d024844e83e07c3091985051841a85855330a81a6a0e3d9f0ce2f09064191b9ef28075517b580e2a03855079f33d105579070bc5505b3848362f1080f4ad60883621048691e07088c9a80a0b00ef2c611333f0f43231b581a05b19a80e1908998e829075180e2f5702c0ea306eee078fc102c1f81659a57907088d605509a86a1f94554258cdf18c7e2200f8a7e5581d8de4cc952cab0c82784929561fa7838650c1e8120e873e12ae6022a1e93e1a9f83843091092a58121f01f3585d10c2022a87c2485353f06337954fc3f3309250597)
(k 9 14 0x7a19284942d4cb583213c4c120e2f430499b0700e2e09951682833b30ccb42c0901c832a076946766518ccb41296904bc04358b4942d3d04c9509168385e03c4c4a5a410142d090a85a9e0e032e0b8cc071b8089e3307694416a8143307019505c661ba7c1c3b661e804bd2c591e89492191782f990746e0a8cc966c046730c09c9cf80cb42c13ccc6c6759178b267179a83659570a5071bb38d4412f01294b2010374a1280ca8075906b12d2838d80e2e128dc06cc3d0f564025f7696fe198b42f2905a2fcd490b413108fc29be790891e6e0a8021e1aa18381e431904a5a0b2e05c16c207a5c7c030c8869e1502d84d4078182941432f4b01e520d8d443970cc521e9a02c2aa92e034f89f090526e02033c34d550b0f066a50d625a52a848e6175927ce66a0e0520e37014103c2d2d9c02caacc3e24cf4011110463151283db886050901c0b02c280a0b9f18a63df089299886a3068861680844cc11198c83592602e62a26c043c354307024250705972543e0087cb2353f00b039f8880b93cfc1c010386a09480d3182cf46b0a8d41cdc338b9645e039acf82f0907ac6ee0cc04335918cd41c63411d4b5b6f))))
(br 150
(k 9 14 0x12442248644cb2099b8024da152407372d08612079686e6a0790c1c6100649252d059703c0c9b898860b0286a32eeaa0643c089286419179eb48250380e7e190f0100206494b954140f03c5c570c89857692f3728b385e1ac025e6e014032a0c97a881284cbdac491a4bc69511b8082c3dfc2f00e322f372545ea210c2c048cc268632044320e4280e479f3305770dd3e1280454421784aee860091699dca482cbbe822471b8ca009686621b197802650c66e112f3fb9156121300892ca04e5c7caa3584469218997633012f250583e1b97809025dc1c090dc04bd546514010b41c61054bcf41846c5e5a2b84215a301250a33301026c632318cc1f1c1e8d84a0326066920f9f82e7a01030849201451100e3d171080e3d9f01426128f57c5f191103a9f129684a424f836151092af93e2533477702c3201066a301250161a84c6546678e0de215f2502d012533470be0f9f58c727e32cfccc1c9f872023da3115100e5a21002ae191305a13ad2501c3d5708a5a21098cb187a1939378b)
(br 108
(k 8 12 0x8a4278985e999f04c02171ad6714132c82e5e528094ad8393f1981c510032a295b6f00c288ecaba8281d17598021b81924b42c0f04c5c05df4eaee0a01486fa31ba8dc1d547d1b90a130b45e359f2140f134fe289e15295b0dc42802520eb60b2e1f91c660758c14d9ac852020e0386e29012f08e0d5102c3701170d4171aad8385b070fc521d1b8097bf90a290a4dc589481d954fa8b383f9500e6a2f9f00d3f0ecaa7f14470bc3427844fc1a2c8d58c1ca56dbc47248295b1b818025e238dc1acf93f8a03417632f295b07754b)
(k 9 14 0x7d4b82da4c1c4d1406af3727e2d944fa452bc661eb1bc89c583d0c97866961e4aa00bf978455f2a82e029a82f69017f733f0341f8cd2c2c7a0d45a177f3a9f41717a28cc28171ac5806114b40d358b0b12ca33b9e4bcf67c3f09f22a20d8335b0f03c371616a28580222979e8008180203158b066b61e32264285ed225be8020f4325e96fe0ca2800654192fdf00c27261e018bc359786c5c010c834cd2c791e4191e8064c4c0b05cf67e2d6c05008bc198b13e66f2a38a720180110819b816074d8840282c5c3e22049d81f28c0414130b395b0dc091cad89437072f00e0c899b80e470c811070223b07098cbe8014fc442c110706a0a431975770842a1d4fa6e0e0ea722a325eaa0bcee0840a326e068220eb6de3490c0c979b81c898c815193723bbbecb8791d444fc11058127d2506e7e0f6200e2a092fb90125e055f41f0bdf424440f8483d092f0d4120e6e3203e1206088745c049e9782a0903e12151102f4a0937075b03d092f024278d4448efa09417191100c0910cd4bd1dd5dd7c0fa8e547f00b029fa8c456c6e060667423cfcd47a1f96c05a4bce52c1ebb80cbb848ec1c4317d320fa192822163d15e7602263392e3e00885940c07c24f44303eb62237070f464130c812693b9eaf8693b9e4f40119392f4529))))
(br 144
(br 112
(br 129
(k 9 14 0x4289e4b323290c4b0f8881d4b168ecf4a5168c41d429d865168e9e828b8cf10cca8a7622c7c443b19cca467a0c43f2311244f4488e84345853b1703b088f515cc32924249964cf5161427cc8c6d608c0cf474032653c94b42c33995f433b88baca8a038c41f118d0ca1f58ec4451a523e892248590cab03a4d95148d31850de21995144986be9e84b08aca167e0967efa450d08a7e3e2246086d68a37845230d08c4325b79158cf40b0687c44742300c1e05b3b781e8d17a4f632f49f5bbe13d9c438d7906bbdbb2f43f5a46624a122d8121f0b43e92e6074121f01376d6b62791a121f319916c629b1fcfa312f431cc1ecd86f731296ad9362d7f0dee6fa1183e0f868e88d47e793c036f25310508c7119838c68d028cee2319986b7f1bc2e1f5b231d08c2f4db79f4242187c1a3a5d8438d0916af29e4a6296b20ca521a330fc861643e7ead0d23094258f1155a1a194fc3e914fc45ad0d16a3f6f2523090d6460de0a47221ae3c94230f3160532d6868e8924332a2c6545a29d86b8d0e894214cb5b1a1d08d092787eb4977c35c68054f4692bc804d591ad77610eacd61fb5164964687c26b48cc48403c9a45463326465430b5ac2d3d231944f4303c0616fe024ed2f4307c1109657d09e0e28c9f76792648647561f086061781c25acc41736f2c1f4f8b13)
(br 131
(k 8 12 0x4c420503c0a098d50dbc353f826356f04c4235310314625010dc4c540090a28ab0f988330f829a886273a189460cdacc484152850c4c3f0964417a3f3c2a188f47e188f4dc4a960f8cc158cd5dc08b988c6e0987c7f99046b609895fc374501114feca2a1a87b1a231b89414b40fb191e551541494f70a8257f3e8c4611f9ac86de963e96caa0a6a078ca8a050f20a458d03c0d18a2854dc568a928081b988e20f6f4b1fc621e495bc1564550aad6010c50c3c1f151307)
(br 133
(k 9 17 0x35976663a1298ac81198d58461a0e87e0d2911034467a068ea7e4a06aac1f110fc948d0f9eb18de4518b58488f3d0fc6b114fc3e92da9185e450e24a9e8f115561f03630908c3300cfe463a18e3c63330fc4a5b230908c1f1d18d6a4a62b20b874620b8463a1ac8cc40c1f4884a7e2c80dae3c8412844fc111b8ce446b1e88f73089f87e17b5a44743f188741d3d371167d1d1892b19abb8623cd29421ea3d5b4a2a10c74713a8ea3bb88158c7147877713d09416ee94250946e7e0e8947f3ad2986b4478fe7a3a250fe992d8e89624223763a11763a662b6344a626a3a8c2716f3e8ca3c9f8dc3f4798c74794792dd8fa3cb784b76664689e4a62b2164717d229f88a08aaa3c31d89f948c61e6b4c463118d0a50fa7a348a7d63189b8668f278667518c686763044f27efa4a120e1986f670298827b8aa8141c311527e46221c694467a1881f2311244f45c032a8c6311f49422ce07e664a5a8717d229f91d88671c6544f1c5f55468888fb18061fce87ee24652124887a1d6303e92888fa3a3a86b18481d63310fc3f1d33350b)
(br 135
(k 8 13 0x9a00818026d0d601250f98878e601809f45411ad612217301c0603b980a287175134844f108a81203808014d2145650eee20cee602389dc9a428a359cc73011f4014521158b334661dc0f76039b845b4710184838b9995dc4d1a6e604b2bbe1be8250109835730d4b24b4219908e6079284a6608d34296b1313c1c24c4710ac5a18e21c41e0e020654f0775188857303486cafa120ec62ee0cc7d230918a69083bc2b99d4074c90c6e621c5cccf251bc59a8286e38831a7988a21fb8be84a18de1ba786e06378229e03130f1f49e0f050b)
(k 9 13 0x194041bc7e79a601cb2786a2f0bc6b96548f4238f6f27a18027106b9e07d3c6ae2118df0ddc188ccd4ca9a420045a05be80e0dddc84310385a7b88f2378de5a7a279d8b82dcb01c0403e58f29e3a3a928026e6a0a00407008299d3c1090c0bda00eef1e47815e48f10b3b999e108f814024afa0f276118d2b41191068e8917913034dc6b068048c5c4d1340412805fcb4bc540e889521f3b0ecf407c2ad6760e888de1508f1d1bb8979e9683f3585e867607c8c3a222b4b4a33b3d170f49a0467ad61b876a4b42d1985a7a498f838083e1bbb8ca9a428a128bc734c8f8deb24687c18a197898e63984e8c04899886623024c4940413015163e00964264d844256ca1188622601808010f9ae640a4309259d0240218ac812590c51626118c42202e6459247c18ac84c490290c243119a3c8f2301254d015229e80926374c8e60212448120111950140559b30020a591324302b189462120488c68ba24d8d6c1d08a4dd462008014f138b09373090dc05147c1c4f0f59c1f030cf9e1ce4ccede0fa783a1d88c626e8a1bd9c0c041f1cc3e676f1323e9e03130b0f)))))
(br 106
(br 92
(k 8 13 0x2a21651f4d531430faa23a886fa2a0a08415016f0867d152f3700eb6310665aa10453c2c3acc8f43330ad801ad99ac93a2d0905016017f0b22f6b0b414863581c912d016f07cc4dc3c019084f9b0c6ac240629e12ca18807632d0bb3f9b13eac256c2c1a9666c0e860b69e122d90842096110c1acb58c2d335b590553304c63c9ac1a623c842fe7505ec6fa1a8b2f2636a0bdfcfa7a0183c5e13c078f712883f3302d8de5f44f01ba96a63b63080ece01c05fc117502d6a63aa0f5dc165ac034a0e2f374b0143894cd5bc050d4052d009b8453c27cc85e7a03dbc9e022a3e8d49e0345e6eae1f805344f53218b)
(br 152
(k 7 10 0x6c421565218fa0d8d5d41408858468604612ea0a1e1f8d42a3548d647d0041a91ba9622ccd815f4fc1fa7834b2663604466314f3540a1a16961688f011505a1a27854021b3313c548d8698bc83500a78265a808a81e050047a2a5a25842aa4d9846a0a03c04f46c8c2a4cc6c0f2d07e1f334f0cc023d15118b)
(k 9 14 0xea8b12d16220048c090893ccd6c0980a8b2d911fd16467a1e01d6c31038467a0a01c62f23d4b59079074b04403160b48c278be2ccd6c0525803167a2a0b4142d2589e11ba8c54c240480e3105970c42d1882a980e118485e530398a5ac821118086e0513e2cb412118b2ae028253cc43c22cf4b43e95d46aa25a2cf40425d1848a325df6ec4d7907150361ea9c5862188433153050f20e478483f37848d48c43314b5923c6222cb4ae8fbb0024a84a58620a1ec5918783d0481c14010494a0104843637d074b0991b0bcf4b40e15de44603162b6f6a0281b0510a58366d846b612a601d0c07050360a963a8c432ba8c76cb6a69e038420dd741b05b091808863248d1e6e0893c05235b0360523750900a465b264d647808c6358057412614f37310f12c6a0287e374b07118437117898ca430dc07119fa5848038280a534b992198ac8b604828dc051f50c3e95c040e6eaa0040f80ab81cde5c04bb8b24795df41d2c54a43312d6a02556164b13c6a0a7e463887aa6278a6421e8146d840110822231b0f01e549796811bd002463a95444cc6c562c489846c023c8dc2414cb4610a83c6e2c44459acf4612593c258c4f07e9e12112300412d8de44f3f092b47e2266de1a89612025bc5e4592cf4258583282a5a2c6cfc8df4028dc371bc165c374b19212052b56a46016c5e54ca40d8280b2e05a58b65a91a9b08090ccde0b2e0dd5c36962183517daa592e5a95de4460aa6b202c7cb26484814b52315c571f370f310d)))
(br 100
(br 139
(k 8 12 0x880d5b2f29848cf93e2ee2531b1c45e0da981a2e0091e5ed68a0b62f3e008536b350ba586b2d0985a2e8a3a0d81b352304c35231d014491e479912f9f0469f911b0d67379344a6468a5aa2258712996a286a3894c0a5ade298534b1d1d8056f22968b8461b80a53232d0dc53230d1b6112c0b6f1d8960741dbc76359180805b585fcc8d0447448d89bb792635978de6b01452d08ccb2ddbc2d457108b2692261b8ec52984048c499b96cb46c3c02924221e4f995148d1fe7cbc1b8c2461d0f0dcd1231bcd6111d2f01d6b2d450111e490f13f364900a28981d6303ac77615c3a0d673727c0d1d11096c6489845e178683a2d11bf26bc8b92a5105de4bd234f8dc0448c356c45651b15)
(k 9 16 0x12d730bc00898fa181b96b98281f43225242c098b402e60a4dc2d9c0b6445ed6038b4042f430040e171682817a55088c9f0188c13932d0b1222f1f0b404038fa545e864a863932d051ac2dbd6c0e808172d0b7f01c462c856846302968020090e8465008a8b215057f01205617d970fa1a1d2c893119680780c2f4a07986858c61231d0d5032d7f0341e42a7cb5bcb121925f42c08cd56400d84753e5a2cacc9f3096b780db0968855b597f0d48649024611b657d055300e1516463151700422058e21507631da505414c0e6ac63b421a964352ca99181945e0235371d0d47726d4c073b94eee95641641d35073bd28abf80705808242983e1b97b183e2f23090d0dcc20f01d9c1a83807356107ad8e86e4d82849b88f8c66a0e23dac0a46b206e6aee13e1db3528b89bb30fac83a6a0e2ade0146e361bb4424051b9181a02dc40b35371d1ac537100ae246b2fa960a8358b8a82a5eca3080e2b2e2fc7c0f8041c012d730f012a627c2434178994c74014e81f09070f01f070f154313649510345088d6c744907584170e8459cb54c6105ef40d027e2110696c990a73248a11d37670f0b05c07090dc463287ca22f090d28437091d4b45))
(br 115
(k 9 13 0x11418828d80e228481737148da5809075319a295b01453290701c1a918c409074b3728a78450888a28a989813534fa48aa613791012a65510aa6c20e5a25a2c8b451569b0d4154c08d58152d16b62a8623e13d551618c5d2dac0222a2e4433aa92c3b8b3f3705b534f16c968b1f0e296435085d54a512d16c20a0e3a04812920701231296aaa845105c4a48d1188ab51dd50d53e9219c06456100e065581d14a56d2c20b5444310c66c0a6a0622e091a9489e17025146ac20ea62a811171a84636c208a8c58684611899263a919d8010e9188805011984c761cc04012911004264107c44756c16c999d24ab05b4119b7952118fa28880a551b0d0024631007521f10ce2463113037160f9885a1f453b026d60122e44452084cfc74dc4f0d862863389e4d31371bc8a37c983a370dc22269e16cb40c7c0d93e5b2616c7441294fa78992d0305070f)
(br 121
(k 9 14 0x3a918d8ec8b3a8e8764b93c82020d87829919a8ed64631d0ec1e008cc8b3b1505a1e0d48cf3163b22b642a7c970d8821b0f03c3e51593f490b42d488e81e328d52c4b5503e445c0912d6459078e9f80d92d2ec22aa2d2e2a37a2c3fc462020e8960acbbe82a0e87c581e5925d843a623e6e1184b4b8a965041d0361e075052ca646ea02a610b918dc58599306ca60f05c7153592310474c48b0a8361e12c1e3630a981e827e0a2a66b3e922a83d2e2d00caa0d87a5d74048d65df4109665c414ba58034b078b32e3e2a52c1e2e620cac20f1b8b370d082fa3102482311d462a76218c82b63a107c44b2d9488b1b4bc68369712e4b6f10441497d3f0d25cb40b62c5c75847f378625b8d26c43ed1247c234c73c7130a7dbdcc1f0c63a9f2d1ac9218a19aada98de0eb583ae22ed6cbb75351984fa7a94deb67f01a9eea820d634c52d6406ae6aa389652f447d1d7540b8eab3aa1aada585b32de45e2c74248b81a3ad8aa966a52c8926a973e2a0b47c2d00b992c495d10b1a62248294f01a5ba82dbb11a021b938b13e9e185329f1a44a4c7c992183a032a27d3c9fbf9b004b32e004749b9f2d5b0f07)
(k 9 17 0x3c731509e2f078a8461d1b44d14b4231b08c7e0548a5a3ab60361e1513490ca2dc688c6c341686d84548271e31b50f08c762a2788b1e3f054ae2d911d0c45a119946c34dc2ac6ec2048780ba28c754494688e2c118b9b868d82fab2482a488e8de310dd508d1e378e82a0f148681a626e829609e6e13450744f370229e261e03e4c4993c3c654537150261e05e7c261d1503c0f1304c3a2baa27cb41e098a8352400985140d1688a261e6f1e114dc9f0042e3a0d8e66545371555104311b08a7e120f86212b613d2e1204be83e550498914dc8f0d82e33090a48f11466131a374f0248f8d1b86b08b6451d5041bc78f2410fc446eaace01a3d8418684634137351d104451f0d8e62d94802a537052b6459508a6e3e5a88645298d090f104353ea2cdcbd278d4740f0ba7cd51d8f03ae20e8ddf4045e5cd3e37083aa371d170ce6e6aaa2aa3c33be9b848a80d370e86b3e3a83a4fa48926e06b6e293f0eaddd81e688753e2a351dc76b3a6d4dc43f0eb5b78a66b06eaa2afb4a1c437675518d6c15194aae2fa2aa25d424155bc343f2d8e99835b1a8c5c6605c9e5298dacd5fc3724892ce26c5c3e46d28293f355b6f0a43a3785c9e1aea822a8d449069b835990d43409438d31594b07))))))
(br 146
(br 133
(k 9 16 0x2a188a4645e2f8d82f84928ae41070c4663210824368eb201d649f39185042f295b053432114c5e121885e8e0e8f85e5309595103215079b912921c8de2c2d9481b5b611ca9c98323f8a4dc0aaa2368e250c8470c888b86e890861232330375723948c632621fa083bb83600928cc17008c236622d8dce62c0b16c3459082b6520e0d964954c0c8480401250dc66448255947310b6375941072f4f0041a4289464290c8321a6e00abaa20281e240d1121a0e1441a2e82393712a481b371980e234f86eba622d8753e029b9cc592222c8b1982a896c34292085941890712a980e13cc41886e829e0e0c4820e2eb25e86e3f192240ab19483848070901c82aa025ece308a4021cc88390b4fa489219ad8685214a79649f4581a5eb649470b2158508955028a829a7a0ac861890d9f0a6b65244882b63a0e265dc5f178620e521a4be143a321485246298d2532f0641cc4940da885406a881a326203c480e3481cbca40d82e2c5e72008468e0e83a09b9a84a1d08e410708c232fa3929480f888c4475f2919072416111c52888c4318371422820e52b605c1232070348e184342906ac838991f02c5c3107198501432071d02562191841907064bcc4962447068690d19076240d0343a22848383f0b008342f2507f768e460345c3e2e9774a4507312900e1e590e8421b334ba02070d41034350b224045d19393703)
(br 139
(k 9 14 0x74490b2382a1d0703a5f022be2a9a4a0284a2a450763a250e58e11134f0762e239085a4a638444c0c1089894d464070c8469f0d24c267603c15cd1f0541b01b0a7c14e56c390786c068d8583a320346c2d1086d349415298fa1c8b82319928d82b38160e64404029180b4f9c88868861d4fa38761102c9a3a10c444c641b1888c2f8cd1c3f0091a692a784ea18863226028861182a69289a2f8584a4306924167cd5440d8687467510343a06a8809b195c16074f01a2e0602c14d464c41d2881e21244542f45193b0640b0cbb82108403171507c3c64572886a320aba726e03a02b62d868159f0aa159f0d063115b1d07074499f4701c723b0ec4510d9842aa638021711151d01f8e24454444c642288474330d01a1e475f17c8ea2228141321190b4422381a06cb524446abf6a17464495f054260133b306abf4faf83ab6a64a068ba0a838e8ae3b3915c0e0e82a0ec6249c8c6913b19376d)
(k 9 16 0x2f4309e51130b1b40700c6ad20480e9e0f8183e6ab2861281c039a8685a0fc0e1a6ad21866c6d019680d03b09a4d524448441c951ab48229113c69350d51430b164ce12834d418874941d0d5645a0eb64d8065a35490440e019089b4f428484f072889e0339170a21a2156c7491069c9a8074f2540c248681c312535594305531b4289883e098bc0e025200b69b86d4a86d012fbf05eda068624818838484c01d3a6e122101c4c7e64084277e031f6904a9a368cc3731570b626250c4dc1c04492fc5f04a7ca8024f2f1132a009781a18c8991b8f81f010c99c009326919375d1304c1367490760d1283e0eb633a4a982e148fe6e360746e2e3e268da4a5a0616022088690c2423188e4040d9299852148346cb20cc823a020e082b620a1a78bca8ce9202c9e2d8dc162e0580b38111b10c5c290e80ca81d95308f8925782d9c492db0a64b40c143c990da039486d0fc3030462a5e024a84203c481b292a05534bc06224541d0c13178178780e8b323e018bc2280cc41c0471034e20180a289e0315114063300c4c85941d048d4023b999421a8a803291b894241c55b3d22ee045b41c9a260269e1281d08ae1b9a8a97a18c83bea8dc5c27948640c894dc3c1c0703c940127c869e00879b838a7a18434f0f191305c29078647f0b8ce1e026e038dc2e0fd3c6401f73ad3170f43030b0d41965019070a2ca370e50c5efc1b8b82a14816e2320e9e0c81c070ca18dcd5dc0d0a43a8e0e83866278d48509071911a0f090541a363525950555)))
(br 139
(br 150
(k 7 12 0x316101c54070f09415071d184011e8ee4a07150020712da8783e179e9c831010622a0e5a874943fa0c40415070940e3b72ae09e1e452d03c2a1d329082a1d2316a1e1502103a78d6d584c51c131c84a460bc54188084c3c014517e8352105c39189a8283903978a8231c8c404420f8987823010b41c428b6a108142a456519)
(k 9 18 0x6c238d8282a1d13c91238aa8a740789ab81e11c55446c041d0b026011d036022a7a0b8841505c0c1e26320d43ad63f0d43b22078742c1d3d01e7d13196300a012100aa26a04f00a8829ace801648b8053f95404fc170d4fd1c6c343503c2a19990682a7a026a236024a778035b05c36ae0d8d51ed4ef1ac0701b54f11c4aa2599441281ecca29e1086c26238af7203ad80946d43c0d808368e28928b6b5071508416251d00bb2ae4855c0b9ace82107928142e360b81eb957070d03e42078983e2e10814966a31aec352b82e0f5b660843402ca32625a8b50503a78160282c451880da8787a028ae0701cc406d454358053c1f1e8045544210088a610b1d026c63103c350b828567404c7e42c6ee00c5c0f9a85c148a16228fa2a1fa445c1c64ec19016191ebe98cec7e2883a8f3f1d82c1d9a9e83563188cbb8ca3112c2a0f9d0d80f01004c25987c033a77170d73a773505c020d1b050548f06876ae489845e1780a1f4b9d245dd8c5cf41da4877220786c6a7e029e8598605598ec1f02ab82a0f0d414053f95c47b5878bce86a1705cc676ee078142c6574e40701c741a0082e80908689413075703413571682e0b40c5e17be85a2e2a0e322d87a151081c3421122261606928b61684d5cf44f2d838e83d2d1a83a422b81e3a260b49e7d150719631223d06ae892ae15c345749193901c4885804745d249c9223e8f40a8f81e26ba0763193b6d))
(br 133
(k 9 15 0x470c8f4c60d034a219250f8ee2c8d82cc60d170c67a009284a150d54432ee02a4a023e8482a6ad25e1086a1f09074570e858346f0741a12153d1703a190a9a83a0d0575486875bc8a7a125e06a3b120d83a3d175b09e6a322d8645403d16242f22a5d6c388bdf471451909070127a008aa120e9644a6ade008b27e06c1606054d4652a8d5fddd1c2119068b8fa0d5fc8ad20a874fe19128b2353d772f232900d0c90965541d0c9a86a892a40d0e864d4b2063e15c34163b8c8b82a0a8788e0ad896fbc612c83c2a3503c092cd6ab868ad6b0ca591ad6868c80f4f0ee9e671a8a9640f2ca84c2278bace61570d012356302e3503ad198913c45890e6610d0069f76b6035cc21ac8b2f362895713c971a8a88de921aca38091ab18097d174f203173ccba6b5a02eb23c80d1a135aae32520e6212e1aba06be8c4294484887624523e13c04b2ce149ab781889b115c231fb5ae88957490046c5c090ded657173e82e322e8fc8f490103d7d0905d63149e834d48f23c46917d0680b4979c81d5919caa020751cd4510d48f1a9ca49140e8e4b206623e125ac160105246390e9f86f2291a380633a4842ba3122868b8b20a9a83906bf8394906b7809788f1d068c4551491ec247878545c192623e2a224b6c63a6a3f8d6491f8a53f0d6f09f920d31590741)
(br 135
(k 9 15 0xde1a82023e8c5dc019684f00898ce0e1e0d80226168063a2efe0741df41715c6b5103c044c0a53c3c1cc42c0d3180204804a48c0d50cd601058d6ee520082d74c40d2bb5a63310ee6921451f024014695cfbe23e8686a1a8ba26b9be8a81e7d2649932a6a284b18fa00a29d84bb98a914024030bbb1db1a784504d6c68120a826b55cc41c03a68861d03c1d8c4d01e12ba46004a10b0f10bf83e349ac8497437d1ac0f00ca40f4d09176635695d7484c44c0eb48541e3684d0c0087bf86d431a46b01c05cc862afa18d34013b452f1910cab210d2d643058c91e28864524611ca4c9510c98808da10805740145084ad1905988f9122c82acc55c0454a422c48e94215049bc8a1a9f58cad3e95cc4641c26bbc3cb210964a4a20fac60e004030784ae9185698caeba425684988c8980f032d28a3e8a808211d0384515c54048ca4448e864ae0641c0cb58eb1b68320cc795c00ae8e82a45074d2f25)
(k 9 16 0xa8b84c2d2f04e641b1846b151717b28151317a180e2f0627d1513250c20e26c745a26162ca7c0bcb41a179cbe848da17bf8a81a154515cb5069883f1277a685b13054bc4f08e12b20c51cae2a0e524a1c82afa13584c4060a0e4620a0ec62189a8a838d25e0384c5e86332e268ec1539135140ccba3c4a621a469010282d9c009c89424a09b46789050d672165a149b43d2d80a0b5d391644a4b8c82cc47c0c33a68594d490040c188021f4923d65346419d348247882ce921059c411c874b40dbc248f912570d13464c4143d03201458f0c4768f490de3167030b1705c7a09169040b565ac3d0b494041b5085bf83609224ae25024b297190165a19636d0b23e2d07305969e8259c195d4d20b78360f8483e2184a683276414509e3e2c859470c29eb6524a0496464c41c14935c44d01135240107c576b00944c4da16a62ae9a0c5ac2b989147c04918a26202524a0ec97316b08c4a0135aae62021a52e623e10c3ec6da0d2ba3e7f18a68c8526d0869e128087292269b465bc2d00c36cefe278d6fe2d311046d5b10544013b450b13074b2291c81cacb58396b0a80bf88e1487e72b6de1a4631d6d1a40e52038b4ed14631ac3b017f1b49a04804e5bc0701ced14641fc8ad6570102601232900eae038c83ac6da1bd5c01194d252f0f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000004000000000008104000000000000000000000000001, 0x100000000055d5448000000000000000000000000000) :=
(br 138
branch43
branch47)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch75 : ClosedState 0 238 (0x200000000000000000400000100008104000000000000000000000000001, 0x140000000055d5448000000000000000000000000000) :=
(br 139
(br 99
(k 7 13 0x2044631b50f102463100e9c541343c81268a9fa885b87390669a411c8ee0c4f548a283171450c3f419086d409687e4180a687958219cc38390f830b03706368ed02830f070161e151c8390f0541e5323a33d)
(br 148
(k 6 8 0x1441b0d1ec511b039881e1512462a27616d74e4311d9440398f581a390365b0d150c40306c14961aa2ba824d)
(br 85
(k 8 13 0x1cca6134416d8d2788e0d1b050422b0d93c052d47146be7a02205335d0f211336d2741ed4ed5745f6d4104462028f48c47816d5060435440fad862be044cc3788b68a28220af86806533d3903d86ccc760ada07b46be9a0344222721c926269f888512de280ada1a8306198ec72238ec72da1c87a24a3b687a0f68c92752b4d5f08c2f8d81622660f48c22721cc44ee740025e0623a494574474d310ac363b088928f24c141c111885605230d022467b021e4e883174123c208b8be0c041f91cecaf1ed74af41035b43f23a6888280e5348e8c392048c3423113d15)
(k 9 13 0x5607054ec4195876410710d1c173da3054511542a665f6d05a1e798117cf272158f60f6baa3522f0114415a885604a3472f8ba0868068d888ec490683623020038e1088c1a680111002421b028682e0d8681a022a821e81c82208ab05151107b1f05211841e56054ec154d034151181017150d4101733f016611ca192c2046d8414308580b111702c113d204146c369357d02561e0810d1b05044f4035045c86088341404540d94d842988a880515288a60561410c406c15043420868f446049b720de0e3d050a8312082876391b4b4111ca681a822a022b1e4550aa382a310543504052580d810f1540a3d151117738d0ac11288085600444e61c209d462c20f28c2100988a866056341e73a306ca30131514706c151c8081b1516889e8254220200b09f8c28e2a985442f91ec4b651c54103602044022a7e471542a0040ac283720a83c0b0d905856c110081e4b2b1093a310223f2399aa8d80253a3a0a8ae80842a82022583cac7c510aaa85119416c2360a3d810d23))))
(br 146
(k 9 15 0x62941958421519052061600d03b894c082802bd20cac1f2049c569b8ed020e4d190c492449341b03948180d1b063260f020a08c4e1b0044e72088ec27391f17c76149348c5c0c149d8383b29268987607022461b02161e0f8522d1384c0c2930848855911c38c086a15844db0c1f46aca39124d80cc3021a520aa62c87e40868668e17a046424432050629172b006178272f0f0d310c41e078687632ba031090f2c93c08470ca048923de9882e093b2907034922ea2455159481807290cc621b023622564921b90a2381c3e2b37594183e2b2903054b21cd4a0c1713942022ca0cae74bc264a41c2a138022a2f57456521b02820e4195d449ca0cae948185283174648341071c41186878499d8383466042c338bc0c0dcd99c14670f8bc2414869c90a07e0741472959534b)
(br 90
(k 9 15 0xf808360e674199c8d94c9e1c4101b892081b20ae99ad816576d5045d335112466be19aa519aca0812a7024e1a08d0d28998d855150cc5eb28208412a246aca9a381225c2406b60f954130205237011f0dc52470dcd9471923eb7124689e04243c891d81e069b83b372d9128e53b24290b32408690e3406c48528921ad8868e49a9c67024eb20e08416878f8b26f534702e108f8cc0c14afa48be37a3a98f608ca54c0f308d811ae8dac8365300246c213aca0c08686f5287d642cad8b28e522780d81012c88e5318604b6342d006b63b23a043c206969d1a19a964c936f5927070508612150247c5587d0212962e82424dd9c938a30112c5c2f01801a58b8be74e42a81a048416d0c1bccaea043caa26d62d029490842a2681977b01400898171784dcc2e888baad371f49124b20a1e9a0781407a684a05460269d1c0140a8cec052588d051e45ebc4682b081f2ac3e2e6e134684d68380a4d1ca4903a04111f0911d641bd277c8e42522050a963d842096142828b20925d0e42871a049624c835744306c0ac86b4b01ade1f0514652814321230445e2ecbe72110907b05c523cbf0e478165c849c81072d62f8be724e16a72223e921491a2f8143135319)
(br 76
(k 8 12 0xac1620c5c64110227e258115319492907e220446525357c12cfc3409c03170b02d4c44649a238647b158f56c2b06ca696193f12c5b0b1840b03298cae94918074b058aa2da582c340b0460d34cc19a8c0c5e1b05997e54cc6c598da99380213092130f270894d011249c54a67a04e13030f049274b9d1685f2120c3d34ac4b089290105202362586c8c672d8899d224a43c9c0c0a56c3c4c03e148908819382226a616478b41f054bc042f29c68020d089194623c2d4cbe4e02c9a1501045465f27131939)
(br 69
(br 160
(k 7 13 0xf40f12c3f23828f5441a06844643f1e82b0314c147b76520120a52149e87a29a5806091e85868172d424025204868447a33024611d4451058680e10a1e161a39a160db414d2c0f0b0d8133044048c8f48c05b6868020d20cda32299ed18b30a86999c906408285905530027e4703a8c148180eb2198fc03178860e53061a068072983114b41)
(k 9 15 0x2b01700879ea18433080d4c368a502921e1629807124bc080d14a9ac81483c0846810f48e52a6c20f604540b534660e01c223e26968189a9207c330b070b4167b021e0a01d6400a08a872810f0fc0e1bc485320868820f0252960cc820e106c65495255044296a68a40c5f06124240b0e2c210a1a9918020d234520e088a65229c689d7db40700f72520067b5305110a41e929a068f40d248a41c27518aa1484d68887a158247a1a299481604a58891c086db1254066da317c2a2917c9d24e46401958460706807dcd343c2753491908501a4878588e20c081ec094ac822409485a8fc7a47021ac208902aa2a03dc091822821aa6a240838b0a980c8c640024632238642c4447204346cc7448440d33070f050332a0307e824707206322081a110381290733a1983881111c858783908a981a331c8588e158bc3505452d74391589729013b9a68784703dcc9d4d24641b4720c8f5349c39b688e194d010f830045b6c57c49470da9232810f0a40916c282e4ea61626822aa2683f11330a4ba820e0d89c2d0b030640ca68be190b0f49006320c944342708e1b0ada0892411064f68534108681b0d59410221a06a38c37206c121a4708cf422a21088d613d848c94a9828320d144cc248493a0b2991948271903c2c19533908e510d00ca2224a872515d4900c4901dc88ea252822c8a60b154b2821a048162232248442a8244459412907814b67))
(k 9 16 0x26004140784814acfc8e04d7413811914c03ea4244cf48ca409a047a462889605292084b29813f20ccc444080902410a424ac5100ca6520aca604820a1485605414700129398300c110500c0a52028460401419c8cd182a1340e1e5620476198ed1c3c2c11cac0c04868467b021087b510358424b2a620812016108e663b0f0ec1f86a0ac838287e0a70246330a202821a0a2663b0b29814944ac35051c410ec3c23998527614a7e1a82b20e961d8e427009aca61e81e0216460386e7613a3a480e3582c1787d0212a6461a2883e134d09c811c8f8270f130b01a120e07c8c7639234811c8f8481f0b135311191743303a682b014051c47008c802273d00e82288263b195d02c070500e0d371e8c2f00a0b47330cdb44b11c080207410d00905530f41a17a3ae8960ec420253050ee0e8c0244e5500c19d838074b8129000a687c184093878cf0913a9858822082ccc410705d1906848854c00a081c3302962386441730b4332713c0442060b51a2785a5c2442a60a22064540a0141c0511c65341682a842b270b0f0399717938122d0504e1e16a640852810703c2c39179654d2d259c3301619533b0cc004131a3f473b064258147aa2195d066048c07410f4e68c2582d745312c1666064f6048c25a38834b0103a08680b02402061300a123d5300a0b09008f6048c210148e0d01411c80a0b28c5e967608e122700c190627ac94c0105410729102860501c368a40c00938984f02161e09ccc12198581c0380a080e0540504190b814b115ba7))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch85 : ClosedState 0 238 (0x200000000000000000400000000008104000000000000000000000000001, 0x140000001055d5448000000000000000000000000000) :=
(br 142
(br 139
(k 9 15 0x4d4428c849c3a518444c1b06c1e219904434450d9e92af8421087826360ac9c2746036a25b270e8682d91c9fac44006a5ec152f034a21e0088f32511b253304c1302c1301116d3b007271144f143159d14168cc9c5b130f9302b2d039b8b91b056270f9312c42070dbc998683b1993874331301c360585a070586ccc9c3b01ccc77ac4408998068aa7ef266360b454425e1b89e221e82d01a3bb044cc3c96041712cac7b1785c8440809f840978085e0e1bcac871f808b802364e00ea41510978a279018b8a5009fa046cdc258c206b619a8a04745f1f84c3a0421bd6b62aa88068a815e4194fc0e21af0337750042102801052d0143c9f8b8bc54514086938008352c5c4216c0c0d17051d06c2e26228208a0e0221042a2660ac42e60ac42be0046c87239599938025f198672627461088202af8cc5c41010823317108e85a1f8b504991f99939323f02e820226220025b460029e260141f025b5a498428e1688af8360d9f836219908451968d809992a689614434bc028b81f1131ca34d07c454404fc089d6dd2a08a68f2410ec45b4013f8029a0ccda7f0d792081a269f88a898a4d1b4a38e1ad142ef241054420f0fc3b6d2d8288e68159045c3400ddd187e028682e0222e64e0fd44517516ca26d111d0360f06dac2c7a07eeab61f9d546a20214404444c3f002361a00401053f753739)
(br 131
(k 9 14 0x317948069a09535dc4100a7e19393704a12153982601039343c19258820242168845c85206790720808241404d047c071280554412f43810134db904464012d6aa168120e4d010f25c08774702f0f02a6dc87207815b4644b0120e25ca9b4014d0f816f67047251b80117878022a5f044cee534825b855b714936e477193987027130561e5a09d3027251d13444139f806d643076f0945a0968d34270984415049280f1303c0b4a158494838082b2f0644c070d0884e008980e1a10c1c442732421bce2b792c08561305e13431117611810992a6998261d238b2130083802198665e812b0435900a58541c34050a5294b01c140445056c6d0862617cf64a0b94f0943109581a68a3770be5626720382b04873370de9412024307290b443508241c074d1102d2b03868020487337010729134012d29486a10711ad8145)
(br 133
(k 8 13 0x1f158188a850360b0068d2a1f030b74e752283949d802c370ab72a02c3629674a83606c1652b7ca1fc5b29670fb58a25b3303002b601a52550a51405a4bce485001a71c986430083ad8188e06c5e67853140129035b0fe66a21a1559c17bfa890a018bfac2f0194ad888aa02e7f8537186d30394ad8185bce9fcdc5b292f754112a2e1050cbc1e0bd0c0c3bcd8362f01ab201c82022edeaace00dcc7900d04340102c03416f1114a69848ec3c0701c2f11091d94a614103295b164ce2f0953a1e2540d6c2f4334805fcc50339b8380886038084948323f0039f8084948883482cac0e1a1f874440581c04a6b43482c0e02a301d0b01113b4581)
(br 135
(k 8 12 0x159cfe088da3900534ad140c8ec3c191da28323f8b9641900232ce1eda0e1b456268ceda161e369350c2b450242e429ec84135bf0c01670f076028ae626064e4823a9d80a06415ec0b03c040d0dc04159db654451c8456d114e43311c85368c33208864282a687221a6c38420b01c173f05670e43b1f15a2888054104c6e72eaee0445232032260051424a44380888a10f0a8268a4a9a0888635bf92834802de1e0e9092a699875154121ca3450241f80a28c9c9781b1100589a1b6801bb19a6829930bc45a43c1784a421b6906629930090129129b8090d8082c4408b489a0ddb70c36838129ae669010a43d370b6f0f6701cd9cdc04a33d2906e521a1f8647a1f034ac6d28534ca03935cc6d6901114581)
(k 9 14 0x421103178dcb617944a302fa1673f838c8329509442190889af812838c8b45e5884a32ce12bf8e60c89834222504c222180494bd6ccdb4128ac0f9f808fe11424a400d181c94bee445510260e03929425111190fc15908468d7c098ce0772510ac5b8723d181bfa226b686221699d0e28bf8013fca80c1113026d64334404bd6c94cd346d00580898020e52b6052020b037f0520e148444d141b83ba9d8114d1685ade134ad141921452428a64c29115b95051110b146335b288fc041beb78a00b6d18da4d111ec163775191313437870529ace13932022b04c6e16fe7502609998265194808664c6e268165222b60602727460099e0a5ac05a4a34d2b086267504c4464bce414894663e0cd34b4692f012d6169325e9b0bd349c2d26b482c111480e6e9b0cd346b16934bc046902202e608928165203fa4a00949b8133602f346b0f49c02122e494cd35bd9c3706b21a786e020e520e803464a09e271304a94a4440094844ec110ac1a11732ec224a66b6265364e01c37364d2b0ac259b14a2237670b04c4ad209834131108f6b0b49b477635a8ccc9405fc09e291e090709c4d1789c9856431a4f40ce120e3b9309a3383b99b809482d039b8682b0d82db42b05805fc136910c07011e94886014d114581)))))
(br 144
(br 139
(br 117
(k 8 12 0xd205c7c0d8f4102322208687523208f8118d8f20bb3a08682e22aa1e482920d8f010926e228ea45174102e0f77a48363c432286c37045cc5d541c3c9ec34421ed24ec7909dec2793878ea79078b83823010383a918de44ca1a360a1949c8f011226e9206cdc1b230d09c0d8089c1b17a52b41a912d0ca4e1b06c048c44f42d004362d7901c1a008e9b83687968023a168fe0f108d86888051e938a34d2d01e021d8fbb06c3a0e836a376068023a36a3f15e40d06ea4108daa88998aa194bc2f2d3d13c5a8f19898432f14534198796808051e968041e9687a02a21e842aa050d1b2325)
(br 137
(k 8 14 0x8c88661a09cb4664a0760d930c4dc2d110102e273b0db2226160e8863f23046d20b0d2b0b4020882c56130665a024e0b48c0b16888053c96a43b068664a034cc77260845a070d1d83b01132ba614f313700f2612a783f1d3b1888875089f8022988c88163d9088a2285958697a4a463e1246211a88747b21011140d6926959de09827de920d07002009f91834109b8e92c78270b0b4f602004270e96dd8399380c983894311d97f1a0344a472a2464dec11c8834510692968d8283608b78237604f262225034220d92d696800c9a48994676008560b0d868360d8054a4e5311014de004bc9cbd1b25233d)
(k 9 14 0x34947a104344903804d10d8f2a8d10d3d450951e0946cf54c0840d008baaa584647a08c4551e88a28e8666d2a8ac6d2a92822253d124162a734da022a83823113d4511416a60045696530222f2d0081c744b50446568a04494561584af64501211b47a0e2ca19a5dc9a23323062f24aaa361a1c45e96159ec5e420347a460de56210d4101a3d6d11451d690015502918020b1111e0523251c4fe11a288a560454c8a1608c6c1401155c4997f066460a4a06c9423113d2d0447a02d2c0a5293c8494742b0fc6c2d108423a33094255531791543a084364a0b06c1625550a6423e662206c94452b0844a22958f8331b05c8a1b2b08471108d92aa827ba85a4a360a0446cf48c1bc5c8f452b08a56258dc68aa07caa2e56052311e56029981ba906c142b8fb52723c378b82f33a5c68051f6a3a821aa22284501210f401412991e0e1b858b86214cf4171882d288c6c530146c160c6346e0e02d44953c2b038f4710dcac4a129e8d8253d0f4ce16a61c4040e3d4513c251b052d0b41288cf4793a9c4146c2192c8a2e368d8843a9c46c1504158bc8438d48846c1b10a2b488a1b08c5c1d48c6c142c3d3983c828d92a98680201c05144f050f4050701c1a82259142c5c25348170141211d61)))
(br 133
(br 125
(k 8 13 0x2083a164903e16620d82407875a4360206c3c411d2b3f002c2076163e8f0f002223b2207c21a794243a709610c4768f0c44918da8ba31a705fe9b089484878156ecea2a8880d2856823a0e0386c1b05d28841b01b372907058485615848210115b482b092a8d8061f07c561216462a88452aa8d8a5070d82c24c423508466207c2c421b0ca714b8f954cd38c795e88560ba530a08680b8187c2c045dcd20685919581f07cc43ad24210c441a6b0c5dc75088521a0de9d5a620e3590c270d0b0919)
(br 90
(k 8 13 0x2c8ab0b138b81e591f0654681e5e4ed253234b2532109d1a11964adab468b87927331b001034b908a1166f49c6ca11d410d01436092c8e2038906c12610783ea5154a564ec86ac9b8a70f10c1e9e2a86886b31a0143427a5c060a1ae4c660d5384878a53786a9d9293034cd649c1c028783e0503022168f15a3e0609d1a0e0a2e0bc9c1f1d043bdbb2356817279b81e4e8d07090f223bd00dac078fa35a4338b84606a6420342327090476aee13835a40691a984e21ab4dc1d64640f02c742103c24640b1781e242c87446848cd680b1d16464cc0b0336e6646a98d2532f0d791dc16049641cdc0b164ab6a2783409192ca9827592f2325)
(br 146
(k 8 14 0xec0e2086ae81f2c86ad8ce6555022022b0ac210d81e1603221043602158d2019c46d94b25309012d20140504170b0de686918b2208a94407cec661e159103c05152c83809070bc0e3f3b1321207331914c070dae87e6f410665617a12d253209791869383f2647e32ee6902e764c8c8342c0e03801d3f586a08020b0b6d2234036a5b4100c1e170b0d231d02b0900918ec0d9040444090e81676320041b3b0bb4f9b0993165042aab69482278035a12220e498aa220441f158bc25a42ad385c6c170b02f0908d3a99180e010e83600c7c5e034e01b7a08694802286b41c010394a04d09f8e8298495444342986de40d113300655111853214e6c56550d294a55495859770a37a3633a9cd8591b553f09006360b012325)
(k 9 16 0x1c406036410d12808665d8ca464a25d945e1a1224a8cec052c80f0909d66344b8484eb2ca00c2c7c1f6c09585dce20941a12a336006464a1a416e20581868d217a8820d48681808192c818380e210d806021911550360b298bcb33626c340d294120e5213612464a0d8841b048086445559c05048132e52824a6062080b2e20818e8035301a46250b610142200c5c842abb8061656178ee537100b551103091902e0e08655017141150020e0b0f00c00c34ac158bda4161c4350404190b50591959286905958bc3424032ca3434a08f81a592b07db0eec2719b0bc008bcb2d2e2058e2a10bc05a4109c43544b2088c81aaae8211dc170b1c54c242094c35666c00505361a291280b839f8073f0c86841038a809070541a1d413f011155676f0467e308e61e590705646071d8c85904c98362987c248c0f80c05040f0843350958164101030823a07591741f159184b7868711f1dcba0c91848971f19ce20f0900fe71f1581b9888b2118b2158220212cb339f8b2090d05667091d83878670901e120e0e81c02832e0821bca03a0901676b0230d90404fc410d1943e0f4e0652b60681e719905c422095c78537105132118cdac94070d86ac806375b23d2e129e4a29759437f))))
(br 129
(br 112
(k 9 15 0x1081123090f4019182444764e2483e34a649c444c03e640646070e20f0191848260911250b2088229212e62481604938889822118492b384a0b014030b171084e2903e7b17918684e2311128487a070942409058883e2f0f4148d740903c9cd20b676f07a461eb9846260f48c0df2646120269cf5cc340264c1c3d0b81eb7bd8491948463da3552120704c12664ab602c9c0588928d6430583144645463b1e4cdb4063d270bda44dfc271e8ec138882276119e85876421386550918685eb2938880d08d683d65232909450424e13c244c0519c251e4a10cd75a01c349c04b599e0b33130340290edc0bb1ad25790263b51938881304d58259921938098d0137a4a00c2f69a90bc244dac25f3c35d9c790859cf1319f4e4f084131e4b6a00c6b292343e12420f88646b4b58985e21087521f1301486b25e8d6261f0925ad0172cd283e5913b53b2331)
(k 8 15 0x8a1204868feb21e4222c988684b84b08970927948123100c1b2784ba86b28d26105efe4b87ccf79315943250247b3d02db8cb84862364a0248d070e2970925614f07b4b9184806691c40607c265cf6c226dc41f033daeb79fc1c4c33614a6dec2432949846dd42106c6f0f909181f13a348504216908d0f9086c8c090d92b098868071184d8d8692b0944b414861978d071e84111b79fc29752342123310d0fe2d3d0381a2331255905046250901c4a9e038064511062522e0886645270de752288918674f1940c9424340881c9c0881c113d45731fcea45038f44c308199c94b41104a5a061288a1a169d9322752098524c938222608c68384611251f04c671184ca7252d3d0f0b))
(br 131
(k 9 16 0x9a1e538a85a3d81c5514168a82407450d09c26a1049fc8a8600e1e6e3083d0c279650dfc084a40c5b01d850dbc0d328823f0386521a08694a29587b0d17e521896c241d30908775d1c56cfe2aca05f7e5201ca4242a80c5e3a42008c43113048021198412b6552d23c01310bc7a155741202469a1894e120e1e0b2012ad38386f0f83d673f80d68e8de1a0983e55092341ea94134e5a4d012315370625b092c80ec22a855c3310ccc20f8ac256c3d0c940bccb7eba2e8ccc41bf684631290ac337b735b16dfc593f8562f5b00c331e80cb2b67f1893a184e130745612808b6490cc944c0187caa2662d61b837550fd08cc622a90c4c2759070f234aa23c94ab139acc5dc01b5831592715430ad8180bd908ee0f9541c138a507013d2ab380e03868aa4a496f3f8466d1940701031ead8a8d6650f49c5187cb42d3d0f51e0f524dc1b8f8f6b4553107010c4478e7466f7b0121003433b918e21f5188cb4ad146406119a08689564423a01a82b20e039ec3e1187fd51238846331507aa8489a30bd81c0387cc22a87c5435040401054c2068e82484612b0821a3ca4882520e16884612b1c4c2124a0c86b3dac8ac821a1b92806aca0838c2123d8372939818f60720b880aeb783d231cc3cb208c04643f09a01a09ecfc3202378647e3a005041ca41528c7a5a01e61a732cf65212460c9bccc956c1d1ebd5120a80bf8021f0f609309085a41591987c3408e8c664232048cc6118484b22d6f2504eb25516c610cc6879192701073105)
(br 135
(br 125
(k 7 12 0x5e1a088421a3a8821aa20d2461a52149b9581887c2442e60298f5fb9bd9da73671cc0c04561ac3e42074224639969581a3108d52520460d6f730f8880b48269a5c4041f07452e214b9848d24d216519)
(k 9 15 0xa8e20300c5c80c043cdc9400412d20183c1c34710dc3c6903250540040d94244464289a425190314411691b1424a112a42226094041a111b0f0b07a461e81ca471079ec010dd4868108648c24941401068020b454bc9425088152537190252d088781e3616ce0185e251c40d7b0503643030b69094713d828a84311014692f710540af60344a02d0c44240c6409a18210d0e60222320520e021b0500c339b1c46e5a21889280e13008b422161e1c4060f0d148464a00888e67b0d8021e160943c2902c940cdc06c02d21e0e6d21a00884a5ec2302b00d4b4868a41b2571055d0041a05e1b15017b6e19689b361e024a1280f25010461a1112b48c836030a41b0d06e024a111e8785b3b78060f052361a14836d2098dc3c1c06909230eb881f297b07868520e0a08c6e1e0509a7b08da57466422c8661a36548d236198e84626c04dc3cb2124a17964039b86e23252c84c3c0380828772681d12c496abb23695d1accc8405218bfab10d64233581c1f0985a7b8886370f34c0c27b880af603c31448f27b880a006a422d21e358d237010042c0d740948c22d2079bb3848c988062c8843615251c4423880c54643885c0c01c32269e13c4c6c3c2c19036a2194e2361502c3c348c20868410d038a80e1e448c8e8188246c344f4d839485a03425ec19864243c1516812330d1b250575))
(br 115
(k 8 14 0x12827330d03466220dc6c1b3f8459c0d004d64a5a1989c2e1b2b0304a3b011989e031303425016f0669e2736812968081ad81284efc9c2b037f09c12968ac0dd43b0ac5c24c8898223b6d45a901c2208846020648c222603845bd7425045bc25331dad80e12856110d231260e193b750648d138385a6e0ec644a46113105a2b49838260680232224604774c4074464493071462349808c9da28f801068cc6cbf0183876038cc6c070100211868cc6cbf0183b7ae800b98380e521992ad82e0b8c81a3624e349301938397e4f0b40c94c4118681a560348c941d508b429508b6b40c84e1b12933107750524c2223076231b26c234d6f6724c76014374e06405bc8d6c1700c4dfc08969462634527467606423a26123453d)
(br 121
(k 8 14 0x663e5f8f64ee60b5ccf4360d928890701a25230380e6b3b591120e3b198d91a5fa6dec11928f8483607011361a1b2ec0d890706c9b09256f5d05a3e0d8682e13575646449c68a789002e7264e0e07c8c2d0b5bcdc94c40c9180e039be4c009e91b983dd2936120e01c04ec0f60336613f0dea3013d23290463719224938d22489498093839884ddf80eec2d189b8620c90c7e123d23255b02319b4934ac4d918288091c899e11c8868d94e190e84e569487624048cc624e00936123129930700f762f49e7e168bd9b1b0d232575)
(k 9 15 0x1cd9c734514a23015b0f653a6b389afe45490e65b6f09d14342f0f82204984763e068a409119504c765eb60bdac1264c4626d209a343e0e8a862694a0e49069fc4d0241c1483a4835140713448c789c9a07130029a128a865619c9a221e807116d0186b5a919897606a740395309189a07115b43037360f4bc099b6701d22174122646b613826072b17e2613c2b7e9b2f017f0b4421ea3c064e16cb5cc5d2d812ce3096cba11e0212cfcf3601806b686de5596427939ac4c5910984123e03e1336036f00d1e2d43e079b09013137250264c84938b64516c8a4e86229fc6e5b1bc8a3d0486800d487ca90913311bc625908da90f98898318d0908cad478c4466e024a04c12624d92873bf33ad809312d9150e75ac0cee64e259b14a3d0f83e12e68a1cc3e922529d1a590f989b8125931462110966c7c2c868f49c93198c412cd844247a02b61892ab623425150c1c1f098cee6089280973450099b6703f36621cd2514dc128c42404425cc7c091e83e3dc31640d1e84b99386e228f8f41889423117309015b7b0c4230f445cc4a049648f00929b84e0259c458f7306f1e4a22866623e92018126217a556c0945434d0ce3109dd42402508ccac75024c44c048ec3a84e69381e938ac12ce5b22b98920fba89c98423b048275916c24c62409ad88a1f3996f1459008f45b090d084265904988590189804a9092523142560f9521f271307e50899380e023a83d235b1f09116919))))))))
(br 146
(br 133
(k 9 16 0x26d642b32136b2467e12936552649c1c27137324a623b1906c0106d651c2c8f81cc4164341c64150781607193b370cc62298a6330502c36aa0d8bc1b1729acb382e331d916365314c34029ea2ba4290b6e338558b1b22c2c8553510911f938345c166e7202327875f1d810c8edd651c550476e8e3a06c2eaa0b8bd647717a787205cac3ab2060280c771dc5e03b75947074010f81c54ecdc06ac8148b299dc07ba114cf165301b081f1dd66740f964bd175f6eb62e9242f02e0baac581b0b829654c172f6714d3c3453458be23772484f5386aea3a8a08320f86cc369ac42cc369a094a3b01486820e1742c5b412ec8a5b96d04760e6e06076470106b48373b0710c2395ac83f5900c1d6ca2825e4389e20aca38821a165041c17cfd1c17ae8855d670d5153290163e0ac2c820a46c61410ac2c5c064ec0f389c8585261411f030ba322914e0d5d03ac229034100f0a89eb332078083e92079640e9c55292146e1ba483e652a8186809c4a9f334e0d194aa1f031931070e42926486322b56427ac89e2b4e4289c3404de914a413d383464c41c3914eb28e0dce4472b0d0a74f5913c541d04bc30c2807430e40e1a52255389)
(k 9 15 0xa594117749e1201b48335b44aca188903049a41f04a88587233a8a140486d841b592516207288694812213487b4293c45447b1481217853905c620759430500e018bc3107086f6924e1d1903e994929856159480e171d030b08603248f892031705253834324e620e0a066320cc65344c07064cc947b024572a2a42344c38736207030b1628e3f03912cb0305295b0942b0589834938c8acbc53bf05e8629858153d44031780b17a3945745d01900ae858192407c0c2c0311b5a0fd3ae8c839885d070ba491f34cba06167602616ba05a2524e4dc3c290e2eea20394494710ac770903a285442321483ca21347403179484c640a8385ea24a863f90c090300c640e8187809a18cbb839128863226a2160c82515078f6170394ca8671911c323aee0a042328a048045607858161d85a72323e06148e451411dc1407a18042c5c2505862322627a2400a2a341fc1ebb4e9e320c45232764107052049c8c979baa84d053498407128a84a209f89a10a0a38ec7405c4c0caa1385d7c139d8587e0a722187e0a0a985042d014744a828a80bd0f347c009f829cdb81e07b2c4a061282a6ad80087a3802620a8163a760183a0a0b89d0ed740c040a2a82208aa1f0105c020a2dc7c0ab63b393719a37390cc2b108680574470cc953443079141f2a859ba0f0b86c1407854cc624ca692de85326af954139850403504722e1b8545520868dae84a9a0ace0057791068dc0dc7e743755b739016531f02d541b06ccc720aba0879a8e4c85f1105254d4f518b))
(br 139
(k 8 15 0x56288087c9a46288022a760ec7c2b1551e027e720422f512b085ec51238032a81404fc052a8b8d9b4030375aa20146cfce40107c5e172b00cda53a3f288e12c0ace2285e3c379526f1701004bc0d457455028aa05790e40115033f02a173f07410d13406dc81aa2822e8baa2761b4ece5240063602b61e8361a8e04c6d44da03d7277230ea6928030701e1743d3c7c16bf816070681e02ba0600894156c0d9042c13c4d74040f808683e0d06c0495440a9455461050064f211f09e2a1b074701c0b0044c05058047c8e075d3b31)
(br 133
(k 9 14 0x2c94b3831212caab581931124e42c15868523a19c04567215aca08621d8525d249c82103316b03b1c819492439310b1c406228731e920e80497248b206de15a28683b8f4b8a2289c886b20662823e018ce031b08a761619c151e0e886b2390341052391b00a5567478532a14515742916cb222a8ae8e40d04341651d0e3900ace1157472061a14434b2398f41491243b0cbb84e24956061a361dca2b22c81815041d8793c3a190b31171244a009c9dc1585da7475908e8f594911e55018088e0195e7f593f4e9586a097801b50541e59a706807849665c06520a9650a2c8781e59038901f090f13c544921aca387901849649e3587c5c3645d643413c06ba122eacd38c832490541f27ac82ea7193100c0487862b2e6610121e1945293b08a17ad81800a940ca474454ba3d84551505ee29710c0c920adbc0bb79f8688610d3d1c4f3b31594107)
(br 135
(k 8 16 0x463b1c8f8320e115ec008020919230048c91b7a1c01451f0303c1c86cac010b031700ca23d0584632260541d80a28c97809890c8fe453b07290ba451f0b81c2d1748a3e2c838c8a21905ea2178cae918e42ea885d1705410d07c262f0382f1d142151d071901d34018bd44324d0bc8e17a883e269784c65748c942e808862e808c80f1b0b01442150651421058420e65c5a020b19031f0b8023b0baa24a0f9ac4d02d753c0f27d38420184918c8980a8fe491c0d8ba9e1e160128b5a4f1145d0f25c0c265901f367709a7190731)
(k 9 16 0x723b3f1e8b60a1d85948ba231c868940b02b84ba62128a40d12ae8320494895340f5cd14ec0b8c816195d03f3629e6ca74d26d7464242343ee632b2620e2a50e017304f3f23174e49a072b144761613c7c3b8f174fe32621189a62070049a6d730463119062b6510c4640574944c231c80d82b78320e0c918ba721a1740e16038b6163e05b380d808848c3f059c959481587d748c94133385d19438f86c052d19c012d0f9320f80ae8585a1f073103072231d9f91c0e3d9ac0e7a0ca2452390d00e4d1906b1307c05748c94bc0c8386cf60b016ba05bf9d8290c83852051b0a2052901e25ec1911e76512901c3312166205c6c1902bd8ba188f84c2ce4012520f12470c80a07e9d1e326221e3c05b903f1e32729a9208c0231004e46403272021c8642a4218acbd8b414292b09432128a8461481aba7206805042080988288a00432524615a08293f0c9c80222564720a0b4e464c40c06848c92386494c402c482a3272923e07846b6491e81e00949342ead989283d94918e4392e988c898720d08c720fca5340d412b08c7232064524d23252f09225096e534a10a8c8275911c244323b7804ad27a9cb23262410797)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000000400000000008104000000000000000000000000001, 0x140000000055d5448000000000000000000000000000) :=
(br 140
branch75
branch85)

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, false), (166, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.Board238

theorem omaChildProof0 : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.Board238.result

end

section

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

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
def choices : Nat := 0xedebe5e1e0dcb4b2b0a5908e8c8a88868482807f7e7c7b7a78767472706f6e6c666561504e4c4a483837330b090504030100e9e8e7e617110f0d07e31502ddd1130e0cead506211b1908df1f1decd9d32d27dbde23e40a2516cf312fcb2bc7cd35c912d69a1ad71820392928e21014c1d8bfbd1ec343acc524223f1c32d22a9f9626c83b75aadaa22c3659bbb32e41ad3dcc93b9b6b89ece4d77d04bca62b7c6b1c43c466730699c5fd4c255a84740b5af34453a6dc0983e49aebc51baa9569b53a6ab57a78dbe5a7158a099959d6b9152634fa4448f73945d5b54645e8781a1a3896a92688b7d97858342795c60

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000000000008004000000044000000000000000001, 0x5455d5548000000000000000000000000000) :=
(br 60
(k 6 14 0x5ea5890121f25218847e0982829e5389b47f20fca649c0fc6e7221508a4dace2e1ac6e5b3f9ca843f256685b21079c69355a85bc2fb02948385b392a84c4a4ca8407255933)
(br 68
(k 8 16 0x244fe0a5e4946a27718e58517e05853d00a657724cd2cd0f250a30e854989f6113b8dc0a12b35a2052ca8484a41cd10380eb20a43c9e6fb648dfe1489f8c450896c5b357f01155e2011b827ca03fe1fd32bd5925b009283f04835430a05008b20feb281a5b13a8403767a09526f2010257971a44020e9eaf1beca43f2128128f8256c22023fb0161135389260528e686a11d157868869043ceeb207cb6771ea1fd69c4b88f2c95ddc8fec7f0101d4a42c99dd1e52555f)
(k 9 21 0x432f93a22211dd02366b084be1707930425b0707c5cea7208a44a22fe4e42efe00a3c391fa3fc50a932f85955008fd262044c03e2852140273ca49927aa1f2a9e4930096d1e009cf88b6392f9258f7607fd7605853d091090b8447e213924814795f638040297e44f2c700e8b5841892cb44ce4983a1b06e8a8c4f2cc49082fe735a3c155e5204c1478a14e526c93c8a45c9309af81f07f8080a028a442b209af8fe247f64e15cd6ea05e1eea4f1fb489dbe3487f45c8fede4078fcbef2b22b9ac1fd3c89cbe0081ea30fe4b34e27238fe880fe69c8fa20a412b201ad0fecf2da1e6bc079b5e565be1e44eb3461642fd17dabe1c7913e8834c521e115f2dbc91c7f635a4dd41fe13cb21fd9d44fb64af9925b271307e3a5d40ff6483fe02e565138792739028b5878396413089657e4d9a12c1ff32ba9b439c1ba2cd1f188bc3fa270f5e56c3c8f433e70c960e5f0906b34930583544776585350e4108c6ec22078655ca429370e56c0caf89cb30a2b8740acd288b672851f1443bbcacabcea2fe6826afa332832521fdc98ca39698fcb60cc2aeb790a2952853be17c8a30c8fcca148fec29d16f0bcd4388397dba17c866143c6b428d5b4226887e392fb287e1e850a5bc0ff5b7f250a43fb0d5fcb617dd085dc9bc4febe394d)))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000000000008004000000004000000000000000001, 0x5455d5548000000040054000000000000000) :=
(br 90
(k 8 14 0x4fe713ed9205106d6a101428491eddadc1fafc0b7782359935e8f68a2d7de40d53d241fd6599cbe790bf2135193c09238be24ce2fc865f28a7ba4d45f1fbcd785b8f1c97c2f3c496058f1cb582faf339483f1ae099cf293a21e24914a46b59d5e14ba43cb0b16bc1abe3fb12c727394903e285215263f3c9023f6f490f2bebf1f87e2fa3c7e7a1fd848f25f0b2fd1e10dad0a6a3fe317c7f9f5eb24e0febc1fdb3442a10197)
(br 60
(k 9 18 0x269904c4ed20af294f13cd04f8933d791666948eeca2fd3b2541cba844e2053b274943912844c53088432529fa25f94eea2503f2dd2589592a70bf20d3cc8948aac712828ce750bf4e2ca3fb104225b1d2ce7143ae594316ae99555e669555f6214ba46512d6976e23fba11541a6fd26cb1d94894253f5102509d7938dcca5581237348f0940b9d6fd78ad8983c705f21304a52696fa29c865b914a042932a243d07fdbe3685642107d225535ab6fc6e833a8371d84c120b8b0ce82d1049482082c3eced2728a1e4a59a3b1e49caa1489cab22833abb88aaf3283b5da5482ad7767a11a2cd2a8ee1fd8bf4af138d111703fb6704ae51a7507f633b44d21b8a4d6552104f29d56c59669025533564f43c2ee34a42f4219a8444041f8dc04760fe9d522344b2022946ee50ffc041f91d8df60fe9984c941d55e9fa2336bcea1fd89a863477f8ec1fd1f9d523ae1723)
(br 98
(k 7 13 0xc8bc3e66d6aec66d687f6020bec475cb34aaad11c892392027def9485d92aa214ea1d651f05cc4649a5d4c117e79d76f10ea521756abcc4072e34d13485c108882e19a49e86e9c01a303cb91088d0322b26a07c3fe066ef9b828d25)
(br 54
(k 8 16 0x7f6cd012f803321303c260051e64498903e9b47078fcbe210fe247f64e244eecd8b1f84e3434bb83c013487f63baf99867ca13139289933a1e3463a043c22020084d7c2709844ee2e3b83c26e552e68a2090cac74687844042601ff45088084d26aa4580426bf5e016470fe397c3fe5380f058097c8e134f11426104161e134faf6504e94af2948109ddaf90ecd8d772654e04a9d321109a793929a803ff5e113a976c177cb07f495ca12899245fa09d2aa59107922a555954a408d450ffd7b18850faf89694ab2613a2caa11668b90a8109c222ecd19c3e3fb8f0ea2e5d976faab8d05d5417e6951a93af7779)
(br 84
(br 154
(k 8 15 0x1221f9658ee4b1f2f8be37d87b18842f2e83c66516919c7fd0f9640499dcb82cb4892451088253d8cd312588ffa2f8fc0023e31e3674727b1892d31a194fc1f5f0fcbe360507e1f2f83d8da3c22101fd79253dc6c62284d64c76a87d7e247f92fc7e0641e4f05d1d8c2986cc2ce8701eae87d1025578646346aafa448e49179640c8b8658b8c83d059da5c433a3d5e523384252bb3919c125f2ec5bc80ffe25e48e0125)
(br 52
(k 8 14 0x5c46a799cbf3c4a4be2e359151a744692212c6a8a2d8c2d8320b0886da4e45c5167872258d45afeec1044b265b45a458d7c775d8c4864692922be2fa34048bbbdf94d797ec74991a17451a846948b8fc4aa305d1a5f05e45142904a6ac69147af5902ec1044135e725f72a2c1705d9d1218c797e7247a2c72fa524482c124ba263a4c7e0fc7b268b2fca5a434cfa2e528bd149)
(k 9 19 0x4c8a512319290c12a4c3209615e87e431f3d0bc261d0c68e135711c24319c84c7c6c190faf817a558c67171917e723e82048c21b1f24c5c61198d24414c4e58524a1490229551b1115402870b82e5f90c7f322daf848c21703cfc4a9b5113a864285cfc1bec3c951c910e4265f008f8d87e0f41012856107eb62e0485ce4632f8042ea21624d8c5346a8ca20225604622e00ff4f635fdd89363a785d7c44d410c98e4a38b2f8cfb578ec2e0ece5268b2fc88cc3fa251136a711a9040a5f6384417638582e00b2d469135af03f028045c760fe8c872161c90b3855dfc88847e920099b58bf910a57e050166467084a72d2a2e2b55ebb74e589404665ed214e47c1cf2452ac12455ebe47710e51e132385d49089bd3dc2694ed686fb0587c024f1097c2e83c8a7a1b2743e8e4887d3b46e2ce10807b595645c4ad0d084320a310e2673d2ba78490b8ca381a1705d24441cc88f8611f0c846be3409469289e5f19b044f05b3a749d34808943182a8c8e8f4580524e51735d10424931c998f1e24d0416c753129328d0415514dfa4b3c0b33c14bfc20dfc692055797e744a2628d5e25354685265c9a344a0285d5e25139d4707f26291048e57b46346417ca4ccac732ce4390297c4ccf24d7c2e05911f0d494ad374634e97f4826a168a226441fd0a4269d12848011c9aab42c492106672932f8044baa4492639008589425212f6959)))
(k 9 18 0x9347882473babcb60c8443ecb42c7b4c93089bd545c04a2f2d9a171d45f94a85dc5827611f6173b0157e39790e42eaa2a8e42e2ae5f3949262a8b9169395255d35a2d852935542bcaf8421f448be170ecbed633a083fb68abc7c171dbab8ab4411087d12ade5650eaf25f329183fb11867650fec14492a9655b7e751323d16654080a8f304ea4657b4459b966af8e5e435a162c5993cb2bc725906899a81e850fec42957046b3ba3ccd689aaf918ce135f9c8551db2e54161fdc59965f6082647bf17c4405108ecbece5266639d46ff1a219291842f966b58ca510c97998ce19dac52c207f89634185ac4b251f1365ea26a5d8dd8e2a894463317948d434c11b9ad0210cbed6252ec3852322166a08128cc5f2d62f0b31c66492a8578494555ac2a99d58caab0c949e84a118c4aa8d0d354176b2a9eabc3fb5281555ace75e512c680a0fa52105f21a532a31d0d3584fb5d8fec17d91a3fb1aabc2aa7b5a0902393d1f32c6b0f9a45f252adf34678be457d1b4b34e4358f6bc5c2d6c251988c28c6b59046f118b83a172ece49202999ac7c554587f6251483ed60b8e4dc7a1207d56720bec66b9719668c2e161aa556b3f63b4c128fa584a049eae86a27ca947ea21e0340a3a35469ac1887f60f61068f42e121c85c397185ebc2d6d145b1491d5615da43fb0a5aa6b2ad1f25ffd788c931a2fc466abb17db9ca17d82d6c778e588c609df257eba494078958e5b69cb752481e0746ad21fdb345f02b08623eb63955998be41d4942ebb5b0524bd207a4d28668d1acb62f788a42f6899b96bc3fb551101))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000000008004000004040000000000000000001, 0x5455d5548000000004000000000000000000) :=
(br 154
(k 9 21 0x4923a25b43bac1f5d9fcf25b751fc6eeb2d8fe43ab08dc4c756f93f6771b80f1b8449fa08944341ff63121280903fc5fe25c516c0225099b8255b0884dc61a07f5d2d90688b9201fd6106c8c48946ff3c87e44993fc719e43c12ae4106151688a43c4bb66385f649804bb007a5c61ace251f07f59b08ddc67989194fd8fe6b718dc10e88acaa930af8d9cb106929f807b08496642026255c028c99d041840a3313b611dd2bc62294984c5c9c04c95266bbb345e402078240f55209b6ba1bb66db61629890856011287e933481452389890584642118605196b84f6c6704c240f098c9881e82139e44aaa6e0567721670c856262e186a761229e464120f31c676b599e4c4291703c2e7922aaa8818829462444b4012ce62710bb6de4023a8dc94af9b9074aa310698e63008147c210f8fd442e07f40d5d8a5fc6ec91e78e24c52ceb56268822bd649d5a4691389255cb78e65536c77d16104fdbb3fc81f0c85b2ab5644ff377622edccb4521aae777268f184e60203fef39202494ce930947caa6ba4edd4a33c789fd2a949b85dd968926ce1a661ac2482550b82ff13fc82a223d26d603dad0471438df6c0f10ad61d0b98b384c020ff4d04c7584c1fe35bc844c413339e41e82db49)
(br 68
(k 7 12 0x8507fcb67716e9479910371d7920ad40b6e018f21f6a87ac87e07844b66e06e7e5b25774784fb6984a030f2d9ddcc27d9ccee53a205845ae29018671add86aa2b506e43411a97432af0e39822730dddc944e2b018322729d1012ee0f06e3a0f1104fb4887e7573417f6ec47d9b80c0fe8e67714a4c0376370f01219250080c1e48e889d140f795907)
(br 150
(k 8 19 0x937503b344d2d8444d228474453cd7907e1f03432bb3c85f7a28702c3f32ea0701611228388a3d05847440dcd3518c0cb1acba532cd6f2ec861913251c60724b36442fb01c93e2253c8d26e498a44a3d190304c4d548d115a68f8fa1b789fc6222f22e3a8ac0602776592501838567103c621359cd06af22e428fc2e32174a71e3f09805751103a0575579642d9a129fcb2e9191e45f44b4039a23b8becdeeb12e966d885a27d8bfad10ac4a10c7c32262aa29e56437844f135822fe59649a84c089a84d925a56378b4a45cbbe327)
(br 170
(k 9 17 0x44de191882b08dc1f0b0267727e8656491044de1f0a5fdd40e130d37c0b2e8846219050880fa70986818ee0947c122607f4120b4f271220a114d02684d22c20b7524828268286e1a911f2ad3964625b82c610582824068882c334eb10ca0fe8f81406b24b721650dba47a9514de3e914262e058042e09012d2e20b87409771c4069a2e935f69c1d59024aadd453d1d4733aea93e9a1b2285c4300f66b53fa288564344b37a240d0562ff0d85ea4974e226a00c4e138ff479138210fbc89c7fa7bd20a48a4e2e0d86a49018840310ea96e367a9e0bd8b383a093384519108451e6ec52485c9f7b914d2211340e6b0908574f70da198e2b0d889a80ff0485c732e824520eaf00dea273c816562963847dc09088d8251fc4b5c2e32ae2ea6c07d8e90c10b34158e08c791e2e4307fb8ba0319310564202abc3ae706888095b0d8c6dc090f552d)
(k 9 20 0x7e2501d0ca0826ec16261e878320f09452013704c2cb4749a9ad2206094ba1b8903e113705ba4099c42c9dd66a03c114b4109edc873207f59c1add84a0f372d01b48de2086c57048940422033509c062502c066107dae40946fd17f7544fb7182fac17c8643fa260649452ee0641f2880cf21a3d250f00fc83fa6a7f25019e41722b2c61c55fa1fe83ca0b5ba43cb38f2c90cb1a781a1c5a23c258e1f1e50e04c56933ceac88181addc880cb565341f0883d0d0ecc8027326bc82624844110fef181cfe1fc048f1e90c0f94d08f17f8e94445e53c17f4efe2089b904521b99c1bf88d60b091ee3a8130d9d5c0ef20d6f1e313494f2c819320e944d4f70882c13050083c355710a6aa20e09ae46fdf5907c0eb9044d40c43af66b32b1e92500c2651049430e849453c3d4280b1d0f43a12434f350fc54a79670ca602d3ca22b1d08ab8421a9453d0409ac844c4b7340302ec48fc7fd357933b18f39e018a4352558812048227709a89a93e2684c1e116b20968953f36bc07a0834224f07406bb2481fe11e3607c8453c3fd633504426eb3f80c29adc12450d83eba4093c26df12144129e6ac64a3880c0e052d1dc16d3dc4f2110783fcde1329d92061280ff12616a29e01355897601ac54ec6012f29f9e9b5eea149dc0b6f08a4c26c91ac121e4ac135ece1ab92113cc98de3b8f844ac1316cee133d35e686a944ad52f35e591dc3e112cbf8620f734c7920587dfc7b1888a69a8191aa0934b2312a8227709d786713abe45be4d3cb58cd67290927935752d17)))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000400000008004000000040000000000000000001, 0x5455d5548000004004000000000000000000) :=
(br 96
(k 8 16 0x7e3ee88643f1c9deca3e572089402f0fe8bcf4b8c9c298fae5bc2b1f9fc79d107e75cdf7189c4a2a4ac0a2504d694af579333bc4a2cd9dde4e3592ce74a42da1982fbf778949c4ba53bcb942894c4241f92ca5e305f22b27670dd52311ef786def250bf43d029df0a3757b78fad934d13157e373692abd72152238a4b66253ef13d69e55e662214db48a29908736989db4a55b28848fe391ba945e5716c2204847bcdbea04928b610f785354974135aaff5e3332d)
(k 9 18 0x47814a4321f0a426db3b1f83a8a4240a0ff07dbcbb14dc92c48092959afc0a0f85fa4394a6c2505890a55adfde14afc1114824aa0a931f83204eec5212110b75a1307dbc23de02b6ee4947f20e4dc429300fd3e90a93450cc4943724a4285fd6692c7c3d10abf790a0f2d04d264d1f97e4ad624c7c1e4d098c3a6aa0e425ae8f1583209154f22f2d129989619154ce84196d8842127f48a092a99f7842a16f6394832091550a0c95b1c9ac21a495ae6f0c8ac66c70ac12331289dd84a19290ac4b6f5f8cc8414d107bde4a3f1087e5515b1c264d051ae2109290d591b23b9fb24fe7906d4ad93fb26fc39025340a0f8723f91482407fc9a3fa2da13976703f923ce2a968b65b42617dcbbafbc312ab24fe113cb78452ab3d080c57e553c958a4d32a84b38449d6c2a848c43926a14652ec935cbaa91884c12576d2940f934aa412b6112d1700a39bb1482f07f8ae0d6f024263f9199299c2ec4c648aaf0f852123f02b4b57b782452a1199c47d588aa44ac4de521e7f925591dc261fc9fd92795d81f91ad3f63f3fb26fc1d04b3562bb971709526499984dae2b1a4fc0c95b1c4252050255e312ab252e0ac4db45cb5442441fe5096c0ff16dbc7f21319c483eb734b7c0ff3f9421d8ac3f2df333784d640ad4ccc14884cddc0e8ca2934051307c4a4534848ad6909ac536051423e508ccdeb6472284c958fbcce01f07e8651eda29a2abc26ce2e4985f22b09a3cd22139d26212f2a85e5510a895cb30784d3e4d0905f6d6098ce1315df85b5321172d65))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000000000008004004000040000000000000000001, 0x4005455d5548000004004000000000000000000) :=
(br 60
(k 6 12 0x485637e89594a214ba52a070ca730d5c929fc0901bbca28a0aeecfe294d0213b778aca44a81038ef39398a5d3e2dab21a48a51048859aaf6717)
(br 106
(k 4 9 0x6487b760b68b6a54225b15f65b7f)
(br 172
(k 8 20 0xec21ac81dce396a8eccdb49a5b0d0562f21b445d9599b680c6e01ad93404014a8330d009345e6e00dfc081a5b250fe3706bd6de15aff447f4a9346f9a0225110043a06804ac1dbf1281a016da1814fad644a693520b6dbc2c25689ca95199fc05b632094bc023b80c1c5503889485d2286f54432d914253d1f15ca6310f5dc8ab22db640e0e554cf44471e87cfe5bcd09)
(k 9 19 0xd20682db66968b9871591b28cb20bf43f95188fb59653b0556b868424341595798ca4093e8645232a88591becdc051c0e00821731786c020d590343f93b0655e0d00c080718955655e010908552736494f890201088028108b981ff088d8ee540103a55b66f01c521ba54525e5518ac9521b090a476092ce6dc855019fd652ad107c0e0b5791c429c476b267761bb24550f848475901c215907f45b7121a77651cc110d16c260495021916fbb9fc06b257859071da040650566eddc07fbfb26254457d83fe27d85f20be4bd760c8ccbb073716466fec974948cd952cac44a87f2a31481d8c215191432b2b1896f2500300b99fc1d1b81e66034a8d13492fadfcac0143128689a651149a1a3612cc2251eacb35045e87ccc4a0fa183deb0e61e3d330110c4a8363d59318959403da1943c867d6b935b73ecd208685802251789a1a02c86b2268084d5900869b8b677950e62f52f5bf9094e63344c6af669a3720367436519b40633d166abe9c044448a4c4ab2129541e0e227ac96021c55e0887ed0ecd0dfe66252b26bf8e2011280b770781656550093565d3e2159c45e15a1db64305e615fb6d64cc4a3e1fea5261b1285c29d6030ac1a1e451c446554449838f58e0350cc6af06ec933014085ea216748072a375d88a39a8dae91becc63b1aad107914a92a6d1bec3e14b45660e3b3367))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000100000008004000000040000000000000000001, 0x4005455d5548004004004000000000000000000) :=
(br 90
(k 6 15 0x1fa6c86212fd83e114493f44a51087e65bacd0104f2ca95ade40c52ef01f0d0c8a4209483487bca32e1f95286ab298567f1117)
(br 106
(k 7 14 0x3c8a6db2b148166748a28073ca0817b6af5b0397f2498453b6221580411044e43f2b24df8ee050882eac20b6cac022676c2caf115bf514c8a130ce8938d26d22b6d0a34ad80410cac7fae3bd3915e4492d9de8a13271df341e84c9ff0d2c91744cd530d34e631e93c991b0724fa7d11135)
(k 9 17 0x128e83e215d3bc53b6184ae0a0d034161f3bf780a515c80c328a03ec5121c4ae44c1e778260a0f2559144160d588014f49c1e0b59133395eb7323ad0aca010280a6a9b494ec0084c761d410ec4a20828686a7ad202ed93e1d01a7e3b596d8ab01a7b6c142c571a857038084a520569110e50a01828428a4bfe131550a4bbf01fa652a96604060e1b40626764a094ec77813f510a4293b0199cea0da029309838b29505b6c0fbc570e80eef5925190165b36c1eb709ccba8524e6701d7b186a4503e5b0c844940d8f8841611b9094c6590c82c2b03b1c7fbc23c0c4a22690c406b61f9380828ef0dcf9a404c060e25650b061ef39894054e223bc726102c5fea635185740b5c80dde5d9b016c6363e31a6d46518881436215527c2ff26c7d46621a114d20a0d290a40a0fc261a39148641c5d54844b2408dc640d1b250ba271f088f606eb9740d59013557d118c210f9e86c4a3b2c8a735018944b2157188c6a72c8268510a0eb12c9fe4940983b38284a973387e590843e4c888340312859584b0a0e095aa063f050730312caaed8e2c8c6590363b58ec4cf596526054416c94ce312103c22db5129146b10d298154a1b0993501a593e695bf4abc4cb44066a259527888060acd44544515903cd25b21894a2530b01cd)))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000040000008004000000040000000000000000001, 0x5005455d5548004004004000000000000000000) :=
(br 106
(k 7 16 0xacee2d056392d033df2ed70427d2caa4620d0589fbc0b2d08e8abc4c3593843bf15e485685770923901eacea7feb3ca287e9a2ad02f2eb086564e453447e9216204627f2b688dc44d410da4564d15e564d11790986a13549ae42548c476225aef06a217f778f40aeec5ff47858dc22724e295b)
(br 91
(k 7 16 0x9d8c25ba8181281a06a4810290cc4930f2d88756421d9359a018898eab0f51095de050862103070440a2d1ca3f4424c1cc637033b0b5346413a4d1fd604717ac928146f0e450dc455a0f29cf6991695562420e03f2320641c4e2b3947e8807838880eeb21cd33)
(br 121
(k 6 13 0x16964b60fa14564a8f639346326b1c560ff094d1165d24a0e63130b2192b26eb82597432d51283a5d0ce8958384a24b1cab76813b1fa3c9c044657717fc264a0eeb33)
(k 9 21 0x1c9b49a1312811931f892c709a4c6ee63d15878251d268ad8e1589446a439158946eba1258c764d4985d2c83fc4e6493a934ac73239f59aef2091e0701ae9b8f8721d9f5de3e253101e992c98cc24b26a38258e664cc068207e04865fb1ea4c70ad0c66393704c92c7318964c0ac0c5ab29a1604a5b01806253db30d8394cb203cba6603412690825169d8260fca684703070958c6406a27dae876cd8aef2ce88969a689344535078390dba8dc1e4d098720f098941d747c2b0b039d1269a8742dbaa4c26371f1fd486b286a26b18942992c94350435adac30e8c4e4397318a0bf15d9f88e3f0786a3f078e5664c07c48226aaa24c1e10e282c3fe5a13a5c5a2519cc8391f2a8fd261f859261f0a1d40659a92e864361544ae2193f63070e47e0f164ea636b124260598c1e4d18dac92066a2a85fd156fc1c946d1f83c7d31dd80ccc0b0c83c9a5aca0f68f125388e0f05c490a0b2d870e407250980d8c1383a8c6563152534990c2395954726d058561f0e0e67320383c9a01cac72650c82c3f7587ecada0c90cca18cca383c0641e0f0a3f2d330980b891681ac9d84a21094ac2509426b2a30cc4a0b7104c6aae1c5dc220f3b13a07b89687c0b350307e66790fd7e4a398507cd24d8e1f1547ed51cb1c7f2499cc2f398bf3e217e5621f13b582c08864aa4a12954067ec60e06cd72d0fa646ab29a168d60e249fac4362102213749641c973411c170f122d66806c6992241699593b8151))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000004000000000008004000000040000000000000000001, 0x5405455d5548004004004000000000000000000) :=
(br 88
(k 8 18 0x811b90c7ebf0bf731b89c0426170f26d7313a3c2e7e6a1644d56291faa8270126ab85a2704c5c13b3808d429008fe94c41abc9d4566d1387e8f138ad6427024968f2a8fde45c0ac632fde2733899086eef138d64d7789c2f355ce53178b55ca93117671903c1a531480a8f19030137548802f2273511d224d148fd5489570d5de62c6012797526b1812a9098b8bca916824c617570b05aef130ab63a595c1a27012a4622e6a0311)
(br 106
(k 8 18 0xc6a54ab629a95b4b43481fe1b02cac9aef2d09535aec0a4b1f0495217df2e26012be4b50484d2e0f8656a09ef0655e0c978240510aa8ba130129ae710b74272ecd22ab95e13e4aeba3e7a3748a6c84ef3ca0fd0420b1e1484c8a064f4132eae36558845e5704f92589cadde3e1a488a4911c84c023e1947024322f08456aa108dc26ae064436a2752aa426621b45eae3cb5bb96b387f138b46eb66991e4e722de3d347e5517695359381fee5086311b9e4adb4219b4e56e8a7710c7e9a3e1523f3d47bc84c4e1b0b7528490de534561607a564d0daa52c7d311135)
(br 90
(k 7 14 0x5b8e60d1e92cbb359d4da3e25aac44371f9b564420203f32204442f202398dce50c45eb27900b69dc81189543e01bf050448100908680ea3c0ad63e25b5d72890ca3fde6df573ba8182253f498e35049cc636e075e5ca2f0bfa46275a501a56189545f6e1b8083f7948d2865009abfac968032b01464160901472891f97)
(br 162
(k 7 14 0x1092d6c7e2508e620b0881fa4b17958313babc1606c60b41c242b2ac9617f9a8c41598abc143d04414a60f210146e12021082409470d87a0135128125399c12025aae008248e2d91c1e090730783813d3460263310448e0f12ab8bca4c7094c60b08828041217ac48e1f0d824051c824060d4fa220346962b8ec5e0441e56a501210111be68cc4362f290d)
(br 148
(k 8 16 0xe72399dd564e65164091f41fb4f868390805638ab1d39128c84cbc371293e65138aed43394afc4e1309dbe753509002da0f210021221050244276d6398ca73012c853011f84c84251f8c747538080e2f4519570cd52390cc7e293b1a672b7148141c42aa138af0f23ddc0d47291cc528f12a956c09928e554092b9740a421983c6e01e02f65205193111e06391d80e8368dee6a1586425018ac1b527f57070b0bfe0986414720c4ae66520680319959883ad639ad4a6ae0393d2a6a4abbc6a33ab0111)
(br 164
(k 9 16 0x1ecd2308c45e7b0c44edf2593d6404753583734ce67346d52707c72d578aa848a93d95254ad81c04219caa88e549ef9c9c241d6e96484f42388e02a91d1e83d54aa9ccb208fdeca370109108d806e5199aca9f5638943ebd1d6431b894372739090b09621a30db7c393986d8eea2204ee6129b15409009087cf40115425da211b08e56395e87cc61ece4242c1d6288ab8aa17f8aa272c8211baa56caa0e721bb1cb2698443a399b82c42722cc78aa7e03a420f0587c4fe9e83958a5072c92c9604f11b89c250d256371c96c1c6d078860925bf9cc17ad92ba8f8fe736a894d5371aaea562212cac4e3d2ba942f9f21012dce6031bf46e018dc86721315c3aef2c958860f252ac730dc4a75d50128d542415bbcb255018cc1c02421cea409391667c2d940b3156e0b108b71f55084b256ca0900f91d129656e21011b0d)
(br 172
(k 8 16 0x3686e22065ed9416a9045473b84c968f272d848565d1b4b602430ba4a371590f54b7058ac86361a3540d8e0931cea02128387b0683958282b130087b451154ce42b4b590363e2102813bbdf09430a98e9dcb21b07514641d73815ba0b1083426863186574bc0040c263d1d6e9148909884160f82a180a673b84c128049c7c25ac29a389b5d218681445548453d1b834e40a290910845547500c56221d45622522118c264b6e914450e8f9742b1937484148f6e84c139484a2655470908a969f5927c2cea8f88fb529ec2ff518482245290d31)
(k 9 20 0x1a66b0d84abb1cc73250d8393839270b0593f3989e0b0c8433f072cc892c42110305d5b9647dba1b0c82c1cacdd1880e590cc892c4211df03f39928acb63e2108aa8af0b23844322bc7050951e0ee27470cc065e4a391937484253a889481f0f1496c220db9d52b1750388e028652c1ed1d5c440c048a442256d2d83c9c044f93836aa5886c84079b69d620e68c762527099368e3e4f85804898bc8a0e2905fe4f8963e07fd986d624a0310ac81cc24ca3e0b07ec4224a3f09813592eac4222ff2c46d8c0475436ea59038b6291083c360603c7c425b27010d044e62e8668cee008691c36ac9d881164341107aa81e6d0139522520e660ba0a0d071741e3a51c7aa9093a84554b62616e8e0b54817fa382d8c7cb20a62f1b1f19109e26d158ec6e2a5d4441601f6e31d3a8c7d94b2210d01aba3105662ab2a8885e161f8c416c6591096a2f3e844641402b5835e25b0c8565b5fa54446d07834b6190bc84192983a36a911750117a4a750720e22211d9481dc8488e49dca133b0ff41c974345fd3b93c7a2e8d86204c73aa1a1d07d98c3f0289c645525c8a5d3d06848a41c149adb457188cc244504b796d2d818cc7ca52b82b1f0d2a4f43c7914a546e3fd93e694a92a6217f4963e67be0205b3b84c74f4ba1755c5e1a15c4c5e011b072167))))))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000040000000008004000000040000000000000000001, 0x40005405455d5548004004004000000000000000000) :=
(br 88
(k 7 17 0xa40d023f25c066218d9c2609a4c022f957002cf6e056136c94d9c972d3c8b96406012102e8c4adce1367972040cb23e09874092d00f9811481a883a530b0c60b29f5813eb0ade47e2e3185c864d0d05cc63f10a8804d415231eb075e40435d4a885cd52e0311)
(br 90
(k 6 12 0x17004b426632c90201204dc0c6481f786ca457e13172d0fe407ea5b87f29116ca50101afcb403ef0fcac42d77848c08187e452b101f3882604648fc7eac0fcac4b135ecdfb384c2fb1797)
(br 172
(k 7 19 0x28cc4ba0a56931c93a2e3b05ddc810bad86252350ce5612d29aa66170101c6e0530d02d6310434d884b41a0e72291fdaa3101090144a8381b1d2e250b82b638285ddc20834147a0f4341239815b1f0242e0150de65c84ad85807031285c21824520e177747034423509442020e836a47b0141a8e293111)
(br 164
(k 8 13 0x4f087e24984dac1c0f4420fd9682c1ce53210c2c01b99fc7a12572081d0485904108e9ead96e558945fe0be55c44041ec742da613258fa091f0040797e4025651a556c843ce64c602221a04a431083804e463931dcfc40b54f37628daa43991ec345310858384f07ec4a7483e64441ff012b13c498fc1dde14089590c7f8ea2205e50a1eafed554a147216315b03ac33d9fc6256221317)
(k 9 19 0x50ec11d55281098b9828f3020e13d6c6eb71cc1f9070110a0b0884c1c12812d804e41090c1e0e83d5c1d5e21d5e222131049487a18afd023e4f0b6122b069c8a40f0e82484211e904b602ce0df948838041e1fb0f41b2e8844c1e3886c1aaec3042ae2f2887c0d3161abd868c719bfd2a246fc52359f8148498974152a0e014717a5730b0c3612a91483c611d15c5e41014f1023d41b5aa951c1a123b90c1a0a0e3e010079580a0675ea292f2c8f659598a3076b084a4c6e40c5b01cb712c4442625d579583f0a16a7d61d1a149e104ba064f42d3d68060f23acabc1be41da30d83bac8603a43a30d83d6abc47569055f0b32a211cb6563f42806332cc0803428cc1cc60f885be8559ad0d017fc3e1c1c11035794807084635acfdf5c809281f83e40c2e851640a1721128262b028420f128385d44022888402158e42c8185d8f3a761092b0cbb63a040a1728c8439b380b5842090281f912c3948290f2d8840ff255d2ce077f0340a22620185c42432c8d701878442685512f0042e510b0c4521702862263b873070280b3e06010900a1d5785ddc2c4701c39408fc0a0612177105c189581484389c84ad8a6af638c4455c07f86c1740aa42c3a1087a0968ba3100f6669031cb1c03bac0d32120e9439289b5c1c76c718e1e5aa20c5ae2d2e93a25168fc0c1d8e59050f6531883cb60e00c846e2b128cdeeb252098e439091d826a20196cfc090243c7326048990fc8784c7c2b2d94b389d131797)))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000000000008004000000040000000000000000001, 0x40445405455d5548004004004000000000000000000) :=
(br 166
(br 106
(k 7 14 0x2ac5b329d5ca5c9a1a43297f57631013c8f8241f9c85328a195bb87e24d0c17c9fd58c47f24b6a280121bcafd34d437248499103d682705865ca2d2bd726817cb54cf94a93925221f907a2d2fdaa0b40a54624e56499d15bde5597131a42fbb1)
(br 90
(k 8 16 0x2b10c4202188bc5ff03617fcaa3ba3897a8cad71d824f1050fcc8b8cf231e95ce63718d6da0206295862b890c90c359cc245e430ac86bf9009a8e2791e4d75c00b1c56d65517d58e3489a83f2261fc1fe718040c0ffa16461cb44890502218c414810becec37139e0040fc8bfae36de503fa350d4022181c39687fbc35a44d70fc9e4771238d6e1f9098864543c496e53de43871d71acaa9187032d97)
(br 82
(k 9 19 0x7e93076c9398f2e6e87894ef1288f2b12b6d9852499684e2bd9d711d760507d5277b303e3a3b83a25328f4860f1aa655dcca38b61d440a561cc4f92a4f5645540761c948a811080d2b0425323958fc5a15886cd4417fc1cca12816d02d1910a8825dce405158842f759b42107839c61ca4cc149b41c6ba1e65de0501c5e523bddc4e451de1fd6d391be051221fd72d9839299abe40ca09c4162f0e71fc3accb47a1fb0c1edd4090e8e3ba44b55c621215d460910d98681fa39041f122d1860f1f8860f6540c4d9a880921b5da48a0a108146e108dc0bae52060f8645a49994e600c4e0e6d1b475bb0e34e65723581caa5a0b37127868107c2af5929dc748b7e0f8d81fb343090248619128286e0b02887464c9dab38931eb8689b02d184116cc8328e71875113)
(k 9 17 0xb065260b510530b4a818483aa33e8c4963d21864ac12b48285a090c84fb2501948510b4283717b4816090fe8bf1bc28837a1f9392ec6fd328e406048e54cfc0b13ec19109980c2fd07f4042b0c82f0c97e40c5d8dc84d495b4010e97e7705f60373804b403b919027431b9c8730313929545221a14ee371fc984a3818b9a88140586c820c50237209a87e5b4e411cef0aa21d1b85147209a92821a88fcad0b26550474087e5be6617d83fa023e03e4a564b3990a2f3980c036b3f80831556d2e6064b090255401a05dcaa7f008fd446295c0caa019ddaa7f2aa8c987a2f0dc06734710904a43c0cf590496032a86c23928eb07f494064e556e8aa3612093331f5e864ac47208645a4a71a54ae36a22f496567307c6e620a264982c9b1287d49aadc90a16173864b22929e86c240182494a42a8d452120792c811f149b82c341f1280c8a4cc95b419148780c040904c6413bd004c414551dc55b944b88ab0223837746b13a142c011f08a0f89193f1123542864367244812471543cd4324a050f26a19930f24a652aaecfe4c914830a193f5163))))
(br 90
(k 7 15 0x1b4d91c7e1f84436aba3218ab1fba96c5603f61ff431713c7617e9ac5e0daba3e1917828bf0c8241f2111d43f79728bfc43c8ca8f1c9e7d4dfb7552b9dacf11fb6808186b77844d4325d1785eb7870866a3cb24dace1a9f8b968df92043a0503f2e207e442a90c824f20ff098a94f6d670121f91b969322fb97)
(br 106
(k 8 18 0x13207d9c40efabbc21826640fb2396d6b3c259441204c6504ba0d025565b45270242b84866048106c32f22083fcba7e04b69687d9c3b946c412065041ace47d70f1558ea4b54fe850080d5faacadb47e158364354b6915e43f0d81fc9a7a18597e751b8fc24011396c371f80f9750921412ba239590a5b1582c0bed07fb2b2d824744e168acfd0ce40da6d75520b049522bbf14c12861c8ac5fb2d4b4fd447595aa5263936889a81589eb4e3ded70ae293c9240f95fa4412ec3f7a75b4bf1f84cda294567082da212d97)
(br 218
(k 8 18 0x3bc1f473bd745a87c240a0d05689ef5d07d8197b13f4ba024ea190169c1d13dec60367b2ed38ae07c3206333f1ec3d1c274f00c667107d88e020e01e8276c60d9fe41496c22051748e020e19904ed0e83806eac613ef870141227904c651008141c011e4054f6330d0f4607ae48bbc0617e8ae1b0a26697018a457090fc83a9309817bc510dd381d4104a254e0fb00866024cc4e050dc497e05ef6307670530375ad)
(br 186
(k 8 16 0x314816195141012c20cb1d5c14291d9448a22184ba1e090ae7ea61a2b8d84e1fc9c428ebbdc1f6bd480a9643b5d2aa6068743653bd0700f410dc4bacc83a23818e69b3709e1d238f8ca549951207d6046045e0236104741611c0c241a1b4f2bb1cb1fad44fc034120b5b17d9e4fe4a074e442a651c823d0892842a3849b81d2ea3806c5571b1ae0f90d8683d2253d3e1224dc5020351069f80f94486c331f8947c4f048f42c22020e6a08825660b7693c06e240526025940d890316c940e84839a85e7b531aae22b5da81075700d6d7563bb456b9bb68cb1450746c7d7443a6c8514805126e05070ae134791eb5d467bc01814243200d0a3e0f14932bf02a880a3207f5220bf5de063f93b67)
(k 9 18 0x4a3e3610c12811fa300a1f87d93887687c1bde2617ad4cc430c88533184a2063eb5472288e3d1681205074250982f783ed741930a675c2f1040fb3396c0601978f9de3207c3256162dc2501bd974c505d69a87c12ab47e1b034285aad18b5a6a10c0c7ce51c2401d38b426169a8f67d1f8b51c4711cd40b23a08afb0317c4882350e8822d1a83f59c891999c06350357107ca3d6a881f7693c962f2b07b10a09a83d7a1b28c363a139ed7ac54707c722143519903a891a9769c9e0f93fe5104b382f1d07d81b710cc8609174d51267a7ad2b413de03e45def14625ae07da381f1faf48e562091c86a332ae03e56ed50bf406270bec13a3adc512d01d1873470587c8220ab8781def3f8245ab6128328eb7168880882471786411078868e735105f608b99ec25470cab824a41b04d7619258e8ce99bd21847092046e671f5d058707))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000400000008004000004000000000000000000001, 0x5455d5548000000044000000000000000000) :=
(br 156
(k 7 17 0x5a8908c4a6f87cae2308c4b76790bb59222a85cb40f6b11b28672712804ee6f92184c65116b25c776e900bc41a37032650fb8ca207c462dd16191068de25d4920ada59e712498c4c7512bac2ed9248550bf189446496b3b)
(br 84
(k 8 17 0xc92e9e4771a5bc19c91ade5841a0f8243145a89751e2299279090c81e195161af3244205c2af64b00f39bcb6537447d12cfe9ab32103d44c423c569ac76b134e2ca771342e2fe9df6418959558f5e31b24afb93008f85d59908f655498f8fe6e82ce58b2cde13749e494092b98467373c817db59e48cd93cd78424fc8793f92c2e120f2893f2621e6cc1e829a01ed6269b8a79209fa320f7fd7db145a4265a33)
(k 9 19 0xc24b0059a620979e8501668f8aa73478529317c908459deed0a7914c88054438e8b2466c3835927f9008fe0647c0d28c49b61841b23123300dc84c0481f25728c4b15c73dd4de488050eb96887507b08346b331d7450e2edd437870687f393126c805bc1fe6b44e0c711639201bb032093fc89dc7152906065c645d58626bc94328adac2feb8f2c4a0add2e3cb12e284575eb95ed133afdd2d2cd613c8c21105f203fe792b47ed85657d9e5a426d61180a236918d294a4b0658446caea1086403faca4a2947dd9e4cc34c4a485c048c4221d2ec2233249e42e56d6065dc1e0883cc43ac89e46649230c4462f4a0e83a0f025140f11a5370ac1130885060504d285c9f5b9baa87e1d1083c13e4d2050ba3c641e2bdb2b824aa1b925ae46cb92398116964baae44122b3809683e554582b1f0a6edc4551748432e9057c67f05655e33fb8b64596d8fcca2b6f8639a15c299dd85c925a1696cbb118345f20f944656b1bf427ef6417cb28aa8bd3bb0699929d8e2590571e1fc58441fe4fc8b343b5afc71b5bc5d4ee35e1d9a79689a5ff6c44d9b5cd1014747131091a4455c0bbc83709289ac1efece59814bfb1fd7465074dc6b771907a08936b22de42eaa134d)))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000400000008004000000000000000000000000001, 0x1405455d5548100004044000000000000000000) :=
(br 172
(br 188
(k 8 16 0xcf8e48e4b1ee6c4594c5b5a3b4c26ec6151d25c1bcbb64922d4d508379716808ec7f6c938b8332594c2fd011fc7281fadab114efe5c3127171f0040f3103c96aa123d9845e5f8047c1e0ffb22e01e1d111c6626c599e2e269dd9ea52f09c614d3ba08158b25836acd94c3160141690ccf67f1d801d1e16684e1745aa8482e9542f061d2085fa023b6386fd4d1f051b3c677134ee0f370029a7707b581e30b4c1fc230e6ad89a2cd862cb60085c1e534a2d8b633050a834a6258ccd23452da6a63a5e0ffe3313807249aaa14c0a269fe2cb66d1709a6dad014121)
(k 9 20 0x19a2d4d0040a2d7f1fc5450a6a0c5d7f1429a3b4385f447c054832c85535fc2e2d12d682ee232008945ac9091388ed10a88e4e6d2d8f407cb448c0c59a8e3d2b588944d91904d66e4d869547d439fcaa39d12909662156aadc14230e42765096463b051506e2ad1011904e3bd1508dc27528dcfe0268d98c96300876153682b448cbd30b440a1b809a2b6aa04f5a0a155708c94242d08f447a633483cd134a7c0f902b3463349384ac95aa1128da2dba815adae91c7b5a020044aea2703d2e25a10054e2b8704aeb66ca11d7413e6b4ee122d97ec141888c0401118ef844fa23e665b9044913c68cc12ae965a224c68f8ae0691c7a960944e6fd499c9a2b7079ec1baca348c2d41308923312978c948c68d0a8357a2e9847c153f894259722d346463568449c14c91384e47d948141546c5894272b566bd25975a23965028f82d199286333051a5ba1568a5c6907ac9b84f1a462348c4a12e489c92d66f83e0512e4a344e11a4aa87627649548d0a94cba07cb28155c26244d008022aad138728b09d166105092c9155689d94cf23d16393a856b4a44a325d5be09f3369f66d28080ab1149c2029764861a5324d2eb5a466614c62050c5743139151a4ba5714cba591cd885d2b8a8c66c5ac3ad46c4801c91d85a894d34d98ea4580473be0083f848924a685a17d84e66460e5c223df26aa8667f2fd121))
(br 170
(k 8 15 0x4d9d8a924090becb2494d01ff88ccf3f847108d24f2d2048bebc4ab90b819a49ff40ae1138f722846317d2b81f8bc235db58ecb4d5906d7d0e8252e4fe86476a9d71720c0969708d209249944252bc88db4693995b07be025a13a84021a65ce205a9eb3693c9189e24931a0c824725d09c393889c25545e3849f528bd969a271aca517b84d25a336d1346627368fbc83a06412fe73248dcc4aa2fd0116c36a5348d24d7f0563295462a945ec81fe15b6a68052b258e5427969970362b4d34877b25a2e06419271d8bc3e298243ee3c205456da1f698d67)
(br 188
(br 135
(k 8 13 0x161459387f13828fe943db366cc2008542f06529854d16520042e276124b4c1eb613801a32689c54ee0baed6c1e8d371dc6212c5d244b01055340126d083127248a42a12c74f6150150ad82d8ea5a84721914832d365532f1ecc246d98358ba6a34c55252b54ca021ed1a62b6469943c0042f4a9a0f2dae88b3eb5a942746808dd358cc9d4a520f05602b63bacd1e0f2eb2a9a08078cf265c7b4da35664e62a6c04009989d6c65148dc2b424d55)
(br 148
(k 6 13 0x188bc3d70938a661198a60366af01e3d2708b1b1994db405a4760c5acca49178dd3426b2e2c6218b69921ba08c49c762e32469441e1227c367093436e2310955)
(br 157
(k 8 15 0x92a1008ec0d914a669bf270ac0aa21942e1b14944fa4f0a1f8a64d010bb08772705e140a0b8a4ec5ea15667b8b49b29e861bf1e8337b3f09fe8d1fa0d7a534f8e46c0cc4ef7160be6008dc2e4d29ae80defcef2e33491a4d6651b808363f46a286d328d814029a9e007fd36fcda3a358ee341fdf938b8b6332886e9a02074b6af4f1ebe8611d134b6ba0a028fd1a4b0ccdc532586e4d5d278965dcfb303f4555b651f1748d1f0f)
(k 9 19 0x1167b511442ec652b4c3a1722d9476360cc9c9a775282e760a2285c970b89c6cc2699f474dc2fddd242b1c85605508b805940900a0febf809256c6d0242e79013714d9aaf0eb8c37cb3b194b63b028158340aca796d1b86e3f1592d6c04cc1c9442e27c97f4534b0e58201678cc2e0085c4f92fe81a370ba5a380b125e84b4d9b70bcd3c2bc3a9a491702bb938f8870a456da30a1cdcb6020ab64ec371d8f63e0084cb80563184a6291914d123e770a9c6d9af0fc612687c14bb3ba94763737db3cbf0c8ba38517b3094cbc01029342e5b0aae93988ca32e48eec97900812d959b7e3e311c6095e8c47c326f2e07ddc1eb6fa9c67924995e2c60042e3e15c903a5eadc647c2a3137349382fd318720bf4647c1b9dc0a3e0911f34c4ee3409478546217948331bd09344e2f650f17e0527199b2764909d34873724c7e7d0723aaf51025524b24c722b530febc5c0a0ac72da5b19a4d9446b696c374d011f004764f87ec24e1581f23f0ac7ec21f874ee3e0905c12293709c15ec051b97a34c40494994a24d0f6b09c93bf014cb8e1dd087e65158340a66258083f13ec05420d158156cc9138042a2388e5b6129c6896a12f6347e6e004cc00b1a2c9c1f4f2e8d8b629458284876c909e4c4b09ba51dd0a89488d1fa146e3ba1650f03a3e0f8d814c7374d55))))
(k 9 22 0x1fc9b4b3329623baf41918cc2c56c59d8fa9559231dc811addf0ffccc0417d8ccb31c59a5fc814ccec3897f2767f6504f2fe5be1fcf09a543132e015902b1f88dbe6692056584a4281e5155478ac21c84ec8a2f12948142565335f8760f1183b7121c254db45319b492439f859a66c70bf4439178c76bf63a482fd32928cd22999181e536d046496d0cb4cb8551de5852b2c0b67121932f5db4510283f1d35640a3969a0779736e5abc22e2833bd7349245c0be54b66114194a4902595b45c9d6cd5e83439a4695c88ad80968af07e66e24901a510d94f195e37069247f220e080f90e231613c836cc113305044560f1cc84822b88424472086796ec4ac6e21316394812412bc8d940a2a268a604945841b66174a56d1fc9344d07f20a0ff636586d4f75a48c60f0458221290299d6802bb914c496531f4a64d578f4644d211343faf1767d1bbb9b4cc24b1268dc3fd068a83f6d0a5ea65048ecc6669215c822ac35e95a3f6193425a566242bd8ee22bc320842433aee2a64507917e5eba6ac84d7117009a4b49c43e6b7c2a2994ea166c3acd160c4a6470abbb34d61322668bf5b22d15b4ed927009168f154a4560503d9415d90bedca146cdc2df9705b661ca3c242a0b52e3709652309ebdad1d964d24f12498d))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000010040000000008004000000000000000000000000001, 0x4005455d5548000000044000000000000000000) :=
(br 150
(k 8 15 0x1312656394781a0f27c0e97112333016664d3fd0814a04cc76564d4906c8b2181c2c3b508892e92630301cb203b2466ab05516161103013970595a3d25422672d421124a68c6bd2cb0c053ea183cba3f5a08105b04cc54ac25068e453918aa841c0fda680e2e129249aa11f350760350836922a158e4262e0adb22d05058e4c61882c340d918e423cf150f42f420e8f05c921550a6856173e8151e4d1fd1)
(br 129
(k 7 14 0x319f44bb500e4b4d019245d1ff4dd9c072d8612b934cf6a7b7704c474f20ae90e4d43052d44f4b3d986a11e91c9a8619d34c44b9fc92ce1c89a85745cab026934911cb8018ec163c96851b8e6474aa101ab68d239c84819c0d332b218e41c25f29fd340c4a0ac5c4a3326d092449e492424d44f0284c3b8bec839073305e84178d08c261c83848050b90c260f2b9dd1)
(br 90
(k 8 19 0x182a0d3586e6b010bcb92e0107fc0603b0d6d4a0be5eac27ca05c39b385c2fb658384c46567185c26cb4982aad039b13e0a170e637ebc42e6b0bec061355cb8ecac2d8541c7737b306304762a0525eac1d5e90e0c5485e41458aaf5a32e3b00c1701cb8ee0f64c100d66842c154b888e6ab05da51e358c45e560c744d22603a5e2a1611490aec29b2090c1a0090c3cb200a1c448700d0c2c3104d724f1183ec0206814840f0bd12d)
(br 164
(k 8 15 0x53db833a5549594ed216ab81883a5b24fe0a3cc6e96410d1ec1b804060fa264828ff22a078823d078ea942a008bfe1302202bb09a06ac014aa3d6c0700d2868c5308384593fa0e6646250cc22022d052110c330146e1ab66c8a80a175a8ff64b26c86213d08486429e8620ac2428154ad51ecc4340c9d0858a1700cdcb45b0052c07150d344260f3d23091fd2a111cc93459ceac02bb90e1409390719c2215055ec549582b3ea5211e8d2435b8240e21adc1a561e020ae0d2d4e80814942c01d5be8d6ae7141c5b1b81f2ac10112c344a0addc0acd895ec1ec757a43458a85f442e8457e8541ff37c37118556ca50ff82d4266008048a87fc266617c949)
(br 170
(k 8 14 0x741a661b81c5201a4a589649628148e8d870525a49130741ffe6fdd7a8d8b2851ac105227d86d4a660312c141c4b0123142250541e4b1182a23ab0309838ec925e0cc2606c1109d299838b602460756afa0f03c45ac21be9dc2210c4c225a152f02a0d0e8384b2f07ad427fcf80b3803199182ed61888c045e92420e452b647079725b52a540439b4c961b42130ce01970a91d240dce4394b0705582024ba345a26462d804014584cc41841ccc8c5b0b91c2692d6120a90c5a05dfc7206250b)
(br 139
(k 8 14 0x3dc34369b2b8071d959c44f23a098e930e0a815258081c0c263910e56f31c93c018bc542c5aae068073b0189e023d330f6842149410f452010f4421e4f007f5332480426109ec1fa4f15231d01f22097815a946e3a3fc83b423bbdce60349157b7084b15209851cc49708da6a1074788ba12488c57309ecc4072db25427b1d0103af620925368e6129c3184162580c26463101eab0db4c164b33248845403a568b331500c33473105bd)
(k 9 18 0x3123128521de559206054cc8cac25454ce3ccb10c620d8abb84cec150bc0c760ac780a2d17bbd586205e343f955898460d0986cae2f150c4279292178dc526b47857152e8c42692ce60a342e130a99c31054ccce0e720281b4582834541716d49cc1b16a581a4118aed281a02035e6691d678b42d0699d0e1e83403174aa1c5f7da086ae8d2d0563fd9890d047b7e76a1cceba104c5ec1592fb4f62ab63381a2fcaf404008944782a3074ce1a521c66646670e8a87802390e439973b08d219687c28071d854020a0da501c954950804030f0840ab5670061c2ab6285dc72008e4dc262146e0601a53652a01491da387671258e51e0fda5c0246805254223c84309f436a5d3372dca5468931f2e7f02fb7a8de941c14330de5ce40847a0fb9d2385406b48c0f0e60ff33d8e91c0303e1cce46a3e19161485c0c9749008b5799ecb56cc41d6190d1a0ccfe0edf24fa8518399924028d019b91b58730f0a8398741ddc3d870999c2a4b4d9cab8485b0a8150c1e0e5e67b49a2c542b0f348e88545a84022040266920e818a817aa5ec741a4daa48786b60080c4a1e0847ff1d0290ef50407cdb1c1203ccc06860bb7f348aaa41e560910c4a17009c8e89b218ab1dba610ac723a09c3570b)))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000014000000000008004000000000000000000000000001, 0x400001504445455d5548000040044000000000000000000) :=
(br 210
(k 9 19 0xb47a7d2485a420d9ba1e020b1523e2e404443e91572325a178b5ba5a81fb7232b8e78b93884e01038bd8a222d0337d38f3008b65c4e08e5c4e329201cb49236924042d045c57252431a30914360d8376aaa0268a0179a341dbe4631114391f00fb50fc686dacaa06d14ce5d713d05848e227c82c223eaf44976bd98a37c9bd86340fd98b1a01dd0ad338993e48fd008d8b6468487c8d01234bc32ba01c4c2d0f82d156414b50c2ca051f1782c1173c7c422f79846f30120e01248f79ea7b5b98d19cc27d1f7cd8a6aaf4567d8db705e4ff33ee86803169bc1c9237809721b530359c03ece22609f28add015c59c2416a982f36ab4b514de32508ec7b95515e6774684c1c4e011f0b43e162e5a86d8a0c844866100832395cb14c4f32d8442ff6faa9e60080c4e87b52f8d04cb527ca28121105c0a0945798c7dc13230453efb865ba7a3e8242c551dc68b90111224def34686d082d456e8843e0b1ee8a01798bb0700964f416122cbcdba0b10868452d81f60e165efe6452d0082999ba1b1eea1456e876060fb11fa6e869f40a0213e45d7d0682745d9171422ee2cebf90ea9503db4056610c331a23584b28a0a0b1646c612298a1a1ee34c42183c1d4a5e314271a184fa12593d8451402f72319c6cb404514360a2299cb21a017f114891e85a11b38d2ccf6c50899c141132b8862388c58a96388c5843e122991fa7b6299c373c0fd48fa0587d7bee8a2286886090691426360c43e8a7167179d)
(br 152
(k 7 12 0xbf6f70113e1e1129a6c34454d828cab50dc61291103e088842e0fa70703e118d29ce86811109891b6a008ec0e3e0aea2365c4e17cea48228d08d2fd96432f7019d0b8022dd66431f0d044a42e0b07a1)
(br 30
(k 9 17 0x12c7492271106f93ea3444a4611151a7714b7444dd469dc64148d02ac832008289c5c49138dc2583c1ca40a1a14a8402390e5cc0d39ce85b011da8517b20ba7df4241b8089c7a218d8143b886520e0106d4c840ccdc92270111014054307859786649237644e0d9142e198ddb42600a343205628899c1c1706c3729a2d14640700a183c3b28c0493be5e0c874468089c76220ecea061710d2c14c5ac2283c0dc1d42963909330b60f06838181b8341d4296394480c44610685dca2d13f481fe0ac1fd2ca94ccbff13231ac7fd02b1c80439e97550818385b072709837508ac1c110681eb23ab68084ecd86848433b8185f20a6609a84f11b80e6d74e7808455d838bb38f86b37548b403e8dd6ea2dd93388c2c8bdd2da231946e4f822051f03759d1383b1c8e55b55b05b202ce0e90c42593a44eab6c808ce52058444b453b828195a0086957d20b75118385b031d89c0116c0ff6a9b40c13e4ee012283806dacfb2299dcb60b75177f)
(br 6
(k 9 22 0x12b1012a5823328c8ad911809686f92cd0eb5a302256bf6593ec5ad18446c29095ac0c00c6a8dee19228591d81f78a5b4a984ba138681a6e62078840189e341a1db52f3dc5196c011cefda8524fb0909f605069144554ad448dc4a130440984884df209aea79182f192d4242123088d82288a0a0886978c44606fe5a0e088bc0385ff5b8a4f02d3fb7c1cb23e9783ec7fdf70440ac5058f65f361980c3ee2024b4220b30886310545087360f27d643709f63bb33da6d1445530d0ab2e1f32c118243e892755b69141911098380691b684c8a1f3b1b3143100be80e7b084c413230860f072f37c92b5203804da2bfe2c4fc80edf60b681fe6f954ecc6ce8066d03ec26b93dc04a7e4df2a901c5b13a5c4683ed4c0b4503d99d1713c1f0345a6f95a81f6e9be56a0487cc28a0487c34040d059c43f6024530107e8d8122d29a2c4597aac3f762296c2296c07952dfc1c0260fd97368d9cafe6c80d5307d86e745d9c4e848c57b548f93e231280207551562cc1e7514031cbacbab69b1f0d0731f0c8371f0cb6a29dc6c56a34746e258071a022992d561a221941a09070ba1)
(br 156
(k 8 15 0x84fa264507844130d1942601064260e461d822308342225c1075504caff538647c0886d08b6110bfce2c1438fa2f11b7c09f64f97825a089c5be6da127d721289f6dfc111898f61d0c4a40a0981fe1d10cda07f918bc624201c4ea103007beda07f84c7c4598894460130ce2c50fa58a73e133a6f91849e010750e896084a236f827cbc100c64b42e47c3211b33886edb4259a1c22b90944e23c11307b50c2e207c4a260698432065c8089e315c968750b819c6841c3d048440d018dc2e6204e0613072f166df27b0c0c263f3a7689e13b5065424fb6f8221912d862d03f4c401508ec4e3f3a4e9ff6273c0d088b5a60100452171387c08aa8064901df9da9)
(k 9 20 0xf41e321f0703c46313750e9d03e731252c9fbe7f3301dbe1f5b818882221864bc6cdd3d37536420208c04dd5bab584926eb880e22d7a87113e988a60ffa2c363d2f190c27a1b212903e0e1606c05e60d81fe30aec6e0e83eccc264600ab48a1bb50b602ad311143a076b56a010786c8a4615ae23a56ae86d541b308f9e82c2439cdb745a8eb74042d66c8a3add29299461984c4a270a4dc06eb4a6661327f82665b50727cc42fda6d6ed322aa848361d6e8bcaa420b28cc2671f674026d4fab112d9c1c09f6a507b333cea280484c1c023a619b1f0d0aa0f9b479dba6eb40fa287674077c43064ac5b04556dc3e0f8dc5e135d0a41f1790c0c0255338d8215d0d86b747113e416179747d141c013f80c2d8bec4a328643e0608b4a27db08f41d0997435ba2a8446ccc1c8c0b10844331bf42f90ff64fb3fe0865ee1b046c22f09ae8219b2e86c35ba3889f21f05a2938192f089545d1f188b45d58b9c5e11058120b738bc7c3222827741f6760a79a7c06210843c037d024aa2345102aa27118980a161b546770bcef9e320b3dcf74502a04ee3e0cada8a1ca9848aa433e88c160f81fd09cf018981f5a9e82c21d18690e1f0584e943ccc0d3e8021907c32727f450780c17427b8092d0587c3cf705a980b9f298683a0b0f8242d0c90ce2da362986c23169f462120b0fa282d4f9c4161f07139d5900c764bec845977103486596e8c45a1b0343a6d5d06d4c5b3b9b47513118483d029f40c6409a10a50d84aa8bc775a8c8b66d0998b38865099c6c26a50b0963955872da8a096360626771f0717))))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000010000040000008004000000000000000000000000001, 0x40404005455d5548000000044000000000000000000) :=
(br 129
(k 7 12 0x16315086a832089f23fe964dc2ed68d8a1264ecac509358e0f5d3712b28ea13268615d21904ec1401baa0c921310a1a4302988074b8980f0c03a11749203e48605316180649a135170c25d3b6f)
(br 106
(k 7 14 0xf32c9242a06270575eb79ee185e00dd492276f548340530a3d7604621896cee5a378066281063412f51c29490315c0a0e237500c7d1ee1a06741590c0c636fa116502312e914b464378550c1a196e84913b2dbc6fa1ed2c5e66ea2e170c509f41c2a494b89ef42c3fe481c9aa71689207a135)
(k 9 19 0xfdc0af4a6313b4337083ec14056f015660d9920c26d90727734cf8cbda0d8348a1fedc974cc53188caea06aecb90a5b1d822a337e81f2354e59ed21087829212a84724bd298641b111061abb2e12c727190b250a666a465590a770beac231ce7998ee310684e0c21551fd06334788e41108cc08431b228342b0d90fb41b2090e7c1b0268f39d6868bc8483198bc4232ca2390c82108d94818571a868963901805eb3b1138c06320edda0e1640823463b42c32290888f7a0f9e4e12c065615a7d5465130356293118d40cf1a59b49c15b2e488e45994de16038517a0f0d5d49150726f210c80788882322a0d970141a02ab416bd06cb803df8c4540f3c2e8280c2a2e8837a1a2cd460a15018c96606c3fd0315518342e0c3b6084d24154c8d49c35068a40fb2d4d1620d3788ca41600f3775ad5882b4115a2bb925a38c81a3295d0c8e13f5056216238ca81748ec2c6c56840524e1ed347868df622394e1ade97bba626f050474b151b128698a9b894e413c493e0f90a80a151b186c55c1528432ea8ad48054f90455537a40994261e610b02bda0f0144aea00b3e697513d382a25a10540b62199be74658c1b00c929a2d0550239169dac41562de8b536a5b4dee1cd2c76654787868860befe844b19a0ca47a1284c9a0a26a5c06922d19056198ee84e41b2188641bd248180f906eac6543850ed07c86c26213511e6ea90986ef4345a050b59)))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000010400000000008004000000000000000000000000001, 0x40404405455d5548000000044000000000000000000) :=
(br 90
(k 8 15 0xda076c8182f2e3640da4bd5483c833e0085c131d568074359b0d3eae00d7a9e9f410b0021325978069f00ab88c693e9141e82320649617ad02a19034b8388dfc06795b42e0cafcaa179749042193d979540113d0c0087909a8f721b7446530f10c0a5fd95c2c33665a1a8a42e0aafa9b4b5a82905aa6f1042149079ec5a320d310ed2e3e1b8bcfe970bc1781a5d0492320bc6e656a81a0443390ba1)
(br 129
(k 7 12 0x7b3d0c8c43b4e98c3418db44f90d532d47a8a126636f1a83a781a413dc86299946e820905e0ad6666256d07fe84341d2c19425d56d09838f6768669737e79fc43451054db684e45a9a865d080a5db49224c9c92260ac9cfe491199742ee8317)
(br 133
(k 8 18 0x3846603ca602931dce4260e406454f4fa9c262a0e6309c7b15969245c32834bd17ed0e537b07a10ac0658b9c0f2e319bd7e1701002391683d98260181c76b337cb804011500203098399afec034b94c92132e45a018b41e1dc40ac72c715079bc8a530b8084eb401d3e6e02d53ba042e799cd0872a13185cd4051766f076d3b8176f45272f0042284c1e6b41839240cdd229c85607c92406d527f01151dc28f6228acf79e73da9f168532b1c812530ac0813ddc317086f3ed4fd081e0d29b1ab93e1dc842a2ea10984e9245c3a9e2107c982a0f8f049df925a62a0a8b9153ca624cdfce144f7991426a13941)
(k 9 22 0x168292d034de76230700d3e0e53e2b6787362030d219981a43018e78454188742d2580c1e1c2afa0436d3ccee1cb482a60750d5229028cf1ca7c344b0515274922d02a96531683f08394f9d8b46b461681a41070f6905526230990a014a818034482902f389c3914b40f098231b0284c55660a81502411684a966e0c41e821dbb331667d8d04c06853b3743b4ff84507a09784f41bb388032a66098150e150023b09894060e97169782b2b066e9140a83c18b47fa0a80e4489c54ce678441f096e3d1dc263b533e8260f3120c3ce8267693dbe97018aa480d8892d0046efcf6ed0e8ecbe1c46228479e7b24a0c422a1d83a431d918041445469bc0a2d5705e3ff9253a454f418360558a9c1f3e82d232118543333c549c73498147a07a148a03a30e52601a54b51aab4624e2606c4e0e1c13418a86223428e445a31ee9f335c88454341c09a5c060d51a051e86c4d260f0f3a056e284cd4765b0e218aa0da424348833a02d9829429a526de0f52d2767062289657cf0f4d45718c184839258ce12294c777b0047d07ab9e8c40102a659fb524c3d04151eca532da8380f5508caf2e7a134200cde92150e684032495a267d3d069973797e37d81a489fb5a14121c970092d0a920a0bc0c5aae41c4c04ed48a361dad2d00fb0a81cde276910c43690a9bd960196bb8066f17e2f3d819bdb42aa6420a84621b4b742a0d06d4c4f218f5140c3d1c8bb5c96c38540a26126c82708c26ee532296839b4fe493517))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000010000004000008004000000000000000000000000001, 0x44404405455d5548000000044000000000000000000) :=
(br 139
(k 9 21 0x8c8e118bda62b07904356219b1cde0202b1da65213ef41b260089a8dcf4a96a5308ce608c846f4e3179a3c2700c58560129098e97a014a83495b1410826e366616c040a3701a5fa3405836a2f6325c11a2c9dbe0115f18d59fc20ac040ad27183a2fcafcde73971a8053497138cde6529213a549a8e9614b94294ff8d27b0d3df140124d164b00838a40555035044d310aa0e479e34a8ca62aa940b28c3604070101c1ad2014966e523a2a8d816039a59e0d9b4113e3689105aa559b034151ccc2925a48182b23ecc4014c817541d014346e0e2301637013541a31208188f3c17818561b5888404760d836274b08c520600d3c96839e66fe2352c81469786c2593fec58d04d1d469052c32739b11a3a5320d886ed401c9a7301ca6b53e0600d352d1c768a68cd2f742658768110afdd61d9fc8f92a96c0c460e1b808370d818dfa004d51e732123dee9d2a1380e6e0dc260e565b204755f8ac5ff07035a40d2a66468960b3d9b86c560dcaa0e4d47a11341aa108eac03069391ed3209b954a41423a19ab2689aa137072a84255279339)
(br 157
(k 8 15 0x7f40a3c561b8a64c3781846ca278ac2b45ecb38b9264994d94372b391020f67a797e171266501df8d96a7b2b6785538273700c0515b684cccea1894d2b4a1999c532be793d952c0519803008ce9a93bf1ffd3c374a8cccf6a01fb6ab1468de9ec6468785e930dad40a339a4adee7c32a07546e29498bfb1a59452954b0f6c9e59f1d85ee51d818da174689b8203854915cf623468f693372195a27c8a4f6564707d0892bd0983427fa4c86a91ed1e27f8872649034f11ca926ef4ca5321c985e4740c5cf89f17ed3874f27d1cac37d86fb19dfc370e6f3708f3f1623e41ea70ba1c281d54864ac37aecb69e6e4319e674f47390b)
(br 121
(k 8 16 0xdcf6c71d5b90c290ba14168b1dcac430a50a32214d1b0697a5abdc741217433ab048647619a0c322f1cc121a490381234eada007ee420d1d1b23042094908c92058e999fc36a48cc2de05243a464e0682c0b130703a429a6a1378c7b8eb548ce68b26c3412aa3102e3731458666d469195408d8dc66614a2db4aa4e20462668333838463108cbd312686e0c314b09392271726cc69e7b191248b2f0b47)
(k 9 22 0xf49ae86c2183d74360e10c6c1d06914671fec2b219c9a43fd8da7a7c1ca61610d140844fdc362a86e467e84c5cb91098e8b2b39218e8217981a148aa69f18d622b02e3957870e44c869e00a94ca32b68668d5fd852b903f4b9f327e99723703f4af560de17b43b558da9e860670a3b14d08ca92ee32a94ee03e5a607fc3a0e81329b8ca565721858d3192ac76931a4e4014b248ea34841905b4c722611fe5d15914966e216c80617158324b210a42eff0605865242ba14d1b0e4de1b0d2f013408d9bc0c29ade04ca4e3aa68a7338d90c5c1a52c650081a4c72420b084e60f7b0d1fc4e4388a1b26a7a7f94109ec26d339458854f0106cee0666750b602130844309099c84b009c3a613212b006429a1a0e0d90c1d0dbd800858e8349643212f14d3f426a098e45a87b4d7a1d7b9953612d9536450781ed3259b8486a35544376b4c025baac9a9e7b05ff52a047484f37681eae7baf4ad831d074334197fce636006e4d407a59cc4b4785d1f2130dc863a92018ad0734b3ccc7309a4a841b2191421218dd24d4a6121a463113e8f1ff6f4bd0a43c23739b03431698343c5a87b9839f48d0bf61e0d9f52786236d53623a141a191a28c0c9e01838048c074690c01e990c2e011b2f06d368d1d4ca0118d093d8c0313e411998c4568d10abd18dcd099c1ce4314b092464e0dbdcf60f3eab8c849035080f92713d726713e3942dcd08384f4f8746c860430e99b883a7ce4851c95978562f19d36369f570b0891b5706cbd3643119aa013393c9221924565e06c5e494f570b4d47))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000010000000000008004000000000000000000000000001, 0x44404445455d5548000000044000000000000000000) :=
(br 160
(k 7 13 0x1f606128347a2b330be0c1c0bfc1f22e81f206991843e0fae81f5d070c85d0c84c1dc6b4114fb24d58c06c1c92834f3192c20c1e25761c430c85dad07d86ae201f64117a3402cb07081090881b570133ad43e7d0836aeb0ce20632c06eaa13502606c900c389c5c02eead9130ee7a8438a873d0650a0c83050bd684407028047c0c92274d)
(br 98
(k 8 21 0x10c07829d9dae786a5843010066f1c96ce60e2c4ce0f2b21808569b2dc08681a7aba03586ba1946e1a234b8d10c673d8f73c671ea3482ba2e17637b49d41a256a5aad91429aea25047a1e96c3d841725984435d1b22d62430ecbc0359918666f2b90cc601c6803378b8bcc2ee4507a085e5d30cda5d8d2b8746c640e94cab0dc1dbcb72086e1c1c92c74ae1b350101b88d2c1c063a534386ede5222298d4863d0bcc2811d10c349b5486c6a43378b858363a8f88c9661dd81e5b250bb4b21a95535a931c896ce29a3406318e9741fe5120e8db3230d3ccf6161200cdc36338e807b232dfc920fe9a801b2c746a7d3f8de1105868a5d41c3506e931f03634d)
(br 90
(k 8 16 0x28c364b148e8b45186d741421874479e6792cfe2383168d473670d3b41a204151e4b5d006e7e5ba9244edea915d1e1b16a9865ba925bd0e2d43118b8820d8f44175633783da08f45c3d16a181f21b5702fd99c5cba278da080eae2482ed941e5841178b81fa88202231d15c23610c6972ccba036dad40a08c2360bfb4364143104562902e076759fa80474146435299062d228a663671a9bc5c3dbcc82f5008b89e6f611d06f94fa18282e078423d430e838685896ab0f4177e2b0ba360683e4a9353252e0e25cd8b9560a679c21a0525d7e0501d904b1b0366c0d120bad4140d6f04c720f486062e0e80c1a1b2580912c72182e7ba8962eb788c4122ac4e22e13491f01c1b925d45a050b46c043083924462d2900d9e01005245a530d11)
(br 106
(k 9 17 0x8f16a0c12755d6d07c0fbb974daea9d0ad1e19491d0241b5abbe18ee2d228254c530e8f56c259f5363a07c86c4125b4d741d2ee18821d53210321ffc134610cd98c74450f4770c2116a9882530e87a3f6a2629ad4ab498c80cdfe596cdbca04c188a2d1096d06095d064c34103a1b228caa55c1220874092b9beed4728e4fe2090b696c12bb5a0641c7381974772e014132e1fb064429d493fb888f7f1624549973840396006da01e5098388ae23ece3b95c3a0104a0c20bb882197541838ae41ad0bc122997412af4e2088257568e8242b8ca0c136a03825744999130b506418b412ba16c12ba0bad6720c921ed386541e481db42e9581d96994b898060ef941d9c49011f16a571d1d4960e8ca094c491388242090faeb8c3816211380b5b0c9b41c0ad6c4119070082dd4033aa481a2f5ac1b797607c87a9603e437a60b48a1d0503e41afa430145a37a7c5b3627b847a5616a185815a951e1fcf28040dd6071c8a923dd4ce06ee0d8151407131f35)
(k 9 18 0x3b49e1b2c49eba7d082ba2d7686c1409209bc5a8b54c34ba7d064e6090507da644480c1d3a7683c3204cb9689c9213a0409423aa018c83ba925be34168141a3dbcc8fd2e8e81d3d0883412ba8283ec43990145e8b5a83aae15c262505ba87edbc1e8c5d0c23389115060b03e4745706885071d8fae9280b0c838260f80c26ba197505468161f01c04060e4220f4e24c2602c141a29a50821fcb1280a25890107836f08cb157c8091291998125737904161f3b56632068c23e03e444de088354c61208cda806330c23e0b0494c32020eb559e19070f0dc010047c4ab619065b4410f4825b250ca343d75d6b408d69bc29acccc0476921323fd64f6481fe0b019a84295c6e0d029ce0905806336d2dc58e4ec1c02cec62642d1485e1f89976fc68821b148bb41190046a410b00f1f4175a4e025272fe9d4965a022186c0cd4240d9a87a3a05a185eba0046416820a3550c1e5d00c004b4bc373ffbb62532321684c68011d46888ea5d06c020b1d0486e0921828f807c741b013343298960e83b8661b3a7b3d0467178647aba0dc6ab8383301838ad468e95ca7da47e8e283338f43d19468248f1b5d6387)))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000004004000000008004000000000000000000000000001, 0x100004005455d5548000000044000000000000000000) :=
(br 188
(k 8 15 0xf96c4a9887d2e4d091155c16dfc9b8295051589a3300414274701b187a93bf8450ffb365c0f915ac161b5da68571969814561e8f8ae36134bc3e390b790243e0bc2c7a1da844e2f298ae05c7a68d8550918e2d391dc45c0b0291c06cbfb820792e9acd4f0100ff1680c148e0f864f41346c5aae162e7e388a49a010fa4b39969893c611f49b66b19e8f8b68f028cc2c530ff58a4507fd1d5ab8abaf83e191858a7b3d15c325a4a8ec19174f8d)
(k 9 16 0xb0083d63189292ac10fe5b60cdc4467618864041d47d2a4788808182805238040c4e17a689a31028482c312982c8e05938069ae20f13446011f590a66f010452680818951c5d0643e6303050bc8e360b5701b08d382d620882db67722044320a1f85fa11ac85a540c0918b6cae11275f07e46709d81621ab9960b21f980a03059fa680ff294ca551ca54cc06046661e0e8256dd4190482f19034d01074df4f4392a32668c424116104656b752859a473639fc464a814b25789011385518b16ecc20b4d5f02bbb99a692b88818269c7b4f9b29515456952711af832dba90c4462fa5d7099b6571daa54a2f1dcd27393e69c2c5cb422819bc1180654b2610503d028b9840cde0f228c89d318dfe17ebaa84173b1382e2702997df1d85d3c8c440309b645e1fe96403378b4231901f2c8184c5c9e74119e7343219a57e71105c7e5cb71d93a783ecb52f81f47889740d7a9b05f14b208984b20eb3cb2269ee208e4434cb9d89c77078b431110c31f3d3ea7ca82238f08b58430ce93c7fa1e8ea01951397876712cd0c488a2d0287201185544630a1c9e5a0589098d))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000004001000000008004000000000000000000000000001, 0x100044005455d5548000000044000000000000000000) :=
(br 166
(k 8 16 0x525a2a9d8c12d1825a770e263f4785a1aef8ec92464e925840aa27c10711969c952b7259024b9d1f095ce0143acc598944601074e98d1c2d4511f68f1e8bc0a470158df417984b54e1e015ea064749190b566891a8f4322cc34321e3e96a5231178a729875cacce6a6420a76a5f5485e8a49033781953389bc84351f098b85e6127cfaa93d3781e12db42e1a3e1c92c1485f39629a041f2e4b24c48481e5321a1)
(br 137
(k 8 16 0x136dd08eee23a840c8c1e6713c1e475703e766b075660fd1280147af854765b874be069e2202ed24e129b8ec01c7458d34f652f34d6a8b0788a5a30dba110332adc1e7a0844fd534594225278f43c4f432f05a3a338f786aca44f09c2313895b51c2b5f98ddad31101d03fc1fa4e6515bb8541434c44ee060549fa2f891acae17d87fb400d2acb91a76321d1c0305b120b8040c445bf3af4a5142291d951e922ccc4a627fadd523d16952ae1f16e4f16948147a57b5671b45e0bb4c023711194b900ba8946e8f42fa1ad3d7a1fe95dbc5c9692a27508c63d1687fa1fb1c536e299c45a3a2992c2237a1032307b6a1d8044e6fa709fe4f19d3e537d21db874bc471f61)
(br 98
(k 7 13 0xca6f3b59afa2a734deb67a532a4aa01c6eda1a3e150a46f14ab41a0e8a958520d02a3a313783e4c2721874c3e0d55156063724808880d17b347c03d58892c3b610f06907b2aaeec2d99da41f2a491199a5b298dad21a1266b944601248942ac1dbe6d4a8dc0206cb34c2a0f3b1147)
(br 129
(k 9 17 0x72094d60e06478457c4e194be06c123024222fb063c7e3297c94467601cda8f1388cbe308f446ca062e0dc22732a80a3c0140c02c15b036ac6f6a00c4a1d17fb0594ab008dc1e9ac0d945c369a43409613b0aa6f0b8ac442500a3c2e7abe08a5c112bfc86313081b048dd4219d9ccb954a99c58acd077727125c48f26d378d46a9f4f661031a83b7c0211cfa450893806253c250185c966ab2d82ca6ab04051ea78c28e018b9586d110fa068ec5599bc05d674318686b1e81a240f5e9c4d2eaf604fd03f49617031941276ea8e44aa403f53657754e9e9ed3c0f048c7c207824026f9d2281eb19a40f9a7bd6100cde37a78037b07e8866f11e9f120b8049ecaea2789e75663fdcf09dca3eb14ae7b3358a2e9e0b876172b63b34172fc886801244d60639098392d9a33c1c7a2e6a89f61336825be768e0b8e43a05c07949e3989fe7b476167)
(br 131
(k 8 18 0x1333e28042309a3c4a8e3344d56352ad9c8a0f03c0427fb9c1eab54956aa33dea38391fa3cee136702686ed17fe29e8674e8d20f5b96a7876251c9251dcc24a39163b11829b82a354dc37ca9c6a47be6900210c79547e4b3d1baf8e639c507e8a61e9be40add0f42fc898148c1a4267a05737683dbaae26cb4c40f279abd803dcda76a2322968f59a39204722d29aa8860f0028f66a392c1e393134c5f3d02aac382355ab290f49ec507257f9693dec53e1072d52f83b7d16255525d22752303cd439afb3c5a695d610e65a1305239259be4c41c9488c4a12cdf226aa1cb35565d350d)
(br 135
(k 8 17 0x314b6731bc26673d03f41ebd0b47abd05022b303f53e9e65098e84f8447735dab33799c5a19c5aaebd0a8c4a78a2ff10f541e8b8222dcd1c8141f9e817557af639974622b874f62a7351217c7fb248750ccda977a7155da572d3d15c442d0ff6cc18b34ae5aa62b8a71d116a9ec7a0afa1741f4e0152c865f1e8ce9e1fe94c74f6089ef55841950ecd9a0f5ab1457028bfc5e37ab57267a70d)
(k 9 18 0x1520f1181fce2783de4cd0e988345f0561ffca9b42e18954720e3b13b92cc2f099543aaf8ef043c552b8c6a624798ac4c531584517f81a3806029712cbecd09a79bc0d60853628184c9c3fea1c4517fcb82a1d4f00d298bfc1d66cd472a5bc1f60bfc0a95278312d3b0988c0bfd4c30b7a78548e0211cec9e24615b8546f30c4b344e6a0184d9a30b353dc6740f698068b03d525b758116c4e0389fd5ce08c1f35dc071cde277751d6457c0138b58610e9dc46b61e8943b75d50765716274c67161004754c070089c2e079cde57c2dda88c6a2f6297dac6b2296a5a0f3737c96a53006351a64475a62a1be512c5312256e616301c69354498a0d188188aaf52fa0aede06d50ab042bfc0e5c25828a44e5daf836445a0080c3c2d48d4d586a0bfcd31e95ea41e064483cec13f46f96eb1280c2ebf0f4e006634dba83a442f89accb42d41e749d5693f28e0941c6f228b79d3c1f627803f49e07a62b757109e5a3a854044f1203cee8135b889c5a05624de9e138c471318e2ea315b2b8b47b0e8b576574f37cd380381914be5496ab86f075506f3b751683cbc07818769fb0ad3d5e792e05dddaa81738acbe550c423478a46255a797032be45f139a8cd9d13808aa271d85ce68f6f49)))))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000100004000000000008004000000000000000000000000001, 0x100054005455d5548000000044000000000000000000) :=
(br 129
(k 8 18 0x2d412114243ab5010058c73278350192c9ee62f010550726808ec26489c848611d668aa9e0a028adf51c309ecba832a49f27d093d17472cd0145ebd04c0639476316e2f1d03e40a269a7144b178254cb93092caa4d6301004c60902be8d82c1be49613fd3d9aa94706412631e914e2cd1b05ab8ca557388f5dab0584d489569660d089c76008ec663913dd827e200aec72cd1da3839587263174b602009b68437d8ecc69a4b0049cdc342680c56130fd156ec20084f621a0b0240a351ae9d62333d5f00283f51e361c8fcca7aba2684c5d3d8c4356d4184cac161a3541396e50985ef135c8a0c7b1ed7e4d917298c6ada8e0fd569a192f80ca64b27a0d143b4ba8c8a77a117)
(br 137
(k 8 16 0x5b906155b9ec747d26aac6d3707ae80b1d530b42d374510942ab004fb162380af6b70093fc1b8158c4f903e447f3711b1f402ae93cf41635969aad27682c52391f4b46c1b838dabd588ba8403139ba962385daca4373f0f5ba452e9c83f45d769f42a770791416472ac16365e18cf48e2dc701fab13ea9ab8f67d2e85215178145d3dbe9522e8edd2f5ba109dc47531d0bb0817371fa29889a3d078b42f3584f917048b9637d4722c72290a92c1b2f574789e150f63d7115cad1c5a7d07e8092b8ad1d6edd5311c5a09024aefa1545b5)
(br 143
(k 7 14 0x4cfa17d9a5d0526d5ca65a7b0a87f61239ac7b309485239732f5f4613d91dba258e4dca31691c1e7b2908ba6cd07b7452d63e8e2c2b573e70e6c21856ee6455ea3b4cffe1cc05367b2bb847159a388fba152283f4733345a171c92cdcc516afa6c7e9f0d0e6d31d34c1e8e45013f12b85cb57c7e215309)
(k 9 20 0x27c968720da7ce227c98ee5cc8a3d23c7e1ed306c7a7b29915f46320c1eb9668da494d0a89a02ad8d65f4ab2a580892bf0a96c4e5f0045f4f4d0998e3c1bb54d60d4d099244d4ac78b84701c3cbfab941b342a1705c8ecd408b534fcd33b85417628d97a17dfc4e0a3769839ae2c3d35b4c8a16805a617370ee1573479f9c9a8fac5029c411c15c5140fb72e9a61484d7c7e050d1c49f036d4e296051b2d4b702a3914a925ae8e2360d03cfcf40a91c6e450dc3c04058b09ce44b3583d34d5541d168fa731e868730d0749ec233434734d7d09cf4040d0ebc46e25a3da68be75f315a673334f683a31526c1a0a8e936715d29aa80527c74f5ba0fc127a2d299545dac1d03ad327a8d8a8f90042b1e6a17ae23a7d0a8346aaa36420b49a12098fc72090d5081454914a122d58ccbf6091f41b9f66c588a22c75364507391519a3a453a4d67e8f19924150484d3c8f0987a450689ea4b57cdd0ac34075092479a3278b4092f939f94e07cd012153f80e7e8f4d138e79c5c032e43472509fb18581bb34b1331a8e9141e2a335a60500c020ba8402354d035a426150da58e8b4a6425d2f04ff629ec26cb43beecd62936711ab358b7a453d0903a212d6e82d1bf474a64550b74242c0bb14a6cd05aa4b409457d07eb11d3e8a9363d2a42c340747a732d6e84aa48a0d0a88aa30f7340f90e79c2c5e3667b342e4193e53e4da7c5acd0f20315319f94c2d1c0fc25bab13d13e030b22868c5059e85407e8f48a1b460342b5209470f57))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000004040000000008004000000000000000000000000001, 0x1000100054005455d5548000000044000000000000000000) :=
(br 129
(k 6 11 0xd868144340815f43e8449a0a9e0acfa4d05a30c51e3f268b82b1c839351cc704c66bea11c9282400c574ebe6300a1f84d7c4a5639070b8be9a05cb60e4da135)
(br 131
(k 7 15 0xd8ad00dc81f7c2474f9a4390b83d1e14a3c960f39b05355a45a3d7c922d8dcbe9501313dd4a3910c361fb03ec6b83a5c5c7e086b704020092d1ebe464fa9cd21cc1c2e7201571cc3f48d28235b0a8087d0a85805a63d8b4782a0f45a175b0a9184ce40a80a3cee13490172d058369586710fc720f22c2e0d1fd2b0ce2fe494d35)
(k 9 20 0x2b4e470a4cd2a258c4be37230fa9fb0a88d3a5e02b463b239788e8497491f76c2dc741a0e630c5b63b335092839b4cc41e2588db61a0e4a94e060e91808305ee5662b71d05fed76d86af83b02b4cc45cfa0141c02172f36ea4313eaa5c29f3491c7aae5a057a466a12482a17dff60a6307d2857a63912233205535639b6d7c4a56275222d0b87abe5602d29182e0ad18368405c0a15ad2b8b14e2a17390713c0f6f94a0e95c1a05ab1b894be0e26cbe964fb9619680ee70fe2abeab0dcc530a7b044b235b0541fe660aa487a6a8ccac6f42021697c5f0682f85c74fa9fb1196a841c929a6a0a8bc62269e423178c69407c855c68c06c18c4e29d01542151ba0c792f80c369c7126a1c460fd856be1f486b50d308f68dfcd4a90fa7a218f4925f4b39ab8145f28c6ab673898687b615a879694a712483f6188bf6830680cf206984be5085493220107d39a9520f18802ae052d951424907a6100839187b2a6a0781a015702969982317009342a0a9787a3797414a715419a8b42b3480a16a7fc5e15350daba7ac484db075360e019249a575b81f8371cd3a8da6cffab21a2ce63a9b07350bc86250b68b1d219bcc66a2d0503daac7478945a02a1826c0814d4a90296d585aa61a1029535c595894331dd289e256d86d9fe44732199d39a9ee5a0e8f00c3516bfa6ac57c10e9dfd460ae0c93b62307d03119341cbe493558835a92d170b)))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000004000010000008004000000000000000000000000001, 0x1000100454005455d5548000000044000000000000000000) :=
(br 106
(k 8 14 0x10c1b8184d7407da7403a56e44cae2309056010f61d6b77269566b4503136e46400934e7074a818241d8988c9201b941a381d188344c1a55c5e1f6748c8a074e1d924020f40c1f68e2210cd23b97cda237d26d3811d5be90e6d6e258c40d8b65fa94b18d3889a822196188619573d832db188aa2221a90c4462f1a80723268ec24434a088643f4d0741ae59e5353aea3b4aafeb883219a8eca61936c590fd5f15a653a913a694a939b69a3b5f0d4762fa50b)
(br 86
(k 9 18 0x3948fc6e1e0506e1e0208c021307a58265b731f886378b6502645838fd95dc118d463231e3dc1d3e8b12d776e39a981ec10d8e68f35919164b55ed04c4601f11cea400f898d28d61b04c367f45829646121868a46514954352e9582ff0d0d839660d07808c50f2e95c861b5321185ce0e86d4cd234bd5e60e36c743c0fd1e6e290ff83d146407ffd7076f9ee21c1daf6fe637c3336f7011d7382ff34b6d1e3ea6c3a561a0c5071d0d4340256690cab83a194506aa71d2b8d8883b8b06a125906c781a052c9581a549ad2856e75703b16079da530c8e81443078695806117dc066b4a0e161ccd48a0884211a70d08a119cc261221d7f73a42611db00f96dd385822360eb6c1d74918c9386edb6c8fc1fd04fb3aa580dce0e0123ce6010dc4fce1b8e7e206f20885601071f8c5350381135d734bc83735316dbf80908be9b6210fc0efe29d73486902031f875b615ab9b6570d0b4d)
(br 90
(k 8 16 0x17f4e6131cd5c62231087f13c5828ae2304948396084f2c1f6030325d0905fae3a030bcd20911c220b5c898281e0505d3f9813a7d6ea5730e639355a88d8416122902c14bf218844f905c786ee5148144f9019ae351ffc193c88ca40a4e098c694188488edf9d647f55956731b0e473088640c46370700c0935b700f90918a6a4491c6422aed21020ff01bf8b511bcb6924eb4a020e83f63480886006e6023b03d66cd3642398e40fb26c86d755ac80424796d8835c9a95db60e161a048da7535018e64201d2897093280a320107ada0d6d90843230c94c0604884c56a577f593f)
(br 82
(k 7 13 0x8e57028ae5d0d91fd4059cc0a11148655f9c5c859b61b210e4461b090d1cc0a2906988489988dae0f22832ba12050185ff0283102d188c24165714f6c421a0fb034d63879c1a4f925aca709e749e476a0db9c1a420b014457984b6c42ae1c9cc9223478a4426201ca442bf028c9b645028ca05973f59)
(br 133
(k 7 14 0xea230dd16a914e07ea0e45aa4afe60952e384d20e9f39478fc8c134906e25238b090b23243050e60e4302859e0b6c1cb24654965241b839284f954b6d0205570d0bc1ad49fc35119fc240a0d0ae6ad2dba727)
(br 166
(k 8 17 0x1c895b6ca19b593e420ce54da124b807a7ca604dbcb91e246b3ad7230339748b1c0611b1e54016d894904f438c625af2e238bc6e9518a3c7e12e392a921fa440246320690d284204a7c424e01e53090c91fdc195994d5c2ac24dd148c04b6d846e4523b983203251a60f550281299b5c74a41a9fc364643e62acda4e2191862520f0e4ca3221e70aa2925094e4b3210d0a40f5509694ca12c9c52653906898276d01a241980ca43c53210107)
(br 226
(k 8 16 0x1eadb136120c8dc1a398e404ccb70c918380e9b29869518881c4202239cc6e09e7d5b87fd1c0437230ea0297490900249090c8020321050c41e4dadcd2038041f3e1210c0a0e9b210d89002360d2ddf427f82fd81824661d12cf822097da3014d209870d202030fb46db07b30662213ff4653090446c9c03d9ae48e9c43864ae8e2117809731ea2fa42108a78158e4744205e9278d5fc22ca4563a11108421a08884140c1d1ab6c3247ae29b4c42091821a57024640a23e70dca6738bc111ec651ca666298844727a9d0e0e06020fb)
(br 137
(k 7 13 0x31278181f48b5a0f160f558367d3da9b287b3e80ab4a436809244e55a040fb0080227489dccc4f916b75c8c24470448e6208eee111b18dab6c146908a0c3a532e8009bbe87fa2f452b5ee009589f23dcbfb13df41c1f68e019da09add757)
(k 9 19 0x2f1b52446046f56d83fd24feea01292b708a577c23ef7cd6233365cb89c331b4d4062f15d4ab7e12a452918b6d6571b84b4823608be4ca0be4ca09370dc420788b582154adba4079adfdb697d408e25061e2a8e46e235b2b8cada36bd492372a83fe1bad8e653a56b0531a848169484294755296274741da95311df011d48af71cedc9b2b01e73b52922c0dc9ce666021984c1f622c9c25bc8e66d2745809a95a2283c04371dc2652a91e86c9d544b458fab5129848e452911402d611cf302433dc85cc4b0c35a01f7371844eb0a991d8a351b230936c1d0278b39809a84aaa122f0882839528dc8b2716c3727628084e014583d450daa8e67d13e4212735b50d73dad0086e662390ca6e61dbefa6c5008d46c8c2423ce0eebb4b23a6cf60fb675a01730d8483a2206c8e1d22c5d69b34d848ac06110514ab81a958952ca63318a1d0f6985fe2bd4c0814a92916c270117382372312c722951aa84872d720c2ff230180a021f4c3669b5d2117422109381f625db13ec513804246c341c2b936ba0a531481a27fa9c0dd7014629ecadee020f9b01c238382d982b3995c1a02a63d82ff43a9948886147005ec69a2eb402fa02307da39984d5a351f437c9ad387b93d6b4f5f140283c066c2d808c22da94041ecc433c41e739f4d8688f1d2a9244e4f834fa1d398df9d8f29530931)))))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000004000000000008004000000000000000000000000001, 0x5000100554105455d5548500000044000000000000000000) :=
(br 164
(br 129
(k 8 15 0x1ec110791434451e80286fa1e835660342201b37db9014a10fd9cc9bb90221a1d3781a3dd9a6ee4068cc600f95198d1efa07e9bd6e17e9ce6ed12967143445179f4d277088da58070dc5f95eba8088a1cc3416b6ca2e434243790c3a1b0108bda1b4272138ac667d3ccfb5a079f5e6026b8457d362c9b5460686bb3450e808b225279d004b73786d0b08013d0d81b4230834571360fd3d0f79914d21ba75d)
(br 131
(k 7 14 0x17c92552d9342ab70fc4ab222894b70780b463e91827a7250d0420d1cc044a3a453d0f4c6152f9644e4d35c780dc51b4b08afa26936593ae8d72637d492e674f32291627268f41b4662ebbfb08fa692284a27268598a4530ae5e69f0d3901fa1f41e0fd3d804c27a4f9a4343659a6c927d1ea0c1a1ba35d)
(k 9 19 0x3add1f58a012d8ae1d2c9240c727a0b2c50f34a18144ea9ed43ffcf9078afe3d10d1e83028bd02d3a85fc3a3d4d174b62b9a4798e90e0e8df4343d0a8341b89c045923030367c3d392f1e65d05068492e82835341ec2092069f0517856735e9ec6e4950b14de9a54a1cba597d3b4e2a32e835a46c00c4e4d5083d689a5ea7c2526b06b41c140370726bfd0e2924fa1b2d4fa3a838197a0f9f0d70d608dc1ce4545ead43a61c54d9140ee28f4f61b30db8082a00ee2693e8a98461011d0746c1ba5a29189a010dd8a4d52a5846f11bb5436062580c1a6b9103a1a660687fa8a12d3edb37ba8552437869f43ac2be0e2f303f53a53ad40474de18abe2ae434aded5661a628028f0d26cae69491363a45a17d1246c075d4043d3b4741c811f43a2b01a10f61b1522ce9242b34868182a22869c2011588a1b42724d9241a4d80b0d18882a2b454223607e9be4d0aa8434d354be80a8e834366ba7399f5641141c8627153188a1129ccff15218e8be1d5e82a7d079589d5c591ffb6607c84f97d318687e6f218281a01fa4b215a71acdb460abc9d5347539d161fab4ac2f9fd284ba60e29ce9f13ca2cd60e754db913a11078389c5f0aa69f43f63956870f359f5667c0c5f07442594fa183d840211d22838ab7c8c1190cfa2a4559035344e0360307329fc544e66219dab900ce7ea0380d36453f18a62b8b1e9ef454630ca868fd08486599f0da1390b)))
(br 204
(br 100
(k 8 17 0xc02830167514ee06815f40f436668a121eadca6db0daa4a92586888d533018780a090b071b60b3b5080a028c82c0c12c11980d0289f90905a29dc452a47c16fa1100c1a1e0e089fc0d03c440908839b4cc058c3e8f864028241c2c1b8e88811028a644023631c5532b1c8804357c0082c1c088f4290897c47220e6620d14a61894c441e0b0d00c83ecccba0e0a6994219074ba660e17c2229330a707330506c8b1d88013748ae52e82824653d044da3603ec7a290ba9b1f0ccba1fb050307a3244da194487a052f89677368f8725309079980a0d0241e0e47f3ccc4083ce9d8120f0f98684050359)
(k 9 19 0x222283a5fb50467c6c1d3d0158401db43a1a029ea8405190a80fa28e8541a16398657a0745e0fc548e442c27cbe8db18220b02d8c5d058720c3a06858730bfc161a0153108161e299bc446115fe3a03e63aaa6432ebe803436610d840fd3d834070e8454c0096db41e15830345283804441e190aa28fa0d5088d2e16069b42a00864bc46373a008551b150f40a210aae8053b0bc0a157541a29bc08ea8ca0b630d4d1342a07084cc3d189943b118dc2c2b420f41e0b0ad080e211d854cf3c0d07807db1785ce9256402c7a6106404744d844890b75218fc34190694822292ad6a4305a0c34b2197d13ecf38888ba45179bc863f1f08c2c141ca741a84ffa1546dba5d2183c620d088b20ddb0641b6a0165e116d8de181a210c8466c790bc0a0d08a9c1db6fa2a59b0cfa418161a3f2b0344505075f4791bc367d0750808f846316d8363213fc5e16119f9d0bcd3058fc0386db03c2a0b595980e590a828452eb6c3e32b300bef083d06c0474058bdd506012c82942837d29d6a4b4190602590d4da3))
(br 202
(k 8 17 0x2906ee8690114a28943603f40306854456d9fc2a66b2488c24a00fd9b1f0c8185574b700934220d2c8547b27fc1a6101da96a128c93f6efa3601b0d0307269be869c92138cc2b622cc36094500d4249590a88a6106854259f34b0dbe740b7be02077f27cba091b059661363e1a0b0c8a4375a3e9145d078686c047d15a36329b15038307c9215c1ec5b61fc934378ec0eb20f80d393a5950832110581e0fd964269c5db1250b21b07268540c039980d07ea7dee066fd703236b306c164ab183cf)
(k 9 20 0x1fab31bc7c07eb4c2436c7c224a274b277b4636d89c7659b984a2209b5530d0280f1b44e023e112f486ed2582869a9a0c9416128a08ac23e2106539b18b6059b2cc0fd0336c0e4e3e1a0084aad9e9181a0f550f41a34839384ae8326f086d24527c8b54529848e60b04a7d6a1a3602423663683f6aded07c12274b0f416088c61243027b5851421825024b051845e450d1b0610d86416b4aa0d188bd75f46f21c5fb3d89b598f86ae8b507ea988a47ea7c195983575f471378dab85b0f86c22ea07f80d07ae81a098107a1b7506a59fe4473058240b3fc8838358f844328a1e87d740c4e0c20aea0ff049d357c0b0d24655218344236711ec1a8a5d150215d05379247f3b0a8191e4660ac60ccde291da4974573c020a82c1c0eccc816f9757c3f927c164b8350c889c67c8643f937ccc0ff0360cdea17f0bc226f1482c3b54c452e0b038680d6125974173c96c4062096125c788d3417db7cfe0f1fca60f1fc7c1c944510e16211b032dc3f80c4f228a0685223076f80db41e298645fb0583f6c2a66388de81076d8df67f01c324d02f5ce205b84540e841280c4579803070f3350d388a530ab0c210581eb866530a8326f2505d88032ba7c3c4b2680d1486b179d9e780e3b3e82a028f1180fb22854761ee78eb617f3308a1661078c4420d06c1a0f4b035540c36a5a052e228276425a2864ee0f19bf80fd0ce780c9674379e5344b758a8f20553ee25597034959))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000040000000008004000040000000000000000000001, 0x140004005455d5548004010044000000000000000000) :=
(br 148
(k 9 20 0x79296db1d022fcb4b8ec21874223105e6b0487e6ac458e5acee5c5c2b1baccb3398b6571b92ce6399d8a273294d904841a620b8f401899fd56853982839aadacae311ecda148b05bf0d916931185c266e120285842351dd36f7159447428908d4c40062e4bcb8759e1a1831148622307d84a642911884563b0d0a50a93510f0701cfe4191c5edb03005077152adc460c5310fff86069ba329b6c8429085ec2317cd812b7c30f056ae2f6d85eb8431fa3cc44fa7f55c4601e560ea511a88120b1086816cc07039cb07118489ac8a6ab30cd4b233d98ab14437090583c1d9d061f9010bf7310cf4360e1043c42db7f06aa539bcb2c78b9cb6ce350c436573080a3f35717f6ce081dc313e6927e8866915e1ab8f251b50d6941083af26a1a83b5dc40f414f04f716b00483e4d1722d6e97937d80489e59e414c56aedbd718bfac80679175f)
(k 9 18 0x3e6fd9dced398541be229048e3070a84c04db89e0e6a884122bb26e048567a051bc6c189cf0505ac28dbc84a91f04852090fbc46e360f814121a28dc4391f1785d581f903fc410684c1205d907cf207016563d35ecd5a445cd50ac12391fc8e9cb7171b942fd3b0e22f074142c6202b5462121f1f47a3b17af116820910bc41083f28458242ae507cb3b578a20f4ac16a92125a14765f8a80490bf92c2a3be502a777f4bd78b936578f4ba10cd8d80bc30ebe87a2f18c19ba6f6c80b1d378b8155e578de5131abc027a1f961042c29b25863061b46324bc3eb70162f0b92cde4fd2b9e87a0b17854ae360f8ae0a3d12c425e0f37b083a570a82eaf0ac892ce6829e3640b0243f7ca07ede42b0585412214242b7e059103e41d1cc302c31beb0cdec210cdfa82e2f0a8171f178572d3c0622e3e0b2fc0ad648bc83a38a515978426205442b3b603c1c5e3b02d1d47eb0625825e583c88de0f00834a65d19d062a5e0a964e6b335a0cc41d86c54bae34e3240e19c7cf29f22d936dd27938b65657ee40c41024a62e63204f2051198d8322007978c5d34ab70172a442b970600856051040a011eb380a03e7ca28501834f122377287efa4d9170428211083f5a30d1d2e51fb66b49ec20051fb55ff2c869ef520fa42c658960b2fff28fea7831703042aac1aa2150294ecb278bf2b3a65e41c033c9cc41c338885a700f921bc8fc268365a79278322be35a9582e901417d28fc86020ab18152b738040484532034b82e929d3eb7044ac5c0514ed22fea279e405c14174e1507d3c82e2c35f30d0699a37faf35))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000040000000008004001000000000000000000000001, 0x140004005455d5548004050044000000000000000000) :=
(br 160
(k 6 9 0x57118cc179059c2c0d218545e1b86ea5310b48cae12055ae4612e3a887855abf4cdae152f462150311)
(br 166
(k 5 9 0x2d2f37d5c826f38ce66adf956b95297e441bd210f41a3797e57aa2018b6343115)
(br 139
(k 8 16 0xd737ba41e0b49e8d9d57b1c7916bc55e566a06fd3f81cacd48c8d51a642fd9a87f129a969b86e0b406231bfc5ff0714b1d5faaf6b0e907e4d55e252da535cfe9903ba4378d018a746a655fb5e73a94c3108bfc07d8183cb4038ac2f957ea95ad7c0740a9e6a7d46b047f4b9e80ed61b9acbf6213a188297cd5fc4b5e1e78c46252f823a561838871fc7253070b8aebe31a7032d5b05637e30a8568b03da60545a3c561adbb9cdc991a85ff35959a6ad5fa17daa0735a781b820512896358943d5c2b8553d04578d42a2d7b3101daa5490704840f1097d4a27f18548c5b8e80f4b573d5b33)
(k 9 19 0x6a3ed360c5057a0a8f698616e96896a93d13e6a1a52985059c0d2b874619a85eaf2b0741a41a55bb3858a50d0c5523d06a88379f069842c058842f915b5aad5c158fd8ea20fc2c840d046411d0b189b93e63958855c06a881a4237a52fc8991d0ae7e8f0b288aef4038d43507fcfb1adc069ec5a5f92faf42d0dc5a5f95e90c6878ae0b17616822bc2c422bcce169ea31ec82e66ab946805ab8cc82ce8d1b150351a398e66e8f03694613d835730d05c28852fc8dc3f2185b586e7f118461a524d90d1a3f3d0f0c23fcc8147f377485cb4b73383c855583c2e967a1e8a434234ea6c2d6c240bff2e172f88b4354859581c0e81c86165d20e1adc76b38b634210bf756e5d06906944e98c344da3c84f60af1cbcae539185843628d208abe8a93d068ab077494af40da794e67749a95e57aa44a6ff75180e25335b0cc1a0adb81581bd1687858b6168f43c370156c2a8d2305a3d0f6b0b42aae12d242b4c17f908bc6113f40fd046a529638c209852fcadc5e1e078090f0a91ac47b1083cbcae162fa6c7e1503c2a16094bf2a21a1b53))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000040000000008004000000000000000000000000001, 0x140004005455d554800d050044000000000000000000) :=
(br 105
(k 8 14 0x243ecb578b40c0a87c2ef2be0146e2b1a8a87cb902c560f558a819be1f5f330cc25604be4756199b8198b5e406175f05a035f19d5b49086603cb4df0799af92a06220a97d2a0ad589801bad83d2be01884a4df3483c2419df764222efe208621f3f9ad930216c2fd01829d9022d049196e33b880cf21314a06132300c761b08a0877089da046e6646b594806578c42a018bf4ecb5ab1797)
(br 75
(br 94
(k 8 18 0x59c183e93c56e402c1a1e5d0bdc8560c0c23b193c1d0483ca73110442b518827266407fc3e0f83ffae6b99214522889f6d6625d03a8b051f9ac240507442310784664541c0dd8ca47e2da147e0e14c8f19983b9ac1c2e91030aac407fe5217c8dcce665c292146281055a8063b25af144358a56a7151058840d3f1858e335a9c57d4c1d2f986b59b06ed310be9fdac2435958843a0908988e95da5426791aea209c919afb04971702c96bcb47d2789b0b8fdec544594e9d365d809a7e3b0ca68b12e485ebc3fbd9888ad4ba0a8fc160d1b878a60f06974418e94c1fe41536220766434548405108d66e1fcb4c27e0d0935)
(k 9 20 0x12a062512a23b38d40c1f09f6bb7725608b204e540c7fe0e128e90fd89422520f8c20b239e3d34609a15aa1f0aa787e4429acd40612bc809928a6ec8514894b2f20184d06252cb583af9d679022d71693099be3b944d40e2f8ac5b1f05c192cac88160907854b611e511613019a89425035c5894266abf232b5e1a8796b23839ca4a1cc2c371103c05fe3abe031a888be512e814850408423ba47076b4f37c110a463220f862520ff8392e0825df0942f9283c7c260eb20990a45c884f7e54130bf322376480e09bac2a1f93ca79652bc6660dcb64206c4a051481489aa5ac2409d1a144a620e0622c240907a88df911996c26128841c73793503c4282289ec53099080e1e62be12b0532358840ebe2f1360ad32f83cc444b4214d50fcbc64426558bc5231b91a8421b2d2d83e136b070f23500cf25b92be2e16c229557a44ac6e2905c510b95b741f812c9f8b4ab214d61f0740842532620b8cb60c445a61ba3014625b166383f92d819bd5e149992bf8070b88217af168b217b97f0bd26371b04445f19894829070bb58a2811980c0e188560537909492cb82ee305d2611cdeee5b09c181628834128ece0e026478307250a20e590b87e930babc0e5cbf168ac4a7b238841e112bc8e0f2e8fa0812bb02b042e37f82103158946f048f9041c8b0bcbb584a014b606213f01c2d08bd8226bbf2b1484c10b4ca27b051594c2a47208462cc4055c8945307c98dc018b894bf188144aa2bb2b05e1421292f3b))
(br 93
(br 94
(k 8 22 0x2107805110d9069c27e83ebc410dc35561b053154b358147b078346e3a3d83ef56631111ac7ea206c290a471f90c6e7b078f838424123814068c41e422a1891ecc41af3b0340a3c4a253408dc75362a1fa041f5ab3206bc2cd5148dc76af25719987a04b023f51068be76088435ae31d948517482c77ae131d0f0525121058162e8617e0d6607b590f0999a04b64211311923b3f8cc26be17af2d1225a1f0b49f5e158d03a663116862c3af074f45e558be3d4a8356c5e316180d33128d7922d81054fc050a9b908348e94d8efa83398788eafb1c2e86253740a17af0b0758e3f298d6ab638bc7a22488b4be40a4463c642fe156a215070f35)
(br 133
(k 8 17 0x3f86ce69542857fafd8efea3239bc3702429acc9039bcae1bab168b86f1722e048e54c2b1d441701707dbb95902f91d4d95c074b2157f2b86c0d322e2d1163a00cce8b070b8cf2e2a1699c063daf2aca68b5d85dbd44ec4708b1c942511c220f3b42b1c334094c4ab6038de3d2ba6d8e061fab0d06f1619dbcd276250516cf65308952433313a2a0e9682a771f8220ec933044e9075b2041d8e8f4fc3f6c039699c11348e94c7f6480c221e278aab80e99b480ca74c9edb62a11413042227f9cc057d1a40a7d24c553c05399083a3f3d042c1e90fe52a330283a150290c7e0ee25793f0c530887fe2d17355f)
(k 9 17 0x5abe2f01cbe7a4f00c944ab050a199283b586dc98fd52313f8341cec25290c22d05062fe820d2a46c6f789e8c20f290c4f232c3ffd5488b4360f2a00e451a3794c621517bb83cec951487707ca80d1507e481916766e19aec1703bc4c903b4886a6be05149166e17d8452370f6b1172a511b8545e0983c34b2098263d028687af26b5f0f40a77566d8c41850ca40a0f1a9692a61028bfe371784a521704efd045f8d4962f6e9ec7414df8d4f6de7a5d8dc251abf8279e2ff86ad908788fe732d6c8cc1c4a169ff8c0c290281a0512a2c1f6170a82a0503ddd8e006e207a757208b47b239bcc634ec3b00c76132d00cccdc03abcec310514b59268b1bc142a330ff66f1703d0685c1d226b356dc082e0b968df1a775660a54062984fddb358c4b41b37b54626b24506340fda543dc113d2b2617352bc665492c1e312d58e1af8880601f1a062511cafb3308afced561306676c718e7685770884eec30c99260e9888826112156d0433558b68d0999c0635076486af95604cbebb06410b66b131ad1c7611311758e1335aadec6e0a03b04b2951e4277e0f64592088f5845d08869a8cc51945d21cd6cbe1a953591c95ab07038103a8d56a18968309988ceba4684c18b6cee5ebc3708a14c33387febeaf35171f)))
(k 7 16 0x8178b1c525f1788d561316ac35b1294e7b0ed045e230de237b02ad9cca443299cc0a3b17b583a05ab0b52ca71b86ca26d88d1a52158b2101ec329af42a6f2917814234b00c2a8102e38881aad8b886211b8e75646075864652118c426478b0b6852314af8480288c0e15562f128dc232ad4412748260410be8ac58be05c70b))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000040000008004000000000000000000000000001, 0x140404005455d5548004014044000000000000000000) :=
(br 106
(k 8 17 0xfc218641c9a3e110aa3964489ea0f5a157107690b867d59098c8441c310e91c320c9c43a4708839d8e23baf2a4268320cbad247ad2d162f56c98c31a694dbebcb2c927e4769d038adcb1d877268c82cfa11ddd235ab2af3d55ed2132d27061379ec376263af2ca746f3898c0dfc28e74e238c3a83770b2ee31d708abcb40c6907ec40986bc34d7b675f2c134675c626957969384e5c2181abc269fde4a937854fe07562bc067f750b4460eb613428af2b54814863f2bc7e1b0284dc4de4e054de9631498e4af0564e15bf80c0f026fab0514c95afc9c9a751023606aa1fc9c0e6f1e8bd06c08f4de0ab60d9fcde6e222bc57d5bcba84c1e9587f5e4d2708f5e06831f35)
(br 186
(k 9 17 0x6b0d8a4fe6f608ab8b118fd827601514a6690783e0b7183ac4cc1c5627619859fd787e1b5781f3c28ae844326f0eb3b19ba89ebc3f139bf3c94062980a14cc4320b33244969d640d8362928bdba81ffc38c2038ce1dd4464a3295406d70788d64deb301c1103a0b088399d9d3dc861258e9646914eccde4a0069df599895a43911895beb2153f01d0ac3b49bc6c155d47f9245bd58215149d832874fcec524e0167633751392d7829612b8547e1440a8e15270610894d120eaf33139bc941295452056b88c1e66b2239e6221189c7c6f3c6bc4b2cde1b60902bfaf1bac53664331189c1f65066a27e054cc8e23a8d343e1305129a83f072a8b20b2a9283608c74aa4a051f04adaaf2895f46150187fa04e45190707acc48288111911cc5841d1f9454cceccb26f055332313d7cc8d36130c2772150073e8ed70552545854ce6430a648eea4659359d)
(br 166
(k 9 19 0xdc96053688e14afc7217f54d945e371901ea20b0285307a8814fd620ca38620c82c3605852ec0a7e5a015dcd224c5e4351028c9284c7f51a1c028fc643a0b17e520b10e196eb946de2c5020f5102c329739478a9d8abe311e4225159d8065451c5f0ea3069263f068f4a921184f22f1fe464cc069d97e13ab0645eca12aac180f6a22919470841e5f0e5a1cb4cde0d168132b5f90d946b1d82a42bf21d58a2d332c2858380f169442c5e0fcb5728312653ae6f3b05f066938a74565c0c191883416055180f3480744e78728f3d6e4ecab4781496831b3fcc9981e531121605c894e9cd4548c21998d4de4ea7c1a2a2d0d2c521c39042afa19866da0fe1cde76155312d0a610186215408fc70c3855047a1f8282a396ba749d6783cc9990e6f02a8cfa45a71dc2600baf0a133b2d1903a01d48fc861dd399f8a4ca08ca0319330333e993098e4509b7ce82b1d8fc741a052d0b271bc2fb0296af318af47f2b1658420f05817e605c28fc05232aea3b53e9c41fb43842290e8ff0f5cb40cc3883120a70ea20d2d0310242069446c0a02e1cb4d53432a15068e3d02842e2ad5440b9e370261d4c9540a664e02a1c7251831548ac7e8504efd8e6d5104ce61c9414c8e135102a761c9d6f273b22562054d1f)
(br 90
(k 8 13 0x99b30a71ea890ecc6f7f016693dd8b3c8967cc8ad781c472883406ab43fd751674713060585ed7865d5c4540c0ac49464e0ff72c4383a04d608944069094455fc259a455c6f2ea055d4498aab5fc0b069bc0e0c28a04510b078aa8ebcd420c1e565189cd544521189ce211a5811c883fead943511fe566787a8ff43bcc3f61b00fb5d2882c3a0dc7716320a06c3fe0565148310da8816140f0e8c40fb0d072d)
(br 82
(k 9 18 0xca29833482314954ccde250b4d30959576a229870dbd60956693409c246a20d0325621293337e0869014530a562c54485658b49a3caa2b32459dc7e0f8cbda0852661690fd39c873a60de2cef061c83c42aa23984155996c2cb3238f83ee402a74b98909c38a2b14cb79c22e944224182c3834cc94fe043dc9a47594520fb275122a0e8a40f088a83f68e0611c6e5702b3ecb32386dc33203c821b12a8814170a02c43661a5a0e5c852062d05106d9969bd72b10fd8a65b087d60c8c40fc3a983d44532dac4e4cc87034c23f43d99681a7f0520d0f88ccc4a87eb6999162d20d418ca2903159729c5a19078741454c3a192db337819d1d982d076921c3a1f5302d07695887843f5998b419109bb460db337b6cc8460a2395d85ac41f3211af51a74de031502fb1c85b0f32250185a1a40e6d0fd7e5996d199cca88f60f1eca6b189152cc2a1a588ac5a4cac4641511294727)
(k 9 17 0x108a308a8b586ff0588e0b0a0ca143bc2e08514fe9541fd02bab28dc7b2b60c1d61a0d44430788e73208f88e322103e0f1fa382c34a0d1c6a0bad51750333c064286c16a205168829928c5a99299aac4390989439a7cb44aa25682a3e09386a388d4a332a2d266d079562629b486d440a5bd220caaa22a994141fe4471aab506a346060c8d5663684d624702e093ab8bd19089a46e30d1e148303dd57a85035885a0f5ea742d6958939488e2a96d0b820f68e323d88884a437088846c06e53929737db49fc0582a041d409a46c0ff416a3a7418347541b991c62d391ca3991b011058e69fada41c3320c9970a8c6e2479756d2147903958e42f2f50a160d657f3507f90701c8fd7b2bcaf0e0d49f2874f8b9c53783c32ea23830a41f4222907865d6ad0a0e6d046912085865951cd2065da65d26f051c34eb88851b258a67baf993536562d21ab05120371ac42b02cfebd9e4606f3ce3118aa7b118d9ce2438cfa669d30ce622e2c5079a81bafb1472715))))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000000000008004004000000000000000000000001, 0x140404405455d5548000000044000000000000000000) :=
(br 166
(br 156
(k 8 18 0x4a9258e3b11832a7ec2e553d299043b128dc9717a9825071da38a93d00d1da465dc128383d06a890427e8fb283d77639a632af291567a071b87ce60203a7da66a1e10c1eaf65156a3a6578d45c0f98c321e028a6f819510f83551870bb498c1f6fb54461d88cad942a43e81510b83d19d31cbb896435485c32237883c19036508eac6e0e0a55620b28c8763f2e01b2c9202da019252a0c8dc1d3a310c2191cd94da82a66782f941549443c6f0ec6e820adbd0ed30b978d4891aaa4326f6d1941a1ed24232cda4b15606464711c96aeca148ecc20d0d8f55432e451d2e599c51487693909)
(k 9 17 0x4702a82dd0095824510090abc0f048c43401158346c208c8ecfc27e88d3e1e8d8c4870da7c7e8221b749a310a83484293c5262f5113e82421e238fd3e211b834253f60a8341e06b4815078641cd25661acd0c85058bc923bbf0a40d058a9140237a60777a1e05882a21b068ed02a601a421ea90d8dca40b01be2774a8eecc6e8602c821942d35c5061f476168347518a807409f82365148c50c6e12da17a5c2f0c9fc8523070027e376318e5e374b9fd342684864c6e42beed950a0c8aa421f770ec12da599bd14873186443948a969aa8ca73a5091c4d27351b3c19179cc32865dc127389875107470a5023d049146c871085e6d2291d5ea23480c8e019b41e194191c5125837296d8759832de288f839fe50469239b53a08a12212383d983ede11da45394da48e23d9ac4de0e7f90d2509b2b179e90c19b29292a08d95021ff9590c7d1ba1421596a485bf1b8fe7ef63b8acfa471a48e867a0a9fc3c1c374292485558390404876f87a07c86c7ec62301f0a1c8acef564283cdc1c0dbda7ccb4769330b2bc8621b683c658de563f2190356496d010bcca0b1d1fc1ea30bd0c6e63128d27b308e8680adb654fe0249171f05776e30e4a2020587dfc3fdd802ca771bb68057c4fe0e2f0b034d144430d9cd95022884637269cde83a7e61144f45e4f94a655130a089f6927e74346d15a7c0fa526c964315012135))
(br 158
(k 8 15 0x1e84463009c46cd36102c22318dd1876234701695010bf4e213f41f3f4d83a5115854288a804fd047b4e002715feb24cc768e0ba540616ae2ae0915268e317f83e7b57a3002663b471b6726c7e408a9341f0889a360205b52978592a3e0d8880d3822005442a16044ab0b3365ca9351c08d4402161f650ffd647658b9a82a970bd88ae09025c42b91e485741918268c6ab1239292a3b0950317ec38063b00b183e3d6703cd42505fa67378f4ec0223b18d)
(br 174
(k 9 18 0x1d41b4eb1163479e068bd2a060f4741a146b377a7588343f6de1d81fb31854220a45465040aa197aae3b10d7a46362081c040f0c8240f2a228368c412a41ec953519bc4aa8c28a087ec42a9b1d3ac46314835bc1c96242ecfcec41178a40c018347fa3701318cc010565c072a0bcb656030707c762b9e9972e2e084a65e1082a5b8750217190f9783f41912c2f0fbd8e8355c6c4b15a1febf924042d95ca8ec7f0f81f9071d8b8cec59c1b3e96a2181af50415084223d06da8a6110f83ecb8ade0dad46284a292f07d0462d5abbaa540eb45b0083e09088381f03492b4920337806542e3b630ae2f4a9e9a60640eea3b6500945042f128a43237248ec443b1b8052a328952a0efa0d8bc4fd898705e1f030bf4824b9da540e4a8ca370f838bb3891410892e184da952d8dce42917ec5fa6075a4603e1d87c92820d97cf4a85cc903865a0834b60e2ecf631a2887b409441ee10886b140f0340f3780c4aa2f6e1950fd84f8682c1c7511042222586b98430690be81a05bd8bc6c54438747a3e54a6c7e3fd8cc2c9b0d8561be9110116c1a150873d65068f83c03456370724ba8880634288443f605844111b1502a231a462eaec960d8f4866f0b0f53a37cd9243d1b11170eb510b08974e10d0423a2eb4c57510d144443d06eb82eb41ea6c7e3e274ac459b11044ae360b0109fe111e87b367d1746c4ac60acb6fe6f0587b1b492e81a3d12c440c5e8cd4d311a54074a808288deb73c851470f9f124a21c64220121d3a0c84413123b0311ac634c61726c712500c1a171e894443d4383c3f90b3547)
(k 9 21 0x1b98643191185504b386814b2c1eb42305afc7e9b26c0cba9b5a60965b946f0d8d063a88d969d51c48360b0481d9c0e98d960e8100ca9be768e0e86c0e85905c4b7388160f3e9478482ce2b9ec82221f4441a830f371211b01d715b88836d402c1dc5ec03506fa02c746c841e02c023af61701c440e8c071d58c112699c7d634edc85c259469d0b31b899c5108a55ccd37d03473506d00cd87705fa83f0d22c64ec485e5fe81c00a3baee4c7063fc8470b08a04370068551a3b842c1e0e288bc1e0b0224b1b3ea3b1a0c712135064120ecac2f3e8ec82321d916361609471460f0ba710b39980d2f1887fa108e61acf2e3b8e61a034bc820b70882e9248ef3c0bb96f2b48e676221465baa540d3a17e838956083a74023b13a1d116fb1064ae7b2885e09149cc2f9d47672fc961c9946e3b193d83d04914e99c820f3504441629254d7a65a5493621863632111d52a3b534708cf63109638d))))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000004000000008004000040000000000000000000001, 0x140404405455d5548004000044000000000000000000) :=
(br 152
(k 6 12 0x13271bce08cac91d85cbe1ad4aab2fcbf558cb38b81725b59265b7f5f05622458c94bc938dfe17e80cbc8ec5cbe4f03)
(br 60
(k 8 15 0xe4a23b178a5760ec528220562f10b049546d9c3e9e8fe1ff829da2bb49546c0b1506c530e2282e8c1763f8363b22e44813c16b34854831af0c2a3586c2ab117673a83a2904b854615719903e0b6b029a406b70119c06086bb01f15b006990b89efc0a639581f9756b0043d86c7e3d671703ecfd27501e9f8ac2c360567c1ab790b65617d8fc2e4670a1cf61196d976613f43f1c89f659c2ac650e099f08edc042aa3dd2028fd7fad903fe09188fc27790fcb3844462e1ff547ae5a0fcd91f8ef2c2fb3fc487e47caacd691218a2570c8c46b48b3d84162fcb02409876ceb968d609409fcca270076476365ac623b2a96818514c85c2ec4291359)
(br 86
(k 8 17 0x1020225a4c7ef2e30014f6b4985c258fd3c31171862f56f2ea03ee29122a25d41601f2ffc5d3e91710891586499cc7e4f8440a3f6189754f2c8186144a78615d897829e6a03148f114822622e3f458e7261e8320b173992dade49c37e80c5fd649920377e80647ca4577aa138d4c42fd04437e89e06024b2878f459ac88160bc790c2feb06ef9d92d6738ea1fcaec4ed617e80b0c89f6d61f64818fd94dd1598c2e45b9d96432d81b8c29499cc9de4190ff6163d325ce6b11f105de23d08aec5b5da7f401c581d1fec0c4e27d8bfb1e39c9d1776d61aaecc4e92c85dc66b17ebbbf83fd0a6712c85ad42b389a445bc84ed73c61bc95c32b5176b03cba610b8e2f2621842ed6311ac2c1e825b9c46a170486a09c9552d)
(br 64
(k 9 18 0x52afc2f058a87e2b328bba41f5bb543f630565165170a843c74086cbd3cc90c8bc2fcb27d405b8cd4bf0590dc635894f0a20b3bfa93c3d0285e6b1b056fa63f551905c40b3b844ca348c47e32d1fa9a8b85e051885e05088c45c17014bd3c540c0f69c5c170ff4d42a0594446bf14856249c3f028d6d507d6ed5df010861251c1748c62e0d90c54110282e861b2f056e90b82e86608a9a85643104157131e0b25ea15854bf21b28a21eafd8d46c22f5d9a99e249e6427bd46ffa2cd4044e2902a562f13dd8311f9a80635a74c8b8068905c46295dd2896058287c1204c490c52b62d80e15dc2d8b81700ada14d452028a6244fe20b86c4ec10a50c171880c14270195b5bc8061e9a86a270d5ec1e03c3e6a27411e9f8520103c823d654301f22ba3efc351fa18d8033d8583c1f0c83cf4ac0fa94d631639a82ac8e2352197e363f0a20ff2317f3e3f0cbe281b70149e41188bc5123a506ff6734fa8084b04813861d0780a01c76b314e2033111ac9686b48856221f0c424d5155b02e3e2b48b281626c047e8b5ba50bc0228994120b1dcca2e6a99454d40c1b3d8e71fc09a80b35012d750288587cb23f23890b9e42967b1)
(k 8 15 0xb8fc0907fa1b47cb6c852d989118815d982155dc4a786a158fc541263236c8a7249c23b9c7d7e154dfa17ff943ded154b67e6b18a7f938e18c5d44fea25923b0bc62352ab26047565152c818710e8b67fb65ba8ec6c93835131ca4446ea2e6580c6217e95446b25a0f82c8e0251f2329547c17b21be651f0482dade2037022e27a9c2e27a3e5ace3a5cb350691bfd1f2f10b81968056b5b83fd1799011c6024b1f45c5a0b804bb0b9e9cc52b6168b6d20aa0fc81efb247d4a618822d31176b3241f855929135bb14d58d64378b9d7e310d6bf0b96de2577605d22c96b52896b68b290d40b0c87c46363d3f2779)))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000004000000008004000000000000000000000000001, 0x140404405455d5548004040044000000000000000000) :=
(br 106
(k 9 18 0x61580c320b04ce98c8d09fd2b0482c29bf2d4fe754c1a8588c54c11aa340b2ed1a1ff9d452ede21fafc06d621848c56c351480c5a15aaf043523113485a6083ec11e87fc042d9590c062656a312b1ff8163545e5623219eb48391163056190fc6832099b21df938793502c2b7388837e81bb93a4427131523bbcb642b17a3c26390b04938059c0885fac6de360ac3ff102562369319aae71ca044632658c4cb18afe747c10ce6fc249c23016b9503e5108c68e2132d0b4f22b0988e54350188c47c87f462359540b0887c1581189a88d7f2338d58c91119bc06d2182f616290bf2b35858a462b62595452410ca2846931f1a4c66f468b463351179275f122ceb14a87fe09956741dd9d1a06eb23416c66aaad7eeb2342a679d32d1a4508b1938910893b7e55c42fd3b016b60243f4ae7e34a8161f02453c67a9e57c178a8d8120b3b02a5bf5a31cecaa54f910f52a3b23c02391b082a71d1e93c6b191887cac1e8ffa15f520a749eb1349f89e41104d61f2b14af938691bf4c17a94a557c278047fb48b3844726fd9388c647321f87c12309f4c603e5ec7a4da042462b60d8144431854d25f9f8588a7d1f09d2b30d7e0462224e6afe164552d418ffa06d752a647623c7ad9274580430cf607d88a78c4a25a954b5060638ebce836871ea6d8a11844b50611ebb483cc333a9e598d41898167d02c54265f94a54121eaa8132b1ff9a4290c82ca56982cffa05ad4194f28824b52d09ce8121f6903255b20905f9e30147fb269450107c0ba33b6797)
(br 60
(k 8 14 0x279442c5ea7888a41104fbd0523789be05a0cbd2afe029481855511c8c941a88e4b6697503ff4f3f93cc89eb18d0fd3200a346965314a48caeab08c12aa32aac165e360782d80d05fc577d0b065bf2f005e200ca858d82429056723cca1538526668b24c72ce0f8189d22c1f8941eb2660fe59f86ec7fe0e4a9671380c55a43391625e1bb05aca2359455a45fa0bec5a8d1dc2a17db280b82460b25a510f0447fe691791a330bec031523293b)
(br 82
(k 9 19 0xab1e81416130788e3e31af41e532c9a454630a9641f6918cd2cf0fcac68c2b1fa2c27c222dbfc22f85f2b47a3e41fd1b0b484c650a8157b04a3e2ceb58964e7d7648b048ac63290281602da6092af0b0af91805c58ac73eadf22c163937da8c8ee30160f95af8515fc1d96713d0e1fe854314700a2fc82cb6c6152391b640b0e514a61523ac80a59218acbc23849a4b55f6cb3818be1d028aa310908805d5230cbea0488d8c631c824bb1788c0a03d4664b20971267670423ecafb557a82c3985825b2cabe1cd9446d26617d0669e151ac40b08b8ca9280905afb8407e0ac844b518955d6f57087f25960ec8b2b3329a48cb4eb1287fee301830ba84a54260f436c63e79a04520318c4d6222e21799455478991c68153f8cda4d5209fc2a02c5f917bfa37d5941546b8426251dc2a0f0bdfd1aca09a6433a39142a0f3f32cce031160351e38d12b1833bb1ff886031268b65059fafc4a12264540ac1e255108f5979ada42fc97eaa2f29710662b990ac7e3ff0ee660363468948c9c2fd)
(br 146
(k 9 19 0x720300c565e0eab89e9b459a85e7983a9e51030bc56725383fa27577d194124d81456e64c98f0465049360515b9b06541a86a460f2b0c6fc733f0c9380302b384f4fe4cc846090c8c49ca51c018063505e10166a020853da3cd4469e3ff7a9cc3f0c82d1c9d640b10a525f2a90ac10782e448c69a783cd4433297c7e0b0307911a7858fa7b078f732324e0ae354f1cbf83c031a4ac0a32ce820fcf68e8b11c9e0147fed309da6568b1cea858a91c90d1e9e02c0c4e32820ff5415ea8742c05a7a0ab9e2990c8980aaa5284c6542859780ac31f80a2f9fb0c3ac61a8a60b00b8528a798cbe0acaaa2ea673209fb023f132be161da70a4be0bb1c908f813d8586a8947270be340b27c72037b2eb4918ae032a90434c8c2cd43da3b5482192a95d9ca51a978751a023601e2daac16fe332b469a863348c66975511c80a028071c1b552d9a902018d2300a5125b0cae25b0ca36a7b351f41e15de52d2a1aa8c6af91a052f91a46c098a8d0ea557c0a9e710665e236913ca40c7b39b047360805445140918f6fe119e48f892a9496a2b9a46a961aa880d7cb14c846239e43312352d7b587022394986022f8e8d81e7b15c029eb18d2711)
(k 8 17 0x517a54020904412ae27c22af463796e6f412ba780cb0a5416bee202c0b715fb105f795b12a797717807240b910303e7316ce404a503fe9f5f0bd6e130beee131f04aa85b1c8be592a50b6aac952f5b04048ce22554634999bc045f9104c02008911104c645f2096104d2c2d809c866a2198060c8ccb02432132aafb892cc8ca0143e098132e081ff2d8b60f0b07fe3e110107f21305525638784404110dc8ca90607f95c1220b153e2888c88040f85f2c24b046257994e44d21201995f3532402a305f91104802164a4495f617cfd92528ef920fe9991cc81f6453c02161f0045f905889a803fddc8c331a80865359101712065efe2ab1c266503c22710988e440232954b6450781e7922e4832023b88b09aaac6445b01115f8d)))))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000500000000008004000000000000000000000000001, 0x140454405455d5548014000044000000000000000000) :=
(br 135
(k 8 19 0x102be79528c53432b94f26b269c8032f8ec9839272a231bd460d118c4f24e568c4be06bb338b168c5102be89687012f98846313f61a696806001b88e85838bc1ae1628a998e618a1d8a9a008542d8f709842c0d8a9796ae130a0a98151983b7c4099416370696a680e9f548ac0ac399808c2a70345546461e2f80c5a01b683c07644074e2a09ce4f25703e4c278f16a684890e9c1a2a4601e2f10c1cb5344746d22ac6e55011f81f2615af8277326c051e930061a4333159d3841fb481a568f499384b39ce80b7c065d8dd0aa8c8d1e016d4d49)
(k 9 20 0xb5a4a647098be863e8fa6920add3cf627e183ae127d7c464f9056e660288d2a27dbd52535f17a3ab7337ba76c8a8de429454a05558a8931d4f0be654987e1d774f2d4d17c260bf686bd1faa5869a7a1143a8f288d9cc138061784730e8370af64701821918bcf22d7ab6a6a48daa96301b530990c1f92fa48b89a152189a0a0a9183a155f1883baa52606390e4054d88e86070e0e27fc7e2186c553f40bb86e963993fe7725988f72bb14369ba3c34d03fd4d0260e3f0bc39157c3f7a85c960fd919691207f12a947a6b7c2e036d2fa55241d11ab41ca5526132f838fc9a2326c7e2dc37462f865ad20e25323076f831276088ce41190db4625fa7249984785ce6da9a5f4a8cd8c244935829804b5342a27ab9850c1681c042b361fc929a399951e8624c1c467f1ecd84886630aa887f151e87a1a0a8089b06a68042aa256046da9f43954b463070a9f8786d608fec12701e1d34244ad440ff42896010bb05e5beeb2fa55243b9a5b41e470998ccc7c09ca28f01e437f014f099cc2c1200cbe12660ffc8f0484c6ce64b0083d24c305825ca39c15273bbca48b4c3349ec13118ee1310c8a23d92724848a6130b6b0bfd471b4c29b4509c4cf42289c04be3d914a616fe2e0bc2c0b27198011f81395805cd1c7a162892cbe3e09012270a8197e4c078b466060487c660f93130703e6d058397c0b010ee4b05818acbe012d248bc3811c8c2693092f87c4b0107639d))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000400000000008004000000000000000000000000001, 0x141454405455d5548014000044000000000000000000) :=
(br 68
(br 186
(k 7 16 0x149540371264ca550c8286c0529f5d0e9107a1b068487add4884c642282834c6249c3b5f84c465f13f6653748a4e0a47e3b2349cc99e65b909693131b97c7f0e4cd9823995c9c81e2ef3c724b995c9328987266cc04645e818e40f0997e6572b30b1b41d869884c2f9440ab3231c90e03323e069ad720f41b1247b30f46d4e869dc36dd270907)
(br 202
(k 8 18 0x6c86b707edea05388a81679358c43c9589f29f195987ea50903366154383f47228573d4e4e03a1b2f190323a430b144c4931c86444aa8ac3c510b3b2d07e2d0a9ccac15390644c9344aa85e07fc2f47190a938b3190788623fc641628b98197b5a8d8a9180fc1019908f0e4504c6503a5722118e44c1e7601991f071c5320fd83f289618d7064625a0f66018af084e17ed064509069db325f87a8eb705e8e861d876909c09999d0544f388bc2621d665e7118818231599071da06c39db9)
(k 9 22 0x3b4212d0f8490fc8824705c48b5a48f238e5961c97fa292f88e4314c48b5a644ed1883dba06c8416692d5ccb82b853692613995c8725a2faecca135c8b61c05098b477099b42d40afe75c9c531dc9e1fed09c3e4322b7cfc27488a65a99310792226e230c0fb368841e52812643f22aaf85af5228141f90997ecc8f841091cf20d4fd9bedab909e46068bcec0a4be51a5259548f85be14954a22f9333c27ca7c2353b49d9c84e64048ffd3a10aa8e238b48273bda0241b3a21315688249214833a310d292412a8c47ff324e0bfb1ff84602d047ff32a20988d7206df1c6230ffdc34eb939970be1e6d08441239ce749ee1e311c420b34938f5399fe76e4045440864019d05b3c540aadc8c1f04b988629048564c96ee08e330e1505e96619d1307f0e6959a74051082d0e0aceb88ca3deaeb801871f14cd231a76d03c421483a2f2982c1e470bc5447b351309589324c3d4426aa0a8c4aa17a99da32471da3f850b0644ce4531cc2a723f4988e2f1fe4930d8a80da98573f84640a82a7376164e0281905c28dd02ab0bfe28828a24237a53542bcf2700aa2aa06c8432960ca9c8560866adea722ab32302ba383d36692b768e4260991c9e1c7c1521cfc1d954543e46084550e5203e142f907fcc326be1cc978213a941e03f3e244f0fc9a5b406641c8eca27b190325605218a88676b0c64260f054d6625e0782409b361068ed150bd0a2352b68762ff8bc9cf214c260f876b0b0be47231da1c2315978c6e40c53108641c848348a19b30e7192a8984219931ce81188c874e4be0a4dc42730721f96d0100c72130b872d07)))
(br 60
(k 9 16 0x1ea88a73c761509a9c159d038a343a6861dd27adc366f0fd02098feb5667911a88d21082c464151151da4816211dce8028707891045e229041a2f151fd5b467928c8c4984c1c15238337dc629118cada2085fa2f0c526527692419b427b20bcf282568d87fad830045f9d94d2ccf27f1d8c4461d8fe37d9e69d344dd94e926e40c6d79849e282c5e6d0ff8185e3713954627d34808da0327406b317e88cd20d838079141ecc34ec27db0cda016596e17e581f74451fa7c022b28d99ce012a802e72f059ba4506806cc0c3f11fe731f83f62f1d39c7e8a0d3dc322287e1d87711ccd7b397ae9a5a11492074a613e4b50910d6a1dc4c321b5c1b533490e34ca47e0f96d22ce9681855629915ad7911c40fb06452212569eb44e81c423b77024169a19d72dcb092999d1317)
(br 148
(k 9 19 0x132a2f0c85e04a18d8122fdd064090c8bd0c0a8e0b02c1d17c99ae2387464620b130a41fed0b967207e59662da4e0bc0cda27010b52a87fdce2913498057c01d0a06619c8fc241b210fc6424c1efcbe530721221b52447ee2aa0149214eba3c7e1b8fce424321f909881a45062da7709f084e191588413298348a2185867875d5c0782d0c62058c826e300db6cc8cec07368ac9f90689c17e80a5f89cf09102c8bc2e60455100c4d19c838620d2b8849c090e50201312b8bdb4e2061f8f33e711183fc072650604aada805512f0f42c1957118981e4303a12510c83a8e0488556d4034083c3a0111c860f00475b4bc391780a0e3b2f9fc10aa82c322f8971013834717c77d9ca3c7e1201f2a389210798c380e1f9ba6219270141a0fb0721c9cc42a20507409943c83bd55f3460931907e583a0c2a8bed44604aba7e781902945ba0f0e48ff0c8e83c3893075f0420d5d82d02723f11b68bf4097c6e12210c80185fe427b7107864a20d419883f228482c32ae237f0a2da32c07ce3dc27cc1a0e2313d74d01cee039397c5f0740748eee4d09551783a5426bb8dc5eda0603e5365f028b5768c79c3a320b1317c3713e695361a0c3d418ebb8da1d1ea287e2584e07712a4f452328e062a8f40a390bf07471eae40fb190589d6885052990c424d8143b2b26c74640ee597d0603b7ca2214316d6b1387e4bf0e1383fae53c8136b0fcd1a6809988fc2409ed3d83433c204c620e8c8841c0641d1f3dc20d9dd717)
(k 9 20 0xbf681178ecdacb00b0f8bd352a6d1db7a1d4cd27aa542a26a5476637a84dbd2408416de2aa35685c1ff9b44c2a84c54c617499d08c12c2ebef2234d4a9b5963bd707c218a9a4264704c5cac020e1198cd7378825fee7a8c290486fd05c12b44b795f4d3640a2908420bac462ad2639501fe398a5bc5e3780ae20fc9d9aa2a67b8c623b4e63f4f718a91b68ae6926bca48161324b9442550972a8505b3c2120a785507f84cda923ff0542b03e56816d1184f64ecc73a409850a0c82cc27e1f0966d150118427260f12228a21531a0802a28658d464356b080f070a86816933680a1910919789a76a1c2c4d03807ee91f5d8430839787e86239fdba31abe1a546413e830ed3190160e1f7a078da17b74ab230e2a0071db5b4c675d666237534410687854430685436d2422dd1c6e0d27c2caa95098301e152dc16416d071040651c162f078751ecce82188456816d6c9d9e52418c9a21392f02e12aa2f8848c0b88c9fe1511c2e1531438190588c560ef52f831550e2f0c4e63f11abe4070fe2a566d0102f07171decce8760fda24be7949b903))))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000040001000000008004000000000000000000000000001, 0x144545405455d5548004000044000000000000000000) :=
(br 184
(k 5 10 0x1785e42365f095196a925e43e5f038b82e150ee4f5aa09841e3d193b)
(br 82
(k 8 14 0x82c727e9241904aba66240fb2643abd0ea29af6269c2613d2206928253a24447544ce821412d2640fd05e3cae0929d745a370e0746cb527912561107a085fb1ce22132486d3d5c11104225e372315122a61d1aa8b0a5268f15a2efc4c81e458c4f45194109e8202905848a1b22cf40c9e814361ec3854255c13c0fd37f4ae361157e03854115c2e636119069783f4281f20e8f0177b39ae864ac53834829907391f67)
(k 9 20 0x1e9a865d62d084322d0889e3f2a03e44a1109a74ce33a24fa1116dd93f4111685b0a0494c5a378a0844a82114e8b4dc215045a1b0881832510d938b61b088097827e195c6e324c85e338bc020fd11a3c33874bd5d3cc51244ff2312456391248cbc8499091b34d6e9d1da51a72782b419d7326421492b8968214e9c8c6c11c8a5c022701924a444540564732361040ff1d0a8bd265d0a60fd5d82f28a3c3feaf47a4b07edf9150441b5308bd3cc1fa2f37c9ce2fab0ac159be44ef215a706d142d2ef68d6a6ae3217552c50cd3a64260e94cf6d63d2f8fb38990dd0a7703f46c3a5e27d16ee130757a3653769f55c19499270083df85a993ffa085a006ce3f798caf486820e80c7293f9925ce5e01d055c842e8f59c028f4a6374e991f8703a9d1d5230f4e2d110f4be36b9441499580524c5672a4ba62b39524b1b19c369c2fa49e52a0700cc83a5f3682b1b9d0ac7a92226a2e1741219231bed0e1e81f610ddbb14a60d2086e9519074325b2f16d1e0d0f09e360f048a84fd0d8f58a2f03d8a9507877500c4f0713836410baa9f317eeb49e2046d7b0eeb1200601b284c7c2211b4c23920175490df6ce01b1e8faadd4411503e1d1267a7cf0961333a48178746c7a13b94659c234e4f1763)))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000040000000000008004000000000000000000000000001, 0x144555405455d5548004010044000000000000000000) :=
(br 164
(br 106
(k 8 14 0x1f4051acfc8613fc3ebccb6ed53367a3fe5364199d3c0f9708d8361c8fb5a4b2d14c9f0627b3ae81bc2a3d363f2d01574511d69bd8f69f2e9f45a1b29869ae2d15a6c11805d5069e4ca9d06418d83d3e968340a7f0d8487e9b03e43752f6418b50c2c068748a0620a784c36804f41d0d02641388340c026d9d750040d208824b07e8826d1fa18db1e07063e0e8f45b9baacbe451e8d9533652aac0e2acace2363d11902bf3a2d11)
(k 9 22 0x960b2882270c8b1466998b09826504ae09a762a78a24b0883c12fe4a02c0b7b8e894129e95270ba5604426be2b4289c94140d84818ea079289c4303d0433110da78220610d6e16c508b680810a783c4dbd8fe827d22a884f0788d04739448a9e370a18a0f948a787ac8d39d44e46130ea9e02721611b4c4f3c8cc4f3c8cf240ea780858821e5e3e9ec241588cf61612c0636420a20adc095a884373e1a1181ca77d5ba6c9f0d05fe0eb0d7a569b4123d26395589d3a0302c04f605a6c846c445475259442a059199ce10ff402d710574995b87fad7074f08b181e0b1297c5f06d0213129b62c72122b4ce370584974560a17c240c2d80d2a1205015b404b40090b088bc0aff960881406be214f024425d00b08bf8bc422a5f314825f034f870be6fb0393c7f0822a5f4f35e580f84f52313d0e4e10814467928904210f0342412d3c2fe8dfaff96209140c4b0db84341c7f2881a06795f75294e25d17d33c20380a2a9b1fe80b0ddb83a1512c2a0a829ece633a410e9e7e2897f41c4f02dd57c93157f0be0d750853c0e0c0909ece5d08456510f4c803f6cebe1205b15320b0e0e5a1b40e9e0443c0f4f0dc22510304854279f46c5e05e1750baea28a78a20d03831ac0607adc065d45bc83fa11044160707f61cb40534278b4cc511685d2dad4c9380f2d0e974040601be6516b9746eea830bac5030f2160d2d0fd81f32079c21fb270165a169ec7a7e05a7e12018e8280bc5118d8123d0b4443e0b9b014d0a20623058948b01834461182e94032782c041cc54d63a3))
(br 188
(br 171
(k 8 16 0xc28b4382b2e273dd6607874328230ae854410d210248a0d0e81917e50252a22f2c5c032e0a1ec64120482dda059842e3d0f92fcc7419bd05c0e8b93b9466423601c9a97618cd041a199becc31e9b45e640d01e822a3b1740227134bed91047a6fb1fe83e76488cc026ffcf01ea2615e87c531d2e82a328a4a8ba192282eb4f214d34760c94c82bfcf22cb97c5ec40d104412997466e215211740741228821a0bf282807ec66421f0843ef63a0d049146c0c17058548a03c3f2622934e419268085c0b8caf4ba42114bf633186241d0c909fa0b140ac7aba320c2f6731bae92d7a82450507b192f806133fd832968209628890b1385c121d451b4f0ba32093094c5d359057c61298fc040fd93d3201e1082a661069745c3605b845d299045c365f3b2d)
(k 9 22 0x1d0a86c3b0d83bbd0d8aa78b42d096011b589863c85c6d440a9e0e9844ff184142ff19fe36f610e1fc80fb47f98544acc6a610776b35129ae8c8c285068b48f358087e29318c879520313c4e47d898cc1b5f06cbf172f8141b7ab321c27588b836be1855376b32fa8a98c90d9cc1a1693d7d342eba42076299f1080b8c90a2ca20b079eadcf71c96d6ec3150198b1084d05ec7441308f40a8a2d068051ba94053b18c2b86320752c410052d5609aac74210a8742786320fd058d82b108e8b41aa604c0265162822d0d9b8c85574bc050a8208f7dc745a050c8b6ba15210741e15229ec0a2d06a8da88a2d0901b1dcf06d4dcf3b4c84c1b9adca6fb678080e6644ba4e95f014038be44ed8c3be1030141202c883a0fd86db201970141b4c88220f280cb80a512097cef853c5f01d2f072fd395a41874362ef64040fd93c12e5a7066641e5c0e4060e820b4c99c381dc7ae9143a7711e051eae8968a1de5014f21d4f41800cda0fd07479d995763c85fd0fd84f95060197171f))
(br 104
(k 8 19 0x20eb88220eb998945ea0ab41f17a294107104462715708208aab4ae2306b841243511da81149dab44a7213a58d882154090da68f0f851258766fb15319048c4b0667321960ee175c4a640d828261c4102826b404c1952030487a8707a17fe19b46e66b45cb4d70822b322d04e5a2e2500783fe83120e17879d1060f82f0f88ccc4bd6873b992685cb31683f6710bae96e2d2ea3ce2570949a430b8b4e70fe1d68d8ba9963a3)
(br 182
(k 7 13 0x22444928410f2d05b121d2241f7460e0fcba0283388a64341af882bd1750746018ba01f0a8c0e023aaf9689e2534893e853512d17b12a316a0d740225e0b07a71d870f44a7d0ae0247605251f28ae85f1dc88c812a60f6611f5d07eb517bda984fd090da763032c3218b41e0f464741c4d9440a428e4a2f627ea0828a9bd89fa3d0d6301ea77acec026333a399)
(k 9 19 0x906884e206d2c427b9d10436220f8642ff0671d36530babd29b5d84090d3f01b7a36c61f8a60d5ebc81e46145053427e8441a2b9e5e90408de822e22a9ee105fb144121f835d106bac34d06b5c87460410706b185aa09753c2e87e78aa8c0491856b4cc159d00b1797eb58d349c03a0d5ebacbec6118bebc881795c47d7462094c795e81c3e23a7074a6299788cc336b16314c3d8eb893e3903d2c0ea6ded45040c9063a367f074392bfd7e81328d834ecbc541482107f58391d699cc8a65d0422b70a9975b45d299f81b5d20a0f0cb4174a62f03234a8ba0356c2422208343dd40f4aac54602575865375832514e13c558712144660c4a0080c741389e0ff8e88ff00a88ec1c93ca20f1d3f33055071207856b6641d0a8162103f55b32c50185ef5040441c13c1c7a3b0a99cc8e82a63029263714a2c0a01430541fa1700474c30a9082a050b858d9783326a181e8207b9901a09c494747c0c80d13da3d1f8f6991d03b0749fc35ea7cc80c1c2a7100c021d41f0792c020ead339902c4217d3ced3e8603c429ed701a7ef42b4e1ecf75ed3c4e7a0ab8192185cbc2702ff9f3d856645d85c64165a0f410f61f331d0a2ae1b0480b4c9449663411d255301589411681b144fa15a72b93e245a4fd0b8192781ba7010ac480f92d2f5d87)))))

private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000000000000008004000000000000000000000000001, 0x544444405455d5548004000044000000000000000000) :=
(br 156
(k 9 18 0xe853b13193e8709a7e184f7d57064b1532b94484f65899c651480cfb6a130bcfac30ff45af9d89254c0366edd54b3a7ab8ce634fdea096a7305d5a7373a4bcc082023a369e9b1cef3b503635754f6305e23fd2b6aa6f34d8829b299861727dab7d881adcbb5625110bed380115d386fb51093ec55c9d3193a397300c1aac6ace77e15517562f90d4e29fc7517b1102e6328bd8927b1086426562461321bd1b2c504140b9f5620dcc6f4a49e05c2649c31b11836172784167bd19df4ec039b0ec0d938bc76036705ece134957006a64f01d6a3639d8d62920ed058f3a0bd442eb17b0ac964939ab88a387b208e97a7b47a4ca4310c8bc827635002c11d88ab9364da5b983add210f26c9e9f0d5ec531d9ece624d456e43028a2032584da6c31b1d93d54933992c4f19571c4e613234709)
(br 60
(k 7 14 0xaf2402d6d3d460e01c560d7f4a8bf6abd916a2f1d6e816361746e2d2405a7a68820d5705fa764a89227a546c6e7f1dea8a66704774c4d933c7feae088840d28b3a6554cf0ff84fe4f1da680b28c76e327f2b383938aeb162a64461180e7c7313fe94990399c242d9f4464ff2b858014c934067700532173715b324d132f2b406460641617158f746cea7571b83)
(br 188
(k 9 17 0x2f47137a6c74d44f41ab8ec3d93c8a6a5758addf45717824620b0853e5715c9fe73085f4d42eab82c574c9a938372a9cc1231058f65735a3030d2641a22c2ff41b84e1c3a31c69c841d389f4b71094415ecc302af48ab7288253c17458248309feb5214d86945541bdfaac724b035b91d0b2f00706321b9cc388e915e6161903a19215aa9c3bb12f0853c12ae360bf68b0b0a2f6322f50e7b99fa8f7b07a6c2cd5042f58adc82319ecec190939926830ae710bbd9bb2632352b2fc3914af526258a4dc1a123e8c9066cbd28b0cf63bb0d06a955106a2bd5712cdc2b78a0427fde9f41caa4a929bf788dc1c03adcae7b372f191b11e1c9bf46d82735b85fb06e9d1b8b9b0743b279dca2391b2f0ac1d0ca7847e838aca2729f57093bf3d8acec4ff58a0858059441fb4f4d0b9249f2a9cc931c9d81905ab80482d5c6203a46f54472779e5d14416049466c0b414f0b9381624e145665572a9aa31039895cf2a0c1dc67602d0a0f2eab9edcc92067e12ca252170d81b3d8356e06174589f293992c2e6245aa848ee7d5b93c5e410b0547)
(br 168
(k 8 13 0x3d954ba18a9f354da59742e0d4ac0e8903589081a01bd8f7920f1d4069a1bdec1c513d8ffae630fa3a3d9a9980c8c0e915f4bc3d9aab81b62160c8c4188a75a63512591824c1398a5243a949cc735695e243e9ccc45e3ea55463b899d3181a380fe7d1cba35552b806768f6065e172b8d42c29a6c74ba2d5968f2d5366696179926c1aa6ee512e1030bce90811a9a1c3a2f2ba385e425d5111c492f0e8238bd4f0eae2329d3a23b9031922c27fad55a4655b11b)
(br 88
(k 9 20 0x12a0ee743fd8c5866dc9330b832a3d4ae20600ca21e04b693363920aa5e879b4f23f1ff8edc6749b121fad4273a81462138b821b753c8fd0bb894d6f0a8e0d3d8fa0d26c86360f9f0fc138ba1504861184cae8e187924d177d21c408770d520eaba781df10fe15ec8b2f1b1f47fb5481f25737e9cc2c054d8ac1d31b0d3e0b3b4829fb50753ef63626fb49d0095d1c1ee6220241d1f9b426094f3191c6c37c8ca1211012ca2b6d0751d4fa782422bf220602ff1b811f8c44da7cbf5a98dcd8e8e22408749f2b179f4e6c709cfc2c71709f4a6097b09370c8859ed3adf4f03f54e1a7a9ca69b238fa1b0088a083d4425ce8e2994f82cfb362f444067bdd2183484d479268b541108d9cc769503fcd512dba220527d0a5d0c8d8379e0b278563f64a54ba4f1da0c487b4292c0882d0b1e07e8dcc8260dbdc2c1e5108544cf80ce616517b0368f0bc34f356f)
(br 160
(k 9 15 0xfc570da78220b07ec5218df83a295526c160f63b90c4214ac3537f8a5c56215954820f10c82a3350821d618882e653c2b0d53c7fa0e64ac49b016819b0c9581e6e0c6b473024dfab181050709f8107a7ac4079a83ba91808e6c1c6a194f5c8085740a784e0758b7c5e9541c129f32761187608d02651d8d9e452e2ea2b48ffab15a0eb1318d807cb766d3c31b648caa2ac8c1b5507270130ab118c56b1392041ea21cf86369e7610426c4554820edf4f5885527adbd9900f943ac6f40886416032b5789cf33104160902cd44c8e94c120f09c021cc44163883b2606011b350a26a833607b24c6012d5321b0e8d67c2ef65ca6c4e298482df405be8114128a782372159a88b714d8ac09551b12c160b8658f82339905615a7b949c15ac49c2f32b93bbd9d)
(k 9 19 0x25a3c2f0742c1e06c160edf710682201d210746ce67b0b07711eedc015ed86168220adc420d90c1fbe5e9e2082cfa016821d21944133e4f844360993009e96222785b88ebe8878a4f869089641068786f1b20836d6f4510b846030e4463f910b09e17030505fb2fa794504410a2410d88c41333e85814229f3e05db9e64f83a160a02908a6365e458825e7104834211061c1271030bfbbd8fa62bd8427d005ecccc5378883a6290c8a16109bc6cbc1aaf4e20844e22096a3619b8de8a69b116221704da84247e96b360846e7c2e4f32172edb5798d804174615802160f3dc011581d32ea331b005c1111086c08d380827153c410852895822fe0f414f1bc0882c7e3a07ea3c8a511b404129e04da8de18c10fea70d8cc0c058b8849dc4999b1d0060109a7a9c1e820d7b9d35)))))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000008004000000000000000000000000001, 0x5455d5548000000000000000000000000000) :=
(br 74
(br 78
closed0_0
(br 62
(k 9 22 0x1a2029117223edfe8565d2951acfe748dfe0d9fd3c8ed2ea1d40412072ce0834ba91cce59011702e470c37eb20b9828517cc78076884cde231719d1d96441750e480e654a853f291cb2d69510a84ea1f0b2d647d87e14b62e1954229691bd64e2761887c1f378ca2973b4ba81c072e34659ab4452590ffc8914a2fb07f53c8e4092c7fe6591f21f3588cad118d412bb40ad85e232916c3fad2ea2eca28342d28fd163707f4020e27e48d295738a4e4947517e55a07feea17017288c26490de024a4d1fd91ebb408ce9d070b82f927501f21188f947a1502392bfc2490872de1f170bedde442fd64c6895e42c83c425230644e4a34ac58044a0862c9a396085f9789240532e8964fc0225d51940abb4a80a4959008947c39269240a8b128b2c13059c928b1294bc81c2499d8cb201129164d248044baa08492520902913163f12bc8ca0512924023e3fb2704e134f1d8294a96d8e27268ed9e440700c1a8c4a0ec460d0bc68174f518ec058b84d8e3b26f2b382f062500e882e835900fff2852c9176741894023fb023a50b93423339d9491ab995a197)
(br 64
(k 9 18 0x4ac5af8bec1148e45f65015434a66177295634ce5aa170262c5f20c8cf9c2fedb85ff068faab3d0fec7ba85a56e163445ff082430d2f358be47c42b61b96d561931edc12e38e5563709425c30f44a8a128ff6752ff84b16b616c97a45f2222882d1617088421a8444376128cc2d56b62df2d28d52cb45becd6f658652f8be41b82cbf62f68d688ccc335433e4517c98e0b28a05a42108e88d2b26a328bc3a59208c4476e1ad6d8e372a5023720b28f95ed150964097502c0ff558fc460fcbfeb6674a1e0231b940d816bc44b25d8045dd7a0d225fd60b582cb047e9fd35d398821adebd82e9012f50a6802a12c52a58a847f64f6683e2e0fec3e9d710bf532ce239717d4a2f8bf5ee54d0ba5c4af22da4cca854582fea2d364459e50b90b421180568f2b385cbe9d7928c6aa108928210cd8803f407468ccd1782c521fa6a785c35b35364542259707)
(br 66
(k 9 19 0xb2e94197c0fcb0516021702fc8e4220bd1230697d260d20568a6f2b3a75e4688b6116f1733532112f9181968b343e559116caa0c91d9a690fe8097d9c271a3352299098cd2949a4426b3a32fd96371fa4c37b58a73566d10299a25b8daa2e864d29a2687ff9404269e488a59a370080fd29aa8bb3cb84d3586c529e195886b788a432028b26e8b8c9c630ffce56083fe1e1497ccaee42f481ff0996897cb376e757cb287f52e1325002d60723199115c99c42092903e140109c5800885acf2aa0981d872501e4b25008c8244252cd1dc1f0ab203cfaa20d0dc04260884c03160c804089dc26218704929480e8c83ca45b0167690017d873c864a53ca4f3487529e452010a4792507da45657c0a61c6364f2817d9497c3fa51cba153c131ad0a722900ac9387e17cb8c6e864b27e0ff834b629108623f37391f50a391297404bb83c02d3a60f81d3184c24d442aa0db046a25a5231e41a37098225212b2826295508e2c110f8643519c6e137d0fb0a4446d504c94430484a3e1965390dc65459289cceba08c4b464588c65aa2f9d1330724b428fc0255c13485b348dcb247cb09f91705d9bcb22238d1c48e0049b72b2428dc0346199948c5b17352940253f2355985458ee8b0883fe60e99988c2fe8ddce0ff87f4944d08c2e67bb97a1)
closed0_1))))
(br 78
(br 86
closed0_2
(br 154
closed0_3
(br 98
closed0_4
(br 152
closed0_5
(br 150
closed0_6
(br 170
closed0_7
(br 162
closed0_8
(br 158
(k 9 15 0x1f058b60200702011b21d3e11e7d4447573f3503c090883fa08827ad54090141fe3509ad8a4d30325214333892a3c31d1c1e7e2a85f67733844ad446b0787c6212aa8332509406595f8d87255129fa8c080fc82c4a6603338b42b3b99c061640d8e2b0b04cce2d1931c3d4402d0a727371229d6ee0f09650e6112547b1c260317a1f032ac0828550d814242252761f86219058ea7fb0881a9e47dd40aa56b0306b6e1bfcea03a500c7fa5872d002bb004d4c6cf14bc84c0309a64f3227f590047f203f206130fb3e5d34408a5dc2b1c9c44c739d44cb48128aacfe3f8367f3906c8a77098c824037e06c0a40958c969624e8980a3d55a2cb8ee0489d2e455709c728e7ece1aaf27f3f114c502099fcf20fde52a7f77008413f4d1f204564307a2d4d13914a67e162a902313f95889a822168e83e9bf452560902c083d353f0445a62675b17)
closed0_9))))))))
(br 154
(br 86
closed0_10
(br 104
(k 9 19 0x29eb48b65b64e830dc425a0b85a278b0471c17e9488c1466b888c92338550ed9278d1ac1760b282e29235ae2cc132e3829e3609956cc76db049a151c47fb17bf37d960aa272894a4814dfc132c699609688d6620e8922f1904df89ad18b17671345d04b2c55d6590bb460c04862c73296cd31a9246af12cb8b33393895dedf1c26334b8b64636c9a449119a65fbc54288110499c424edf4888c27d96948178eb409f9ca4ca4b88c0a1b68848270496a889564cc468b4ec664d11a92249a65c9a120ec722f2a8dcd6238d2680a955265c5bde33129485a254682ba9ce38c52ee4e138923f9758958c168cc76491288d7a521ba9446570904a272902a8ac86c93bc4ec028a4364e6e0493f60514b5892471a2a5163a14a2c9a2305046aebf09164466307825444d3bbc44633210510d93a5dbe5e3192c1e8209032094bc891c6b284926f88921d8dc8412eea50f4c2315d91c12d6230d91d8b59f2c8397ef176d)
(br 150
(k 7 13 0x7b5695a4a0ec9a2359318289a4916894618741e495912c38168cace89489a42924463f9284911968464525970a21f894d5913492c6ca17314078cca621c33e959c426b442fb972d88c5d5bae05f62da77787e663e94c8a16bbc8a199159468b08bd4c64511f81475644fc96dde2e17414360c83c7ec12c81e029f9d99853de17630d3de922527)
(br 152
(k 8 18 0xfb2a3c652d91e28c5a48a814490a8b61f0a9b89ad66d02a1f0556cda935a02a11d86917eca6420f13562050a8a2421087a0815a88042e3f028c884a662009845fb2e83c1521371440845efcb68228988960a016b1c242aa074da0265146f40a3e31924492692228a48abc96213f41a3f630fcee02b586905e5670a26126948fd26b41ca3c0a9653596c8b23f6cd783e670ac728b0bc3e9b5aaf6589270b6cb1739a4c7224c5c72320f089a20502e156d508c8174d1392e920f15594852c26cb8220aa68b64e04404a51493a4d685e2c134d2391d03e41e590a90a98a6d11b85fa0746e0f1e95b459473051fef32462834caeaaf6914a6b41baf78ec4ea125)
closed0_11))))
(br 172
(br 162
closed0_12
(br 170
(br 90
(k 9 18 0x58220b1500f9311082c634d8f8683ead18ce23d05bf8e8e21f06ed81f09b6cde3105b7434321e8ecb88e0c5b60111058a86b1d82c7c221ac7c22aa150ecc4746ca6c7c0fdb09fa621a060f90d662e8542e2102e3f2e262a80431210f90c0d120a8582b316d88c641418c756e6f298a8a4c23992d56530a64b01174bf6450ad962e3e1548f15c0e580c84345b8e9141d1087d84551887c34140081fa171f36c840d0b8af94158f118d806ae9bc7ca9379083cf41d1e8d6db11828cd3800a583805014f01d4f60839082c2f188a9760b74b044e12cbfe0e971732d2e3f80c4fb07190ac3baec7c162e150bc3d211dc580a0f1e8a6031ae5cda3e021ac4eda154bbc40f95d8cecb3826230ab6d5206a37020ff36cba3d378aa1a3581b0289378361d150088adc315bb6c46320b974903c4b7a96e4b01148e9022903914342990d564b3292f021a034224b3980994747c14de6bd0300e5c54c236c3e06390d0b0dc1d2380cc52e088f8b3b63342088d40fb042ba43089146a0200d6e27c808e886178c446db5d9259632b2218671b191710c3a170b26c354facc44db0b0d2d)
(br 150
(k 8 14 0x6a1b03342131397a27038191f02160766616112f054367baf4dec29f169ba6f2e9651e06cf62a612e91908158398d845a1645974644484d847c141502a13a869c1cd48add04a66c7478ac075496674231c8952f9e1745d8107a11f17a0e0a93858615d0a8269259ceb74150f4e60649054ffe2f9f210d014fa188b4a6433082afa420a6fa450aacb74c2320a8785a87a9b742a2154869482d5d6e964fa530145aee1de5c0e7f378546409d5a0306a29f4260e2180c272e161c89cee131f17)
(br 160
(k 9 20 0xe637138e4272042f3a0e0e49c139be4fa52698e62c276fa4817291ba2cc34a620720e663e83c059f2585e74334909a848c298c566c233d5666724a9244e966c9d4922ed64a8c3661c984745b8a89d2c273d02e0e010512c2f90f5508b3d95f69d028ca2fb75030940a662b056664e490086d1746854873e948560105310e4466c8381727771b51a8a0f6b0cc46738736a0285c86360780a941c772181fea52737d24bc645e83c0184cc446560e0179c0f159b4042b07556f4072586998562700e34071382807033092c31185541be4c4060a66525ea7d361b3a2dcda668d0549c069230a341a4ab186c81a7c1a8dab3088a3d551b83d0888661ffa1cc6179cc1c6b08b7d2c4e5c89ff03ec1dbe270251b12c219fb7207da253c073a98a6a13171ed8a01826112cc4fb4d9583ba8065d30b149629b29c461258f4249d4db1434610533cf0665515814bfa2d41202056103f69e4b0bb38f82aa5028ac2183cac9f8b1c9a87c0f84a360e15270b)
(br 164
(k 9 18 0xab45bb4c207ad42b39aac4fd2964f3196a3883901fa8560342491d0d8a85b8ea59bcc63b4e63a63070e6966f279398a49150512cc5538a80f9318064b138069c142749bd007caa52c75c202a023a569f7d1547b2a8567c3347aae9417ee7cac4e168562d4b0a8159f22d3a841c3415088626f01c4c22152c8285a590abe87a05308ba2749178e8b24e8435a83d986cf62f9f0d211fc3d451ac7a1e358f418b99ac7a1e358dd15d40b40233732313e452d3384ce4e501f2650989414053d8b09446f709576613d2c84a0a1b550716a0a254a87a055a867821ceaa7f43087fb460e65a028b1eb3bf81361628d939022a30974279f01e0213046fec509b28dda616806ad2d1e0859c5a9f3913a461327c8ba631a7ce5543ab0556119989c0426921a0a3272d3687f0167098389224aa8e517c211826495547a2e745c24950cc9e2ae91b22d393782a4303c340a1703034131c84814941553de83a0ff5ae7271c849bc67150bc58c2590185c3d05e2cb37a0790c0f9f0da1070b0da664f10c3a0d12c1a8aea11674451ff7d3aeae1a70c61a590441a7d2c8e4c65d12d851684c10782b0da1670025b1286865369ac0c088081554b6e6229b4e4029666c1a561301fb50e584dca332598d9c1c2db3894033372938672710c5e4b01171f)
(br 146
(k 7 16 0xb88a130713e66e10b9bd2321a6d748a53154845e1a30cc64f25db88fd09d2d16c50981c838044e9609c1c0c26461d5420e395514a661316e668d012f1d3142f0bd8c741a6f530a62317a58a73e92221c80088cce5ff03f41c642f4bb14141a06886aa120c888d879818ce8516130b)
(br 186
(k 8 20 0xc4464b059424b0b88c240b2847d6c3202dd5120fa583a0b2ead83eeefa09d07c8fad895a60b531160a154ee5b333789427d91948882584554b6030d12c2422b28254ae6199bc3203290f07c120b17416028f844cc050183601a29982e744c3088cdc061744c6e39650a4ca5b45d284a17a16d0074a8680a0d2d93c968a7d1d54c7c612e8612d8fa294c3d0f0903b967f4a96e9f2dc1eb6dd3301a6f07baa568444a1194d6731c8cc0d5b55a282e3587ccaab45090c85ea61527a3e190f14aab3346918cb4ad296c0e01d6ccd5619b7c8c45b404089ca3d82132c8eb60b6918031c84f540887c320a0b27d8231bb68d83938529b48ccc1746ccc2e4e034903fc08b966d170161f3b015ca0666658ce841c5e80d42f3077167)
closed0_13))))))
(br 150
closed0_14
(br 166
closed0_15
(br 146
closed0_16
closed0_17)))))
(br 170
(br 158
closed0_18
(br 156
closed0_19
(br 188
closed0_20
(br 162
closed0_21
(br 148
closed0_22
(br 106
(k 9 18 0x110581c315ac18041106cd827f8846c220d9f0658c0706c9a5f0e13455c405f2e2b71941a29bc36e84540c82ddc2afa4509935640ceda0c6218fb9ba528a8741b6a05f232a57d0f4227dc31640a82b6c7a3237834467c6f0be7c3f2ce19f552161da9c1d36c573c07a1710740d31074b22a0682d0cb521a2cdd180a0b2a4347a559f4168a1dc8a551e835f50c1130864fa4302a6c1a83a31f10ce20e9c4deea59054de0b6a8deea9a26c183a4309804b70746514b2159d248320b07436fa9d099258d3c63064aa218d957520e0518bff3d7a3614aadf4d6279df641e74111b8ee843886474f60f9ea69363e8754e0c114910c62a100caa3846632481c136713d0146cd74eeaf226a54bf9622d7ab773a9524294de5ff83036583e9bc8a45898188e0c1c2c1556eab3d2ac6de4373cbac041541eac6f771b86e01408d818258d8f5e4064615af94a3068c04beeb2380d2444a704823b24e3b40d06090081dc522a0c010a9b71d0688a0c1e9c4e13c633d1105eb88a359ecb34e471148e113d9b1523103013b24ee33a1ed02312b04c8a1123aa88e7e05d2822d92298a8e022b96b6e9b4d0127a5ab0845c4791e80679c54daf89c7c0bf2e532bad1bc48e088de16a37f36869eb23b2c3da70448a591f01a135)
(br 104
(k 8 16 0x161a1f03f64b72275687b033e83e9ecde1a0e8581dc86f8903eeb60c1d9d0720c7b3e974cf20c0c6e2408ad443e720c340b7d03b91500cc695368244e4d06cba4b8182726b8accd40b31b7c4ae41b0062519839a80bec0c662507b99d18402827775cde058a8092eaf5e61f711bcf1bb8a07a0503378595a3773069e00c12048bc3e66ad4181217ca7c05024c10fdab4cf3d06149941619994521b518173c0d02c181dc936d7569a83883071a89d34b74493c9a2901caa4e049a6551dbace89a92458ac9b062a8e03b05c493a48968f1c8aa491abe84e4b0090be4960f739e3e24859980e492697c6a9d0359)
(br 160
(k 9 17 0x35249342902802e60e9f83f47369a98ca37139564f138050149355c9354296225720227172cf5bc0a841cb32783b72357d26b089651accd2b983139244d0e68f45d6b8ae4d542ba2582a4e4d0df372a1390a47a5b9ec242a139ec12361c584c43d9487223096b0056e152f32c453d81906a1119dc9459317d12cbd0ddf812f65d09d34142e8ae0c4ef75080af6395707411aa402311d0725e4f3e8a838d61f8ac0215079d2acca371d802312c8573c079d6300e5e314d0e2c61486dec1465508cc03328eddd5219a24b217c9b8e46583a4465a1631ff41b88c2f90cb4a2b1d818392e7496e4642b9989c9a0ffa9e7b5189c540fd8f40ab88d80e3d3314a0c8340a660e3b25b90d44f189397a9b0ffe023140401153537c7675891360f95a92c4e1a06016e5120d8acf8325b8e8ecc6056960a6a89619d0bfd268a88d2a3b00e4d15b9006026a0e929124d0386d080ff0547313fc1a152dc6d2c05613501a48885b9a95cfc3513a8d36570d04ff715995ef4458bc1c664d1a8a101c4e46573b1a9cc3ffd1e4d712b8645e0fc1c4e46362a1a95c343a936e486350a96e19218d828186a274b26a17c8488603967649a27d1692fa0ac20d834122502f75ab26dc815b91ecca69549a82684e42c13d5c1a06070241e0504a0fd38ae80c9666014940f1dc092c310306ce80200a1cae064b83016c6294ce0c199d31d2c419bfaa3071560e4e81df4044eb181f6ea30466c344363a6ce20a0ca6c7a0538a681dc93675024ca26ee4c2890681838896127351f)
(br 190
(k 9 20 0x1930815ec610d9be5528a184360a0481c0619575d114ba2a4f93443049644e3eb506486229341eb2152fb70a476256f16e0e8586c0b7d08cf8090583e5528a2682712849464505088388645597108ab2489d55aa9b30161b4308e2ab96ec519b48051c5dcb28630ae844de03e47a0b089a5528abe3d9644fa18461c81d5a54be16090e4460e29f5e8148a46bb0b07009985e097505ebcf15c56e3a058d97c0ddb80888a9a8b7598cceb3e0f87b0b07caa5140f818cd6b36058445585844cceae202c325e22da8e26f0781d2c86514fa151f46e440aba8081b18b20b1780a15064725eea0a83f5f0365811b337bab94d5347108a115f750481f615379ff6e4050a80cd25d0b24d2e98414032c9e9aae4558ccd473b28ed029703308770340af8584b4d1f804663b00f229ea5a3c4322b089a479eae9aae42411af9657232922298c330712c540f9c46c0c178052e3a07c15141d2c854012f0f8ddc84f85884022f3d8a8421f590487e23519bc3d3092406e4314447a612dcccb20e2c93d38221e9b4c60a090a82cb3ae1f8b24b449cc0b049f83b89a87d4bdc96e611aa2912de0251564270080a7d1182624630497d2e01b91b259d07a0a11058ba0b0186d84aa2e81e0b5910dba59152f02a0958967744518edc86376a174153a6f1ec1e4d59018f84d07a06723f002397b2bdd01607e9025ee2365d57cf00e360586c522dcbc04be06c1619070f4169a0a06108ba120f95c42091b11486fa05974ae097b024360b07e050b034d3583)
closed0_23)))))))))
(br 162
(br 98
(k 9 21 0x124d02e6f07d9342a5e312748c91122e22a14b3a117f011c534920a81a26eed02076580c2c1d1f1563d2b17a04b6433b2a0a8440a95aad069501248ba044acf49b7d0717038be8a839242e07a2ed33a466a00e02154b8ce942bf5fd76297702ac75104ca802370f8d52e2e1c45322760a2098514998bc92719d937d59c1541a1c1ddba660e00ce866431449517318662f01eb3d03e0b4d8388506631742e49198543303b8a0c3f2fa0360cd2630d227f8f4445dfcd40dfe0e3b14999340f9dc02151dc5c1d2a0e4841e1eaa49a011cab87e5c090a40f149bfc1c3e661f918417f8686c660b854372f3acf461e842820ae2a012107ca87c2e3b1aa02290841c3e676208ac405c28441e3b5110a0e56dc949282b1c85b6737cb8942e031b8382d83c1c6e810a908ee391f16c1a132a4b8e40735230178eb1f8dc44602e291133905c4466f973b10e672164a5412920dfe06cb4b96c9549010ed8e0f0fa1495045e2173b9712a3b970bb78d31ead8dc171f0a83d9c174900f8215254441e03631a25acc3e51048526f0deb1218d04b494c1601a56a20911a6eab1980b5d4a1e1b73a9b11858a8fe9ab204804cb519252a230b90e37110242217044123900ca926340c0785482162f468033924934259c2146e675a5900f8563a5546e51a4a0622f1194c6a046712b04cc41953b47)
(br 88
(k 9 20 0x8114d585c6e330a4bf1e3b23c352acbe3b2b0d2c8a846378c72414cb8ceacd31582ed2316b246052a0ccdf2e76ee398c42335b263f9c0523b310baa5dcb42aa60a834261922ee3975c9640c312d1dc5a030997e54df71998620ae49ad285e02006157b182028fbf34cb8be179105e820da55b0a57880c6efa6a0de6e736797204060080cd6544f4c9d9028549b6d1e661b823a501a3e5c810bc8ad83a0506a67018ea2cad1e40814bf8e1ac747ac7a90758e8f02a1976974081403171d9b6f2deee198051c2c1503afa3d09e49cd2a238023f25c092e810a8fc8e3309e182601a3e5d2a33008e9191e48ada046e3ba3cec02528ed827929310551aae0071a1764c782d3082c748e3bb4ca2623f25d6e9402d6121e80317c6b6c541d6a906a41e9c4823ac76dc7b4c2d1d8a99759819926662007ed8a642a2f1895a3e35b6de2afac71854ac0e9ad7e3c3d378dc5f24d4649a9045a3042e733521cc5ec3b2f0c58e9147a51c6153337c2a6a170354622399eb9535e902a66b602223b8136b04eac6e5b9701301b586ec102a06ae5c113b2b104b6130ec13975c91c0e9440b25231b2a4a844773b04c06c92fc780d0308d2b7932676497ccc9309ebe3307b1e93770f4448f0f7acf22f926a3e04209298bd222b2e81262086646206f216b188beb42fd0fce0887372daacd202b72c502930f44b20ae8b8f80b069782462411567974d)
(br 90
closed0_24
(br 96
closed0_25
(br 99
(k 9 18 0x11952c82c8e05998384595dd88e3382c6b772b04e2c1c1890cde0b07970c75e2202c8eee11c13b04a0b3b5584a034bc0e381f3b3b94e14084ce33cdae4cd8e8f0b03a5103c88883a7f244ecb6951162f0ae6d8e8f0b0423a9b1181031506a990999c543e51066228505a08152d8ec6e25071ce048434408d60b4aad83821071e83d3f4d815738d21ab85b2feb0c7c134783ebd1b90cc28e0d313b092ac18c6abc36416d9d894070c4b4de6e359cc6e408c4e66f479d8948405f2766212526c867214265b960e46844ef2e7f170540ed70ac7e251ea371f8c44a421f2644a3711070155153cc8946e819712f320709022094b80d211b8aab6644a526604812ee5b088126237d0a0854c17aeb3775916d563bc10b96815a04522599169980ebc4b5696cc201c635a5aaf8d011510ba14211f848163fc834542d37073523)
closed0_26)))))
(br 150
(br 98
(k 8 17 0x154cb12331942223072049212446d3924d0cc3d144aa1f7d16cab03d6711441115230720ce22e1c43f64a6a17a7b914e81feb0e44c69d41dc849750ff49a29b19a8a894078645238a4cd44aca15436111581d58dc079a80c019c8aeac3f088ac4aaa129b8430365230700e3b031747364c6149972caa398f46f431f42a361cc470a7e0e0b81c563d0850e531b1fcb92ecb4d06c760c9351c3d0a73cc6c24f9442c6e09fe3d1d8caa46302108c4362421858840348416abf10302c42109857e4d02e146e06496d0850b150860576fe429f47a233faec5da158a160f1e83998360d5d9fc37379541c9228a68f85cd4328dddc00c528eee3b1b98e231bb291464208bd441a6d1f25591727f118388e87379a43e4559b1)
(br 88
(k 8 19 0x368755a0d665f04406474f8ad1e17e81eb2107b281182a0406aa08fac1eca5f633575047637502eeb0224777031585ff581b28ee6ec175096851087ddd7ea70ac6ef2035f359a81618bb8520ff93ada35018ab8ccf2455458a5726f971e4b6591dc465b08b24266a9701b2c95f362534b9b4c6de64b04da016739d8102f18431b649bc5c6d6085cbd07ef8c44d4549c1648e324b9b84c0c4e352d0f31f81b05768159098144e02cc97c3193a5ecc9713b784e2a760ee2e0b976912d8dde5d4b26a9702e55845e47607fa5ec41d45cb2c179356f4d)
(br 86
(k 9 20 0x1d4765901c4398d62a23e409455e22aa0387607589bd8cb22bd32c6214395e597d2ec76a6ee40ad8b9873789b280d02dc5a401dc5d64d609d6461c158e2f22bc21e40ff75b4a0c5c144542cc2388bd78a275250549a75e088c08835c2711ea5985d40d1e98481379842c3e258301c973a630110fbab19e60b15af02a53793ae9c3ad3a6a0c5e64409841a1265623070b0fc8ac9a814cac5cdf321e53235c114c5e44b1145321d1a9320b15c11c46b378d5e20a644636f03fc6aff32e317264160166b322e475e054fa56c71284c4c81fe35068dfa0b0b995d2794d91590872b12ac839393e45a4d849f185d73c429d9d4c2b3b90321f3082a9347ec9dbf83606475af34b1b08573e46045161963418462b47b4a58775c9fc695883ba85504562f507b33b250aa8f1091b050e9320ee4fe0342321df6e4fe2b4e6a1aa2932a3e14c276356f89443854ac520a98c8c96569282a63129a83ac966eb273310e6106838439d85dfc1588c2c4a550683c1843c19d856d5071399922174d030b2d6d94787e85bb0150a02cc89fa1104e4187fc746a161d43fe2cc29b8398a6b82c6b06710cabc48b26b4c93509b49645c7509b046a05a881461874ac4889c06130ea3fcaf0e9ed9e785c0f7980c7e0d3c8f22e2ef4b4986570260f060561fd0ffa140642bcdfc7f0e17594d2d)
closed0_27)))
(br 98
closed0_28
(br 158
(br 90
closed0_29
closed0_30)
(br 166
(br 100
(k 9 19 0x228f45399238332984d3996228241b9e038301fa2f2147c1fd3f945126972b78616192c24471f350cd3a2d018711d618fda4650ea9a0c2d0bc8221534180c642f6ea3512289a8322b0751b762f3d07748cf80c64d24b410f0b5530eaf506ee43065528dccc390313df906c6215dcca3713b55ec641cc725a554a95c0c4e1227dc427093518c331f80dec2996881850e2193329bba88243e751c738bd94be028f43a17c36dd895c8c4b4475cc18486216d68c81980c32931b87a386c3901a08971b7a2602b3347190b43213271b85a121dce60947030dc330184c82bb178dc64134ada0433300e294c4e3927a380a3d1b258a24f27e42639144960f33414689e6a3f0e208061a0c94c8e6d228c653228c6311f014be322990c89472e0f81432266609c24420781a421908c190713faf096827daa4da0307c4c0c8c4130a0c9680c43c20e049158e0ca71690a3e168c98c4146ce88510a1a345ad218a95b518a34b45521595043c3d0243e3a014243e6219032828d13de89821bb2ec7e85348438a5a2f530b40f0c83e192b83ea6428f6f46266430628107994cc2fb9113a89220304e0c3d01a16744e07955069195094702fc8bd7695409c9989c2fb06ce6864285a720bec26030dd28497613056d8703fa03138d213a36f8144be3e266d07836f3b)
(br 156
(k 9 16 0xe40999442812701b7c36b8d024e93b217e83110ca6422bae464b6cced5894c8a1b485242621924626a2d1738c8e0103c32060640e4c011545e6d0300fb1e80c644cb419217a54f22748f4029124c025abe3989c511c828c48791d54b407a08510f0c96d3821770791c4ebb9b41e398a51e2fb893103c14cb8c8bd24168c80f2d2498899d8625f865dcbe472d49d5ce1a9c692bf68927e20852a67d1dd52da420613c8e3176f38319dbd04f3a3e26249a8bc381e13499240e426aa5aa700c133696938132d5f1cc369306c0c93099e8520a2b8927a189485a4993470b5a4ee1c2413079b5bee348a5c9203ae493665394c8a13175680f070b80e298b9288841cbc638603c1c2f365a4900df381f6f3b507248982991d6a0e4fdc87a0fbd90c4b5633a12504ae3683cbc19298244c2d23fc4dadca61b2d078902d3b9703a269da61f3c171880f074789c32228bb7824870185fa174963)
(br 164
closed0_31
closed0_32)))
(br 174
(br 160
(k 9 20 0x1f62d42432078243f7122cc275c4f95ccc0fa441a091199d9896645a07e1b4ff5814f2296a4bae26a8d1d83ec38367b18662d138128bc5a71208167b57cf02c4986052745a710295c4f123307d8743502824af9758352eb0cb40909faf761c4c18186d1981f65a4f5a0b5069e3d8e63f148495c3a1e110109ea20510d860f2d990709f1d0d48fd499967b184a968c8443e01265754a8189e253216a4420a74643e5d088382093f41cfa178dd1fe27894c924ecc71b0e15d867d2e87e5d0901c5d13c885fb097141986831301f22f288bac371098261cb43ed708c0204e06016b119682ac740292cb01ba8f9a81eaa474da6a2a4d6f42d54b3d0ed7c3110112d4e83ec7e1d8d170caa2051946e2f2b824040d8f4fa09751dc1802288e213088b804130e5a0640959e183938231b42e7e02e8f0c24226a005127535494d)
(br 152
(k 9 20 0xb2a829d00b1fb1674d43501e8211072719c0d3c050695c212740a226b4e00c1115ba9a9e40ebd80675414f3a6c57c124469c2f89c1a49114104411b15705b981459dfc1107c9a08065f08d41068ff4eb62ae5201f3d8469c9eea4a1243225754a8068f47dd42a110cd381f0889c0f4e9f1a0140f9830a844d40f058340ecec600f28a08a41c2a3dc2c3e031bfc4f220faf9259c7f93845d3d87453e16300e7415498d00f9039071f2d504871a03f486a2c28331874d5548a8c610c0f98d614197a7819671160888b2f22d92489f3c9f1a4688d1d29a085e0f09c441aae2a5f027e93dca0e279124b1d88b10071a13754199f120e309381e115889d8c94ec0c884a60d67418ff210cf42b4692444d4084bca6ce629ab5800e344e7a24b141a1521671aab83da720cf62f4c206325e984be16ce21b5cea833505e9130d388a7992296a8e4765f2481c5b229d4c20bf26820d290ce0e771b622e07b6290baa242e9b3517ccb03e1e0b2b1bfcec0b15ca66103176708209fa821f1e8847417ede57c0a8ec26822f0565c07b2ce7529c5e20a9cea3cb98a98c2e6a0097d9e63218742f069e1d83ca0908f46b0b17877b22f4c29e3b97673ad882a0b854f20553db49c2f970208f82d3e5cea1701494d03a2b83f7124a4184f06b160cd58c0eaf2270700843066a9a0ac934e8317a3)
(br 156
closed0_33
(br 88
(k 9 20 0x2b9cc7482a24084e2b67dc28512f9980d1b29c4823478d90c1a6a5706cbc841e1780cce572580fdb389f9464410686a815b90402362201832a247d80241078841a5e520bc4ef52d46ff4f09e9cbece21855aa790263f93cb840ff7507a3ae11faf8467ae4b68b71d1f8ba13e13ac047c1d1e889a827153c9dc152287f3be5fb1170ae8f853085c0fe80b4f3556802da36893991f9b4027935171f01fc8ea2cbfd60301e6a03c904c77030d42c5c1a99c2b8d8e9042c5544352646a1b152a45c458c01fd6a21741fd6966a3ac7c0c1563a3f00802da365485844d45e8c2142c4119d519c109a99d3d325e208bc442acfa3feb72804d44e2e0d44f32c60931ff58dba9b533470e3586c3d0886cd4530af86821b59d14642b9b44c6a861146c7a13418d574b4630bac64e17162e2279702e99970882e338283c67199f82e971980c3754eb0a85c66972f411743f92f8a6ce990fcbe811b04c63670cd2f325e01a4c2633117aa172702c42112b415712e2e431997dac44b652e06331f084d6272d3b0a93cd88b96241078842aba2c45c021927a583fb11045e2a54a040476a2078443952f5a7167438b8822a0212eb6a78a919b2f24e07e2b8dfe1f967191190c6c9b59cea025a08bd42e0fe8540a85845eada21144529dcdaea6b138bbc8225a07e2d42b9cea5b6d7901354d)
closed0_34))))
closed0_35)))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2.result

end

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
