import OMAReductions.R_extremal_square_free_four_letters_R1

/-!
# One scale suffices for the density step of extremal-square-free-four-letters

Reduction extremal-square-free-four-letters.R1.H1.R2 of step extremal-square-free-four-letters.R1.H1
Credit: @mklcnr

Write an insertion which completes a square, with the new letter in the first half, as
`A | B A c B`, and put `d = |A| + |B|`. Take two such events whose gaps are less than `W` apart,
with shifts `d ≤ e`. Then one of the two left arms and one of the two right arms is shorter than
`e - d + W`: otherwise the two shifts agree on a stretch of length `e - d`, which is a square
(`pair`). So three events with shifts in `[D, T)`, `2 (T - D + W) ≤ D + 3`, cannot exist (`triple`).
Three such classes and the two signs show that among `2m` consecutive gaps at most twelve pairs
(gap, letter) are completed by a half-length in `(8m, 16m]` (`kill`).

If each window of `m` gaps keeps `c + 12` pairs up to half-length `8m`, each window of `2m` gaps
thus keeps `2c + 12` pairs up to `16m`. Starting with 13 pairs, the number of surviving pairs has a
positive density at all scales (`scales`), and this gives the target. All half-lengths in the
hypotheses on windows are at most 32768:
* `H1`: a density at half-lengths at most 32 (1024 of 16384 pairs in a window of 4096 gaps);
* `H2`: a bound for the pairs first completed by a half-length in `(32, 32768]` in such a window;
* `H3`: words with less than 4096 letters. This follows from the prefix test of @qtyan0721 in
  reductions/extremal-square-free-four-letters.R1.H1.R1.lean, proved by @mjkang-estrella.

None of the three hypotheses is proved here. The splitting of the insertions by half-length is
due to L. Hong and S. Zhang (arXiv 2107.13123) and E. K. Hng and S. Rathke (arXiv 2608.10591).
The statement and the first reduction, whose lemmas `sq_iff` and `ins_get` are used, are by
@nlhoahiep.
-/

namespace OMA.R_extremal_square_free_four_letters_R1_H1_R2

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)

open Classical in
/-- Short scale: among 4096 consecutive gaps, at least 1024 pairs complete no square of
half-length at most 32. -/
def H1 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ, a + 4096 ≤ w.length + 1 →
    1024 ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + 4096 ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card

open Classical in
/-- Longer scales, up to a fixed bound: at most 1011 further pairs are lost. -/
def H2 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ, a + 4096 ≤ w.length + 1 →
    ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + 4096 ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) ∧
        ∃ i l : ℕ, 32 < l ∧ l ≤ 32768 ∧ i + 2 * l ≤ w.length + 1 ∧ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))).card ≤ 1011

/-- Short words. -/
def H3 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → 100 ≤ w.length → w.length < 4096 →
    ∃ b : ℕ, ∃ c : Fin 4, b ≤ w.length ∧ SquareFree (w.take b ++ c :: w.drop b)

/-- Two events of the same shift. -/
lemma same {f : ℤ → Option (Fin 4)} {lo hi g h d a b : ℤ} (hf : (∀ x l : ℤ, 1 ≤ l → lo ≤ x → x + 2 * l ≤ hi →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l)))
    (E : (0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ lo ≤ g - a ∧ g - a + 2 * d + 1 ≤ hi ∧
      (∀ p, g - a ≤ p → p < g → f p = f (p + d)) ∧
      (∀ p, g ≤ p → p < g - a + d → f p = f (p + d + 1)))) (F : (0 ≤ b ∧ b ≤ d ∧ 1 ≤ d ∧ lo ≤ h - b ∧ h - b + 2 * d + 1 ≤ hi ∧
      (∀ p, h - b ≤ p → p < h → f p = f (p + d)) ∧
      (∀ p, h ≤ p → p < h - b + d → f p = f (p + d + 1)))) (hgh : g < h) :
    d - a < h - g ∧ b < h - g := by
  obtain ⟨a0, ad, d1, l1, u1, A, B⟩ := E
  obtain ⟨b0, bd, -, l2, u2, A', B'⟩ := F
  have hB : a < d := by
    by_contra hc
    refine hf (g - a) d d1 l1 (by omega) fun p h1 h2 => A p h1 (by omega)
  have adj : ∀ p, g ≤ p → p < g - a + d → h - b ≤ p → p < h → False := by
    intro p h1 h2 h3 h4
    refine hf (p + d) 1 le_rfl (by omega) (by omega) fun q h5 h6 => ?_
    obtain rfl : q = p + d := by omega
    rw [← A' p h3 h4, B p h1 h2]
  constructor
  · by_contra hc
    rcases eq_or_lt_of_le b0 with h0 | h0
    · refine hf g (d + 1) (by omega) (by omega) (by omega) fun p h1 h2 => ?_
      rw [← add_assoc]
      rcases lt_or_ge p (g - a + d) with h3 | h3
      · exact B p h1 h3
      · exact B' p (by omega) (by omega)
    · exact adj (h - 1) (by omega) (by omega) (by omega) (by omega)
  · by_contra hc
    exact adj g le_rfl (by omega) (by omega) hgh

/-- Two events at nearby gaps: one of the left arms and one of the right arms is short. -/
lemma pair {f : ℤ → Option (Fin 4)} {lo hi g h d e a b W : ℤ} (hf : (∀ x l : ℤ, 1 ≤ l → lo ≤ x → x + 2 * l ≤ hi →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l)))
    (E : (0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ lo ≤ g - a ∧ g - a + 2 * d + 1 ≤ hi ∧
      (∀ p, g - a ≤ p → p < g → f p = f (p + d)) ∧
      (∀ p, g ≤ p → p < g - a + d → f p = f (p + d + 1)))) (F : (0 ≤ b ∧ b ≤ e ∧ 1 ≤ e ∧ lo ≤ h - b ∧ h - b + 2 * e + 1 ≤ hi ∧
      (∀ p, h - b ≤ p → p < h → f p = f (p + e)) ∧
      (∀ p, h ≤ p → p < h - b + e → f p = f (p + e + 1)))) (hde : d ≤ e) (h1 : g - h < W)
    (h2 : h - g < W) (hne : g ≠ h ∨ d ≠ e) :
    (a < e - d + W ∨ b < e - d + W) ∧ (d - a < e - d + W ∨ e - b < e - d + W) := by
  rcases eq_or_lt_of_le hde with rfl | hlt
  · rcases lt_or_gt_of_ne (show g ≠ h by tauto) with h3 | h3
    · have := same hf E F h3
      omega
    · have := same hf F E h3
      omega
  obtain ⟨a0, ad, d1, l1, u1, A, B⟩ := E
  obtain ⟨b0, bd, -, l2, u2, A', B'⟩ := F
  constructor
  · by_contra hc
    push Not at hc
    refine hf (min g h - (e - d) + d) (e - d) (by omega) (by omega) (by omega) fun p h3 h4 => ?_
    have e1 := A (p - d) (by omega) (by omega)
    have e2 := A' (p - d) (by omega) (by omega)
    rw [show p - d + d = p by omega] at e1
    rw [show p - d + e = p + (e - d) by omega] at e2
    rw [← e1, e2]
  · by_contra hc
    push Not at hc
    refine hf (max g h + d + 1) (e - d) (by omega) (by omega) (by omega) fun p h3 h4 => ?_
    have e1 := B (p - d - 1) (by omega) (by omega)
    have e2 := B' (p - d - 1) (by omega) (by omega)
    rw [show p - d - 1 + d + 1 = p by omega] at e1
    rw [show p - d - 1 + e + 1 = p + (e - d) by omega] at e2
    rw [← e1, e2]

/-- Three events at nearby gaps cannot have comparable shifts. -/
lemma triple {f : ℤ → Option (Fin 4)} {lo hi g₁ g₂ g₃ d₁ d₂ d₃ a₁ a₂ a₃ W D T : ℤ}
    (hf : (∀ x l : ℤ, 1 ≤ l → lo ≤ x → x + 2 * l ≤ hi →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l)))
    (E₁ : (0 ≤ a₁ ∧ a₁ ≤ d₁ ∧ 1 ≤ d₁ ∧ lo ≤ g₁ - a₁ ∧ g₁ - a₁ + 2 * d₁ + 1 ≤ hi ∧
      (∀ p, g₁ - a₁ ≤ p → p < g₁ → f p = f (p + d₁)) ∧
      (∀ p, g₁ ≤ p → p < g₁ - a₁ + d₁ → f p = f (p + d₁ + 1)))) (E₂ : (0 ≤ a₂ ∧ a₂ ≤ d₂ ∧ 1 ≤ d₂ ∧ lo ≤ g₂ - a₂ ∧ g₂ - a₂ + 2 * d₂ + 1 ≤ hi ∧
      (∀ p, g₂ - a₂ ≤ p → p < g₂ → f p = f (p + d₂)) ∧
      (∀ p, g₂ ≤ p → p < g₂ - a₂ + d₂ → f p = f (p + d₂ + 1)))) (E₃ : (0 ≤ a₃ ∧ a₃ ≤ d₃ ∧ 1 ≤ d₃ ∧ lo ≤ g₃ - a₃ ∧ g₃ - a₃ + 2 * d₃ + 1 ≤ hi ∧
      (∀ p, g₃ - a₃ ≤ p → p < g₃ → f p = f (p + d₃)) ∧
      (∀ p, g₃ ≤ p → p < g₃ - a₃ + d₃ → f p = f (p + d₃ + 1))))
    (w1 : g₁ - g₂ < W) (w2 : g₂ - g₁ < W) (w3 : g₁ - g₃ < W) (w4 : g₃ - g₁ < W)
    (w5 : g₂ - g₃ < W) (w6 : g₃ - g₂ < W)
    (n1 : g₁ ≠ g₂ ∨ d₁ ≠ d₂) (n2 : g₁ ≠ g₃ ∨ d₁ ≠ d₃) (n3 : g₂ ≠ g₃ ∨ d₂ ≠ d₃)
    (r1 : D ≤ d₁) (r2 : D ≤ d₂) (r3 : D ≤ d₃) (s1 : d₁ < T) (s2 : d₂ < T) (s3 : d₃ < T)
    (hT : 2 * (T - D + W) ≤ D + 3) : False := by
  have key : ∀ g h d e a b : ℤ, (0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ lo ≤ g - a ∧ g - a + 2 * d + 1 ≤ hi ∧
      (∀ p, g - a ≤ p → p < g → f p = f (p + d)) ∧
      (∀ p, g ≤ p → p < g - a + d → f p = f (p + d + 1))) → (0 ≤ b ∧ b ≤ e ∧ 1 ≤ e ∧ lo ≤ h - b ∧ h - b + 2 * e + 1 ≤ hi ∧
      (∀ p, h - b ≤ p → p < h → f p = f (p + e)) ∧
      (∀ p, h ≤ p → p < h - b + e → f p = f (p + e + 1))) → g - h < W → h - g < W →
      (g ≠ h ∨ d ≠ e) → D ≤ d → D ≤ e → d < T → e < T →
      (a < T - D - 1 + W ∨ b < T - D - 1 + W) ∧ (d - a < T - D - 1 + W ∨ e - b < T - D - 1 + W) := by
    intro g h' d e a b E F h1 h2 h3 h4 h5 h6 h7
    rcases le_total d e with h | h
    · have := pair (g := g) (h := h') (d := d) (e := e) (a := a) (b := b) hf E F h h1 h2 h3
      omega
    · have := pair (g := h') (h := g) (d := e) (e := d) (a := b) (b := a) hf F E h h2 h1 (h3.imp Ne.symm Ne.symm)
      omega
  have k1 := key g₁ g₂ d₁ d₂ a₁ a₂ E₁ E₂ w1 w2 n1 r1 r2 s1 s2
  have k2 := key g₁ g₃ d₁ d₃ a₁ a₃ E₁ E₃ w3 w4 n2 r1 r3 s1 s3
  have k3 := key g₂ g₃ d₂ d₃ a₂ a₃ E₂ E₃ w5 w6 n3 r2 r3 s2 s3
  have t1 : ¬ (a₁ < T - D - 1 + W ∧ d₁ - a₁ < T - D - 1 + W) := by omega
  have t2 : ¬ (a₂ < T - D - 1 + W ∧ d₂ - a₂ < T - D - 1 + W) := by omega
  have t3 : ¬ (a₃ < T - D - 1 + W ∧ d₃ - a₃ < T - D - 1 + W) := by omega
  clear key E₁ E₂ E₃
  generalize T - D - 1 + W = s at *
  rcases k1 with ⟨k1 | k1, k1' | k1'⟩ <;> rcases k2 with ⟨k2 | k2, k2' | k2'⟩ <;>
    rcases k3 with ⟨k3 | k3, k3' | k3'⟩ <;>
    first | exact t1 ⟨‹_›, ‹_›⟩ | exact t2 ⟨‹_›, ‹_›⟩ | exact t3 ⟨‹_›, ‹_›⟩

/-- The mirror image of a word without squares. -/
lemma mirror {f : ℤ → Option (Fin 4)} {lo hi : ℤ} (hf : (∀ x l : ℤ, 1 ≤ l → lo ≤ x → x + 2 * l ≤ hi →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l))) :
    (∀ x l : ℤ, 1 ≤ l → (-hi) ≤ x → x + 2 * l ≤ (-lo) →
      ¬ ∀ p, x ≤ p → p < x + l → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + l)) := by
  intro x l hl h1 h2 e
  refine hf (-x - 2 * l) l hl (by omega) (by omega) fun p h3 h4 => ?_
  have := e (-1 - p - l) (by omega) (by omega)
  simp only [show -1 - (-1 - p - l) = p + l by omega,
    show -1 - (-1 - p - l + l) = p by omega] at this
  exact this.symm

/-- An insertion which completes a square of half-length `l ≥ 2` is an event of `f`
or of its mirror image, and the event determines the letter. -/
lemma extract {f : ℤ → Option (Fin 4)} {n b i l : ℤ} {c : Fin 4} (hf : (∀ x l : ℤ, 1 ≤ l → 0 ≤ x → x + 2 * l ≤ n →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l))) (hb : 0 ≤ b)
    (hbn : b ≤ n) (hl : 2 ≤ l) (hi : 0 ≤ i) (hil : i + 2 * l ≤ n + 1)
    (e : ∀ p, i ≤ p → p < i + l →
      (if p < b then f p else if p = b then some c else f (p - 1)) =
      (if p + l < b then f (p + l) else if p + l = b then some c else f (p + l - 1))) :
    (∃ a, (0 ≤ a ∧ a ≤ (l - 1) ∧ 1 ≤ (l - 1) ∧ 0 ≤ b - a ∧ b - a + 2 * (l - 1) + 1 ≤ n ∧
      (∀ p, b - a ≤ p → p < b → f p = f (p + (l - 1))) ∧
      (∀ p, b ≤ p → p < b - a + (l - 1) → f p = f (p + (l - 1) + 1))) ∧ some c = f (b + (l - 1))) ∨
    (∃ a, (0 ≤ a ∧ a ≤ (l - 1) ∧ 1 ≤ (l - 1) ∧ (-n) ≤ (-b) - a ∧ (-b) - a + 2 * (l - 1) + 1 ≤ (-0) ∧
      (∀ p, (-b) - a ≤ p → p < (-b) → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + (l - 1))) ∧
      (∀ p, (-b) ≤ p → p < (-b) - a + (l - 1) → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + (l - 1) + 1))) ∧
      some c = f (-1 - (-b + (l - 1)))) := by
  have h1 : i ≤ b := by
    by_contra hc
    refine hf (i - 1) l (by omega) (by omega) (by omega) fun p h3 h4 => ?_
    have := e (p + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show p + 1 - 1 = p by omega, show p + 1 + l - 1 = p + l by omega] at this
  have h2 : b < i + 2 * l := by
    by_contra hc
    refine hf i l (by omega) (by omega) (by omega) fun p h3 h4 => ?_
    have := e p (by omega) (by omega)
    rwa [if_pos (by omega), if_pos (by omega)] at this
  rcases lt_or_ge b (i + l) with h | h
  · left
    refine ⟨b - i, ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
    · intro p h3 h4
      have := e p (by omega) (by omega)
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at this
      rwa [show p + (l - 1) = p + l - 1 by omega]
    · intro p h3 h4
      have := e (p + 1) (by omega) (by omega)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
      rw [show p + 1 - 1 = p by omega] at this
      rwa [show p + (l - 1) + 1 = p + 1 + l - 1 by omega]
    · have := e b (by omega) (by omega)
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this
      rwa [show b + (l - 1) = b + l - 1 by omega]
  · right
    refine ⟨i + 2 * l - 1 - b, ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
    · intro p h3 h4
      have := e (-1 - p + 1 - l) (by omega) (by omega)
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at this
      rw [show -1 - p + 1 - l + l - 1 = -1 - p by omega] at this
      show f (-1 - p) = f (-1 - (p + (l - 1)))
      rw [show -1 - (p + (l - 1)) = -1 - p + 1 - l by omega, this]
    · intro p h3 h4
      have := e (-1 - p - l) (by omega) (by omega)
      rw [if_pos (by omega), if_pos (by omega)] at this
      rw [show -1 - p - l + l = -1 - p by omega] at this
      show f (-1 - p) = f (-1 - (p + (l - 1) + 1))
      rw [show -1 - (p + (l - 1) + 1) = -1 - p - l by omega, this]
    · have := e (b - l) (by omega) (by omega)
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
      rw [show -1 - (-b + (l - 1)) = b - l by omega, this]

/-- At most two insertions per class of shifts. -/
lemma two {f : ℤ → Option (Fin 4)} {lo hi W D T : ℤ} (hf : (∀ x l : ℤ, 1 ≤ l → lo ≤ x → x + 2 * l ≤ hi →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l))) (φ : ℕ → ℤ)
    (hφ : Function.Injective φ) (S : Finset (ℕ × Fin 4))
    (hw : ∀ q ∈ S, ∀ r ∈ S, φ q.1 - φ r.1 < W) (hT : 2 * (T - D + W) ≤ D + 3)
    (h : ∀ q ∈ S, ∃ d a, D ≤ d ∧ d < T ∧ (0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ lo ≤ (φ q.1) - a ∧ (φ q.1) - a + 2 * d + 1 ≤ hi ∧
      (∀ p, (φ q.1) - a ≤ p → p < (φ q.1) → f p = f (p + d)) ∧
      (∀ p, (φ q.1) ≤ p → p < (φ q.1) - a + d → f p = f (p + d + 1))) ∧ some q.2 = f (φ q.1 + d)) :
    S.card ≤ 2 := by
  by_contra hc
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := Finset.two_lt_card_iff.1 (not_le.1 hc)
  obtain ⟨d₁, a₁, r1, s1, E₁, c₁⟩ := h p hp
  obtain ⟨d₂, a₂, r2, s2, E₂, c₂⟩ := h q hq
  obtain ⟨d₃, a₃, r3, s3, E₃, c₃⟩ := h r hr
  have ne : ∀ {x y : ℕ × Fin 4} {d e : ℤ}, x ≠ y → some x.2 = f (φ x.1 + d) →
      some y.2 = f (φ y.1 + e) → φ x.1 ≠ φ y.1 ∨ d ≠ e := by
    intro x y d e hxy h1 h2
    by_contra hh
    push Not at hh
    apply hxy
    refine Prod.ext (hφ hh.1) ?_
    rw [hh.1, hh.2, ← h2] at h1
    exact Option.some_injective _ h1
  exact triple hf E₁ E₂ E₃ (hw _ hp _ hq) (hw _ hq _ hp) (hw _ hp _ hr) (hw _ hr _ hp)
    (hw _ hq _ hr) (hw _ hr _ hq) (ne pq c₁ c₂) (ne pr c₁ c₃) (ne qr c₂ c₃) r1 r2 r3 s1 s2 s3 hT
/-- The word as a function on the integers. -/
lemma lift_word (w : List (Fin 4)) (hw : SquareFree w) :
    ∃ f : ℤ → Option (Fin 4), (∀ j : ℕ, f j = w[j]?) ∧ (∀ x l : ℤ, 1 ≤ l → 0 ≤ x → x + 2 * l ≤ (w.length : ℤ) →
      ¬ ∀ p, x ≤ p → p < x + l → f p = f (p + l)) := by
  refine ⟨fun p => w[p.toNat]?, fun j => by simp, ?_⟩
  intro x l hl hx hi e
  lift x to ℕ using hx
  lift l to ℕ using (by omega)
  apply hw x (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
  apply (sq_iff _ _ _).2
  intro t ht
  have := e (x + t) (by omega) (by omega)
  simp only [show ((x : ℤ) + t).toNat = x + t by omega,
    show ((x : ℤ) + t + l).toNat = x + l + t by omega] at this
  exact this

/-- At most twelve pairs in `2m` gaps are hit by half-lengths in `(8m, 16m]`. -/
lemma kill (w : List (Fin 4)) (hw : SquareFree w) (a m : ℕ) (hm : 1 ≤ m)
    (ham : a + 2 * m ≤ w.length + 1) (S : Finset (ℕ × Fin 4))
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 2 * m ∧ ∃ i l : ℕ, 8 * m < l ∧ l ≤ 16 * m ∧
      i + 2 * l ≤ w.length + 1 ∧ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) : S.card ≤ 12 := by
  classical
  obtain ⟨f, hfw, hf⟩ := lift_word w hw
  have hf' := mirror hf
  have A : ∀ D T : ℤ, 2 * (T - D + 2 * m) ≤ D + 3 → ∃ X : Finset (ℕ × Fin 4), X.card ≤ 2 ∧
      ∀ q ∈ S, (∃ d a, D ≤ d ∧ d < T ∧ ((0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ 0 ≤ (q.1 : ℤ) - a ∧ (q.1 : ℤ) - a + 2 * d + 1 ≤ (w.length : ℤ) ∧
      (∀ p, (q.1 : ℤ) - a ≤ p → p < (q.1 : ℤ) → f p = f (p + d)) ∧
      (∀ p, (q.1 : ℤ) ≤ p → p < (q.1 : ℤ) - a + d → f p = f (p + d + 1)))) ∧
        some q.2 = f ((q.1 : ℤ) + d)) → q ∈ X := by
    intro D T hT
    refine ⟨S.filter _, two hf (fun j => (j : ℤ)) Nat.cast_injective _ ?_ hT
      fun q hq => (Finset.mem_filter.1 hq).2, fun q hq h => Finset.mem_filter.2 ⟨hq, h⟩⟩
    intro q hq r hr
    have h1 := hS q (Finset.mem_filter.1 hq).1
    have h2 := hS r (Finset.mem_filter.1 hr).1
    show (q.1 : ℤ) - r.1 < 2 * m
    omega
  have B : ∀ D T : ℤ, 2 * (T - D + 2 * m) ≤ D + 3 → ∃ X : Finset (ℕ × Fin 4), X.card ≤ 2 ∧
      ∀ q ∈ S, (∃ d a, D ≤ d ∧ d < T ∧
        ((0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ (-(w.length : ℤ)) ≤ (-(q.1 : ℤ)) - a ∧ (-(q.1 : ℤ)) - a + 2 * d + 1 ≤ (-0) ∧
      (∀ p, (-(q.1 : ℤ)) - a ≤ p → p < (-(q.1 : ℤ)) → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + d)) ∧
      (∀ p, (-(q.1 : ℤ)) ≤ p → p < (-(q.1 : ℤ)) - a + d → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + d + 1)))) ∧
        some q.2 = f (-1 - (-(q.1 : ℤ) + d))) → q ∈ X := by
    intro D T hT
    refine ⟨S.filter _, two hf' (fun j => -(j : ℤ)) (fun x y h => by simpa using h) _ ?_ hT
      fun q hq => (Finset.mem_filter.1 hq).2, fun q hq h => Finset.mem_filter.2 ⟨hq, h⟩⟩
    intro q hq r hr
    have h1 := hS q (Finset.mem_filter.1 hq).1
    have h2 := hS r (Finset.mem_filter.1 hr).1
    show -(q.1 : ℤ) - -(r.1 : ℤ) < 2 * m
    omega
  obtain ⟨A1, a1, a1'⟩ := A (8 * m) (10 * m) (by omega)
  obtain ⟨A2, a2, a2'⟩ := A (10 * m) (13 * m) (by omega)
  obtain ⟨A3, a3, a3'⟩ := A (13 * m) (16 * m) (by omega)
  obtain ⟨B1, b1, b1'⟩ := B (8 * m) (10 * m) (by omega)
  obtain ⟨B2, b2, b2'⟩ := B (10 * m) (13 * m) (by omega)
  obtain ⟨B3, b3, b3'⟩ := B (13 * m) (16 * m) (by omega)
  have key : ∀ q ∈ S, ∃ d : ℤ, 8 * m ≤ d ∧ d < 16 * m ∧
      ((∃ a, ((0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ 0 ≤ (q.1 : ℤ) - a ∧ (q.1 : ℤ) - a + 2 * d + 1 ≤ (w.length : ℤ) ∧
      (∀ p, (q.1 : ℤ) - a ≤ p → p < (q.1 : ℤ) → f p = f (p + d)) ∧
      (∀ p, (q.1 : ℤ) ≤ p → p < (q.1 : ℤ) - a + d → f p = f (p + d + 1)))) ∧ some q.2 = f ((q.1 : ℤ) + d)) ∨
       (∃ a, ((0 ≤ a ∧ a ≤ d ∧ 1 ≤ d ∧ (-(w.length : ℤ)) ≤ (-(q.1 : ℤ)) - a ∧ (-(q.1 : ℤ)) - a + 2 * d + 1 ≤ (-0) ∧
      (∀ p, (-(q.1 : ℤ)) - a ≤ p → p < (-(q.1 : ℤ)) → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + d)) ∧
      (∀ p, (-(q.1 : ℤ)) ≤ p → p < (-(q.1 : ℤ)) - a + d → (fun p => f (-1 - p)) p = (fun p => f (-1 - p)) (p + d + 1)))) ∧
        some q.2 = f (-1 - (-(q.1 : ℤ) + d)))) := by
    intro q hq
    obtain ⟨h1, h2, i, l, h3, h4, h5, h6⟩ := hS q hq
    have hb : q.1 ≤ w.length := by omega
    have ins : ∀ j : ℕ, (w.take q.1 ++ q.2 :: w.drop q.1)[j]? =
        if (j : ℤ) < q.1 then f j else if (j : ℤ) = q.1 then some q.2 else f ((j : ℤ) - 1) := by
      intro j
      rw [ins_get w q.1 q.2 hb]
      rcases Nat.lt_trichotomy j q.1 with h | h | h
      · rw [if_pos h, if_pos (by omega), hfw]
      · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, hfw]
    refine ⟨(l : ℤ) - 1, by omega, by omega, extract (i := (i : ℤ)) hf (by omega) (by omega)
      (by omega) (by omega) (by omega) fun p h7 h8 => ?_⟩
    have := h6 (p - i).toNat (by omega)
    rw [ins, ins] at this
    simp only [show ((i + (p - i).toNat : ℕ) : ℤ) = p by omega,
      show ((i + l + (p - i).toNat : ℕ) : ℤ) = p + l by omega] at this
    exact this
  have sub : S ⊆ ((A1 ∪ A2) ∪ A3) ∪ ((B1 ∪ B2) ∪ B3) := by
    intro q hq
    obtain ⟨d, h1, h2, h3⟩ := key q hq
    simp only [Finset.mem_union]
    rcases lt_or_ge d (10 * m) with h4 | h4
    · rcases h3 with ⟨a, h3⟩ | ⟨a, h3⟩
      · exact .inl (.inl (.inl (a1' q hq ⟨d, a, h1, h4, h3⟩)))
      · exact .inr (.inl (.inl (b1' q hq ⟨d, a, h1, h4, h3⟩)))
    · rcases lt_or_ge d (13 * m) with h5 | h5
      · rcases h3 with ⟨a, h3⟩ | ⟨a, h3⟩
        · exact .inl (.inl (.inr (a2' q hq ⟨d, a, h4, h5, h3⟩)))
        · exact .inr (.inl (.inr (b2' q hq ⟨d, a, h4, h5, h3⟩)))
      · rcases h3 with ⟨a, h3⟩ | ⟨a, h3⟩
        · exact .inl (.inr (a3' q hq ⟨d, a, h5, h2, h3⟩))
        · exact .inr (.inr (b3' q hq ⟨d, a, h5, h2, h3⟩))
  have c0 := Finset.card_le_card sub
  refine c0.trans ((Finset.card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add a1 a2)) a3)) ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add b1 b2)) b3))).trans (by norm_num)

open Classical in
/-- Doubling the window loses at most twelve pairs. -/
lemma double (m c : ℕ) (hm : 1 ≤ m) (h : ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ,
      a + m ≤ w.length + 1 → c ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * m) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card)
    (w : List (Fin 4)) (hw : SquareFree w) (a : ℕ) (ha : a + 2 * m ≤ w.length + 1) :
    2 * c ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (2 * m) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * (2 * m)) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card + 12 := by
  set G := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (2 * m) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * (2 * m)) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))) with hG
  have h1 := h w hw a (by omega)
  have h2 := h w hw (a + m) (by omega)
  set U := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * m) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))) with hU
  set V := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => (a + m) ≤ p.1 ∧ p.1 < (a + m) + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * m) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))) with hV
  have dj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have := (Finset.mem_filter.1 hp).2.2.1
    have := (Finset.mem_filter.1 hq).2.1
    omega
  have h3 : ((U ∪ V) \ G).card ≤ 12 := by
    apply kill w hw a m hm ha
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
    have hp3 : p ∈ (Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))) ∧
        a ≤ p.1 ∧ p.1 < a + 2 * m ∧ ∀ i l : ℕ, 1 ≤ l → l ≤ 8 * m → i + 2 * l ≤ w.length + 1 →
          ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?) := by
      rcases Finset.mem_union.1 hp1 with h4 | h4
      · obtain ⟨h5, h6, h7, h8⟩ := Finset.mem_filter.1 h4
        exact ⟨h5, h6, by omega, h8⟩
      · obtain ⟨h5, h6, h7, h8⟩ := Finset.mem_filter.1 h4
        exact ⟨h5, by omega, by omega, h8⟩
    refine ⟨hp3.2.1, hp3.2.2.1, ?_⟩
    by_contra hc
    apply hp2
    refine Finset.mem_filter.2 ⟨hp3.1, hp3.2.1, hp3.2.2.1, fun i l h5 h6 h7 h8 => ?_⟩
    rcases Nat.lt_or_ge (8 * m) l with h9 | h9
    · exact hc ⟨i, l, h9, by omega, h7, h8⟩
    · exact hp3.2.2.2 i l h5 h9 h7 h8
  have h4 := Finset.card_le_card_sdiff_add_card (s := U ∪ V) (t := G)
  rw [Finset.card_union_of_disjoint dj] at h4
  omega

open Classical in
/-- All scales from one scale. -/
lemma scales (h₁ : H1) (h₂ : H2) : ∀ k : ℕ, ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ,
    a + 4096 * 2 ^ k ≤ w.length + 1 →
      2 ^ k + 12 ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (4096 * 2 ^ k) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * (4096 * 2 ^ k)) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card := by
  intro k
  induction k with
  | zero =>
    intro w hw a ha
    have e1 := h₁ w hw a (by simpa using ha)
    have e2 := h₂ w hw a (by simpa using ha)
    have e3 := Finset.card_le_card_sdiff_add_card (s := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + 4096 ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))))
      (t := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (4096 * 2 ^ 0) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * (4096 * 2 ^ 0)) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))))
    have e4 := (Finset.card_le_card (s := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + 4096 ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 32 → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))) \
      ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (4096 * 2 ^ 0) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ (8 * (4096 * 2 ^ 0)) → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))) (fun p hp => by
        obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
        obtain ⟨h5, h6, h7, h8⟩ := Finset.mem_filter.1 hp1
        refine Finset.mem_filter.2 ⟨h5, h6, h7, h8, ?_⟩
        by_contra hc
        apply hp2
        refine Finset.mem_filter.2 ⟨h5, h6, by simpa using h7, fun i l q1 q2 q3 q4 => ?_⟩
        rcases Nat.lt_or_ge 32 l with h9 | h9
        · exact hc ⟨i, l, h9, by simpa using q2, q3, q4⟩
        · exact h8 i l q1 h9 q3 q4)).trans e2
    simp only [pow_zero] at *
    omega
  | succ k ih =>
    intro w hw a ha
    have := double (4096 * 2 ^ k) (2 ^ k + 12) (Nat.mul_pos (by norm_num) (by positivity)) ih w hw a (by rw [pow_succ] at ha; omega)
    rw [show 4096 * 2 ^ (k + 1) = 2 * (4096 * 2 ^ k) by ring, pow_succ]
    omega

open Classical in
/-- Disjoint windows. -/
lemma tiles (m c L : ℕ) (h : ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ,
      a + m ≤ w.length + 1 → c ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card)
    (w : List (Fin 4)) (hw : SquareFree w) : ∀ q a : ℕ, a + q * m ≤ w.length + 1 →
      q * c ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (q * m) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card := by
  intro q
  induction q with
  | zero => intro a _; simp
  | succ q ih =>
    intro a ha
    have hs : (q + 1) * m = q * m + m := by ring
    have h1 := ih a (by omega)
    have h2 := h w hw (a + q * m) (by omega)
    have dj : Disjoint (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (q * m) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))) (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => (a + q * m) ≤ p.1 ∧ p.1 < (a + q * m) + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      have := (Finset.mem_filter.1 hp).2.2.1
      have := (Finset.mem_filter.1 hq).2.1
      omega
    have h3 := Finset.card_le_card (s := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + (q * m) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))) ∪ ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => (a + q * m) ≤ p.1 ∧ p.1 < (a + q * m) + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?))))
      (t := ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + ((q + 1) * m) ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))) (fun p hp => by
        rcases Finset.mem_union.1 hp with h4 | h4
        · obtain ⟨h5, h6, h7, h8⟩ := Finset.mem_filter.1 h4
          exact Finset.mem_filter.2 ⟨h5, h6, by omega, h8⟩
        · obtain ⟨h5, h6, h7, h8⟩ := Finset.mem_filter.1 h4
          exact Finset.mem_filter.2 ⟨h5, by omega, by omega, h8⟩)
    rw [Finset.card_union_of_disjoint dj] at h3
    have : (q + 1) * c = q * c + c := by ring
    omega

open Classical in
theorem main : H1 → H2 → H3 → OMA.R_extremal_square_free_four_letters_R1.H1 := by
  intro h₁ h₂ h₃
  refine ⟨1048576, fun w hw hn => ?_⟩
  set R := (Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun p : ℕ × Fin 4 => ∀ i ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 1048576 → i + 2 * ℓ ≤ w.length + 1 →
      ((w.take p.1 ++ p.2 :: w.drop p.1).drop i).take ℓ ≠
        ((w.take p.1 ++ p.2 :: w.drop p.1).drop (i + ℓ)).take ℓ) with hR
  have sub : ∀ a m L : ℕ, (1048576 ≤ L ∨ w.length + 1 ≤ L) → (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + m ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ L → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card ≤ R.card := by
    intro a m L hL
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨h5, h6, h7, h8⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h5, fun i l q1 q2 q3 q4 => ?_⟩
    exact h8 i l q1 (by omega) q3 ((sq_iff _ _ _).1 q4)
  rcases Nat.lt_or_ge (w.length + 1) 4096 with hs | hs
  · obtain ⟨b, c, hb, hc⟩ := h₃ w hw hn (by omega)
    have : 1 ≤ R.card := by
      refine Finset.card_pos.2 ⟨(b, c), Finset.mem_filter.2 ⟨by simp; omega, ?_⟩⟩
      intro i l q1 q2 q3
      have hlen : (w.take b ++ c :: w.drop b).length = w.length + 1 := by
        simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
        omega
      exact hc i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨q1, by omega⟩) (by omega)
    omega
  rcases Nat.lt_or_ge (w.length + 1) (4096 * 2 ^ 5) with ht | ht
  · have mid : ∀ k : ℕ, 4096 * 2 ^ k ≤ w.length + 1 → w.length + 1 < 2 * (4096 * 2 ^ k) →
        80 * w.length < (1048576 + 1) * R.card := by
      intro k g1 g2
      have g3 := (scales h₁ h₂ k w hw 0 (by omega)).trans
        (sub 0 (4096 * 2 ^ k) (8 * (4096 * 2 ^ k)) (.inr (by omega)))
      have : 0 < 2 ^ k := by positivity
      omega
    rcases Nat.lt_or_ge (w.length + 1) 8192 with g | g
    · exact mid 0 (by norm_num; omega) (by norm_num; omega)
    rcases Nat.lt_or_ge (w.length + 1) 16384 with g | g
    · exact mid 1 (by norm_num; omega) (by norm_num; omega)
    rcases Nat.lt_or_ge (w.length + 1) 32768 with g | g
    · exact mid 2 (by norm_num; omega) (by norm_num; omega)
    rcases Nat.lt_or_ge (w.length + 1) 65536 with g | g
    · exact mid 3 (by norm_num; omega) (by norm_num; omega)
    · exact mid 4 (by norm_num; omega) (by norm_num at ht ⊢; omega)
  · have h5 : ∀ w : List (Fin 4), SquareFree w → ∀ a : ℕ, a + 131072 ≤ w.length + 1 →
        44 ≤ (((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
      (fun p : ℕ × Fin 4 => a ≤ p.1 ∧ p.1 < a + 131072 ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 1048576 → i + 2 * l ≤ w.length + 1 → ¬ (∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)))).card := scales h₁ h₂ 5
    norm_num at ht
    have g := (tiles 131072 44 1048576 h5 w hw ((w.length + 1) / 131072) 0 (by omega)).trans
      (sub _ _ _ (.inl le_rfl))
    omega

end OMA.R_extremal_square_free_four_letters_R1_H1_R2
