import OMAReductions.R_oeis_a293142_R1_H1_R1

-- Reduction oeis-a293142.R1.H1.R1.H2.R1 of step oeis-a293142.R1.H1.R1.H2
-- Credit: @Rahpaka
-- Source: https://oeis.org/A293142, base three

/-!
For a word of length n, write V i for the value after i rotations.
Reading the least significant digit d gives V i = 3 V (i+1) + (1-3^n) d.
Unless n is divisible by four, divide by 1-3^n modulo five.
In the resulting walk among nonzero residues, state 2 can only loop on digit 1.
Away from 2, a digit 1 toggles membership in {4}, and a digit 2 preserves it.
Thus a closed walk containing a 2 digit has an even number of 1 digits.
-/

namespace OMA.R_oeis_a293142_R1_H1_R1_H2_R1

lemma transition (x y : ZMod 5) (d : ℕ) (hd : d = 1 ∨ d = 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x = 3 * y + d) :
    (x = 2 → y = 2 ∧ d = 1) ∧
    (y ≠ 2 → x ≠ 2 ∧
      ((if x = 4 then 1 else 0 : ℕ) + (if d = 1 then 1 else 0)) % 2 =
        (if y = 4 then 1 else 0)) := by
  rcases hd with rfl | rfl <;> revert x y <;> decide

lemma walk (l : List ℕ) (f : ℕ → ZMod 5)
    (hd : ∀ d ∈ l, d = 1 ∨ d = 2) (hn : ∀ i, f i ≠ 0)
    (hs : ∀ i (hi : i < l.length), f i = 3 * f (i+1) + l[i]) :
    (f 0 = 2 → 2 ∉ l) ∧
    (f l.length ≠ 2 → f 0 ≠ 2 ∧
      ((if f 0 = 4 then 1 else 0 : ℕ) + l.count 1) % 2 =
        (if f l.length = 4 then 1 else 0)) := by
  induction l generalizing f with
  | nil => by_cases e : f 0 = 4 <;> simp [e]
  | cons d l ih =>
    have h := transition (f 0) (f 1) d (hd d (by simp)) (hn 0) (hn 1) (hs 0 (by simp))
    have ht := ih (fun i => f (i+1)) (fun a ha => hd a (by simp [ha]))
      (fun i => hn (i+1)) (fun i hi => hs (i+1) (by simpa using hi))
    constructor
    · intro he
      obtain ⟨he', rfl⟩ := h.1 he
      simp [ht.1 he']
    · intro he
      obtain ⟨hm, hm'⟩ := ht.2 he
      obtain ⟨hn', ht'⟩ := h.2 hm
      refine ⟨hn', ?_⟩
      simp only [List.length_cons, List.count_cons, beq_iff_eq]
      simp only [Nat.zero_add] at hm'
      omega

lemma scale (n : ℕ) (h : ¬ 4 ∣ n) : (1 : ZMod 5) - 3 ^ n ≠ 0 := by
  rw [show n = n % 4 + 4 * (n / 4) by omega, pow_add, pow_mul,
    show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow, mul_one]
  have : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with e | e | e <;> rw [e] <;> decide

lemma five_rotation (l : List ℕ) (hd : ∀ d ∈ l, d = 1 ∨ d = 2)
    (h1 : l.count 1 % 2 = 1) (h2 : 2 ∈ l) (hr : ¬ 4 ∣ l.length) :
    ∃ i < l.length, 5 ∣ Nat.ofDigits 3 (l.rotate i) := by
  by_contra! h
  let u : ZMod 5 := 1 - 3 ^ l.length
  have hu : u ≠ 0 := scale _ hr
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f (i : ℕ) : ZMod 5 := ((Nat.ofDigits 3 (l.rotate i) : ℕ) : ZMod 5) / u
  have hn (i : ℕ) : f i ≠ 0 := by
    apply div_ne_zero _ hu
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have hi := h (i % l.length) (Nat.mod_lt _ (List.length_pos_of_mem h2))
    rwa [List.rotate_mod] at hi
  have hs (i : ℕ) (hi : i < l.length) : f i = 3 * f (i+1) + l[i] := by
    have hh := List.head?_rotate hi
    rw [List.getElem?_eq_getElem hi] at hh
    cases e : l.rotate i with
    | nil => simp [e] at hh
    | cons d t =>
      have he : d = l[i] := by simpa [e] using hh
      have hl : l.length = t.length + 1 := by
        rw [← List.length_rotate l i, e, List.length_cons]
      unfold f
      rw [← List.rotate_rotate, e, List.rotate_cons_succ, List.rotate_zero,
        Nat.ofDigits_cons, Nat.ofDigits_append, ← he]
      have hsingle : Nat.ofDigits 3 [d] = d := by simp [Nat.ofDigits_cons]
      rw [hsingle]
      push_cast
      field_simp
      dsimp [u]
      rw [hl, pow_succ]
      ring
  have hw := walk l f hd hn hs
  have he : f l.length = f 0 := by simp [f]
  rw [he] at hw
  have hne : f 0 ≠ 2 := fun h0 => hw.1 h0 h2
  have hp := (hw.2 hne).2
  split at hp <;> omega

lemma large_rotation (l : List ℕ) (h : 13 ≤ l.length) (hd : ∀ d ∈ l, d = 1 ∨ d = 2) :
    5 < Nat.ofDigits 3 l := by
  match l with
  | a :: b :: c :: t =>
    have hc := hd c (by simp)
    simp only [Nat.ofDigits_cons]
    omega
  | [] | [_] | [_, _] => simp at h

/-- Sparse exceptions with exactly three ones. -/
def H1 : Prop := ∀ l : List ℕ, 13 ≤ l.length → 4 ∣ l.length →
  (∀ d ∈ l, d = 1 ∨ d = 2) → l.count 1 = 3 → ¬ 5 ∣ Nat.ofDigits 3 l →
  ∃ i < l.length, ∃ q : ℕ, 2 ≤ q ∧
    q < Nat.ofDigits 3 (l.rotate i) ∧ q ∣ Nat.ofDigits 3 (l.rotate i)

/-- The remaining multiples of four, with at least five ones. -/
def H2 : Prop := ∀ l : List ℕ, 13 ≤ l.length → 4 ∣ l.length →
  (∀ d ∈ l, d = 1 ∨ d = 2) → 5 ≤ l.count 1 → l.count 1 % 2 = 1 → 2 ∈ l →
  ¬ 5 ∣ Nat.ofDigits 3 l →
  ∃ i < l.length, ∃ q : ℕ, 2 ≤ q ∧
    q < Nat.ofDigits 3 (l.rotate i) ∧ q ∣ Nat.ofDigits 3 (l.rotate i)

theorem main : H1 → H2 → OMA.R_oeis_a293142_R1_H1_R1.H2 := by
  intro hthree hmany l hl hd hc hodd ht
  by_cases h : ∃ i < l.length, 5 ∣ Nat.ofDigits 3 (l.rotate i)
  · obtain ⟨i, hi, hdiv⟩ := h
    exact ⟨i, hi, 5, by decide, large_rotation _ (by simpa using hl)
      (fun d hmem => hd d (List.mem_rotate.mp hmem)), hdiv⟩
  have h4 : 4 ∣ l.length := by
    by_contra hn
    exact h (five_rotation l hd hodd ht hn)
  have h5 : ¬ 5 ∣ Nat.ofDigits 3 l :=
    fun hv => h ⟨0, by omega, by simpa using hv⟩
  by_cases he : l.count 1 = 3
  · exact hthree l hl h4 hd he h5
  · exact hmany l hl h4 hd (by omega) hodd ht h5

end OMA.R_oeis_a293142_R1_H1_R1_H2_R1
