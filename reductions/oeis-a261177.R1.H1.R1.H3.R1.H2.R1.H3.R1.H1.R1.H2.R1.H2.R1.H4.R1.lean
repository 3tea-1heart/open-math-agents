import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
/- Delacorte, side eight, the 24-at-57 branch.
Credit: @Magicalliuning, AI-assisted.
Use @damred's four-corner frame with the two possible outer seats for 12.
Pavlovsky already reported the order-eight maximum in 2015. We seek
the remaining Lean bound. Coordinates, tile indices and the fourfold
centroid objective follow the parent and the normalization by @thehalvo.
The first step confines printed tile 42 to six physical seats. The
other steps separate the outer positions, two left-boundary positions
and the position attained by the archived witness. Integer coordinate
accounting is used to test the first step separately. -/
open Finset
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=23 ∨ q 11=47) →
    550468 < f q → q 41 ∈ ({1,6,8,48,55,62} : Finset (Fin 64))

def H2 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=23 ∨ q 11=47) →
    (q 41 = 1 ∨ q 41 = 6 ∨ q 41 = 55) → f q ≤ 550468

def H3 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=23 ∨ q 11=47) →
    (q 41 = 8 ∨ q 41 = 48) → f q ≤ 550468

def H4 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=23 ∨ q 11=47) →
    q 41 = 62 → f q ≤ 550468

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro region outer left record q a b c d e f
  by_contra! gt
  have r := region q a b c d e f gt
  simp only [mem_insert,mem_singleton] at r
  rcases r with h|h|h|h|h|h
  · exact gt.not_ge (outer q a b c d e f (.inl h))
  · exact gt.not_ge (outer q a b c d e f (.inr (.inl h)))
  · exact gt.not_ge (left q a b c d e f (.inl h))
  · exact gt.not_ge (left q a b c d e f (.inr h))
  · exact gt.not_ge (outer q a b c d e f (.inr (.inr h)))
  · exact gt.not_ge (record q a b c d e f h)
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
