import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
/- The normalized Delacorte score follows @thehalvo and @sbkoth; Pavlovsky reported the order-eight value.
   Separate the three seats for printed 42 that can survive the original-board tariff bounds in this configuration. -/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=48 → q 11=47 → 550468 < f q → q 41 = 8 ∨ q 41 = 57 ∨ q 41 = 62

def H2 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=48 → q 11=47 → q 41 = 8 → f q ≤ 550468

def H3 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=48 → q 11=47 → q 41 = 57 → f q ≤ 550468

def H4 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=48 → q 11=47 → q 41 = 62 → f q ≤ 550468

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro locate at8 at57 at62 q A B C D E F
  by_contra! h
  rcases locate q A B C D E F h with g | g | g
  · exact (not_le_of_gt h) (at8 q A B C D E F g)
  · exact (not_le_of_gt h) (at57 q A B C D E F g)
  · exact (not_le_of_gt h) (at62 q A B C D E F g)

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

