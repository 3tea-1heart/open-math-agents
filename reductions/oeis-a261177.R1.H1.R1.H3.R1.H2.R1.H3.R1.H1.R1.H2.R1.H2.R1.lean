import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/- The Delacorte construction uses the four-corner frame of @thehalvo and @sbkoth; Pavlovsky reported the value 137617. Five independent assignment and centroid bounds localize every original board at score at least 137614 to just six placements of tiles 24 and 12. The last three claims are the remaining pairs of landmark rooms: tile 24 at 48, or tile 24 at 57 with tile 12 at one of the two middle or two outer positions. -/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → 4*137614 ≤ f q →
    (q 23=48 ∧ (q 11=23 ∨ q 11=47)) ∨ (q 23=57 ∧ (q 11=23 ∨ q 11=31 ∨ q 11=39 ∨ q 11=47))

def H2 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=48 → (q 11=23 ∨ q 11=47) → f q ≤ 550468

def H3 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=31 ∨ q 11=39) → f q ≤ 550468

def H4 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=23 ∨ q 11=47) → f q ≤ 550468

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro localize at48 middle outer q h60 h30 h48 h36
  dsimp only
  intro _
  classical
  let x (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
  let y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
  let L (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val+1)
  let A (d : ℕ) (i : Fin 64) : ℤ := if i∈L d then 1 else 0
  let w (i : Fin 64) : ℤ := ∑ d∈Icc 1 32, if i∈L d then (d.totient:ℤ)*((L d).card:ℤ) else 0
  let r (s : Fin 64) : ℤ := x s ^ 2 + y s ^ 2
  have indicator (d : ℕ) (f : Fin 64 → ℤ) :
    (∑ i : Fin 64,A d i*f i) = ∑ i∈L d, f i := by
    calc
      _ = ∑ i : Fin 64, if i∈L d then f i else 0 := by
         apply sum_congr rfl
         intro i _
         by_cases b : i∈L d <;> simp [A,b]
      _ = ∑ i∈L d, f i := by rw [←sum_filter]; simp
  change (∑ i : Fin 64, w i*r (q i))-
    (∑ d∈Icc 1 32,(d.totient:ℤ)*((∑ k : Fin 64,A d k*x (q k))^2+(∑ k : Fin 64,A d k*y (q k))^2)) ≤550468
  simp only [indicator]
  by_contra! high
  have reached := localize q h60 h30 h48 h36 (le_trans (by decide : (4*137614:ℤ) ≤ 550468) (le_of_lt high))
  rcases reached with ⟨p,h⟩|⟨p,h|h|h|h⟩
  · exact (not_lt_of_ge (at48 q h60 h30 h48 h36 p h)) high
  · exact (not_lt_of_ge (outer q h60 h30 h48 h36 p (Or.inl h))) high
  · exact (not_lt_of_ge (middle q h60 h30 h48 h36 p (Or.inl h))) high
  · exact (not_lt_of_ge (middle q h60 h30 h48 h36 p (Or.inr h))) high
  · exact (not_lt_of_ge (outer q h60 h30 h48 h36 p (Or.inr h))) high
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
