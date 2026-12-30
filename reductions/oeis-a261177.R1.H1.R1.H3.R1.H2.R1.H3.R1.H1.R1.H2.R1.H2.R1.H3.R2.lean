import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
/- The four-corner original-board score follows @thehalvo and @sbkoth; Pavlovsky reported 137617. Canonicalizing the twelve interchangeable labels and two unconditional genuine price comparisons put every possible high board on just 1171 numbered chairs. -/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2
def H1 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  let row1 : ℕ := 26646985310208
  let row6 : ℕ := 1764921512537783832
  let row3 : ℕ := 6821809940600832
  let row15 : ℕ := 4342175383962075708
  let row4 : ℕ := 17000933370510336
  let row7 : ℕ := 17027476873952256
  let row9 : ℕ := 1746344164074880536
  let row40 : ℕ := 4792111478498951490
  let words : Array ℕ := #[row1,66125924401152,row3,row4,row3,row6,row7,row6,row9,4352240313398683196,row3,2305984298613735456,row3,4352381050891092540,row15,4324019696052469760,row3,2612229073275011708,row7,8971594325922251108,row15,4352381050895427132,row3,144396663052566528,row9,4352381050895427132,4342174827738628612,7386327254923575654,row7,9223372036854775808,row4,7386889652990477158,row6,row4,4352240313398683196,72057594037927936,row1,row6,row6,row40,row1,row40,row1,row15,7386326700872794470,row4,row1,128,row7,row15,row6,row15,row1,4792253871713976642,row6,row40,row6,1746344164074863640,row1,1,row1,row9,7386326700872794470,7386326703037055846]
  let ranks : List (Fin 64 × Fin 64) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → (q 11=31 ∨ q 11=39) → 550468 < f q →
    ∃ t : Equiv.Perm (Fin 64), f t=f q ∧ t 59=0 ∧ t 29=63 ∧ t 47=7 ∧ t 35=56 ∧ t 23=57 ∧ t 11=q 11 ∧
      (∀ e ∈ ranks, t e.1 < t e.2) ∧ (∀ i : Fin 64, (words[i.val]?.getD 0).testBit (t i).val = true)

def H2 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  let row1 : ℕ := 26646985310208
  let row6 : ℕ := 1764921512537783832
  let row3 : ℕ := 6821809940600832
  let row15 : ℕ := 4342175383962075708
  let row4 : ℕ := 17000933370510336
  let row7 : ℕ := 17027476873952256
  let row9 : ℕ := 1746344164074880536
  let row40 : ℕ := 4792111478498951490
  let words : Array ℕ := #[row1,66125924401152,row3,row4,row3,row6,row7,row6,row9,4352240313398683196,row3,2305984298613735456,row3,4352381050891092540,row15,4324019696052469760,row3,2612229073275011708,row7,8971594325922251108,row15,4352381050895427132,row3,144396663052566528,row9,4352381050895427132,4342174827738628612,7386327254923575654,row7,9223372036854775808,row4,7386889652990477158,row6,row4,4352240313398683196,72057594037927936,row1,row6,row6,row40,row1,row40,row1,row15,7386326700872794470,row4,row1,128,row7,row15,row6,row15,row1,4792253871713976642,row6,row40,row6,1746344164074863640,row1,1,row1,row9,7386326700872794470,7386326703037055846]
  let ranks : List (Fin 64 × Fin 64) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → q 11=31 → (∀ e ∈ ranks, q e.1 < q e.2) → (∀ i : Fin 64, (words[i.val]?.getD 0).testBit (q i).val = true) → f q ≤ 550468

def H3 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  let row1 : ℕ := 26646985310208
  let row6 : ℕ := 1764921512537783832
  let row3 : ℕ := 6821809940600832
  let row15 : ℕ := 4342175383962075708
  let row4 : ℕ := 17000933370510336
  let row7 : ℕ := 17027476873952256
  let row9 : ℕ := 1746344164074880536
  let row40 : ℕ := 4792111478498951490
  let words : Array ℕ := #[row1,66125924401152,row3,row4,row3,row6,row7,row6,row9,4352240313398683196,row3,2305984298613735456,row3,4352381050891092540,row15,4324019696052469760,row3,2612229073275011708,row7,8971594325922251108,row15,4352381050895427132,row3,144396663052566528,row9,4352381050895427132,4342174827738628612,7386327254923575654,row7,9223372036854775808,row4,7386889652990477158,row6,row4,4352240313398683196,72057594037927936,row1,row6,row6,row40,row1,row40,row1,row15,7386326700872794470,row4,row1,128,row7,row15,row6,row15,row1,4792253871713976642,row6,row40,row6,1746344164074863640,row1,1,row1,row9,7386326700872794470,7386326703037055846]
  let ranks : List (Fin 64 × Fin 64) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 35=56 → q 23=57 → q 11=39 → (∀ e ∈ ranks, q e.1 < q e.2) → (∀ i : Fin 64, (words[i.val]?.getD 0).testBit (q i).val = true) → f q ≤ 550468

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
 intro rep left right q A B C D X Y
 by_contra! h
 obtain ⟨t,eq,a,b,c,d,x,y,r,w⟩:=rep q A B C D X Y h
 rcases Y with l|u
 · exact (not_lt_of_ge (le_trans (le_of_eq eq.symm) (left t a b c d x (y.trans l) r w))) h
 · exact (not_lt_of_ge (le_trans (le_of_eq eq.symm) (right t a b c d x (y.trans u) r w))) h
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2
