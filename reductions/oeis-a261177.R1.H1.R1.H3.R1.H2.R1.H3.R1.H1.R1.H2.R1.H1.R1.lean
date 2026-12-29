import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/- A four-corner eight-by-eight Delacorte board. Equal-weight labels can be put in a fixed order. The first claim retains exactly 822 of the 4,096 numbered-label/physical-chair incidences and preserves score. The second bounds all boards in that genuine arena. Both claims concern the original centered score, not a surrogate assignment. Normalization of the four corners: @thehalvo and @sbkoth; the value 137617 was reported by Pavlovsky. -/
open Finset
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  let bank : Array ℕ := #[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,16961350949551104,1747960161588232728,2594215222373777440,4342175383962075708,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,72057594037927936,28783572718593024,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,2774640682445406566,4792111478498951232,470810624,4792111478498951168,18186502144,52479131648,7386326700872794470,121064390656,128,6821809940598784,4323597479284113468,258234908672,9036611190784,1,26594437496832,1746344164074863640,7386326700872794468]
  let ix : Array ℕ := #[0,1,2,3,4,5,6,5,7,8,4,9,4,8,10,11,4,12,4,13,14,8,4,15,16,8,17,18,19,20,19,21,5,7,8,22,23,7,5,24,25,18,26,10,27,7,28,29,30,31,5,10,32,18,5,18,5,7,33,34,35,36,27,37]
  let edges : List (Fin 64 × Fin 64) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
  ∀ q : Equiv.Perm (Fin 64), q 59=0 → q 29=63 → q 47=7 → q 23=56 → 550468 < f q →
    ∃ p : Equiv.Perm (Fin 64), f p = f q ∧ p 59=0 ∧ p 29=63 ∧ p 47=7 ∧ p 23=56 ∧
    (∀e∈edges,p e.1<p e.2) ∧ ∀ i:Fin 64, (bank[ix[i.val]!]!).testBit (p i).val = true

def H2 : Prop :=
  let f : Equiv.Perm (Fin 64) → ℤ := fun q =>
    let x (s : Fin 64) : ℤ := 2 * ((s.val / 8 : ℕ) : ℤ) - 7
    let y (s : Fin 64) : ℤ := 2 * ((s.val % 8 : ℕ) : ℤ) - 7
    let labels (d : ℕ) : Finset (Fin 64) := univ.filter (fun i => d ∣ i.val + 1)
    (∑ i : Fin 64, (∑ d ∈ Icc 1 32, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0) *
      ((x (q i)) ^ 2 + (y (q i)) ^ 2)) -
      (∑ d ∈ Icc 1 32, (d.totient : ℤ) * ((∑ i ∈ labels d, x (q i)) ^ 2 + (∑ i ∈ labels d, y (q i)) ^ 2))
  let bank : Array ℕ := #[202899456,26543503441920,66125924401152,6795266437158912,6821809940600832,1758165828521584152,2318210313230336,16961350949551104,1747960161588232728,2594215222373777440,4342175383962075708,4324019696052535296,2594215222373842980,2594214122862149632,4323598035499155516,72057594037927936,28783572718593024,2612792570836763172,4792111478498951490,17000933370510336,9223372036854775808,2774640682445406566,4792111478498951232,470810624,4792111478498951168,18186502144,52479131648,7386326700872794470,121064390656,128,6821809940598784,4323597479284113468,258234908672,9036611190784,1,26594437496832,1746344164074863640,7386326700872794468]
  let ix : Array ℕ := #[0,1,2,3,4,5,6,5,7,8,4,9,4,8,10,11,4,12,4,13,14,8,4,15,16,8,17,18,19,20,19,21,5,7,8,22,23,7,5,24,25,18,26,10,27,7,28,29,30,31,5,10,32,18,5,18,5,7,33,34,35,36,27,37]
  let edges : List (Fin 64 × Fin 64) := [(0,36),(36,40),(40,42),(42,46),(46,52),(52,58),(58,60),(6,48),(31,63)]
  ∀ p : Equiv.Perm (Fin 64), p 59=0 → p 29=63 → p 47=7 → p 23=56 → 
    (∀e∈edges,p e.1<p e.2) → (∀ i:Fin 64, (bank[ix[i.val]!]!).testBit (p i).val = true) → f p ≤ 550468

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro normalize budget q h60 h30 h48 h24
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
  by_contra! h
  obtain ⟨p,hp,a,b,c,d,he,hm⟩ := normalize q h60 h30 h48 h24 h
  have B := budget p a b c d he hm
  exact (not_lt_of_ge (le_trans (le_of_eq hp.symm) B)) h
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
