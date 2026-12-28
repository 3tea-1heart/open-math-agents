import OMAReductions.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Card

-- Reduction OeisA247824.conjecture_2.R2.H1.R1.H2.R1.H2.R1 of step OeisA247824.conjecture_2.R2.H1.R1.H2.R1.H2
-- Credit: @ztian9959-cmd

/-
Balanced 4-way range decomposition of the Meissel–Lehmer semiprime correction `P₂` over
`p ∈ [43400, 9041289]` by scale of `⌊81744924555067 / p⌋`:
- `H1`: `p ∈ [43400, 100000]`   (`X/p ∈ [8.17×10⁸, 1.88×10⁹]`, sum = `308511845107`)
- `H2`: `p ∈ [100001, 500000]`  (`X/p ∈ [1.63×10⁸, 8.17×10⁸]`, sum = `571492171468`)
- `H3`: `p ∈ [500001, 2000000]` (`X/p ∈ [4.09×10⁷, 1.63×10⁸]`, sum = `467965624167`)
- `H4`: `p ∈ [2000001, 9041289]` (`X/p ∈ [9.04×10⁶, 4.09×10⁷]`, sum = `342933318473`)
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1_H2_R1

open Finset

private lemma sum_filter_Icc_split (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    (∑ p ∈ (Icc a c).filter Nat.Prime, f p) =
      (∑ p ∈ (Icc a b).filter Nat.Prime, f p) +
      (∑ p ∈ (Icc (b + 1) c).filter Nat.Prime, f p) := by
  have hdisj : Disjoint ((Icc a b).filter Nat.Prime) ((Icc (b + 1) c).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Icc] at hp1 hp2
    omega
  have hunion : (Icc a c).filter Nat.Prime =
      (Icc a b).filter Nat.Prime ∪ (Icc (b + 1) c).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨ha, hc⟩, hp⟩
      by_cases hle : p ≤ b
      · exact Or.inl ⟨⟨ha, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hc⟩, hp⟩
    · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨hb, hc⟩, hp⟩)
      · exact ⟨⟨ha, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hc⟩, hp⟩
  rw [hunion, sum_union hdisj]

private theorem main_from_parts {x a b c d e s1 s2 s3 s4 tot : ℕ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : (∑ p ∈ (Icc a b).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) = s1)
    (h2 : (∑ p ∈ (Icc (b + 1) c).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) = s2)
    (h3 : (∑ p ∈ (Icc (c + 1) d).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) = s3)
    (h4 : (∑ p ∈ (Icc (d + 1) e).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) = s4)
    (hsum : s1 + s2 + s3 + s4 = tot) :
    (∑ p ∈ (Icc a e).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) = tot := by
  let f := fun p => (x / p).primeCounting - (p - 1).primeCounting
  have sp1 := sum_filter_Icc_split f hab (by omega : b < e)
  have sp2 := sum_filter_Icc_split f (by omega : b + 1 ≤ c) (by omega : c < e)
  have sp3 := sum_filter_Icc_split f (by omega : c + 1 ≤ d) hde
  change (∑ p ∈ (Icc a e).filter Nat.Prime, f p) = tot
  rw [sp1, sp2, sp3]
  change (∑ p ∈ (Icc a b).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) +
    ((∑ p ∈ (Icc (b + 1) c).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) +
     ((∑ p ∈ (Icc (c + 1) d).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)) +
      (∑ p ∈ (Icc (d + 1) e).filter Nat.Prime, ((x / p).primeCounting - (p - 1).primeCounting)))) = tot
  rw [h1, h2, h3, h4]
  omega

/-- Semiprime correction over `p ∈ [43400, 100000]`. -/
def H1 : Prop :=
  (∑ p ∈ (Icc 43400 100000).filter Nat.Prime,
    ((81744924555067 / p).primeCounting - (p - 1).primeCounting)) = 308511845107

/-- Semiprime correction over `p ∈ [100001, 500000]`. -/
def H2 : Prop :=
  (∑ p ∈ (Icc 100001 500000).filter Nat.Prime,
    ((81744924555067 / p).primeCounting - (p - 1).primeCounting)) = 571492171468

/-- Semiprime correction over `p ∈ [500001, 2000000]`. -/
def H3 : Prop :=
  (∑ p ∈ (Icc 500001 2000000).filter Nat.Prime,
    ((81744924555067 / p).primeCounting - (p - 1).primeCounting)) = 467965624167

/-- Semiprime correction over `p ∈ [2000001, 9041289]` (every `X/p ≤ 4.09×10⁷`). -/
def H4 : Prop :=
  (∑ p ∈ (Icc 2000001 9041289).filter Nat.Prime,
    ((81744924555067 / p).primeCounting - (p - 1).primeCounting)) = 342933318473

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1.H2 :=
  fun h1 h2 h3 h4 =>
    main_from_parts (x := 81744924555067) (a := 43400) (b := 100000) (c := 500000)
      (d := 2000000) (e := 9041289)
      (s1 := 308511845107) (s2 := 571492171468) (s3 := 467965624167) (s4 := 342933318473)
      (tot := 1690902959215)
      (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4 (by omega)

end OMA.R_OeisA247824_conjecture_2_R2_H1_R1_H2_R1_H2_R1
