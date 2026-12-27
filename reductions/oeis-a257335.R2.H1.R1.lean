import OMAReductions.R_oeis_a257335_R2
import Mathlib

/-!
# Odd candidates for the four arms of A257335
Credit: @Zihanbubu. Source: https://oeis.org/A257335.
For the factor-two bound of @TheBeems consider just 3,5,...,2n+1.
Separate the global cost of used labels from the local cost of sharing
a divisor with a neighbor among still unused labels.
-/

namespace OMA.R_oeis_a257335_R2_H1_R1

open Finset OMA.S_oeis_a257335
open scoped Classical

private theorem greedyExists :
  ∃ a : ℕ → ℕ, (∀ i < 4, a i = i + 2) ∧
    (∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) := by
  let F (n : ℕ) (g : ∀ j : ℕ, j < n → ℕ) : ℕ :=
    if n < 4 then n+2 else
      sInf {v : ℕ | Eligible (fun j => if h : j < n then g j h else 0) n v}
  let a := WellFounded.fix (C := fun _ : ℕ => ℕ) Nat.lt_wfRel.wf F
  have eq (n : ℕ) : a n = if n < 4 then n+2 else sInf {v : ℕ | Eligible a n v} := by
    have he := WellFounded.fix_eq (C := fun _ : ℕ => ℕ) Nat.lt_wfRel.wf F n
    change a n = F n (fun j _ => a j) at he
    rw [he]
    unfold F
    split
    · rfl
    congr 1
    ext v
    simp only [Set.mem_setOf_eq, Eligible]
    constructor
    · rintro ⟨hv, h1, h2⟩
      exact ⟨hv, fun j hj => by simpa [hj] using h1 j hj,
        fun j hj adj => by simpa [hj] using h2 j hj adj⟩
    · rintro ⟨hv, h1, h2⟩
      exact ⟨hv, fun j hj => by simpa [hj] using h1 j hj,
        fun j hj adj => by simpa [hj] using h2 j hj adj⟩
  have haux (n : ℕ) : 1 < a n ∧
      (4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · rw [eq n, if_pos hn]
        exact ⟨by omega, fun h => by omega⟩
      obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes ((range n).sup a + 1)
      have hlt (j : ℕ) (hj : j < n) : a j < p := by
        have := le_sup (f := a) (mem_range.mpr hj)
        omega
      have witness : Eligible a n p := by
        refine ⟨prime.one_lt, fun j hj => (hlt j hj).ne, fun j hj _ => ?_⟩
        exact prime.coprime_iff_not_dvd.mpr fun hd =>
          (hlt j hj).not_ge (Nat.le_of_dvd (by have := (ih j hj).1; omega) hd)
      have least : IsLeast {v : ℕ | Eligible a n v} (a n) := by
        rw [eq n, if_neg hn]
        exact ⟨Nat.sInf_mem ⟨p,witness⟩, fun _ hv => Nat.sInf_le hv⟩
      exact ⟨least.1.1,fun _ => least⟩
  exact ⟨a,fun i hi => by rw [eq i, if_pos hi],fun n => (haux n).2⟩

def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < 4, a i = i + 2) →
    (∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∃ K, ∀ n : ℕ, K ≤ n →
      7 * ((range n).filter fun i => ∃ j < n, a j = 2*i+3).card ≤ 4*n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i < 4, a i = i + 2) →
    (∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∃ K, ∀ n : ℕ, K ≤ n →
      7 * ((range n).filter fun i =>
        (∀ j < n, a j ≠ 2*i+3) ∧
        ∃ j < n, Adjacent (position j) (position n) ∧ ¬ Nat.Coprime (2*i+3) (a j)).card < 3*n

theorem main : H1 → H2 → OMA.R_oeis_a257335_R2.H1 := by
  intro hu hb
  obtain ⟨a, hs, hg⟩ := greedyExists
  obtain ⟨A,hA⟩ := hu a hs hg
  obtain ⟨B,hB⟩ := hb a hs hg
  let L := A+B+4
  refine ⟨a, hs, hg, (range L).sup a, ?_⟩
  intro M hm n hn
  by_cases hl : n < L
  · have := le_sup (f := a) (mem_range.mpr hl)
    omega
  have ha := hA n (by unfold L at hl; omega)
  have hc := hB n (by unfold L at hl; omega)
  let U := (range n).filter fun i => ∃ j < n, a j = 2*i+3
  let V := (range n).filter fun i =>
        (∀ j < n, a j ≠ 2*i+3) ∧
        ∃ j < n, Adjacent (position j) (position n) ∧ ¬ Nat.Coprime (2*i+3) (a j)
  change 7 * U.card ≤ 4*n at ha
  change 7 * V.card < 3*n at hc
  by_contra h
  have sub : range n ⊆ U ∪ V := by
    intro i hi
    by_cases ht : ∃ j < n, a j = 2*i+3
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ht⟩)
    have hf : ∀ j < n, a j ≠ 2*i+3 := fun j hj he => ht ⟨j,hj,he⟩
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hi,hf,?_⟩
    by_contra hbad
    have he : Eligible a n (2*i+3) :=
      ⟨by omega,hf,fun j hj adj => by
        by_contra hd
        exact hbad ⟨j,hj,adj,hd⟩⟩
    have he' : a n ≤ 2*i+3 := (hg n (by unfold L at hl; omega)).2 he
    have := mem_range.mp hi
    omega
  have hcard := (card_le_card sub).trans (card_union_le U V)
  rw [card_range] at hcard
  omega

end OMA.R_oeis_a257335_R2_H1_R1
