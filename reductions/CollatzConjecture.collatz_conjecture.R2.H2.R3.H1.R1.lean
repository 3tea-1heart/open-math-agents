import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3

/-! Reduce the periodic high Collatz ratio leaf to a finite logarithmic short-return
check and injectivity after a no-crossing, repeat-free logarithmic prefix.
The first ratio crossing cannot follow any repeated state on a high orbit. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H1_R1
open CollatzConjecture
open CollatzRatioWindow
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open Finset


/-- Short first-repeat endpoint can be handled entirely in the logarithmic
window: all high-state and ratio conditions in this hypothesis are finite.
The supplied return need not be the first, which avoids an extra search. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000≤n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3≠2 →
    ∀ t p : ℕ, 106≤p → t+p≤18004*(n.log2+1)+6000 →
      (∀ i≤t+p, 1000≤collatzStep^[i] n) →
      collatzStep^[t+p] n=collatzStep^[t] n →
      ∃ m<t+p,
        let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
        let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
        3001^o<2^e*1000^o

/-- Long first-repeat exclusion is a structural injectivity obligation
after the finite window has neither a repeat nor a ratio witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000≤n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3≠2 →
    (∀ i, 1000≤collatzStep^[i] n) →
    (∀ i j : ℕ, i≤18004*(n.log2+1)+6000 → j≤18004*(n.log2+1)+6000 →
       collatzStep^[i] n=collatzStep^[j] n → i=j) →
    (∀ m<18004*(n.log2+1)+6000,
      let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
      2^e*1000^o≤3001^o) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3.H1 := by
  intro h1 h2 n hn h32 h3 hhigh t p hp hret
  classical
  let B := 18004*(n.log2+1)+6000
  have hglobal : ∃ m<B,
      3001^((range m).filter (fun i => collatzStep^[i] n%2=1)).card <
      2^((range m).filter (fun i => collatzStep^[i] n%2=0)).card *
      1000^((range m).filter (fun i => collatzStep^[i] n%2=1)).card := by
    by_cases hshort : ∃ u v : ℕ, 0<v ∧ u+v≤B ∧ collatzStep^[u+v] n=collatzStep^[u] n
    · obtain ⟨u,v,hv,hB,hr⟩ := hshort
      have hcycle : collatzStep^[v] (collatzStep^[u] n)=collatzStep^[u] n := by
        rwa [← Function.iterate_add_apply,Nat.add_comm v]
      have hhc (i : ℕ) (_ : i<v) : 1000≤collatzStep^[i] (collatzStep^[u] n) := by
        rw [← Function.iterate_add_apply,Nat.add_comm i]
        exact hhigh _
      have hvlen := (high_cycle_counts hv hcycle hhc).2.2
      obtain ⟨m,hmv,hm⟩ := h1 n hn h32 h3 u v hvlen hB (fun i _ => hhigh i) hr
      exact ⟨m,lt_of_lt_of_le hmv hB,hm⟩
    · have hinj (i j : ℕ) (hi : i≤B) (hj : j≤B)
          (he : collatzStep^[i] n=collatzStep^[j] n) : i=j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hshort ⟨i,j-i,by omega,by omega,by simpa only [Nat.add_sub_of_le hlt.le] using he.symm⟩
        · exact hshort ⟨j,i-j,by omega,by omega,by simpa only [Nat.add_sub_of_le hgt.le] using he⟩
      by_contra! hnone
      have hj := h2 n hn h32 h3 hhigh hinj hnone
      have hsame := hj hret
      omega
  obtain ⟨m,_,hm⟩ := hglobal
  exact (high_tail_ratio_window (by omega : 0<p) hret (fun i _ => hhigh (t+i))).mp ⟨m,hm⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H1_R1
