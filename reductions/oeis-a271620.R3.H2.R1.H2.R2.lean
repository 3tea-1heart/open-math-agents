import OMAReductions.R_oeis_a271620_R3_H2_R1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Basic

-- Credit: @PeteZahut068

namespace OMA.R_oeis_a271620_R3_H2_R1_H2_R2
open OMA.S_oeis_a271620

/-!
Complementing the three piles of (0,i,x-i) about x-8 for i at least 8
gives a position on the first successor board. Its first pile is x-8.
The remaining seven moves require a positive reply of value 13 whenever
the opening survives colors 0 through 12.
-/

/-- The long moves, seen on the first successor board. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∃ N : ℕ, ∀ x ≥ N,
    13 ≤ g ![0,0,x] →
    (∀ j : ℕ, 1 ≤ j → j ≤ 6 → g ![0,0,2*x-24*j] < 14) →
    ∀ a b : ℕ, a+b = x-16 → g ![x-8,a,b] ≠ 13

/-- Only seven source options. The required reply has no empty pile. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∃ N : ℕ, ∀ x ≥ N,
    13 ≤ g ![0,0,x] →
    (∀ j : ℕ, 1 ≤ j → j ≤ 6 → g ![0,0,2*x-24*j] < 14) →
    ∀ i : ℕ, 1 ≤ i → i ≤ 7 → 13 ≤ g ![0,i,x-i] →
    ∃ q : Position, IsMove ![0,i,x-i] q ∧ (∀ t, 0 < q t) ∧ g q = 13


theorem moveMirror {p q r : Position} {b : ℕ} (add : ∀ i, p i + q i = b) (m : IsMove p r) :
    ∃ s, IsMove q s ∧ ∀ i, r i + s i = b := by
  obtain ⟨i,j,ij,k,hk,l,ri,rj,fix⟩ := m
  let s : Position := fun t => if t=j then q t-k else if t=i then q t+k else q t
  have sj : s j=q j-k := by simp [s]
  have si : s i=q i+k := by simp [s,ij]
  have sf (t) (tj : t≠j) (ti : t≠i) : s t=q t := by simp [s,tj,ti]
  have ai := add i
  have aj := add j
  refine ⟨s,⟨j,i,ij.symm,k,hk,by omega,sj,si,sf⟩,?_⟩
  intro t
  by_cases a : t=i
  · subst t; omega
  by_cases c : t=j
  · subst t; omega
  rw [sf t c a,fix t a c,add t]

private theorem triMass {r p : Position} {i j : Fin 3} (ij : i ≠ j)
    (h : r i^2+r j^2 < p i^2+p j^2) (fix : ∀ t, t≠i → t≠j → r t=p t) :
    r 0^2+r 1^2+r 2^2 < p 0^2+p 1^2+p 2^2 := by
  fin_cases i <;> fin_cases j <;> simp at ij h <;>
    first | (rw [fix 0 (by decide) (by decide)]; omega)
          | (rw [fix 1 (by decide) (by decide)]; omega)
          | (rw [fix 2 (by decide) (by decide)]; omega)

private theorem massDec {p r : Position} (m : IsMove p r) :
    r 0^2+r 1^2+r 2^2 < p 0^2+p 1^2+p 2^2 := by
  obtain ⟨i,j,ij,k,hk,l,ri,rj,fix⟩ := m
  apply triMass ij _ fix
  have h : r i + k = p i := by omega
  have d : p j < r i := by omega
  rw [←h,rj]
  nlinarith [Nat.mul_lt_mul_of_pos_left d hk]

private theorem symGrundy {g : Position → ℕ} (hg : IsGrundy g)
    (R : Position → Position → Prop) (sym : ∀ p q, R p q → R q p)
    (sim : ∀ p q r, R p q → IsMove p r → ∃ s, IsMove q s ∧ R r s)
    {p q : Position} (rel : R p q) : g p = g q := by
  suffices all : ∀ n : ℕ, ∀ u v : Position, u 0^2+u 1^2+u 2^2=n → R u v → g u=g v from
    all _ p q rfl rel
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v eq a
    apply le_antisymm
    · apply (hg u).2
      intro r mr e
      obtain ⟨s,ms,a'⟩ := sim u v r a mr
      have same := ih _ ((massDec mr).trans_eq eq) r s rfl a'
      exact (hg v).1 s ms (same.symm.trans e)
    · apply (hg v).2
      intro s ms e
      obtain ⟨r,mr,a'⟩ := sim v u s (sym u v a) ms
      have same := ih _ ((massDec mr).trans_eq eq) r s rfl (sym _ _ a')
      exact (hg u).1 r mr (same.trans e)

theorem mirror {g : Position → ℕ} (hg : IsGrundy g) {p q : Position} {b : ℕ}
    (add : ∀ i, p i + q i = b) : g p = g q := by
  apply symGrundy hg (fun u v => ∀ i, u i+v i=b) _ _ add
  · exact fun u v h i => (Nat.add_comm _ _).trans (h i)
  · exact fun _ _ _ a m => moveMirror a m

theorem swapFirst {g : Position → ℕ} (hg : IsGrundy g) (a b c : ℕ) :
    g ![a,b,c]=g ![b,a,c] := by
  let σ := Equiv.swap (0 : Fin 3) 1
  have inv (i : Fin 3) : σ (σ i) = i := by simp [σ]
  refine symGrundy hg (fun u v => ∀ i, v (σ i) = u i) ?_ ?_ ?_
  · intro u v h i
    rw [← h (σ i), inv i]
  · intro u v r h m
    obtain ⟨i,j,ij,k,hk,l,ri,rj,fix⟩ := m
    let s : Position := fun t => r (σ t)
    have hs (t) : s (σ t) = r t := by simp only [s,inv]
    refine ⟨s,⟨σ i,σ j,σ.injective.ne ij,k,hk,?_,?_,?_,?_⟩,hs⟩
    · rwa [h,h]
    · rw [hs,h,ri]
    · rw [hs,h,rj]
    · intro t ti tj
      have ti' : σ t ≠ i := fun d => ti ((inv t).symm.trans (congrArg σ d))
      have tj' : σ t ≠ j := fun d => tj ((inv t).symm.trans (congrArg σ d))
      change r (σ t) = v t
      rw [fix _ ti' tj',← h,inv]
  · intro i
    fin_cases i <;> rfl

theorem splitOption {x : ℕ} {p : Position} (mv : IsMove ![0,0,x] p) :
    ∃ i, 0<i ∧ 2*i≤x ∧ (p=![0,i,x-i] ∨ p=![i,0,x-i]) := by
  obtain ⟨a,b,ne,i,pos,legal,da,db,eq⟩ := mv
  have cases : a=2 ∧ (b=0 ∨ b=1) := by
    fin_cases a <;> fin_cases b <;> simp at legal ne ⊢ <;> omega
  rcases cases with ⟨rfl,rfl|rfl⟩
  · have h := eq 1 (by decide) (by decide)
    refine ⟨i,pos,?_,.inr ?_⟩
    · simpa using legal
    funext t
    fin_cases t <;> simp_all
  have h := eq 0 (by decide) (by decide)
  refine ⟨i,pos,?_,.inl ?_⟩
  · simpa using legal
  funext t
  fin_cases t <;> simp_all

theorem toLong {g : Position → ℕ} (hg : IsGrundy g) {x i : ℕ}
    (a : 8≤i) (b : 2*i≤x) :
    g ![0,i,x-i] = g ![x-8,x-i-8,i-8] := by
  apply mirror hg (b:=x-8)
  intro j
  fin_cases j <;> simp <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a271620_R3_H2_R1.H2 := by
  intro long short g hg
  obtain ⟨n,u⟩ := long g hg
  obtain ⟨m,v⟩ := short g hg
  refine ⟨n+m+16,?_⟩
  intro x l high
  by_contra! stop
  have ok (i : ℕ) (p : 0<i) (b : 2*i≤x) : g ![0,i,x-i] ≠ 13 := by
    intro eq
    by_cases h : 8≤i
    · rw [toLong hg h b] at eq
      exact u x (by omega) (by omega) stop _ _ (by omega) eq
    obtain ⟨q,w,_,c⟩ := v x (by omega) (by omega) stop i p (by omega) eq.ge
    exact (hg _).1 q w (c.trans eq.symm)
  have lo : g ![0,0,x] ≤ 13 := by
    apply (hg _).2
    intro p pm
    obtain ⟨i,a,b,h | h⟩ := splitOption pm
    · rw [h]
      exact ok i a b
    rw [h, swapFirst hg]
    exact ok i a b
  omega


end OMA.R_oeis_a271620_R3_H2_R1_H2_R2
