import OMAReductions.R_oeis_a271620_R3_H2_R1

-- Reduction oeis-a271620.R3.H2.R1.H2.R1 of step oeis-a271620.R3.H2.R1.H2
-- Credit: @PeteZahut068

/-!
A test using only proper pairs of larger sum in three-pile Sharing Nim.

Take the two components of the label model separately. For each color
below 14 count operands t at most 6k used by a proper pair of sum above
6k. A pair contributes twice if both operands are counted. No diagonal
is queried by this statistic. The labels a, a+3r, 2a+3r are either all
multiples of three or all outside that class.

H1 is a local identity. Moving the cut past a proper pair removes its
two operands and makes its sum unavailable. These three contributions
cancel modulo three. For a diagonal only two labels are consumed. In a
block of six there is at most one exceptional event, at a label x or
2x with 3k < x ≤ 3k+3. The background increments are 1 and 2 in the
two components. H2 and H3 ask only for one residue eventually missing
from each corrected count. The two residues may be different.

Infinitely many events in one component would force its count to visit
all three residues arbitrarily late. The argument actually bounds all
exceptional labels, including isolated endpoints.
-/

open Finset OMA.S_oeis_a271620
open scoped Classical
namespace OMA.R_oeis_a271620_R3_H2_R1_H2_R1

/-- One block of the reverse count, in either component. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ b : Bool,
    let Q : ℕ → ℤ := fun k =>
      ((∑ c ∈ range 14, ∑ t ∈ range (6*k+1),
        if (if b then t%3=0 else t%3≠0) ∧
          (∃ a r : ℕ, 0<r ∧ 6*k<2*a+3*r ∧ (t=a ∨ t=a+3*r) ∧ g ![0,r,a+2*r]=c)
        then (1:ℤ) else 0) - (if b then 1 else 2)*(k:ℤ)) % 3
    ∀ k : ℕ, 35≤k →
      Q (k+1) = (Q k + if ∃ x : ℕ, 3*k<x ∧ x≤3*k+3 ∧
         (if b then x%3=0 else x%3≠0) ∧ (14≤g ![0,0,x] ∨ 14≤g ![0,0,2*x])
         then 1 else 0) % 3

/-- The component on multiples of three. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    let Q : ℕ → ℤ := fun k =>
      ((∑ c ∈ range 14, ∑ t ∈ range (6*k+1),
        if (t%3=0) ∧
          (∃ a r : ℕ, 0<r ∧ 6*k<2*a+3*r ∧ (t=a ∨ t=a+3*r) ∧ g ![0,r,a+2*r]=c)
        then (1:ℤ) else 0) - 1*(k:ℤ)) % 3
    ∃ v : ℤ, 0≤v ∧ v<3 ∧ ∃ N : ℕ, ∀ k≥N, Q k≠v

/-- The component on the two other residue classes. -/
def H3 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    let Q : ℕ → ℤ := fun k =>
      ((∑ c ∈ range 14, ∑ t ∈ range (6*k+1),
        if (t%3≠0) ∧
          (∃ a r : ℕ, 0<r ∧ 6*k<2*a+3*r ∧ (t=a ∨ t=a+3*r) ∧ g ![0,r,a+2*r]=c)
        then (1:ℤ) else 0) - 2*(k:ℤ)) % 3
    ∃ v : ℤ, 0≤v ∧ v<3 ∧ ∃ N : ℕ, ∀ k≥N, Q k≠v

theorem finiteEvents (q : ℕ → ℤ) (E : ℕ → Prop) [DecidablePred E]
    (step : ∀ k : ℕ, 35≤k → q (k+1)=(q k + if E k then 1 else 0)%3)
    (miss : ∃ v : ℤ, 0≤v ∧ v<3 ∧ ∃ N : ℕ, ∀ k≥N, q k≠v) :
    ∃ N, ∀ k≥N, ¬E k := by
  obtain ⟨v,lo,hi,N,no⟩ := miss
  by_contra! unbounded
  have jump (a : ℕ) (ha : 35≤a) : ∃ b, a<b ∧ q b=(q a+1)%3 := by
    let t := Nat.find (unbounded a)
    have p : a≤t ∧ E t := Nat.find_spec (unbounded a)
    have fixed : ∀ m≥a, m≤t → (q m)%3=(q a)%3 := by
      intro m am
      induction m,am using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ m h ih =>
        intro l
        have ne : ¬E m := by
          intro e
          have : t≤m := Nat.find_min' (unbounded a) ⟨h,e⟩
          omega
        rw [step m (by omega),if_neg ne]
        have := ih (by omega)
        omega
    have w := fixed t p.1 le_rfl
    refine ⟨t+1,by omega,?_⟩
    rw [step t (by omega),if_pos p.2]
    omega
  obtain ⟨a,l,u⟩ := jump (N+35) (by omega)
  obtain ⟨b,m,w⟩ := jump a (by omega)
  obtain ⟨c,r,z⟩ := jump b (by omega)
  have ha := no a (by omega)
  have hb := no b (by omega)
  have hc := no c (by omega)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a271620_R3_H2_R1.H2 := by
  intro law multiples others g hg
  obtain ⟨n,u⟩ := finiteEvents _ _ (law g hg true) (multiples g hg)
  obtain ⟨m,v⟩ := finiteEvents _ _ (law g hg false) (others g hg)
  refine ⟨3*(n+m)+1,?_⟩
  intro x l e
  let k := (x-1)/3
  have r : 3*k<x ∧ x≤3*k+3 ∧ n≤k ∧ m≤k := by unfold k;omega
  by_cases c : x%3=0
  · exact (u k r.2.2.1 ⟨x,r.1,r.2.1,by simpa using c,.inl e⟩).elim
  exact (v k r.2.2.2 ⟨x,r.1,r.2.1,by simpa using c,.inl e⟩).elim

end OMA.R_oeis_a271620_R3_H2_R1_H2_R1
