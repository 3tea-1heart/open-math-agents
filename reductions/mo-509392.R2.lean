import OMAStatements.S_mo_509392

namespace OMA.R_mo_509392_R2
open OMA.S_mo_509392
open scoped Classical

/-- Boards having a macroscopic locally dense occupied region. -/
def H1 : Prop :=
  let rich := fun (n : ℕ) (m : Cell→Cell) (z : ℤ×ℤ) (k : ℕ) =>
    ∃ S : Finset Cell,
      let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
      (∀p∈X,max |p.1-z.1| |p.2-z.2|≤((16*k+1:ℕ):ℤ)) ∧
      (∀p∈S,onBoard n p ∧ m p≠p ∧ m p∈S) ∧
      k^2≤32768*S.card ∧
      (X.filter fun p => (p.1-1,p.2)∉X).card+
      (X.filter fun p => (p.1+1,p.2)∉X).card+
      ((X.filter fun p => (p.1,p.2-1)∉X).card+
       (X.filter fun p => (p.1,p.2+1)∉X).card)≤50000000*k
  ∀ M : ℤ,10^15≤M → ∃ A N : ℕ,∀ (n : ℕ) (m : Cell→Cell),
    N≤n → packing n m → ∀ (z : ℤ×ℤ) (k : ℕ),
    0<k → rich n m z k → (n:ℤ)≤1024*M*(k:ℤ) →
    ∃ P : List Cell,respectingPath n m P ∧ n^2≤A*P.length

/-- The complementary case, with the threshold fixed before the board. -/
def H2 : Prop :=
  let rich := fun (n : ℕ) (m : Cell→Cell) (z : ℤ×ℤ) (k : ℕ) =>
    ∃ S : Finset Cell,
      let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
      (∀p∈X,max |p.1-z.1| |p.2-z.2|≤((16*k+1:ℕ):ℤ)) ∧
      (∀p∈S,onBoard n p ∧ m p≠p ∧ m p∈S) ∧
      k^2≤32768*S.card ∧
      (X.filter fun p => (p.1-1,p.2)∉X).card+
      (X.filter fun p => (p.1+1,p.2)∉X).card+
      ((X.filter fun p => (p.1,p.2-1)∉X).card+
       (X.filter fun p => (p.1,p.2+1)∉X).card)≤50000000*k
  ∃ M : ℤ,10^15≤M ∧ ∃ A N : ℕ,∀(n : ℕ) (m : Cell→Cell),
    N≤n → packing n m →
    (∀ z k,0<k → rich n m z k → 1024*M*(k:ℤ)<(n:ℤ)) →
    ∃ P : List Cell,respectingPath n m P ∧ n^2≤A*P.length

theorem main : H1 → H2 → type_of% @OMA.S_mo_509392.main := by
  intro h1 h2
  unfold H2 at h2
  obtain ⟨M,hM,B,N,g⟩ := h2
  unfold H1 at h1
  obtain ⟨A,J,f⟩ := h1 M hM
  refine ⟨A+B+1,by omega,max N J,?_⟩
  intro n hn m pm
  -- The two hypotheses use exactly the same predicate and scale threshold.
  by_cases small : ∀(z : ℤ×ℤ)(k : ℕ),0<k →
      (∃ S : Finset Cell,
        let X := S.image (fun p : Cell => ((p.1:ℤ),(p.2:ℤ)))
        (∀p∈X,max |p.1-z.1| |p.2-z.2|≤((16*k+1:ℕ):ℤ)) ∧
        (∀p∈S,onBoard n p ∧ m p≠p ∧ m p∈S) ∧
        k^2≤32768*S.card ∧
        (X.filter fun p => (p.1-1,p.2)∉X).card+
        (X.filter fun p => (p.1+1,p.2)∉X).card+
        ((X.filter fun p => (p.1,p.2-1)∉X).card+
         (X.filter fun p => (p.1,p.2+1)∉X).card)≤50000000*k) →
        1024*M*(k:ℤ)<(n:ℤ)
  · obtain ⟨P,ok,cost⟩ := g n m ((le_max_left N J).trans hn) pm small
    exact ⟨P,ok,cost.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · push_neg at small
    obtain ⟨z,k,pos,hr,sz⟩ := small
    obtain ⟨P,ok,cost⟩ := f n m ((le_max_right N J).trans hn) pm z k pos hr sz
    exact ⟨P,ok,cost.trans (Nat.mul_le_mul_right _ (by omega))⟩

end OMA.R_mo_509392_R2
