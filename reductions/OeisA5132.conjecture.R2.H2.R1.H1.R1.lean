import OMAReductions.R_OeisA5132_conjecture_R2_H2_R1

-- Credit: @kumagi
/-!
A slope-four obstruction for Recamán's sequence.

Group contacts a(t) = t+1+m+3i by E = t+2i. After the low offsets have
been filled, a late contact descends within the group or forces a point
on a second line. In particular no assumptions on freshness of the high
interval between the contact and the prospective landing are needed.

Background on alternating runs and the reported gaps:
https://benchaffin.com/recaman/recaman.html and https://oeis.org/A005132
-/

namespace OMA.R_OeisA5132_conjecture_R2_H2_R1_H1_R1
open OeisA5132 Finset
open OMA.R_OeisA5132_conjecture_R2_H2_R1
open scoped Classical

/-- A double rise out of a descent forces a third rise. The subtraction
would land exactly on the value at time t−1. -/
lemma rebound (t : ℕ) (prev : a (t-1) = a t + t) (ht : 0 < t)
    (rise : a (t+2) = a t+2*t+3) : a (t+3) = a t+3*t+6 := by
  rw [step (t+2)]
  split
  · next h => exact (h.2 ⟨t-1, by omega, by omega⟩).elim
  · omega

/-- If the low candidate is old, a descending contact either advances
in the same group or gives a slope-four point three ticks later. -/
lemma descent (m t i : ℕ) (h : a t = t+1+m+3*i)
    (prev : a (t-1) = a t+t) (ht : 0 < t) (old : ∃ j ≤ t, a j = m+3*i) :
    (a (t+2)+1 = a t ∧ a (t+1) = a (t+2)+(t+2)) ∨ a (t+3) = 4*t+7+m+3*i := by
  have up : a (t+1) = a t + (t+1) := by
    rw [step t, if_neg]
    intro hs
    exact hs.2 (by rw [show a t - (t+1) = m+3*i by omega]; exact old)
  have r := step (t+1)
  rw [show t+1+1 = t+2 by omega] at r
  split at r
  · left; constructor <;> omega
  · right
    rw [rebound t prev ht (by omega)]
    omega

private lemma first_index {v j : ℕ} (eq : a j = v) (first : ¬∃ k < j, a k = v) :
    sInf {n | a n = v} = j := by
  have hj : j ∈ {n | a n = v} := eq
  exact le_antisymm (Nat.sInf_le hj) (le_of_not_gt fun lt =>
    first ⟨_, lt, Nat.sInf_mem ⟨j,hj⟩⟩)

/-- A group E = t+2i without a hit by E+1 consumes either a first visit
to one low value, or a distinct time u with a slope-four contact.
The second low residue allows the starting contact to come from below. -/
theorem obstruction {m L t i : ℕ} (hm : 0 < m) (large : m+3*i+2 ≤ L)
    (late : L+2 ≤ t) (contact : a t = t+1+m+3*i)
    (miss : ¬∃ j ≤ t+2*i+1, a j = m) :
    (∃ k b : ℕ, 1 ≤ k ∧ k ≤ i ∧ b ≤ 1 ∧
      (¬∃ j ≤ L, a j = m+3*k+b) ∧
      sInf {n | a n = m+3*k+b} + 2*k + 2*b = t+2*i+1) ∨
    (∃ u k : ℕ, L+5 ≤ u ∧ u ≤ t+2*i+1 ∧ 1 ≤ k ∧ k ≤ i ∧
      a u+5 = 4*u+m+3*k ∧ u+2*k = t+2*i+3) := by
  induction i generalizing t with
  | zero =>
    exact (miss (by simpa using hit_by (t := t) hm (by simpa using contact))).elim
  | succ i ih =>
    by_cases prev : a (t-1) = a t + t
    · by_cases old : ∃ j ≤ t, a j = m+3*(i+1)
      · rcases descent m t (i+1) contact prev (by omega) old with next | high
        · have con : a (t+2) = t+2+1+m+3*i := by omega
          have h := ih (t := t+2) (by omega) (by omega) con (by
            rw [show t+2+2*i+1 = t+2*(i+1)+1 by omega]; exact miss)
          rcases h with ⟨k,b,hk,hki,hb,absent,e⟩ | ⟨u,k,lo,hi,hk,hki,e,clock⟩
          · exact Or.inl ⟨k,b,hk,by omega,hb,absent,by omega⟩
          · exact Or.inr ⟨u,k,lo,by omega,hk,by omega,e,by omega⟩
        · exact Or.inr ⟨t+3,i+1,by omega,by omega,by omega,le_rfl,by omega,by omega⟩
      · have low : a (t+1) = m+3*(i+1) := by
          have sub : a t-(t+1) = m+3*(i+1) := by omega
          rw [step t, if_pos ⟨by omega, by rw [sub]; exact old⟩, sub]
        refine Or.inl ⟨i+1,0,by omega,le_rfl,by decide,?_,?_⟩
        · rintro ⟨j,hj,e⟩
          exact old ⟨j,by omega,e⟩
        · rw [first_index (v := m+3*(i+1)+0) low (by
            rintro ⟨j,hj,e⟩; exact old ⟨j,by omega,e⟩)]
          omega
    · have eq : a (t-1) = m+3*(i+1)+1 := by
        have r := step (t-1)
        rw [show t-1+1 = t by omega] at r
        split at r <;> omega
      have first : ¬∃ j < t-1, a j = m+3*(i+1)+1 := by
        have r := step (t-2)
        rw [show t-2+1 = t-1 by omega] at r
        split at r
        · next h =>
            rintro ⟨j,hj,e⟩
            exact h.2 ⟨j,by omega,by omega⟩
        · omega
      refine Or.inl ⟨i+1,1,by omega,le_rfl,le_rfl,?_,?_⟩
      · rintro ⟨j,hj,e⟩; exact first ⟨j,by omega,e⟩
      · rw [first_index eq first]; omega

/-- A finite discrepancy inequality, with no disjointness assumption on
the time intervals traversed from different contacts. -/
theorem strip_bound {m L K B T : ℕ} (hm : 0 < m) (large : m+3*K+2 ≤ L)
    (covered : ∀ i : ℕ, 1 ≤ i → i ≤ B → ∀ b : ℕ, b ≤ 1 → ∃ j ≤ L, a j = m+3*i+b)
    (miss : ¬∃ j ≤ T+1, a j = m)
    (s : Finset ℕ) (starts : ∀ E ∈ s, E ≤ T ∧ ∃ t i : ℕ,
      L+2 ≤ t ∧ 1 ≤ i ∧ i ≤ K ∧ E = t+2*i ∧ a t = t+1+m+3*i) :
    s.card ≤ (((Icc (B+1) K) ×ˢ (Icc 0 1)).filter
        (fun p : ℕ × ℕ => ¬∃ j ≤ L, a j = m+3*p.1+p.2)).card +
      ((Icc (L+5) (T+1)).filter
        (fun u => ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ a u+5 = 4*u+m+3*k)).card := by
  let holes := ((Icc (B+1) K) ×ˢ (Icc 0 1)).filter
    (fun p : ℕ × ℕ => ¬∃ j ≤ L, a j = m+3*p.1+p.2)
  let peaks := (Icc (L+5) (T+1)).filter
    (fun u => ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ a u+5 = 4*u+m+3*k)
  let lowEnd := fun p : ℕ × ℕ =>
    sInf {n | a n = m+3*p.1+p.2} + 2*p.1 + 2*p.2 - 1
  let highEnd := fun u : ℕ => u + 2*((a u+5-(4*u+m))/3) - 3
  have sub : s ⊆ holes.image lowEnd ∪ peaks.image highEnd := by
    intro E hE
    obtain ⟨bound,t,i,late,_,hi,rfl,contact⟩ := starts E hE
    have absent : ¬∃ j ≤ t+2*i+1, a j = m := by
      rintro ⟨j,hj,e⟩; exact miss ⟨j,by omega,e⟩
    rcases obstruction hm (by omega) late contact absent with
      ⟨k,b,hk,hki,hb,unseen,clock⟩ | ⟨u,k,lo,up,hk,hki,point,clock⟩
    · have small : B < k := lt_of_not_ge fun h => unseen (covered k hk h b hb)
      apply mem_union_left
      refine mem_image.mpr ⟨(k,b), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨small,hki.trans hi⟩, mem_Icc.mpr ⟨Nat.zero_le _,hb⟩⟩, unseen⟩, ?_⟩
      dsimp [lowEnd]
      omega
    · apply mem_union_right
      refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,
        k,hk,hki.trans hi,point⟩,?_⟩
      dsimp [highEnd]
      omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- A bounded prefix certificate. The cutoff is the first time by which
the 128 low values in these two progressions are all seen in a direct
numerical replay. Only coverage is requested here, not minimality. -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 64 → ∀ b : ℕ, b ≤ 1 →
    ∃ j ≤ 9796814, a j = 852655+3*i+b

/-- A surplus of distinct projected times in the slope-one strip over
the slope-four count and the residual holes. For K at most 64 the
first count on the left vanishes. No high-value mask is prescribed. -/
def H2 : Prop :=
  ∃ L K T : ℕ, 9796814 ≤ L ∧ 852655+3*K+2 ≤ L ∧ ∃ s : Finset ℕ,
    (((Icc 65 K) ×ˢ (Icc 0 1)).filter
        (fun p : ℕ × ℕ => ¬∃ j ≤ L, a j = 852655+3*p.1+p.2)).card +
      ((Icc (L+5) (T+1)).filter
        (fun u => ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ a u+5 = 4*u+852655+3*k)).card < s.card ∧
    ∀ E ∈ s, E ≤ T ∧ ∃ t i : ℕ,
      L+2 ≤ t ∧ 1 ≤ i ∧ i ≤ K ∧ E = t+2*i ∧ a t = t+1+852655+3*i

theorem main : H1 → H2 → OMA.R_OeisA5132_conjecture_R2_H2_R1.H1 := by
  rintro covered ⟨L,K,T,hL,large,s,surplus,starts⟩
  have old : ∀ i : ℕ, 1 ≤ i → i ≤ 64 → ∀ b : ℕ, b ≤ 1 →
      ∃ j ≤ L, a j = 852655+3*i+b := by
    intro i hi hi' b hb
    obtain ⟨j,hj,e⟩ := covered i hi hi' b hb
    exact ⟨j,hj.trans hL,e⟩
  by_contra absent
  have miss : ¬∃ j ≤ T+1, a j = 852655 := by
    rintro ⟨j,_,e⟩; exact absent ⟨j,e⟩
  exact (not_lt_of_ge (strip_bound (by decide) large old miss s starts)) surplus

end OMA.R_OeisA5132_conjecture_R2_H2_R1_H1_R1
