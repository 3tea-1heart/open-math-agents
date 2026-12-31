import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Clear the denominator in each cut with one fractional block. The remaining
cut conditions range over finite subsets of the nine blocks. The cycle
fixes all but the fifteen edge counts between different block types.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (h : ℚ) (m : Sum (Fin 7) Bool → ℚ) (q : Sum (Fin 7) Bool → Sum (Fin 7) Bool → ℚ),
  (∀ i j,q i j=q j i) → (∀ i,q i i=0) →
  (∀ w : Sum (Fin 7) Bool → ℚ,(∀ j,0≤w j∧w j≤1) →
    (∀ j k,j≠k → (w j=0∨w j=1)∨(w k=0∨w k=1)) →
    h≤∑ j,m j*w j → 1<25*∑ j,∑ k,w j*w k*q j k) →
  (∀ I : Finset (Sum (Fin 7) Bool), h≤∑ j∈I,m j → 1<25*∑ j∈I,∑ k∈I,q j k) ∧
  (∀ (I : Finset (Sum (Fin 7) Bool)) k,k∉I → 0 < m k →
    (∑ j∈I,m j)≤h → h≤(∑ j∈I,m j)+m k →
    m k < 25*(m k*(∑ i∈I,∑ j∈I,q i j)+2*(h-∑ i∈I,m i)*(∑ i∈I,q i k)))

def H2 : Prop :=
  ∀ (h a b e : ℚ) (s u v : Fin 7 → ℚ),
  let m := Sum.elim s (fun k : Bool => if k then b else a)
  let t j := s j+s (j+2)+s (j+4)
  let q (x y : Sum (Fin 7) Bool) : ℚ :=
    match x,y with
    | .inl i,.inl j => if i+1=j∨j+1=i then s i*s j else 0
    | .inl i,.inr k | .inr k,.inl i => if k then v i else u i
    | .inr k,.inr l => if k=l then 0 else e
  13/27≤h → h≤1/2 → a<b → 200*b<69 → 93<500*a → 1<2*(a+b) → 8*(a+b)<5 →
  a+b+(∑ j,s j)=1 → (∀ j,0<s j) →
  197/1000<(∑ j,∑ k,q j k) → 9*(∑ j,∑ k,q j k)≤2 →
  3<500*(∑ j,s j*s (j+1)) → 250*(∑ j,s j*s (j+1))<11 →
  0≤e → e≤a*b → (∀ j,0≤u j ∧ 0≤v j) →
  (∀ j,u j ≤ s j*(h-b-s (j+1)-s (j-1))) →
  (∀ j,v j ≤ s j*(h-a-s (j+1)-s (j-1))) →
  (∀ j,a+t j<h) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<h) →
  (∃ i,(∀ j,t j≤t i) ∧ h≤b+t i) →
  (∀ I : Finset (Sum (Fin 7) Bool), h≤∑ j∈I,m j → 1<25*∑ j∈I,∑ k∈I,q j k) →
  (∀ (I : Finset (Sum (Fin 7) Bool)) k,k∉I → 0 < m k →
    (∑ j∈I,m j)≤h → h≤(∑ j∈I,m j)+m k →
    m k < 25*(m k*(∑ i∈I,∑ j∈I,q i j)+2*(h-∑ i∈I,m i)*(∑ i∈I,q i k))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h a b s q
  dsimp only
  intro hlo hhi hab hb ha hheavy hsum hpart hpos helo hehi hClo hChi hq hsym hAA hBB hAB
    hcycle hca hcb ht hpair htop hcuts
  have hd (i : Sum (Fin 7) Bool) : q i i = 0 := by
    cases i with
    | inl j =>
      rw [hcycle]
      have hn : j + 1 ≠ j := by fin_cases j <;> decide
      rw [if_neg (fun he => he.elim hn hn)]
    | inr k => cases k <;> assumption
  obtain ⟨hi, hf⟩ := h1 h _ q hsym hd hcuts
  have hnb (j : Fin 7) : s (j+1)+s (j-1)<h-b := by
    have hp := hpair (j+1) (j-1) (by fin_cases j <;> decide)
      (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    linarith
  have hca' (j : Fin 7) : q (Sum.inl j) (Sum.inr false) ≤ s j * (h-b-s (j+1)-s (j-1)) := by
    simpa only [max_eq_right (show 0 ≤ h-b-s (j+1)-s (j-1) by linarith [hnb j])] using hca j
  have hcb' (j : Fin 7) : q (Sum.inl j) (Sum.inr true) ≤ s j * (h-a-s (j+1)-s (j-1)) := by
    simpa only [max_eq_right (show 0 ≤ h-a-s (j+1)-s (j-1) by linarith [hnb j])] using hcb j
  have reconstruct (i j : Sum (Fin 7) Bool) :
      (match i,j with
      | .inl x,.inl y => if x+1=y∨y+1=x then s x*s y else 0
      | .inl x,.inr k | .inr k,.inl x =>
          if k then q (Sum.inl x) (Sum.inr true) else q (Sum.inl x) (Sum.inr false)
      | .inr k,.inr l => if k=l then 0 else q (Sum.inr false) (Sum.inr true)) = q i j := by
    cases i with
    | inl x =>
      cases j with
      | inl y => exact (hcycle x y).symm
      | inr k => cases k <;> rfl
    | inr k =>
      cases j with
      | inl x => cases k <;> exact hsym _ _
      | inr l =>
        cases k <;> cases l
        · exact hAA.symm
        · rfl
        · exact hsym _ _
        · exact hBB.symm
  specialize h2 h a b (q (Sum.inr false) (Sum.inr true)) s
    (fun j => q (Sum.inl j) (Sum.inr false)) (fun j => q (Sum.inl j) (Sum.inr true))
  dsimp only at h2
  simp only [reconstruct] at h2
  exact h2 hlo hhi hab hb ha hheavy hsum hpart hpos helo hehi hClo hChi
    (hq _ _) hAB (fun j => ⟨hq _ _,hq _ _⟩) hca' hcb' ht hpair htop hi hf

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
