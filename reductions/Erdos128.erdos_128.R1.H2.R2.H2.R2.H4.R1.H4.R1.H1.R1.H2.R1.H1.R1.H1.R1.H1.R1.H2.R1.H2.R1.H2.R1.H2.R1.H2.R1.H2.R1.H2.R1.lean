import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Increase the cut mass to the lesser of one half and the mass of the
larger block together with a maximum independent cycle triple. Rotate
the cycle so that the triple occupies positions 0, 2, and 4. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {α : Type} (h H : ℚ) (m : α → ℚ) (q : α → α → ℚ),
  h ≤ H → (∀ i j, 0 ≤ q i j) →
  (∀ I : Finset α, h ≤ ∑ j ∈ I,m j → 1 < 25*∑ j ∈ I,∑ k ∈ I,q j k) →
  (∀ (I : Finset α) k,k ∉ I → 0 < m k → (∑ j ∈ I,m j) ≤ h → h ≤ (∑ j ∈ I,m j)+m k →
    m k < 25*(m k*(∑ i ∈ I,∑ j ∈ I,q i j)+2*(h-∑ j ∈ I,m j)*(∑ i ∈ I,q i k))) →
  ∀ (I : Finset α) k,k ∉ I → 0 < m k → (∑ j ∈ I,m j) ≤ H → H ≤ (∑ j ∈ I,m j)+m k →
    m k < 25*(m k*(∑ i ∈ I,∑ j ∈ I,q i j)+2*(H-∑ j ∈ I,m j)*(∑ i ∈ I,q i k))

def H2 : Prop :=
  ∀ (a b e : ℚ) (s u v : Fin 7 → ℚ),
  let m := Sum.elim s (fun k : Bool => if k then b else a)
  let t j := s j+s (j+2)+s (j+4)
  let h := min (1/2) (b+t 0)
  let E := ∑ j,s j*s (j+1)
  let D := E+e+(∑ j,u j)+(∑ j,v j)
  let q (x y : Sum (Fin 7) Bool) : ℚ :=
    match x,y with
    | .inl j,.inl k => if j+1 = k ∨ k+1 = j then s j*s k else 0
    | .inl j,.inr k | .inr k,.inl j => if k then v j else u j
    | .inr k,.inr l => if k = l then 0 else e
  13/27 ≤ h → a < b → 200*b < 69 → 93 < 500*a → 1 < 2*(a+b) → 8*(a+b) < 5 →
  a+b+(∑ j,s j) = 1 → (∀ j,0 < s j) →
  197/2000 < D → 9*D ≤ 1 → 3 < 500*E → 250*E < 11 →
  0 ≤ e → e ≤ a*b → a < 50*(h-b)*e → b < 50*(h-a)*e →
  (∀ j,0 ≤ u j ∧ 0 ≤ v j) →
  (∀ j,u j ≤ s j*(h-b-s (j+1)-s (j-1))) →
  (∀ j,v j ≤ s j*(h-a-s (j+1)-s (j-1))) →
  (∀ j,a+t j < h) →
  (∀ j k : Fin 7,j ≠ k → j+1 ≠ k → k+1 ≠ j → b+s j+s k < h) →
  (∀ j,t j ≤ t 0) →
  1 < 50*(v 0+v 2+v 4) →
  1 < 50*(v 1+v 3+v 5+v 6+s 5*s 6) →
  (b+t 0 ≤ 1/2 → 1 < 50*(u 1+u 3+u 5+u 6+s 5*s 6)) →
  (∀ I : Finset (Sum (Fin 7) Bool), h ≤ ∑ j ∈ I,m j → 1 < 25*∑ j ∈ I,∑ k ∈ I,q j k) →
  (∀ (I : Finset (Sum (Fin 7) Bool)) k,k ∉ I → 0 < m k →
    (∑ j ∈ I,m j) ≤ h → h ≤ (∑ j ∈ I,m j)+m k →
    m k < 25*(m k*(∑ i ∈ I,∑ j ∈ I,q i j)+2*(h-∑ j ∈ I,m j)*(∑ i ∈ I,q i k))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro liftCut solve h a b e s u v
  dsimp only
  intro hlo hhi hab hb ha hheavy hsum hmass hs elo ehi clo chi en ecap uvn
    uc vc tri pair top whole frac
  obtain ⟨i, greatest, cover⟩ := top
  let H : ℚ := min (1/2) (b+(s i+s (i+2)+s (i+4)))
  have hh : h ≤ H := le_min hhi cover
  have Hhi : H ≤ 1/2 := min_le_left _ _
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := a0.trans hab
  have aH : a ≤ H := (le_of_lt (by linarith : a < h)).trans hh
  have bH : b ≤ H := (le_of_lt (by linarith : b < h)).trans hh
  have abH : H ≤ a+b := Hhi.trans (by linarith)
  let m := Sum.elim s (fun k : Bool => if k then b else a)
  let q (x y : Sum (Fin 7) Bool) : ℚ :=
    match x,y with
    | .inl j,.inl k => if j+1 = k ∨ k+1 = j then s j*s k else 0
    | .inl j,.inr k | .inr k,.inl j => if k then v j else u j
    | .inr k,.inr l => if k = l then 0 else e
  have qn (x y : Sum (Fin 7) Bool) : 0 ≤ q x y := by
    cases x with
    | inl j =>
      cases y with
      | inl k =>
        change 0 ≤ (if j+1 = k ∨ k+1 = j then s j*s k else 0)
        split
        · exact mul_nonneg (hs j).le (hs k).le
        · exact le_rfl
      | inr k => cases k; exact (uvn j).1; exact (uvn j).2
    | inr k =>
      cases y with
      | inl j => cases k; exact (uvn j).1; exact (uvn j).2
      | inr l => cases k <;> cases l <;> first | exact le_rfl | exact en
  have wH (I : Finset (Sum (Fin 7) Bool)) (hi : H ≤ ∑ j ∈ I,m j) :
      1 < 25*∑ j ∈ I,∑ k ∈ I,q j k := whole I (hh.trans hi)
  have fH := liftCut h H m q hh qn whole frac
  have fA := fH {Sum.inr true} (Sum.inr false) (by simp) a0 (by simpa [m] using bH)
    (by simpa [m, add_comm] using abH)
  have fB := fH {Sum.inr false} (Sum.inr true) (by simp) b0 (by simpa [m] using aH)
    (by simpa [m] using abH)
  simp [m, q] at fA fB
  have density :
      (∑ j,∑ k,q j k) = 2*((∑ j,s j*s (j+1))+e+(∑ j,u j)+(∑ j,v j)) := by
    have f0 : (0 : Fin 7) + 1 = 1 := by decide
    have f1 : (1 : Fin 7) + 1 = 2 := by decide
    have f2 : (2 : Fin 7) + 1 = 3 := by decide
    have f3 : (3 : Fin 7) + 1 = 4 := by decide
    have f4 : (4 : Fin 7) + 1 = 5 := by decide
    have f5 : (5 : Fin 7) + 1 = 6 := by decide
    have f6 : (6 : Fin 7) + 1 = 0 := by decide
    norm_num [q, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_seven,
      f0, f1, f2, f3, f4, f5, f6]
    simp (disch := decide) only [if_neg]
    ring
  change 197/1000 < (∑ j,∑ k,q j k) at elo
  change 9*(∑ j,∑ k,q j k) ≤ 2 at ehi
  rw [density] at elo ehi
  let rot : Fin 7 ≃ Fin 7 := Equiv.addRight i
  let perm : Sum (Fin 7) Bool ≃ Sum (Fin 7) Bool := rot.sumCongr (Equiv.refl Bool)
  let S := s ∘ rot
  let U := u ∘ rot
  let V := v ∘ rot
  have rotZero : rot 0 = i := by simp [rot]
  have rotAdd (j k : Fin 7) : rot (j+k) = rot j+k := by
    change j+k+i = j+i+k
    ac_rfl
  have rotSub (j k : Fin 7) : rot (j-k) = rot j-k := by
    simpa only [sub_eq_add_neg] using rotAdd j (-k)
  have Ssum : (∑ j,S j) = ∑ j,s j := Equiv.sum_comp rot s
  have Usum : (∑ j,U j) = ∑ j,u j := Equiv.sum_comp rot u
  have Vsum : (∑ j,V j) = ∑ j,v j := Equiv.sum_comp rot v
  have Esum : (∑ j,S j*S (j+1)) = ∑ j,s j*s (j+1) := by
    simp only [S, Function.comp_apply, rotAdd]
    exact Equiv.sum_comp rot (fun j => s j*s (j+1))
  have hrotate : min (1/2) (b+(S 0+S (0+2)+S (0+4))) = H := by
    simp only [S, Function.comp_apply, rotAdd, rotZero, H]
  let m' := Sum.elim S (fun k : Bool => if k then b else a)
  let q' (x y : Sum (Fin 7) Bool) : ℚ :=
    match x,y with
    | .inl j,.inl k => if j+1 = k ∨ k+1 = j then S j*S k else 0
    | .inl j,.inr k | .inr k,.inl j => if k then V j else U j
    | .inr k,.inr l => if k = l then 0 else e
  have mperm (x : Sum (Fin 7) Bool) : m (perm x) = m' x := by
    cases x <;> rfl
  have qperm (x y : Sum (Fin 7) Bool) : q (perm x) (perm y) = q' x y := by
    cases x with
    | inl j =>
      cases y with
      | inl k =>
        change (if rot j+1 = rot k ∨ rot k+1 = rot j then s (rot j)*s (rot k) else 0) =
          (if j+1 = k ∨ k+1 = j then s (rot j)*s (rot k) else 0)
        rw [← rotAdd j 1, ← rotAdd k 1]
        simp only [Equiv.apply_eq_iff_eq]
      | inr k => rfl
    | inr j => cases y <;> rfl
  have whole' (I : Finset (Sum (Fin 7) Bool)) (hi : H ≤ ∑ j∈I,m' j) :
      1 < 25*∑ j∈I,∑ k∈I,q' j k := by
    have hm : H ≤ ∑ j ∈ I.map perm.toEmbedding,m j := by
      simpa only [Finset.sum_map, Equiv.toEmbedding_apply, mperm] using hi
    simpa only [Finset.sum_map, Equiv.toEmbedding_apply, qperm] using wH _ hm
  have frac' (I : Finset (Sum (Fin 7) Bool)) k (hk : k ∉ I) (hm : 0 < m' k)
      (lo : (∑ j∈I,m' j) ≤ H) (hi : H ≤ (∑ j∈I,m' j)+m' k) :
      m' k < 25*(m' k*(∑ x∈I,∑ y∈I,q' x y)+2*(H-∑ j∈I,m' j)*(∑ x∈I,q' x k)) := by
    have notMem : perm k ∉ I.map perm.toEmbedding :=
      fun hmem => hk ((Finset.mem_map' perm.toEmbedding).1 hmem)
    have f := fH (I.map perm.toEmbedding) (perm k) notMem
      (by simpa only [mperm] using hm)
      (by simpa only [Finset.sum_map, Equiv.toEmbedding_apply, mperm] using lo)
      (by simpa only [Finset.sum_map, Equiv.toEmbedding_apply, mperm] using hi)
    simpa only [Finset.sum_map, Equiv.toEmbedding_apply, mperm, qperm] using f
  have allMass : a+b+(∑ j,S j)=1 := by rw [Ssum]; exact hmass
  have mass7 := allMass
  simp only [Fin.sum_univ_seven] at mass7
  have htop : H ≤ b+(S 0+S 2+S 4) := by
    rw [← hrotate]
    exact min_le_right _ _
  have tA : a+(S 0+S 2+S 4) < H := by
    simpa [S, rot, add_comm] using (tri i).trans_le hh
  have btop : 1 < 50*(V 0+V 2+V 4) := by
    have w := whole' {Sum.inr true, Sum.inl 0, Sum.inl 2, Sum.inl 4}
      (by simp (disch := decide) [m', Finset.sum_insert]; linarith only [htop])
    simp (disch := decide) [q', Finset.sum_insert] at w
    linarith only [w]
  have bcomp : 1 < 50*(V 1+V 3+V 5+V 6+S 5*S 6) := by
    have w := whole' {Sum.inr true, Sum.inl 1, Sum.inl 3, Sum.inl 5, Sum.inl 6}
      (by simp (disch := decide) [m', Finset.sum_insert]; linarith only [tA, mass7, Hhi])
    simp (disch := decide) [q', Finset.sum_insert] at w
    linarith only [w]
  have acomp (ht : b+(S 0+S 2+S 4) ≤ 1/2) : 1 < 50*(U 1+U 3+U 5+U 6+S 5*S 6) := by
    have w := whole' {Sum.inr false, Sum.inl 1, Sum.inl 3, Sum.inl 5, Sum.inl 6}
      (by simp (disch := decide) [m', Finset.sum_insert]; linarith only [mass7, ht, Hhi])
    simp (disch := decide) [q', Finset.sum_insert] at w
    linarith only [w]
  specialize solve a b e S U V
  dsimp only at solve
  rw [hrotate, Ssum, Esum, Usum, Vsum] at solve
  refine solve (hlo.trans hh) hab hb ha hheavy hsum hmass (fun j => hs (rot j))
    (by linarith only [elo]) (by linarith only [ehi]) clo chi en ecap
    (by linarith only [fA]) (by linarith only [fB]) (fun j => uvn (rot j))
    ?_ ?_ ?_ ?_ ?_ btop bcomp acomp whole' frac'
  · intro j
    simp only [S, U, Function.comp_apply, rotAdd, rotSub]
    refine (uc (rot j)).trans (mul_le_mul_of_nonneg_left ?_ (hs (rot j)).le)
    linarith only [hh]
  · intro j
    simp only [S, V, Function.comp_apply, rotAdd, rotSub]
    refine (vc (rot j)).trans (mul_le_mul_of_nonneg_left ?_ (hs (rot j)).le)
    linarith only [hh]
  · intro j
    simpa only [S, Function.comp_apply, rotAdd] using (tri (rot j)).trans_le hh
  · intro j k hjk hforw hback
    have hf : rot j+1 ≠ rot k := by rw [← rotAdd]; exact fun eq => hforw (rot.injective eq)
    have hb' : rot k+1 ≠ rot j := by rw [← rotAdd]; exact fun eq => hback (rot.injective eq)
    exact (pair (rot j) (rot k) (fun eq => hjk (rot.injective eq)) hf hb').trans_le hh
  · intro j
    simpa only [S, Function.comp_apply, rotAdd, rotZero] using greatest (rot j)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
