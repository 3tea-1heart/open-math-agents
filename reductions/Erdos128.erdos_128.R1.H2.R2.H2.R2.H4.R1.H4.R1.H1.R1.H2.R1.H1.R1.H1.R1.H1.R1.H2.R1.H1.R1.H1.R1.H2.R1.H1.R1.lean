import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! Normalize the total mass to one and split the four bands by their bound on the
maximum independent triple. In each band only one cycle class needs to be split. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

private lemma oneSplit (x : Fin 7 → ℚ) (c : ℚ)
    (hx : ∀ i, 0 < x i)
    (h : ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤
        c * (∑ i, x i * x (i+1))) :
    ∃ v : Fin 7 → ℚ, (∀ i, 0 ≤ v i ∧ v i ≤ x i) ∧ (∑ i,v i) = 1/2 ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤
        c * (∑ i, x i * x (i+1)) := by
  obtain ⟨p,a,hp,hA,hAx,hcost⟩ := h
  let z (i : Fin 7) : ℚ := if a i then x i else 0
  let A := ∑ i,z i
  change A ≤ 1/2 at hA
  change 1/2 ≤ A + x p at hAx
  let v (i : Fin 7) := if i = p then 1/2-A else z i
  refine ⟨v, ?_, ?_, hcost⟩
  · intro i
    by_cases hi : i = p
    · subst i
      simp only [v, if_pos rfl]
      constructor <;> linarith only [hA,hAx]
    · simp only [v, if_neg hi, z]
      split_ifs
      · exact ⟨(hx i).le, le_rfl⟩
      · exact ⟨le_rfl, (hx i).le⟩
  · have hv (i : Fin 7) :
        v i = (if i = p then 1/2-A else 0) + z i := by
      by_cases hi : i = p
      · subst i
        simp [v,z,hp]
      · simp [v,hi]
    simp only [hv,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    change 1/2-A+A = 1/2
    ring

private lemma reflectSum (k : Fin 7) (f : Fin 7 → ℚ) :
    (∑ i, f (k-i)) = ∑ i,f i := by
  let e : Fin 7 ≃ Fin 7 :=
    ⟨fun i => k-i, fun i => k-i, fun i => sub_sub_cancel _ _, fun i => sub_sub_cancel _ _⟩
  exact Equiv.sum_comp e f

private lemma reflectEdges (x v : Fin 7 → ℚ) :
    (∑ i, (v (4-i)*v (4-(i+1)) +
      (x (4-i)-v (4-i))*(x (4-(i+1))-v (4-(i+1))))) =
      ∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1))) := by
  rw [← reflectSum 3 (fun i => v i*v (i+1)+(x i-v i)*(x (i+1)-v (i+1)))]
  apply sum_congr rfl
  intro i _
  have h₁ : (4 : Fin 7)-(i+1)=3-i := by fin_cases i <;> decide
  have h₂ : (3 : Fin 7)-i+1=4-i := by fin_cases i <;> decide
  rw [h₁,h₂]
  ring

private lemma reflectCycle (x : Fin 7 → ℚ) :
    (∑ i, x (4-i)*x (4-(i+1))) = ∑ i,x i*x (i+1) := by
  simpa using reflectEdges x (fun _ => 0)

private lemma normalized (a b : ℚ) (l u : ℚ)
    (split : ∀ x : Fin 7 → ℚ, (∀ i,0 < x i) → (∑ i,x i) = 1 →
      x 4 ≤ x 0 → 0 < (∑ i,x i*x (i+1)) →
      l ≤ (∑ i,x i*x (i+1)) → (∑ i,x i*x (i+1)) ≤ u →
      (∀ i, x i+x (i+2) ≤ 1/2) →
      (∀ i, x i+x (i+2)+x (i+4) ≤ x 0+x 2+x 4) →
      x 0+x 2+x 4 ≤ b →
      ∃ v : Fin 7 → ℚ, (∀ i,0 ≤ v i ∧ v i ≤ x i) ∧ (∑ i,v i)=1/2 ∧
        (∑ i, (v i*v (i+1)+(x i-v i)*(x (i+1)-v (i+1)))) ≤ a * (∑ i,x i*x (i+1)))
    (x : Fin 7 → ℚ) :
    let S := ∑ i,x i
    let E := ∑ i,x i*x (i+1)
    (∀ i,0 < x i) → 0 < S → 0 < E → l*S^2 ≤ E → E ≤ u*S^2 →
    (∀ i, x i+x (i+2) ≤ S/2) →
    (∀ i, x i+x (i+2)+x (i+4) ≤ x 0+x 2+x 4) →
    x 0+x 2+x 4 ≤ b*S →
    ∃ v : Fin 7 → ℚ, (∀ i,0 ≤ v i ∧ v i ≤ x i) ∧ (∑ i,v i)=S/2 ∧
      (∑ i, (v i*v (i+1)+(x i-v i)*(x (i+1)-v (i+1)))) ≤ a*E := by
  dsimp only
  let S := ∑ i,x i
  let E := ∑ i,x i*x (i+1)
  intro hx hS hE hL hU hpair hK hB
  change 0 < S at hS
  change 0 < E at hE
  change l*S^2 ≤ E at hL
  change E ≤ u*S^2 at hU
  let y (i : Fin 7) : ℚ := x i / S
  have hys : (∑ i,y i)=1 := by
    simp only [y,← sum_div]
    exact div_self hS.ne'
  have hye : (∑ i,y i*y (i+1)) = E/S^2 := by
    simp only [y,div_mul_div_comm,← sum_div,pow_two,E]
  have hy (i : Fin 7) : 0<y i := div_pos (hx i) hS
  have hyp (i : Fin 7) : y i+y (i+2) ≤ 1/2 := by
    simp only [y,← add_div]
    exact (div_le_iff₀ hS).mpr (by linarith only [hpair i])
  have hyk (i : Fin 7) : y i+y (i+2)+y (i+4) ≤ y 0+y 2+y 4 := by
    simp only [y,← add_div]
    exact div_le_div_of_nonneg_right (hK i) hS.le
  have hyb : y 0+y 2+y 4 ≤ b := by
    simp only [y,← add_div]
    exact (div_le_iff₀ hS).mpr hB
  have hs2 : 0 < S^2 := pow_pos hS _
  have hylo : l ≤ E/S^2 := (le_div_iff₀ hs2).mpr hL
  have hyhi : E/S^2 ≤ u := (div_le_iff₀ hs2).mpr hU
  have hypos : 0 < E/S^2 := div_pos hE hs2
  have result :
      ∃ v : Fin 7 → ℚ, (∀ i,0 ≤ v i ∧ v i ≤ y i) ∧ (∑ i,v i)=1/2 ∧
        (∑ i, (v i*v (i+1)+(y i-v i)*(y (i+1)-v (i+1)))) ≤ a * (E/S^2) := by
    by_cases ho : y 4 ≤ y 0
    · simpa only [hye] using
        split y hy hys ho (by rwa [hye]) (by rwa [hye]) (by rwa [hye])
          hyp hyk hyb
    let z (i : Fin 7) := y (4-i)
    have hze : (∑ i,z i*z (i+1)) = E/S^2 := (reflectCycle y).trans hye
    have hzo : z 4 ≤ z 0 := by
      change y 0 ≤ y 4
      exact (lt_of_not_ge ho).le
    have hzp (i : Fin 7) : z i+z (i+2) ≤ 1/2 := by
      have h₁ : (4 : Fin 7)-(i+2)=2-i := by fin_cases i <;> decide
      have h₂ : (2 : Fin 7)-i+2=4-i := by fin_cases i <;> decide
      simpa only [z,h₁,h₂,add_comm] using hyp (2-i)
    have hzk (i : Fin 7) : z i+z (i+2)+z (i+4) ≤ z 0+z 2+z 4 := by
      have h₁ : (4 : Fin 7)-(i+2)= -i+2 := by fin_cases i <;> decide
      have h₂ : (4 : Fin 7)-(i+4)= -i := by fin_cases i <;> decide
      have h₃ : (4 : Fin 7)-i = -i+4 := by fin_cases i <;> decide
      change y (4-i)+y (4-(i+2))+y (4-(i+4)) ≤ y 4+y 2+y 0
      rw [h₁,h₂,h₃]
      linarith only [hyk (-i)]
    have hzb : z 0+z 2+z 4 ≤ b := by
      change y 4+y 2+y 0 ≤ b
      linarith only [hyb]
    obtain ⟨w,hw,hwm,hwc⟩ := split z (fun i => hy _) ((reflectSum 4 y).trans hys) hzo
      (by rwa [hze]) (by rwa [hze]) (by rwa [hze]) hzp hzk hzb
    let v (i : Fin 7) := w (4-i)
    have hz (i : Fin 7) : z (4-i)=y i := by simp [z,sub_sub_cancel]
    refine ⟨v,fun i => ⟨(hw _).1, (hw _).2.trans_eq (hz i)⟩, (reflectSum 4 w).trans hwm, ?_⟩
    rw [← reflectEdges z w, hze] at hwc
    simpa only [hz,v] using hwc
  obtain ⟨w,hw,hwm,hwc⟩ := result
  let v (i : Fin 7) := S*w i
  have hsx (i : Fin 7) : S*y i=x i := by
    dsimp [y]
    field_simp [hS.ne']
  refine ⟨v,fun i => ⟨mul_nonneg hS.le (hw i).1, ?_⟩, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hw i).2 hS.le).trans_eq (hsx i)
  · change (∑ i, S*w i) = S/2
    rw [← mul_sum,hwm]
    ring
  · have hscale (i : Fin 7) :
        v i*v (i+1)+(x i-v i)*(x (i+1)-v (i+1)) =
          S^2*(w i*w (i+1)+(y i-w i)*(y (i+1)-w (i+1))) := by
      dsimp only [v]
      rw [← hsx i,← hsx (i+1)]
      ring
    simp only [hscale,← mul_sum]
    calc
      _ ≤ S^2*(a*(E/S^2)) := mul_le_mul_of_nonneg_left hwc hs2.le
      _ = a*E := by field_simp [hS.ne']

def H1 : Prop :=
  ∀ (x : Fin 7 → ℚ) (j : Fin 2),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 < x i) → (∑ i,x i) = 1 → x 4 ≤ x 0 → 0 < E →
    ![0,11/200] j ≤ E → E ≤ ![1/3,13/200] j →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) → K 0 ≤ 21/25 →
    ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ ![29/100,11/40] j * E

def H2 : Prop :=
  ∀ (x : Fin 7 → ℚ) (j : Fin 2),
    let E := ∑ i, x i * x (i+1)
    let K (i : Fin 7) := x i + x (i+2) + x (i+4)
    (∀ i, 0 < x i) → (∑ i,x i) = 1 → x 4 ≤ x 0 → 0 < E →
    ![11/200,17/200] j ≤ E → E ≤ ![17/200,1/10] j →
    (∀ i, x i + x (i+2) ≤ 1/2) → (∀ i, K i ≤ K 0) → K 0 ≤ 13/20 →
    ∃ (p : Fin 7) (a : Fin 7 → Bool),
      a p = false ∧
      let A := ∑ i, if a i then x i else 0
      let v (i : Fin 7) := if i = p then 1/2-A else if a i then x i else 0
      A ≤ 1/2 ∧ 1/2 ≤ A + x p ∧
      (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) ≤ ![1/5,6/25] j * E

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 x j
  fin_cases j
  · apply normalized _ _ _ _ _ x
    intro y hy hm ho he hl hu hp hk hb
    exact oneSplit y _ hy (h1 y 0 hy hm ho he hl hu hp hk hb)
  · apply normalized _ _ _ _ _ x
    intro y hy hm ho he hl hu hp hk hb
    exact oneSplit y _ hy (h2 y 0 hy hm ho he hl hu hp hk hb)
  · apply normalized _ _ _ _ _ x
    intro y hy hm ho he hl hu hp hk hb
    exact oneSplit y _ hy (h2 y 1 hy hm ho he hl hu hp hk hb)
  · apply normalized _ _ _ _ _ x
    intro y hy hm ho he hl hu hp hk hb
    exact oneSplit y _ hy (h1 y 1 hy hm ho he hl hu hp hk hb)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
