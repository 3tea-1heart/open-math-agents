import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Reflect the maximal independent triple so cell 0 has the larger endpoint
mass. Split that mass at 1/8 and 1/5. Cuts through a root and an independent
triple, and cuts through a root and the whole cycle, bound its total mass. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  let m : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![a,b] s
  let M (f : Fin 2 ⊕ Fin 7 → ℚ) := ∑ x,m x*f x
  let C (f : Fin 2 ⊕ Fin 7 → ℚ) :=
    let u := f (.inl 0)
    let v := f (.inl 1)
    let w (j : Fin 7) := f (.inr j)
    z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
  1/4 < a → a ≤ b → a ≤ 13/50 → b ≤ 27/100 → a+b+S=1 →
  s 4 ≤ s 0 → s 0 ≤ 1/8 →
  (∀ j,0<s j) → b<K 0 → K 0<9/25 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  a/50 < z*(1/2-b) → b/50 < z*(1/2-a) →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j ∧ Q j ≤ 69/200) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,1/2 ≤ a+K j → a/50 < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j,1/2 ≤ b+K j → b/50 < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  a/50 < a*E+(a+b-1/2)*X → b/50 < b*E+(a+b-1/2)*Y →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
    (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
    1/50 < C (Function.update f i t) + (69/200)*max 0 (1/2-(M f+m i*t))) →
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  let m : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![a,b] s
  let M (f : Fin 2 ⊕ Fin 7 → ℚ) := ∑ x,m x*f x
  let C (f : Fin 2 ⊕ Fin 7 → ℚ) :=
    let u := f (.inl 0)
    let v := f (.inl 1)
    let w (j : Fin 7) := f (.inr j)
    z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
  1/4 < a → a ≤ b → a ≤ 13/50 → b ≤ 27/100 → a+b+S=1 →
  s 4 ≤ s 0 → 1/8 < s 0 → s 0 ≤ 1/5 →
  (∀ j,0<s j) → b<K 0 → K 0<9/25 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  a/50 < z*(1/2-b) → b/50 < z*(1/2-a) →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j ∧ Q j ≤ 69/200) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,1/2 ≤ a+K j → a/50 < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j,1/2 ≤ b+K j → b/50 < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  a/50 < a*E+(a+b-1/2)*X → b/50 < b*E+(a+b-1/2)*Y →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
    (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
    1/50 < C (Function.update f i t) + (69/200)*max 0 (1/2-(M f+m i*t))) →
  False

def H3 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  let m : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![a,b] s
  let M (f : Fin 2 ⊕ Fin 7 → ℚ) := ∑ x,m x*f x
  let C (f : Fin 2 ⊕ Fin 7 → ℚ) :=
    let u := f (.inl 0)
    let v := f (.inl 1)
    let w (j : Fin 7) := f (.inr j)
    z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
  1/4 < a → a ≤ b → a ≤ 13/50 → b ≤ 27/100 → a+b+S=1 →
  s 4 ≤ s 0 → 1/5 < s 0 →
  (∀ j,0<s j) → b<K 0 → K 0<9/25 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  a/50 < z*(1/2-b) → b/50 < z*(1/2-a) →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j ∧ Q j ≤ 69/200) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,1/2 ≤ a+K j → a/50 < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j,1/2 ≤ b+K j → b/50 < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  a/50 < a*E+(a+b-1/2)*X → b/50 < b*E+(a+b-1/2)*Y →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
    (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
    1/50 < C (Function.update f i t) + (69/200)*max 0 (1/2-(M f+m i*t))) →
  False

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro low mid high
  have close :   ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
    let S := ∑ j,s j
    let E := ∑ j,s j*s (j+1)
    let K (j : Fin 7) := s j+s (j+2)+s (j+4)
    let Q (j : Fin 7) := s (j-1)+s (j+1)
    let X := ∑ j,L j
    let Y := ∑ j,R j
    let m : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![a,b] s
    let M (f : Fin 2 ⊕ Fin 7 → ℚ) := ∑ x,m x*f x
    let C (f : Fin 2 ⊕ Fin 7 → ℚ) :=
      let u := f (.inl 0)
      let v := f (.inl 1)
      let w (j : Fin 7) := f (.inr j)
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
    1/4 < a → a ≤ b → a ≤ 13/50 → b ≤ 27/100 → a+b+S=1 →
    s 4 ≤ s 0 →
    (∀ j,0<s j) → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
    3/500<E → E<11/250 →
    0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
    197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
    a/50 < z*(1/2-b) → b/50 < z*(1/2-a) →
    (∀ j,0 ≤ L j ∧ 0 ≤ R j ∧ Q j ≤ 69/200) →
    (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
    (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
    (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
         L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
    (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
    (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
      (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
      1/50 < C (Function.update f i t) + (69/200)*max 0 (1/2-(M f+m i*t))) →
    False := by
    intro a b z s L R
    dsimp only
    intro ha hab ha' hb hm ord hs hk hk' hK he he' hz hX hY hd hd'
      hza hzb hpos hcap hdeg hpair hentry hcut
    have ap : 0 < a := by linarith only [ha]
    have bp : 0 < b := ap.trans_le hab
    have aTake (w : Fin 7 → ℚ) (hw : ∀ j,w j=0 ∨ w j=1) (t : ℚ)
        (ht : 0 ≤ t) (ht' : t ≤ 1) :
        1/50 < (∑ j,L j*w j)*t + (∑ j,s j*s (j+1)*w j*w (j+1)) +
          (69/200)*max 0 (1/2-((∑ j,s j*w j)+a*t)) := by
      let f : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim (fun _ => 0) w
      have hf (i : Fin 2 ⊕ Fin 7) : f i=0 ∨ f i=1 := by
        cases i with
        | inl _ => exact Or.inl rfl
        | inr j => exact hw j
      simpa [f, Function.update_of_ne, Fintype.sum_sum_type, Fin.sum_univ_two]
        using hcut (.inl 0) f t hf rfl ht ht'
    have bTake (w : Fin 7 → ℚ) (hw : ∀ j,w j=0 ∨ w j=1) (t : ℚ)
        (ht : 0 ≤ t) (ht' : t ≤ 1) :
        1/50 < (∑ j,R j*w j)*t + (∑ j,s j*s (j+1)*w j*w (j+1)) +
          (69/200)*max 0 (1/2-((∑ j,s j*w j)+b*t)) := by
      let f : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim (fun _ => 0) w
      have hf (i : Fin 2 ⊕ Fin 7) : f i=0 ∨ f i=1 := by
        cases i with
        | inl _ => exact Or.inl rfl
        | inr j => exact hw j
      simpa [f, Function.update_of_ne, Fintype.sum_sum_type, Fin.sum_univ_two]
        using hcut (.inl 1) f t hf rfl ht ht'
    have scale (m p e c : ℚ) (hp : 0 < p) (hm : m ≤ 1/2) (hc : 1/2 ≤ m+p)
        (h : ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
          1/50 < e*t+c+(69/200)*max 0 (1/2-(m+p*t))) :
        p/50 < p*c+(1/2-m)*e := by
      let t := (1/2-m)/p
      have ht : p*t = 1/2-m := by dsimp only [t]; field_simp
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm) hp.le
      have ht1 : t ≤ 1 := (div_le_iff₀ hp).2 (by linarith only [hc])
      have hd : 1/2-(m+p*t) = 0 := by linarith only [ht]
      have he := h t ht0 ht1
      rw [hd, max_self, mul_zero, add_zero] at he
      have lhs : p/50 = (1/50)*p := by ring
      rw [lhs]
      calc
        (1/50)*p < (e*t+c)*p := mul_lt_mul_of_pos_right he hp
        _ = p*c+(1/2-m)*e := by linear_combination e * ht
    let K (j : Fin 7) := s j+s (j+2)+s (j+4)
    let W (j i : Fin 7) : ℚ := if i=j ∨ i=j+2 ∨ i=j+4 then 1 else 0
    have wRange (j i : Fin 7) : W j i=0 ∨ W j i=1 := by
      dsimp only [W]
      split <;> simp
    have wSum (f : Fin 7 → ℚ) (j : Fin 7) :
        (∑ i, f i * W j i) = f j+f (j+2)+f (j+4) := by
      have rotate (i j : Fin 7) : W j (i+j) = W 0 i := by decide +revert
      rw [← Equiv.sum_comp (Equiv.addRight j) (fun i => f i * W j i)]
      simp only [Equiv.coe_addRight,rotate,Fin.sum_univ_seven]
      have h0 : W 0 0 = 1 := by decide
      have h1 : W 0 1 = 0 := by decide
      have h2 : W 0 2 = 1 := by decide
      have h3 : W 0 3 = 0 := by decide
      have h4 : W 0 4 = 1 := by decide
      have h5 : W 0 5 = 0 := by decide
      have h6 : W 0 6 = 0 := by decide
      simp only [h0,h1,h2,h3,h4,h5,h6,mul_one,mul_zero,zero_add,add_zero,
        add_comm (2 : Fin 7) j,add_comm (4 : Fin 7) j]
    have noAdj : ∀ j i : Fin 7, ¬ ((i=j ∨ i=j+2 ∨ i=j+4) ∧
        (i+1=j ∨ i+1=j+2 ∨ i+1=j+4)) := by decide
    have wInd (j i : Fin 7) : W j i * W j (i+1) = 0 := by
      by_cases hi : i=j ∨ i=j+2 ∨ i=j+4
      · have hn : ¬ (i+1=j ∨ i+1=j+2 ∨ i+1=j+4) :=
          fun h => noAdj j i ⟨hi,h⟩
        simp only [W,if_neg hn,mul_zero]
      · simp only [W,if_neg hi,zero_mul]
    have wCycle (j : Fin 7) : (∑ i,s i*s (i+1)*W j i*W j (i+1)) = 0 := by
      simp only [mul_assoc, wInd, mul_zero, Finset.sum_const_zero]
    have kBound (j : Fin 7) : K j ≤ 1/2 :=
      (hK j).trans (hk'.le.trans (by norm_num))
    have trA (j : Fin 7) (hj : 1/2 ≤ a+K j) :
        a/50 < (1/2-K j)*(L j+L (j+2)+L (j+4)) := by
      have h := scale (K j) a (L j+L (j+2)+L (j+4)) 0 ap (kBound j)
        (by linarith only [hj]) (fun t ht ht' => by
          simpa only [wSum,wCycle,K] using aTake (W j) (wRange j) t ht ht')
      simpa only [mul_zero,zero_add,K] using h
    have trB (j : Fin 7) (hj : 1/2 ≤ b+K j) :
        b/50 < (1/2-K j)*(R j+R (j+2)+R (j+4)) := by
      have h := scale (K j) b (R j+R (j+2)+R (j+4)) 0 bp (kBound j)
        (by linarith only [hj]) (fun t ht ht' => by
          simpa only [wSum,wCycle,K] using bTake (W j) (wRange j) t ht ht')
      simpa only [mul_zero,zero_add,K] using h
    have cyA : a/50 < a*(∑ j,s j*s (j+1))+(a+b-1/2)*(∑ j,L j) := by
      have h := scale (∑ j,s j) a (∑ j,L j) (∑ j,s j*s (j+1)) ap
        (by linarith only [hm,ha,hab]) (by linarith only [hm,hb]) (fun t ht ht' => by
          simpa only [mul_one] using aTake (fun _ => 1) (fun _ => Or.inr rfl) t ht ht')
      have hmass : (1/2 - ∑ j,s j) = a+b-1/2 := by linarith only [hm]
      rwa [hmass] at h
    have cyB : b/50 < b*(∑ j,s j*s (j+1))+(a+b-1/2)*(∑ j,R j) := by
      have h := scale (∑ j,s j) b (∑ j,R j) (∑ j,s j*s (j+1)) bp
        (by linarith only [hm,ha,hab]) (by linarith only [hm,ha']) (fun t ht ht' => by
          simpa only [mul_one] using bTake (fun _ => 1) (fun _ => Or.inr rfl) t ht ht')
      have hmass : (1/2 - ∑ j,s j) = a+b-1/2 := by linarith only [hm]
      rwa [hmass] at h
    have capTriple (j : Fin 7) (hj : j=0 ∨ j=2 ∨ j=4) :
        L j ≤ s j*(1/2-b-(s (j-1)+s (j+1))) ∧
        R j ≤ s j*(1/2-a-(s (j-1)+s (j+1))) := by
      have qj : s (j-1)+s (j+1) ≤ (∑ i,s i)-K 0 := by
        rw [Fin.sum_univ_seven]
        rcases hj with rfl | rfl | rfl
        · change s 6+s 1 ≤ _-(s 0+s 2+s 4)
          linarith only [hs 3,hs 5]
        · change s 1+s 3 ≤ _-(s 0+s 2+s 4)
          linarith only [hs 5,hs 6]
        · change s 3+s 5 ≤ _-(s 0+s 2+s 4)
          linarith only [hs 1,hs 6]
      have lq : 0 ≤ 1/2-b-(s (j-1)+s (j+1)) := by dsimp only [K] at qj; linarith only [qj,hm,ha,hab,hk]
      have rq : 0 ≤ 1/2-a-(s (j-1)+s (j+1)) := by linarith only [lq,hab]
      simpa only [max_eq_right lq,max_eq_right rq] using hcap j
    have kTight : K 0 < 9/25 := by
      by_contra! large
      have ca : 1/2 ≤ a+K 0 := by linarith only [ha,hk,hab]
      have cb : 1/2 ≤ b+K 0 := by linarith only [ha,hk,hab]
      have na : 0 ≤ L 0+L (0+2)+L (0+4) :=
        add_nonneg (add_nonneg (hpos 0).1 (hpos (0+2)).1) (hpos (0+4)).1
      have nb : 0 ≤ R 0+R (0+2)+R (0+4) :=
        add_nonneg (add_nonneg (hpos 0).2.1 (hpos (0+2)).2.1) (hpos (0+4)).2.1
      have ua : L 0+L (0+2)+L (0+4) ≤ ∑ j,L j := by
        change L 0+L 2+L 4 ≤ ∑ j,L j
        rw [Fin.sum_univ_seven]
        linarith only [(hpos 1).1,(hpos 3).1,(hpos 5).1,(hpos 6).1]
      have ub : R 0+R (0+2)+R (0+4) ≤ ∑ j,R j := by
        change R 0+R 2+R 4 ≤ ∑ j,R j
        rw [Fin.sum_univ_seven]
        linarith only [(hpos 1).2.1,(hpos 3).2.1,(hpos 5).2.1,(hpos 6).2.1]
      have ea := mul_le_mul_of_nonneg_right (show 1/2-K 0 ≤ 7/50 by linarith only [large]) na
      have eb := mul_le_mul_of_nonneg_right (show 1/2-K 0 ≤ 7/50 by linarith only [large]) nb
      have triple : a+b < 7*((∑ j,L j)+(∑ j,R j)) := by
        linarith only [trA 0 ca,trB 0 cb,ea,eb,ua,ub]
      let t := a+b-1/2
      have tp : 0 ≤ t := by dsimp only [t]; linarith only [ha,hab]
      have s0 : 0 ≤ 1/2-t := by dsimp only [t]; linarith only [ha',hb]
      have zr : 1/50+(2/25)*t < z := by
        have hzsum : (a+b)/50 < z*(1/2-t) := by
          dsimp only [t]
          nlinarith only [hza,hzb]
        by_contra! h
        have h' := mul_le_mul_of_nonneg_right h s0
        nlinarith only [hzsum,h',sq_nonneg t,show a+b=t+1/2 by dsimp only [t]; ring]
      have abCap := mul_le_mul ha' hb bp.le (show (0:ℚ) ≤ 13/50 from by norm_num)
      have xCap : (∑ j,L j) ≤ 11/200 := by linarith only [abCap,hX,zr,tp]
      have cyL := mul_le_mul_of_nonneg_left xCap tp
      have cyP : (1/50 : ℚ)-(11/50)*t < ∑ j,s j*s (j+1) := by
        by_contra! h
        have h' := mul_le_mul_of_nonneg_left h ap.le
        have h'' := mul_le_mul_of_nonneg_right (show (1/4:ℚ) ≤ a from ha.le)
          (show 0 ≤ (11/50)*t from mul_nonneg (by norm_num) tp)
        change a/50 < a*(∑ j,s j*s (j+1))+t*(∑ j,L j) at cyA
        nlinarith only [cyA,h',h'',cyL]
      have tsum : a+b=t+1/2 := by dsimp only [t]; ring
      linarith only [triple,zr,cyP,hd',tp,tsum]
    by_cases small : s 0 ≤ 1/8
    · exact low a b z s L R ha hab ha' hb hm ord small hs hk kTight hK he he' hz hX hY hd hd'
        hza hzb hpos hcap hdeg hpair hentry trA trB cyA cyB capTriple hcut
    by_cases medium : s 0 ≤ 1/5
    · exact mid a b z s L R ha hab ha' hb hm ord (lt_of_not_ge small) medium hs hk kTight hK
        he he' hz hX hY hd hd' hza hzb hpos hcap hdeg hpair hentry trA trB cyA cyB capTriple hcut
    · exact high a b z s L R ha hab ha' hb hm ord (lt_of_not_ge medium) hs hk kTight hK
        he he' hz hX hY hd hd' hza hzb hpos hcap hdeg hpair hentry trA trB cyA cyB capTriple hcut
  intro a b z s L R
  dsimp only
  intro ha hab ha' hb hm hs hk hk' hK he he' hz hX hY hd hd' hza hzb hpos hcap hdeg hpair hentry hcut
  by_cases ord : s 4 ≤ s 0
  · exact close a b z s L R ha hab ha' hb hm ord hs hk hk' hK he he' hz hX hY hd hd'
      hza hzb hpos hcap hdeg hpair hentry hcut
  let f : Equiv.Perm (Fin 7) := ⟨fun i => 4-i, fun i => 4-i,
    by decide, by decide⟩
  let g : Equiv.Perm (Fin 7) := ⟨fun i => 3-i, fun i => 3-i,
    by decide, by decide⟩
  have inv : ∀ i, f (f i) = i := by decide +revert
  have k0 : ∀ j : Fin 7, f j = -j+4 := by decide +revert
  have k2 : ∀ j : Fin 7, f (j+2) = -j+2 := by decide +revert
  have k4 : ∀ j : Fin 7, f (j+4) = -j := by decide +revert
  have p1 : ∀ j : Fin 7, f (j+1) = -j+3 := by decide +revert
  have p3 : ∀ j : Fin 7, f (j+3) = -j+1 := by decide +revert
  have gn : ∀ i : Fin 7, f (i+1) = g i := by decide +revert
  have gp : ∀ i : Fin 7, f i = g i+1 := by decide +revert
  have qm : ∀ i : Fin 7, f (i-1) = f i+1 := by decide +revert
  have qp : ∀ i : Fin 7, f (i+1) = f i-1 := by decide +revert
  have flipK (j : Fin 7) :
      s (f j)+s (f (j+2))+s (f (j+4)) = s (-j)+s (-j+2)+s (-j+4) := by
    rw [k0,k2,k4]
    ring
  have flipQ (j : Fin 7) :
      s (f (j-1))+s (f (j+1)) = s (f j-1)+s (f j+1) := by rw [qm,qp,add_comm]
  have flipSum (u v : Fin 7 → ℚ) :
      (∑ i,u (f i)*v i) = ∑ i,u i*v (f i) := by
    rw [← Equiv.sum_comp f (fun i => u i*v (f i))]
    simp only [inv]
  have flipCycle (w : Fin 7 → ℚ) :
      (∑ i,s (f i)*s (f (i+1))*w i*w (i+1)) =
        ∑ i,s i*s (i+1)*w (f i)*w (f (i+1)) := by
    rw [← Equiv.sum_comp g (fun i => s i*s (i+1)*w (f i)*w (f (i+1)))]
    apply Finset.sum_congr rfl
    intro i _
    have a₁ : f (g i) = i+1 := by rw [←gn,inv]
    have a₂ : f (g i+1) = i := by rw [←gp,inv]
    rw [a₁,a₂,←gp i,←gn i]
    ring
  have hsFlip : (∑ i,s (f i)) = ∑ i,s i := Equiv.sum_comp f s
  have hL : (∑ i,L (f i)) = ∑ i,L i := Equiv.sum_comp f L
  have hR : (∑ i,R (f i)) = ∑ i,R i := Equiv.sum_comp f R
  have heFlip : (∑ i,s (f i)*s (f (i+1))) = ∑ i,s i*s (i+1) := by
    simpa using flipCycle (fun _ => 1)
  refine close a b z (fun i => s (f i)) (fun i => L (f i)) (fun i => R (f i))
      ha hab ha' hb ?_ ?_ (fun i => hs (f i)) ?_ ?_ ?_
      ?_ ?_ hz ?_ ?_ ?_ ?_ hza hzb ?_ ?_ ?_ ?_ (fun i => hentry (f i)) ?_
  · simpa only [hsFlip] using hm
  · exact (lt_of_not_ge ord).le
  · simpa only [flipK,neg_zero] using hk
  · simpa only [flipK,neg_zero] using hk'
  · intro j
    simpa only [flipK,neg_zero] using hK (-j)
  · simpa only [heFlip] using he
  · simpa only [heFlip] using he'
  · simpa only [hL] using hX
  · simpa only [hR] using hY
  · simpa only [hL,hR,heFlip] using hd
  · simpa only [hL,hR,heFlip] using hd'
  · intro j
    simpa only [flipQ] using hpos (f j)
  · intro j
    simpa only [flipQ] using hcap (f j)
  · intro j
    simpa only [flipQ] using hdeg (f j)
  · intro j
    simpa only [p1,p3,flipK] using And.symm (hpair (-j))
  · intro i w t hw hi ht ht'
    let perm : Equiv.Perm (Fin 2 ⊕ Fin 7) := Equiv.sumCongr (Equiv.refl _) f
    have pinv (x : Fin 2 ⊕ Fin 7) : perm (perm x) = x := by
      cases x with
      | inl _ => rfl
      | inr j => exact congrArg Sum.inr (inv j)
    let w' := fun x => w (perm x)
    have hi' : w' (perm i)=0 := by simpa only [w',pinv] using hi
    have update (x : Fin 2 ⊕ Fin 7) :
        Function.update w' (perm i) t (perm x) = Function.update w i t x := by
      by_cases h : x=i
      · simp [h]
      · rw [Function.update_of_ne (fun hh => h (perm.injective hh)),
            Function.update_of_ne h]
        simp only [w',pinv]
    have h := hcut (perm i) w' t (fun x => hw (perm x)) hi' ht ht'
    have iMass : Sum.elim ![a,b] s (perm i) = Sum.elim ![a,b] (fun j => s (f j)) i := by
      cases i <;> rfl
    let v (j : Fin 7) := Function.update w i t (.inr j)
    have vEq (j : Fin 7) : Function.update w' (perm i) t (.inr (f j)) = v j :=
      update (.inr j)
    have vEq' (j : Fin 7) : Function.update w' (perm i) t (.inr j) = v (f j) := by
      simpa only [inv] using vEq (f j)
    have leftEq : Function.update w' (perm i) t (.inl 0) = Function.update w i t (.inl 0) :=
      update (.inl 0)
    have rightEq : Function.update w' (perm i) t (.inl 1) = Function.update w i t (.inl 1) :=
      update (.inl 1)
    simp only [Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr]
      at h ⊢
    simp only [iMass,leftEq,rightEq,vEq'] at h
    change _ < _ +
      (69/200)*max 0 (1/2-(_+(∑ j,s (f j)*w (.inr j))+
        Sum.elim ![a,b] (fun j => s (f j)) i*t)) at ⊢
    simp only [w', show ∀ x : Fin 2, perm (.inl x) = .inl x from fun _ => rfl,
      show ∀ x, perm (.inr x) = .inr (f x) from fun _ => rfl] at h
    rw [← flipSum L v, ← flipSum R v, ← flipCycle v, ← flipSum s (fun j => w (.inr j))] at h
    exact h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
