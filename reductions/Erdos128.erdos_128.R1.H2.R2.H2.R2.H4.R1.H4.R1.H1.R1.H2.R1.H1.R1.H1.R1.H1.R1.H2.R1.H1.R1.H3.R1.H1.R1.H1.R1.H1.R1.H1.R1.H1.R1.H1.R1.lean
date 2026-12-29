import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Reflect the cycle around cell 2 and split the larger endpoint of the
maximal independent triple. The root-pair and root-triple cuts are written
as polynomial inequalities. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (1/50)*a < z*(1/2-b) → (1/50)*b < z*(1/2-a) →
  (∀ j, 1/2 ≤ a+K j → (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j, 1/2 ≤ b+K j → (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → 1/8 < s 0 → s 0 ≤ 1/5 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (1/50)*a < z*(1/2-b) → (1/50)*b < z*(1/2-a) →
  (∀ j, 1/2 ≤ a+K j → (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j, 1/2 ≤ b+K j → (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

def H3 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → 1/5 < s 0 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (1/50)*a < z*(1/2-b) → (1/50)*b < z*(1/2-a) →
  (∀ j, 1/2 ≤ a+K j → (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j, 1/2 ≤ b+K j → (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro low middle high
  have close : ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False := by
    intro a b z s L R
    dsimp only
    intro alo hab ahi bhi ablo hm b26 ord pos cover bk kh top elo ehi nz ra rb etlo ethi nn caps tab deg pair table cut
    have ap : 0 < a := by linarith only [alo]
    have bp : 0 < b := ap.trans_le hab
    have ah : a ≤ 1/2 := by linarith only [ahi]
    have bh : b ≤ 1/2 := by linarith only [b26]
    have scale (m p e : ℚ) (hp : 0 < p) (hm : m ≤ 1/2) (hc : 1/2 ≤ m+p)
        (h : ∀ t : ℚ, (0 ≤ t ∧ t ≤ 1) →
          1/50 < e*t + (69/200)*max 0 (1/2-(m+p*t))) :
        (1/50)*p < e*(1/2-m) := by
      let t := (1/2-m)/p
      have ht : p*t = 1/2-m := by
        dsimp only [t]
        field_simp
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm) hp.le
      have ht1 : t ≤ 1 := (div_le_iff₀ hp).2 (by linarith only [hc])
      have hd : 1/2-(m+p*t) = 0 := by linarith only [ht]
      have he := h t ⟨ht0,ht1⟩
      rw [hd, max_self, mul_zero, add_zero] at he
      calc
        _ < (e*t)*p := mul_lt_mul_of_pos_right he hp
        _ = _ := by rw [mul_assoc, mul_comm t p, ht]
    have zrA : (1/50)*a < z*(1/2-b) := by
      refine scale b a z ap bh (by linarith only [ablo]) ?_
      intro t ht
      have h := cut t 1 (fun _ => 0) ht (by norm_num) (fun _ => by norm_num)
      simpa [add_comm b] using h
    have zrB : (1/50)*b < z*(1/2-a) := by
      refine scale a b z bp ah ablo.le ?_
      intro t ht
      simpa using cut 1 t (fun _ => 0) (by norm_num) ht (fun _ => by norm_num)
    let K (j : Fin 7) := s j+s (j+2)+s (j+4)
    let W (j i : Fin 7) : ℚ := if i=j ∨ i=j+2 ∨ i=j+4 then 1 else 0
    have wRange (j i : Fin 7) : 0 ≤ W j i ∧ W j i ≤ 1 := by
      dsimp only [W]
      split <;> norm_num
    have wSum (f : Fin 7 → ℚ) (j : Fin 7) :
        (∑ i, f i * W j i) = f j+f (j+2)+f (j+4) := by
      have d02 : ∀ j : Fin 7, j ≠ j+2 := by decide
      have d04 : ∀ j : Fin 7, j ≠ j+4 := by decide
      have d24 : ∀ j : Fin 7, j+2 ≠ j+4 := by decide
      calc
        _ = ∑ i ∈ ({j,j+2,j+4} : Finset (Fin 7)), f i := by
          simp only [W, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
          congr 1
          ext i
          simp
        _ = _ := by simp [Finset.sum_insert, d02 j, d04 j, d24 j, add_assoc]
    have independent : ∀ j i : Fin 7,
        (i=j ∨ i=j+2 ∨ i=j+4) → ¬ (i+1=j ∨ i+1=j+2 ∨ i+1=j+4) := by decide
    have wInd (j i : Fin 7) : W j i * W j (i+1) = 0 := by
      by_cases hi : i=j ∨ i=j+2 ∨ i=j+4
      · simp [W, hi, independent j i hi]
      · simp [W, hi]
    have wCycle (j : Fin 7) : (∑ i,s i*s (i+1)*W j i*W j (i+1)) = 0 := by
      simp only [mul_assoc, wInd, mul_zero, Finset.sum_const_zero]
    have kBound (j : Fin 7) : K j ≤ 1/2 :=
      (top j).trans (kh.le.trans (by norm_num))
    have trA (j : Fin 7) (hj : 1/2 ≤ a+K j) :
        (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4)) := by
      rw [mul_comm (1/2-K j)]
      refine scale (K j) a _ ap (kBound j) (by linarith only [hj]) ?_
      intro t ht
      have h := cut t 0 (W j) ht (by norm_num) (wRange j)
      simp only [mul_zero, zero_add, add_zero, wSum, wCycle] at h
      simpa only [K, add_comm (s j+s (j+2)+s (j+4))] using h
    have trB (j : Fin 7) (hj : 1/2 ≤ b+K j) :
        (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4)) := by
      rw [mul_comm (1/2-K j)]
      refine scale (K j) b _ bp (kBound j) (by linarith only [hj]) ?_
      intro t ht
      have h := cut 0 t (W j) (by norm_num) ht (wRange j)
      simp only [zero_mul, mul_zero, zero_add, add_zero, wSum, wCycle] at h
      simpa only [K, add_comm (s j+s (j+2)+s (j+4))] using h
    by_cases lo : s 0 ≤ 1/8
    · exact low a b z s L R alo hab ahi bhi ablo hm b26 ord lo pos cover bk kh top elo ehi nz ra rb etlo ethi nn caps tab deg pair table zrA zrB trA trB cut
    by_cases mid : s 0 ≤ 1/5
    · exact middle a b z s L R alo hab ahi bhi ablo hm b26 ord (lt_of_not_ge lo) mid pos cover bk kh top elo ehi nz ra rb etlo ethi nn caps tab deg pair table zrA zrB trA trB cut
    · exact high a b z s L R alo hab ahi bhi ablo hm b26 ord (lt_of_not_ge mid) pos cover bk kh top elo ehi nz ra rb etlo ethi nn caps tab deg pair table zrA zrB trA trB cut
  intro a b z s L R
  dsimp only
  intro alo hab ahi bhi ablo hm b26 pos cover bk kh top elo ehi nz ra rb etlo ethi nn caps tab deg pair table cut
  by_cases ord : s 4 ≤ s 0
  · exact close a b z s L R alo hab ahi bhi ablo hm b26 ord pos cover bk kh top elo ehi nz ra rb etlo ethi nn caps tab deg pair table cut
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
  have fj : ∀ j : Fin 7, j=0∨j=2∨j=4 → f j=0∨f j=2∨f j=4 := by decide +revert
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
  have hs : (∑ i,s (f i)) = ∑ i,s i := Equiv.sum_comp f s
  have hL : (∑ i,L (f i)) = ∑ i,L i := Equiv.sum_comp f L
  have hR : (∑ i,R (f i)) = ∑ i,R i := Equiv.sum_comp f R
  have he : (∑ i,s (f i)*s (f (i+1))) = ∑ i,s i*s (i+1) := by
    simpa using flipCycle (fun _ => 1)
  refine close a b z (fun i => s (f i)) (fun i => L (f i)) (fun i => R (f i))
      alo hab ahi bhi ablo ?_ b26 ?_ (fun i => pos (f i)) ?_ ?_ ?_ ?_
      ?_ ?_ nz ?_ ?_ ?_ ?_ (fun i => nn (f i)) (fun i => caps (f i)) ?_ ?_ ?_ ?_ ?_
  · simpa only [hs] using hm
  · exact (lt_of_not_ge ord).le
  · simpa only [flipK,neg_zero] using cover
  · simpa only [flipK,neg_zero] using bk
  · simpa only [flipK,neg_zero] using kh
  · intro j
    simpa only [flipK,neg_zero] using top (-j)
  · simpa only [he] using elo
  · simpa only [he] using ehi
  · simpa only [hL] using ra
  · simpa only [hR] using rb
  · simpa only [hL,hR,he] using etlo
  · simpa only [hL,hR,he] using ethi
  · intro j
    simpa only [flipQ] using tab (f j)
  · intro j
    simpa only [flipQ] using deg (f j)
  · intro j
    simpa only [p1,p3,flipK] using And.symm (pair (-j))
  · intro j hj
    simpa only [flipQ] using table (f j) (fj j hj)
  · intro u v w hu hv hw
    have h := cut u v (fun i => w (f i)) hu hv (fun i => hw (f i))
    rw [← flipSum L w, ← flipSum R w, ← flipSum s w, ← flipCycle w] at h
    exact h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
