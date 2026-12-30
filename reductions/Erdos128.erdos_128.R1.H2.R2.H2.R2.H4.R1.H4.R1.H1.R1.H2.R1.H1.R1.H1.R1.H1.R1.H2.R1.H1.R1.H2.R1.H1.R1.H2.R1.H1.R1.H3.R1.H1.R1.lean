import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-! Normalize masses by the order and edge counts by its square.
Split the normalized larger root mass at 103/320 and 207/640. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 8/25 < b → b ≤ 103/320 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S L 0 ≤ S R 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 103/320 < b → b ≤ 207/640 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S L 0 ≤ S R 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

def H3 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 207/640 < b → b ≤ 13/40 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S L 0 ≤ S R 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro lo mid hi n e m B
  dsimp only
  intro hn ha hband helo hehi hmass hpos ha4 _hroot _hrootHi hb hrlo hrhi hcover hk _hgap hmax
    hhalf htwo hsym hdiag hcycle hedge hdeg hrootCap hcap _hpair hadj _hdegadj _hcross _hbudget
    _hP0 hPk hP hP0 hP1 _hJ hrootCuts htripleCuts hpad
  let N : ℚ := n
  let a₀ : ℕ := m (.inl 0)
  let b₀ : ℕ := m (.inl 1)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl 0) (.inl 1)
  let U (j : Fin 7) : ℕ := B (.inl 0) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl 1) (.inr j)
  let a : ℚ := a₀/N
  let b : ℚ := b₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := Z/N^2
  let L (j : Fin 7) : ℚ := U j/N^2
  let R (j : Fin 7) : ℚ := V j/N^2
  have Np : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have N₂ : 0<N^2 := pow_pos Np 2
  have a4 : (1/4 : ℚ)<a := by
    have h : N < 4*(a₀ : ℚ) := by dsimp only [N]; exact_mod_cast ha4
    exact (lt_div_iff₀ Np).2 (by linarith only [h])
  have mass : a+b+(∑ j,s j)=1 := by
    have h : a₀+b₀+(∑ j,s₀ j)=n := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two] using hmass
    have h' : (a₀ : ℚ)+(b₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp only [N]; exact_mod_cast h
    simp only [a,b,s,←Finset.sum_div,←add_div,h',div_self Np.ne']
  have spos (j : Fin 7) : 0<s j := div_pos (by exact_mod_cast hpos j) Np
  have PosZ : 0 ≤ z := div_nonneg (Nat.cast_nonneg Z) N₂.le
  have Pos (j : Fin 7) : 0 ≤ L j ∧ 0 ≤ R j :=
    ⟨div_nonneg (Nat.cast_nonneg (U j)) N₂.le, div_nonneg (Nat.cast_nonneg (V j)) N₂.le⟩
  have tr (j : Fin 7) : s j+s (j+2)+s (j+4)=((s₀ j+s₀ (j+2)+s₀ (j+4) : ℕ) : ℚ)/N := by
    simp only [s,Nat.cast_add,add_div]
  have ktop (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ s 0+s (0+2)+s (0+4) := by
    rw [tr,tr,div_le_div_iff_of_pos_right Np]
    exact_mod_cast hmax j
  have ecyc : (∑ j,s j*s (j+1)) = ((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)/N^2 := by
    simp only [Nat.cast_sum,Nat.cast_mul,s,div_mul_div_comm,pow_two,Finset.sum_div]
  have elo : (3/500 : ℚ)<∑ j,s j*s (j+1) := by
    have h : (3:ℚ)*N^2<500*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ) := by dsimp only [N]; exact_mod_cast hrlo
    rw [ecyc,lt_div_iff₀ N₂]
    linarith only [h]
  have ehi : (∑ j,s j*s (j+1))<(11/250 : ℚ) := by
    have h : (250:ℚ)*((∑ j,s₀ j*s₀ (j+1) : ℕ) : ℚ)<11*N^2 := by dsimp only [N]; exact_mod_cast hrhi
    rw [ecyc,div_lt_iff₀ N₂]
    linarith only [h]
  have sym (x y : Fin 2 ⊕ Fin 7) : B x y=B y x := (hsym x y).1
  have symZ : B (.inl 1) (.inl 0)=Z := sym _ _
  have symU (j : Fin 7) : B (.inr j) (.inl 0)=U j := sym _ _
  have symV (j : Fin 7) : B (.inr j) (.inl 1)=V j := sym _ _
  have capA : z+(∑ j,L j) ≤ a*b := by
    have h : Z+(∑ j,U j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,zero_add] using (hrootCap 0)
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [L,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have capB : z+(∑ j,R j) ≤ a*b := by
    have h : Z+(∑ j,V j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,add_zero,symZ] using (hrootCap 1)
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [R,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have adj (j k : Fin 7) : k+1=j ↔ k=j-1 := by
    rw [eq_sub_iff_add_eq]
  have distinct : ∀ j : Fin 7, j+1 ≠ j-1 := by decide
  have cycleSplit (j k : Fin 7) :
      B (.inr j) (.inr k) =
        (if k=j+1 then s₀ j*s₀ k else 0)+(if k=j-1 then s₀ j*s₀ k else 0) := by
    simp only [hcycle, adj j k]
    by_cases h : k=j+1
    · simp [h,distinct j,s₀]
    · simp [h,Ne.symm h,s₀]
  have cycrow (j : Fin 7) : (∑ k : Fin 7,B (.inr j) (.inr k)) =
      s₀ j*(s₀ (j-1)+s₀ (j+1)) := by
    simp only [cycleSplit,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  have cycleQuad (w : Fin 7 → ℚ) :
      (∑ j,∑ k,(B (.inr j) (.inr k) : ℚ)*w j*w k) =
        2*(∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    let f (j k : Fin 7) := (s₀ j : ℚ)*(s₀ k : ℚ)*w j*w k
    have entry (j k : Fin 7) : (B (.inr j) (.inr k) : ℚ)*w j*w k =
        (if k=j+1 then f j k else 0)+(if k=j-1 then f j k else 0) := by
      rw [cycleSplit]
      split_ifs <;> simp [f,add_mul]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have shift : (∑ j,f j (j-1))=∑ j,f j (j+1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => f j (j-1))]
      apply Finset.sum_congr rfl
      intro j _
      change f (j+1) ((j+1)-1) = f j (j+1)
      simp only [add_sub_cancel_right,f]
      ring
    rw [shift, two_mul]
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one,hdiag,symZ,symU,symV,
      Nat.cast_zero,zero_mul,zero_add,add_zero]
    simp only [Finset.sum_add_distrib,cycleQuad]
    have fA (j : Fin 7) : (B (.inl 0) (.inr j) : ℚ)*u*w j = (U j : ℚ)*w j*u := by
      dsimp only [U]
      ring
    have fB (j : Fin 7) : (B (.inl 1) (.inr j) : ℚ)*v*w j = (V j : ℚ)*w j*v := by
      dsimp only [V]
      ring
    simp only [fA,fB,←Finset.sum_mul]
    dsimp only [Z]
    ring
  have lifted (u v : ℚ) (w : Fin 7 → ℚ) :
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) =
        ((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
    have cyc (j : Fin 7) :
        s j*s (j+1)*w j*w (j+1) =
          ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
      dsimp only [s]
      field_simp
    simp only [cyc,z,L,R,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  have total : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1))=(e : ℚ)/N^2 := by
    have W : (Sum.elim ![(1:ℚ),1] (fun _ : Fin 7 => 1) : Fin 2 ⊕ Fin 7 → ℚ) = fun _ => 1 := by
      funext x
      cases x with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    have hh := qform 1 1 (fun _ => 1)
    dsimp only at hh
    simp only [W,mul_one] at hh
    have h : (∑ x,∑ y,(B x y : ℚ))=2*(e : ℚ) := by exact_mod_cast hedge
    rw [h] at hh
    simpa only [mul_one] using (lifted 1 1 (fun _ => 1)).trans
      (congrArg (fun t : ℚ => t/N^2) (show _=(e : ℚ) by simp only [mul_one]; linarith only [hh]))
  have denlo : (197/2000 : ℚ)<z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) := by
    have h : (197:ℚ)*N^2<2000*(e : ℚ) := by dsimp only [N]; exact_mod_cast helo
    rw [total,lt_div_iff₀ N₂]
    linarith only [h]
  have denhi : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ (1/9 : ℚ) := by
    have h : (9:ℚ)*(e : ℚ) ≤ N^2 := by dsimp only [N]; exact_mod_cast hehi
    rw [total,div_le_iff₀ N₂]
    linarith only [h]
  have hNhalf : (↑(n/2) : ℚ) ≤ N/2 := by
    have h : 2*(n/2) ≤ n := by omega
    have hr : 2*(↑(n/2):ℚ) ≤ N := by dsimp only [N]; exact_mod_cast h
    linarith
  have amin : a ≤ (13/50 : ℚ) := by
    have h : (50:ℚ)*(a₀:ℚ) ≤ 13*N := by dsimp only [N]; exact_mod_cast ha
    exact (div_le_iff₀ Np).2 (by linarith)
  have blo : (8/25:ℚ) < b := by
    have h : (8:ℚ)*N < 25*(b₀:ℚ) := by dsimp only [N]; exact_mod_cast hband
    exact (lt_div_iff₀ Np).2 (by linarith)
  have bmax : b < (69/200 : ℚ) := by
    have h : (200 : ℚ)*(b₀ : ℚ)<69*N := by dsimp only [N]; exact_mod_cast hb
    exact (div_lt_iff₀ Np).2 (by linarith)
  have kmin : a < s 0+s (0+2)+s (0+4) := by
    rw [tr]
    exact div_lt_div_of_pos_right (by exact_mod_cast hk.1) Np
  have kmax : s 0+s (0+2)+s (0+4) ≤ b := by
    rw [tr]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk.2) Np.le
  have bHiCut : b ≤ (13/40:ℚ) := by
    have h : (40:ℚ)*(b₀:ℚ) ≤ 13*N := by dsimp only [N]; exact_mod_cast hn.2
    exact (div_le_iff₀ Np).2 (by linarith only [h])
  have kc : (15/31:ℚ) ≤ a+(s 0+s (0+2)+s (0+4)) := by
    have hh : (15:ℚ)*N ≤ 31*((a₀:ℚ)+(s₀ 0+s₀ (0+2)+s₀ (0+4):ℕ)) := by
      dsimp only [N]
      exact_mod_cast hhalf
    rw [tr]
    simp only [a,←add_div,le_div_iff₀ Np]
    linarith only [hh]
  have bq (j : Fin 7) : b+(s (j+1)+s (j-1)) < (1/2 : ℚ) := by
    let q₀ := b₀+(s₀ (j+1)+s₀ (j-1))
    have ht : 2*q₀ < n := by
      have hh : 2*q₀ ≤ n-1 := htwo j
      have hn' := hn.1
      omega
    have hq : (2:ℚ)*(q₀:ℚ) < N := by dsimp only [N]; exact_mod_cast ht
    simp only [b,s,←add_div,div_lt_iff₀ Np]
    simp only [q₀,Nat.cast_add] at hq
    linarith only [hq]
  have cap (j : Fin 7) :
      L j ≤ s j*(1/2-b-(s (j+1)+s (j-1))) ∧
      R j ≤ s j*(1/2-a-(s (j+1)+s (j-1))) := by
    have one (r p : ℕ)
        (h : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ s₀ j*(n-1)) :
        (p : ℚ)/N^2 ≤ s j*(1/2-(r : ℚ)/N-(s (j+1)+s (j-1))) := by
      have h' : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ s₀ j*n :=
        h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hr : (2:ℚ)*p+2*(s₀ j:ℚ)*((r:ℚ)+((s₀ (j+1):ℚ)+s₀ (j-1))) ≤ (s₀ j:ℚ)*N := by
        dsimp only [N]; exact_mod_cast h'
      simp only [s]
      field_simp
      nlinarith only [hr]
    exact ⟨one b₀ (U j) (by simpa only [symU] using (hcap j).1),
      one a₀ (V j) (by simpa only [symV] using (hcap j).2)⟩
  have deg (j : Fin 7) : L j+R j+s j*(s (j+1)+s (j-1)) ≤ (69/200 : ℚ)*s j := by
    have H : 200*(U j+V j+s₀ j*(s₀ (j-1)+s₀ (j+1))) ≤ 69*n*s₀ j := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,cycrow,symU,symV] using hdeg (.inr j)
    have Hr : (200:ℚ)*((U j : ℚ)+(V j : ℚ)+(s₀ j : ℚ)*((s₀ (j-1):ℚ)+(s₀ (j+1):ℚ))) ≤ 69*N*(s₀ j : ℚ) := by dsimp only [N]; exact_mod_cast H
    simp only [L,R,s,←add_div,div_mul_div_comm,←pow_two]
    field_simp
    nlinarith only [Hr]
  have pair (j k : Fin 7) (hk : k=j+1 ∨ k=j+3) :
      L k+R k ≤ s k*(1/2-(s j+s (j+2)+s (j+4))) := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    have h := (_hpair j k hk).trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
    have hr : (2:ℚ)*((U k:ℚ)+V k)+2*(s₀ k:ℚ)*(t:ℚ) ≤ (s₀ k:ℚ)*N := by
      have h' : 2*(U k+V k)+2*s₀ k*t ≤ s₀ k*n := by
        simpa only [t,Fintype.sum_sum_type,Fin.sum_univ_two,symU,symV] using h
      dsimp only [N]
      exact_mod_cast h'
    rw [tr]
    simp only [L,R,s]
    field_simp
    nlinarith only [hr]
  have link (j : Fin 7) :
      s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧
      s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1) := by
    have one (p : ℕ) (F : Fin 7 → ℕ)
        (h : s₀ (j+1)*F j+s₀ j*F (j+1) ≤ p*s₀ j*s₀ (j+1)) :
        s (j+1)*((F j : ℚ)/N^2)+s j*((F (j+1):ℚ)/N^2) ≤ ((p:ℚ)/N)*s j*s (j+1) := by
      have hr : (s₀ (j+1):ℚ)*F j+(s₀ j:ℚ)*F (j+1) ≤ (p:ℚ)*s₀ j*s₀ (j+1) := by exact_mod_cast h
      simp only [s]
      field_simp
      nlinarith only [hr]
    exact ⟨one a₀ U (hadj 0 j),one b₀ V (hadj 1 j)⟩
  have rootA : a < 50*(1/2-b)*z := by
    have h := hrootCuts 0
    have h' : N^2*(a₀:ℚ) < 50*((↑(n/2):ℚ)-(b₀:ℚ))*(Z:ℚ) := h
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) Z)
    simp only [a,b,z]
    field_simp
    nlinarith only [h',ht]
  have rootB : b < 50*(1/2-a)*z := by
    have h := hrootCuts 1
    have h' : N^2*(b₀:ℚ) < 50*((↑(n/2):ℚ)-(a₀:ℚ))*(Z:ℚ) := by
      simpa only [show (1:Fin 2)-1=0 by decide,symZ] using h
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) Z)
    simp only [a,b,z]
    field_simp
    nlinarith only [h',ht]
  let S (F : Fin 7 → ℚ) (j : Fin 7) := F j + F (j+2) + F (j+4)
  let S₀ (F : Fin 7 → ℕ) (j : Fin 7) := F j + F (j+2) + F (j+4)
  let K := s₀ 0+s₀ (0+2)+s₀ (0+4)
  let k := s 0+s (0+2)+s (0+4)
  have trU (j : Fin 7) : S L j = (S₀ U j : ℚ)/N^2 := by
    simp only [S,S₀,L,Nat.cast_add,add_div]
  have trV (j : Fin 7) : S R j = (S₀ V j : ℚ)/N^2 := by
    simp only [S,S₀,R,Nat.cast_add,add_div]
  have pcut : k < 50*(1/2-b)*S R 0 := by
    have hp : N^2*(K:ℚ) < 50*(S₀ V 0:ℚ)*((↑(n/2):ℚ)-(b₀:ℚ)) := by
      have le : b₀ ≤ n/2 := by dsimp only [b₀]; omega
      have hnat : n^2*K < 50*S₀ V 0*(n/2-b₀) := hPk
      have hh := Nat.cast_lt (α:=ℚ).mpr hnat
      push_cast [Nat.cast_sub le] at hh
      exact hh
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) (S₀ V 0))
    rw [trV]
    change (s 0+s (0+2)+s (0+4)) < _
    rw [tr]
    simp only [b]
    field_simp
    nlinarith only [hp,ht]
  have pord : S L 0 ≤ S R 0 := by
    rw [trU,trV]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hP) N₂.le
  let J₀ := s₀ 0*(s₀ (0+1)+s₀ (0-1))+s₀ 2*(s₀ (2+1)+s₀ (2-1))+s₀ 4*(s₀ (4+1)+s₀ (4-1))
  have jeq : (∑ j,s j*s (j+1))-s 5*s 6 = (J₀:ℚ)/N^2 := by
    rw [ecyc]
    simp only [J₀,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.cast_add,Nat.cast_mul,s,add_zero]
    field_simp
    change
      (s₀ 0:ℚ)*s₀ 1+((s₀ 1:ℚ)*s₀ 2+((s₀ 2:ℚ)*s₀ 3+((s₀ 3:ℚ)*s₀ 4+
        ((s₀ 4:ℚ)*s₀ 5+((s₀ 5:ℚ)*s₀ 6+(s₀ 6:ℚ)*s₀ 0)))))-(s₀ 5:ℚ)*s₀ 6 =
      (s₀ 0:ℚ)*((s₀ 1:ℚ)+s₀ 6)+(s₀ 2:ℚ)*((s₀ 3:ℚ)+s₀ 1)+(s₀ 4:ℚ)*((s₀ 5:ℚ)+s₀ 3)
    ring
  have pcap (r p : ℕ) (h : p+J₀ ≤ K*((n-1)/2-r)) :
      (p:ℚ)/N^2 + ((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-(r:ℚ)/N) := by
    have hn' : ((n-1)/2:ℕ) ≤ n/2 := by omega
    have hn'' : (↑((n-1)/2):ℚ) ≤ N/2 := (Nat.cast_le.mpr hn').trans hNhalf
    have hp : (p:ℚ)+(J₀:ℚ) ≤ (K:ℚ)*(N/2-(r:ℚ)) := by
      have hr : r ≤ (n-1)/2 := by
        by_contra! hh
        rw [Nat.sub_eq_zero_of_le hh.le,mul_zero] at h
        have hk0 : 0 < K := by dsimp only [K]; have h0 := hpos 0; change 0 < s₀ 0 at h0; omega
        have hJ0 : 2*K ≤ J₀ := _hJ
        have hj : 0 < J₀ := by omega
        exact (not_le_of_gt hj) (by omega)
      have hh := Nat.cast_le (α:=ℚ).mpr h
      push_cast [Nat.cast_sub hr] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hn'' _) (Nat.cast_nonneg _))
    rw [jeq]
    change _ ≤ (s 0+s (0+2)+s (0+4)) * _
    rw [tr]
    field_simp
    change _ ≤ _ at hp
    nlinarith only [hp]
  have pcA : S L 0+((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-b) := by
    rw [trU]; exact pcap b₀ (S₀ U 0) hP0
  have pcB : S R 0+((∑ j,s j*s (j+1))-s 5*s 6) ≤ k*(1/2-a) := by
    rw [trV]; exact pcap a₀ (S₀ V 0) hP1
  have tc (x : Fin 2) (j : Fin 7) (h : j=0 ∨ 1/2 ≤ (m (.inl x):ℚ)/N+(s j+s (j+2)+s (j+4))) :
      (m (.inl x):ℚ)/N < 50*(1/2-(s j+s (j+2)+s (j+4))) *
        ((B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4)) : ℕ):ℚ)/N^2 := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    let X := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
    have hh : n/2 ≤ m (.inl x)+t := by
      rcases h with rfl|h
      · have hab : a₀ ≤ b₀ := hk.1.le.trans hk.2
        fin_cases x
        · exact hcover
        · exact hcover.trans (Nat.add_le_add_right hab _)
      · rw [tr,←add_div,le_div_iff₀ Np] at h
        have h' : (↑(n/2):ℚ) ≤ (m (.inl x):ℚ)+(t:ℚ) := hNhalf.trans (by linarith only [h])
        exact_mod_cast h'
    have ht := mul_le_mul_of_nonneg_right hNhalf (Nat.cast_nonneg (α:=ℚ) X)
    have hh' := htripleCuts x j hh
    rw [tr]
    change _ < 50*(1/2-(t:ℚ)/N)*(X:ℚ)/N^2
    field_simp
    dsimp only [t,X,N] at ht hh' ⊢
    nlinarith only [ht,hh']
  have tcA (j : Fin 7) (h : j=0 ∨ 1/2 ≤ a+(s j+s (j+2)+s (j+4))) :
      a < 50*(1/2-(s j+s (j+2)+s (j+4)))*S L j := by
    rw [trU,←mul_div_assoc]
    exact tc 0 j h
  have tcB (j : Fin 7) (h : j=0 ∨ 1/2 ≤ b+(s j+s (j+2)+s (j+4))) :
      b < 50*(1/2-(s j+s (j+2)+s (j+4)))*S R j := by
    rw [trV,←mul_div_assoc]
    exact tc 1 j h
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
        +(69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := by
      intro x
      cases x with
      | inl j => fin_cases j; exact ⟨hu0,hu1⟩; exact ⟨hv0,hv1⟩
      | inr j => exact hw j
    have weight : (∑ x,(m x:ℚ)*W x) = N*(a*u+b*v+∑ j,s j*w j) := by
      have entry (t : ℕ) (w : ℚ) : N*((t:ℚ)/N*w) = (t:ℚ)*w := by
        rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ Np.ne']
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one,a,b,s, mul_add,Finset.mul_sum,entry]
      rfl
    have h := hpad W hW
    change N^2 < 25*(∑ x,∑ y,(B x y:ℚ)*W x*W y)
      +(69/4)*N*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*W x) at h
    have hp : max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*W x) ≤
        N*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
      rw [mul_max_of_nonneg _ _ Np.le, mul_zero, weight]
      apply max_le_max_left
      linarith only [hNhalf]
    let E := (Z:ℚ)*u*v+(∑ j,(U j:ℚ)*w j)*u+(∑ j,(V j:ℚ)*w j)*v+
      ∑ j,(s₀ j:ℚ)*(s₀ (j+1):ℚ)*w j*w (j+1)
    let P := max 0 (1/2-(a*u+b*v+∑ j,s j*w j))
    rw [qform u v w] at h
    have hpp := mul_le_mul_of_nonneg_left hp (show 0 ≤ (69/4)*N by positivity)
    have hf : N^2 < 50*E+(69/4)*N*(N*P) := by
      have hh := h.trans_le (add_le_add (le_refl (25*(2*E))) hpp)
      nlinarith only [hh]
    rw [lifted]
    change (1/50:ℚ) < E/N^2+(69/200)*P
    calc
      (1/50:ℚ) = N^2/(50*N^2) := by field_simp
      _ < (50*E+(69/4)*N*(N*P))/(50*N^2) :=
        (div_lt_div_iff_of_pos_right (by positivity)).2 hf
      _ = E/N^2+(69/200)*P := by field_simp; ring
  have bothPairs (j : Fin 7) :=
    And.intro (pair j (j+1) (Or.inl rfl)) (pair j (j+3) (Or.inr rfl))
  by_cases h₁ : b ≤ (103/320 : ℚ)
  · exact lo a b z s L R a4 amin blo h₁ mass kmin kmax kc ktop spos bq elo ehi
      denlo denhi PosZ capA capB Pos cap deg bothPairs link rootA rootB pcut pord pcA pcB tcA tcB bad
  · by_cases h₂ : b ≤ (207/640 : ℚ)
    · exact mid a b z s L R a4 amin (lt_of_not_ge h₁) h₂ mass kmin kmax kc ktop spos bq elo ehi
        denlo denhi PosZ capA capB Pos cap deg bothPairs link rootA rootB pcut pord pcA pcB tcA tcB bad
    · exact hi a b z s L R a4 amin (lt_of_not_ge h₂) bHiCut mass kmin kmax kc ktop spos bq elo ehi
        denlo denhi PosZ capA capB Pos cap deg bothPairs link rootA rootB pcut pord pcA pcB tcA tcB bad

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
