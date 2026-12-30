import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Normalize class masses and edge counts, then split the larger root
mass at 26 percent. The degree cap bounds the cost of completing a cut. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

private lemma fillCut {C : Type} [Fintype C]
    (m : C → ℚ) (B : C → C → ℚ) (N : ℚ) (w : C → ℚ)
    (hN : 0 < N) (hM : ∑ i,m i = N)
    (hB : ∀ i j, 0 ≤ B i j) (hsym : ∀ i j, B i j = B j i)
    (hdeg : ∀ i,(∑ j,B i j) ≤ (69/200)*N*m i)
    (hw : ∀ i,0 ≤ w i ∧ w i ≤ 1)
    (hcut : ∀ v : C → ℚ,(∀ i,0 ≤ v i ∧ v i ≤ 1) → N/2 ≤ ∑ i,m i*v i →
      N^2 < 25*∑ i,∑ j,B i j*v i*v j) :
    N^2 < 25*(∑ i,∑ j,B i j*w i*w j) +
      50*(69/200)*N*max 0 (N/2-∑ i,m i*w i) := by
  by_cases h : N/2 ≤ ∑ i,m i*w i
  · simpa only [max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero] using hcut w hw h
  have h' : (∑ i,m i*w i) < N/2 := lt_of_not_ge h
  let d := N/2-∑ i,m i*w i
  let r := N-∑ i,m i*w i
  have hd : 0 < d := sub_pos.mpr h'
  have hdr : d ≤ r := by dsimp only [d,r]; linarith
  have hr : 0 < r := hd.trans_le hdr
  let t := d/r
  have ht : t*r=d := div_mul_cancel₀ d hr.ne'
  have ht0 : 0 ≤ t := div_nonneg hd.le hr.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hdr)
  let D (i : C) := t*(1-w i)
  let v (i : C) := w i+D i
  have hD (i : C) : 0 ≤ D i := mul_nonneg ht0 (sub_nonneg.mpr (hw i).2)
  have hv (i : C) : 0 ≤ v i ∧ v i ≤ 1 := by
    refine ⟨add_nonneg (hw i).1 (hD i),?_⟩
    have hh := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr (hw i).2)
    dsimp only [v,D]
    linarith only [hh]
  have hfill : (∑ i,m i*D i)=d := by
    calc
      _ = t*(∑ i,(m i-m i*w i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [D]
        ring
      _ = d := by rw [Finset.sum_sub_distrib,hM]; exact ht
  have hvM : N/2 ≤ ∑ i,m i*v i := by
    simp only [v,mul_add,Finset.sum_add_distrib,hfill,d]
    linarith
  have point (i j : C) :
      B i j*v i*v j ≤ B i j*w i*w j + (B i j*D i+B j i*D j) := by
    rw [hsym j i]
    have h1 := mul_le_mul_of_nonneg_left (hv j).2 (hD i)
    have h2 := mul_le_mul_of_nonneg_right (hw i).2 (hD j)
    have hj : v j=w j+D j := rfl
    have hi : v i=w i+D i := rfl
    rw [hi]
    have hh : (w i+D i)*v j ≤ w i*w j+(D i+D j) := by
      conv_lhs => rw [add_mul]
      rw [hj, mul_add]
      linarith only [h1,h2]
    linear_combination (norm := ring_nf) (mul_le_mul_of_nonneg_left hh (hB i j))
    exact le_rfl
  have degsum : (∑ i,(∑ j,B i j)*D i) ≤ (69/200)*N*d := by
    rw [←hfill,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_right (hdeg i) (hD i)))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => point i j))
  simp only [Finset.sum_add_distrib,←Finset.sum_mul] at hsum
  rw [Finset.sum_comm (f := fun i j => B j i*D j)] at hsum
  simp only [←Finset.sum_mul] at hsum
  have hbad := hcut v hv hvM
  rw [max_eq_right hd.le]
  change _ < _ + 50*(69/200)*N*d
  linarith only [hbad,hsum,degsum]

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 →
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
  13/50 < b →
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
  False

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro low high n e m B
  dsimp only
  intro _hn heven helo hehi hmass hpos _ha hab ha4 hroot _hrootHi _hb _hband _hband'
    hsplit hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1
    hcap hpair htab _hrootCuts _htripleCuts _hpartial hcut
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
  have alo : (23/100 : ℚ) < a := by
    have h : N < 2*((a₀ : ℚ)+(b₀ : ℚ)) := by dsimp only [N]; exact_mod_cast hroot
    have hb : (100 : ℚ)*(b₀ : ℚ) ≤ 27*N := by dsimp only [N]; exact_mod_cast hsplit
    exact (lt_div_iff₀ Np).2 (by linarith only [h,hb])
  have ab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hab) Np.le
  have ahi : a ≤ 1/4 := by
    have h : (4 : ℚ)*(a₀ : ℚ) ≤ N := by dsimp only [N]; exact_mod_cast ha4
    exact (div_le_iff₀ Np).2 (by linarith only [h])
  have bhi : b ≤ 27/100 := by
    have h : (100 : ℚ)*(b₀ : ℚ) ≤ 27*N := by dsimp only [N]; exact_mod_cast hsplit
    exact (div_le_iff₀ Np).2 (by linarith only [h])
  have ablo : (1/2 : ℚ)<a+b := by
    have h : N < 2*((a₀ : ℚ)+(b₀ : ℚ)) := by dsimp only [N]; exact_mod_cast hroot
    simp only [a,b,←add_div,lt_div_iff₀ Np]
    linarith only [h]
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
  have cover : (1/2 : ℚ) ≤ a+(s 0+s (0+2)+s (0+4)) := by
    have hh : (2 : ℚ)*((n/2 : ℕ) : ℚ)=N := by dsimp only [N]; exact_mod_cast heven
    have h : ((n/2 : ℕ) : ℚ) ≤ (a₀ : ℚ)+↑(s₀ 0+s₀ (0+2)+s₀ (0+4)) := by
      exact_mod_cast hcover
    simp only [a,tr,←add_div,le_div_iff₀ Np]
    linarith only [h,hh]
  have kmin : b<s 0+s (0+2)+s (0+4) := by
    simp only [b,tr,div_lt_div_iff_of_pos_right Np]
    exact_mod_cast hk
  have kmax : s 0+s (0+2)+s (0+4)<(3/8 : ℚ) := by
    have h : (8:ℚ)*((s₀ 0+s₀ (0+2)+s₀ (0+4) : ℕ) : ℚ)<3*N := by dsimp only [N]; exact_mod_cast hkHi
    rw [tr,div_lt_iff₀ Np]
    linarith only [h]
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
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,zero_add] using hroot0
    simp only [a,b,z,div_mul_div_comm,←pow_two]
    simp only [L,←Finset.sum_div,←add_div,div_le_div_iff_of_pos_right N₂]
    exact_mod_cast h
  have capB : z+(∑ j,R j) ≤ a*b := by
    have h : Z+(∑ j,V j) ≤ a₀*b₀ := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,hdiag,add_zero,symZ] using hroot1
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
  have cap (j : Fin 7) :
      L j ≤ s j*max 0 (1/2-b-(s (j-1)+s (j+1))) ∧
      R j ≤ s j*max 0 (1/2-a-(s (j-1)+s (j+1))) := by
    have one (r : ℕ) (p : ℕ)
        (h : 2*p ≤ s₀ j*(n-2*(r+(s₀ (j+1)+s₀ (j-1))))) :
        (p : ℚ)/N^2 ≤ s j*max 0 (1/2-(r : ℚ)/N-(s (j-1)+s (j+1))) := by
      let q : ℕ := r+(s₀ (j+1)+s₀ (j-1))
      change 2*p ≤ s₀ j*(n-2*q) at h
      by_cases hq : 2*q ≤ n
      · have hh : (2:ℚ)*(p : ℚ) ≤ (s₀ j : ℚ)*(N-2*(q : ℚ)) := by
          have H : ((2*p : ℕ) : ℚ) ≤ ((s₀ j*(n-2*q) : ℕ) : ℚ) := Nat.cast_le.mpr h
          push_cast [Nat.cast_sub hq] at H
          exact H
        have inner : (1/2-(r : ℚ)/N-(s (j-1)+s (j+1)))=(N-2*(q : ℚ))/(2*N) := by
          simp only [s,q,Nat.cast_add]
          field_simp
          ring
        have innerNonneg : 0 ≤ (N-2*(q : ℚ))/(2*N) := by
          have hh' : (2:ℚ)*(q : ℚ) ≤ N := by dsimp only [N]; exact_mod_cast hq
          exact div_nonneg (sub_nonneg.mpr hh') (by positivity)
        simp only [inner,max_eq_right innerNonneg,s]
        field_simp
        nlinarith only [hh]
      · have hp : p=0 := by
          rw [Nat.sub_eq_zero_of_le (by omega),mul_zero] at h
          omega
        rw [hp]
        simp only [Nat.cast_zero,zero_div]
        exact mul_nonneg (spos j).le (le_max_left _ _)
    exact ⟨one b₀ (U j) (by simpa only [symU] using (hcap j).1),
      one a₀ (V j) (by simpa only [symV] using (hcap j).2)⟩
  have deg (j : Fin 7) : L j+R j+s j*(s (j-1)+s (j+1)) ≤ (69/200 : ℚ)*s j := by
    have H : 200*(U j+V j+s₀ j*(s₀ (j-1)+s₀ (j+1))) ≤ 69*n*s₀ j := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,cycrow,symU,symV] using hdeg (.inr j)
    have Hr : (200:ℚ)*((U j : ℚ)+(V j : ℚ)+(s₀ j : ℚ)*((s₀ (j-1):ℚ)+(s₀ (j+1):ℚ))) ≤ 69*N*(s₀ j : ℚ) := by dsimp only [N]; exact_mod_cast H
    simp only [L,R,s,←add_div,div_mul_div_comm,←pow_two]
    field_simp
    nlinarith only [Hr]
  have pair (j : Fin 7) :
      L (j+1)+R (j+1) ≤ s (j+1)*(1/2-(s j+s (j+2)+s (j+4))) ∧
      L (j+3)+R (j+3) ≤ s (j+3)*(1/2-(s j+s (j+2)+s (j+4))) := by
    let t := s₀ j+s₀ (j+2)+s₀ (j+4)
    have lo : 2*t ≤ n := by
      have hm : t ≤ s₀ 0+s₀ (0+2)+s₀ (0+4) := hmax j
      change 8*(s₀ 0+s₀ (0+2)+s₀ (0+4))<3*n at hkHi
      omega
    have row (k : Fin 7) (hk : 2*(U k+V k) ≤ s₀ k*(n-2*t)) :
        L k+R k ≤ s k*(1/2-(s j+s (j+2)+s (j+4))) := by
      have hr : (2:ℚ)*((U k : ℚ)+(V k : ℚ)) ≤ (s₀ k : ℚ)*(N-2*(t : ℚ)) := by
        have H : ((2*(U k+V k) : ℕ) : ℚ) ≤ ((s₀ k*(n-2*t) : ℕ) : ℚ) := Nat.cast_le.mpr hk
        push_cast [Nat.cast_sub lo] at H
        exact H
      rw [tr]
      change _ ≤ s k*(1/2-(t : ℚ)/N)
      simp only [L,R,s,←add_div]
      field_simp
      nlinarith only [hr]
    exact ⟨row (j+1) (by simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,symU,symV] using (hpair j).1),
      row (j+3) (by simpa only [Fintype.sum_sum_type,Fin.sum_univ_two,symU,symV] using (hpair j).2)⟩
  have entry (j : Fin 7) : L j ≤ a*s j ∧ R j ≤ b*s j := by
    constructor
    · simp only [L,a,s,div_mul_div_comm,←pow_two,div_le_div_iff_of_pos_right N₂]
      exact_mod_cast (hsym (.inl 0) (.inr j)).2
    · simp only [R,b,s,div_mul_div_comm,←pow_two,div_le_div_iff_of_pos_right N₂]
      exact_mod_cast (hsym (.inl 1) (.inr j)).2
  have tab (j : Fin 7) (hj : j=0∨j=2∨j=4) :
      L j ≤ s j*(1/2-b-(s (j-1)+s (j+1))) ∧
      R j ≤ s j*(1/2-a-(s (j-1)+s (j+1))) := by
    have one (p r : ℕ)
        (h : 2*p+2*s₀ j*(r+(s₀ (j+1)+s₀ (j-1))) ≤ n*s₀ j) :
        (p : ℚ)/N^2 ≤ s j*(1/2-(r : ℚ)/N-(s (j-1)+s (j+1))) := by
      have hh : (2 : ℚ)*(p : ℚ)+2*(s₀ j : ℚ)*((r : ℚ)+
          ((s₀ (j+1) : ℚ)+(s₀ (j-1) : ℚ))) ≤ N*(s₀ j : ℚ) := by
        dsimp only [N]
        exact_mod_cast h
      simp only [s]
      field_simp
      nlinarith only [hh]
    exact ⟨one (U j) b₀ (by simpa only [symU] using (htab j hj).1),
      one (V j) a₀ (by simpa only [symV] using (htab j hj).2)⟩
  have half : (2:ℚ)*((n/2 : ℕ) : ℚ)=N := by dsimp only [N]; exact_mod_cast heven
  have fullCut (W : Fin 2 ⊕ Fin 7 → ℚ) (wh : ∀ i,0 ≤ W i ∧ W i ≤ 1)
      (wm : N/2 ≤ ∑ i,(m i : ℚ)*W i) :
      N^2 < 25*∑ i,∑ j,(B i j : ℚ)*W i*W j := by
    exact hcut W wh (by linarith only [half,wm])
  have massN : (∑ i,(m i : ℚ))=N := by dsimp only [N]; exact_mod_cast hmass
  have degN (i : Fin 2 ⊕ Fin 7) : (∑ j,(B i j : ℚ)) ≤ (69/200)*N*(m i : ℚ) := by
    have h : (200:ℚ)*(∑ j,(B i j : ℚ)) ≤ 69*N*(m i : ℚ) := by
      dsimp only [N]
      exact_mod_cast hdeg i
    linarith only [h]
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)+
        (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have wh (i) : 0 ≤ W i ∧ W i ≤ 1 := by
      cases i with
      | inl i => fin_cases i <;> assumption
      | inr j => exact hw j
    have scaleM : a*u+b*v+(∑ j,s j*w j) = (∑ i,(m i : ℚ)*W i)/N := by
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      change _ = ((a₀ : ℚ)*u+(b₀ : ℚ)*v+∑ j,(s₀ j : ℚ)*w j)/N
      simp only [a,b,s,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
    have scaleD : max 0 (1/2-(a*u+b*v+∑ j,s j*w j)) =
        (max 0 (N/2-∑ i,(m i : ℚ)*W i))/N := by
      rw [scaleM,←max_div_div_right Np.le,zero_div]
      congr 1
      field_simp
    have h := fillCut (fun i => (m i : ℚ)) (fun i j => (B i j : ℚ)) N W Np
      massN (fun _ _ => Nat.cast_nonneg _)
      (fun i j => congrArg (fun x : ℕ => (x : ℚ)) (sym i j)) degN wh fullCut
    rw [qform u v w] at h
    rw [lifted,scaleD]
    generalize max 0 (N/2-∑ i,(m i : ℚ)*W i) = d at h ⊢
    rw [show (69/200 : ℚ)*(d/N)=((69/200)*N*d)/N^2 by field_simp,
      ←add_div,lt_div_iff₀ N₂]
    linarith only [h]
  by_cases hb : b ≤ 13/50
  · exact low a b z s L R alo ab ahi bhi ablo mass hb spos cover kmin kmax ktop elo ehi
      PosZ capA capB denlo denhi Pos entry cap deg pair tab bad
  · exact high a b z s L R alo ab ahi bhi ablo mass (lt_of_not_ge hb) spos cover kmin kmax ktop elo ehi
      PosZ capA capB denlo denhi Pos entry cap deg pair tab bad

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
