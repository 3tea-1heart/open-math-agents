import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Divide masses by the order and edge counts by its square. The cycle
block is fixed by its class masses. Keep only the fifteen other edge
counts, and split the remaining boxes by the smaller root mass.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  1/4 < a → a ≤ b → b < 69/200 → a+b < 5/8 → a+b+S=1 →
  a ≤ 13/50 →
  (∀ j,0<s j) → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) → 1/2 ≤ a*u+b*v+∑ j,s j*w j →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)) →
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  1/4 < a → a ≤ b → b < 69/200 → a+b < 5/8 → a+b+S=1 →
  13/50 < a → a ≤ 7/25 →
  (∀ j,0<s j) → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) → 1/2 ≤ a*u+b*v+∑ j,s j*w j →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)) →
  False

def H3 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  1/4 < a → a ≤ b → b < 69/200 → a+b < 5/8 → a+b+S=1 →
  7/25 < a →
  (∀ j,0<s j) → b<K 0 → K 0<3/8 → (∀ j,K j ≤ K 0) →
  3/500<E → E<11/250 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) → 1/2 ≤ a*u+b*v+∑ j,s j*w j →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)) →
  False

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro low mid high n e m B
  dsimp only
  intro hn heven helo hehi hmass hpos _ha hab ha4 _hroot hrootHi hb hrlo hrhi
    _hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap hpair hcut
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
  have ab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hab) Np.le
  have bmax : b<(69/200 : ℚ) := by
    have h : (200 : ℚ)*(b₀ : ℚ)<69*N := by dsimp only [N]; exact_mod_cast hb
    exact (div_lt_iff₀ Np).2 (by linarith only [h])
  have abmax : a+b<(5/8 : ℚ) := by
    have h : (8:ℚ)*((a₀ : ℚ)+(b₀ : ℚ))<5*N := by dsimp only [N]; exact_mod_cast hrootHi
    simp only [a,b,←add_div,div_lt_iff₀ Np]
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
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) (hm : 1/2 ≤ a*u+b*v+∑ j,s j*w j) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have wh (i) : 0 ≤ W i ∧ W i ≤ 1 := by
      cases i with
      | inl i => fin_cases i <;> assumption
      | inr j => exact hw j
    have hh : (2:ℚ)*((n/2 : ℕ) : ℚ)=N := by dsimp only [N]; exact_mod_cast heven
    have hmw : ((n/2 : ℕ) : ℚ) ≤ ∑ j,(m j : ℚ)*W j := by
      simp only [a,b,s,div_mul_eq_mul_div,←Finset.sum_div,←add_div,le_div_iff₀ Np] at hm
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      change _ ≤ (a₀ : ℚ)*u+(b₀ : ℚ)*v+∑ j,(s₀ j : ℚ)*w j
      linarith only [hh,hm]
    have h := hcut W wh hmw
    rw [qform u v w] at h
    rw [lifted,lt_div_iff₀ N₂]
    linarith only [h]
  by_cases h₁ : a ≤ 13/50
  · exact low a b z s L R a4 ab bmax abmax mass h₁ spos kmin kmax ktop elo ehi
      PosZ capA capB denlo denhi Pos cap deg pair bad
  · by_cases h₂ : a ≤ 7/25
    · exact mid a b z s L R a4 ab bmax abmax mass (lt_of_not_ge h₁) h₂ spos kmin kmax ktop elo ehi
        PosZ capA capB denlo denhi Pos cap deg pair bad
    · exact high a b z s L R a4 ab bmax abmax mass (lt_of_not_ge h₂) spos kmin kmax ktop elo ehi
        PosZ capA capB denlo denhi Pos cap deg pair bad

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
