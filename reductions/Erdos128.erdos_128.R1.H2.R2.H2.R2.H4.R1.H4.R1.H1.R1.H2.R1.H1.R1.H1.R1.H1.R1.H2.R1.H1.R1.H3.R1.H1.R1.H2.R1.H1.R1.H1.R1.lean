import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-! Split the larger root mass at 27/100 and 29/100.
The degree bound controls the extra edges needed to complete a cut. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

private theorem completeCut {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℚ) (M C : (I → ℚ) → ℚ) (d : ℚ)
    (mass : ∀ f, M f = ∑ x, m x*f x)
    (mp : ∀ x, 0 < m x) (mt : ∑ x,m x = 1)
    (grow : ∀ u v, (∀ x,0 ≤ u x) → (∀ x,u x ≤ v x) → (∀ x,v x ≤ 1) →
      C v ≤ C u + d*(M v-M u))
    (cut : ∀ i f t, (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
      1/2 ≤ M f+m i*t → 1/50 < C (Function.update f i t))
    (i : I) (f : I → ℚ) (t : ℚ) (hf : ∀ x,f x=0 ∨ f x=1)
    (hi : f i=0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/50 < C (Function.update f i t) + d*max 0 (1/2-(M f+m i*t)) := by
  classical
  have update (g : I → ℚ) (j : I) (r : ℚ) (hj : g j=0) :
      M (Function.update g j r) = M g + m j*r := by
    rw [mass, mass]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ (fun x => m x*g x) (Finset.mem_univ j)]
    simp only [Function.update_self, hj, mul_zero, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  by_cases enough : (1/2 : ℚ) ≤ M f+m i*t
  · rw [max_eq_left (by linarith only [enough]), mul_zero, add_zero]
    exact cut i f t hf hi ht ht' enough
  let u := Function.update f i t
  have u0 (x : I) : 0 ≤ u x := by
    by_cases hx : x=i
    · simpa [u,hx] using ht
    · dsimp only [u]
      rw [Function.update_of_ne hx]
      rcases hf x with h|h <;> simp [h]
  have finish (j : I) (g : I → ℚ) (r : ℚ)
      (hg : ∀ x,g x=0 ∨ g x=1) (hj : g j=0)
      (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : M g+m j*r=1/2)
      (hle : ∀ x,u x ≤ Function.update g j r x) :
      1/50 < C u+d*max 0 (1/2-(M f+m i*t)) := by
    have upper (x : I) : Function.update g j r x ≤ 1 := by
      by_cases hx : x=j
      · simpa [hx] using hr'
      · rw [Function.update_of_ne hx]
        rcases hg x with h|h <;> simp [h]
    have h := grow u (Function.update g j r) u0 hle upper
    rw [update g j r hj, hm, show M u=M f+m i*t from update f i t hi] at h
    rw [max_eq_right (by linarith only [enough])]
    exact (cut j g r hg hj hr hr' hm.ge).trans_le h
  by_cases one : (1/2 : ℚ) ≤ M f+m i
  · let r := (1/2-M f)/m i
    have eq : M f+m i*r=1/2 := by
      dsimp only [r]
      field_simp [(mp i).ne']
      ring
    have le : t ≤ r := le_of_not_gt fun h =>
      not_le_of_gt (mul_lt_mul_of_pos_left h (mp i)) (by linarith only [eq,enough])
    have hi' : r ≤ 1 := le_of_not_gt fun h => by
      have hh := mul_lt_mul_of_pos_left h (mp i)
      linarith only [eq, one, hh, mul_one (m i)]
    apply finish i f r hf hi (ht.trans le) hi' eq
    intro x
    by_cases hx : x=i
    · simpa [u,hx] using le
    · simp [u,Function.update_of_ne hx]
  let ind (A : Finset I) (x : I) : ℚ := if x∈A then 1 else 0
  let B := Finset.univ.filter (fun x => x=i ∨ f x=1)
  have hB : ind B = Function.update f i 1 := by
    funext x
    by_cases hx : x=i
    · simp [ind,B,hx]
    · rcases hf x with h|h <;> simp [ind,B,hx,h]
  let pool := (Finset.univ : Finset I).powerset.filter
    (fun A => B ⊆ A ∧ M (ind A) < 1/2)
  have Bmem : B ∈ pool := by
    simp only [pool,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    refine ⟨Finset.Subset.rfl,?_⟩
    rw [hB,update f i 1 hi,mul_one]
    exact lt_of_not_ge one
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image pool (fun A => M (ind A)) ⟨B,Bmem⟩
  have hAB : B ⊆ A := (Finset.mem_filter.mp hA).2.1
  have hmass : M (ind A) < 1/2 := (Finset.mem_filter.mp hA).2.2
  have existsMissing : ∃ j : I, j∉A := by
    by_contra! h
    have eq : ind A = fun _ => 1 := by funext x; simp [ind,h x]
    rw [eq,mass] at hmass
    simp only [mul_one,mt] at hmass
    norm_num at hmass
  obtain ⟨j,hj⟩ := existsMissing
  have hj' : ind A j=0 := by simp [ind,hj]
  have insertEq : ind (insert j A) = Function.update (ind A) j 1 := by
    funext x
    by_cases hx : x=j <;> simp [ind,hx,Function.update_of_ne]
  have up : (1/2 : ℚ) ≤ M (ind A)+m j := by
    by_contra! hh
    have mm : insert j A ∈ pool := by
      simp only [pool,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
      refine ⟨hAB.trans (Finset.subset_insert _ _),?_⟩
      simpa [insertEq,update (ind A) j 1 hj'] using hh
    have le := hmax (insert j A) mm
    rw [insertEq,update (ind A) j 1 hj',mul_one] at le
    linarith only [le,mp j]
  let r := (1/2-M (ind A))/m j
  have hr : 0 ≤ r := div_nonneg (by linarith only [hmass]) (mp j).le
  have hr' : r ≤ 1 := (div_le_iff₀ (mp j)).2 (by linarith only [up,mul_one (m j),one_mul (m j)])
  have eq : M (ind A)+m j*r=1/2 := by
    dsimp only [r]
    field_simp [(mp j).ne']
    ring
  apply finish j (ind A) r (fun x => by by_cases hx : x∈A <;> simp [ind,hx]) hj' hr hr' eq
  intro x
  have bOne : u x ≤ 1 := by
    by_cases hxi : x=i
    · simpa [u,hxi] using ht'
    · rcases hf x with h|h <;> simp [u,Function.update_of_ne hxi,h]
  by_cases hx : x∈B
  · have ha := hAB hx
    have hxj : x≠j := fun h => hj (h ▸ ha)
    simpa [Function.update_of_ne hxj,ind,ha] using bOne
  · have hxi : x≠i := by
      intro h
      exact hx (by simp [B,h])
    have hz : f x=0 := (hf x).resolve_right (fun h => hx (by simp [B,h]))
    dsimp only [u]
    rw [Function.update_of_ne hxi,hz]
    by_cases hxj : x=j
    · simpa [hxj] using hr
    · rw [Function.update_of_ne hxj]
      by_cases ha : x∈A <;> simp [ind,ha]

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
  1/4 < a → a ≤ b → a ≤ 13/50 → (27/100 < b ∧ b ≤ 29/100) → a+b+S=1 →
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
  1/4 < a → a ≤ b → a ≤ 13/50 → (29/100 < b ∧ b ≤ 3/10) → a+b+S=1 →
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
  False


theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro low mid high a b z s L R
  dsimp only
  intro ha hab ha' hb' _hab' hmass hb hs hk hk' hK he he' hz hX hY hd hd'
    hza hzb hpos hcap hdeg hpair hcut
  let I := Fin 2 ⊕ Fin 7
  let m : I → ℚ := Sum.elim ![a,b] s
  let M (f : I → ℚ) := ∑ x,m x*f x
  let C (f : I → ℚ) :=
    let u := f (.inl 0)
    let v := f (.inl 1)
    let w (j : Fin 7) := f (.inr j)
    z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
  let d : ℚ := 69/200
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  have mp (x : I) : 0 < m x := by
    cases x with
    | inl x =>
      fin_cases x
      · change 0 < a
        linarith only [ha]
      · change 0 < b
        linarith only [ha,hab]
    | inr j => exact hs j
  have mt : ∑ x,m x=1 := by
    change (∑ x : Fin 2 ⊕ Fin 7, m x)=1
    simpa only [m,Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hmass
  have rootA : z+X ≤ d*a := by
    apply hX.trans
    rw [mul_comm a b]
    exact mul_le_mul_of_nonneg_right hb'.le (mp (.inl 0)).le
  have rootB : z+Y ≤ d*b := by
    apply hY.trans
    exact mul_le_mul_of_nonneg_right (hab.trans hb'.le) (mp (.inl 1)).le
  have entry (j : Fin 7) : L j ≤ a*s j ∧ R j ≤ b*s j := by
    have q0 : 0 ≤ Q j := add_nonneg (hs _).le (hs _).le
    have ca : max 0 (1/2-b-Q j) ≤ a := max_le (mp (.inl 0)).le (by linarith only [ha,hab,q0])
    have cb : max 0 (1/2-a-Q j) ≤ b := max_le (mp (.inl 1)).le (by linarith only [ha,hab,q0])
    exact ⟨(hcap j).1.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left ca (hs j).le),
      (hcap j).2.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left cb (hs j).le)⟩
  have grow (u v : I → ℚ) (hu : ∀ x,0 ≤ u x) (huv : ∀ x,u x ≤ v x)
      (hv : ∀ x,v x ≤ 1) : C v ≤ C u+d*(M v-M u) := by
    let w (x : I) := v x-u x
    let wC (j : Fin 7) := w (.inr j)
    have w0 (x : I) : 0 ≤ w x := sub_nonneg.mpr (huv x)
    have pair (x y : I) (e : ℚ) (he0 : 0 ≤ e) :
        e*v x*v y ≤ e*u x*u y+e*(w x+w y) := by
      have h₁ := mul_le_mul_of_nonneg_left (hv y) (w0 x)
      have h₂ := mul_le_mul_of_nonneg_right ((huv x).trans (hv x)) (w0 y)
      have hh : v x*v y ≤ u x*u y+(w x+w y) := by
        dsimp only [w] at *
        nlinarith only [h₁,h₂]
      calc
        e*v x*v y = e*(v x*v y) := by ring
        _ ≤ e*(u x*u y+(w x+w y)) := mul_le_mul_of_nonneg_left hh he0
        _ = _ := by ring
    have hz' := pair (.inl 0) (.inl 1) z hz
    have hl := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
      pair (.inr j) (.inl 0) (L j) (hpos j).1)
    have hr := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
      pair (.inr j) (.inl 1) (R j) (hpos j).2.1)
    have hc := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
      pair (.inr j) (.inr (j+1)) (s j*s (j+1)) (mul_nonneg (hs j).le (hs (j+1)).le))
    have shift : (∑ j : Fin 7,s j*s (j+1)*wC (j+1)) =
        ∑ j : Fin 7,s (j-1)*s j*wC j := by
      simpa [Equiv.coe_addRight,add_sub_cancel_right] using
        (Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => s (j-1)*s j*wC j))
    have cycle : (∑ j : Fin 7,s j*s (j+1)*(wC j+wC (j+1))) =
        ∑ j : Fin 7,s j*Q j*wC j := by
      simp only [mul_add,Finset.sum_add_distrib,shift]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [Q]; ring
    change (∑ j : Fin 7,s j*s (j+1)*v (.inr j)*v (.inr (j+1))) ≤
      ∑ j : Fin 7,(s j*s (j+1)*u (.inr j)*u (.inr (j+1))+
        s j*s (j+1)*(wC j+wC (j+1))) at hc
    rw [Finset.sum_add_distrib,cycle] at hc
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul] at hl hr
    have rows := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) =>
      mul_le_mul_of_nonneg_right (hdeg j) (w0 (.inr j)))
    change (∑ j : Fin 7,(L j+R j+s j*Q j)*wC j) ≤
      ∑ j : Fin 7,d*s j*wC j at rows
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum] at rows
    have ha₀ := mul_le_mul_of_nonneg_right rootA (w0 (.inl 0))
    have hb₀ := mul_le_mul_of_nonneg_right rootB (w0 (.inl 1))
    have hm : M v-M u = a*w (.inl 0)+b*w (.inl 1)+∑ j,s j*wC j := by
      change (∑ x : Fin 2 ⊕ Fin 7,m x*v x)-(∑ x : Fin 2 ⊕ Fin 7,m x*u x) = _
      simp only [m,Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one,wC,w,mul_sub,Finset.sum_sub_distrib]
      ring
    rw [hm]
    dsimp only [C]
    simp only [mul_add,add_mul,mul_assoc] at hz' hl hr hc ha₀ hb₀ ⊢
    linarith only [hz',hl,hr,hc,ha₀,hb₀,rows]
  have full := completeCut m M C d (fun _ => rfl) mp mt grow hcut
  by_cases bh : b ≤ 27/100
  · exact low a b z s L R ha hab ha' bh hmass hs hk hk' hK he he' hz hX hY hd hd'
      hza hzb hpos hcap hdeg hpair entry full
  by_cases bh' : b ≤ 29/100
  · exact mid a b z s L R ha hab ha' ⟨lt_of_not_ge bh,bh'⟩ hmass hs hk hk' hK he he' hz hX hY hd hd'
      hza hzb hpos hcap hdeg hpair entry full
  · exact high a b z s L R ha hab ha' ⟨lt_of_not_ge bh',hb⟩ hmass hs hk hk' hK he he' hz hX hY hd hd'
      hza hzb hpos hcap hdeg hpair entry full

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
