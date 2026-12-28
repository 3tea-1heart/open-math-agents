import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-!
Split the larger root mass at 3/10 and 8/25. Use cuts of mass at least
one half with a single partial cell. Record the two root-pair cuts
and the cycle degree bounds explicitly.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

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
  1/4 < a → a ≤ b → a ≤ 13/50 → b < 69/200 → a+b < 5/8 → a+b+S=1 →
  b ≤ 3/10 →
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
  (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
    (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
    1/2 ≤ M f+m i*t → 1/50 < C (Function.update f i t)) →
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
  1/4 < a → a ≤ b → a ≤ 13/50 → b < 69/200 → a+b < 5/8 → a+b+S=1 →
  3/10 < b → b ≤ 8/25 →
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
  (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
    (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
    1/2 ≤ M f+m i*t → 1/50 < C (Function.update f i t)) →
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
  1/4 < a → a ≤ b → a ≤ 13/50 → b < 69/200 → a+b < 5/8 → a+b+S=1 →
  8/25 < b →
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
  (∀ (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ),
    (∀ x,f x=0 ∨ f x=1) → f i=0 → 0 ≤ t → t ≤ 1 →
    1/2 ≤ M f+m i*t → 1/50 < C (Function.update f i t)) →
  False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro low mid high a b z s L R
  dsimp only
  intro a4 ab bmax absum mass amax spos kb kmax km Epos Emax zpos ZX ZY
    edges edgesHi nonneg cap deg pair cut
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let m : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![a,b] s
  let M (f : Fin 2 ⊕ Fin 7 → ℚ) := ∑ x,m x*f x
  let C (f : Fin 2 ⊕ Fin 7 → ℚ) :=
    let u := f (.inl 0)
    let v := f (.inl 1)
    let w (j : Fin 7) := f (.inr j)
    z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
  have ap : 0 < a := by linarith only [a4]
  have bp : 0 < b := ap.trans_le ab
  have ha : 0 < 1/2-a := by linarith only [ab,bmax]
  have hb : 0 < 1/2-b := by linarith only [bmax]
  have hab : 1/2 ≤ a+b := by linarith only [a4,ab]
  have cutA : a/50 < z*(1/2-b) := by
    have h := cut ((1/2-b)/a) 1 (fun _ => 0)
      ⟨div_nonneg hb.le ap.le, (div_le_one ap).2 (by linarith only [hab])⟩
      ⟨zero_le_one, le_rfl⟩ (fun _ => ⟨le_rfl, zero_le_one⟩) (by
        simp only [mul_div_cancel₀ _ ap.ne',mul_one,mul_zero,Finset.sum_const_zero,add_zero]
        ring_nf
        exact le_rfl)
    simp only [mul_one,mul_zero,Finset.sum_const_zero,zero_mul,add_zero] at h
    rw [← mul_div_assoc,lt_div_iff₀ ap] at h
    simpa only [div_eq_mul_inv, one_mul, mul_comm a] using h
  have cutB : b/50 < z*(1/2-a) := by
    have h := cut 1 ((1/2-a)/b) (fun _ => 0)
      ⟨zero_le_one, le_rfl⟩
      ⟨div_nonneg ha.le bp.le, (div_le_one bp).2 (by linarith only [hab])⟩
      (fun _ => ⟨le_rfl, zero_le_one⟩) (by
        simp only [mul_div_cancel₀ _ bp.ne',mul_one,mul_zero,Finset.sum_const_zero,add_zero]
        ring_nf
        exact le_rfl)
    simp only [mul_one,mul_zero,Finset.sum_const_zero,zero_mul,add_zero] at h
    rw [← mul_div_assoc,lt_div_iff₀ bp] at h
    simpa only [div_eq_mul_inv, one_mul, mul_comm b] using h
  have posDeg (j : Fin 7) : 0 ≤ L j ∧ 0 ≤ R j ∧ Q j ≤ 69/200 := by
    obtain ⟨hl,hr⟩ := nonneg j
    refine ⟨hl,hr,(mul_le_mul_iff_left₀ (spos j)).mp ?_⟩
    have h := deg j
    rw [mul_comm (69/200 : ℚ) (s j)] at h
    dsimp only [Q]
    linarith only [hl,hr,h]
  have cutOne (i : Fin 2 ⊕ Fin 7) (f : Fin 2 ⊕ Fin 7 → ℚ) (t : ℚ)
      (hf : ∀ x,f x=0 ∨ f x=1) (hi : f i=0) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
      (hmass : 1/2 ≤ M f+m i*t) : 1/50 < C (Function.update f i t) := by
    classical
    let g := Function.update f i t
    have bounds (x : Fin 2 ⊕ Fin 7) : 0 ≤ g x ∧ g x ≤ 1 := by
      by_cases hx : x=i
      · subst x
        simpa [g] using And.intro ht₀ ht₁
      · rcases hf x with h | h <;> simp [g,Function.update_of_ne hx,h]
    have hsum : M g=M f+m i*t := by
      have hind : (∑ x : Fin 2 ⊕ Fin 7, if x=i then m i*t else 0)=m i*t := by
        rw [Finset.sum_ite_eq']
        simp
      dsimp only [M]
      rw [← hind, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x=i
      · subst x
        simp [g,hi]
      · simp [g,hx]
    apply cut (g (.inl 0)) (g (.inl 1)) (fun j => g (.inr j))
      (bounds _) (bounds _) (fun j => bounds (.inr j))
    rw [← hsum] at hmass
    simpa only [M,m,Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one] using hmass
  by_cases hb₁ : b ≤ 3/10
  · exact low a b z s L R a4 ab amax bmax absum mass hb₁ spos kb kmax km
      Epos Emax zpos ZX ZY edges edgesHi cutA cutB posDeg cap deg pair cutOne
  by_cases hb₂ : b ≤ 8/25
  · exact mid a b z s L R a4 ab amax bmax absum mass (lt_of_not_ge hb₁) hb₂ spos kb kmax km
      Epos Emax zpos ZX ZY edges edgesHi cutA cutB posDeg cap deg pair cutOne
  · exact high a b z s L R a4 ab amax bmax absum mass (lt_of_not_ge hb₂) spos kb kmax km
      Epos Emax zpos ZX ZY edges edgesHi cutA cutB posDeg cap deg pair cutOne

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
