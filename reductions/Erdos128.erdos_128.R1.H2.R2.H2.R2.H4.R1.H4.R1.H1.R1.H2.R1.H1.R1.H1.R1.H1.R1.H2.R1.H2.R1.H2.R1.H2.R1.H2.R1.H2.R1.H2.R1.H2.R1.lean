import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use cuts with one full block, or with one fractional block and a cycle subset.
The two complementary cycle sets bound the edge budget. Combining both fractional
block fills gives a bound for each cycle subset. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (e E w x y : ℚ), 1/50 < x → 1/50 < y+w →
    e+E+x+y ≤ 1/9 → 16/225 ≤ e+E-w → False

def H2 : Prop :=
  ∀ (a b e : ℚ) (s u v : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4)
  let h := min (1/2) (b+t 0)
  let E := ∑ j,s j*s (j+1)
  let D := E+e+(∑ j,u j)+(∑ j,v j)
  let p (c : Bool) := if c then b else a
  let z (c : Bool) j := if c then v j else u j
  let M (I : Finset (Fin 7)) := ∑ j∈I,s j
  let w (j k : Fin 7) := if j+1=k ∨ k+1=j then s j*s k else 0
  let W (I : Finset (Fin 7)) := ∑ j∈I,∑ k∈I,w j k
  let Z c (I : Finset (Fin 7)) := ∑ j∈I,z c j
  13/27≤h → a<b → 200*b<69 → 93<500*a → 1<2*(a+b) → 8*(a+b)<5 →
  a+b+(∑ j,s j)=1 → (∀ j,0<s j) →
  197/2000<D → 9*D≤1 → 3<500*E → 250*E<11 →
  0≤e → e≤a*b → a<50*(h-b)*e → b<50*(h-a)*e →
  (∀ j,0≤u j ∧ 0≤v j) →
  (∀ j,u j ≤ s j*(h-b-s (j+1)-s (j-1))) →
  (∀ j,v j ≤ s j*(h-a-s (j+1)-s (j-1))) →
  (∀ j,a+t j<h) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<h) →
  (∀ j,t j≤t 0) →
  1<50*(v 0+v 2+v 4) → 1<50*(v 1+v 3+v 5+v 6+s 5*s 6) →
  (b+t 0≤1/2 → 1<50*(u 1+u 3+u 5+u 6+s 5*s 6)) →
  e+E-s 5*s 6<16/225 →
  (∀ I,M I≤h → h≤a+M I → (a+b)*(1-25*W I)<50*(h-M I)*(1/9-e-E)) →
  (∀ I c,h≤p c+M I → 1<25*(W I+2*Z c I)) →
  (∀ I c,M I≤h → h≤p c+M I → p c<25*(p c*W I+2*(h-M I)*Z c I)) →
  (∀ I c,p c+M I≤h → h≤a+b+M I →
    p (!c)<25*(p (!c)*(W I+2*Z c I)+2*(h-p c-M I)*(e+Z (!c) I))) →
  (∀ I c k,k∉I → p c+M I≤h → h≤p c+M I+s k →
    s k<25*(s k*(W I+2*Z c I)+2*(h-p c-M I)*(z c k+∑ j∈I,w j k))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget solve
  classical
  intro a b e s u v
  dsimp only
  intro hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap
    ea eb uvn uc vc ta pairs top vT vC uC whole frac
  let t (j : Fin 7) := s j+s (j+2)+s (j+4)
  let h := min (1/2) (b+t 0)
  let E := ∑ j,s j*s (j+1)
  let D := E+e+(∑ j,u j)+(∑ j,v j)
  let p (c : Bool) := if c then b else a
  let z (c : Bool) j := if c then v j else u j
  let M (I : Finset (Fin 7)) := ∑ j∈I,s j
  let w (j k : Fin 7) := if j+1=k ∨ k+1=j then s j*s k else 0
  let W (I : Finset (Fin 7)) := ∑ j∈I,∑ k∈I,w j k
  let Z c (I : Finset (Fin 7)) := ∑ j∈I,z c j
  let m := Sum.elim s p
  let q (x y : Sum (Fin 7) Bool) : ℚ :=
    match x,y with
    | .inl j,.inl k => w j k
    | .inl j,.inr c | .inr c,.inl j => z c j
    | .inr c,.inr d => if c=d then 0 else e
  let F (I : Finset (Fin 7)) : Finset (Sum (Fin 7) Bool) :=
    I.map ⟨Sum.inl, Sum.inl_injective⟩
  have rootNot (I : Finset (Fin 7)) (c : Bool) : Sum.inr c ∉ F I := by
    simp [F]
  have cycNot (I : Finset (Fin 7)) (k : Fin 7) (nk : k ∉ I) : Sum.inl k ∉ F I := by
    simpa [F] using nk
  have m0 (I : Finset (Fin 7)) : (∑ j ∈ F I,m j) = M I := by
    simp [F,m,M]
  have m1 (I : Finset (Fin 7)) (c : Bool) :
      (∑ j ∈ insert (Sum.inr c) (F I),m j) = p c+M I := by
    rw [Finset.sum_insert (rootNot I c), m0]
    rfl
  have q0 (I : Finset (Fin 7)) :
      (∑ j ∈ F I,∑ k ∈ F I,q j k) = W I := by
    simp [F,q,W]
  have z0 (I : Finset (Fin 7)) (c : Bool) :
      (∑ j ∈ F I,q j (Sum.inr c)) = Z c I := by
    simp [F,q,Z]
  have z1 (I : Finset (Fin 7)) (c : Bool) :
      (∑ j ∈ F I,q (Sum.inr c) j) = Z c I := by
    simp [F,q,Z]
  have q1 (I : Finset (Fin 7)) (c : Bool) :
      (∑ j ∈ insert (Sum.inr c) (F I),∑ k ∈ insert (Sum.inr c) (F I),q j k)
      = W I+2*Z c I := by
    simp only [Finset.sum_insert (rootNot I c),Finset.sum_add_distrib,q0,z0,z1]
    simp [q]
    ring
  have aPos : 0 < a := by linarith only [ha]
  have pPos (c : Bool) : 0 < p c := by
    cases c <;> simp [p] <;> linarith only [hab,aPos]
  have vw : (∑ j : Fin 7,v j) = v 0+v 2+v 4+(v 1+v 3+v 5+v 6) := by
    rw [Fin.sum_univ_seven]
    ring
  have uNon : 0 ≤ ∑ j : Fin 7,u j := Finset.sum_nonneg fun j _ => (uvn j).1
  have dbudget : e+E+(v 0+v 2+v 4)+(v 1+v 3+v 5+v 6) ≤ 1/9 := by
    change 9*D ≤ 1 at dhi
    dsimp only [D] at dhi
    rw [vw] at dhi
    linarith only [dhi,uNon]
  have specW (I : Finset (Fin 7)) (c : Bool) (le : h ≤ p c+M I) :
      1 < 25*(W I+2*Z c I) := by
    have f := whole (insert (Sum.inr c) (F I)) (by rw [m1]; exact le)
    change 1 < 25*∑ j ∈ insert (Sum.inr c) (F I),
      ∑ k ∈ insert (Sum.inr c) (F I),q j k at f
    rwa [q1] at f
  have specR (I : Finset (Fin 7)) (c : Bool) (lo : M I ≤ h) (hi : h ≤ p c+M I) :
      p c < 25*(p c*W I+2*(h-M I)*Z c I) := by
    have f := frac (F I) (Sum.inr c) (rootNot I c) (pPos c)
      (by rw [m0]; exact lo) (by change h ≤ (∑ j ∈ F I,m j)+p c; rw [m0,add_comm (M I)]; exact hi)
    change p c < 25*(p c*(∑ j ∈ F I,∑ k ∈ F I,q j k)+
      2*(h-∑ j ∈ F I,m j)*(∑ j ∈ F I,q j (Sum.inr c))) at f
    rwa [q0,m0,z0] at f
  have specRR (I : Finset (Fin 7)) (c : Bool) (lo : p c+M I ≤ h)
      (hi : h ≤ a+b+M I) :
      p (!c) < 25*(p (!c)*(W I+2*Z c I)+2*(h-p c-M I)*(e+Z (!c) I)) := by
    have nc : (!c) ≠ c := by cases c <;> decide
    have nm : Sum.inr (!c) ∉ insert (Sum.inr c) (F I) := by
      simp [nc,rootNot]
    have hi' : h ≤ (p c+M I)+p (!c) := by
      cases c <;> simp [p] <;> linarith only [hi]
    have f := frac (insert (Sum.inr c) (F I)) (Sum.inr (!c)) nm (pPos (!c))
      (by rw [m1]; exact lo) (by rw [m1]; exact hi')
    change p (!c) < 25*(p (!c)*(∑ j ∈ insert (Sum.inr c) (F I),
        ∑ k ∈ insert (Sum.inr c) (F I),q j k) +
      2*(h-∑ j ∈ insert (Sum.inr c) (F I),m j)*
        (∑ j ∈ insert (Sum.inr c) (F I),q j (Sum.inr (!c)))) at f
    rw [q1,m1,Finset.sum_insert (rootNot I c),z0] at f
    have ce : q (Sum.inr c) (Sum.inr (!c)) = e := by cases c <;> rfl
    simpa only [ce,sub_sub] using f
  have specC (I : Finset (Fin 7)) (c : Bool) (k : Fin 7) (nk : k ∉ I)
      (lo : p c+M I ≤ h) (hi : h ≤ p c+M I+s k) :
      s k < 25*(s k*(W I+2*Z c I)+2*(h-p c-M I)*(z c k+∑ j∈I,w j k)) := by
    have nm : Sum.inl k ∉ insert (Sum.inr c) (F I) := by
      simpa using cycNot I k nk
    have f := frac (insert (Sum.inr c) (F I)) (Sum.inl k) nm (hs k)
      (by rw [m1]; exact lo) (by rw [m1]; exact hi)
    change s k < 25*(s k*(∑ j ∈ insert (Sum.inr c) (F I),
        ∑ l ∈ insert (Sum.inr c) (F I),q j l) +
      2*(h-∑ j ∈ insert (Sum.inr c) (F I),m j)*
        (∑ j ∈ insert (Sum.inr c) (F I),q j (Sum.inl k))) at f
    rw [q1,m1,Finset.sum_insert (rootNot I c)] at f
    simpa [F,q,sub_sub] using f
  have specBudget (I : Finset (Fin 7)) (lo : M I ≤ h) (hi : h ≤ a+M I) :
      (a+b)*(1-25*W I) < 50*(h-M I)*(1/9-e-E) := by
    have ru : a < 25*(a*W I+2*(h-M I)*Z false I) := specR I false lo hi
    have rv : b < 25*(b*W I+2*(h-M I)*Z true I) := specR I true lo
      (by change h ≤ b+M I; linarith only [hab,hi])
    have bu : Z false I ≤ ∑ j : Fin 7,u j := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun j _ _ => (uvn j).1)
    have bv : Z true I ≤ ∑ j : Fin 7,v j := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun j _ _ => (uvn j).2)
    have dt : 9*(E+e+(∑ j,u j)+(∑ j,v j)) ≤ 1 := dhi
    have budget' : Z false I+Z true I ≤ 1/9-e-E := by
      linarith only [bu,bv,dt]
    have raised := mul_le_mul_of_nonneg_left budget' (sub_nonneg.mpr lo)
    nlinarith only [ru,rv,raised]
  rcases lt_or_ge (e+E-s 5*s 6) (16/225) with he | he
  · exact solve a b e s u v hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap
      ea eb uvn uc vc ta pairs top vT vC uC he specBudget specW specR specRR specC
  · exact budget e E (s 5*s 6) (v 0+v 2+v 4) (v 1+v 3+v 5+v 6)
      (by linarith only [vT]) (by linarith only [vC]) dbudget he

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
