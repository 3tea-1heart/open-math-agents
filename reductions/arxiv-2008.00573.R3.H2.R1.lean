import OMAReductions.R_arxiv_2008_00573_R3
import Mathlib

-- Reduction arxiv-2008.00573.R3.H2.R1
-- Credit: @TheBeems
-- Use the diagonal suggested in the parent only in the strict range.
-- Keep arbitrary partial matchings available on the Euler boundary.

namespace OMA.R_arxiv_2008_00573_R3_H2_R1

open OMA.S_arxiv_2008_00573 Finset

def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m = e →
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        ∃ b : Flag e → Flag e, Function.Involutive b ∧
          (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
          ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
            ∀ x, b x ≠ x → s (b x) ≠ s x

def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → Even (n + m + e) →
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
        (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
        (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
        (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
        (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
        (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, v x = v y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
          (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
          ∀ x y, f x = f y → u x = u y) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
        ∃ a, (v (p (q a)),f (p (q a))) = (v a,f a)

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R3.H2 := by
  intro bd sl e n m hn hm d t hd ht sd st bound hev
  have ordered :
    ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
      ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
        (∀ i, 0 < d i) → (∀ j, 0 < t j) →
        (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e → Even (n + m + e) →
        ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
          Function.Involutive p ∧ Function.Involutive q ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
          (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
          (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
          (∀ a, Even (univ.filter fun x => (v x,f x) = (v a,f a)).card) ∧
          (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
            (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
            ∀ x y, v x = v y → u x = u y) ∧
          (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
            (∀ x y, (v x,f x) = (v y,f y) → u x = u y) →
            ∀ x y, f x = f y → u x = u y) ∧
          (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
            (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) ∧
          ∃ b : Flag e → Flag e, Function.Involutive b ∧
            (∀ x, (v (b x),f (b x)) = (v x,f x)) ∧
            ¬ ∃ s : Flag e → Bool, (∀ x, s (p x) ≠ s x) ∧ (∀ x, s (q x) ≠ s x) ∧
              ∀ x, b x ≠ x → s (b x) ≠ s x := by
    intro e n m hn hm hnm d t hd ht sd st bound hev
    rcases bound.eq_or_lt with h | h
    · exact bd e n m hn hm hnm d t hd ht sd st h
    obtain ⟨p,q,v,f,hp,hq,fp,fq,c,r,vp,fq',dv,tf,ev,lv,lf,g,a,ha⟩ :=
      sl e n m hn hm hnm d t hd ht sd st h hev
    let z := p (q a)
    let b := Equiv.swap a z
    have bz : b a = z := Equiv.swap_apply_left _ _
    have ba : b z = a := Equiv.swap_apply_right _ _
    refine ⟨p,q,v,f,hp,hq,fp,fq,c,r,vp,fq',dv,tf,ev,lv,lf,g,b,Equiv.swap_apply_self _ _,?_,?_⟩
    · intro x
      by_cases hx : x = a
      · subst x
        rw [bz]
        exact ha
      by_cases hz : x = z
      · rw [hz, ba]
        exact ha.symm
      have fix : b x = x := Equiv.swap_apply_of_ne_of_ne hx hz
      rw [fix]
    · rintro ⟨s,sp,sq,sb⟩
      have hba : b a ≠ a := by rw [bz]; exact r a
      have diff := sb a hba
      rw [bz] at diff
      have two : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
      exact diff (two _ _ _ (sp (q a)) (sq a))
  rcases le_total n m with h | h
  · exact ordered e n m hn hm h d t hd ht sd st bound hev
  obtain ⟨p,q,v,f,hp,hq,fp,fq,c,r,vp,fq',dv,tf,ev,lv,lf,g,b,hb,labels,odd⟩ :=
    ordered e m n hm hn h t d ht hd st sd (by omega) (by rwa [Nat.add_comm m n])
  refine ⟨q,p,f,v,hq,hp,fq,fp,fun x => (c x).symm,?_,fq',vp,tf,dv,?_,?_,?_,?_,b,hb,?_,?_⟩
  · intro x
    rw [← c x]
    exact r x
  · intro a
    have eq : (univ.filter fun x => (f x,v x) = (f a,v a)) =
        (univ.filter fun x => (v x,f x) = (v a,f a)) := by
      ext x
      simp only [mem_filter, Prod.mk.injEq, and_comm]
    rw [eq]
    exact ev a
  · intro u hu he
    exact lf u hu fun x y hxy => he x y (congrArg Prod.swap hxy)
  · intro u hu he
    exact lv u hu fun x y hxy => he x y (congrArg Prod.swap hxy)
  · exact fun u hf hv => g u hv hf
  · exact fun x => congrArg Prod.swap (labels x)
  · rintro ⟨s,sq,sp,sb⟩
    exact odd ⟨s,sp,sq,sb⟩

end OMA.R_arxiv_2008_00573_R3_H2_R1
