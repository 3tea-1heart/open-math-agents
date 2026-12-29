import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R3.H1
-- Credit: @rara-error

/-
A four-colour hitting problem with only local restrictions on the forward map.
A guess is one vertex, not the edge. It need only hit either endpoint once.
A selector that always misses has two valid choices at every bin.

We derive a selector from two forest colourings. The first orients the rows.
Duplicate each row, addressed by its orientation and bin. In the second forest
the relative colours of the leaves reveal one bit, different for the two sides.
Taking the complement of each revealed bit misses both endpoints.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3_H1_R1
open ComplexityTheory

def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (a b : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime a ∧ IsPolyTime b ∧
    (∀ i x, (f (i :: x)).length = x.length) ∧
    (∀ x z, x ≠ [] → z ≠ [] → f x = f z → x ≠ z → [a x,b x] ≠ [a z,b z]) ∧
    (∀ x z w, x ≠ [] → z ≠ [] → w ≠ [] → f x = f z → f x = f w →
      x = z ∨ x = w ∨ z = w) ∧
    ∀ p q : List Bool → Bool, IsPolyTime p → IsPolyTime q →
      ∃ x, x ≠ [] ∧ p (f x) = a x ∧ q (f x) = b x

/-- Polynomial time constructions on the duplicate rows and their leaf colours. -/
def H2 : Prop :=
  IsPolyTime (fun _ : List Bool => false) ∧
  IsPolyTime (fun x : List Bool => x.headD false) ∧
  (∀ (f : List Bool → List Bool) (r a b : List Bool → Bool),
    IsPolyTime f → IsPolyTime r → IsPolyTime a → IsPolyTime b →
    IsPolyTime (fun s : List Bool =>
      if s.tail.isEmpty then [] else r s.tail :: f s.tail) ∧
    IsPolyTime (fun s : List Bool =>
      if (if r s.tail then b s.tail else a s.tail) then s.headD false else !(s.headD false))) ∧
  ∀ (s t : List Bool → Bool) (i : Bool), IsPolyTime s → IsPolyTime t →
    IsPolyTime (fun y => !(if s (i :: y) then t (i :: y) else !(t (i :: y))))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381505
lemma onto {f : (List Bool) → (List Bool)} (len : ∀ x, (f x).length = x.length)
    (inj : Function.Injective f) : Function.Surjective f := by
  intro y
  let S := {x : (List Bool) // x.length = y.length}
  let e : S → (Fin y.length → Bool) := fun x i => x.val.getD i false
  have back (x : S) : List.ofFn (e x) = x.val := by
    apply List.ext_getElem
    · simp [x.property]
    · intro j _ hj
      simp [e, List.getElem?_eq_getElem hj]
  let : Finite S := Finite.of_injective e (by
    intro x z h
    exact Subtype.ext ((back x).symm.trans ((congrArg List.ofFn h).trans (back z))))
  let g : S → S := fun x => ⟨f x.val, (len _).trans x.property⟩
  have h : Function.Injective g := fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := (Finite.injective_iff_bijective.mp h).2 ⟨y,rfl⟩
  exact ⟨x.val, congrArg Subtype.val hx⟩

/-- A partial choice of one row per occupied bin gives an injective code.
It is onto on each length, so every bin has rows with both code bits. -/
lemma sides (f : List Bool → List Bool)
    (len : ∀ i x, (f (i :: x)).length = x.length)
    (cap : ∀ x z w, x ≠ [] → z ≠ [] → w ≠ [] → f x = f z → f x = f w →
      x = z ∨ x = w ∨ z = w) :
    ∃ r : List Bool → Bool, ∀ i y, ∃ x, x ≠ [] ∧ f x = y ∧ r x = i := by
  classical
  have pick (y : List Bool) : ∃ u, ∀ _ : (∃ x, x ≠ [] ∧ f x = y), u ≠ [] ∧ f u = y := by
    by_cases h : ∃ x, x ≠ [] ∧ f x = y
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨[],fun h' => (h h').elim⟩
  choose u hu using pick
  let r (x : List Bool) := decide (x = u (f x))
  let F (x : List Bool) := if x.isEmpty then [] else r x :: f x
  have inj : Function.Injective F := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,z⟩) h
    · rfl
    · simp [F] at h
    · simp [F] at h
    simp only [F,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.cons.injEq] at h
    obtain ⟨ne,eq⟩ := hu (f (i :: x)) ⟨i :: x,by simp,rfl⟩
    have e := h.1
    simp only [r,← h.2,decide_eq_decide] at e
    rcases cap _ _ _ (by simp : i :: x ≠ []) (by simp : j :: z ≠ []) ne h.2 eq.symm with d|d|d
    · exact d
    · exact d.trans (e.mp d).symm
    · exact (e.mpr d).trans d.symm
  have width (x) : (F x).length = x.length := by
    cases x <;> simp [F,len]
  refine ⟨r,?_⟩
  intro i y
  obtain ⟨x,h⟩ := onto width inj (i :: y)
  cases x with
  | nil => simp [F] at h
  | cons j z =>
    simp only [F,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.cons.injEq] at h
    exact ⟨j :: z,by simp,h.2,h.1⟩

lemma readSides : ∀ u v i j b : Bool, u ≠ v → i ≠ u →
    (b = true → j ≠ u) → ((!b) = true → j ≠ v) → (if i then j else !j) = b := by decide

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3.H1 := by
  rintro ⟨f,a,b,hf,ha,hb,len,diff,cap,hit⟩ ⟨hz,hg,make,read⟩
  by_contra no
  obtain ⟨d,hd⟩ := sides f len cap
  choose X hx using hd
  let U := X true
  let V := X false
  have pair (y) : U y ≠ [] ∧ V y ≠ [] ∧ f (U y) = y ∧ f (V y) = y ∧
      [a (U y),b (U y)] ≠ [a (V y),b (V y)] := by
    obtain ⟨u,e,i⟩ := hx true y
    obtain ⟨v,j,k⟩ := hx false y
    refine ⟨u,v,e,j,diff _ _ u v (e.trans j.symm) ?_⟩
    intro h
    have absurdEq : true = false := i.symm.trans ((congrArg d h).trans k)
    contradiction
  have orient : ∃ r : List Bool → Bool, IsPolyTime r ∧ ∀ y, r (U y) ≠ r (V y) := by
    by_contra stuck
    apply no
    refine ⟨f,U,V,a,b,fun _ => false,fun _ => false,hf,ha,hb,hz,hz,len,?_,?_⟩
    · intro y
      obtain ⟨u,v,e,j,h⟩ := pair y
      exact ⟨u,v,e,j,h,by simp,by simp⟩
    · rintro ⟨r,s,t,hr,_,_,p⟩
      exact stuck ⟨r,hr,fun y => (p y).1⟩
  obtain ⟨r,hr,sep⟩ := orient
  let w : List Bool → List Bool := fun z => match z with
    | [] => []
    | i :: y => if r (U y) = i then U y else V y
  have side (i : Bool) (y : List Bool) : w (i :: y) ≠ [] ∧
      r (w (i :: y)) = i ∧ f (w (i :: y)) = y := by
    obtain ⟨u,v,e,j,_⟩ := pair y
    simp only [w]
    split
    · exact ⟨u,by assumption,e⟩
    · have aux : ∀ x z c : Bool, x ≠ z → x ≠ c → z = c := by decide
      exact ⟨v,aux _ _ _ (sep y) (by assumption),j⟩
  let F (s : List Bool) := if s.tail.isEmpty then [] else r s.tail :: f s.tail
  have eval (i : Bool) (z : List Bool) : F (i :: w z) = z := by
    cases z with
    | nil => rfl
    | cons j y =>
      obtain ⟨hn,eq,e⟩ := side j y
      simp [F,hn,eq,e]
  let m x := if r x then b x else a x
  let g (s : List Bool) := s.headD false
  let h (s : List Bool) := if m s.tail then g s else !g s
  obtain ⟨hF,hh⟩ := make f r a b hf hr ha hb
  apply no
  refine ⟨F,fun z => true :: w z,fun z => false :: w z,g,g,g,h,
    hF,hg,hg,hg,hh,?_,?_,?_⟩
  · intro i x
    cases x with
    | nil => rfl
    | cons j y => simp [F,len]
  · intro z
    refine ⟨by simp,by simp,eval true z,eval false z,by simp [g],by simp [g],?_⟩
    simp [h,g]
  · rintro ⟨c,s,t,_,hs,ht,p⟩
    let l z := if s z then t z else !t z
    have value (z) : l z = m (w z) := by
      obtain ⟨ne,sa,_,qa,qb⟩ := p z
      apply readSides _ _ _ _ _ ne (sa rfl)
      · intro e
        apply qa
        simp [h,g,e]
      · intro e
        apply qb
        simp [h,g] at e ⊢
        exact e
    obtain ⟨x,nx,ax,bx⟩ := hit (fun y => !(l (false :: y))) (fun y => !(l (true :: y)))
      (read s t false hs ht) (read s t true hs ht)
    have back : w (r x :: f x) = x := by
      obtain ⟨u,v,e,j,_⟩ := pair (f x)
      rcases cap _ _ _ nx u v e.symm j.symm with eq|eq|eq
      · simp only [w,show r (U (f x)) = r x from congrArg r eq.symm,if_true]
        exact eq.symm
      · have ne : r (U (f x)) ≠ r x := fun h => sep (f x) (h.trans (congrArg r eq))
        simp only [w,if_neg ne]
        exact eq.symm
      · exact (sep _ (congrArg r eq)).elim
    have e := value (r x :: f x)
    rw [back] at e
    cases rx : r x <;> simp [m,rx] at e
    · simp [e] at ax
    · simp [e] at bx

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3_H1_R1
