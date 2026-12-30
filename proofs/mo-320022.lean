import OMAStatements.S_mo_320022
import Mathlib

namespace YBProof

open OMA.S_mo_320022

abbrev EdgeSet (D X : Type) := D → D → X → Prop

structure Consistent {D X : Type} [Group D] (f g : X → X → X) (E : EdgeSet D X) : Prop where
  unique : ∀ {a b x y}, E a b x → E a b y → x = y
  square : ∀ {a b c x y}, E a b x → E b c y →
    E a (a * (b⁻¹ * c)) (f x y) ∧ E (a * (b⁻¹ * c)) c (g x y)

section Paths

variable {I X : Type}

abbrev Route (I X : Type) := List (FreeGroup I × X)

def lastPt (a : FreeGroup I) (w : Route I X) := a * (w.map Prod.fst).prod

def spanOf (w : Route I X) : Subgroup (FreeGroup I) :=
  Subgroup.closure {u | ∃ x, (u,x) ∈ w}

def Independent (w : Route I X) : Prop :=
  Function.Injective (FreeGroup.lift fun i : Fin w.length => (w.get i).1)

inductive Orbit (f g : X → X → X) (w : Route I X) : Route I X → Prop
  | start : Orbit f g w w
  | move (l r : Route I X) (a b : FreeGroup I) (x y : X) :
    Orbit f g w (l ++ (a,x) :: (b,y) :: r) →
    Orbit f g w (l ++ (b,f x y) :: (b⁻¹ * a * b,g x y) :: r)

abbrev Paths (I X : Type) := FreeGroup I → Route I X → Prop

def segments (a : FreeGroup I) (s : Route I X → Prop) : Paths I X :=
  fun b w => ∃ l r, lastPt a l = b ∧ s (l ++ w ++ r)

def between (P : Paths I X) (a b : FreeGroup I) (w : Route I X) : Prop :=
  P a w ∧ lastPt a w = b

def reaches (P : Paths I X) (a b : FreeGroup I) : Prop := ∃ w, between P a b w

def sectionGroup (P : Paths I X) (a b : FreeGroup I) : Subgroup (FreeGroup I) :=
  Subgroup.closure {u | ∃ w, between P a b w ∧ u ∈ spanOf w}

def linked (P : Paths I X) (p : FreeGroup I → Prop) (x y : FreeGroup I) : Prop :=
  Relation.ReflTransGen (fun a b => p a ∧ p b ∧ (reaches P a b ∨ reaches P b a)) x y

structure Coherent (f g : X → X → X) (P : Paths I X) : Prop where
  subpath : ∀ a l w r, P a (l ++ w ++ r) → P (lastPt a l) w
  concat : ∀ a w v, P a w → P (lastPt a w) v → P a (w ++ v)
  generated : ∀ a b, reaches P a b → ∃ w, Independent w ∧ between P a b = Orbit f g w
  incoming : ∀ a b z, reaches P a z → reaches P b z →
    linked P (fun x => reaches P x z ∧
      sectionGroup P a z ⊓ sectionGroup P b z ≤ sectionGroup P x z) a b
  outgoing : ∀ a b z, reaches P z a → reaches P z b →
    linked P (fun x => reaches P z x ∧
      sectionGroup P z a ⊓ sectionGroup P z b ≤ sectionGroup P z x) a b

structure ChartLaws (I X : Type) (f g : X → X → X) : Prop where
  segment : ∀ (a : FreeGroup I) w, Independent w →
    Coherent f g (segments a (Orbit f g w))
  member : ∀ (a : FreeGroup I) w, Independent w →
    let P := segments a (Orbit f g w)
    ∀ b c z, reaches P b c → P z [] → b⁻¹ * z ∈ sectionGroup P b c →
      reaches P b z ∧ reaches P z c
  restrict : ∀ (a : FreeGroup I) (l r : Route I X), Independent (l ++ r) →
    let P := segments a (Orbit f g (l ++ r))
    let o := lastPt a l
    ∀ b c s t, between P b o = Orbit f g s → between P o c = Orbit f g t →
      between P b c = Orbit f g (s ++ t)
  split : ∀ (a : FreeGroup I) (l r : Route I X), Independent (l ++ r) →
    let P := segments a (Orbit f g (l ++ r))
    let o := lastPt a l
    between P a o = Orbit f g l ∧ between P o (lastPt o r) = Orbit f g r

def uses (S : Finset I) (P : Paths I X) : Prop :=
  ∀ a w b v, P a w → P b v →
    a⁻¹ * lastPt b v ∈ Subgroup.closure (FreeGroup.of '' (S : Set I))

def contains (P : Paths I X) (a : FreeGroup I) (i : I) (x : X) : Prop :=
  P a [(FreeGroup.of i,x)]

def Splices (a : FreeGroup I) (R : Route I X → Prop) : Prop :=
  ∀ l r l' r', R (l ++ r) → R (l' ++ r') →
    lastPt a l = lastPt a l' → R (l ++ r')

def Generated (f g : X → X → X) (P : Paths I X) : Prop :=
  ∀ a b, reaches P a b → ∃ w, Independent w ∧ between P a b = Orbit f g w

namespace Pos

abbrev Word := List ℕ

def C (i j : ℕ) : Word :=
  if i = j then [] else if i + 1 = j ∨ j + 1 = i then [j,i] else [j]

inductive Eqv : Word → Word → Prop
  | refl (u) : Eqv u u
  | atom (i j : ℕ) (t : Word) : Eqv (i :: (C i j ++ t)) (j :: (C j i ++ t))
  | cons (i : ℕ) {u v} : Eqv u v → Eqv (i :: u) (i :: v)
  | symm {u v} : Eqv u v → Eqv v u
  | trans {u v w} : Eqv u v → Eqv v w → Eqv u w

inductive Grid : Word → Word → Word → Word → Prop
  | left (v) : Grid [] v v []
  | right (u) : Grid u [] [] u
  | fork {i j : ℕ} {u v e k r s : Word} :
      Grid u (C i j) e k → Grid (C j i ++ k) v r s →
      Grid (i :: u) (j :: v) (e ++ r) s

def Splits (u v : Word) : Prop :=
  ∀ i j x y, u = i :: x → v = j :: y →
    ∃ z, Eqv x (C i j ++ z) ∧ Eqv y (C j i ++ z)

def PrefixUpTo (n : ℕ) : Prop :=
  ∀ {u v : Word}, Eqv u v → u.length ≤ n → Splits u v

section Cells

variable {i j k : ℕ} {a b u v e t r s : Word}

lemma C_self (i : ℕ) : C i i = [] := by simp [C]

lemma Grid.node (h : C i j = a) (h' : C j i = b)
    (l : Grid u a e t) (p : Grid (b ++ t) v r s) :
    Grid (i :: u) (j :: v) (e ++ r) s := by
  subst a b
  exact Grid.fork l p

lemma Eqv.cell (h : C i j = a) (h' : C j i = b) (t : Word) :
    Eqv (i :: (a ++ t)) (j :: (b ++ t)) := by
  subst a b
  exact Eqv.atom i j t

lemma Grid.diag (u : Word) : Grid u u [] [] := by
  induction u with
  | nil => exact Grid.left []
  | cons i u ih => exact Grid.node (C_self i) (C_self i) (Grid.right u) ih

def Corner (i j k : ℕ) : Prop :=
  ∃ e f d, Grid (C k i) (C k j) e f ∧ Eqv (C i k ++ e) (C i j ++ d) ∧
    Eqv (C j k ++ f) (C j i ++ d)

lemma cube_110 {i j k : ℕ}
    (hij : C i j = [j,i]) (hji : C j i = [i,j])
    (hik : C i k = [k,i]) (hki : C k i = [i,k])
    (hjk : C j k = [k]) (hkj : C k j = [j])
    : Corner i j k := by
  refine ⟨[j,i,k],[i,j,k,i],[k,i,j],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.node (hkj) (hjk) (Grid.left [j]) (Grid.node (hki) (hik) (Grid.left [i,k]) (Grid.right [k,i]))) (Grid.right [i,j,k,i]))
  · rw [hik,hij]
    exact (Eqv.trans (Eqv.trans (Eqv.trans (Eqv.cons k (Eqv.cell hij hji [k])) (Eqv.cell hkj hjk [i,j,k])) (Eqv.cons j (Eqv.cons k (Eqv.cons i (Eqv.cell hjk hkj []))))) (Eqv.cons j (Eqv.cell hki hik [j])))
  · rw [hjk,hji]
    exact (Eqv.trans (Eqv.trans (Eqv.trans (Eqv.cons k (Eqv.cons i (Eqv.cell hjk hkj [i]))) (Eqv.cell hki hik [j,i])) (Eqv.cons i (Eqv.cons k (Eqv.cell hij hji [])))) (Eqv.cons i (Eqv.cell hkj hjk [i,j])))

lemma cube_101 {i j k : ℕ}
    (hij : C i j = [j,i]) (hji : C j i = [i,j])
    (hik : C i k = [k]) (hki : C k i = [i])
    (hjk : C j k = [k,j]) (hkj : C k j = [j,k])
    : Corner i j k := by
  refine ⟨[j,i,k,j],[i,j,k],[k,j,i],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.left [j,i]) (Grid.node (hik) (hki) (Grid.node (hjk) (hkj) (Grid.left [k,j]) (Grid.right [j,k])) (Grid.right [i,j,k])))
  · rw [hik,hij]
    exact (Eqv.trans (Eqv.trans (Eqv.trans (Eqv.cons k (Eqv.cons j (Eqv.cell hik hki [j]))) (Eqv.cell hkj hjk [i,j])) (Eqv.cons j (Eqv.cons k (Eqv.cell hji hij [])))) (Eqv.cons j (Eqv.cell hki hik [j,i])))
  · rw [hjk,hji]
    exact (Eqv.trans (Eqv.trans (Eqv.trans (Eqv.cons k (Eqv.cell hji hij [k])) (Eqv.cell hki hik [j,i,k])) (Eqv.cons i (Eqv.cons k (Eqv.cons j (Eqv.cell hik hki []))))) (Eqv.cons i (Eqv.cell hkj hjk [i])))

lemma cube_100 {i j k : ℕ}
    (hij : C i j = [j,i]) (hji : C j i = [i,j])
    (hik : C i k = [k]) (hki : C k i = [i])
    (hjk : C j k = [k]) (hkj : C k j = [j])
    : Corner i j k := by
  refine ⟨[j,i],[i,j],[k],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.left [j,i]) (Grid.right [i,j]))
  · rw [hik,hij]
    exact (Eqv.trans (Eqv.cell hkj hjk [i]) (Eqv.cons j (Eqv.cell hki hik [])))
  · rw [hjk,hji]
    exact (Eqv.trans (Eqv.cell hki hik [j]) (Eqv.cons i (Eqv.cell hkj hjk [])))

lemma cube_011 {i j k : ℕ}
    (hij : C i j = [j]) (hji : C j i = [i])
    (hik : C i k = [k,i]) (hki : C k i = [i,k])
    (hjk : C j k = [k,j]) (hkj : C k j = [j,k])
    : Corner i j k := by
  refine ⟨[j,k,i],[i,k,j],[k,j,i,k],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.node (hkj) (hjk) (Grid.left [j,k]) (Grid.right [k,j])) (Grid.node (hik) (hki) (Grid.node (C_self k) (C_self k) (Grid.right [j]) (Grid.node (hji) (hij) (Grid.left [i]) (Grid.right [j]))) (Grid.right [i,k,j])))
  · rw [hik,hij]
    exact (Eqv.trans (Eqv.trans (Eqv.cons k (Eqv.cell hij hji [k,i])) (Eqv.cons k (Eqv.cons j (Eqv.cell hik hki [])))) (Eqv.cell hkj hjk [i,k]))
  · rw [hjk,hji]
    exact (Eqv.trans (Eqv.trans (Eqv.trans (Eqv.cons k (Eqv.cell hji hij [k,j])) (Eqv.cons k (Eqv.cons i (Eqv.cell hjk hkj [])))) (Eqv.cell hki hik [j,k])) (Eqv.cons i (Eqv.cons k (Eqv.cell hij hji [k]))))

lemma cube_010 {i j k : ℕ}
    (hij : C i j = [j]) (hji : C j i = [i])
    (hik : C i k = [k,i]) (hki : C k i = [i,k])
    (hjk : C j k = [k]) (hkj : C k j = [j])
    : Corner i j k := by
  refine ⟨[j],[i,k],[k,i],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.node (hkj) (hjk) (Grid.left [j]) (Grid.right [k])) (Grid.right [i,k]))
  · rw [hik,hij]
    exact (Eqv.trans (Eqv.cons k (Eqv.cell hij hji [])) (Eqv.cell hkj hjk [i]))
  · rw [hjk,hji]
    exact (Eqv.cell hki hik [])

lemma cube_001 {i j k : ℕ}
    (hij : C i j = [j]) (hji : C j i = [i])
    (hik : C i k = [k]) (hki : C k i = [i])
    (hjk : C j k = [k,j]) (hkj : C k j = [j,k])
    : Corner i j k := by
  refine ⟨[j,k],[i],[k,j],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.left [j]) (Grid.node (hik) (hki) (Grid.left [k]) (Grid.right [i])))
  · rw [hik,hij]
    exact (Eqv.cell hkj hjk [])
  · rw [hjk,hji]
    exact (Eqv.trans (Eqv.cons k (Eqv.cell hji hij [])) (Eqv.cell hki hik [j]))

lemma cube_000 {i j k : ℕ}
    (hij : C i j = [j]) (hji : C j i = [i])
    (hik : C i k = [k]) (hki : C k i = [i])
    (hjk : C j k = [k]) (hkj : C k j = [j])
    : Corner i j k := by
  refine ⟨[j],[i],[k],?_,?_,?_⟩
  · rw [hki,hkj]
    exact (Grid.node (hij) (hji) (Grid.left [j]) (Grid.right [i]))
  · rw [hik,hij]
    exact (Eqv.cell hkj hjk [])
  · rw [hjk,hji]
    exact (Eqv.cell hki hik [])

lemma C_cases (h : i ≠ j) :
    ((i + 1 = j ∨ j + 1 = i) ∧ C i j = [j,i] ∧ C j i = [i,j]) ∨
      C i j = [j] ∧ C j i = [i] := by
  by_cases e : i + 1 = j ∨ j + 1 = i
  · exact Or.inl ⟨e,by simp [C,h,e],by simp [C,h.symm,e.symm]⟩
  · have e' : ¬ (j + 1 = i ∨ i + 1 = j) := fun t => e t.symm
    exact Or.inr ⟨by simp [C,h,e],by simp [C,h.symm,e']⟩

lemma cube (i j k : ℕ) : Corner i j k := by
  by_cases a : i = j
  · subst j
    exact ⟨[],[],C i k,Grid.diag _,by rw [C_self,List.nil_append,List.append_nil]; exact .refl _,
      by rw [C_self,List.nil_append,List.append_nil]; exact .refl _⟩
  by_cases b : i = k
  · subst k
    unfold Corner
    rw [C_self]
    exact ⟨C i j,[],[],Grid.left _,by simp only [List.nil_append,List.append_nil]; exact .refl _,
      .refl _⟩
  by_cases c : j = k
  · subst k
    unfold Corner
    rw [C_self]
    exact ⟨[],C j i,[],Grid.right _,.refl _,
      by simp only [List.nil_append,List.append_nil]; exact .refl _⟩
  rcases C_cases a with ⟨ha,u,v⟩|⟨u,v⟩ <;>
    rcases C_cases b with ⟨hb,w,x⟩|⟨w,x⟩ <;>
    rcases C_cases c with ⟨hc,y,z⟩|⟨y,z⟩
  · omega
  · exact cube_110 u v w x y z
  · exact cube_101 u v w x y z
  · exact cube_100 u v w x y z
  · exact cube_011 u v w x y z
  · exact cube_010 u v w x y z
  · exact cube_001 u v w x y z
  · exact cube_000 u v w x y z

end Cells

section Prefix

variable {i j k : ℕ} {u v w x y e f : Word} {n : ℕ}

lemma C_length (i j : ℕ) : (C i j).length = (C j i).length := by
  by_cases h : i = j
  · rw [h]
  rcases C_cases h with ⟨_,a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> rfl

lemma Eqv.length_eq (h : Eqv u v) : u.length = v.length := by
  induction h with
  | refl => rfl
  | atom i j t => simp only [List.length_cons,List.length_append,C_length i j]
  | cons i _ ih => simp only [List.length_cons,ih]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma Eqv.prepend (p : Word) (h : Eqv u v) : Eqv (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons i p ih => exact Eqv.cons i ih

lemma Eqv.append (h : Eqv u v) (p : Word) : Eqv (u ++ p) (v ++ p) := by
  induction h with
  | refl => exact .refl _
  | atom i j t => simpa only [List.cons_append,List.append_assoc] using Eqv.atom i j (t ++ p)
  | cons i _ ih => exact Eqv.cons i ih
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma Grid.split (h : Grid u v e f) (p : PrefixUpTo n)
    (he : Eqv (u ++ x) (v ++ y)) (hn : (u ++ x).length ≤ n) :
    ∃ z, Eqv x (e ++ z) ∧ Eqv y (f ++ z) := by
  induction h generalizing x y with
  | left => exact ⟨y,he,.refl _⟩
  | right => exact ⟨x,.refl _,he.symm⟩
  | @fork i j u v e k r s _ _ ih it =>
    obtain ⟨t,ht,ht'⟩ := p he hn i j (u ++ x) (v ++ y) rfl rfl
    have h₁ : (u ++ x).length ≤ n := by
      rw [List.cons_append,List.length_cons] at hn
      omega
    obtain ⟨w,hx,hw⟩ := ih ht h₁
    have h₂ : Eqv (v ++ y) ((C j i ++ k) ++ w) := by
      rw [List.append_assoc]
      exact ht'.trans (hw.prepend _)
    have hlen : ((C j i ++ k) ++ w).length ≤ n := by
      rw [← h₂.length_eq]
      have h₃ := he.length_eq
      simp only [List.cons_append,List.length_cons] at h₃
      omega
    obtain ⟨z,hz,hy⟩ := it h₂.symm hlen
    refine ⟨z,?_,hy⟩
    rw [List.append_assoc]
    exact hx.trans (hz.prepend _)

lemma Splits.compose (p : PrefixUpTo n) (h : Eqv u w)
    (hl : Splits u w) (hr : Splits w v) (hn : u.length ≤ n + 1) :
    Splits u v := by
  intro i j x y hu hv
  subst u v
  cases w with
  | nil =>
    have e := h.length_eq
    simp at e
  | cons k w =>
    obtain ⟨a,ha,hw⟩ := hl i k x w rfl rfl
    obtain ⟨b,hb,hy⟩ := hr k j w y rfl rfl
    obtain ⟨e,f,d,hg,hd,hd'⟩ := cube i j k
    have hlen : (C k i ++ a).length ≤ n := by
      rw [← hw.length_eq]
      have h₁ := h.length_eq
      simp only [List.length_cons] at hn h₁
      omega
    obtain ⟨t,ht,ht'⟩ := hg.split p (hw.symm.trans hb) hlen
    refine ⟨d ++ t,ha.trans ((ht.prepend _).trans ?_),hy.trans ((ht'.prepend _).trans ?_)⟩
    · simpa only [List.append_assoc] using hd.append t
    · simpa only [List.append_assoc] using hd'.append t

lemma Splits.same (i : ℕ) (h : Eqv u v) : Splits (i :: u) (i :: v) := by
  rintro _ _ _ _ h₁ h₂
  cases h₁
  cases h₂
  rw [C_self]
  exact ⟨v,h,.refl _⟩

lemma prefix_all (n : ℕ) : PrefixUpTo n := by
  induction n with
  | zero =>
    intro u v _ h i j x y e _
    rw [e] at h
    simp at h
  | succ n p =>
    intro u v h hn
    induction h with
    | refl w =>
      cases w with
      | nil => intro i j x y e; cases e
      | cons i w => exact Splits.same i (.refl _)
    | atom i j t =>
      intro a b x y e f
      cases e
      cases f
      exact ⟨t,.refl _,.refl _⟩
    | cons i h _ => exact Splits.same i h
    | symm h ih =>
      intro i j x y e f
      obtain ⟨t,ht,ht'⟩ := ih (by rw [h.length_eq]; exact hn) j i y x f e
      exact ⟨t,ht',ht⟩
    | trans h _ ih ik =>
      exact Splits.compose p h (ih hn) (ik (by rw [← h.length_eq]; exact hn)) hn

lemma Eqv.first (h : Eqv (i :: x) (j :: y)) :
    ∃ z, Eqv x (C i j ++ z) ∧ Eqv y (C j i ++ z) :=
  prefix_all _ h le_rfl i j x y rfl rfl

lemma Eqv.cancel_left (h : Eqv (u ++ x) (u ++ y)) : Eqv x y := by
  induction u with
  | nil => exact h
  | cons i u ih =>
    obtain ⟨z,hz,hz'⟩ := Eqv.first (i := i) (j := i) (x := u ++ x) (y := u ++ y) h
    rw [C_self,List.nil_append] at hz hz'
    exact ih (hz.trans hz'.symm)

end Prefix

section Multiples

variable {i j : ℕ} {u v e f x y : Word}

lemma Eqv.reversed_atom (i j : ℕ) : Eqv (i :: C i j).reverse (j :: C j i).reverse := by
  by_cases h : i = j
  · subst j
    exact .refl _
  rcases C_cases h with ⟨_,a,b⟩|⟨a,b⟩
  · rw [a,b]
    exact Eqv.cell a b []
  · rw [a,b]
    exact Eqv.cell b a []

lemma Eqv.reverse (h : Eqv u v) : Eqv u.reverse v.reverse := by
  induction h with
  | refl => exact .refl _
  | atom i j t =>
    rw [← List.cons_append,← List.cons_append,List.reverse_append,List.reverse_append]
    exact (Eqv.reversed_atom i j).prepend _
  | cons i _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma Eqv.cancel_right (h : Eqv (x ++ u) (y ++ u)) : Eqv x y := by
  have e := h.reverse
  rw [List.reverse_append,List.reverse_append] at e
  simpa only [List.reverse_reverse] using e.cancel_left.reverse

lemma Grid.sound (h : Grid u v e f) : Eqv (u ++ e) (v ++ f) := by
  induction h with
  | left => rw [List.append_nil,List.nil_append]; exact .refl _
  | right => rw [List.append_nil,List.nil_append]; exact .refl _
  | @fork i j u v e k r s _ _ ih it =>
    have h₁ := Eqv.cons i (ih.append r)
    have h₂ := Eqv.cons j it
    simp only [List.append_assoc] at h₁ h₂
    exact h₁.trans ((Eqv.atom i j (k ++ r)).trans h₂)

lemma Eqv.grid_bound {n : ℕ} (h : Eqv (u ++ x) (v ++ y)) (hn : (u ++ x).length ≤ n) :
    ∃ e f, Grid u v e f := by
  induction n generalizing u v x y with
  | zero =>
    have e : u = [] := List.length_eq_zero_iff.mp (by rw [List.length_append] at hn; omega)
    subst u
    exact ⟨_,_,Grid.left v⟩
  | succ n ih =>
    cases u with
    | nil => exact ⟨_,_,Grid.left v⟩
    | cons i u =>
      cases v with
      | nil => exact ⟨_,_,Grid.right _⟩
      | cons j v =>
        rw [List.cons_append,List.cons_append] at h
        rw [List.cons_append,List.length_cons] at hn
        obtain ⟨t,ht,ht'⟩ := h.first
        have h₁ : (u ++ x).length ≤ n := by omega
        obtain ⟨e,k,hg⟩ := ih ht h₁
        obtain ⟨w,_,hw⟩ := hg.split (prefix_all n) ht h₁
        have h₂ : Eqv (v ++ y) ((C j i ++ k) ++ w) := by
          rw [List.append_assoc]
          exact ht'.trans (hw.prepend _)
        have hlen : ((C j i ++ k) ++ w).length ≤ n := by
          rw [← h₂.length_eq]
          have he := h.length_eq
          simp only [List.length_cons] at he
          omega
        obtain ⟨r,s,hr⟩ := ih h₂.symm hlen
        exact ⟨e ++ r,s,Grid.fork hg hr⟩

lemma Eqv.grid (h : Eqv (u ++ x) (v ++ y)) : ∃ e f, Grid u v e f :=
  h.grid_bound le_rfl

end Multiples

def UsesOnly (p : ℕ → Prop) (w : Word) : Prop := ∀ i ∈ w, p i

section IndexSets

variable {p q : ℕ → Prop} {i j : ℕ} {u v e f : Word}

lemma UsesOnly.nil (p : ℕ → Prop) : UsesOnly p [] := by simp [UsesOnly]

lemma uses_cons : UsesOnly p (i :: u) ↔ p i ∧ UsesOnly p u := by
  simp [UsesOnly]

lemma uses_append : UsesOnly p (u ++ v) ↔ UsesOnly p u ∧ UsesOnly p v := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (List.mem_append.mpr (Or.inl hi)),
      fun i hi => h i (List.mem_append.mpr (Or.inr hi))⟩
  · rintro ⟨a,b⟩ i hi
    exact (List.mem_append.mp hi).elim (a i) (b i)

lemma uses_reverse : UsesOnly p u.reverse ↔ UsesOnly p u := by
  simp [UsesOnly]

lemma UsesOnly.mono (hu : UsesOnly p u) (h : ∀ i, p i → q i) : UsesOnly q u :=
  fun i hi => h i (hu i hi)

lemma UsesOnly.comp (hi : p i) (hj : p j) : UsesOnly p (C i j) := by
  unfold C
  split
  · exact UsesOnly.nil _
  split <;> simp [UsesOnly,hi,hj]

lemma uses_cell : UsesOnly p (i :: (C i j ++ u)) ↔ p i ∧ p j ∧ UsesOnly p u := by
  rw [uses_cons,uses_append]
  by_cases h : i = j
  · subst j
    simp [C_self,UsesOnly.nil]
  rcases C_cases h with ⟨_,e,_⟩|⟨e,_⟩ <;> rw [e] <;>
    simp only [uses_cons,UsesOnly.nil] <;> tauto

lemma Eqv.uses (h : Eqv u v) (p : ℕ → Prop) : UsesOnly p u ↔ UsesOnly p v := by
  induction h with
  | refl => rfl
  | atom => rw [uses_cell,uses_cell]; tauto
  | cons i _ ih => rw [uses_cons,uses_cons,ih]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma Grid.uses (h : Grid u v e f) (hu : UsesOnly p u) (hv : UsesOnly p v) :
    UsesOnly p e ∧ UsesOnly p f := by
  induction h with
  | left => exact ⟨hv,hu⟩
  | right => exact ⟨hv,hu⟩
  | fork _ _ ih ik =>
    rw [uses_cons] at hu hv
    obtain ⟨he,hk⟩ := ih hu.2 (UsesOnly.comp hu.1 hv.1)
    obtain ⟨hr,hs⟩ := ik (uses_append.mpr ⟨UsesOnly.comp hv.1 hu.1,hk⟩) hv.2
    exact ⟨uses_append.mpr ⟨he,hr⟩,hs⟩

end IndexSets

def asc : ℕ → Word
  | 0 => []
  | n + 1 => asc n ++ [n]

def half : ℕ → Word
  | 0 => []
  | n + 1 => asc (n + 1) ++ half n

section HalfTwist

variable {m n i j : ℕ} {u v : Word}

lemma asc_lt (n : ℕ) : UsesOnly (· < n) (asc n) := by
  induction n with
  | zero => exact UsesOnly.nil _
  | succ n ih =>
    rw [asc,uses_append]
    exact ⟨ih.mono (by intro i hi; omega),by simp [UsesOnly]⟩

lemma half_lt (n : ℕ) : UsesOnly (· < n) (half n) := by
  induction n with
  | zero => exact UsesOnly.nil _
  | succ n ih =>
    rw [half,uses_append]
    exact ⟨asc_lt _,ih.mono (by intro i hi; omega)⟩

lemma far (h : i + 1 < j) (u : Word) : Eqv (j :: i :: u) (i :: j :: u) := by
  have h₁ : C j i = [i] := by unfold C; split_ifs <;> first | rfl | omega
  have h₂ : C i j = [j] := by unfold C; split_ifs <;> first | rfl | omega
  exact Eqv.cell h₁ h₂ u

lemma near (i : ℕ) : Eqv [i+1,i,i+1] [i,i+1,i] := by
  have h₁ : C (i+1) i = [i,i+1] := by simp [C]
  have h₂ : C i (i+1) = [i+1,i] := by simp [C]
  exact Eqv.cell h₁ h₂ []

lemma commute_lower (h : UsesOnly (· < i) u) : Eqv ((i+1) :: u) (u ++ [i+1]) := by
  induction u with
  | nil => exact .refl _
  | cons j u ih =>
    rw [uses_cons] at h
    exact (far (i := j) (j := i+1) (by omega) u).trans (.cons j (ih h.2))

lemma asc_shift (h : i + 1 < n) : Eqv ((i+1) :: asc n) (asc n ++ [i]) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [asc]
    by_cases e : n = i + 1
    · subst n
      rw [asc]
      have t := (commute_lower (asc_lt i)).append [i,i+1]
      simp only [List.cons_append,List.append_assoc,List.nil_append] at t ⊢
      exact t.trans ((near i).prepend _)
    · have h₁ : i+1 < n := by omega
      have t := (ih h₁).append [n]
      simp only [List.cons_append,List.append_assoc,List.nil_append] at t ⊢
      exact t.trans ((far h₁ []).symm.prepend _)

lemma desc_shift (h : i + 1 < n) :
    Eqv (i :: (asc n).reverse) ((asc n).reverse ++ [i+1]) := by
  simpa using (asc_shift h).reverse.symm

lemma half_rev (n : ℕ) : Eqv (half (n+1)) (half n ++ (asc (n+1)).reverse) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have a := ih.prepend (asc (n+1) ++ [n+1])
    have b := ((commute_lower (half_lt n)).append (asc (n+1)).reverse).prepend (asc (n+1))
    rw [half,asc]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
      List.cons_append] at a b ⊢
    change Eqv _ ((asc (n+1) ++ half n) ++ (n+1) :: (asc (n+1)).reverse)
    rw [List.append_assoc (asc (n+1)) (half n)]
    exact a.trans b

lemma asc_start {n : ℕ} (h : 0 < n) : ∃ u, asc n = 0 :: u := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨u,hu⟩ := ih (by omega)
      rw [asc,hu]
      exact ⟨_,rfl⟩

lemma half_start (h : i < n) : ∃ w, Eqv (half n) (i :: w) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [half]
    cases i with
    | zero =>
      obtain ⟨u,e⟩ := asc_start (show 0 < n+1 by omega)
      rw [e]
      exact ⟨_,.refl _⟩
    | succ i =>
      obtain ⟨w,e⟩ := ih (i := i) (by omega)
      refine ⟨asc (n+1) ++ w,(e.prepend _).trans ?_⟩
      simpa only [List.cons_append,List.append_assoc,List.nil_append] using
        (asc_shift h).symm.append w

lemma half_slide (h : i < n) : Eqv (i :: half n) (half n ++ [n-1-i]) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases n with
      | zero => exact .refl _
      | succ n =>
        have e := half_rev (n+1)
        have p := ih (i := 0) (by omega)
        simp only [Nat.add_sub_cancel,Nat.sub_zero] at p ⊢
        have q := p.append (asc (n+2)).reverse
        have t := (desc_shift (i := n) (n := n+2) (by omega)).prepend (half (n+1))
        refine (Eqv.cons 0 e).trans (?_ : Eqv _ _)
        apply Eqv.trans _ (e.symm.append [n+1])
        simp only [List.cons_append,List.append_assoc,List.nil_append] at q t ⊢
        exact q.trans t
    | succ i =>
      have p := (asc_shift h).append (half n)
      have t := (ih (i := i) (by omega)).prepend (asc (n+1))
      rw [show n+1-1-(i+1) = n-1-i by omega,half]
      simp only [List.cons_append,List.append_assoc,List.nil_append] at p t ⊢
      exact p.trans t

end HalfTwist

section CommonWords

variable {n i : ℕ} {u v : Word} {p : ℕ → Prop}

lemma has_bound (u : Word) : ∃ n, UsesOnly (· < n) u := by
  induction u with
  | nil => exact ⟨0,UsesOnly.nil _⟩
  | cons i u ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+i+1,uses_cons.mpr ⟨by omega,hn.mono (by intro j hj; omega)⟩⟩

lemma slide_word (h : UsesOnly (· < n) u) : ∃ w, Eqv (u ++ half n) (half n ++ w) := by
  induction u with
  | nil => exact ⟨[],by rw [List.nil_append,List.append_nil]; exact .refl _⟩
  | cons i u ih =>
    rw [uses_cons] at h
    obtain ⟨w,hw⟩ := ih h.2
    refine ⟨(n-1-i) :: w,(Eqv.cons i hw).trans ?_⟩
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using
      (half_slide h.1).append w

lemma common_atom (i : ℕ) (v : Word) : ∃ x y, Eqv (i :: x) (v ++ y) := by
  obtain ⟨n,h⟩ := has_bound (i :: v)
  rw [uses_cons] at h
  obtain ⟨w,hw⟩ := slide_word h.2
  obtain ⟨t,ht⟩ := half_start h.1
  exact ⟨t ++ w,half n,(ht.symm.append w).trans hw.symm⟩

lemma common (u v : Word) : ∃ x y, Eqv (u ++ x) (v ++ y) := by
  induction u generalizing v with
  | nil => exact ⟨v,[],by rw [List.nil_append,List.append_nil]; exact .refl _⟩
  | cons i u ih =>
    obtain ⟨r,s,h⟩ := common_atom i v
    obtain ⟨x,y,k⟩ := ih r
    refine ⟨x,s ++ y,(Eqv.cons i k).trans ?_⟩
    simpa only [List.cons_append,List.append_assoc] using h.append y

lemma common_right (hu : UsesOnly p u) (hv : UsesOnly p v) :
    ∃ e f, UsesOnly p e ∧ UsesOnly p f ∧ Eqv (u ++ e) (v ++ f) ∧
      ∀ a b, Eqv (u ++ a) (v ++ b) → ∃ z, Eqv a (e ++ z) ∧ Eqv b (f ++ z) := by
  obtain ⟨_,_,h⟩ := common u v
  obtain ⟨e,f,hg⟩ := h.grid
  obtain ⟨he,hf⟩ := hg.uses hu hv
  exact ⟨e,f,he,hf,hg.sound,fun _ _ k => hg.split (prefix_all _) k le_rfl⟩

lemma common_left (hu : UsesOnly p u) (hv : UsesOnly p v) :
    ∃ e f, UsesOnly p e ∧ UsesOnly p f ∧ Eqv (e ++ u) (f ++ v) ∧
      ∀ a b, Eqv (a ++ u) (b ++ v) → ∃ z, Eqv a (z ++ e) ∧ Eqv b (z ++ f) := by
  obtain ⟨e,f,h₁,h₂,he,hf⟩ := common_right (uses_reverse.mpr hu) (uses_reverse.mpr hv)
  refine ⟨e.reverse,f.reverse,uses_reverse.mpr h₁,uses_reverse.mpr h₂,?_,?_⟩
  · simpa only [List.reverse_append,List.reverse_reverse] using he.reverse
  · intro a b hab
    have t := hab.reverse
    rw [List.reverse_append,List.reverse_append] at t
    obtain ⟨z,hz,hz'⟩ := hf _ _ t
    exact ⟨z.reverse,by simpa only [List.reverse_append,List.reverse_reverse] using hz.reverse,
      by simpa only [List.reverse_append,List.reverse_reverse] using hz'.reverse⟩

end CommonWords

def FractionEq (x y : Word × Word) : Prop :=
  ∃ r s, Eqv (x.1 ++ r) (y.1 ++ s) ∧ Eqv (x.2 ++ r) (y.2 ++ s)

section Fractions

variable {x y z : Word × Word} {u v r s : Word}

lemma FractionEq.refl (x : Word × Word) : FractionEq x x :=
  ⟨[],[],.refl _,.refl _⟩

lemma FractionEq.symm (h : FractionEq x y) : FractionEq y x := by
  obtain ⟨r,s,h,k⟩ := h
  exact ⟨s,r,h.symm,k.symm⟩

lemma denominator {a b c d : Word} (h : Eqv (u ++ a) (v ++ b))
    (k : Eqv (b ++ c) (r ++ d)) :
    Eqv (u ++ (a ++ c)) (v ++ (r ++ d)) := by
  have e := h.append c
  rw [List.append_assoc,List.append_assoc] at e
  exact e.trans (k.prepend v)

lemma FractionEq.trans (h : FractionEq x y) (k : FractionEq y z) : FractionEq x z := by
  obtain ⟨a,b,h₁,h₂⟩ := h
  obtain ⟨r,s,k₁,k₂⟩ := k
  obtain ⟨c,d,e⟩ := common b r
  refine ⟨a ++ c,s ++ d,(denominator h₁ e).trans ?_,(denominator h₂ e).trans ?_⟩
  · simpa only [List.append_assoc] using k₁.append d
  · simpa only [List.append_assoc] using k₂.append d

def fracSetoid : Setoid (Word × Word) where
  r := FractionEq
  iseqv := ⟨FractionEq.refl,fun h => FractionEq.symm h,fun h k => FractionEq.trans h k⟩

abbrev Fraction := Quotient fracSetoid

def fraction (u v : Word) : Fraction := Quotient.mk fracSetoid (u,v)

lemma fraction_eq : fraction u v = fraction r s ↔ FractionEq (u,v) (r,s) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def act (i : ℕ) (q : Fraction) : Fraction := by
  refine Quotient.liftOn q (fun a => fraction (i :: a.1) a.2) ?_
  intro x y h
  change FractionEq x y at h
  obtain ⟨r,s,h,k⟩ := h
  exact fraction_eq.mpr ⟨r,s,Eqv.cons i h,k⟩

lemma act_frac (i : ℕ) (u v : Word) : act i (fraction u v) = fraction (i :: u) v := rfl

lemma act_bijective (i : ℕ) : Function.Bijective (act i) := by
  constructor
  · intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ x y =>
      obtain ⟨a,b⟩ := x
      obtain ⟨c,d⟩ := y
      change act i (fraction a b) = act i (fraction c d) → fraction a b = fraction c d
      rw [act_frac,act_frac,fraction_eq,fraction_eq]
      rintro ⟨r,s,h,k⟩
      change Eqv ([i] ++ (a ++ r)) ([i] ++ (c ++ s)) at h
      exact ⟨r,s,h.cancel_left,k⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨a,b⟩ := x
      obtain ⟨r,s,h⟩ := common a [i]
      refine ⟨fraction s (b ++ r),?_⟩
      change fraction (i :: s) (b ++ r) = fraction a b
      exact fraction_eq.mpr ⟨[],r,by change Eqv ((i :: s) ++ []) (a ++ r); rw [List.append_nil]; exact h.symm,
        by change Eqv ((b ++ r) ++ []) (b ++ r); rw [List.append_nil]; exact .refl _⟩

noncomputable def regular (i : ℕ) : Equiv.Perm Fraction := Equiv.ofBijective (act i) (act_bijective i)

end Fractions

def product {G : Type} [Group G] (s : ℕ → G) (w : Word) := (w.map s).prod

def Relations {G : Type} [Group G] (s : ℕ → G) : Prop :=
  ∀ i j, product s (i :: C i j) = product s (j :: C j i)

section Embedding

variable {G : Type} [Group G] {u v : Word} {s : ℕ → G}

lemma product_append (s : ℕ → G) (u v : Word) :
    product s (u ++ v) = product s u * product s v := by
  simp [product]

lemma product_cons (s : ℕ → G) (i : ℕ) (u : Word) :
    product s (i :: u) = s i * product s u := by
  simp [product]

lemma regular_apply (w u v : Word) :
    product regular w (fraction u v) = fraction (w ++ u) v := by
  induction w with
  | nil => simp [product]
  | cons i w ih =>
    rw [product_cons,Equiv.Perm.mul_apply,ih]
    rfl

lemma Eqv.regular (h : Eqv u v) : product regular u = product regular v := by
  ext z
  induction z using Quotient.inductionOn with
  | _ p =>
    obtain ⟨a,b⟩ := p
    change product Pos.regular u (fraction a b) = product Pos.regular v (fraction a b)
    rw [regular_apply,regular_apply]
    exact fraction_eq.mpr ⟨[],[],(h.append a).append [],.refl _⟩

lemma regular_relations : Relations regular := by
  intro i j
  apply Eqv.regular
  simpa only [List.append_nil] using Eqv.atom i j []

lemma Eqv.product_eq (hs : Relations s) (h : Eqv u v) : product s u = product s v := by
  induction h with
  | refl => rfl
  | atom i j t =>
    rw [← List.cons_append,← List.cons_append,product_append,product_append,hs i j]
  | cons i _ ih => rw [product_cons,product_cons,ih]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma regular_eq : product regular u = product regular v ↔ Eqv u v := by
  refine ⟨?_,fun h => h.product_eq regular_relations⟩
  intro h
  have he : product regular u (fraction [] []) = product regular v (fraction [] []) := by rw [h]
  rw [regular_apply,regular_apply,List.append_nil,List.append_nil,fraction_eq] at he
  obtain ⟨r,t,hr,ht⟩ := he
  change Eqv (u ++ r) (v ++ t) at hr
  change Eqv r t at ht
  exact (hr.trans (ht.symm.prepend v)).cancel_right

end Embedding

abbrev Braid := Equiv.Perm Fraction

noncomputable def val (u : Word) : Braid := product regular u

def Signed (p : ℕ → Prop) (b : Braid) : Prop :=
  ∃ u v, UsesOnly p u ∧ UsesOnly p v ∧ b * val v = val u

section SignedWords

variable {a b c : Braid} {p q : ℕ → Prop} {u v w : Word}

lemma val_nil : val [] = 1 := by simp [val,product]

lemma val_append (u v : Word) : val (u ++ v) = val u * val v :=
  product_append regular u v

lemma val_eq : val u = val v ↔ Eqv u v := regular_eq

lemma Eqv.vals (h : Eqv u v) : val u = val v := val_eq.mpr h

lemma Signed.of_word (h : UsesOnly p u) : Signed p (val u) :=
  ⟨u,[],h,UsesOnly.nil _,by rw [val_nil,mul_one]⟩

lemma Signed.one (p : ℕ → Prop) : Signed p 1 := by
  rw [← val_nil]
  exact Signed.of_word (UsesOnly.nil _)

lemma Signed.mono (ha : Signed p a) (h : ∀ i, p i → q i) : Signed q a := by
  obtain ⟨u,v,hu,hv,e⟩ := ha
  exact ⟨u,v,hu.mono h,hv.mono h,e⟩

lemma Signed.inv (ha : Signed p a) : Signed p a⁻¹ := by
  obtain ⟨u,v,hu,hv,e⟩ := ha
  exact ⟨v,u,hv,hu,by rw [← e,inv_mul_cancel_left]⟩

lemma Signed.mul (ha : Signed p a) (hb : Signed p b) : Signed p (a * b) := by
  obtain ⟨u,v,hu,hv,e⟩ := ha
  obtain ⟨x,y,hx,hy,f⟩ := hb
  obtain ⟨r,s,hr,hs,g,_⟩ := common_right hv hx
  have k := g.vals
  rw [val_append,val_append] at k
  refine ⟨u ++ r,y ++ s,uses_append.mpr ⟨hu,hr⟩,uses_append.mpr ⟨hy,hs⟩,?_⟩
  rw [val_append,val_append,mul_assoc,← mul_assoc b,f,← k,← mul_assoc,e]

lemma Signed.chain (ha : Signed p (a⁻¹ * b)) (hb : Signed p (b⁻¹ * c)) :
    Signed p (a⁻¹ * c) := by
  simpa [mul_assoc] using ha.mul hb

lemma Signed.flip (ha : Signed p (a⁻¹ * b)) : Signed p (b⁻¹ * a) := by
  simpa using ha.inv

lemma Signed.relative : Signed p ((val u)⁻¹ * val v) ↔
    ∃ x y, UsesOnly p x ∧ UsesOnly p y ∧ Eqv (u ++ x) (v ++ y) := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    refine ⟨x,y,hx,hy,val_eq.mp ?_⟩
    rw [val_append,val_append,← h,mul_assoc (val u)⁻¹,mul_inv_cancel_left]
  · rintro ⟨x,y,hx,hy,h⟩
    have e := h.vals
    rw [val_append,val_append] at e
    exact ⟨x,y,hx,hy,by rw [mul_assoc,← e,inv_mul_cancel_left]⟩

lemma Signed.left_fraction (hb : Signed p b) :
    ∃ s t, UsesOnly p s ∧ UsesOnly p t ∧ val s * b = val t := by
  obtain ⟨u,v,hu,hv,h⟩ := hb
  obtain ⟨s,t,hs,ht,e,_⟩ := common_left hu hv
  have k := e.vals
  rw [val_append,val_append] at k
  refine ⟨s,t,hs,ht,?_⟩
  apply mul_right_cancel (b := val v)
  rw [mul_assoc,h,k]

lemma Signed.denominator (hb : Signed p b) :
    ∃ d e, UsesOnly p d ∧ UsesOnly p e ∧ b * val d = val e ∧
      ∀ u v, b * val u = val v → ∃ z, Eqv u (d ++ z) ∧ Eqv v (e ++ z) := by
  obtain ⟨s,t,hs,ht,h⟩ := hb.left_fraction
  obtain ⟨d,e,hd,he,k,l⟩ := common_right ht hs
  refine ⟨d,e,hd,he,?_,?_⟩
  · have h₀ := k.vals
    rw [val_append,val_append] at h₀
    apply mul_left_cancel (a := val s)
    rw [← mul_assoc,h,h₀]
  · intro u v huv
    apply l
    apply val_eq.mp
    rw [val_append,val_append,← h,mul_assoc,huv]

lemma Signed.simultaneous (hb : Signed p b) :
    ∃ w, UsesOnly p w ∧ ∀ q : ℕ → Prop, (∃ u, Signed q (b⁻¹ * val u)) →
      ∃ d, UsesOnly q d ∧ b * val d = val w := by
  obtain ⟨d,w,_,hw,h,l⟩ := hb.denominator
  refine ⟨w,hw,?_⟩
  rintro q ⟨u,x,y,hx,_,e⟩
  have h₀ : b * val x = val (u ++ y) := by
    rw [val_append,← e,mul_assoc b⁻¹,mul_inv_cancel_left]
  obtain ⟨z,hz,_⟩ := l x (u ++ y) h₀
  exact ⟨d,(uses_append.mp ((hz.uses q).mp hx)).1,h⟩

end SignedWords

section Stripping

variable {u v a : Word} {q : ℕ → Prop}

lemma shortest (q : ℕ → Prop) (u : Word) :
    ∃ a, Signed q ((val u)⁻¹ * val a) ∧
      ∀ v, Signed q ((val u)⁻¹ * val v) → a.length ≤ v.length := by
  classical
  have h : ∃ n : ℕ, ∃ v : Word, v.length = n ∧ Signed q ((val u)⁻¹ * val v) :=
    ⟨u.length,u,rfl,by rw [inv_mul_cancel]; exact Signed.one _⟩
  obtain ⟨a,ha,ea⟩ := Nat.find_spec h
  refine ⟨a,ea,?_⟩
  intro v hv
  rw [ha]
  exact Nat.find_min' h ⟨v,rfl,hv⟩

lemma common_base (h : Signed q ((val a)⁻¹ * val v)) :
    ∃ w r s, UsesOnly q r ∧ UsesOnly q s ∧ Eqv a (w ++ r) ∧ Eqv v (w ++ s) := by
  obtain ⟨x,y,hx,hy,e⟩ := Signed.relative.mp h
  obtain ⟨r,s,hr,hs,_,k⟩ := common_left hx hy
  obtain ⟨w,h₁,h₂⟩ := k a v e
  exact ⟨w,r,s,hr,hs,h₁,h₂⟩

lemma Signed.suffix {r : Word} (h : UsesOnly q r) (k : Eqv v (a ++ r)) :
    Signed q ((val a)⁻¹ * val v) := by
  rw [k.vals,val_append,inv_mul_cancel_left]
  exact Signed.of_word h

lemma strip (q : ℕ → Prop) (u : Word) :
    ∃ a, ∀ v, Signed q ((val u)⁻¹ * val v) ↔ ∃ r, UsesOnly q r ∧ Eqv v (a ++ r) := by
  obtain ⟨a,ha,hmin⟩ := shortest q u
  refine ⟨a,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨w,r,s,hr,hs,e,k⟩ := common_base (ha.flip.chain hv)
    have hw := hmin w (ha.chain (Signed.suffix hr e).flip)
    have hlen := e.length_eq
    rw [List.length_append] at hlen
    have er : r = [] := List.length_eq_zero_iff.mp (by omega)
    rw [er,List.append_nil] at e
    exact ⟨s,hs,k.trans (e.symm.append s)⟩
  · rintro ⟨r,hr,k⟩
    exact ha.chain (Signed.suffix hr k)

end Stripping

end Pos

namespace Pos

def valid (n i : ℕ) : Prop := i + 1 < n

def swapAt {A : Type} (f g : A → A → A) : ℕ → List A → List A
  | 0, x :: y :: w => f x y :: g x y :: w
  | i+1, x :: w => x :: swapAt f g i w
  | _, w => w

def run {A : Type} (f g : A → A → A) : Word → List A → List A
  | [], w => w
  | i :: u, w => run f g u (swapAt f g i w)

section Action

variable {A : Type} {f g : A → A → A} {u v : Word} {i j : ℕ}

lemma swap_length (f g : A → A → A) (i : ℕ) (w : List A) :
    (swapAt f g i w).length = w.length := by
  induction i generalizing w with
  | zero =>
    match w with
    | [] | [_] | _ :: _ :: _ => rfl
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons x w => simp [swapAt,ih]

lemma run_length (f g : A → A → A) (u : Word) (w : List A) :
    (run f g u w).length = w.length := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih => rw [run,ih,swap_length]

lemma run_append (f g : A → A → A) (u v : Word) (w : List A) :
    run f g (u ++ v) w = run f g v (run f g u w) := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,run,ih]

lemma swaps_commute (f g : A → A → A) (w : List A) (h : i+1 < j) :
    swapAt f g j (swapAt f g i w) = swapAt f g i (swapAt f g j w) := by
  induction i generalizing j w with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    match w with
    | [] | [_] | _ :: _ :: _ => rfl
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases w with
      | nil => rfl
      | cons x w => simp only [swapAt,ih (j := j) w (by omega)]

lemma swaps_adjacent (h : IsYangBaxter f g) (w : List A) (hi : i+2 < w.length) :
    swapAt f g i (swapAt f g (i+1) (swapAt f g i w)) =
      swapAt f g (i+1) (swapAt f g i (swapAt f g (i+1) w)) := by
  induction i generalizing w with
  | zero =>
    match w with
    | [] | [_] | [_,_] => simp at hi
    | x :: y :: z :: w => simp only [swapAt]; rw [h.1,h.2.1,h.2.2]
  | succ i ih =>
    cases w with
    | nil => simp at hi
    | cons x w =>
      rw [List.length_cons] at hi
      simp only [swapAt,ih w (by omega)]

lemma swap_relation (h : IsYangBaxter f g) (w : List A)
    (hi : valid w.length i) (hj : valid w.length j) :
    run f g (i :: C i j) w = run f g (j :: C j i) w := by
  by_cases e : i = j
  · rw [e]
  unfold valid at hi hj
  by_cases a : i+1 = j
  · subst j
    simp only [C,show i ≠ i+1 by omega,show i+1 ≠ i by omega,if_false,or_true,true_or,
      if_true,run]
    exact swaps_adjacent h w hj
  by_cases b : j+1 = i
  · subst i
    simp only [C,show j ≠ j+1 by omega,show j+1 ≠ j by omega,if_false,or_true,true_or,
      if_true,run]
    exact (swaps_adjacent h w hi).symm
  have c : C i j = [j] := by simp [C,e,a,b]
  have d : C j i = [i] := by simp [C,show j ≠ i from fun h => e h.symm,a,b]
  rw [c,d]
  by_cases lt : i < j
  · exact swaps_commute f g w (i := i) (j := j) (by omega)
  exact (swaps_commute f g w (i := j) (j := i) (by omega)).symm

lemma Eqv.run_eq (h : IsYangBaxter f g) (he : Eqv u v) (w : List A)
    (hu : UsesOnly (valid w.length) u) : run f g u w = run f g v w := by
  induction he generalizing w with
  | refl => rfl
  | atom i j t =>
    rw [uses_cell] at hu
    rw [← List.cons_append,← List.cons_append,run_append,run_append,swap_relation h w hu.1 hu.2.1]
  | cons i _ ih =>
    rw [run,run]
    exact ih _ (by rw [swap_length]; exact (uses_cons.mp hu).2)
  | symm e ih => exact (ih w ((e.uses _).mpr hu)).symm
  | trans e _ ih it => exact (ih w hu).trans (it w ((e.uses _).mp hu))

end Action

end Pos

section Playing

open Pos

def liftedF (f : X → X → X) (x y : FreeGroup I × X) : FreeGroup I × X := (y.1,f x.2 y.2)

def liftedG (g : X → X → X) (x y : FreeGroup I × X) : FreeGroup I × X :=
  (y.1⁻¹ * x.1 * y.1,g x.2 y.2)

def play (f g : X → X → X) (u : Word) (w : Route I X) := run (liftedF f) (liftedG g) u w

variable {f g : X → X → X} {u v w l r : Route I X}

lemma Orbit.length_eq {u v : Route I X} (h : Orbit f g u v) : u.length = v.length := by
  induction h with
  | start => rfl
  | move l r a b x y h ih => simpa using ih

lemma Orbit.trans (h : Orbit f g u v) (k : Orbit f g v w) : Orbit f g u w := by
  induction k with
  | start => exact h
  | move l r a b x y _ ih => exact Orbit.move l r a b x y ih

lemma Orbit.context (h : Orbit f g u v) (p q : Route I X) :
    Orbit f g (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | start => exact Orbit.start
  | move l r a b x y _ ih =>
    have h := Orbit.move (p ++ l) (r ++ q) a b x y
      (w := p ++ u ++ q) (f := f) (g := g) (by simpa [List.append_assoc] using ih)
    simpa [List.append_assoc] using h

lemma Orbit.append (h : Orbit f g u v) (k : Orbit f g l r) :
    Orbit f g (u ++ l) (v ++ r) := by
  apply (h.context [] l).trans
  simpa using k.context v []

lemma lift_yb (h : IsYangBaxter f g) :
    IsYangBaxter (liftedF f (I := I)) (liftedG g) := by
  refine ⟨?_,?_,?_⟩ <;> intro x y z <;>
    simp [liftedF,liftedG,mul_assoc]
  · exact h.1 _ _ _
  · exact h.2.1 _ _ _
  · exact h.2.2 _ _ _

lemma play_eq (h : IsYangBaxter f g) {u v : Word} (he : Eqv u v)
    (w : Route I X) (hu : UsesOnly (valid w.length) u) : play f g u w = play f g v w :=
  he.run_eq (lift_yb h) w hu

lemma swap_offset {A : Type} (f g : A → A → A) (l r : List A) (i : ℕ) :
    swapAt f g (l.length + i) (l ++ r) = l ++ swapAt f g i r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,show l.length + 1 + i = l.length + i + 1 by omega,
      List.cons_append,swapAt,ih,List.cons_append]

lemma swap_left {A : Type} (f g : A → A → A) (l r : List A) (i : ℕ) (hi : valid l.length i) :
    swapAt f g i (l ++ r) = swapAt f g i l ++ r := by
  unfold valid at hi
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [List.length_cons] at hi
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons => rfl
    | succ i =>
      simp only [List.cons_append,swapAt,ih i (by omega)]

lemma swap_path (f g : X → X → X) (l r : Route I X) (a b : FreeGroup I) (x y : X) :
    swapAt (liftedF f) (liftedG g) l.length (l ++ (a,x) :: (b,y) :: r) =
      l ++ (b,f x y) :: (b⁻¹ * a * b,g x y) :: r := by
  exact swap_offset (liftedF f) (liftedG g) l ((a,x) :: (b,y) :: r) 0

lemma swap_cut (w : Route I X) (i : ℕ) (hi : valid w.length i) :
    ∃ (l r : Route I X) (a b : FreeGroup I) (x y : X), l.length = i ∧ w = l ++ (a,x) :: (b,y) :: r := by
  unfold valid at hi
  induction i generalizing w with
  | zero =>
    match w with
    | [] | [_] => simp at hi
    | (a,x) :: (b,y) :: r => exact ⟨[],r,a,b,x,y,rfl,rfl⟩
  | succ i ih =>
    cases w with
    | nil => simp at hi
    | cons p w =>
      rw [List.length_cons] at hi
      obtain ⟨l,r,a,b,x,y,e,h⟩ := ih w (by omega)
      exact ⟨p :: l,r,a,b,x,y,by simp [e],by rw [h]; rfl⟩

lemma swap_orbit (f g : X → X → X) (w : Route I X) (i : ℕ) (hi : valid w.length i) :
    Orbit f g w (swapAt (liftedF f) (liftedG g) i w) := by
  obtain ⟨l,r,a,b,x,y,rfl,rfl⟩ := swap_cut w i hi
  rw [swap_path]
  exact .move l r a b x y .start

lemma orbit_iff {w t : Route I X} :
    Orbit f g w t ↔ ∃ u, UsesOnly (valid w.length) u ∧ play f g u w = t := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨[],UsesOnly.nil _,rfl⟩
    | move l r a b x y h ih =>
      obtain ⟨u,hu,e⟩ := ih
      refine ⟨u ++ [l.length],uses_append.mpr ⟨hu,?_⟩,?_⟩
      · rw [h.length_eq]
        simp [UsesOnly,valid]
      · unfold play at e ⊢
        rw [run_append,e,run,run,swap_path]
  · rintro ⟨u,hu,rfl⟩
    induction u generalizing w with
    | nil => exact .start
    | cons i u ih =>
      rw [uses_cons] at hu
      apply (swap_orbit f g w i hu.1).trans
      exact ih (by rw [swap_length]; exact hu.2)

def internal (n k i : ℕ) : Prop := valid n i ∧ i + 1 ≠ k

lemma run_left {A : Type} (f g : A → A → A) (l r : List A) (u : Word)
    (h : UsesOnly (valid l.length) u) :
    run f g u (l ++ r) = run f g u l ++ r := by
  induction u generalizing l with
  | nil => rfl
  | cons i u ih =>
    rw [uses_cons] at h
    rw [run,run,swap_left f g l r i h.1]
    exact ih _ (by rw [swap_length]; exact h.2)

lemma run_offset {A : Type} (f g : A → A → A) (l r : List A) (u : Word) :
    run f g (u.map (l.length + ·)) (l ++ r) = l ++ run f g u r := by
  induction u generalizing r with
  | nil => rfl
  | cons i u ih =>
    rw [List.map_cons,run,swap_offset,ih,run]

lemma play_blocks (l r : Route I X) (u v : Word)
    (hu : UsesOnly (valid l.length) u) (hv : UsesOnly (valid r.length) v) :
    let t := u ++ v.map (l.length + ·)
    UsesOnly (internal (l ++ r).length l.length) t ∧
      play f g t (l ++ r) = play f g u l ++ play f g v r := by
  constructor
  · rw [uses_append]
    constructor
    · refine hu.mono ?_
      intro i hi
      unfold valid at hi
      unfold internal valid
      rw [List.length_append]
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have h := hv j hj
      unfold valid at h
      unfold internal valid
      rw [List.length_append]
      omega
  · unfold play
    rw [run_append,run_left _ _ _ _ _ hu]
    simpa only [run_length] using
      run_offset (liftedF f) (liftedG g) (run (liftedF f) (liftedG g) u l) r v

lemma internal_run (l r : Route I X) (u : Word)
    (hu : UsesOnly (internal (l ++ r).length l.length) u) :
    ∃ s t, Orbit f g l s ∧ Orbit f g r t ∧ play f g u (l ++ r) = s ++ t := by
  induction u generalizing l r with
  | nil => exact ⟨l,r,.start,.start,rfl⟩
  | cons i u ih =>
    rw [uses_cons] at hu
    have hi := hu.1
    unfold internal valid at hi
    rw [List.length_append] at hi
    by_cases e : i + 1 < l.length
    · let a := swapAt (liftedF f) (liftedG g) i l
      have ha : a.length = l.length := swap_length _ _ _ _
      obtain ⟨s,t,hs,ht,h⟩ := ih a r (by
        rw [List.length_append,ha,← List.length_append]
        exact hu.2)
      refine ⟨s,t,(swap_orbit f g l i e).trans hs,ht,?_⟩
      unfold play
      rw [run,swap_left _ _ _ _ _ e]
      exact h
    · obtain ⟨j,rfl⟩ : ∃ j, i = l.length + j := ⟨i - l.length,by omega⟩
      let a := swapAt (liftedF f) (liftedG g) j r
      have ha : a.length = r.length := swap_length _ _ _ _
      obtain ⟨s,t,hs,ht,h⟩ := ih l a (by
        rw [List.length_append,ha,← List.length_append]
        exact hu.2)
      refine ⟨s,t,hs,(swap_orbit f g r j (by unfold valid; omega)).trans ht,?_⟩
      unfold play
      rw [run,swap_offset]
      exact h

lemma play_internal {l r w : Route I X} :
    (∃ u, UsesOnly (internal (l ++ r).length l.length) u ∧ play f g u (l ++ r) = w) ↔
      ∃ s t, Orbit f g l s ∧ Orbit f g r t ∧ w = s ++ t := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact internal_run l r u hu
  · rintro ⟨s,t,hs,ht,rfl⟩
    obtain ⟨u,hu,rfl⟩ := orbit_iff.mp hs
    obtain ⟨v,hv,rfl⟩ := orbit_iff.mp ht
    exact ⟨_,play_blocks l r u v hu hv⟩

end Playing

def alphabet (S : Finset I) := Subgroup.closure (FreeGroup.of '' (S : Set I))

def InfLaw (I : Type) : Prop :=
  ∀ {S T : Finset I}, Disjoint S T →
    ∀ {L L' R R' : Subgroup (FreeGroup I)}, L ≤ alphabet S → L' ≤ alphabet S →
      R ≤ alphabet T → R' ≤ alphabet T →
      (L ⊔ R) ⊓ (L' ⊔ R') = (L ⊓ L') ⊔ (R ⊓ R')

def FreeJoinLaw (I X : Type) : Prop :=
  ∀ {S T : Finset I}, Disjoint S T → ∀ {u v : Route I X},
    Independent u → Independent v → spanOf u ≤ alphabet S → spanOf v ≤ alphabet T →
    Independent (u ++ v)

section Factors

open Monoid (CoprodI)
open Monoid.CoprodI (Word)

abbrev Copies (D : Type) (_ : Bool) := D

def inclusion {D : Type} [Group D] (i : Bool) : D →* CoprodI (Copies D) :=
  CoprodI.of (M := Copies D) (i := i)

def foldCopies {D : Type} [Group D] : CoprodI (Copies D) →* D :=
  CoprodI.lift (fun _ => MonoidHom.id D)

open scoped Classical in
noncomputable def splitCopies (S : Finset I) : FreeGroup I →* CoprodI (Copies (FreeGroup I)) :=
  FreeGroup.lift (fun i => if i ∈ S then inclusion true (FreeGroup.of i)
    else inclusion false (FreeGroup.of i))

lemma fold_split (S : Finset I) (a : FreeGroup I) :
    foldCopies (splitCopies S a) = a := by
  classical
  have h (i : I) :
      (foldCopies.comp (splitCopies S)) (FreeGroup.of i) = FreeGroup.of i := by
    simp only [MonoidHom.comp_apply, splitCopies, FreeGroup.lift_apply_of]
    split <;> simp [foldCopies,inclusion]
  exact (FreeGroup.lift_unique (f := FreeGroup.of) (foldCopies.comp (splitCopies S)) h).trans
    (FreeGroup.lift_of_apply a)

lemma split_on {S T : Finset I} {b : Bool}
    (h : ∀ i ∈ T, i ∈ S ↔ b = true) {x : FreeGroup I} (hx : x ∈ alphabet T) :
    splitCopies S x = inclusion b x := by
  classical
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i,hi,rfl⟩ := hz
    cases b
    · have hn : i ∉ S := by simp [h i hi]
      simp [splitCopies,hn]
    · simp [splitCopies,(h i hi).mpr rfl]
  | one => simp
  | mul x y _ _ ih ik => rw [map_mul,map_mul,ih,ik]
  | inv x _ ih => rw [map_inv,map_inv,ih]

variable {D : Type} [Group D]

def supportedWord (K : Bool → Subgroup D) (w : Word (Copies D)) : Prop :=
  ∀ i (x : D), (⟨i,x⟩ : Σ b, Copies D b) ∈ w.toList → x ∈ K i

lemma supported_cons [DecidableEq D] {K : Bool → Subgroup D} {w : Word (Copies D)}
    (hw : supportedWord K w) {j} {m : D} (hm : m ∈ K j) :
    supportedWord K (inclusion j m • w) := by
  intro i x hx
  rcases (Word.mem_smul_iff (M := Copies D) (i := i) (j := j) (m₁ := x) (m₂ := m) (w := w)).mp hx with ⟨_,h⟩|⟨_,hij,h⟩
  · exact hw i x h
  · subst i
    rcases h with h|⟨y,hy,h⟩|⟨_,h⟩
    · exact hw j x (List.mem_of_mem_tail h)
    · change x = m * y at h
      rw [h]
      exact (K j).mul_mem hm (hw j y (List.mem_of_mem_head? hy))
    · exact h.symm ▸ hm

lemma fold_supported {K : Bool → Subgroup D} {w : Word (Copies D)}
    (hw : supportedWord K w) {H : Subgroup D} (hk : ∀ i, K i ≤ H) :
    foldCopies w.prod ∈ H := by
  classical
  induction w using Word.consRecOn with
  | empty => simp
  | cons i m w h₁ h₂ ih =>
    rw [Word.prod_cons, map_mul]
    apply H.mul_mem
    · have he : foldCopies (CoprodI.of (i := i) m : CoprodI (Copies D)) = m :=
        CoprodI.lift_of (fun _ => MonoidHom.id D) m
      rw [he]
      exact hk i (hw i m List.mem_cons_self)
    · exact ih (fun j x hx => hw _ _ (List.mem_cons_of_mem _ hx))

def side (L R : Subgroup D) : Bool → Subgroup D
  | true => L
  | false => R

lemma word_of_sup [DecidableEq D] (s : D →* CoprodI (Copies D)) {L R : Subgroup D}
    (hl : ∀ x ∈ L, s x = inclusion true x)
    (hr : ∀ x ∈ R, s x = inclusion false x) {x : D} (hx : x ∈ L ⊔ R) :
    supportedWord (side L R) (s x • Word.empty) := by
  have step (z y : D) (hz : z ∈ L ∨ z ∈ R)
      (hy : supportedWord (side L R) (s y • Word.empty)) :
      supportedWord (side L R) (s (z * y) • Word.empty) := by
    rw [map_mul,mul_smul]
    rcases hz with h|h
    · rw [hl z h]
      exact supported_cons hy h
    · rw [hr z h]
      exact supported_cons hy h
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction_left with
  | one => simp [supportedWord,Word.empty]
  | mul_left z hz y _ ih => exact step z y hz ih
  | inv_mul_cancel z hz y _ ih =>
    apply step _ _ _ ih
    rcases hz with h|h
    · exact Or.inl (L.inv_mem h)
    · exact Or.inr (R.inv_mem h)

lemma factor_inf (I : Type) : InfLaw I := by
  classical
  intro S T hst L L' R R' hL hL' hR hR'
  refine le_antisymm ?_ (le_inf (sup_le_sup inf_le_left inf_le_left)
    (sup_le_sup inf_le_right inf_le_right))
  have hl : ∀ x ∈ alphabet S, splitCopies S x = inclusion true x :=
    fun _ hx => split_on (fun _ h => iff_of_true h rfl) hx
  have hr : ∀ x ∈ alphabet T, splitCopies S x = inclusion false x := by
    intro x hx
    apply split_on _ hx
    intro i hi
    have hn : i ∉ S := fun h => Finset.disjoint_left.mp hst h hi
    simp [hn]
  intro x hx
  have e := word_of_sup (splitCopies S) (L := L) (R := R)
    (fun z h => hl z (hL h)) (fun z h => hr z (hR h)) hx.1
  have d := word_of_sup (splitCopies S) (L := L') (R := R')
    (fun z h => hl z (hL' h)) (fun z h => hr z (hR' h)) hx.2
  have h : supportedWord (fun i => side L R i ⊓ side L' R' i)
      (splitCopies S x • Word.empty) := fun i y hy => ⟨e i y hy,d i y hy⟩
  have he : foldCopies (splitCopies S x • Word.empty).prod = x := by
    rw [Word.prod_smul, Word.prod_empty, mul_one, fold_split]
  rw [← he]
  apply fold_supported h
  intro i
  cases i
  · exact le_sup_right
  · exact le_sup_left

end Factors

section Independence

open Monoid (CoprodI)
open Monoid.CoprodI (Word)

variable {H : Bool → Type} [∀ b, Group (H b)] {D : Type} [Group D]

lemma image_reduced (s : D →* CoprodI (Copies D)) (e : ∀ i, H i →* D)
    (he : ∀ i, Function.Injective (e i)) (hs : ∀ i m, s (e i m) = inclusion i (e i m))
    (w : Word H) :
    ∃ v : Word (Copies D), v.fstIdx = w.fstIdx ∧ v.prod = s (CoprodI.lift e w.prod) := by
  classical
  induction w using Word.consRecOn with
  | empty => exact ⟨Word.empty,rfl,by simp⟩
  | cons i m w h₁ h₂ ih =>
    obtain ⟨v,hv,ev⟩ := ih
    have hn : e i m ≠ 1 := fun h => h₂ (he i (h.trans (map_one (e i)).symm))
    have hv' : v.fstIdx ≠ some i := by rw [hv]; exact h₁
    refine ⟨Word.cons (M := Copies D) (e i m) v hv' hn, by simp, ?_⟩
    rw [Word.prod_cons, Word.prod_cons, map_mul, CoprodI.lift_of, map_mul, hs, ev]
    rfl

lemma independent_copies (s : D →* CoprodI (Copies D)) (e : ∀ i, H i →* D)
    (he : ∀ i, Function.Injective (e i)) (hs : ∀ i m, s (e i m) = inclusion i (e i m)) :
    Function.Injective (CoprodI.lift e) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  let w := Word.equiv z
  have hw : w.prod = z := Word.equiv.symm_apply_apply z
  obtain ⟨v,hv,ev⟩ := image_reduced s e he hs w
  rw [hw,hz,map_one] at ev
  have h : v = Word.empty := Word.equiv.symm.injective ev
  rw [h] at hv
  rw [← hw]
  suffices ∀ p : Word H, p.fstIdx = none → p.prod = 1 from this w hv.symm
  intro p
  induction p using Word.consRecOn with
  | empty => simp
  | cons => simp

abbrev Blocks (m n : ℕ) (b : Bool) := FreeGroup (Fin (if b then m else n))

def blockLetters (m n : ℕ) : Fin (m + n) → CoprodI (Blocks m n) :=
  Fin.append (m := m) (n := n)
    (fun i => CoprodI.of (M := Blocks m n) (i := true) (FreeGroup.of i))
    (fun i => CoprodI.of (M := Blocks m n) (i := false) (FreeGroup.of i))

def pairedLift {m n : ℕ} (u : Fin m → D) (v : Fin n → D) :
    ∀ b, Blocks m n b →* D
  | true => FreeGroup.lift u
  | false => FreeGroup.lift v

lemma eval_blocks {m n : ℕ} (u : Fin m → D) (v : Fin n → D) (x : FreeGroup (Fin (m+n))) :
    CoprodI.lift (pairedLift u v) (FreeGroup.lift (blockLetters m n) x) =
      FreeGroup.lift (Fin.append u v) x := by
  let k := (CoprodI.lift (pairedLift u v)).comp (FreeGroup.lift (blockLetters m n))
  have h (i : Fin (m+n)) : k (FreeGroup.of i) = Fin.append u v i := by
    cases i using Fin.addCases <;> simp [k,blockLetters,pairedLift]
  exact FreeGroup.lift_unique (f := Fin.append u v) k h

lemma injective_blocks (m n : ℕ) : Function.Injective (FreeGroup.lift (blockLetters m n)) := by
  let u := fun i : Fin m => FreeGroup.of (Fin.castAdd n i)
  let v := fun i : Fin n => FreeGroup.of (Fin.natAdd m i)
  have h : Fin.append u v = FreeGroup.of := by
    funext i
    cases i using Fin.addCases <;> simp [u,v]
  have hleft : Function.LeftInverse (CoprodI.lift (pairedLift u v))
      (FreeGroup.lift (blockLetters m n)) := by
    intro x
    rw [eval_blocks u v, h, FreeGroup.lift_of_apply]
  exact hleft.injective

lemma independent_pair {m n : ℕ} {u : Fin m → D} {v : Fin n → D}
    (hu : Function.Injective (FreeGroup.lift u)) (hv : Function.Injective (FreeGroup.lift v))
    (s : D →* CoprodI (Copies D))
    (hl : ∀ x, s (FreeGroup.lift u x) = inclusion true (FreeGroup.lift u x))
    (hr : ∀ x, s (FreeGroup.lift v x) = inclusion false (FreeGroup.lift v x)) :
    Function.Injective (FreeGroup.lift (Fin.append u v)) := by
  have he : Function.Injective (CoprodI.lift (pairedLift u v)) := by
    apply independent_copies s
    · intro i
      cases i
      · exact hv
      · exact hu
    · intro i x
      cases i
      · exact hr x
      · exact hl x
  intro x y h
  rw [← eval_blocks, ← eval_blocks] at h
  exact injective_blocks m n (he h)

def routeAt (w : Route I X) : Fin w.length → FreeGroup I := fun i => (w.get i).1

lemma route_lift_mem {w : Route I X} (x : FreeGroup (Fin w.length)) :
    FreeGroup.lift (routeAt w) x ∈ spanOf w := by
  have h : Set.range (routeAt w) ⊆ spanOf w := by
    rintro _ ⟨j,rfl⟩
    exact Subgroup.subset_closure ⟨(w.get j).2,List.get_mem w j⟩
  exact FreeGroup.range_lift_le (f := routeAt w) h ⟨x,rfl⟩

lemma independent_at {w : Route I X} {n : ℕ} (hn : w.length = n) (v : Fin n → FreeGroup I)
    (hv : Function.Injective (FreeGroup.lift v)) (he : ∀ i, v i = routeAt w (Fin.cast hn.symm i)) :
    Independent w := by
  subst n
  have h : v = routeAt w := funext he
  rw [h] at hv
  exact hv

lemma independent_append {u v : Route I X}
    (h : Function.Injective (FreeGroup.lift (Fin.append (routeAt u) (routeAt v)))) :
    Independent (u ++ v) := by
  apply independent_at (show (u ++ v).length = u.length + v.length by simp) _ h
  intro i
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    simp [routeAt,List.getElem_append_left j.isLt]
  | right j =>
    rw [Fin.append_right]
    simp [routeAt,List.getElem_append_right]

lemma join_independent (I X : Type) : FreeJoinLaw I X := by
  intro S T hst u v hu hv su sv
  apply independent_append
  apply independent_pair hu hv (splitCopies S)
  · intro x
    exact split_on (T := S) (fun _ h => iff_of_true h rfl) (su (route_lift_mem x))
  · intro x
    apply split_on _ (sv (route_lift_mem x))
    intro i hi
    have hn : i ∉ S := fun h => Finset.disjoint_left.mp hst h hi
    simp [hn]

end Independence

def OverlapLaw (I X : Type) : Prop :=
  ∀ {u v w : Route I X}, Independent (u ++ v ++ w) →
    spanOf (u ++ v) ⊓ spanOf (v ++ w) = spanOf v

lemma span_append (u v : Route I X) : spanOf (u ++ v) = spanOf u ⊔ spanOf v := by
  unfold spanOf
  rw [← Subgroup.closure_union]
  congr 1
  ext x
  simp [List.mem_append,exists_or]

lemma span_le_at (u : Route I X) (K : Subgroup (FreeGroup I))
    (h : ∀ j, routeAt u j ∈ K) : spanOf u ≤ K := by
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨z,hz⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hz
  change x ∈ K
  simpa only [routeAt,hj] using h j

lemma span_retract (u r : Route I X) :
    let a := FreeGroup.lift (routeAt (u ++ r))
    let k := FreeGroup.lift (fun j : Fin (u ++ r).length =>
      if j.val < u.length then 1 else routeAt (u ++ r) j)
    spanOf r ≤ (a.eqLocus k).map a ∧ ∀ B : Subgroup (FreeGroup I),
      spanOf u ≤ (B.comap k).map a := by
  intro a k
  constructor
  · apply span_le_at
    intro j
    let i : Fin (u ++ r).length := ⟨u.length + j.val,by simp⟩
    have h : routeAt (u ++ r) i = routeAt r j := by
      simp [routeAt,i,List.getElem_append_right]
    refine ⟨FreeGroup.of i,?_,by simp [a,h]⟩
    change a (FreeGroup.of i) = k (FreeGroup.of i)
    simp [a,k,i]
  · intro B
    apply span_le_at
    intro j
    let i : Fin (u ++ r).length := ⟨j.val,by simp; omega⟩
    refine ⟨FreeGroup.of i,?_,?_⟩
    · simp [k,i,j.isLt]
    · simp [a,i,routeAt,List.getElem_append_left j.isLt]

lemma span_overlap (I X : Type) : OverlapLaw I X := by
  intro u v w h
  rw [List.append_assoc] at h
  let a := FreeGroup.lift (routeAt (u ++ (v ++ w)))
  let k := FreeGroup.lift (fun j : Fin (u ++ (v ++ w)).length =>
    if j.val < u.length then 1 else routeAt (u ++ (v ++ w)) j)
  have ha : Function.Injective a := h
  obtain ⟨hfix,hzero⟩ := span_retract u (v ++ w)
  have hv : spanOf v ≤ spanOf (v ++ w) := by rw [span_append]; exact le_sup_left
  have hsmall : spanOf v ≤ ((spanOf v).comap k).map a := by
    intro x hx
    obtain ⟨p,hp,hx'⟩ := hfix (hv hx)
    change a p = k p at hp
    change a p = x at hx'
    exact ⟨p,Subgroup.mem_comap.mpr (by rw [← hp,hx']; exact hx),hx'⟩
  rw [span_append u v]
  refine le_antisymm ?_ (le_inf le_sup_right hv)
  intro x hx
  obtain ⟨p,hp,ep⟩ := hfix hx.2
  obtain ⟨q,hq,eq⟩ := (sup_le (hzero (spanOf v)) hsmall) hx.1
  change a p = k p at hp
  change a p = x at ep
  change a q = x at eq
  have he : q = p := ha (eq.trans ep.symm)
  change k q ∈ spanOf v at hq
  rw [he,← hp,ep] at hq
  exact hq

section Charts

variable {P : Paths I X} {a b c : FreeGroup I} {u v w : Route I X}
  {f g : X → X → X} {R : Route I X → Prop}

lemma lastPt_nil (a : FreeGroup I) : lastPt a ([] : Route I X) = a := by
  simp [lastPt]

lemma lastPt_append (a : FreeGroup I) (u v : Route I X) :
    lastPt a (u ++ v) = lastPt (lastPt a u) v := by
  simp [lastPt,mul_assoc]

lemma Orbit.end_eq (h : Orbit f g u v) (a : FreeGroup I) : lastPt a v = lastPt a u := by
  induction h with
  | start => rfl
  | move l r x y p q _ ih =>
    rw [← ih]
    simp [lastPt,mul_assoc]

def CanConcat (P : Paths I X) : Prop :=
  ∀ a w v, P a w → P (lastPt a w) v → P a (w ++ v)

lemma between.concat (h : between P a b u) (k : between P b c v) (hc : CanConcat P) :
    between P a c (u ++ v) := by
  refine ⟨hc a u v h.1 (by rw [h.2]; exact k.1),?_⟩
  rw [lastPt_append,h.2,k.2]

lemma reaches.trans (h : reaches P a b) (k : reaches P b c) (hc : CanConcat P) :
    reaches P a c := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,h.concat k hc⟩

lemma between.span_le (h : between P a b u) : spanOf u ≤ sectionGroup P a b :=
  fun _ hx => Subgroup.subset_closure ⟨u,h,hx⟩

lemma section_left (hc : CanConcat P) (h : reaches P a b) (c : FreeGroup I) :
    sectionGroup P b c ≤ sectionGroup P a c := by
  obtain ⟨u,hu⟩ := h
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨v,hv,hx⟩
  apply (hu.concat hv hc).span_le
  rw [span_append]
  exact Subgroup.mem_sup_right hx

lemma section_right (hc : CanConcat P) (a : FreeGroup I) (h : reaches P b c) :
    sectionGroup P a b ≤ sectionGroup P a c := by
  obtain ⟨v,hv⟩ := h
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨u,hu,hx⟩
  apply (hu.concat hv hc).span_le
  rw [span_append]
  exact Subgroup.mem_sup_left hx

lemma segments.subpath (a : FreeGroup I) (R : Route I X → Prop) (b : FreeGroup I)
    (l w r : Route I X) (h : segments a R b (l ++ w ++ r)) :
    segments a R (lastPt b l) w := by
  obtain ⟨s,t,rfl,h⟩ := h
  exact ⟨s ++ l,r ++ t,lastPt_append a s l,by simpa [List.append_assoc] using h⟩

lemma Splices.concat (h : Splices a R) : CanConcat (segments a R) := by
  intro b w v hw hv
  obtain ⟨l,r,rfl,hw⟩ := hw
  obtain ⟨s,t,hs,hv⟩ := hv
  have e := h (l ++ w) r s (v ++ t) hw (by simpa [List.append_assoc] using hv)
    ((lastPt_append a l w).trans hs.symm)
  exact ⟨l,t,rfl,by simpa [List.append_assoc] using e⟩

lemma segments.front (h : segments a R b w) : reaches (segments a R) a b := by
  obtain ⟨l,r,rfl,h⟩ := h
  exact ⟨l,⟨[],w ++ r,lastPt_nil a,by simpa [List.append_assoc] using h⟩,rfl⟩

lemma segments.suffix (h : segments a (Orbit f g w) b v) :
    reaches (segments a (Orbit f g w)) (lastPt b v) (lastPt a w) := by
  obtain ⟨l,r,rfl,h⟩ := h
  refine ⟨r,⟨l ++ v,[],lastPt_append a l v,by simpa using h⟩,?_⟩
  rw [← lastPt_append,← lastPt_append]
  simpa [List.append_assoc] using h.end_eq a

lemma linked_via {p : FreeGroup I → Prop} (ha : p a) (hb : p b) (hc : p c)
    (hac : reaches P a c ∨ reaches P c a) (hcb : reaches P c b ∨ reaches P b c) :
    linked P p a b :=
  Relation.ReflTransGen.head ⟨ha,hc,hac⟩ (Relation.ReflTransGen.single ⟨hc,hb,hcb⟩)

lemma incoming_chart (hc : CanConcat (segments a R)) {x y z : FreeGroup I}
    (hx : reaches (segments a R) x z) (hy : reaches (segments a R) y z) :
    let P := segments a R
    linked P (fun b => reaches P b z ∧
      sectionGroup P x z ⊓ sectionGroup P y z ≤ sectionGroup P b z) x y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have h := segments.front hu.1
  exact linked_via ⟨⟨u,hu⟩,inf_le_left⟩ ⟨⟨v,hv⟩,inf_le_right⟩
    ⟨h.trans ⟨u,hu⟩ hc,inf_le_left.trans (section_left hc h z)⟩
    (Or.inr h) (Or.inl (segments.front hv.1))

lemma outgoing_chart (hc : CanConcat (segments a (Orbit f g w))) {x y z : FreeGroup I}
    (hx : reaches (segments a (Orbit f g w)) z x) (hy : reaches (segments a (Orbit f g w)) z y) :
    let P := segments a (Orbit f g w)
    linked P (fun b => reaches P z b ∧
      sectionGroup P z x ⊓ sectionGroup P z y ≤ sectionGroup P z b) x y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have h := segments.suffix hu.1
  have k := segments.suffix hv.1
  rw [hu.2] at h
  rw [hv.2] at k
  exact linked_via ⟨⟨u,hu⟩,inf_le_left⟩ ⟨⟨v,hv⟩,inf_le_right⟩
    ⟨reaches.trans ⟨u,hu⟩ h hc,inf_le_left.trans (section_right hc z h)⟩
    (Or.inl h) (Or.inr k)

lemma coherent_chart (f g : X → X → X) (a : FreeGroup I) (w : Route I X)
    (hs : Splices a (Orbit f g w)) (hg : Generated f g (segments a (Orbit f g w))) :
    Coherent f g (segments a (Orbit f g w)) := by
  exact ⟨segments.subpath _ _,hs.concat,hg,fun _ _ _ => incoming_chart hs.concat,
    fun _ _ _ => outgoing_chart hs.concat⟩

end Charts

section OrbitIndependence

variable {f g : X → X → X} {a b c d : FreeGroup I} {P : Paths I X}
    {u v : Route I X} {n : ℕ}

def crossAt {D : Type} [Group D] (i j : Fin n) (u : Fin n → D) (k : Fin n) : D :=
  if k = i then u j else if k = j then (u j)⁻¹ * u i * u j else u k

lemma crossAt_injective (i j : Fin n) (hne : i ≠ j) (u : Fin n → FreeGroup I)
    (hu : Function.Injective (FreeGroup.lift u)) :
    Function.Injective (FreeGroup.lift (crossAt i j u)) := by
  let a := FreeGroup.lift (crossAt i j FreeGroup.of)
  let b := FreeGroup.lift fun k : Fin n =>
    if k = i then FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹
    else if k = j then FreeGroup.of i else FreeGroup.of k
  have hba (k : Fin n) : (b.comp a) (FreeGroup.of k) = FreeGroup.of k := by
    by_cases h : k = i
    · subst k
      simp [a,b,crossAt,hne.symm]
    by_cases e : k = j
    · subst k
      simp [a,b,crossAt,h,mul_assoc]
    simp [a,b,crossAt,h,e]
  have hleft : Function.LeftInverse b a := by
    intro x
    exact (FreeGroup.lift_unique (f := FreeGroup.of) (b.comp a) hba).trans
      (FreeGroup.lift_of_apply x)
  let t := (FreeGroup.lift u).comp a
  have ht (k : Fin n) : t (FreeGroup.of k) = crossAt i j u k := by
    simp only [t,MonoidHom.comp_apply,a,FreeGroup.lift_apply_of,crossAt]
    split
    · simp
    · split <;> simp
  intro x y e
  have hxy : t x = t y := by
    rw [FreeGroup.lift_unique (f := crossAt i j u) t ht,
      FreeGroup.lift_unique (f := crossAt i j u) t ht]
    exact e
  exact hleft.injective (hu hxy)

lemma Independent.move (l r : Route I X) (x y : X)
    (h : Independent (l ++ (a,x) :: (b,y) :: r)) (p q : X) :
    Independent (l ++ (b,p) :: (b⁻¹ * a * b,q) :: r) := by
  let w := l ++ (a,x) :: (b,y) :: r
  let i : Fin w.length := ⟨l.length,by simp [w]⟩
  let j : Fin w.length := ⟨l.length+1,by simp [w]⟩
  have ne : i ≠ j := by simp [i,j]
  apply independent_at (show (l ++ (b,p) :: (b⁻¹ * a * b,q) :: r).length = w.length by simp [w])
    _ (crossAt_injective i j ne (routeAt w) h)
  intro k
  by_cases hi : k = i
  · subst k
    simp [crossAt,routeAt,w,i,j,List.getElem_append_right]
  by_cases hj : k = j
  · subst k
    simp [crossAt,routeAt,w,i,j,List.getElem_append_right]
  simp only [crossAt,if_neg hi,if_neg hj]
  by_cases hl : k.val < l.length
  · simp [routeAt,w,List.getElem_append_left hl]
  have he : ∃ m, k.val - l.length = m + 2 := by
    have hi' : k.val ≠ l.length := fun e => hi (Fin.ext e)
    have hj' : k.val ≠ l.length + 1 := fun e => hj (Fin.ext e)
    exact ⟨k.val - l.length - 2,by omega⟩
  obtain ⟨m,hm⟩ := he
  simp [routeAt,w,List.getElem_append_right (Nat.le_of_not_lt hl),hm]

lemma Orbit.independent (h : Orbit f g u v) (hu : Independent u) : Independent v := by
  induction h with
  | start => exact hu
  | move l r a b x y _ ih => exact Independent.move l r x y ih _ _

end OrbitIndependence

section Minimality

open Pos

def Stable (f g : X → X → X) (w : Route I X) : Prop :=
  ∀ (a : FreeGroup I) (u v : Word) (l r s t : Route I X),
    UsesOnly (valid w.length) u → UsesOnly (valid w.length) v →
    play f g u w = l ++ r → play f g v w = s ++ t → lastPt a l = lastPt a s →
    l.length = s.length ∧ Signed (internal w.length l.length) ((val u)⁻¹ * val v)

structure Base (f g : X → X → X) (w : Route I X) (a b c : FreeGroup I)
    (x y z : Route I X) : Prop where
  path : Orbit f g w (x ++ y ++ z)
  first : lastPt a x = b
  second : lastPt b y = c
  all : ∀ l m r, Orbit f g w (l ++ m ++ r) → lastPt a l = b → lastPt b m = c →
    Orbit f g x l ∧ Orbit f g y m ∧ Orbit f g z r

section StripBlocks

variable {f g : X → X → X} {a b c : FreeGroup I} {l m r x y z w : Route I X}
    {u v p q : Word}

def twoCuts (n i j k : ℕ) := internal n i k ∧ internal n j k

lemma SignedPair {b : Braid} {s t : ℕ → Prop} (h : Signed s b) (k : Signed t b) :
    Signed (fun i => s i ∧ t i) b := by
  obtain ⟨d,e,hd,he,hb,hmin⟩ := h.denominator
  obtain ⟨u,v,hu,hv,k⟩ := k
  obtain ⟨z,hz,hz'⟩ := hmin v u k
  have hd' := (uses_append.mp ((hz.uses t).mp hv)).1
  have he' := (uses_append.mp ((hz'.uses t).mp hu)).1
  exact ⟨e,d,fun i hi => ⟨he i hi,he' i hi⟩,fun i hi => ⟨hd i hi,hd' i hi⟩,hb⟩

lemma signed_positive {s : ℕ → Prop} (h : Signed s (val u)) : UsesOnly s u := by
  obtain ⟨v,w,hv,_,e⟩ := h
  rw [← val_append,val_eq] at e
  exact (uses_append.mp ((e.uses s).mpr hv)).1

lemma play_factor (h : IsYangBaxter f g) (w : Route I X)
    (hu : UsesOnly (valid w.length) u) (e : Eqv u (p ++ q)) :
    play f g u w = play f g q (play f g p w) := by
  rw [play_eq h e w hu]
  exact run_append _ _ _ _ _

lemma three_run (l m r : Route I X) (u : Word)
    (hu : UsesOnly (twoCuts (l ++ m ++ r).length l.length (l ++ m).length) u) :
    ∃ s t v, Orbit f g l s ∧ Orbit f g m t ∧ Orbit f g r v ∧
      play f g u (l ++ m ++ r) = s ++ t ++ v := by
  induction u generalizing l m r with
  | nil => exact ⟨l,m,r,.start,.start,.start,rfl⟩
  | cons i u ih =>
    rw [uses_cons] at hu
    have hi := hu.1
    simp only [twoCuts,internal,valid,List.length_append] at hi
    simp only [List.length_append] at hu
    by_cases e : i+1 < l.length
    · let s := swapAt (liftedF f) (liftedG g) i l
      have hs : s.length = l.length := swap_length _ _ _ _
      obtain ⟨x,y,z,hx,hy,hz,h⟩ := ih s m r (by simp only [List.length_append,hs]; exact hu.2)
      refine ⟨x,y,z,(swap_orbit f g l i e).trans hx,hy,hz,?_⟩
      unfold play
      rw [run,List.append_assoc,swap_left _ _ _ _ _ e,← List.append_assoc]
      exact h
    by_cases k : i+1 < l.length + m.length
    · obtain ⟨j,rfl⟩ : ∃ j, i = l.length + j := ⟨i-l.length,by omega⟩
      have hj : valid m.length j := by unfold valid; omega
      let t := swapAt (liftedF f) (liftedG g) j m
      have ht : t.length = m.length := swap_length _ _ _ _
      obtain ⟨x,y,z,hx,hy,hz,h⟩ := ih l t r (by simp only [List.length_append,ht]; exact hu.2)
      refine ⟨x,y,z,hx,(swap_orbit f g m j hj).trans hy,hz,?_⟩
      unfold play
      rw [run,List.append_assoc,swap_offset,swap_left _ _ _ _ _ hj,← List.append_assoc]
      exact h
    · obtain ⟨j,rfl⟩ : ∃ j, i = (l ++ m).length + j :=
        ⟨i-(l.length+m.length),by rw [List.length_append]; omega⟩
      have hj : valid r.length j := by
        simp only [List.length_append] at hi k
        unfold valid
        omega
      let t := swapAt (liftedF f) (liftedG g) j r
      have ht : t.length = r.length := swap_length _ _ _ _
      obtain ⟨x,y,z,hx,hy,hz,h⟩ := ih l m t (by simp only [List.length_append,ht]; exact hu.2)
      refine ⟨x,y,z,hx,hy,(swap_orbit f g r j hj).trans hz,?_⟩
      unfold play
      rw [run,swap_offset]
      exact h

lemma decompose_three (w : Route I X) (i j k : ℕ) (h : w.length = i + j + k) :
    ∃ x y z : Route I X, w = x ++ y ++ z ∧ x.length = i ∧ y.length = j := by
  refine ⟨w.take i,(w.drop i).take j,(w.drop i).drop j,?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take_of_le (by omega)]
  · rw [List.length_take_of_le (by rw [List.length_drop]; omega)]

lemma triple_inj {l' m' r' : Route I X} (h : l ++ m ++ r = l' ++ m' ++ r')
    (hl : l.length = l'.length) (hm : (l ++ m).length = (l' ++ m').length) :
    l = l' ∧ m = m' ∧ r = r' := by
  obtain ⟨e,t⟩ := List.append_inj h hm
  obtain ⟨p,q⟩ := List.append_inj e hl
  exact ⟨p,q,t⟩

lemma factor_three (h : IsYangBaxter f g) (hu : UsesOnly (valid w.length) u)
    (e : play f g u w = l ++ m ++ r) (k : Eqv u (p ++ q))
    (hq : UsesOnly (twoCuts w.length l.length (l ++ m).length) q) :
    ∃ x y z, play f g p w = x ++ y ++ z ∧ Orbit f g x l ∧ Orbit f g y m ∧ Orbit f g z r := by
  have hlen : (play f g p w).length = l.length + m.length + r.length := by
    rw [show (play f g p w).length = w.length from run_length _ _ _ _,
      (orbit_iff.mpr ⟨u,hu,e⟩).length_eq,List.length_append,List.length_append]
  obtain ⟨x,y,z,he,hx,hy⟩ := decompose_three _ _ _ _ hlen
  have hw : w.length = (x ++ y ++ z).length := by
    rw [← he]; exact (run_length _ _ _ _).symm
  have hq' : UsesOnly (twoCuts (x ++ y ++ z).length x.length (x ++ y).length) q := by
    rw [← hw,List.length_append,hx,hy,← List.length_append]
    exact hq
  obtain ⟨l',m',r',h₁,h₂,h₃,t⟩ := three_run (f := f) (g := g) x y z q hq'
  rw [play_factor h w hu k,he,t] at e
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj e (h₁.length_eq.symm.trans hx)
    (by simp only [List.length_append,← h₁.length_eq,← h₂.length_eq,hx,hy])
  exact ⟨x,y,z,he,h₁,h₂,h₃⟩

lemma triple_replay (h : IsYangBaxter f g) (hu : UsesOnly (valid w.length) u)
    (e : play f g u w = l ++ m ++ r) (k : Eqv u (p ++ q))
    (hp : play f g p w = x ++ y ++ z)
    (hx : x.length = l.length) (hy : (x ++ y).length = (l ++ m).length)
    (hq : UsesOnly (twoCuts w.length l.length (l ++ m).length) q) :
    Orbit f g x l ∧ Orbit f g y m ∧ Orbit f g z r := by
  obtain ⟨x',y',z',e',h₁,h₂,h₃⟩ := factor_three h hu e k hq
  have hxy : (x ++ y).length = (x' ++ y').length := by
    rw [hy,List.length_append,List.length_append,h₁.length_eq,h₂.length_eq]
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj (hp.symm.trans e') (hx.trans h₁.length_eq.symm) hxy
  exact ⟨h₁,h₂,h₃⟩

lemma same_blocks (hs : Stable f g w) (hu : UsesOnly (valid w.length) u)
    (hv : UsesOnly (valid w.length) v)
    (eu : play f g u w = l ++ m ++ r) (ev : play f g v w = x ++ y ++ z)
    (e₁ : lastPt a l = lastPt a x) (e₂ : lastPt a (l ++ m) = lastPt a (x ++ y)) :
    l.length = x.length ∧ (l ++ m).length = (x ++ y).length ∧
      Signed (twoCuts w.length l.length (l ++ m).length) ((val u)⁻¹ * val v) := by
  have h₁ := hs a u v l (m ++ r) x (y ++ z) hu hv
    (by rw [eu,List.append_assoc]) (by rw [ev,List.append_assoc]) e₁
  have h₂ := hs a u v (l ++ m) r (x ++ y) z hu hv eu ev e₂
  exact ⟨h₁.1,h₂.1,SignedPair h₁.2 h₂.2⟩

lemma minimum (h : IsYangBaxter f g) (hs : Stable f g w)
    (hu : UsesOnly (valid w.length) u) (e : play f g u w = l ++ m ++ r)
    (hb : lastPt a l = b) (hc : lastPt b m = c) :
    ∃ x y z p q, Base f g w a b c x y z ∧ Eqv u (p ++ q) ∧ play f g p w = x ++ y ++ z := by
  let pred := twoCuts w.length l.length (l ++ m).length
  obtain ⟨p,hp⟩ := strip pred u
  obtain ⟨q,hq,eq⟩ := (hp u).mp (by rw [inv_mul_cancel]; exact Signed.one _)
  obtain ⟨x,y,z,ep,hx,hy,hz⟩ := factor_three h hu e eq hq
  have hv := (uses_append.mp ((eq.uses _).mp hu)).1
  have h₁ := (hx.end_eq a).symm.trans hb
  have h₂ := (hy.end_eq b).symm.trans hc
  refine ⟨x,y,z,p,q,⟨orbit_iff.mpr ⟨p,hv,ep⟩,h₁,h₂,?_⟩,eq,ep⟩
  intro s t d hd hs' ht
  obtain ⟨v,hv',ev⟩ := orbit_iff.mp hd
  obtain ⟨hl,hlm,he⟩ := same_blocks hs hu hv' e ev (hb.trans hs'.symm)
    (by rw [lastPt_append,lastPt_append,hb,hs',hc,ht])
  obtain ⟨q',hq',eq'⟩ := (hp v).mp he
  have hxy : (x ++ y).length = (s ++ t).length := by
    rw [← hlm,List.length_append,List.length_append,hx.length_eq,hy.length_eq]
  refine triple_replay h hv' ev eq' ep (hx.length_eq.trans hl) hxy ?_
  rw [← hl,← hlm]
  exact hq'

lemma Independent.middle (h : Independent (l ++ m ++ r)) : Independent m := by
  let w := l ++ m ++ r
  let j : Fin m.length → Fin w.length := fun i =>
    ⟨l.length + i.val,by simp [w]; omega⟩
  have hj : Function.Injective j := by
    intro a b e
    have h₀ := congrArg Fin.val e
    simp only [j] at h₀
    exact Fin.ext (by omega)
  let k := (FreeGroup.lift (routeAt w)).comp (FreeGroup.map j)
  have hk (i : Fin m.length) : k (FreeGroup.of i) = routeAt m i := by
    simp [k,j,w,routeAt,List.getElem_append_right]
  have hw : Function.Injective (FreeGroup.lift (routeAt w)) := h
  have hi : Function.Injective k := by
    intro a b e
    exact FreeGroup.map_injective hj (hw e)
  change Function.Injective (FreeGroup.lift (routeAt m))
  intro a b e
  apply hi
  rw [FreeGroup.lift_unique (f := routeAt m) k hk,FreeGroup.lift_unique (f := routeAt m) k hk,e]

lemma Orbit.insert (h : Orbit f g w (l ++ m ++ r))
    (hb : lastPt a l = b) (hc : lastPt b m = c) (hy : Orbit f g m y) :
    between (segments a (Orbit f g w)) b c y :=
  ⟨⟨l,r,hb,h.trans (hy.context l r)⟩,(hy.end_eq b).trans hc⟩

lemma Base.interval (s : Base f g w a b c x y z) :
    between (segments a (Orbit f g w)) b c = Orbit f g y := by
  funext t
  apply propext
  constructor
  · rintro ⟨⟨l,r,hl,h⟩,ht⟩
    exact (s.all l t r h hl ht).2.1
  · exact fun ht => s.path.insert s.first s.second ht

lemma stable_splice (h : IsYangBaxter f g)
    (a : FreeGroup I) (w : Route I X) (hs : Stable f g w) : Splices a (Orbit f g w) := by
  intro l r l' r' hw hw' e
  have t : Orbit f g w (l ++ [] ++ r) := by simpa using hw
  obtain ⟨u,hu,eu⟩ := orbit_iff.mp t
  obtain ⟨x,y,z,_,_,s,_,_⟩ :=
    minimum h hs hu eu (a := a) rfl (lastPt_nil (lastPt a l))
  obtain ⟨hl,hm,_⟩ := s.all l [] r t rfl (lastPt_nil _)
  have hr := (s.all l' [] r' (by simpa using hw') e.symm
    (by rw [lastPt_nil,e])).2.2
  simpa only [List.append_nil] using s.path.trans ((hl.append hm).append hr)

lemma stable_segment (h : IsYangBaxter f g)
    (a : FreeGroup I) (w : Route I X) (hw : Independent w) (hs : Stable f g w) :
    Generated f g (segments a (Orbit f g w)) := by
  rintro b c ⟨m,⟨l,r,hl,hm⟩,hc⟩
  obtain ⟨u,hu,eu⟩ := orbit_iff.mp hm
  obtain ⟨x,y,z,_,_,s,_,_⟩ := minimum h hs hu eu hl hc
  exact ⟨y,(s.path.independent hw).middle,s.interval⟩

lemma initial_interval (h : IsYangBaxter f g)
    (a : FreeGroup I) (l m r : Route I X) (hs : Stable f g (l ++ m ++ r)) :
    let b := lastPt a l
    between (segments a (Orbit f g (l ++ m ++ r))) b (lastPt b m) = Orbit f g m := by
  have e : play f g [] (l ++ m ++ r) = l ++ m ++ r := rfl
  obtain ⟨x,y,z,p,q,s,t,ep⟩ := minimum h hs (UsesOnly.nil _) e (a := a) rfl rfl
  have hlen := t.length_eq
  rw [List.length_append,List.length_nil] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hp] at ep
  change l ++ m ++ r = x ++ y ++ z at ep
  obtain ⟨hx,hy,hz⟩ := s.all l m r .start rfl rfl
  have he := (triple_inj ep hx.length_eq.symm
    (by simp only [List.length_append,hx.length_eq,hy.length_eq])).2.1
  subst y
  exact s.interval

lemma stable_split (h : IsYangBaxter f g)
    (a : FreeGroup I) (l r : Route I X) (hs : Stable f g (l ++ r)) :
    let P := segments a (Orbit f g (l ++ r))
    let o := lastPt a l
    between P a o = Orbit f g l ∧ between P o (lastPt o r) = Orbit f g r := by
  constructor
  · simpa only [lastPt_nil,List.nil_append] using initial_interval h a [] l r hs
  · simpa only [List.append_nil] using initial_interval h a l r [] (by simpa using hs)

lemma original_cut (hs : Stable f g (l ++ r)) (hu : UsesOnly (valid (l ++ r).length) u)
    (e : play f g u (l ++ r) = x ++ y) (hz : lastPt a x = lastPt a l) :
    l.length = x.length ∧ UsesOnly (internal (l ++ r).length l.length) u := by
  obtain ⟨h₁,h₂⟩ := hs a [] u l r x y (UsesOnly.nil _) hu rfl e hz.symm
  rw [val_nil,inv_one,one_mul] at h₂
  exact ⟨h₁,signed_positive h₂⟩

lemma Base.includes_cut {s t : Route I X}
    (base : Base f g w a b c x y z) (h : Orbit f g w (l ++ (s ++ t) ++ r))
    (hl : lastPt a l = b) (hs : lastPt b s = lastPt a m) (ht : lastPt (lastPt a m) t = c)
    (he : ∃ i j, Orbit f g m i ∧ x ++ y ++ z = i ++ j)
    (hlen : m.length = (l ++ s).length) :
    ∃ i j, y = i ++ j ∧ between (segments a (Orbit f g w)) b (lastPt a m) i ∧
      between (segments a (Orbit f g w)) (lastPt a m) c j := by
  obtain ⟨hx,hy,_⟩ := base.all l (s ++ t) r h hl (by rw [lastPt_append,hs,ht])
  obtain ⟨k,d,hk,e⟩ := he
  have hn := hy.length_eq
  rw [List.length_append] at hn
  let i := y.take s.length
  let j := y.drop s.length
  have hij : y = i ++ j := (List.take_append_drop _ _).symm
  have hi : i.length = s.length := List.length_take_of_le (by omega)
  have e' : (x ++ i) ++ (j ++ z) = k ++ d := by
    rw [hij] at e
    simpa only [List.append_assoc] using e
  have et : (x ++ i).length = k.length := by
    rw [← hk.length_eq,hlen,List.length_append,List.length_append,hx.length_eq,hi]
  have hcut : lastPt b i = lastPt a m := by
    rw [← base.first,← lastPt_append,(List.append_inj e' et).1,hk.end_eq]
  have hlast := base.second
  rw [hij,lastPt_append,hcut] at hlast
  have hw := base.path
  rw [hij] at hw
  refine ⟨i,j,hij,⟨⟨x,j ++ z,base.first,?_⟩,hcut⟩,⟨⟨x ++ i,z,?_,?_⟩,hlast⟩⟩
  · simpa only [List.append_assoc] using hw
  · rw [lastPt_append,base.first,hcut]
  · simpa only [List.append_assoc] using hw

lemma stable_restrict (h : IsYangBaxter f g)
    (a : FreeGroup I) (l r : Route I X) (hs : Stable f g (l ++ r)) :
    let P := segments a (Orbit f g (l ++ r))
    let o := lastPt a l
    ∀ b c s t, between P b o = Orbit f g s → between P o c = Orbit f g t →
      between P b c = Orbit f g (s ++ t) := by
  intro P o b c s t h₁ h₂
  have h₃ : between P b o s := by rw [h₁]; exact .start
  have h₄ : between P o c t := by rw [h₂]; exact .start
  obtain ⟨⟨p,q,hp,hs'⟩,he⟩ := h₃
  obtain ⟨⟨u,v,hu,ht'⟩,hk⟩ := h₄
  have h₅ : lastPt a (p ++ s) = o := by rw [lastPt_append,hp,he]
  have h₆ := stable_splice h a _ hs (p ++ s) q u (t ++ v) hs'
    (by simpa only [List.append_assoc] using ht') (h₅.trans hu.symm)
  have full : Orbit f g (l ++ r) (p ++ (s ++ t) ++ v) := by
    simpa only [List.append_assoc] using h₆
  obtain ⟨w,hw,ew⟩ := orbit_iff.mp full
  have hend : lastPt b (s ++ t) = c := by rw [lastPt_append,he,hk]
  obtain ⟨x,y,z,d,e,base,hd,ed⟩ := minimum h hs hw ew hp hend
  have ew' : play f g w (l ++ r) = (p ++ s) ++ (t ++ v) := by
    simpa only [List.append_assoc] using ew
  obtain ⟨hlen,hint⟩ := original_cut hs hw ew' h₅
  have hd' := (uses_append.mp ((hd.uses _).mp hint)).1
  obtain ⟨i,j,hi,_,hij⟩ := (play_internal (f := f) (g := g) (l := l) (r := r)
    (w := play f g d (l ++ r))).mp ⟨d,hd',rfl⟩
  obtain ⟨s',t',ey,hs₁,ht₂⟩ := base.includes_cut full hp he hk
    ⟨i,j,hi,ed.symm.trans hij⟩ hlen
  change between P b o s' at hs₁
  change between P o c t' at ht₂
  rw [h₁] at hs₁
  rw [h₂] at ht₂
  funext k
  apply propext
  constructor
  · intro t₀
    change between (segments a (Orbit f g (l ++ r))) b c k at t₀
    rw [base.interval,ey] at t₀
    exact (hs₁.append ht₂).trans t₀
  · exact full.insert hp hend

end StripBlocks

section Support

variable {P Q : Paths I X} {S T : Finset I} {o a b : FreeGroup I}
  {f g : X → X → X} {u v w : Route I X} {K : Subgroup (FreeGroup I)}

lemma span_cons_iff {x : FreeGroup I} {y : X} :
    spanOf ((x,y)::w) ≤ K ↔ x ∈ K ∧ spanOf w ≤ K := by
  unfold spanOf
  rw [Subgroup.closure_le,Subgroup.closure_le]
  constructor
  · intro h
    exact ⟨h ⟨y,List.mem_cons_self⟩,fun _ ⟨z,hz⟩ => h ⟨z,List.mem_cons_of_mem _ hz⟩⟩
  · rintro ⟨hx,hw⟩ t ⟨z,hz⟩
    rcases List.mem_cons.mp hz with e|e
    · have he : t = x := congrArg Prod.fst e
      rw [he]
      exact hx
    · exact hw ⟨z,e⟩

lemma Orbit.span_eq (h : Orbit f g u v) : spanOf v = spanOf u := by
  induction h with
  | start => rfl
  | move l r x y p q _ ih =>
    rw [← ih,span_append,span_append]
    congr 1
    suffices ∀ H : Subgroup (FreeGroup I),
        spanOf ((y,f p q)::(y⁻¹ * x * y,g p q)::r) ≤ H ↔
          spanOf ((x,p)::(y,q)::r) ≤ H by
      exact le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
    intro H
    simp only [span_cons_iff]
    constructor
    · rintro ⟨hy,hx,hr⟩
      have hxy := H.mul_mem (H.mul_mem hy hx) (H.inv_mem hy)
      exact ⟨by simpa [mul_assoc] using hxy,hy,hr⟩
    · rintro ⟨hx,hy,hr⟩
      exact ⟨hy,H.mul_mem (H.mul_mem (H.inv_mem hy) hx) hy,hr⟩

lemma between.span_eq (h : between P a b u) (hp : Coherent f g P) :
    sectionGroup P a b = spanOf u := by
  obtain ⟨w,_,e⟩ := hp.generated a b ⟨_,h⟩
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) h.span_le
  rintro x ⟨v,hv,hx⟩
  rw [e] at hv h
  change x ∈ spanOf u
  rw [h.span_eq,← hv.span_eq]
  exact hx

end Support

abbrev Label (n : ℕ) := FreeGroup (Fin n)

def hzF {D : Type} (_ y : D) := y

def hzG {D : Type} [Group D] (x y : D) := y⁻¹ * x * y

def row (n : ℕ) (u : Word) : List (Label n) :=
  run hzF hzG u (List.ofFn (FreeGroup.of : Fin n → Label n))

def cut (n : ℕ) (u : Word) (k : ℕ) := ((row n u).take k).prod

def blockSpan (n : ℕ) (u : Word) (k m : ℕ) : Subgroup (Label n) :=
  Subgroup.closure {x | x ∈ ((row n u).drop k).take m}

def FixCuts : Prop :=
  ∀ {n k : ℕ} {u v : Word}, UsesOnly (valid n) u → UsesOnly (valid n) v → k ≤ n →
    cut n u k = cut n v k → Signed (internal n k) ((val u)⁻¹ * val v)

def InsertCuts : Prop :=
  ∀ {n k m j : ℕ} {u v : Word}, UsesOnly (valid n) u → UsesOnly (valid n) v →
    k + m ≤ n → j ≤ n → (cut n u k)⁻¹ * cut n v j ∈ blockSpan n u k m →
    ∃ d, UsesOnly (valid n) d ∧ cut n d k = cut n u k ∧
      cut n d (k+m) = cut n u (k+m) ∧ ∃ i, k ≤ i ∧ i ≤ k+m ∧ cut n d i = cut n v j

section Rank

variable {n i j k : ℕ} {a : FreeGroup I} {w l r : Route I X} {u v : Word}

def degree (n : ℕ) : Label n →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)

def unitEntries (w : List (Label n)) : Prop :=
  ∀ x ∈ w, degree n x = Multiplicative.ofAdd (1 : ℤ)

lemma unit_cons {x : Label n} {t : List (Label n)} :
    unitEntries (x :: t) ↔ degree n x = Multiplicative.ofAdd (1 : ℤ) ∧ unitEntries t := by
  simp [unitEntries]

lemma unitEntries.swap {t : List (Label n)} (h : unitEntries t) (i : ℕ) :
    unitEntries (swapAt hzF hzG i t) := by
  induction i generalizing t with
  | zero =>
    match t with
    | [] | [_] => exact h
    | x :: y :: t =>
      rw [unit_cons,unit_cons] at h
      rw [swapAt,unit_cons,unit_cons]
      exact ⟨h.2.1,by simp [hzG,h.1,h.2.1],h.2.2⟩
  | succ i ih =>
    cases t with
    | nil => exact h
    | cons x t =>
      rw [unit_cons] at h
      exact unit_cons.mpr ⟨h.1,ih h.2⟩

lemma unitEntries.act {t : List (Label n)} (h : unitEntries t) (u : Word) :
    unitEntries (run hzF hzG u t) := by
  induction u generalizing t with
  | nil => exact h
  | cons i u ih => exact ih (h.swap i)

lemma row_length (n : ℕ) (u : Word) : (row n u).length = n := by
  rw [row,run_length,List.length_ofFn]

lemma row_unit (n : ℕ) (u : Word) : unitEntries (row n u) := by
  apply unitEntries.act
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  simp [degree]

lemma unitEntries.prefix_degree {t : List (Label n)} (h : unitEntries t)
    (hk : k ≤ t.length) : (degree n (t.take k).prod).toAdd = (k : ℤ) := by
  induction t generalizing k with
  | nil =>
    have e : k = 0 := by simpa using hk
    simp [e]
  | cons x t ih =>
    rw [unit_cons] at h
    cases k with
    | zero => simp
    | succ k =>
      rw [List.length_cons] at hk
      simp [h.1,ih h.2 (k := k) (by omega),add_comm]

lemma cut_rank (hk : k ≤ n) (hj : j ≤ n) (e : cut n u k = cut n v j) : k = j := by
  have h₁ := (row_unit n u).prefix_degree (k := k) (by rw [row_length]; exact hk)
  have h₂ := (row_unit n v).prefix_degree (k := j) (by rw [row_length]; exact hj)
  unfold cut at e
  rw [e,h₂] at h₁
  omega

end Rank

section Projection

variable {A B : Type} {f g : X → X → X}
    {w l r m : Route I X} {a b c : FreeGroup I} {u v : Word}

lemma swap_natural (f g : A → A → A) (s t : B → B → B) (k : A → B)
    (hs : ∀ x y, k (f x y) = s (k x) (k y)) (ht : ∀ x y, k (g x y) = t (k x) (k y))
    (i : ℕ) (w : List A) : (swapAt f g i w).map k = swapAt s t i (w.map k) := by
  induction i generalizing w with
  | zero =>
    match w with
    | [] | [_] => rfl
    | x :: y :: w => simp [swapAt,hs,ht]
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons x w => simp [swapAt,ih]

lemma run_natural (f g : A → A → A) (s t : B → B → B) (k : A → B)
    (hs : ∀ x y, k (f x y) = s (k x) (k y)) (ht : ∀ x y, k (g x y) = t (k x) (k y))
    (u : Word) (w : List A) : (run f g u w).map k = run s t u (w.map k) := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih =>
    rw [run,ih,swap_natural f g s t k hs ht,run]

def coords (w : Route I X) : Label w.length →* FreeGroup I := FreeGroup.lift (routeAt w)

lemma coords_letters (w : Route I X) :
    (List.ofFn (FreeGroup.of : Fin w.length → Label w.length)).map (coords w) = w.map Prod.fst := by
  rw [List.map_ofFn]
  have e : coords w ∘ FreeGroup.of = Prod.fst ∘ w.get := by
    funext i
    simp [coords,routeAt]
  rw [e,← List.map_ofFn,List.ofFn_get]

lemma project_play (f g : X → X → X) (w : Route I X) (u : Word) :
    (play f g u w).map Prod.fst = (row w.length u).map (coords w) := by
  unfold play row
  rw [run_natural _ _ hzF hzG Prod.fst (by intros; rfl) (by intros; rfl),
    run_natural _ _ hzF hzG (coords w) (by intros; rfl) (by intros; simp [hzG]),coords_letters]

lemma coords_cut (e : play f g u w = l ++ r) :
    coords w (cut w.length u l.length) = (l.map Prod.fst).prod := by
  unfold cut
  rw [map_list_prod,List.map_take,← project_play f g w u,e,List.map_append]
  rw [show l.length = (l.map Prod.fst).length by simp]
  simp

lemma coords_point (a : FreeGroup I) (e : play f g u w = l ++ r) :
    a * coords w (cut w.length u l.length) = lastPt a l := by
  rw [coords_cut e]
  rfl

lemma play_length (f g : X → X → X) (u : Word) (w : Route I X) :
    (play f g u w).length = w.length := run_length _ _ _ _

lemma play_prefix_le (e : play f g u w = l ++ r) : l.length ≤ w.length := by
  have h := play_length f g u w
  rw [e,List.length_append] at h
  omega

lemma from_fixed (fix : FixCuts) (f g : X → X → X) (w : Route I X)
    (hw : Independent w) : Stable f g w := by
  intro a u v l r s t hu hv e e' h
  have hi : Function.Injective (coords w) := hw
  have he : cut w.length u l.length = cut w.length v s.length := by
    apply hi
    apply mul_left_cancel (a := a)
    rw [coords_point a e,coords_point a e',h]
  have hl := cut_rank (play_prefix_le e) (play_prefix_le e') he
  rw [← hl] at he
  exact ⟨hl,fix hu hv (play_prefix_le e) he⟩

end Projection

section Membership

variable {f g : X → X → X} {w l r m x z : Route I X} {a b c : FreeGroup I}
    {u v : Word} {i j : ℕ}

lemma coords_block (e : play f g u w = l ++ m ++ r) :
    spanOf m ≤ (blockSpan w.length u l.length m.length).map (coords w) := by
  have he : (((row w.length u).drop l.length).take m.length).map (coords w) = m.map Prod.fst := by
    rw [List.map_take,List.map_drop,← project_play f g w u,e,List.append_assoc,
      List.map_append,List.map_append]
    rw [show l.length = (l.map Prod.fst).length by simp,
      show m.length = (m.map Prod.fst).length by simp]
    simp
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨y,h⟩
  have hx : x ∈ m.map Prod.fst := List.mem_map.mpr ⟨(x,y),h,rfl⟩
  rw [← he] at hx
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hx
  exact ⟨t,Subgroup.subset_closure ht,et⟩

lemma cut_mem (hw : Independent w) (e : play f g u w = l ++ m ++ r)
    (e' : play f g v w = x ++ z) (hb : lastPt a l = b)
    (h : b⁻¹ * lastPt a x ∈ spanOf m) :
    (cut w.length u l.length)⁻¹ * cut w.length v x.length ∈
      blockSpan w.length u l.length m.length := by
  have hi : Function.Injective (coords w) := hw
  obtain ⟨t,ht,he⟩ := coords_block e h
  have el : play f g u w = l ++ (m ++ r) := by rw [e,List.append_assoc]
  have h₁ := (coords_point a el).trans hb
  have h₂ := coords_point a e'
  have k : t = (cut w.length u l.length)⁻¹ * cut w.length v x.length := by
    apply hi
    change coords w t = b⁻¹ * lastPt a x at he
    rw [he,← h₁,← h₂,map_mul,map_inv]
    simp [mul_assoc]
  rw [← k]
  exact ht

lemma coords_take (f g : X → X → X) (a : FreeGroup I) (w : Route I X) (u : Word) (i : ℕ) :
    a * coords w (cut w.length u i) = lastPt a ((play f g u w).take i) := by
  unfold cut lastPt
  rw [map_list_prod,List.map_take,← project_play f g w u,List.map_take]

lemma take_reaches (a : FreeGroup I) {R : Route I X → Prop} (h : R w) (e : i ≤ j) :
    reaches (segments a R) (lastPt a (w.take i)) (lastPt a (w.take j)) := by
  have he : (w.take j).take i = w.take i := by
    rw [List.take_take]
    congr 1
    omega
  refine ⟨(w.take j).drop i,⟨(w.take j).take i,w.drop j,by rw [he],?_⟩,?_⟩
  · rw [List.take_append_drop,List.take_append_drop]
    exact h
  · rw [← lastPt_append,← he,List.take_append_drop]

lemma cut_reaches (f g : X → X → X) (a : FreeGroup I) (w : Route I X)
    (hu : UsesOnly (valid w.length) u) (e : i ≤ j) :
    reaches (segments a (Orbit f g w)) (a * coords w (cut w.length u i))
      (a * coords w (cut w.length u j)) := by
  rw [coords_take f g,coords_take f g]
  exact take_reaches a (orbit_iff.mpr ⟨u,hu,rfl⟩) e

lemma from_insert (insert : InsertCuts) (fix : FixCuts) (f g : X → X → X)
    (h : IsYangBaxter f g) (a : FreeGroup I) (w : Route I X) (hw : Independent w) :
    let P := segments a (Orbit f g w)
    ∀ b c z, reaches P b c → P z [] → b⁻¹ * z ∈ sectionGroup P b c →
      reaches P b z ∧ reaches P z c := by
  intro P b c z hbc hz hm
  have hs := from_fixed fix f g w hw
  have hp := coherent_chart f g a w (stable_splice h a w hs) (stable_segment h a w hw hs)
  obtain ⟨m,h₀⟩ := hbc
  rw [h₀.span_eq hp] at hm
  obtain ⟨⟨l,r,hl,hm'⟩,hc⟩ := h₀
  obtain ⟨x,y,hx,hz⟩ := hz
  rw [List.append_nil] at hz
  obtain ⟨u,hu,eu⟩ := orbit_iff.mp hm'
  obtain ⟨v,hv,ev⟩ := orbit_iff.mp hz
  have hcut := cut_mem hw eu ev hl (by rw [hx]; exact hm)
  have he := play_prefix_le eu
  rw [List.length_append] at he
  obtain ⟨d,hd,h₁,h₂,i,hi,hi',h₃⟩ := insert hu hv he (play_prefix_le ev) hcut
  have hb : a * coords w (cut w.length u l.length) = b :=
    (coords_point a (show play f g u w = l ++ (m ++ r) by rw [eu,List.append_assoc])).trans hl
  have hc' : a * coords w (cut w.length u (l.length + m.length)) = c := by
    rw [← List.length_append,coords_point a eu,lastPt_append,hl,hc]
  have hz' := (coords_point a ev).trans hx
  have r₁ := cut_reaches f g a w hd hi
  have r₂ := cut_reaches f g a w hd hi'
  rw [h₁,h₃,hb,hz'] at r₁
  rw [h₃,h₂,hz',hc'] at r₂
  exact ⟨r₁,r₂⟩

end Membership

def SignedInsertion : Prop :=
  ∀ {n k m j : ℕ} {u v : Word}, UsesOnly (valid n) u → UsesOnly (valid n) v →
    k + m ≤ n → j ≤ n → (cut n u k)⁻¹ * cut n v j ∈ blockSpan n u k m →
    k ≤ j ∧ j ≤ k+m ∧ ∃ b, Signed (valid n) b ∧
      Signed (internal n k) ((val u)⁻¹ * b) ∧
      Signed (internal n (k+m)) ((val u)⁻¹ * b) ∧
      Signed (internal n j) ((val v)⁻¹ * b)

section Realization

variable {D : Type} [Group D] {n k i : ℕ} {u v : Word}

lemma hz_yb (D : Type) [Group D] : IsYangBaxter (hzF (D := D)) hzG := by
  refine ⟨?_,?_,?_⟩ <;> intro x y z <;> simp [hzF,hzG,mul_assoc]

lemma swap_prefix (w : List D) (hi : i+1 ≠ k) :
    ((swapAt hzF hzG i w).take k).prod = (w.take k).prod := by
  induction k generalizing w i with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil =>
      cases i <;> rfl
    | cons x w =>
      cases i with
      | zero =>
        cases k with
        | zero => exact (hi rfl).elim
        | succ k =>
          cases w with
          | nil => rfl
          | cons y w => simp [swapAt,hzF,hzG,mul_assoc]
      | succ i =>
        have h : i+1 ≠ k := by omega
        simp [swapAt,ih w h]

lemma run_prefix (w : List D) (hu : UsesOnly (internal n k) u) :
    ((run hzF hzG u w).take k).prod = (w.take k).prod := by
  induction u generalizing w with
  | nil => rfl
  | cons i u ih =>
    rw [uses_cons] at hu
    rw [run,ih _ hu.2,swap_prefix w hu.1.2]

lemma cut_append (n k : ℕ) (u : Word) (hv : UsesOnly (internal n k) v) :
    cut n (u ++ v) k = cut n u k := by
  unfold cut row
  rw [run_append,run_prefix _ hv]

lemma cut_eqv (k : ℕ) (hu : UsesOnly (valid n) u) (e : Eqv u v) :
    cut n u k = cut n v k := by
  have h := e.run_eq (hz_yb (Label n)) (List.ofFn (FreeGroup.of : Fin n → Label n))
    (by rw [List.length_ofFn]; exact hu)
  unfold cut row
  rw [h]

lemma cut_of_signed (hu : UsesOnly (valid n) u) (_hv : UsesOnly (valid n) v) (_hk : k ≤ n)
    (h : Signed (internal n k) ((val u)⁻¹ * val v)) : cut n u k = cut n v k := by
  obtain ⟨x,y,hx,hy,e⟩ := Signed.relative.mp h
  have h₁ : UsesOnly (valid n) (u ++ x) :=
    uses_append.mpr ⟨hu,hx.mono fun _ hi => hi.1⟩
  have he := cut_eqv k h₁ e
  rw [cut_append n k u hx,cut_append n k v hy] at he
  exact he

lemma positive_cuts {b : Braid} (hb : Signed (valid n) b) :
    ∃ w, UsesOnly (valid n) w ∧ ∀ (i : ℕ) (p : Word), i ≤ n → UsesOnly (valid n) p →
      Signed (internal n i) ((val p)⁻¹ * b) → cut n w i = cut n p i := by
  obtain ⟨w,hw,h⟩ := hb.simultaneous
  refine ⟨w,hw,?_⟩
  intro i p hi hp he
  obtain ⟨d,hd,ed⟩ := h (internal n i) ⟨p,he.flip⟩
  have h₁ : Signed (internal n i) (b⁻¹ * val w) := by
    rw [← ed,inv_mul_cancel_left]
    exact Signed.of_word hd
  exact cut_of_signed hw hp hi (he.chain h₁).flip

lemma realize (hs : SignedInsertion) : InsertCuts := by
  intro n k m j u v hu hv hm hj h
  obtain ⟨h₁,h₂,b,hb,hl,hr,hz⟩ := hs hu hv hm hj h
  obtain ⟨w,hw,t⟩ := positive_cuts hb
  exact ⟨w,hw,t k u (by omega) hu hl,t (k+m) u hm hu hr,j,h₁,h₂,t j v hj hv hz⟩

end Realization

inductive Walk {D : Type} [Group D] (w : List D) : List D → Prop
  | start : Walk w w
  | step (l r : List D) (x y : D) :
    Walk w (l ++ x :: y :: r) → Walk w (l ++ y :: (y⁻¹ * x * y) :: r)
  | back (l r : List D) (x y : D) :
    Walk w (l ++ y :: (y⁻¹ * x * y) :: r) → Walk w (l ++ x :: y :: r)

section Relabel

variable {n i j k m : ℕ} {D : Type} [Group D] {u v : Word}

lemma generators_map (w : List D) (h : w.length = n) :
    ∃ φ : Label n →* D, (row n []).map φ = w := by
  subst n
  refine ⟨FreeGroup.lift w.get,?_⟩
  unfold row
  rw [run,List.map_ofFn]
  have e : (FreeGroup.lift w.get) ∘ FreeGroup.of = w.get := by
    funext i
    simp
  rw [e,List.ofFn_get]

lemma row_prepend (n : ℕ) (u : Word) :
    ∃ φ : Label n →* Label n, ∀ v, row n (u ++ v) = (row n v).map φ := by
  obtain ⟨φ,h⟩ := generators_map (row n u) (row_length n u)
  refine ⟨φ,?_⟩
  intro v
  unfold row at h ⊢
  rw [run] at h
  rw [run_append,run_natural _ _ hzF hzG φ (by intros; rfl) (by intros; simp [hzG]),h]

def unF (x y : D) := x * y * x⁻¹

def unG (x _ : D) := x

lemma swap_inverse (i : ℕ) (w : List D) :
    swapAt hzF hzG i (swapAt unF unG i w) = w ∧ swapAt unF unG i (swapAt hzF hzG i w) = w := by
  induction i generalizing w with
  | zero =>
    match w with
    | [] | [_] => exact ⟨rfl,rfl⟩
    | x :: y :: w => simp [swapAt,hzF,hzG,unF,unG,mul_assoc]
  | succ i ih =>
    cases w with
    | nil => exact ⟨rfl,rfl⟩
    | cons x w => simp only [swapAt,(ih w).1,(ih w).2,and_self]

lemma run_onto (u : Word) (w : List D) : ∃ t, run hzF hzG u t = w := by
  induction u with
  | nil => exact ⟨w,rfl⟩
  | cons i u ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨swapAt unF unG i t,by rw [run,(swap_inverse i t).1,ht]⟩

lemma row_onto (u : Word) (w : List D) (hw : w.length = n) :
    ∃ φ : Label n →* D, (row n u).map φ = w := by
  obtain ⟨t,ht⟩ := run_onto u w
  have hn : t.length = n := by rw [← run_length hzF hzG u t,ht,hw]
  obtain ⟨φ,hφ⟩ := generators_map t hn
  refine ⟨φ,?_⟩
  unfold row at hφ ⊢
  rw [run] at hφ
  rw [run_natural _ _ hzF hzG φ (by intros; rfl) (by intros; simp [hzG]),hφ,ht]

lemma row_eqv (hu : UsesOnly (valid n) u) (e : Eqv u v) : row n u = row n v :=
  e.run_eq (hz_yb _) _ (by rw [List.length_ofFn]; exact hu)

lemma row_last (n : ℕ) (u : Word) (i : ℕ) :
    row n (u ++ [i]) = swapAt hzF hzG i (row n u) := by
  unfold row
  rw [run_append,run,run]

lemma swap_pair (l r : List D) (x y : D) :
    swapAt hzF hzG l.length (l ++ x :: y :: r) = l ++ y :: (y⁻¹ * x * y) :: r :=
  swap_offset hzF hzG l (x :: y :: r) 0

end Relabel

section Walks

variable {D : Type} [Group D] {s t w : List D}

lemma Walk.trans (h : Walk s t) (k : Walk t w) : Walk s w := by
  induction k with
  | start => exact h
  | step l r x y _ ih => exact .step l r x y ih
  | back l r x y _ ih => exact .back l r x y ih

lemma Walk.flip (h : Walk s t) : Walk t s := by
  induction h with
  | start => exact .start
  | step l r x y _ ih => exact (Walk.back l r x y .start).trans ih
  | back l r x y _ ih => exact (Walk.step l r x y .start).trans ih

lemma Walk.length_eq (h : Walk s t) : s.length = t.length := by
  induction h with
  | start => rfl
  | step _ _ _ _ _ ih | back _ _ _ _ _ ih => simpa using ih

lemma Walk.prod_eq (h : Walk s t) : t.prod = s.prod := by
  induction h with
  | start => rfl
  | step _ _ _ _ _ ih | back _ _ _ _ _ ih => rw [← ih]; simp [mul_assoc]

lemma Walk.context (h : Walk s t) (u v : List D) :
    Walk (u ++ s ++ v) (u ++ t ++ v) := by
  induction h with
  | start => exact .start
  | step l r x y _ ih =>
    have k := Walk.step (u ++ l) (r ++ v) x y
      (w := u ++ s ++ v) (by simpa [List.append_assoc] using ih)
    simpa [List.append_assoc] using k
  | back l r x y _ ih =>
    have k := Walk.back (u ++ l) (r ++ v) x y
      (w := u ++ s ++ v) (by simpa [List.append_assoc] using ih)
    simpa [List.append_assoc] using k

lemma walk_swap (i : ℕ) (w : List D) : Walk w (swapAt hzF hzG i w) := by
  induction i generalizing w with
  | zero =>
    match w with
    | [] | [_] => exact .start
    | x :: y :: r => exact Walk.step [] r x y .start
  | succ i ih =>
    cases w with
    | nil => exact .start
    | cons x w => simpa [swapAt] using (ih w).context [x] []

lemma walk_run (u : Word) (w : List D) : Walk w (run hzF hzG u w) := by
  induction u generalizing w with
  | nil => exact .start
  | cons i u ih => exact (walk_swap i w).trans (ih _)

lemma walk_rows (n : ℕ) (u v : Word) : Walk (row n u) (row n v) :=
  (walk_run u (row n [])).flip.trans (walk_run v (row n []))

lemma Walk.map (h : Walk s t) (φ : D →* D) : Walk (s.map φ) (t.map φ) := by
  induction h with
  | start => exact .start
  | step l r x y _ ih =>
    simp only [List.map_append,List.map_cons,map_mul,map_inv] at ih ⊢
    exact Walk.step _ _ _ _ ih
  | back l r x y _ ih =>
    simp only [List.map_append,List.map_cons,map_mul,map_inv] at ih ⊢
    exact Walk.back _ _ _ _ ih

open scoped Classical in
noncomputable def prune : List D → List D
  | [] => []
  | x :: w => if x = 1 then prune w else x :: prune w

lemma prune_append (s t : List D) : prune (s ++ t) = prune s ++ prune t := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    by_cases e : x = 1 <;> simp [prune,e,ih]

lemma prune_prod (s : List D) : (prune s).prod = s.prod := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    by_cases e : x = 1 <;> simp [prune,e,ih]

lemma prune_ones (k : ℕ) : prune (List.replicate k (1 : D)) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prune,List.replicate_succ,ih]

lemma prune_keep (h : ∀ x ∈ s, x ≠ 1) : prune s = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [prune,if_neg (h x List.mem_cons_self),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma walk_prune_pair (l r : List D) (x y : D) :
    Walk (prune (l ++ x :: y :: r)) (prune (l ++ y :: (y⁻¹ * x * y) :: r)) := by
  rw [prune_append,prune_append]
  by_cases hx : x = 1
  · simp [hx,prune]
    exact .start
  by_cases hy : y = 1
  · have h₀ : prune (x :: y :: r) = prune (y :: (y⁻¹ * x * y) :: r) := by
      rw [hy,inv_one,one_mul,mul_one]
      simp [prune,hx]
    rw [h₀]
    exact Walk.start (D := D)
  have hn : y⁻¹ * x * y ≠ 1 := by
    intro e
    have k := congrArg (fun a => y * a * y⁻¹) e
    exact hx (by simpa [mul_assoc] using k)
  simp only [prune,if_neg hx,if_neg hy,if_neg hn]
  exact Walk.step _ _ x y .start

lemma Walk.prune_eq (h : Walk s t) : Walk (prune s) (prune t) := by
  induction h with
  | start => exact .start
  | step l r x y _ ih => exact ih.trans (walk_prune_pair l r x y)
  | back l r x y _ ih => exact ih.trans (walk_prune_pair l r x y).flip

end Walks

section Clearing

variable {n i : ℕ} {u : Word} {w z : List (Label n)} {P : Braid → Prop}

def Framed (P : Braid → Prop) (w : List (Label n)) : Prop :=
  ∃ (t d : Word) (φ : Label n →* Label n), UsesOnly (valid n) t ∧ UsesOnly (valid n) d ∧
    row n d = w.map φ ∧ (∀ v : Word, row n (t ++ v) = (row n v).map φ) ∧
    P ((val t)⁻¹ * val d)

lemma Framed.start (hu : UsesOnly (valid n) u) (h : P (val u)) : Framed P (row n u) := by
  refine ⟨[],u,MonoidHom.id _,UsesOnly.nil _,hu,by simp,?_,?_⟩
  · intro v
    simp
  · simpa only [val_nil,inv_one,one_mul] using h

lemma Framed.len (h : Framed P w) : w.length = n := by
  obtain ⟨_,d,_,_,_,e,_⟩ := h
  have he := row_length n d
  rw [e,List.length_map] at he
  exact he

lemma Framed.forward (h : Framed P w) (hi : valid n i)
    (hp : ∀ b, P b → P (b * val [i])) : Framed P (swapAt hzF hzG i w) := by
  obtain ⟨t,d,φ,ht,hd,e,hφ,k⟩ := h
  refine ⟨t,d ++ [i],φ,ht,uses_append.mpr ⟨hd,by simp [UsesOnly,hi]⟩,?_,hφ,?_⟩
  · rw [row_last,e,swap_natural _ _ hzF hzG φ (by intros; rfl) (by intros; simp [hzG])]
  · rw [val_append,← mul_assoc]
    exact hp _ k

lemma Framed.backward (h : Framed P (swapAt hzF hzG i w)) (hi : valid n i)
    (hp : ∀ b, P (b * val [i]) → P b) : Framed P w := by
  obtain ⟨t,d,φ,ht,hd,e,hφ,h₀⟩ := h
  have hv : UsesOnly (valid n) [i] := by simp [UsesOnly,hi]
  obtain ⟨a,b,ha,hb,k,_⟩ := common_left hd hv
  obtain ⟨ψ,hψ⟩ := row_prepend n a
  refine ⟨a ++ t,b,ψ.comp φ,uses_append.mpr ⟨ha,ht⟩,hb,?_,?_,hp _ ?_⟩
  · have g := row_eqv (uses_append.mpr ⟨ha,hd⟩) k
    rw [hψ,e,swap_natural _ _ hzF hzG φ (by intros; rfl) (by intros; simp [hzG]),
      swap_natural _ _ hzF hzG ψ (by intros; rfl) (by intros; simp [hzG]),row_last] at g
    have h' := congrArg (swapAt unF unG i) g
    rw [(swap_inverse _ _).2,(swap_inverse _ _).2,List.map_map] at h'
    exact h'.symm
  · intro v
    rw [List.append_assoc,hψ,hφ,List.map_map]
    rfl
  · rw [mul_assoc,← val_append,← k.vals,val_append,val_append,mul_inv_rev,mul_assoc,
      inv_mul_cancel_left]
    exact h₀

lemma Framed.walk {l r : List (Label n)} (h : Framed P (l ++ w ++ r)) (hw : Walk w z)
    (hp : ∀ i, l.length ≤ i → i + 1 < l.length + w.length → valid n i →
      ∀ b, P (b * val [i]) ↔ P b) : Framed P (l ++ z ++ r) := by
  induction hw with
  | start => exact h
  | step x y a b g ih =>
    have hl := g.length_eq
    have he := ih.len
    simp only [List.length_append,List.length_cons] at hl he
    have hi : valid n (l ++ x).length := by unfold valid; rw [List.length_append]; omega
    have t := hp (l ++ x).length (by simp) (by rw [List.length_append]; omega) hi
    have h₁ : Framed P ((l ++ x) ++ a :: b :: (y ++ r)) := by
      simpa [List.append_assoc] using ih
    have h₂ := h₁.forward hi (fun c => (t c).mpr)
    rw [swap_pair] at h₂
    simpa [List.append_assoc] using h₂
  | back x y a b g ih =>
    have hl := g.length_eq
    have he := ih.len
    simp only [List.length_append,List.length_cons] at hl he
    have hi : valid n (l ++ x).length := by unfold valid; rw [List.length_append]; omega
    have t := hp (l ++ x).length (by simp) (by rw [List.length_append]; omega) hi
    have h₁ : Framed P (swapAt hzF hzG (l ++ x).length ((l ++ x) ++ a :: b :: (y ++ r))) := by
      rw [swap_pair]
      simpa [List.append_assoc] using ih
    simpa [List.append_assoc] using h₁.backward hi (fun c => (t c).mp)

lemma clear_walk (hu : UsesOnly (valid n) u) (h : Walk (row n u) w) :
    ∃ (t d : Word) (φ : Label n →* Label n), UsesOnly (valid n) t ∧ UsesOnly (valid n) d ∧
      row n d = w.map φ ∧ ∀ v : Word, row n (t ++ v) = (row n v).map φ := by
  have h₀ : Framed (fun _ => True) (([] : List (Label n)) ++ row n u ++ []) := by
    simpa using Framed.start (P := fun _ => True) hu trivial
  have h₁ : Framed (fun _ => True) w := by
    simpa using h₀.walk h (fun _ _ _ _ _ => Iff.rfl)
  obtain ⟨t,d,φ,ht,hd,e,hφ,_⟩ := h₁
  exact ⟨t,d,φ,ht,hd,e,hφ⟩

end Clearing

section Delete

variable {n k m j : ℕ} {u v : Word} {D : Type} [Group D]

omit [Group D] in
lemma walk_split (s : List D) (hk : k + m ≤ s.length) :
    ∃ l t r : List D, s = l ++ t ++ r ∧ l.length = k ∧ t.length = m ∧ t = (s.drop k).take m := by
  refine ⟨s.take k,(s.drop k).take m,(s.drop k).drop m,?_,?_,?_,rfl⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take_of_le (by omega)]
  · rw [List.length_take_of_le (by rw [List.length_drop]; omega)]

lemma split_cut {s l r : List D} (e : s = l ++ r) (hl : l.length = k) :
    (s.take k).prod = l.prod := by
  subst s k
  simp

lemma split_map {l t r : List (Label n)} (e : row n u = l ++ t ++ r) :
    ∃ φ : Label n →* Label n, l.map φ = List.replicate l.length 1 ∧ t.map φ = t ∧
      r.map φ = List.replicate r.length 1 := by
  have hlen := row_length n u
  rw [e,List.length_append,List.length_append] at hlen
  obtain ⟨φ,hφ⟩ := row_onto u
    (List.replicate l.length (1 : Label n) ++ t ++ List.replicate r.length 1)
    (n := n) (by simpa [Nat.add_assoc] using hlen)
  rw [e,List.map_append,List.map_append] at hφ
  obtain ⟨h,h₁⟩ := List.append_inj hφ (by simp)
  obtain ⟨h₂,h₃⟩ := List.append_inj h (by simp)
  exact ⟨φ,h₂,h₃,h₁⟩

lemma fixed_of_map {φ : D →* D} {t : List D} (h : t.map φ = t) :
    ∀ x ∈ t, φ x = x := by
  induction t with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.cons.injEq] at h
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · rw [e,h.1]
    · exact ih h.2 y e

lemma project_prod {φ : Label n →* Label n} {l t r : List (Label n)}
    (e : row n u = l ++ t ++ r) (hl : l.length = k) (ht : t = ((row n u).drop k).take m)
    (pl : l.map φ = List.replicate l.length 1) (pt : t.map φ = t)
    (h : (cut n u k)⁻¹ * cut n v j ∈ blockSpan n u k m) :
    l.prod * φ (cut n v j) = cut n v j := by
  have hf : blockSpan n u k m ≤ φ.eqLocus (MonoidHom.id _) := by
    unfold blockSpan
    rw [← ht]
    exact (Subgroup.closure_le _).mpr (fun x hx => fixed_of_map pt x hx)
  have h₁ : cut n u k = l.prod := split_cut (e.trans (List.append_assoc _ _ _)) hl
  have h₂ : φ l.prod = 1 := by rw [map_list_prod,pl]; simp
  have h₃ : φ ((cut n u k)⁻¹ * cut n v j) = (cut n u k)⁻¹ * cut n v j := hf h
  rw [h₁,map_mul,map_inv,h₂,inv_one,one_mul] at h₃
  rw [h₃,mul_inv_cancel_left]

lemma middle_nontrivial {l t r : List (Label n)} (e : row n u = l ++ t ++ r) :
    prune t = t := by
  apply prune_keep
  intro x hx he
  have hm : x ∈ row n u := by rw [e]; simp [hx]
  have h := row_unit n u x hm
  have h' := congrArg Multiplicative.toAdd h
  simp [he] at h'

lemma projected_walk {φ : Label n →* Label n} {l t r : List (Label n)}
    (e : row n u = l ++ t ++ r)
    (pl : l.map φ = List.replicate l.length 1) (pt : t.map φ = t)
    (pr : r.map φ = List.replicate r.length 1) (v : Word) :
    Walk t (prune ((row n v).map φ)) := by
  have h := ((walk_rows n u v).map φ).prune_eq
  rw [e,List.map_append,List.map_append,pl,pt,pr,prune_append,prune_append,prune_ones,
    prune_ones,middle_nontrivial e,List.nil_append,List.append_nil] at h
  exact h

lemma project_walk (_hu : UsesOnly (valid n) u) (_hv : UsesOnly (valid n) v)
    (hm : k + m ≤ n) (_hj : j ≤ n)
    (h : (cut n u k)⁻¹ * cut n v j ∈ blockSpan n u k m) :
    ∃ w, Walk (row n u) w ∧ (w.take k).prod = cut n u k ∧
      (w.take (k+m)).prod = cut n u (k+m) ∧
      ∃ i, k ≤ i ∧ i ≤ k+m ∧ (w.take i).prod = cut n v j := by
  obtain ⟨l,t,r,e,hl,ht,et⟩ := walk_split (row n u)
    (k := k) (m := m) (by rw [row_length]; exact hm)
  obtain ⟨φ,pl,pt,pr⟩ := split_map e
  let p := prune (((row n v).take j).map φ)
  let q := prune (((row n v).drop j).map φ)
  have hw : Walk t (p ++ q) := by
    have g := projected_walk e pl pt pr v
    have e' : prune ((row n v).map φ) = p ++ q := by
      unfold p q
      rw [← prune_append,← List.map_append,List.take_append_drop]
    rw [e'] at g
    exact g
  have hlen := hw.length_eq
  rw [List.length_append,ht] at hlen
  let w := l ++ (p ++ q) ++ r
  refine ⟨w,by rw [e]; exact hw.context l r,?_,?_,k+p.length,by omega,by omega,?_⟩
  · exact (split_cut (show w = l ++ ((p ++ q) ++ r) from List.append_assoc _ _ _) hl).trans
      (split_cut (e.trans (List.append_assoc _ _ _)) hl).symm
  · have he : (l ++ (p ++ q)).length = k + m := by simp [hl,hlen]
    have he' : (l ++ t).length = k + m := by simp [hl,ht]
    rw [split_cut (show w = (l ++ (p ++ q)) ++ r from rfl) he]
    unfold cut
    rw [split_cut e he',List.prod_append,hw.prod_eq,List.prod_append]
  · have e' : w = (l ++ p) ++ (q ++ r) := by simp [w,List.append_assoc]
    rw [split_cut e' (show (l ++ p).length = k + p.length by simp [hl]),List.prod_append]
    unfold p
    rw [prune_prod,← map_list_prod]
    exact project_prod e hl et pl pt h

end Delete

section ClearingCuts

variable {n i j k m : ℕ} {u v t d : Word} {w : List (Label n)} {φ : Label n →* Label n}

lemma translated_cut (fix : FixCuts) (ht : UsesOnly (valid n) t) (hd : UsesOnly (valid n) d)
    (e : row n d = w.map φ) (hφ : ∀ v, row n (t ++ v) = (row n v).map φ)
    (hu : UsesOnly (valid n) u) (hi : i ≤ n) (hj : j ≤ n)
    (h : (w.take i).prod = cut n u j) :
    i = j ∧ Signed (internal n j) ((val u)⁻¹ * ((val t)⁻¹ * val d)) := by
  have he : cut n d i = cut n (t ++ u) j := by
    unfold cut at h ⊢
    rw [e,hφ,← List.map_take,← List.map_take,← map_list_prod,← map_list_prod,h]
  have hr := cut_rank hi hj he
  subst i
  have g := fix (uses_append.mpr ⟨ht,hu⟩) hd hj he.symm
  rw [val_append,mul_inv_rev,mul_assoc] at g
  exact ⟨rfl,g⟩

lemma signed_of_fixed (fix : FixCuts) : SignedInsertion := by
  intro n k m j u v hu hv hm hj h
  obtain ⟨w,hw,h₁,h₂,i,hi,hi',h₃⟩ := project_walk hu hv hm hj h
  obtain ⟨t,d,φ,ht,hd,e,hφ⟩ := clear_walk hu hw
  obtain ⟨he,hv'⟩ := translated_cut fix ht hd e hφ hv (by omega) hj h₃
  have hk : k ≤ n := by omega
  exact ⟨by omega,by omega,(val t)⁻¹ * val d,(Signed.of_word ht).inv.mul (Signed.of_word hd),
    (translated_cut fix ht hd e hφ hu hk hk h₁).2,
    (translated_cut fix ht hd e hφ hu hm hm h₂).2,hv'⟩

end ClearingCuts

def RowFaithful : Prop :=
  ∀ {n : ℕ} {u v : Word}, UsesOnly (valid n) u → UsesOnly (valid n) v →
    row n u = row n v → Eqv u v

def Atom {n : ℕ} (x : Label n) : Prop := ∃ i, x = FreeGroup.of i

def ConjugateAtom {n : ℕ} (x : Label n) : Prop :=
  ∃ (i : Fin n) (a : Label n), x = a * FreeGroup.of i * a⁻¹

def Factorization : Prop :=
  ∀ {n : ℕ} (s t : List (Label n)), (∀ x ∈ s, Atom x) → (∀ x ∈ t, ConjugateAtom x) →
    s.length = t.length → s.prod = t.prod → Walk s t

section FactorBlocks

variable {D : Type} [Group D] {n k : ℕ} {u v : Word}

lemma Walk.preserve {P : D → Prop} {s t : List D} (h : Walk s t) (hs : ∀ a ∈ s, P a)
    (fwd : ∀ a b, P a → P b → P (b⁻¹ * a * b))
    (bwd : ∀ a b, P a → P b → P (b * a * b⁻¹)) : ∀ a ∈ t, P a := by
  induction h with
  | start => exact hs
  | step l r a b _ ih =>
    have ha := ih a (by simp)
    have hb := ih b (by simp)
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with hl|rfl|rfl|hr
    · exact ih _ (by simp [hl])
    · exact hb
    · exact fwd a b ha hb
    · exact ih _ (by simp [hr])
  | back l r a b _ ih =>
    have ha := ih (b⁻¹ * a * b) (by simp)
    have hb := ih b (by simp)
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with hl|rfl|rfl|hr
    · exact ih _ (by simp [hl])
    · simpa [mul_assoc] using bwd _ _ ha hb
    · exact hb
    · exact ih _ (by simp [hr])

lemma Walk.fixed {s t : List D} {φ : D →* D} (h : Walk s t) (hs : s.map φ = s) :
    t.map φ = t := by
  have he : ∀ a ∈ t, φ a = a := h.preserve (P := fun a => φ a = a)
    (fixed_of_map hs) (by intro a b ha hb; simp [ha,hb]) (by intro a b ha hb; simp [ha,hb])
  calc
    _ = t.map id := List.map_congr_left he
    _ = t := by simp

lemma ConjugateAtom.conj {x : Label n} (h : ConjugateAtom x) (b : Label n) :
    ConjugateAtom (b * x * b⁻¹) := by
  obtain ⟨i,a,rfl⟩ := h
  exact ⟨i,b*a,by simp [mul_assoc]⟩

lemma of_rows {s t : List (Label n)} (e : s ++ t = row n []) :
    ∀ x ∈ s ++ t, Atom x := by
  rw [e]
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨i,rfl⟩

lemma standard_blocks (hf : Factorization) {l r x y : List (Label n)}
    (e : l ++ r = row n []) (h : Walk (l ++ r) (x ++ y))
    (hlen : l.length = x.length) (he : l.prod = x.prod) :
    Walk l x ∧ Walk r y := by
  have h₀ := of_rows e
  have ht : ∀ a ∈ x ++ y, ConjugateAtom a := by
    refine h.preserve (P := ConjugateAtom) ?_ ?_ ?_
    · intro a ha
      obtain ⟨i,rfl⟩ := h₀ a ha
      exact ⟨i,1,by simp⟩
    · intro a b ha _
      simpa using ha.conj b⁻¹
    · intro a b ha _
      exact ha.conj b
  have h₁ := h.length_eq
  rw [List.length_append,List.length_append] at h₁
  have h₂ := h.prod_eq.symm
  rw [List.prod_append,List.prod_append,he] at h₂
  exact ⟨hf l x (fun a ha => h₀ a (List.mem_append.mpr (Or.inl ha)))
    (fun a ha => ht a (List.mem_append.mpr (Or.inl ha))) hlen he,
    hf r y (fun a ha => h₀ a (List.mem_append.mpr (Or.inr ha)))
    (fun a ha => ht a (List.mem_append.mpr (Or.inr ha))) (by omega) (mul_left_cancel h₂)⟩

lemma normalize_blocks (hf : Factorization) {l r x y : List (Label n)}
    (e : l ++ r = row n u) (h : Walk (l ++ r) (x ++ y))
    (hlen : l.length = x.length) (he : l.prod = x.prod) :
    Walk l x ∧ Walk r y := by
  obtain ⟨φ,hφ⟩ := row_onto u (row n []) (row_length n [])
  obtain ⟨ψ,hψ⟩ := generators_map (row n u) (row_length n u)
  have h₁ : (l ++ r).map (ψ.comp φ) = l ++ r := by
    rw [e]
    change (row n u).map (ψ ∘ φ) = row n u
    rw [← List.map_map,hφ,hψ]
  have h₂ := h.fixed h₁
  rw [List.map_append] at h₁ h₂
  obtain ⟨hl,hr⟩ := List.append_inj h₁ (by simp)
  obtain ⟨hx,hy⟩ := List.append_inj h₂ (by simp)
  have g := h.map φ
  rw [List.map_append,List.map_append] at g
  have hm : l.map φ ++ r.map φ = row n [] := by rw [← List.map_append,e,hφ]
  obtain ⟨p,q⟩ := standard_blocks hf hm g (by simp [hlen])
    (by rw [← map_list_prod,← map_list_prod,he])
  have p' := p.map ψ
  have q' := q.map ψ
  rw [List.map_map,List.map_map] at p' q'
  change Walk (l.map (ψ.comp φ)) (x.map (ψ.comp φ)) at p'
  change Walk (r.map (ψ.comp φ)) (y.map (ψ.comp φ)) at q'
  rw [hl,hx] at p'
  rw [hr,hy] at q'
  exact ⟨p',q'⟩

lemma block_walks (hf : Factorization) (_hk : k ≤ n) (he : cut n u k = cut n v k) :
    Walk ((row n u).take k) ((row n v).take k) ∧
      Walk ((row n u).drop k) ((row n v).drop k) := by
  refine normalize_blocks (u := u) hf (List.take_append_drop _ _) ?_ ?_ he
  · rw [List.take_append_drop,List.take_append_drop]
    exact walk_rows n u v
  · simp [row_length]

end FactorBlocks

section FromBlocks

variable {n k : ℕ} {u v : Word}

lemma signed_at_iff (s : ℕ → Prop) (a b : Braid) (i : ℕ) (hi : s i) :
    Signed s (a⁻¹ * (b * val [i])) ↔ Signed s (a⁻¹ * b) := by
  have hi' : Signed s (val [i]) := Signed.of_word (by simp [UsesOnly,hi])
  rw [← mul_assoc]
  constructor
  · intro h
    simpa only [mul_inv_cancel_right] using h.mul hi'.inv
  · intro h
    exact h.mul hi'

lemma fixed_of_blocks (hr : RowFaithful) (hf : Factorization) : FixCuts := by
  intro n k u v hu hv hk he
  obtain ⟨hl,ht⟩ := block_walks hf hk he
  let P : Braid → Prop := fun b => Signed (internal n k) ((val u)⁻¹ * b)
  have h₀ : Framed P (([] : List (Label n)) ++ (row n u).take k ++ (row n u).drop k) := by
    rw [List.nil_append,List.take_append_drop]
    exact Framed.start hu (by unfold P; rw [inv_mul_cancel]; exact Signed.one _)
  have h₁ := h₀.walk hl (by
    intro i _ hi h b
    simp only [List.length_nil,zero_add,List.length_take_of_le
      (show k ≤ (row n u).length by rw [row_length]; exact hk)] at hi
    exact signed_at_iff _ _ b i ⟨h,by omega⟩)
  rw [List.nil_append] at h₁
  have h₂ : Framed P ((row n v).take k ++ (row n u).drop k ++ []) := by simpa using h₁
  have h₃ := h₂.walk ht (by
    intro i hi _ h b
    rw [List.length_take_of_le (by rw [row_length]; exact hk)] at hi
    exact signed_at_iff _ _ b i ⟨h,by omega⟩)
  rw [List.append_nil,List.take_append_drop] at h₃
  obtain ⟨t,d,φ,ht',hd,e,hφ,hp⟩ := h₃
  have ha := hr hd (uses_append.mpr ⟨ht',hv⟩) (e.trans (hφ v).symm)
  rw [ha.vals,val_append,inv_mul_cancel_left] at hp
  exact hp

end FromBlocks

namespace Shortening

open FreeGroup

variable {n : ℕ}

abbrev Factor (n : ℕ) := Label n × Fin n

def entry (p : Factor n) : Label n := p.1 * of p.2 * p.1⁻¹

def cost (w : List (Factor n)) : ℕ := (w.map fun p => FreeGroup.norm p.1).sum

def Minimal (w : List (Factor n)) : Prop :=
  ∀ v, Walk (w.map entry) (v.map entry) → cost w ≤ cost v

def opposite (c : Fin n × Bool) : Fin n × Bool := (c.1,!c.2)

lemma inverse_letter (c : Fin n × Bool) : mk [opposite c] = (mk [c])⁻¹ := rfl

lemma reverse_red {w : List (Fin n × Bool)} (h : IsReduced w) : IsReduced (invRev w) := by
  rw [isReduced_iff_reduce_eq,reduce_invRev,h.reduce_eq]

lemma red_right {c : Fin n × Bool} {a : Label n}
    (h : IsReduced (opposite c :: (a⁻¹).toWord)) : IsReduced (a.toWord ++ [c]) := by
  have e : invRev [opposite c] = [c] := by
    obtain ⟨i,b⟩ := c
    cases b <;> rfl
  have k := reverse_red h
  rwa [invRev_cons,toWord_inv,invRev_invRev,e] at k

lemma red_len {w : List (Fin n × Bool)} (h : IsReduced w) {a : Label n} (e : mk w = a) :
    FreeGroup.norm a = w.length := by
  rw [← e,FreeGroup.norm,toWord_mk,h.reduce_eq]

lemma red_cons {c : Fin n × Bool} {a : Label n}
    (h : ∀ w, a.toWord = opposite c :: w → False) : IsReduced (c :: a.toWord) := by
  have ha : IsReduced a.toWord := isReduced_toWord
  cases e : a.toWord with
  | nil => exact .singleton
  | cons d w =>
    rw [e] at ha
    refine isReduced_cons_cons.mpr ⟨?_,ha⟩
    intro k
    by_contra he
    apply h w
    rw [e]
    obtain ⟨i,b⟩ := c
    obtain ⟨j,t⟩ := d
    change i = j at k
    subst j
    cases b <;> cases t <;> first | rfl | exact (he rfl).elim

lemma red_start {c : Fin n × Bool} {a : Label n}
    (h : FreeGroup.norm a ≤ FreeGroup.norm (mk [c] * a)) :
    IsReduced (c :: a.toWord) := by
  apply red_cons
  intro w hw
  have e : a = (mk [c])⁻¹ * mk w := by
    rw [← inverse_letter,mul_mk]
    exact (mk_toWord (x := a)).symm.trans (congrArg mk hw)
  have f : FreeGroup.norm a = w.length + 1 := by rw [FreeGroup.norm,hw,List.length_cons]
  rw [f,e,mul_inv_cancel_left] at h
  have g : FreeGroup.norm (mk w) ≤ w.length := norm_mk_le
  omega

lemma red_end {c : Fin n × Bool} {a : Label n}
    (h : FreeGroup.norm a ≤ FreeGroup.norm (a * mk [c])) :
    IsReduced (a.toWord ++ [c]) := by
  apply red_right
  apply red_start
  rw [inverse_letter,← mul_inv_rev,norm_inv_eq,norm_inv_eq]
  exact h

lemma red_bridge {a b : Label n} {c : Fin n × Bool}
    (ha : FreeGroup.norm a ≤ FreeGroup.norm (a * (mk [c])⁻¹))
    (hb : FreeGroup.norm b ≤ FreeGroup.norm (a * mk [c] * (a⁻¹ * b))) :
    IsReduced (c :: (a⁻¹ * b).toWord) := by
  apply red_cons
  intro w hw
  have h₁ : IsReduced (a.toWord ++ [opposite c]) :=
    red_end (by rw [inverse_letter]; exact ha)
  have h₂ : IsReduced ([opposite c] ++ w) := by
    change IsReduced (opposite c :: w)
    rw [← hw]
    exact isReduced_toWord
  have h₃ := h₁.append_overlap h₂ (by simp)
  have e : mk (a.toWord ++ [opposite c] ++ w) = b := by
    rw [List.append_assoc,← mul_mk,mk_toWord]
    change a * mk (opposite c :: w) = b
    rw [← hw,mk_toWord,mul_inv_cancel_left]
  have f := red_len h₃ e
  have k : a⁻¹ * b = (mk [c])⁻¹ * mk w := by
    rw [← inverse_letter,mul_mk]
    exact (mk_toWord (x := a⁻¹ * b)).symm.trans (congrArg mk hw)
  rw [f,k,mul_assoc,mul_inv_cancel_left] at hb
  have g := norm_mul_le a (mk w)
  have j : FreeGroup.norm (mk w) ≤ w.length := norm_mk_le
  simp only [List.length_append,List.length_cons,List.length_nil,FreeGroup.norm] at hb g j
  omega

lemma flank_left {a : Label n} {i : Fin n}
    (h : FreeGroup.norm a ≤ FreeGroup.norm (a * of i)) :
    IsReduced (a.toWord ++ [(i,true)]) := red_end h

lemma flank_right {a : Label n} {i : Fin n}
    (h : FreeGroup.norm a ≤ FreeGroup.norm (a * (of i)⁻¹)) :
    IsReduced ((i,true) :: (a⁻¹).toWord) := by
  apply red_start
  change FreeGroup.norm a⁻¹ ≤ FreeGroup.norm (of i * a⁻¹)
  have e : of i * a⁻¹ = (a * (of i)⁻¹)⁻¹ := by rw [mul_inv_rev,inv_inv]
  rw [e,norm_inv_eq,norm_inv_eq]
  exact h

lemma short_conjugator {a : Label n} {i : Fin n}
    (h₁ : FreeGroup.norm a ≤ FreeGroup.norm (a * of i))
    (h₂ : FreeGroup.norm a ≤ FreeGroup.norm (a * (of i)⁻¹))
    (h : a * of i * a⁻¹ = of i) : a = 1 := by
  have hr := (flank_left h₁).append_overlap (L₃ := (a⁻¹).toWord) (flank_right h₂) (by simp)
  have e : mk (a.toWord ++ [(i,true)] ++ (a⁻¹).toWord) = of i := by
    rw [← mul_mk,← mul_mk,mk_toWord,mk_toWord]
    exact h
  have f := red_len hr e
  simp only [norm_of,List.length_append,List.length_cons,List.length_nil] at f
  apply FreeGroup.norm_eq_zero.mp
  unfold FreeGroup.norm
  omega

lemma central_image {D : Type} [Group D] {i : Fin n} {a b : Label n}
    (π : Label n →* D) (hπ : π (of i) = 1)
    (e : a⁻¹ * of i * a = b⁻¹ * of i * b) : π a = π b := by
  classical
  have he : (a * b⁻¹) * of i * (a * b⁻¹)⁻¹ = of i := by
    rw [mul_inv_rev,inv_inv]
    calc
      _ = a * (b⁻¹ * of i * b) * a⁻¹ := by simp only [mul_assoc]
      _ = of i := by rw [← e]; simp [mul_assoc]
  have ex : ∃ m : ℕ, ∃ c : Label n, FreeGroup.norm c = m ∧ π c = π (a * b⁻¹) ∧
      c * of i * c⁻¹ = of i := ⟨_,a * b⁻¹,rfl,rfl,he⟩
  obtain ⟨c,hc,k,g⟩ := Nat.find_spec ex
  have h : c = 1 := by
    apply short_conjugator _ _ g
    · rw [hc]
      exact Nat.find_min' ex ⟨c * of i,rfl,by simp [hπ,k],by simpa [mul_assoc] using g⟩
    · rw [hc]
      exact Nat.find_min' ex ⟨c * (of i)⁻¹,rfl,by simp [hπ,k],by simpa [mul_assoc] using g⟩
  rw [h,_root_.map_one,_root_.map_mul,_root_.map_inv] at k
  exact mul_inv_eq_one.mp k.symm

variable {p q : Factor n} {w : List (Factor n)}

lemma present {t : List (Label n)} (ht : ∀ x ∈ t, ConjugateAtom x) :
    ∃ w : List (Factor n), t = w.map entry := by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons x t ih =>
    obtain ⟨i,a,e⟩ := ht x List.mem_cons_self
    obtain ⟨w,rfl⟩ := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))
    exact ⟨(a,i) :: w,by rw [e]; rfl⟩

lemma Minimal.exists_walk {t : List (Label n)} (ht : ∀ x ∈ t, ConjugateAtom x) :
    ∃ w, Walk t (w.map entry) ∧ Minimal w := by
  classical
  obtain ⟨v,rfl⟩ := present ht
  have ex : ∃ m : ℕ, ∃ w, cost w = m ∧ Walk (v.map entry) (w.map entry) :=
    ⟨_,v,rfl,.start⟩
  obtain ⟨w,e,h⟩ := Nat.find_spec ex
  refine ⟨w,h,?_⟩
  intro u hu
  rw [e]
  exact Nat.find_min' ex ⟨u,rfl,h.trans hu⟩

lemma cost_cons (p : Factor n) (w : List (Factor n)) :
    cost (p :: w) = FreeGroup.norm p.1 + cost w := by simp [cost]

lemma Minimal.tail (h : Minimal (p :: w)) : Minimal w := by
  intro v hv
  have k := h (p :: v) (by simpa using hv.context [entry p] [])
  rw [cost_cons,cost_cons] at k
  omega

lemma Minimal.head (h : Minimal (p :: w)) (a : Label n)
    (e : a * of p.2 * a⁻¹ = entry p) : FreeGroup.norm p.1 ≤ FreeGroup.norm a := by
  have k := h ((a,p.2) :: w) (by
    rw [List.map_cons,List.map_cons]
    change Walk (entry p :: _) ((a * of p.2 * a⁻¹) :: _)
    rw [e]
    exact .start)
  rw [cost_cons,cost_cons] at k
  exact Nat.le_of_add_le_add_right k

lemma Minimal.pos (h : Minimal (p :: w)) :
    FreeGroup.norm p.1 ≤ FreeGroup.norm (p.1 * of p.2) :=
  h.head _ (by simp [entry,mul_assoc])

lemma Minimal.neg (h : Minimal (p :: w)) :
    FreeGroup.norm p.1 ≤ FreeGroup.norm (p.1 * (of p.2)⁻¹) :=
  h.head _ (by simp [entry,mul_assoc])

lemma entry_mul (q : Factor n) (a : Label n) :
    entry (a * q.1,q.2) = a * entry q * a⁻¹ := by
  simp [entry,mul_assoc]

lemma Minimal.forward (h : Minimal (p :: q :: w)) :
    FreeGroup.norm p.1 ≤ FreeGroup.norm ((entry q)⁻¹ * p.1) := by
  have k := h (q :: ((entry q)⁻¹ * p.1,p.2) :: w) (by
    simp only [List.map_cons,entry_mul,inv_inv]
    exact Walk.step [] _ _ _ .start)
  simp only [cost_cons] at k
  omega

lemma Minimal.backward (h : Minimal (p :: q :: w)) :
    FreeGroup.norm q.1 ≤ FreeGroup.norm (entry p * q.1) := by
  have k := h ((entry p * q.1,q.2) :: p :: w) (by
    simp only [List.map_cons,entry_mul]
    apply Walk.back [] _ (entry p * entry q * (entry p)⁻¹) (entry p)
    simp only [List.nil_append,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
    exact .start)
  simp only [cost_cons] at k
  omega

lemma Minimal.middle (h : Minimal (p :: q :: w)) :
    IsReduced ((p.2,true) :: (p.1⁻¹ * q.1).toWord ++ [(q.2,true)]) := by
  have a : IsReduced ((p.2,true) :: (p.1⁻¹ * q.1).toWord) :=
    red_bridge (c := (p.2,true)) h.neg (by
      change FreeGroup.norm q.1 ≤ FreeGroup.norm (p.1 * of p.2 * (p.1⁻¹ * q.1))
      simpa only [entry,mul_assoc] using h.backward)
  have b : IsReduced ((p.1⁻¹ * q.1).toWord ++ [(q.2,true)]) := by
    apply red_right
    rw [mul_inv_rev,inv_inv]
    apply red_bridge
    · rw [inverse_letter,inv_inv]
      exact h.tail.pos
    · change FreeGroup.norm p.1 ≤ FreeGroup.norm (q.1 * (of q.2)⁻¹ * (q.1⁻¹ * p.1))
      simpa only [entry,mul_inv_rev,inv_inv,mul_assoc] using h.forward
  by_cases e : (p.1⁻¹ * q.1).toWord = []
  · simp [e]
  exact IsReduced.append_overlap (L₁ := [(p.2,true)]) a b e

lemma Minimal.spelling {p : Factor n} {w : List (Factor n)} (h : Minimal (p :: w)) :
    ∃ z, IsReduced ((p.2,true) :: z) ∧
      mk ((p.2,true) :: z) = p.1⁻¹ * ((p :: w).map entry).prod ∧
      w.length ≤ z.length ∧ (z.length = w.length → ∀ q ∈ p :: w, q.1 = 1) := by
  induction w generalizing p with
  | nil =>
    refine ⟨(p.1⁻¹).toWord,flank_right h.neg,?_,Nat.zero_le _,?_⟩
    · change mk ([(p.2,true)] ++ (p.1⁻¹).toWord) = _
      rw [← mul_mk,mk_toWord]
      change of p.2 * p.1⁻¹ = _
      simp [entry,mul_assoc]
    · intro e
      have k : p.1 = 1 := by
        apply FreeGroup.norm_eq_zero.mp
        rw [← norm_inv_eq]
        exact e
      simpa using k
  | cons q w ih =>
    obtain ⟨z,hz,ez,le,eq⟩ := ih h.tail
    let d := p.1⁻¹ * q.1
    refine ⟨d.toWord ++ (q.2,true) :: z,?_,?_,?_,?_⟩
    · have hr := IsReduced.append_overlap (L₁ := (p.2,true) :: d.toWord)
        (L₂ := [(q.2,true)]) (L₃ := z) h.middle hz (by simp)
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hr
    · change mk ([(p.2,true)] ++ (d.toWord ++ (q.2,true) :: z)) = _
      rw [← mul_mk,← mul_mk,mk_toWord,ez]
      change of p.2 * (d * _) = _
      rw [List.map_cons,List.prod_cons]
      simp [d,entry,mul_assoc]
    · rw [List.length_append,List.length_cons,List.length_cons]
      omega
    · intro e
      rw [List.length_append,List.length_cons,List.length_cons] at e
      have hd : d = 1 := toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp (by omega))
      have he := eq (by omega)
      have hp : p.1 = 1 := (inv_mul_eq_one.mp hd).trans (he q List.mem_cons_self)
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hp
      exact he r hr

lemma Minimal.atoms {w : List (Factor n)} (h : Minimal w)
    (he : FreeGroup.norm (w.map entry).prod = w.length) :
    ∀ x ∈ w.map entry, Atom x := by
  cases w with
  | nil => simp
  | cons p w =>
    obtain ⟨z,hz,ez,le,eq⟩ := h.spelling
    have hr := (flank_left h.pos).append_overlap (L₃ := z) hz (by simp)
    have e : mk (p.1.toWord ++ [(p.2,true)] ++ z) = ((p :: w).map entry).prod := by
      rw [List.append_assoc,← mul_mk,mk_toWord]
      change p.1 * mk ((p.2,true) :: z) = _
      rw [ez,mul_inv_cancel_left]
    have f := red_len hr e
    rw [he,List.length_append,List.length_append,List.length_cons,List.length_cons,
      List.length_nil] at f
    have g := eq (by omega)
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact ⟨q.2,by simp [entry,g q hq]⟩

lemma positive {s : List (Label n)} (hs : ∀ x ∈ s, Atom x) :
    FreeGroup.norm s.prod = s.length ∧ s.prod.toWord.map (fun c => of c.1) = s ∧
      ∀ c ∈ s.prod.toWord, c.2 = true := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨i,rfl⟩ := hs x List.mem_cons_self
    obtain ⟨hn,he,hp⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hr : IsReduced ((i,true) :: s.prod.toWord) := by
      apply red_cons
      intro z e
      have k := hp (opposite (i,true)) (by rw [e]; exact List.mem_cons_self)
      contradiction
    have hw : (of i :: s).prod.toWord = (i,true) :: s.prod.toWord := by
      rw [List.prod_cons,toWord_mul,toWord_of]
      exact hr.reduce_eq
    unfold FreeGroup.norm at hn ⊢
    rw [hw]
    simp only [List.length_cons,List.map_cons,hn,he,true_and]
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · rfl
    exact hp c hc

end Shortening

lemma factorization : Factorization := by
  intro n s t hs ht hl he
  obtain ⟨w,hw,hm⟩ := Shortening.Minimal.exists_walk ht
  obtain ⟨hn,es,_⟩ := Shortening.positive hs
  have k := hw.length_eq
  rw [List.length_map] at k
  have ha := hm.atoms (by rw [hw.prod_eq,← he,hn,hl,k])
  have ew := (Shortening.positive ha).2.1
  rw [hw.prod_eq,← he,es] at ew
  rw [ew]
  exact hw.flip

namespace Strand

variable {n i j : ℕ} {u v : Word}

noncomputable def shift (n i : ℕ) : Braid :=
  if i < n then shift n (i+1) * regular i else 1
termination_by n - i
decreasing_by omega

noncomputable def twist (n i : ℕ) : Braid :=
  shift n i * regular i * (shift n (i+1))⁻¹

noncomputable def cable (n : ℕ) : Label n →* Braid :=
  FreeGroup.lift fun i => twist n i.val

lemma reg_one (i : ℕ) : val [i] = regular i := by simp [val,product]

lemma reg_far (h : i+1 < j) : regular j * regular i = regular i * regular j := by
  simpa [val,product] using (far h []).vals

lemma reg_near (i : ℕ) :
    regular (i+1) * regular i * regular (i+1) = regular i * regular (i+1) * regular i := by
  simpa [val,product,mul_assoc] using (near i).vals

lemma shift_top (n : ℕ) : shift n n = 1 := by rw [shift,if_neg (by omega)]

lemma shift_down (h : i < n) : shift n (i+1) * regular i = shift n i := by
  symm
  rw [shift,if_pos h]

lemma shift_up (n i : ℕ) : shift n i * regular i = twist n i * shift n (i+1) := by
  rw [twist,inv_mul_cancel_right]

lemma shift_left {n i j : ℕ} (h : j+1 < i) (hi : i ≤ n) :
    shift n i * regular j = regular j * shift n i := by
  by_cases e : i = n
  · subst i
    rw [shift_top,one_mul,mul_one]
  have k := shift_left (n := n) (i := i+1) (j := j) (by omega) (by omega)
  rw [← shift_down (show i < n by omega),mul_assoc,reg_far h,← mul_assoc,k,mul_assoc]
termination_by n - i
decreasing_by omega

lemma shift_right {n i j : ℕ} (h : i ≤ j) (hj : j+1 < n) :
    shift n i * regular (j+1) = regular j * shift n i := by
  by_cases e : i = j
  · subst i
    rw [← shift_down (show j < n by omega),← shift_down hj]
    calc
      _ = shift n (j+2) * (regular (j+1) * regular j * regular (j+1)) := by
        simp only [mul_assoc]
      _ = _ := by
        rw [reg_near,← mul_assoc,← mul_assoc,shift_left (n := n) (i := j+2) (j := j) (by omega) (by omega)]
        simp only [mul_assoc]
  have k := shift_right (n := n) (i := i+1) (j := j) (by omega) hj
  rw [← shift_down (show i < n by omega),mul_assoc,
    ← reg_far (show i+1 < j+1 by omega),← mul_assoc,k,mul_assoc]
termination_by j - i
decreasing_by omega

lemma twist_first (hj : j+1 < n) :
    regular j * twist n j = twist n (j+1) * regular j := by
  have a := congrArg (fun x => shift n (j+1) * x) (reg_near j)
  simp only [← mul_assoc] at a
  rw [shift_up n (j+1),mul_assoc _ _ (regular j),
    shift_left (j := j) (i := j+2) (by omega) (by omega),
    ← mul_assoc,mul_assoc _ (shift n (j+2)),shift_down hj,
    shift_down (show j < n by omega),shift_right (le_refl j) hj,
    mul_assoc (regular j),shift_up,← mul_assoc] at a
  exact (mul_right_cancel a).symm

lemma twist_second (hj : j+1 < n) :
    regular j * twist n (j+1) =
      (twist n (j+1))⁻¹ * twist n j * twist n (j+1) * regular j := by
  have a := congrArg (fun x => shift n j * x) (reg_near j)
  simp only [← mul_assoc] at a
  rw [shift_right (le_refl j) hj,mul_assoc (regular j),shift_up,
    ← mul_assoc,mul_assoc _ (shift n (j+1)),shift_up n (j+1),← mul_assoc,
    twist_first hj,mul_assoc _ (shift n (j+1)),shift_up n (j+1),
    ← mul_assoc,mul_assoc _ (shift n (j+2)),
    shift_left (n := n) (i := j+2) (j := j) (by omega) (by omega),← mul_assoc] at a
  have b := mul_right_cancel a
  calc
    _ = (twist n (j+1))⁻¹ * (twist n (j+1) * regular j * twist n (j+1)) := by
      simp [mul_assoc]
    _ = _ := by rw [b]; simp only [mul_assoc]

lemma twist_commute {k : ℕ}
    (h₁ : shift n i * regular k = regular j * shift n i)
    (h₂ : shift n (i+1) * regular k = regular j * shift n (i+1))
    (e : regular i * regular k = regular k * regular i) :
    regular j * twist n i = twist n i * regular j := by
  apply mul_right_cancel (b := shift n (i+1))
  rw [mul_assoc,← shift_up,← mul_assoc,← h₁,mul_assoc,← e,← mul_assoc,
    shift_up,mul_assoc,h₂,mul_assoc]

lemma twist_far (hi : i < n) (hj : j+1 < n) (h : i ≠ j) (k : i ≠ j+1) :
    regular j * twist n i = twist n i * regular j := by
  by_cases e : i < j
  · exact twist_commute (shift_right (by omega) hj) (shift_right (by omega) hj)
      (reg_far (by omega)).symm
  exact twist_commute (k := j) (shift_left (by omega) (by omega))
    (shift_left (by omega) (by omega)) (reg_far (by omega))

variable {k : ℕ} {b : Braid} {w : List (Label n)}

def Aligned (b : Braid) : ℕ → List (Label n) → Prop
  | _, [] => True
  | k, x :: t => cable n x * b = b * twist n k ∧ Aligned b (k+1) t

lemma aligned_ofFn {m : ℕ} (f : Fin m → Fin n)
    (hf : ∀ i, (f i).val = k + i.val) :
    Aligned 1 k (List.ofFn fun i => FreeGroup.of (f i)) := by
  induction m generalizing k with
  | zero => simp [Aligned]
  | succ m ih =>
    rw [List.ofFn_succ,Aligned]
    refine ⟨?_,ih (fun i => f i.succ) ?_⟩
    · simp [cable,hf]
    · intro i
      rw [hf]
      simp only [Fin.val_succ]
      omega

lemma aligned_far {x : Label n} (hx : cable n x * b = b * twist n k)
    (hk : k < n) (hj : j+1 < n) (h : k ≠ j) (g : k ≠ j+1) :
    cable n x * (b * regular j) = b * regular j * twist n k := by
  rw [← mul_assoc,hx,mul_assoc,← twist_far hk hj h g,← mul_assoc]

lemma Aligned.after (hw : Aligned b k w) (hk : k + w.length = n)
    (h : j+1 < k) : Aligned (b * regular j) k w := by
  induction w generalizing k with
  | nil => trivial
  | cons x w ih =>
    rw [List.length_cons] at hk
    rw [Aligned] at hw ⊢
    exact ⟨aligned_far hw.1 (by omega) (by omega) (by omega) (by omega),
      ih hw.2 (by omega) (by omega)⟩

lemma aligned_conj {x y : Label n}
    (hx : cable n x * b = b * twist n k)
    (hy : cable n y * b = b * twist n (k+1)) (hk : k+1 < n) :
    cable n (y⁻¹ * x * y) * (b * regular k) = b * regular k * twist n (k+1) := by
  have he : (cable n y)⁻¹ * b = b * (twist n (k+1))⁻¹ := by
    apply mul_left_cancel (a := cable n y)
    rw [mul_inv_cancel_left,← mul_assoc,hy,mul_inv_cancel_right]
  calc
    _ = b * ((twist n (k+1))⁻¹ * twist n k * twist n (k+1) * regular k) := by
      rw [map_mul,map_mul,map_inv,← mul_assoc,mul_assoc _ (cable n y),hy,
        ← mul_assoc,mul_assoc _ (cable n x),hx,← mul_assoc,he]
      simp only [mul_assoc]
    _ = _ := by rw [← twist_second hk,mul_assoc]

lemma Aligned.swap (hw : Aligned b k w) (hk : k + w.length = n)
    (hi : valid w.length i) :
    Aligned (b * regular (k+i)) k (swapAt hzF hzG i w) := by
  unfold valid at hi
  induction i generalizing k w with
  | zero =>
    match w with
    | [] | [_] => simp at hi
    | x :: y :: w =>
      simp only [List.length_cons] at hk
      rw [Aligned,Aligned] at hw
      rw [Nat.add_zero,swapAt,Aligned,Aligned]
      refine ⟨?_,aligned_conj hw.1 hw.2.1 (by omega),hw.2.2.after (by omega) (by omega)⟩
      change cable n y * (b * regular k) = _
      rw [← mul_assoc,hw.2.1,mul_assoc,← twist_first (show k+1 < n by omega),← mul_assoc]
  | succ i ih =>
    cases w with
    | nil => simp at hi
    | cons x w =>
      rw [List.length_cons] at hk hi
      rw [Aligned] at hw
      rw [swapAt,Aligned,show k + (i+1) = k+1+i by omega]
      exact ⟨aligned_far hw.1 (by omega) (by omega) (by omega) (by omega),
        ih hw.2 (by omega) (by omega)⟩

lemma aligned_row (hu : UsesOnly (valid n) u) : Aligned (val u) 0 (row n u) := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [val_nil]
    exact aligned_ofFn (fun i : Fin n => i) (by simp)
  | append_singleton u i ih =>
    rw [uses_append] at hu
    have hi : valid n i := hu.2 i List.mem_cons_self
    rw [val_append,reg_one,row_last]
    simpa only [zero_add] using (ih hu.1).swap (i := i) (by simp [row_length])
      (by rw [row_length]; exact hi)

lemma Aligned.at_entry {l r : List (Label n)} {x : Label n}
    (h : Aligned b k (l ++ x :: r)) :
    cable n x * b = b * twist n (k + l.length) := by
  induction l generalizing k with
  | nil => exact (show _ ∧ _ from h).1
  | cons y l ih =>
    rw [List.cons_append,Aligned] at h
    rw [List.length_cons,show k + (l.length + 1) = k+1+l.length by omega]
    exact ih h.2

lemma cable_row {l r : List (Label n)} {x : Label n} (hu : UsesOnly (valid n) u)
    (e : row n u = l ++ x :: r) :
    cable n x * val u = val u * twist n l.length := by
  have h := aligned_row hu
  rw [e] at h
  simpa only [zero_add] using h.at_entry

def forget (n : ℕ) : Label (n+1) →* Label n :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

def mark (n : ℕ) (a : Label (n+1)) : Label (n+1) :=
  a⁻¹ * FreeGroup.of (Fin.last n) * a

def Trace (n : ℕ) (u : Word) : Prop :=
  ∃ (l r : List (Label (n+1))) (a : Label (n+1)) (d : Word),
    UsesOnly (valid n) d ∧ row (n+1) u = l ++ mark n a :: r ∧
    row n d = l.map (forget n) ++ r.map (forget n) ∧
    val u = cable n (forget n a) * val d * shift n l.length

lemma forget_last (n : ℕ) : forget n (FreeGroup.of (Fin.last n)) = 1 := by
  simp [forget]

lemma forget_mark (n : ℕ) (a : Label (n+1)) : forget n (mark n a) = 1 := by
  simp [mark,forget_last]

lemma trace_nil (n : ℕ) : Trace n [] := by
  let l := List.ofFn (fun i : Fin n => FreeGroup.of i.castSucc)
  refine ⟨l,[],1,[],UsesOnly.nil _,?_,?_,?_⟩
  · unfold row
    rw [run,List.ofFn_succ',List.concat_eq_append]
    simp [l,mark]
  · have h : (forget n) ∘ (fun i : Fin n => FreeGroup.of i.castSucc) = FreeGroup.of := by
      funext i
      simp [forget]
    rw [List.map_nil,List.append_nil]
    unfold l
    rw [List.map_ofFn,h]
    rfl
  · simp [l,shift_top]

lemma forget_swap (j : ℕ) (t : List (Label (n+1))) :
    (swapAt hzF hzG j t).map (forget n) = swapAt hzF hzG j (t.map (forget n)) :=
  swap_natural _ _ hzF hzG (forget n) (by intros; rfl) (by intros; simp [hzG]) j t

section Step

variable {d : Word} {l r : List (Label (n+1))} {a : Label (n+1)}

structure AtMark (n : ℕ) (u d : Word) (l r : List (Label (n+1))) (a : Label (n+1)) :
    Prop where
  bound : UsesOnly (valid n) d
  full : row (n+1) u = l ++ mark n a :: r
  small : row n d = l.map (forget n) ++ r.map (forget n)
  value : val u = cable n (forget n a) * val d * shift n l.length

lemma AtMark.len (h : AtMark n u d l r a) : l.length + r.length = n := by
  simpa only [row_length,List.length_append,List.length_map] using
    (congrArg List.length h.small.symm)

lemma AtMark.before (h : AtMark n u d l r a) (hj : j+1 < l.length) :
    Trace n (u ++ [j]) := by
  have hl := h.len
  have hv : valid n j := by unfold valid; omega
  refine ⟨swapAt hzF hzG j l,r,a,d ++ [j],uses_append.mpr ⟨h.bound,by simp [UsesOnly,hv]⟩,
    ?_,?_,?_⟩
  · rw [row_last,h.full,swap_left _ _ _ _ _ hj]
  · rw [row_last,h.small,swap_left _ _ _ _ _ (by unfold valid; rw [List.length_map]; exact hj),
      forget_swap]
  · rw [val_append,h.value,val_append,reg_one,swap_length,mul_assoc _ (shift n l.length),
      shift_left hj (by omega)]
    simp only [mul_assoc]

lemma AtMark.beyond (h : AtMark n u d l r a) (hj : l.length ≤ j) (hv : valid n j) :
    Trace n (u ++ [j+1]) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = l.length + k := ⟨j-l.length,by omega⟩
  refine ⟨l,swapAt hzF hzG k r,a,d ++ [l.length+k],
    uses_append.mpr ⟨h.bound,by simp [UsesOnly,hv]⟩,?_,?_,?_⟩
  · rw [row_last,h.full,Nat.add_assoc,swap_offset,swapAt]
  · rw [row_last,h.small,forget_swap]
    simpa only [List.length_map] using swap_offset hzF hzG (l.map (forget n)) (r.map (forget n)) k
  · rw [val_append,h.value,val_append,reg_one,reg_one,mul_assoc _ (shift n l.length),
      shift_right hj hv]
    simp only [mul_assoc]

lemma AtMark.down {x : Label (n+1)} (h : AtMark n u d (l ++ [x]) r a) :
    Trace n (u ++ [l.length]) := by
  have hl := h.len
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  refine ⟨l,(mark n a)⁻¹ * x * mark n a :: r,a,d,h.bound,?_,?_,?_⟩
  · rw [row_last,h.full,List.append_assoc,List.singleton_append,swap_pair]
  · simp [h.small,forget_mark]
  · rw [val_append,h.value,reg_one,List.length_append,List.length_singleton,mul_assoc,
      shift_down (show l.length < n by omega)]

lemma AtMark.up {x : Label (n+1)} (h : AtMark n u d l (x :: r) a) :
    Trace n (u ++ [l.length]) := by
  refine ⟨l ++ [x],r,a*x,d,h.bound,?_,?_,?_⟩
  · rw [row_last,h.full,swap_pair,List.append_assoc,List.singleton_append]
    simp [mark,mul_assoc]
  · simp [h.small]
  · have k := cable_row (l := l.map (forget n)) (x := forget n x) (r := r.map (forget n))
      h.bound (by rw [h.small,List.map_cons])
    rw [List.length_map] at k
    rw [val_append,h.value,reg_one,List.length_append,List.length_singleton,map_mul,map_mul,
      mul_assoc _ (shift n l.length),shift_up]
    calc
      _ = cable n (forget n a) * (val d * twist n l.length) * shift n (l.length+1) := by
        simp only [mul_assoc]
      _ = _ := by rw [← k]; simp only [mul_assoc]

lemma AtMark.next (h : AtMark n u d l r a) (hj : valid (n+1) j) :
    Trace n (u ++ [j]) := by
  have hl := h.len
  unfold valid at hj
  by_cases e : j+1 < l.length
  · exact h.before e
  by_cases f : j+1 = l.length
  · rcases List.eq_nil_or_concat' l with rfl|⟨t,x,rfl⟩
    · simp at f
    simp only [List.length_append,List.length_cons,List.length_nil] at f
    rw [show j = t.length by omega]
    exact h.down
  by_cases g : j = l.length
  · subst j
    cases r with
    | nil => simp at hl; omega
    | cons x r => exact h.up
  cases j with
  | zero => omega
  | succ j => exact h.beyond (by omega) (by unfold valid; omega)

end Step

lemma trace_word (hu : UsesOnly (valid (n+1)) u) : Trace n u := by
  induction u using List.reverseRecOn with
  | nil => exact trace_nil _
  | append_singleton u j ih =>
    rw [uses_append] at hu
    obtain ⟨l,r,a,d,hd,hf,hs,hv⟩ := ih hu.1
    have h : AtMark n u d l r a := ⟨hd,hf,hs,hv⟩
    exact h.next (hu.2 j List.mem_cons_self)

lemma mark_absent {l r : List (Label (n+1))} {d : Word}
    (h : row n d = l.map (forget n) ++ r.map (forget n)) (a : Label (n+1)) :
    mark n a ∉ l ∧ mark n a ∉ r := by
  have h₀ : mark n a ∉ l ++ r := by
    intro e
    have hm : forget n (mark n a) ∈ row n d := by
      rw [h,← List.map_append]
      exact List.mem_map_of_mem e
    have k := congrArg Multiplicative.toAdd (row_unit n d _ hm)
    simp [forget_mark] at k
  simpa using h₀

lemma trace_unique (hu : Trace n u) (hv : Trace n v) (e : row (n+1) u = row (n+1) v)
    (ih : ∀ {a b : Word}, UsesOnly (valid n) a → UsesOnly (valid n) b →
      row n a = row n b → Eqv a b) : Eqv u v := by
  obtain ⟨l,r,a,d,hd,eu,hu,fu⟩ := hu
  obtain ⟨s,t,b,f,hf,ev,hv,fv⟩ := hv
  rw [eu,ev] at e
  obtain ⟨hl,hr⟩ := mark_absent hu b
  obtain ⟨rfl,g,rfl⟩ := (List.append_cons_inj_of_notMem hl hr).mp e
  have h₁ := (ih hd hf (hu.trans hv.symm)).vals
  have h₂ : forget n a = forget n b :=
    Shortening.central_image (forget n) (forget_last n) g
  exact val_eq.mp (by rw [fu,fv,h₁,h₂])

end Strand

lemma row_faithful : RowFaithful := by
  intro n
  induction n with
  | zero =>
    have h : ∀ w, UsesOnly (valid 0) w → w = [] := by
      intro w hw
      cases w with
      | nil => rfl
      | cons i w =>
        have k := hw i List.mem_cons_self
        unfold valid at k
        omega
    intro u v hu hv _
    rw [h u hu,h v hv]
    exact .refl _
  | succ n ih =>
    intro u v hu hv e
    exact Strand.trace_unique (Strand.trace_word hu) (Strand.trace_word hv) e ih

lemma fix_cuts : FixCuts := by
  exact fixed_of_blocks row_faithful factorization

lemma signed_insertion : SignedInsertion := by
  exact signed_of_fixed fix_cuts

lemma insert_cuts : InsertCuts := by
  exact realize signed_insertion

lemma braid_stable (f g : X → X → X) (_h : IsYangBaxter f g)
    (w : Route I X) (hw : Independent w) : Stable f g w := by
  exact from_fixed fix_cuts f g w hw

lemma braid_splice (f g : X → X → X) (h : IsYangBaxter f g)
    (a : FreeGroup I) (w : Route I X) (hw : Independent w) :
    Splices a (Orbit f g w) := by
  exact stable_splice h a w (braid_stable f g h w hw)

lemma braid_segment (f g : X → X → X) (h : IsYangBaxter f g)
    (a : FreeGroup I) (w : Route I X) (hw : Independent w) :
    Generated f g (segments a (Orbit f g w)) := by
  exact stable_segment h a w hw (braid_stable f g h w hw)

lemma braid_member (f g : X → X → X) (h : IsYangBaxter f g)
    (a : FreeGroup I) (w : Route I X) (hw : Independent w) :
    let P := segments a (Orbit f g w)
    ∀ b c z, reaches P b c → P z [] → b⁻¹ * z ∈ sectionGroup P b c →
      reaches P b z ∧ reaches P z c := by
  exact from_insert insert_cuts fix_cuts f g h a w hw

lemma braid_restrict (f g : X → X → X) (h : IsYangBaxter f g)
    (a : FreeGroup I) (l r : Route I X) (hw : Independent (l ++ r)) :
    let P := segments a (Orbit f g (l ++ r))
    let o := lastPt a l
    ∀ b c s t, between P b o = Orbit f g s → between P o c = Orbit f g t →
      between P b c = Orbit f g (s ++ t) := by
  exact stable_restrict h a l r (braid_stable f g h (l ++ r) hw)

lemma braid_split (f g : X → X → X) (h : IsYangBaxter f g)
    (a : FreeGroup I) (l r : Route I X) (hw : Independent (l ++ r)) :
    let P := segments a (Orbit f g (l ++ r))
    let o := lastPt a l
    between P a o = Orbit f g l ∧ between P o (lastPt o r) = Orbit f g r := by
  exact stable_split h a l r (braid_stable f g h (l ++ r) hw)

end Minimality

lemma braid_charts (I X : Type) (f g : X → X → X) (h : IsYangBaxter f g) :
    ChartLaws I X f g := by
  exact ⟨fun a w hw => coherent_chart f g a w (braid_splice f g h a w hw)
    (braid_segment f g h a w hw), braid_member f g h, braid_restrict f g h, braid_split f g h⟩

def crossing (f g : X → X → X) (P Q : Paths I X) (o : FreeGroup I) : Paths I X :=
  fun a w => ∃ b l r, between P a o = Orbit f g l ∧ between Q o b = Orbit f g r ∧
    Orbit f g (l ++ r) w

def bridge (f g : X → X → X) (P Q : Paths I X) (o : FreeGroup I) : Paths I X :=
  fun a w => P a w ∨ Q a w ∨ crossing f g P Q o a w ∨ crossing f g Q P o a w

def allSegments (F : Paths I X) : Paths I X := fun a w => ∃ b, segments b (F b) a w

def FullSplice (F : Paths I X) : Prop :=
  ∀ a l r b u v, F a (l ++ r) → F b (u ++ v) → lastPt a l = lastPt b u → F a (l ++ v)

structure Links (P : Paths I X) : Prop where
  incoming : ∀ a b z, reaches P a z → reaches P b z →
    linked P (fun x => reaches P x z ∧
      sectionGroup P a z ⊓ sectionGroup P b z ≤ sectionGroup P x z) a b
  outgoing : ∀ a b z, reaches P z a → reaches P z b →
    linked P (fun x => reaches P z x ∧
      sectionGroup P z a ⊓ sectionGroup P z b ≤ sectionGroup P z x) a b

structure Meeting (f g : X → X → X) (S T : Finset I) (P Q : Paths I X)
    (o : FreeGroup I) : Prop where
  dis : Disjoint S T
  hp : Coherent f g P
  hq : Coherent f g Q
  sp : uses S P
  sq : uses T Q
  po : P o []
  qo : Q o []

section AllSegments

variable {F : Paths I X} {a b c d : FreeGroup I} {l r u v : Route I X}

lemma FullSplice.concat (hs : FullSplice F) : CanConcat (allSegments F) := by
  rintro x w v ⟨a,l,r,rfl,h⟩ ⟨b,s,t,he,k⟩
  have h' := hs a (l ++ w) r b s (v ++ t) h (by simpa [List.append_assoc] using k)
    ((lastPt_append a l w).trans he.symm)
  exact ⟨a,l,t,rfl,by simpa [List.append_assoc] using h'⟩

lemma FullSplice.replace (hs : FullSplice F) (h : F a (l ++ u ++ r))
    (k : between (allSegments F) (lastPt a l) (lastPt (lastPt a l) u) v) :
    F a (l ++ v ++ r) := by
  obtain ⟨⟨b,s,t,he,hv⟩,eq⟩ := k
  have h₁ := hs a l (u ++ r) b s (v ++ t) (by simpa [List.append_assoc] using h)
    (by simpa [List.append_assoc] using hv) he.symm
  apply hs a (l ++ v) t a (l ++ u) r _ h
  · rw [lastPt_append,lastPt_append,eq]
  · simpa [List.append_assoc] using h₁

lemma FullSplice.interval (hs : FullSplice F) (h : between F a d (l ++ u ++ r))
    (e : lastPt a l = b) (e' : lastPt b u = c) :
    between (allSegments F) b c = between (segments a (between F a d)) b c := by
  subst b c
  funext v
  apply propext
  constructor
  · intro hv
    refine ⟨⟨l,r,rfl,hs.replace h.1 hv,?_⟩,hv.2⟩
    rw [lastPt_append,lastPt_append,hv.2,← lastPt_append,← lastPt_append]
    simpa [List.append_assoc] using h.2
  · rintro ⟨⟨p,q,hp,hq⟩,he⟩
    exact ⟨⟨a,p,q,hp,hq.1⟩,he⟩

lemma FullSplice.generated {f g : X → X → X} (hs : FullSplice F)
    (laws : ChartLaws I X f g) (hg : Generated f g F) : Generated f g (allSegments F) := by
  rintro b c ⟨u,⟨a,l,r,hb,h⟩,hc⟩
  let d := lastPt a (l ++ u ++ r)
  have h₀ : between F a d (l ++ u ++ r) := ⟨h,rfl⟩
  obtain ⟨w,hw,e⟩ := hg a d ⟨_,h₀⟩
  have eq := hs.interval h₀ hb hc
  rw [e] at eq h₀
  rw [eq]
  exact (laws.segment a w hw).generated b c ⟨u,⟨l,r,hb,h₀⟩,hc⟩

lemma bridge_coherent (f g : X → X → X) (laws : ChartLaws I X f g)
    {F : Paths I X} (hg : Generated f g F) (hs : FullSplice F) (hl : Links (allSegments F)) :
    Coherent f g (allSegments F) := by
  refine ⟨?_,hs.concat,hs.generated laws hg,hl.incoming,hl.outgoing⟩
  rintro a l w r ⟨b,h⟩
  exact ⟨b,segments.subpath b (F b) a l w r h⟩

end AllSegments

section Support

variable {P Q : Paths I X} {S T : Finset I} {o a b : FreeGroup I}
  {f g : X → X → X} {u v w : Route I X} {K : Subgroup (FreeGroup I)}

lemma span_last (a : FreeGroup I) (w : Route I X) (hw : spanOf w ≤ K) :
    a⁻¹ * lastPt a w ∈ K := by
  induction w generalizing a with
  | nil => simp [lastPt]
  | cons p w ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,h⟩ := span_cons_iff.mp hw
    simpa [lastPt] using K.mul_mem hx (ih 1 h)

lemma uses.span (sp : uses S P) (hp : Coherent f g P) (hw : P a w) :
    spanOf w ≤ alphabet S := by
  induction w generalizing a with
  | nil => simp [spanOf]
  | cons p w ih =>
    obtain ⟨x,y⟩ := p
    have h : P a [(x,y)] := by simpa [lastPt] using hp.subpath a [] [(x,y)] w hw
    apply span_cons_iff.mpr
    refine ⟨?_,ih (hp.subpath a [(x,y)] w [] (by simpa using hw))⟩
    simpa [lastPt,alphabet] using sp a _ a _ h h

def withinFactor (o : FreeGroup I) (K : Subgroup (FreeGroup I)) (P : Paths I X) : Prop :=
  ∀ a w, P a w → o⁻¹ * a ∈ K ∧ spanOf w ≤ K

lemma uses.within (sp : uses S P) (hp : Coherent f g P) (po : P o [])
    (hs : alphabet S ≤ K) : withinFactor o K P := by
  intro a w hw
  have h : P a [] := by simpa [lastPt] using hp.subpath a [] [] w hw
  exact ⟨hs (by simpa [alphabet,lastPt] using sp o [] a [] po h), (sp.span hp hw).trans hs⟩

lemma withinFactor.cross (hp : withinFactor o K P) (hq : withinFactor o K Q) :
    withinFactor o K (crossing f g P Q o) := by
  rintro a w ⟨b,l,r,hl,hr,h⟩
  have h1 : between P a o l := by rw [hl]; exact Orbit.start
  have h2 : between Q o b r := by rw [hr]; exact Orbit.start
  refine ⟨(hp _ _ h1.1).1,?_⟩
  rw [h.span_eq,span_append]
  exact sup_le (hp _ _ h1.1).2 (hq _ _ h2.1).2

lemma withinFactor.segments (hp : withinFactor o K P) : withinFactor o K (allSegments P) := by
  rintro a w ⟨b,l,r,rfl,h⟩
  obtain ⟨hb,hl⟩ := hp _ _ h
  rw [span_append,span_append,sup_le_iff,sup_le_iff] at hl
  exact ⟨by simpa [mul_assoc] using K.mul_mem hb (span_last b l hl.1.1),hl.1.2⟩

lemma bridge_uses (f g : X → X → X) {S T : Finset I} {P Q : Paths I X}
    {o : FreeGroup I} (m : Meeting f g S T P Q o) :
    ∀ a w b v, allSegments (bridge f g P Q o) a w → allSegments (bridge f g P Q o) b v →
      a⁻¹ * lastPt b v ∈ Subgroup.closure (FreeGroup.of '' ((S : Set I) ∪ T)) := by
  rw [Set.image_union,Subgroup.closure_union]
  let H := alphabet S ⊔ alphabet T
  have p : withinFactor o H P := m.sp.within m.hp m.po le_sup_left
  have q : withinFactor o H Q := m.sq.within m.hq m.qo le_sup_right
  have z : withinFactor o H (bridge f g P Q o) := by
    rintro a w (h|h|h|h)
    · exact p a w h
    · exact q a w h
    · exact p.cross q a w h
    · exact q.cross p a w h
  intro a w b v ha hb
  have hx := (z.segments a w ha).1
  obtain ⟨hy,hv⟩ := z.segments b v hb
  change a⁻¹ * lastPt b v ∈ H
  have hy' : o⁻¹ * lastPt b v ∈ H := by simpa [mul_assoc] using H.mul_mem hy (span_last b v hv)
  simpa [mul_assoc] using H.mul_mem (H.inv_mem hx) hy'

end Support

section BridgeGeneration

variable {P Q : Paths I X} {S T : Finset I} {o a b : FreeGroup I}
  {f g : X → X → X} {u v w l r : Route I X}

lemma between.vertices (h : between P a b w) (hp : Coherent f g P) :
    P a [] ∧ P b [] := by
  constructor
  · simpa [lastPt] using hp.subpath a [] [] w h.1
  · rw [← h.2]
    exact hp.subpath a w [] [] (by simpa using h.1)

lemma between.loop (h : between P a a w) (hp : Coherent f g P) : w = [] := by
  obtain ⟨u,_,e⟩ := hp.generated a a ⟨w,h⟩
  have k : between P a a [] := ⟨(h.vertices hp).1,lastPt_nil a⟩
  rw [e] at h k
  exact List.length_eq_zero_iff.mp (h.length_eq.symm.trans k.length_eq)

lemma between.initial (h : between P a b = Orbit f g w) : between P a b w := by
  rw [h]
  exact Orbit.start

lemma Meeting.symm (m : Meeting f g S T P Q o) : Meeting f g T S Q P o :=
  ⟨m.dis.symm,m.hq,m.hp,m.sq,m.sp,m.qo,m.po⟩

lemma Meeting.only (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (p : P a []) (q : Q a []) : a = o := by
  have e := hi m.dis (L := alphabet S) (L' := ⊥) (R := ⊥) (R' := alphabet T)
    le_rfl bot_le bot_le le_rfl
  simp only [sup_bot_eq,bot_sup_eq,inf_bot_eq,bot_inf_eq] at e
  have h : a⁻¹ * o ∈ alphabet S ⊓ alphabet T :=
    ⟨by simpa [alphabet,lastPt] using m.sp a [] o [] p m.po,
     by simpa [alphabet,lastPt] using m.sq a [] o [] q m.qo⟩
  rw [e,Subgroup.mem_bot,inv_mul_eq_one] at h
  exact h

lemma bridge_symm (f g : X → X → X) (P Q : Paths I X) (o : FreeGroup I) :
    bridge f g P Q o = bridge f g Q P o := by
  funext a w
  unfold bridge
  apply propext
  tauto

lemma crossing.unpack (h : crossing f g P Q o a w) (e : lastPt a w = b) :
    ∃ l r, between P a o = Orbit f g l ∧ between Q o b = Orbit f g r ∧
      Orbit f g (l ++ r) w := by
  obtain ⟨c,l,r,hl,hr,k⟩ := h
  rw [k.end_eq,lastPt_append,(between.initial hl).2,(between.initial hr).2] at e
  subst c
  exact ⟨l,r,hl,hr,k⟩

lemma Meeting.at_start (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : Q a []) (h : crossing f g P Q o a w) (e : lastPt a w = b) :
    between Q a b w := by
  obtain ⟨l,r,hl,hr,k⟩ := h.unpack e
  have h1 := between.initial hl
  obtain rfl := m.only hi (h1.vertices m.hp).1 ha
  rw [h1.loop m.hp,List.nil_append] at k
  rw [hr]
  exact k

lemma Meeting.at_end (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hb : P b []) (h : crossing f g P Q o a w) (e : lastPt a w = b) :
    between P a b w := by
  obtain ⟨l,r,hl,hr,k⟩ := h.unpack e
  have h2 := between.initial hr
  obtain rfl := m.only hi hb (h2.vertices m.hq).2
  rw [h2.loop m.hq,List.append_nil] at k
  rw [hl]
  exact k

lemma Meeting.same (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : P a []) (hb : P b []) :
    between (bridge f g P Q o) a b = between P a b := by
  funext w
  apply propext
  constructor
  · rintro ⟨h,e⟩
    rcases h with h|h|h|h
    · exact ⟨h,e⟩
    · have k : between Q a b w := ⟨h,e⟩
      obtain ⟨p,q⟩ := k.vertices m.hq
      have he := (m.only hi ha p).trans (m.only hi hb q).symm
      rw [← he] at k ⊢
      rw [k.loop m.hq]
      exact ⟨ha,lastPt_nil _⟩
    · exact m.at_end hi hb h e
    · exact m.symm.at_start hi ha h e
  · exact fun h => ⟨Or.inl h.1,h.2⟩

lemma Meeting.mixed (m : Meeting f g S T P Q o)
    (ha : ¬ Q a []) (hb : ¬ P b []) (hl : between P a o = Orbit f g l)
    (hr : between Q o b = Orbit f g r) :
    between (bridge f g P Q o) a b = Orbit f g (l ++ r) := by
  funext w
  apply propext
  constructor
  · rintro ⟨h,e⟩
    rcases h with h|h|h|h
    · exact (hb ((between.vertices ⟨h,e⟩ m.hp).2)).elim
    · exact (ha ((between.vertices ⟨h,e⟩ m.hq).1)).elim
    · obtain ⟨u,v,hu,hv,k⟩ := h.unpack e
      have hlu := between.initial hu
      have hrv := between.initial hv
      rw [hl] at hlu
      rw [hr] at hrv
      exact (hlu.append hrv).trans k
    · obtain ⟨u,v,hu,_,_⟩ := h.unpack e
      exact (ha ((between.initial hu).vertices m.hq).1).elim
  · intro h
    refine ⟨Or.inr (Or.inr (Or.inl ⟨b,l,r,hl,hr,h⟩)),?_⟩
    rw [h.end_eq,lastPt_append,(between.initial hl).2,(between.initial hr).2]

def HasGenerator (f g : X → X → X) (P : Paths I X) (a b : FreeGroup I) : Prop :=
  ∃ w, Independent w ∧ between P a b = Orbit f g w

lemma Meeting.old_gen (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (p : P a []) (q : P b []) (h : reaches (bridge f g P Q o) a b) :
    HasGenerator f g (bridge f g P Q o) a b := by
  unfold reaches at h
  unfold HasGenerator
  rw [m.same hi p q] at h ⊢
  exact m.hp.generated a b h

lemma Meeting.cross_gen (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hf : FreeJoinLaw I X) (h : crossing f g P Q o a w) (e : lastPt a w = b) :
    HasGenerator f g (bridge f g P Q o) a b := by
  have h₀ : reaches (bridge f g P Q o) a b := ⟨w,Or.inr (Or.inr (Or.inl h)),e⟩
  obtain ⟨l,r,hl,hr,_⟩ := h.unpack e
  have hl' := between.initial hl
  have hr' := between.initial hr
  by_cases ha : Q a []
  · rw [bridge_symm] at h₀ ⊢
    exact m.symm.old_gen hi ha (hr'.vertices m.hq).2 h₀
  by_cases hb : P b []
  · exact m.old_gen hi (hl'.vertices m.hp).1 hb h₀
  obtain ⟨u,hu,eu⟩ := m.hp.generated a o ⟨l,hl'⟩
  obtain ⟨v,hv,ev⟩ := m.hq.generated o b ⟨r,hr'⟩
  exact ⟨u ++ v,hf m.dis hu hv (m.sp.span m.hp (between.initial eu).1)
    (m.sq.span m.hq (between.initial ev).1),m.mixed ha hb eu ev⟩

lemma bridge_generated (f g : X → X → X) (_laws : ChartLaws I X f g)
    (hi : InfLaw I) (hf : FreeJoinLaw I X) {S T : Finset I} {P Q : Paths I X}
    {o : FreeGroup I} (m : Meeting f g S T P Q o) :
    Generated f g (bridge f g P Q o) := by
  intro a b h
  obtain ⟨w,hw,e⟩ := h
  rcases hw with p|q|u|v
  · have hp : between P a b w := ⟨p,e⟩
    exact m.old_gen hi (hp.vertices m.hp).1 (hp.vertices m.hp).2 ⟨w,Or.inl p,e⟩
  · rw [bridge_symm]
    have hq : between Q a b w := ⟨q,e⟩
    exact m.symm.old_gen hi (hq.vertices m.hq).1 (hq.vertices m.hq).2 ⟨w,Or.inl q,e⟩
  · exact m.cross_gen hi hf u e
  · rw [bridge_symm]
    exact m.symm.cross_gen hi hf v e

end BridgeGeneration

section OrbitIndependence

variable {f g : X → X → X} {a b c d : FreeGroup I} {P : Paths I X}
    {u v : Route I X} {n : ℕ}

lemma Generated.span (hg : Generated f g P) (h : between P a b u) :
    sectionGroup P a b = spanOf u := by
  obtain ⟨w,_,e⟩ := hg a b ⟨_,h⟩
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) h.span_le
  rintro x ⟨v,hv,hx⟩
  rw [e] at hv h
  change x ∈ spanOf u
  rw [h.span_eq,← hv.span_eq]
  exact hx

lemma Generated.overlap (hg : Generated f g P) (hc : CanConcat P)
    (ho : OverlapLaw I X) (hab : reaches P a b) (hbc : reaches P b c) (hcd : reaches P c d) :
    sectionGroup P a c ⊓ sectionGroup P b d = sectionGroup P b c := by
  obtain ⟨u,hu⟩ := hab
  obtain ⟨v,hv⟩ := hbc
  obtain ⟨w,hw⟩ := hcd
  have h := (hu.concat hv hc).concat hw hc
  obtain ⟨t,ht,e⟩ := hg a d ⟨_,h⟩
  rw [e] at h
  rw [hg.span (hu.concat hv hc),hg.span (hv.concat hw hc),hg.span hv]
  exact ho (h.independent ht)

lemma Coherent.disjoint_at (hp : Coherent f g P) (ho : OverlapLaw I X)
    (hab : reaches P a b) (hbc : reaches P b c) :
    sectionGroup P a b ⊓ sectionGroup P b c = ⊥ := by
  have h : between P b b [] := ⟨(hab.choose_spec.vertices hp).2,lastPt_nil b⟩
  have hg : Generated f g P := hp.generated
  rw [hg.overlap hp.concat ho hab ⟨[],h⟩ hbc,hg.span h]
  simp [spanOf]

end OrbitIndependence

def window (F : Paths I X) (a b : FreeGroup I) := segments a (between F a b)

structure Panel (f g : X → X → X) (P Q F : Paths I X) (o a b : FreeGroup I) : Prop where
  left : reaches P a o
  right : reaches Q o b
  start : P a []
  stop : Q b []
  coh : Coherent f g (window F a b)
  member : ∀ x y z, reaches (window F a b) x y → window F a b z [] →
    x⁻¹ * z ∈ sectionGroup (window F a b) x y →
    reaches (window F a b) x z ∧ reaches (window F a b) z y
  first : between (window F a b) a o = between P a o
  second : between (window F a b) o b = between Q o b
  nested : ∀ c d, reaches P a c → reaches P c o → reaches Q o d → reaches Q d b →
    between (window F a b) c d = between F c d

section PanelConstruction

variable {f g : X → X → X} {S T : Finset I} {P Q F : Paths I X}
    {o a b c d z : FreeGroup I} {l r u v : Route I X}

lemma reaches.self (ha : P a []) : reaches P a a := ⟨[],ha,lastPt_nil a⟩

lemma reaches.vertices (h : reaches P a b) (hp : Coherent f g P) : P a [] ∧ P b [] :=
  h.choose_spec.vertices hp

lemma between.cut (h : between P a b (u ++ v)) (hp : Coherent f g P)
    (e : lastPt a u = z) : between P a z u ∧ between P z b v := by
  subst z
  refine ⟨⟨?_,rfl⟩,?_,?_⟩
  · simpa only [lastPt_nil,List.nil_append] using hp.subpath a [] u v h.1
  · exact hp.subpath a u v [] (by simpa using h.1)
  · rw [← lastPt_append,h.2]

lemma between.into_window (h : between F a b u) : between (window F a b) a b u :=
  ⟨⟨[],[],lastPt_nil a,by simpa using h⟩,h.2⟩

lemma Coherent.trim (hp : Coherent f g P) (hq : Coherent f g Q)
    (e : between P a b = between Q a b) (hac : reaches P a c) (hcb : reaches P c b) :
    between P a c = between Q a c ∧ between P c b = between Q c b := by
  obtain ⟨u,hu⟩ := hac
  obtain ⟨v,hv⟩ := hcb
  have h := hu.concat hv hp.concat
  rw [e] at h
  obtain ⟨ku,kv⟩ := h.cut hq hu.2
  constructor
  · funext w
    apply propext
    constructor
    · intro hw
      have hs := hw.concat hv hp.concat
      rw [e] at hs
      exact (hs.cut hq hw.2).1
    · intro hw
      have hs := hw.concat kv hq.concat
      rw [← e] at hs
      exact (hs.cut hp hw.2).1
  · funext w
    apply propext
    constructor
    · intro hw
      have hs := hu.concat hw hp.concat
      rw [e] at hs
      exact (hs.cut hq hu.2).2
    · intro hw
      have hs := ku.concat hw hq.concat
      rw [← e] at hs
      exact (hs.cut hp ku.2).2

lemma Meeting.blocks (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hl : between P a o = Orbit f g l) (hr : between Q o b = Orbit f g r) :
    between (bridge f g P Q o) a b = Orbit f g (l ++ r) := by
  have h₁ := between.initial hl
  have h₂ := between.initial hr
  by_cases ha : Q a []
  · have e := m.only hi (h₁.vertices m.hp).1 ha
    subst a
    rw [h₁.loop m.hp,List.nil_append,bridge_symm,m.symm.same hi ha (h₂.vertices m.hq).2,hr]
  by_cases hb : P b []
  · have e := m.only hi hb (h₂.vertices m.hq).2
    subst b
    rw [h₂.loop m.hq,List.append_nil,m.same hi (h₁.vertices m.hp).1 hb,hl]
  exact m.mixed ha hb hl hr

lemma Meeting.panel (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (ha : reaches P a o) (hb : reaches Q o b) :
    Panel f g P Q (bridge f g P Q o) o a b := by
  obtain ⟨l,hl,el⟩ := m.hp.generated a o ha
  obtain ⟨r,hr,er⟩ := m.hq.generated o b hb
  have il := between.initial el
  have ir := between.initial er
  have ind := hf m.dis hl hr (m.sp.span m.hp il.1) (m.sq.span m.hq ir.1)
  have e := m.blocks hi el er
  have hs := laws.split a l r ind
  have ht := laws.restrict a l r ind
  dsimp only at hs ht
  rw [il.2,ir.2] at hs
  rw [il.2] at ht
  refine ⟨ha,hb,(ha.vertices m.hp).1,(hb.vertices m.hq).2,?_,?_,?_,?_,?_⟩ <;> unfold window <;> rw [e]
  · exact laws.segment a _ ind
  · exact laws.member a _ ind
  · exact hs.1.trans el.symm
  · exact hs.2.trans er.symm
  · intro c d hac hco hod hdb
    have hc := laws.segment a _ ind
    have ec := (m.hp.trim hc (el.trans hs.1.symm) hac hco).2
    have ed := (m.hq.trim hc (er.trans hs.2.symm) hod hdb).1
    obtain ⟨s,_,es⟩ := m.hp.generated c o hco
    obtain ⟨t,_,et⟩ := m.hq.generated o d hod
    exact (ht c d s t (ec.symm.trans es) (ed.symm.trans et)).trans (m.blocks hi es et).symm

end PanelConstruction

section Nesting

variable {f g : X → X → X} {S T : Finset I} {P Q F G : Paths I X}
    {o a b c d z : FreeGroup I} {l r u v : Route I X} {H K : Subgroup (FreeGroup I)}

lemma reaches.change (h : reaches P a b) (e : between P a b = between Q a b) :
    reaches Q a b := by
  unfold reaches
  rw [← e]
  exact h

lemma section_eq (e : between P a b = between Q a b) :
    sectionGroup P a b = sectionGroup Q a b := by
  unfold sectionGroup
  rw [e]

lemma reaches.word (h : reaches P a b) : a⁻¹ * b ∈ sectionGroup P a b := by
  obtain ⟨w,hw,rfl⟩ := h
  exact span_last a w (between.span_le ⟨hw,rfl⟩)

lemma reaches.back (h : reaches P a b) : b⁻¹ * a ∈ sectionGroup P a b := by
  simpa using (sectionGroup P a b).inv_mem h.word

lemma relative_mul (h : a⁻¹ * b ∈ H) (k : b⁻¹ * c ∈ H) : a⁻¹ * c ∈ H := by
  simpa [mul_assoc] using H.mul_mem h k

lemma uses.section_le (sp : uses S P) (hp : Coherent f g P) (h : reaches P a b) :
    sectionGroup P a b ≤ alphabet S := by
  obtain ⟨w,hw⟩ := h
  rw [hw.span_eq hp]
  exact sp.span hp hw.1

lemma Coherent.sections (hp : Coherent f g P) (h : reaches P a b) (k : reaches P b c) :
    sectionGroup P a c = sectionGroup P a b ⊔ sectionGroup P b c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  rw [(hu.concat hv hp.concat).span_eq hp,hu.span_eq hp,hv.span_eq hp,span_append]

lemma Panel.whole (p : Panel f g P Q F o a b) : between (window F a b) a b = between F a b :=
  p.nested a b (reaches.self p.start) p.left p.right (reaches.self p.stop)

lemma Panel.span (p : Panel f g P Q F o a b) :
    sectionGroup (window F a b) a b = sectionGroup P a o ⊔ sectionGroup Q o b := by
  rw [p.coh.sections (p.left.change p.first.symm) (p.right.change p.second.symm),
    section_eq p.first,section_eq p.second]

lemma Panel.both (p : Panel f g P Q F o a b) (hz : window F a b z []) :
    reaches (window F a b) a z ∧ reaches (window F a b) z b := by
  obtain ⟨l,r,hl,hw⟩ := hz
  rw [List.append_nil] at hw
  obtain ⟨h,k⟩ := hw.into_window.cut p.coh hl
  exact ⟨⟨l,h⟩,⟨r,k⟩⟩

lemma Panel.relative (p : Panel f g P Q F o a b) (hz : window F a b z []) :
    o⁻¹ * z ∈ sectionGroup P a o ⊔ sectionGroup Q o b := by
  have h := (p.both hz).1
  have k := (p.both hz).2
  have hz' := section_right p.coh.concat a k h.word
  rw [p.span] at hz'
  exact relative_mul (Subgroup.mem_sup_left p.left.back) hz'

lemma Panel.compare (p : Panel f g P Q F o a b) (q : Panel f g P Q F o c d)
    (hac : reaches P a c) (hdb : reaches Q d b)
    (hz : window F a b z [] ∨ window F c d z [])
    (hm : o⁻¹ * z ∈ sectionGroup P c o ⊔ sectionGroup Q o d) :
    between (window F a b) c z = between (window F c d) c z ∧
    between (window F a b) z d = between (window F c d) z d := by
  have e := (p.nested c d hac q.left q.right hdb).trans q.whole.symm
  rcases hz with hz|hz
  · have hcd := ((q.left.change q.first.symm).trans
      (q.right.change q.second.symm) q.coh.concat).change e.symm
    have hrel : c⁻¹ * z ∈ sectionGroup (window F a b) c d := by
      rw [section_eq e,q.span]
      exact relative_mul (Subgroup.mem_sup_left q.left.word) hm
    obtain ⟨l,r⟩ := p.member c d z hcd hz hrel
    exact p.coh.trim q.coh e l r
  · obtain ⟨l,r⟩ := q.both hz
    obtain ⟨s,t⟩ := q.coh.trim p.coh e.symm l r
    exact ⟨s.symm,t.symm⟩

end Nesting

section Sliding

variable {f g : X → X → X} {S T : Finset I} {P Q F : Paths I X}
    {o a b c d z : FreeGroup I} {l r u v : Route I X}

lemma linked.fold {p R : FreeGroup I → Prop} (h : linked P p a b) (h₀ : R a)
    (step : ∀ x y, p x → p y → (reaches P x y ∨ reaches P y x) → R x → R y) : R b := by
  unfold linked at h
  induction h with
  | refl => exact h₀
  | tail _ h ih => exact step _ _ h.1 h.2.1 h.2.2 ih

lemma Meeting.shared (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (p : Panel f g P Q F o a b) (q : Panel f g P Q F o c d)
    (hz : window F a b z []) (hz' : window F c d z []) :
    o⁻¹ * z ∈ (sectionGroup P a o ⊓ sectionGroup P c o) ⊔
      (sectionGroup Q o b ⊓ sectionGroup Q o d) := by
  rw [← hi m.dis (m.sp.section_le m.hp p.left) (m.sp.section_le m.hp q.left)
    (m.sq.section_le m.hq p.right) (m.sq.section_le m.hq q.right)]
  exact ⟨p.relative hz,q.relative hz'⟩

lemma Meeting.slide_start (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (ha : reaches P a o) (hc : reaches P c o) (hb : reaches Q o b)
    (hz : o⁻¹ * z ∈ (sectionGroup P a o ⊓ sectionGroup P c o) ⊔ sectionGroup Q o b)
    (h : between (window (bridge f g P Q o) a b) z b r) :
    between (window (bridge f g P Q o) c b) z b r := by
  let F := bridge f g P Q o
  apply (m.hp.incoming a c o ha hc).fold (R := fun x => between (window F x b) z b r) h
  intro x y hx hy hxy hw
  have p := m.panel laws hi hf hx.1 hb
  have q := m.panel laws hi hf hy.1 hb
  have h₁ := (hw.vertices p.coh).1
  have h₂ := reaches.self q.stop
  rcases hxy with e|e
  · rw [← (p.compare q e h₂ (Or.inl h₁) ((sup_le_sup hy.2 le_rfl) hz)).2]
    exact hw
  · rw [(q.compare p e h₂ (Or.inr h₁) ((sup_le_sup hx.2 le_rfl) hz)).2]
    exact hw

lemma Meeting.slide_end (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (ha : reaches P a o) (hb : reaches Q o b) (hd : reaches Q o d)
    (hz : o⁻¹ * z ∈ sectionGroup P a o ⊔ (sectionGroup Q o b ⊓ sectionGroup Q o d))
    (h : between (window (bridge f g P Q o) a b) a z l) :
    between (window (bridge f g P Q o) a d) a z l := by
  let F := bridge f g P Q o
  apply (m.hq.outgoing b d o hb hd).fold (R := fun x => between (window F a x) a z l) h
  intro x y hx hy hxy hw
  have p := m.panel laws hi hf ha hx.1
  have q := m.panel laws hi hf ha hy.1
  have h₁ := (hw.vertices p.coh).2
  have h₂ := reaches.self q.start
  rcases hxy with e|e
  · rw [(q.compare p h₂ e (Or.inr h₁) ((sup_le_sup le_rfl hx.2) hz)).1]
    exact hw
  · rw [← (p.compare q h₂ e (Or.inl h₁) ((sup_le_sup le_rfl hy.2) hz)).1]
    exact hw

lemma Meeting.open_cross (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (h : crossing f g P Q o a (l ++ r)) (e : lastPt a l = z) :
    let F := bridge f g P Q o
    ∃ b, Panel f g P Q F o a b ∧ between (window F a b) a z l ∧
      between (window F a b) z b r := by
  let b := lastPt a (l ++ r)
  obtain ⟨s,t,es,et,_⟩ := h.unpack (b := b) rfl
  have p := m.panel laws hi hf ⟨s,between.initial es⟩ ⟨t,between.initial et⟩
  have h₀ : between (bridge f g P Q o) a b (l ++ r) := ⟨Or.inr (Or.inr (Or.inl h)),rfl⟩
  exact ⟨b,p,h₀.into_window.cut p.coh e⟩

lemma Meeting.splice_panels (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o)
    (p : Panel f g P Q (bridge f g P Q o) o a b)
    (q : Panel f g P Q (bridge f g P Q o) o c d)
    (hl : between (window (bridge f g P Q o) a b) a z l)
    (hr : between (window (bridge f g P Q o) c d) z d r) :
    bridge f g P Q o a (l ++ r) := by
  have hz := m.shared hi p q (hl.vertices p.coh).2 (hr.vertices q.coh).1
  have h₁ : sectionGroup P a o ⊓ sectionGroup P c o ≤ sectionGroup P a o := inf_le_left
  have h₂ : sectionGroup Q o b ⊓ sectionGroup Q o d ≤ sectionGroup Q o d := inf_le_right
  have u := m.slide_end laws hi hf p.left p.right q.right ((sup_le_sup h₁ le_rfl) hz) hl
  rw [inf_comm (sectionGroup P a o)] at hz
  have v := m.slide_start laws hi hf q.left p.left q.right ((sup_le_sup le_rfl h₂) hz) hr
  have s := m.panel laws hi hf p.left q.right
  have h := u.concat v s.coh.concat
  rw [s.whole] at h
  exact h.1

lemma Meeting.splice_cross (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (a : FreeGroup I) (l r : Route I X)
    (b : FreeGroup I) (u v : Route I X)
    (h : crossing f g P Q o a (l ++ r)) (k : crossing f g P Q o b (u ++ v))
    (he : lastPt a l = lastPt b u) : bridge f g P Q o a (l ++ v) := by
  obtain ⟨_,p,x,_⟩ := m.open_cross laws hi hf h he
  obtain ⟨_,q,_,y⟩ := m.open_cross laws hi hf k rfl
  exact m.splice_panels laws hi hf p q x y

end Sliding

section FullJoining

variable {f g : X → X → X} {S T : Finset I} {P Q F : Paths I X}
    {o a b c d z : FreeGroup I} {l r u v : Route I X}

lemma Meeting.on_left (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (p : Panel f g P Q F o a b) (hz : window F a b z []) (h : P z []) :
    reaches P z o ∧ between (window F a b) a z = between P a z := by
  have hm : o⁻¹ * z ∈ (sectionGroup P a o ⊔ sectionGroup Q o b) ⊓ (alphabet S ⊔ ⊥) :=
    ⟨p.relative hz,Subgroup.mem_sup_left ((m.sp.within m.hp m.po le_rfl z [] h).1)⟩
  rw [hi m.dis (m.sp.section_le m.hp p.left) le_rfl (m.sq.section_le m.hq p.right) bot_le,
    inf_bot_eq,sup_bot_eq] at hm
  have h₁ := p.left.change p.first.symm
  have he : a⁻¹ * z ∈ sectionGroup (window F a b) a o := by
    rw [section_eq p.first]
    exact relative_mul p.left.word hm.1
  obtain ⟨u,v⟩ := p.member a o z h₁ hz he
  obtain ⟨e,e'⟩ := p.coh.trim m.hp p.first u v
  exact ⟨v.change e',e⟩

lemma Meeting.on_right (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (p : Panel f g P Q F o a b) (hz : window F a b z []) (h : Q z []) :
    reaches Q o z ∧ between (window F a b) z b = between Q z b := by
  have hm : o⁻¹ * z ∈ (sectionGroup P a o ⊔ sectionGroup Q o b) ⊓ (⊥ ⊔ alphabet T) :=
    ⟨p.relative hz,Subgroup.mem_sup_right ((m.sq.within m.hq m.qo le_rfl z [] h).1)⟩
  rw [hi m.dis (m.sp.section_le m.hp p.left) bot_le (m.sq.section_le m.hq p.right) le_rfl,
    inf_bot_eq,bot_sup_eq] at hm
  have h₁ := p.right.change p.second.symm
  have he : o⁻¹ * z ∈ sectionGroup (window F a b) o b := by
    rw [section_eq p.second]
    exact hm.1
  obtain ⟨u,v⟩ := p.member o b z h₁ hz he
  obtain ⟨e,e'⟩ := p.coh.trim m.hq p.second u v
  exact ⟨u.change e,e'⟩

lemma Meeting.opposite (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (p : Panel f g P Q F o a b) (q : Panel f g Q P F o c d)
    (hz : window F a b z []) (hz' : window F c d z []) : z = o := by
  have hm : o⁻¹ * z ∈ (sectionGroup P a o ⊔ sectionGroup Q o b) ⊓
      (sectionGroup P o d ⊔ sectionGroup Q c o) :=
    ⟨p.relative hz,by rw [sup_comm]; exact q.relative hz'⟩
  rw [hi m.dis (m.sp.section_le m.hp p.left) (m.sp.section_le m.hp q.right)
    (m.sq.section_le m.hq p.right) (m.sq.section_le m.hq q.left),
    m.hp.disjoint_at (span_overlap I X) p.left q.right,inf_comm,
    m.hq.disjoint_at (span_overlap I X) q.left p.right,bot_sup_eq,
    Subgroup.mem_bot,inv_mul_eq_one] at hm
  exact hm.symm

lemma Meeting.old_pair (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hl : between P a z l) (hr : between Q z b r) :
    bridge f g P Q o a (l ++ r) := by
  have e := m.only hi (hl.vertices m.hp).2 (hr.vertices m.hq).1
  subst z
  obtain ⟨s,_,hs⟩ := m.hp.generated a o ⟨_,hl⟩
  obtain ⟨t,_,ht⟩ := m.hq.generated o b ⟨_,hr⟩
  rw [hs] at hl
  rw [ht] at hr
  exact Or.inr (Or.inr (Or.inl ⟨b,s,t,hs,ht,hl.append hr⟩))

lemma Meeting.old_head (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (hl : between P a z l)
    (k : bridge f g P Q o c (u ++ v)) (he : lastPt c u = z) :
    bridge f g P Q o a (l ++ v) := by
  have hz := (hl.vertices m.hp).2
  rcases k with k|k|k|k
  · have h : between P c (lastPt c (u ++ v)) (u ++ v) := ⟨k,rfl⟩
    exact Or.inl (hl.concat (h.cut m.hp he).2 m.hp.concat).1
  · have h : between Q c (lastPt c (u ++ v)) (u ++ v) := ⟨k,rfl⟩
    exact m.old_pair hi hl (h.cut m.hq he).2
  · obtain ⟨d,q,_,hr⟩ := m.open_cross laws hi hf k he
    obtain ⟨hzo,_⟩ := m.on_left hi q (hr.vertices q.coh).1 hz
    have haz : reaches P a z := ⟨l,hl⟩
    have p := m.panel laws hi hf (haz.trans hzo m.hp.concat) (reaches.self m.qo)
    rw [(m.hp.trim p.coh p.first.symm haz hzo).1] at hl
    exact m.splice_panels laws hi hf p q hl hr
  · obtain ⟨d,q,_,hr⟩ := m.symm.open_cross laws hi hf k he
    rw [(m.symm.on_right hi q (hr.vertices q.coh).1 hz).2] at hr
    exact Or.inl (hl.concat hr m.hp.concat).1

lemma Meeting.cross_head (laws : ChartLaws I X f g) (hi : InfLaw I) (hf : FreeJoinLaw I X)
    (m : Meeting f g S T P Q o) (h : crossing f g P Q o a (l ++ r))
    (k : bridge f g P Q o c (u ++ v)) (he : lastPt a l = lastPt c u) :
    bridge f g P Q o a (l ++ v) := by
  obtain ⟨b,p,hl,_⟩ := m.open_cross laws hi hf h he
  have hz := (hl.vertices p.coh).2
  rcases k with k|k|k|k
  · have t : between P c (lastPt c (u ++ v)) (u ++ v) := ⟨k,rfl⟩
    have hr := (t.cut m.hp rfl).2
    rw [(m.on_left hi p hz (hr.vertices m.hp).1).2] at hl
    exact Or.inl (hl.concat hr m.hp.concat).1
  · have t : between Q c (lastPt c (u ++ v)) (u ++ v) := ⟨k,rfl⟩
    have hr := (t.cut m.hq rfl).2
    obtain ⟨hoz,_⟩ := m.on_right hi p hz (hr.vertices m.hq).1
    have hzd : reaches Q (lastPt c u) (lastPt c (u ++ v)) := ⟨v,hr⟩
    have q := m.panel laws hi hf (reaches.self m.po) (hoz.trans hzd m.hq.concat)
    rw [(m.hq.trim q.coh q.second.symm hoz hzd).2] at hr
    exact m.splice_panels laws hi hf p q hl hr
  · exact m.splice_cross laws hi hf a l r c u v h k he
  · obtain ⟨d,q,_,hr⟩ := m.symm.open_cross laws hi hf k rfl
    rw [bridge_symm f g Q P o] at q hr
    have e := m.opposite hi p q hz (hr.vertices q.coh).1
    rw [e,p.first] at hl
    rw [e,q.second] at hr
    exact Or.inl (hl.concat hr m.hp.concat).1

lemma bridge_splice (f g : X → X → X) (laws : ChartLaws I X f g)
    (hi : InfLaw I) (hf : FreeJoinLaw I X) {S T : Finset I} {P Q : Paths I X}
    {o : FreeGroup I} (m : Meeting f g S T P Q o) :
    FullSplice (bridge f g P Q o) := by
  intro a l r c u v h k he
  rcases h with h|h|h|h
  · have t : between P a (lastPt a (l ++ r)) (l ++ r) := ⟨h,rfl⟩
    exact m.old_head laws hi hf (t.cut m.hp he).1 k rfl
  · have t : between Q a (lastPt a (l ++ r)) (l ++ r) := ⟨h,rfl⟩
    rw [bridge_symm] at k ⊢
    exact m.symm.old_head laws hi hf (t.cut m.hq he).1 k rfl
  · exact m.cross_head laws hi hf h k he
  · rw [bridge_symm] at k ⊢
    exact m.symm.cross_head laws hi hf h k he

end FullJoining

section FullGroup

variable {f g : X → X → X} {S T : Finset I} {P Q F : Paths I X}
    {o a b c d z : FreeGroup I} {l r u v : Route I X}
    {p q : FreeGroup I → Prop}

lemma linked.lift (h : linked P p a b) (hh : ∀ {x y}, reaches P x y → reaches F x y)
    (hp : ∀ x, p x → q x) : linked F q a b := by
  unfold linked at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hp _ h.1,hp _ h.2.1,h.2.2.imp hh hh⟩

lemma linked.flip (h : linked P p a b) : linked P p b a := by
  unfold linked at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1,h.1,h.2.2.symm⟩

lemma linked.step (ha : p a) (hb : p b) (h : reaches P a b ∨ reaches P b a) :
    linked P p a b := Relation.ReflTransGen.single ⟨ha,hb,h⟩

lemma linked.then_link (h : linked P p a b) (k : linked P p b c) : linked P p a c :=
  Relation.ReflTransGen.trans h k

lemma Meeting.into_left (_m : Meeting f g S T P Q o) (h : reaches P a b) :
    reaches (bridge f g P Q o) a b :=
  ⟨_,Or.inl h.choose_spec.1,h.choose_spec.2⟩

lemma Meeting.into_right (_m : Meeting f g S T P Q o) (h : reaches Q a b) :
    reaches (bridge f g P Q o) a b :=
  ⟨_,Or.inr (Or.inl h.choose_spec.1),h.choose_spec.2⟩

lemma Meeting.old_left (m : Meeting f g S T P Q o) (hi : InfLaw I) (h : reaches P a b) :
    sectionGroup (bridge f g P Q o) a b = sectionGroup P a b :=
  section_eq (m.same hi (h.vertices m.hp).1 (h.vertices m.hp).2)

lemma Meeting.old_right (m : Meeting f g S T P Q o) (hi : InfLaw I) (h : reaches Q a b) :
    sectionGroup (bridge f g P Q o) a b = sectionGroup Q a b := by
  rw [bridge_symm]
  exact m.symm.old_left hi h

lemma Meeting.join_group (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches P a o) (hb : reaches Q o b) :
    reaches (bridge f g P Q o) a b ∧
    sectionGroup (bridge f g P Q o) a b = sectionGroup P a o ⊔ sectionGroup Q o b := by
  obtain ⟨l,_,el⟩ := m.hp.generated a o ha
  obtain ⟨r,_,er⟩ := m.hq.generated o b hb
  have e := m.blocks hi el er
  have h := between.initial e
  refine ⟨⟨_,h⟩,?_⟩
  rw [(between.initial el).span_eq m.hp,(between.initial er).span_eq m.hq,← span_append]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) h.span_le
  rintro x ⟨w,hw,hx⟩
  rw [e] at hw
  rw [hw.span_eq] at hx
  exact hx

lemma Meeting.to_old (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hz : Q z []) (h : reaches (bridge f g P Q o) a z) :
    reaches Q a z ∨ reaches P a o ∧ reaches Q o z := by
  obtain ⟨w,h,e⟩ := h
  rcases h with h|h|h|h
  · have t : between P a z w := ⟨h,e⟩
    have he := m.only hi (t.vertices m.hp).2 hz
    subst he
    exact Or.inr ⟨⟨w,t⟩,reaches.self m.qo⟩
  · exact Or.inl ⟨w,h,e⟩
  · obtain ⟨l,r,hl,hr,_⟩ := h.unpack e
    exact Or.inr ⟨⟨l,between.initial hl⟩,⟨r,between.initial hr⟩⟩
  · exact Or.inl ⟨w,m.symm.at_end hi hz h e⟩

lemma Meeting.from_old (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hz : P z []) (h : reaches (bridge f g P Q o) z b) :
    reaches P z b ∨ reaches P z o ∧ reaches Q o b := by
  obtain ⟨w,h,e⟩ := h
  rcases h with h|h|h|h
  · exact Or.inl ⟨w,h,e⟩
  · have t : between Q z b w := ⟨h,e⟩
    have he := m.only hi hz (t.vertices m.hq).1
    subst he
    exact Or.inr ⟨reaches.self m.po,⟨w,t⟩⟩
  · obtain ⟨l,r,hl,hr,_⟩ := h.unpack e
    exact Or.inr ⟨⟨l,between.initial hl⟩,⟨r,between.initial hr⟩⟩
  · exact Or.inl ⟨w,m.symm.at_start hi hz h e⟩

lemma Meeting.ends (m : Meeting f g S T P Q o) (h : reaches (bridge f g P Q o) a b) :
    (P a [] ∨ Q a []) ∧ (P b [] ∨ Q b []) := by
  obtain ⟨w,h,e⟩ := h
  rcases h with h|h|h|h
  · obtain ⟨p,q⟩ := between.vertices ⟨h,e⟩ m.hp
    exact ⟨Or.inl p,Or.inl q⟩
  · obtain ⟨p,q⟩ := between.vertices ⟨h,e⟩ m.hq
    exact ⟨Or.inr p,Or.inr q⟩
  · obtain ⟨_,_,p,q,_⟩ := h.unpack e
    exact ⟨Or.inl ((between.initial p).vertices m.hp).1,Or.inr ((between.initial q).vertices m.hq).2⟩
  · obtain ⟨_,_,p,q,_⟩ := h.unpack e
    exact ⟨Or.inr ((between.initial p).vertices m.hq).1,Or.inl ((between.initial q).vertices m.hp).2⟩

end FullGroup

section FullLinks

variable {f g : X → X → X} {S T : Finset I} {P Q F : Paths I X}
    {o a b c d z : FreeGroup I} {K : Subgroup (FreeGroup I)}

def InLink (F : Paths I X) (z : FreeGroup I) (K : Subgroup (FreeGroup I)) (a b : FreeGroup I) :=
  linked F (fun x => reaches F x z ∧ K ≤ sectionGroup F x z) a b

def OutLink (F : Paths I X) (z : FreeGroup I) (K : Subgroup (FreeGroup I)) (a b : FreeGroup I) :=
  linked F (fun x => reaches F z x ∧ K ≤ sectionGroup F z x) a b

lemma Meeting.in_old (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches Q a z) (hb : reaches Q b z)
    (ka : K ≤ sectionGroup Q a z) (kb : K ≤ sectionGroup Q b z) :
    InLink (bridge f g P Q o) z K a b := by
  apply (m.hq.incoming a b z ha hb).lift (fun h => m.into_right h)
  intro x hx
  refine ⟨m.into_right hx.1,?_⟩
  rw [m.old_right hi hx.1]
  exact (le_inf ka kb).trans hx.2

lemma Meeting.out_old (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches P z a) (hb : reaches P z b)
    (ka : K ≤ sectionGroup P z a) (kb : K ≤ sectionGroup P z b) :
    OutLink (bridge f g P Q o) z K a b := by
  apply (m.hp.outgoing a b z ha hb).lift (fun h => m.into_left h)
  intro x hx
  refine ⟨m.into_left hx.1,?_⟩
  rw [m.old_left hi hx.1]
  exact (le_inf ka kb).trans hx.2

lemma Meeting.in_mixed (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches P a o) (hb : reaches P b o) (hz : reaches Q o z)
    (ka : K ≤ sectionGroup (bridge f g P Q o) a z)
    (kb : K ≤ sectionGroup (bridge f g P Q o) b z) :
    InLink (bridge f g P Q o) z K a b := by
  have e := le_inf ka kb
  have h := m.sq.section_le m.hq hz
  rw [(m.join_group hi ha hz).2,(m.join_group hi hb hz).2,
    hi m.dis (m.sp.section_le m.hp ha) (m.sp.section_le m.hp hb) h h,inf_idem] at e
  apply (m.hp.incoming a b o ha hb).lift (fun h => m.into_left h)
  intro x hx
  obtain ⟨r,s⟩ := m.join_group hi hx.1 hz
  refine ⟨r,?_⟩
  rw [s]
  exact e.trans (sup_le_sup hx.2 le_rfl)

lemma Meeting.out_mixed (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches Q o a) (hb : reaches Q o b) (hz : reaches P z o)
    (ka : K ≤ sectionGroup (bridge f g P Q o) z a)
    (kb : K ≤ sectionGroup (bridge f g P Q o) z b) :
    OutLink (bridge f g P Q o) z K a b := by
  have e := le_inf ka kb
  have h := m.sp.section_le m.hp hz
  rw [(m.join_group hi hz ha).2,(m.join_group hi hz hb).2,
    hi m.dis h h (m.sq.section_le m.hq ha) (m.sq.section_le m.hq hb),inf_idem] at e
  apply (m.hq.outgoing a b o ha hb).lift (fun h => m.into_right h)
  intro x hx
  obtain ⟨r,s⟩ := m.join_group hi hz hx.1
  refine ⟨r,?_⟩
  rw [s]
  exact e.trans (sup_le_sup le_rfl hx.2)

lemma Meeting.in_both (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches P a o) (hz : reaches Q o z) (hb : reaches Q b z)
    (ka : K ≤ sectionGroup (bridge f g P Q o) a z)
    (kb : K ≤ sectionGroup (bridge f g P Q o) b z) :
    InLink (bridge f g P Q o) z K a b := by
  rw [m.old_right hi hb] at kb
  obtain ⟨r,s⟩ := m.join_group hi ha hz
  have h := le_inf ka kb
  rw [s,← bot_sup_eq (sectionGroup Q b z),
    hi m.dis (m.sp.section_le m.hp ha) bot_le (m.sq.section_le m.hq hz)
      (m.sq.section_le m.hq hb),inf_bot_eq,bot_sup_eq] at h
  have k := h.trans inf_le_left
  have ko : K ≤ sectionGroup (bridge f g P Q o) o z := by rw [m.old_right hi hz]; exact k
  exact linked.then_link (linked.step ⟨r,ka⟩ ⟨m.into_right hz,ko⟩ (Or.inl (m.into_left ha)))
    (m.in_old hi hz hb k kb)

lemma Meeting.out_both (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (ha : reaches Q o a) (hz : reaches P z o) (hb : reaches P z b)
    (ka : K ≤ sectionGroup (bridge f g P Q o) z a)
    (kb : K ≤ sectionGroup (bridge f g P Q o) z b) :
    OutLink (bridge f g P Q o) z K a b := by
  rw [m.old_left hi hb] at kb
  obtain ⟨r,s⟩ := m.join_group hi hz ha
  have h := le_inf ka kb
  rw [s,← sup_bot_eq (sectionGroup P z b),
    hi m.dis (m.sp.section_le m.hp hz) (m.sp.section_le m.hp hb)
      (m.sq.section_le m.hq ha) bot_le,inf_bot_eq,sup_bot_eq] at h
  have k := h.trans inf_le_left
  have ko : K ≤ sectionGroup (bridge f g P Q o) z o := by rw [m.old_left hi hz]; exact k
  exact linked.then_link (linked.step ⟨r,ka⟩ ⟨m.into_left hz,ko⟩ (Or.inr (m.into_right ha)))
    (m.out_old hi hz hb k kb)

lemma Meeting.in_at (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hz : Q z []) (ha : reaches (bridge f g P Q o) a z) (hb : reaches (bridge f g P Q o) b z)
    (ka : K ≤ sectionGroup (bridge f g P Q o) a z)
    (kb : K ≤ sectionGroup (bridge f g P Q o) b z) :
    InLink (bridge f g P Q o) z K a b := by
  rcases m.to_old hi hz ha with p|⟨p,q⟩ <;> rcases m.to_old hi hz hb with r|⟨r,s⟩
  · rw [m.old_right hi p] at ka
    rw [m.old_right hi r] at kb
    exact m.in_old hi p r ka kb
  · exact linked.flip (m.in_both hi r s p kb ka)
  · exact m.in_both hi p q r ka kb
  · exact m.in_mixed hi p r q ka kb

lemma Meeting.out_at (m : Meeting f g S T P Q o) (hi : InfLaw I)
    (hz : P z []) (ha : reaches (bridge f g P Q o) z a) (hb : reaches (bridge f g P Q o) z b)
    (ka : K ≤ sectionGroup (bridge f g P Q o) z a)
    (kb : K ≤ sectionGroup (bridge f g P Q o) z b) :
    OutLink (bridge f g P Q o) z K a b := by
  rcases m.from_old hi hz ha with p|⟨p,q⟩ <;> rcases m.from_old hi hz hb with r|⟨r,s⟩
  · rw [m.old_left hi p] at ka
    rw [m.old_left hi r] at kb
    exact m.out_old hi p r ka kb
  · exact linked.flip (m.out_both hi s r p kb ka)
  · exact m.out_both hi q p r ka kb
  · exact m.out_mixed hi q s p ka kb

lemma Meeting.full_links (hi : InfLaw I) (m : Meeting f g S T P Q o) :
    Links (bridge f g P Q o) := by
  constructor
  · intro a b z ha hb
    rcases (m.ends ha).2 with hz|hz
    · rw [bridge_symm] at ha hb ⊢
      exact m.symm.in_at hi hz ha hb inf_le_left inf_le_right
    · exact m.in_at hi hz ha hb inf_le_left inf_le_right
  · intro a b z ha hb
    rcases (m.ends ha).1 with hz|hz
    · exact m.out_at hi hz ha hb inf_le_left inf_le_right
    · rw [bridge_symm] at ha hb ⊢
      exact m.symm.out_at hi hz ha hb inf_le_left inf_le_right

end FullLinks

section FullIntervals

variable {f g : X → X → X} {F : Paths I X}
    {a b c d x y z : FreeGroup I} {u v : Route I X}

lemma between.extend (h : between F a b u) : between (allSegments F) a b u :=
  ⟨⟨a,[],[],lastPt_nil _,by simpa using h.1⟩,h.2⟩

lemma reaches.extend (h : reaches F a b) : reaches (allSegments F) a b :=
  ⟨_,h.choose_spec.extend⟩

lemma FullSplice.same (hs : FullSplice F) (h : reaches F a b) :
    between (allSegments F) a b = between F a b := by
  funext v
  apply propext
  refine ⟨?_,fun hv => hv.extend⟩
  intro hv
  obtain ⟨u,hu⟩ := h
  have hw : F a ([] ++ u ++ []) := by simpa using hu.1
  have hv' : between (allSegments F) (lastPt a ([] : Route I X))
      (lastPt (lastPt a ([] : Route I X)) u) v := by
    rw [lastPt_nil,hu.2]
    exact hv
  exact ⟨by simpa using hs.replace hw hv',hv.2⟩

lemma FullSplice.local_eq (hs : FullSplice F) (hab : reaches F a b)
    (hac : reaches (allSegments F) a c) (hcd : reaches (allSegments F) c d)
    (hdb : reaches (allSegments F) d b) :
    between (allSegments F) c d = between (window F a b) c d := by
  obtain ⟨l,hl⟩ := hac
  obtain ⟨u,hu⟩ := hcd
  obtain ⟨r,hr⟩ := hdb
  have h := (hl.concat hu hs.concat).concat hr hs.concat
  rw [hs.same hab] at h
  exact hs.interval h hl.2 hu.2

lemma reaches.at_left (h : reaches (allSegments F) a b) : reaches (allSegments F) a a := by
  obtain ⟨w,⟨c,l,r,hl,hw⟩,_⟩ := h
  exact reaches.self ⟨c,l,w ++ r,hl,by simpa [List.append_assoc] using hw⟩

lemma reaches.at_right (h : reaches (allSegments F) a b) : reaches (allSegments F) b b := by
  obtain ⟨w,⟨c,l,r,hl,hw⟩,he⟩ := h
  exact reaches.self ⟨c,l ++ w,r,by rw [lastPt_append,hl,he],by simpa using hw⟩

lemma FullSplice.member (hs : FullSplice F) (laws : ChartLaws I X f g) (hg : Generated f g F)
    (hab : reaches F a b) (haz : reaches (allSegments F) a z) (hzb : reaches (allSegments F) z b)
    (hac : reaches (allSegments F) a c) (hcd : reaches (allSegments F) c d)
    (hdb : reaches (allSegments F) d b) (hz : c⁻¹ * z ∈ sectionGroup (allSegments F) c d) :
    reaches (allSegments F) c z ∧ reaches (allSegments F) z d := by
  have e := hs.local_eq hab hac hcd hdb
  have e' := hs.local_eq hab haz.at_left haz hzb
  obtain ⟨w,hw,ew⟩ := hg a b hab
  have coh : Coherent f g (window F a b) := by
    unfold window
    rw [ew]
    exact laws.segment a w hw
  have hm : ∀ i j k, reaches (window F a b) i j → window F a b k [] →
      i⁻¹ * k ∈ sectionGroup (window F a b) i j →
      reaches (window F a b) i k ∧ reaches (window F a b) k j := by
    unfold window
    rw [ew]
    exact laws.member a w hw
  rw [section_eq e] at hz
  obtain ⟨l,r⟩ := hm c d z (hcd.change e) ((haz.change e').vertices coh).2 hz
  obtain ⟨u,⟨p,q,hp,hq⟩,hu⟩ := l
  obtain ⟨v,⟨s,t,hs',ht⟩,hv⟩ := r
  exact ⟨⟨u,⟨a,p,q,hp,hq.1⟩,hu⟩,⟨v,⟨a,s,t,hs',ht.1⟩,hv⟩⟩

end FullIntervals

section Truncate

variable {f g : X → X → X} {F G : Paths I X}
    {a b c d x y z : FreeGroup I} {K : Subgroup (FreeGroup I)}
    {p q : FreeGroup I → Prop}

lemma linked.transfer (h : linked F p a b) (h₀ : q a)
    (step : ∀ x y, p x → p y → (reaches F x y ∨ reaches F y x) → q x → q y) :
    linked (allSegments F) q a b ∧ q b := by
  unfold linked at h ⊢
  induction h with
  | refl => exact ⟨.refl,h₀⟩
  | tail _ h ih =>
    have e := step _ _ h.1 h.2.1 h.2.2 ih.2
    exact ⟨ih.1.tail ⟨ih.2,e,h.2.2.imp reaches.extend reaches.extend⟩,e⟩

lemma FullSplice.truncate_in (hs : FullSplice F) (laws : ChartLaws I X f g)
    (ho : OverlapLaw I X) (hg : Generated f g F) (hl : Links F)
    (hab : reaches F a b) (hcb : reaches F c b)
    (haz : reaches (allSegments F) a z) (hcz : reaches (allSegments F) c z)
    (hzb : reaches (allSegments F) z b)
    (ka : K ≤ sectionGroup (allSegments F) a z)
    (kc : K ≤ sectionGroup (allSegments F) c z) : InLink (allSegments F) z K a c := by
  have e : K ⊔ sectionGroup (allSegments F) z b ≤ sectionGroup F a b ⊓ sectionGroup F c b := by
    rw [← section_eq (hs.same hab),← section_eq (hs.same hcb)]
    exact le_inf (sup_le (ka.trans (section_right hs.concat a hzb)) (section_left hs.concat haz b))
      (sup_le (kc.trans (section_right hs.concat c hzb)) (section_left hs.concat hcz b))
  refine ((hl.incoming a c b hab hcb).transfer
    (q := fun x => reaches (allSegments F) x z ∧ K ≤ sectionGroup (allSegments F) x z)
    ⟨haz,ka⟩ ?_).1
  intro x y hx hy hxy h
  have k := e.trans hy.2
  rw [← section_eq (hs.same hy.1),sup_le_iff] at k
  rcases hxy with hxy|hyx
  · have hm := relative_mul hy.1.extend.word (k.2 hzb.back)
    have h' := (hs.member laws hg hx.1 h.1 hzb hxy.extend hy.1.extend hzb.at_right hm).1
    refine ⟨h',?_⟩
    rw [← (hs.generated laws hg).overlap hs.concat ho hxy.extend h' hzb]
    exact le_inf h.2 k.1
  · exact ⟨hyx.extend.trans h.1 hs.concat,h.2.trans (section_left hs.concat hyx.extend z)⟩

lemma FullSplice.truncate_out (hs : FullSplice F) (laws : ChartLaws I X f g)
    (ho : OverlapLaw I X) (hg : Generated f g F) (hl : Links F)
    (hab : reaches F a b) (had : reaches F a d)
    (hzb : reaches (allSegments F) z b) (hzd : reaches (allSegments F) z d)
    (haz : reaches (allSegments F) a z)
    (kb : K ≤ sectionGroup (allSegments F) z b)
    (kd : K ≤ sectionGroup (allSegments F) z d) : OutLink (allSegments F) z K b d := by
  have e : K ⊔ sectionGroup (allSegments F) a z ≤ sectionGroup F a b ⊓ sectionGroup F a d := by
    rw [← section_eq (hs.same hab),← section_eq (hs.same had)]
    exact le_inf (sup_le (kb.trans (section_left hs.concat haz b)) (section_right hs.concat a hzb))
      (sup_le (kd.trans (section_left hs.concat haz d)) (section_right hs.concat a hzd))
  refine ((hl.outgoing b d a hab had).transfer
    (q := fun x => reaches (allSegments F) z x ∧ K ≤ sectionGroup (allSegments F) z x)
    ⟨hzb,kb⟩ ?_).1
  intro x y hx hy hxy h
  have k := e.trans hy.2
  rw [← section_eq (hs.same hy.1),sup_le_iff] at k
  rcases hxy with hxy|hyx
  · exact ⟨h.1.trans hxy.extend hs.concat,h.2.trans (section_right hs.concat z hxy.extend)⟩
  · have h' := (hs.member laws hg hx.1 haz h.1 haz.at_left hy.1.extend hyx.extend (k.2 haz.word)).2
    refine ⟨h',?_⟩
    rw [← (hs.generated laws hg).overlap hs.concat ho haz h' hyx.extend]
    exact le_inf k.1 h.2

end Truncate

section SegmentLinks

variable {f g : X → X → X} {F : Paths I X}
    {a b c d x y z : FreeGroup I}

def FullStart (F : Paths I X) (a z : FreeGroup I) : Prop :=
  ∃ l r, F a (l ++ r) ∧ lastPt a l = z

def FullEnd (F : Paths I X) (z b : FreeGroup I) : Prop :=
  ∃ a l r, F a (l ++ r) ∧ lastPt a l = z ∧ lastPt z r = b

lemma FullStart.connect (h : FullStart F a z) (k : FullEnd F z b) (hs : FullSplice F) :
    reaches F a b := by
  obtain ⟨l,r,h,he⟩ := h
  obtain ⟨c,u,v,k,h₁,h₂⟩ := k
  exact ⟨l ++ v,hs a l r c u v h k (he.trans h₁.symm),by rw [lastPt_append,he,h₂]⟩

lemma reaches.cover (h : reaches (allSegments F) x y) :
    ∃ a b, reaches (allSegments F) a x ∧ reaches (allSegments F) y b ∧
      FullStart F a y ∧ FullEnd F x b := by
  obtain ⟨w,⟨a,l,r,hl,hw⟩,hy⟩ := h
  have e : lastPt a (l ++ w) = y := by rw [lastPt_append,hl,hy]
  refine ⟨a,lastPt y r,⟨l,⟨a,[],w ++ r,lastPt_nil _,?_⟩,hl⟩,
    ⟨r,⟨a,l ++ w,[],e,?_⟩,rfl⟩,⟨l ++ w,r,hw,e⟩,⟨a,l,w ++ r,?_,hl,?_⟩⟩
  · simpa [List.append_assoc] using hw
  · simpa using hw
  · simpa [List.append_assoc] using hw
  · rw [lastPt_append,hy]

lemma reaches.after (h : reaches (allSegments F) x y) :
    ∃ b, FullEnd F y b ∧ reaches (allSegments F) y b := by
  obtain ⟨_,b,_,hy,_,hb⟩ := h.at_right.cover
  exact ⟨b,hb,hy⟩

lemma reaches.before (h : reaches (allSegments F) x y) :
    ∃ a, FullStart F a x ∧ reaches (allSegments F) a x := by
  obtain ⟨a,_,hx,_,ha,_⟩ := h.at_left.cover
  exact ⟨a,ha,hx⟩

lemma FullSplice.links (laws : ChartLaws I X f g) (ho : OverlapLaw I X)
    (hg : Generated f g F) (hs : FullSplice F) (hl : Links F) : Links (allSegments F) := by
  constructor
  · intro x y z hx hy
    obtain ⟨a,_,hax,_,ha,_⟩ := hx.cover
    obtain ⟨c,_,hcy,_,hc,_⟩ := hy.cover
    obtain ⟨b,hb,hzb⟩ := hx.after
    let K := sectionGroup (allSegments F) x z ⊓ sectionGroup (allSegments F) y z
    have ka : K ≤ sectionGroup (allSegments F) a z := inf_le_left.trans (section_left hs.concat hax z)
    have kc : K ≤ sectionGroup (allSegments F) c z := inf_le_right.trans (section_left hs.concat hcy z)
    have haz := hax.trans hx hs.concat
    have hcz := hcy.trans hy hs.concat
    have link := hs.truncate_in laws ho hg hl (ha.connect hb hs) (hc.connect hb hs) haz hcz hzb ka kc
    exact linked.then_link (linked.step ⟨hx,inf_le_left⟩ ⟨haz,ka⟩ (Or.inr hax))
      (linked.then_link link (linked.step ⟨hcz,kc⟩ ⟨hy,inf_le_right⟩ (Or.inl hcy)))
  · intro x y z hx hy
    obtain ⟨_,b,_,hxb,_,hb⟩ := hx.cover
    obtain ⟨_,d,_,hyd,_,hd⟩ := hy.cover
    obtain ⟨a,ha,haz⟩ := hx.before
    let K := sectionGroup (allSegments F) z x ⊓ sectionGroup (allSegments F) z y
    have kb : K ≤ sectionGroup (allSegments F) z b := inf_le_left.trans (section_right hs.concat z hxb)
    have kd : K ≤ sectionGroup (allSegments F) z d := inf_le_right.trans (section_right hs.concat z hyd)
    have hzb := hx.trans hxb hs.concat
    have hzd := hy.trans hyd hs.concat
    have link := hs.truncate_out laws ho hg hl (ha.connect hb hs) (ha.connect hd hs) hzb hzd haz kb kd
    exact linked.then_link (linked.step ⟨hx,inf_le_left⟩ ⟨hzb,kb⟩ (Or.inl hxb))
      (linked.then_link link (linked.step ⟨hzd,kd⟩ ⟨hy,inf_le_right⟩ (Or.inr hyd)))

end SegmentLinks

lemma bridge_links (f g : X → X → X) (laws : ChartLaws I X f g)
    (hi : InfLaw I) (_hf : FreeJoinLaw I X) (ho : OverlapLaw I X)
    {S T : Finset I} {P Q : Paths I X} {o : FreeGroup I} (m : Meeting f g S T P Q o)
    (hg : Generated f g (bridge f g P Q o)) (hs : FullSplice (bridge f g P Q o)) :
    Links (allSegments (bridge f g P Q o)) := by
  exact FullSplice.links laws ho hg hs (Meeting.full_links hi m)

lemma join_paths (f g : X → X → X) (laws : ChartLaws I X f g)
    (hi : InfLaw I) (hf : FreeJoinLaw I X) (ho : OverlapLaw I X)
    (S T : Finset I) (dis : Disjoint S T) (P Q : Paths I X)
    (hp : Coherent f g P) (hq : Coherent f g Q) (sp : uses S P) (sq : uses T Q)
    (o : FreeGroup I) (po : P o []) (qo : Q o []) :
    ∃ R : Paths I X, Coherent f g R ∧
      (∀ a w, P a w ∨ Q a w → R a w) ∧
      ∀ a w b v, R a w → R b v →
        a⁻¹ * lastPt b v ∈ Subgroup.closure (FreeGroup.of '' ((S : Set I) ∪ T)) := by
  have m : Meeting f g S T P Q o := ⟨dis,hp,hq,sp,sq,po,qo⟩
  have hg := bridge_generated f g laws hi hf m
  have hs := bridge_splice f g laws hi hf m
  have hl := bridge_links f g laws hi hf ho m hg hs
  refine ⟨_,bridge_coherent f g laws hg hs hl,?_,bridge_uses f g m⟩
  intro a w h
  refine ⟨a,[],[],by simp [lastPt],?_⟩
  simp only [List.nil_append,List.append_nil]
  exact h.elim Or.inl (fun q => Or.inr (Or.inl q))

def JoinLaw (I X : Type) (f g : X → X → X) : Prop :=
  ∀ (S T : Finset I), Disjoint S T → ∀ P Q : Paths I X,
    Coherent f g P → Coherent f g Q → uses S P → uses T Q →
    ∀ o, P o [] → Q o [] →
    ∃ R : Paths I X, Coherent f g R ∧
      (∀ a w, P a w ∨ Q a w → R a w) ∧
      ∀ a w b v, R a w → R b v →
        a⁻¹ * lastPt b v ∈ Subgroup.closure (FreeGroup.of '' ((S : Set I) ∪ T))

section Assembly

variable {f g : X → X → X} {P : Paths I X}

lemma Orbit.short {u v : Route I X} (h : Orbit f g u v) (hv : v.length ≤ 1) : u = v := by
  cases h with
  | start => rfl
  | move => simp at hv; omega

def edgeOf (P : Paths I X) : EdgeSet (FreeGroup I) X :=
  fun a b x => P a [(a⁻¹ * b,x)]

lemma edge_ends (hp : Coherent f g P) {a b : FreeGroup I} {x : X}
    (he : edgeOf P a b x) : P a [] ∧ P b [] := by
  constructor
  · simpa [lastPt] using hp.subpath a [] [] [(a⁻¹ * b,x)] he
  · simpa [lastPt] using hp.subpath a [(a⁻¹ * b,x)] [] [] he

lemma edge_unique (hp : Coherent f g P) {a b : FreeGroup I} {x y : X}
    (hx : edgeOf P a b x) (hy : edgeOf P a b y) : x = y := by
  have e (z : X) (hz : edgeOf P a b z) : between P a b [(a⁻¹ * b,z)] :=
    ⟨hz, by simp [lastPt]⟩
  obtain ⟨w,_,hw⟩ := hp.generated a b ⟨_,e x hx⟩
  have h₁ := e x hx
  have h₂ := e y hy
  rw [hw] at h₁ h₂
  have q := (h₁.short (by simp)).symm.trans (h₂.short (by simp))
  simpa using q

lemma edge_square (hp : Coherent f g P) {a b c : FreeGroup I} {x y : X}
    (hx : edgeOf P a b x) (hy : edgeOf P b c y) :
    edgeOf P a (a * (b⁻¹ * c)) (f x y) ∧ edgeOf P (a * (b⁻¹ * c)) c (g x y) := by
  have h : between P a c [(a⁻¹ * b,x),(b⁻¹ * c,y)] := by
    constructor
    · apply hp.concat a [(a⁻¹ * b,x)] [(b⁻¹ * c,y)] hx
      simpa [lastPt] using (show P b [(b⁻¹ * c,y)] from hy)
    · simp [lastPt]
  obtain ⟨w,_,hw⟩ := hp.generated a c ⟨_,h⟩
  rw [hw] at h
  have h' := Orbit.move [] [] (a⁻¹ * b) (b⁻¹ * c) x y h
  rw [← hw] at h'
  let u := (b⁻¹ * c,f x y)
  let v := ((b⁻¹ * c)⁻¹ * (a⁻¹ * b) * (b⁻¹ * c),g x y)
  constructor
  · simpa [edgeOf,u,lastPt] using hp.subpath a [] [u] [v] h'.1
  · have q : (a * (b⁻¹ * c))⁻¹ * c = v.1 := by dsimp [v]; group
    unfold edgeOf
    rw [q]
    simpa [u,lastPt] using hp.subpath a [u] [v] [] h'.1

lemma independent_one (i : I) (x : X) : Independent [(FreeGroup.of i,x)] := by
  let k := FreeGroup.lift (fun _ : I => FreeGroup.of (0 : Fin 1))
  let w : Route I X := [(FreeGroup.of i,x)]
  let m := FreeGroup.lift (fun j : Fin w.length => (w.get j).1)
  have hk (z : FreeGroup (Fin 1)) : k (m z) = z := by
    have h (j : Fin 1) : (k.comp m) (FreeGroup.of j) = FreeGroup.of j := by
      fin_cases j
      simp [k,m,w]
    exact (FreeGroup.lift_unique (f := FreeGroup.of) (k.comp m) h).trans
      (FreeGroup.lift_of_apply z)
  exact Function.LeftInverse.injective (show Function.LeftInverse k m from hk)

lemma single_vertices (a : FreeGroup I) (i : I) (x : X) (b : FreeGroup I) (w : Route I X)
    (h : segments a (Orbit f g [(FreeGroup.of i,x)]) b w) :
    (b = a ∨ b = a * FreeGroup.of i) ∧
      (lastPt b w = a ∨ lastPt b w = a * FreeGroup.of i) := by
  obtain ⟨l,r,rfl,hl⟩ := h
  have e := hl.short (by rw [← hl.length_eq]; simp)
  cases l with
  | nil =>
    cases w with
    | nil => simp [lastPt]
    | cons y v =>
      simp at e
      rcases e with ⟨rfl,rfl,rfl⟩
      simp [lastPt]
  | cons y v =>
    simp at e
    rcases e with ⟨rfl,rfl,rfl,rfl⟩
    simp [lastPt]

open scoped Classical in
lemma uses_one (f g : X → X → X) (a : FreeGroup I) (i : I) (x : X) :
    uses {i} (segments a (Orbit f g [(FreeGroup.of i,x)])) := by
  let H := Subgroup.closure (FreeGroup.of '' (↑({i} : Finset I) : Set I))
  have hi : FreeGroup.of i ∈ H := Subgroup.subset_closure ⟨i,by simp,rfl⟩
  intro b w c v hb hc
  change b⁻¹ * lastPt c v ∈ H
  have e := (single_vertices a i x b w hb).1
  have d := (single_vertices a i x c v hc).2
  rcases e with e|e <;> rcases d with d|d <;> rw [d,e] <;>
    simp [hi]

variable {start : I → FreeGroup I} {col : I → X}

structure Piece (f g : X → X → X) (start : I → FreeGroup I) (col : I → X)
    (T : Finset I) (P : Paths I X) : Prop where
  ne : T.Nonempty
  coherent : Coherent f g P
  supported : uses T P
  initial : ∀ i ∈ T, contains P (start i) i (col i)

open scoped Classical in
lemma single_piece (laws : ChartLaws I X f g) (start : I → FreeGroup I) (col : I → X) (i : I) :
    ∃ P, Piece f g start col {i} P := by
  let w : Route I X := [(FreeGroup.of i,col i)]
  refine ⟨segments (start i) (Orbit f g w), Finset.singleton_nonempty i,
    laws.segment _ w (independent_one i (col i)), uses_one f g _ _ _, ?_⟩
  intro j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact ⟨[],[],by simp [lastPt],by simpa using (Orbit.start (f := f) (g := g) (w := w))⟩

open scoped Classical in
lemma join_pieces (join : JoinLaw I X f g) {T U : Finset I} {Q : Paths I X}
    (hp : Piece f g start col T P) (hq : Piece f g start col U Q)
    (dis : Disjoint T U) (o : FreeGroup I) (po : P o []) (qo : Q o []) :
    ∃ R, Piece f g start col (T ∪ U) R := by
  obtain ⟨R,hr,inc,sr⟩ := join T U dis P Q hp.coherent hq.coherent hp.supported
    hq.supported o po qo
  refine ⟨R,hp.ne.mono Finset.subset_union_left,hr,?_,?_⟩
  · unfold uses
    rw [Finset.coe_union]
    exact sr
  · intro i hi
    apply inc
    rcases Finset.mem_union.mp hi with h|h
    · exact Or.inl (hp.initial i h)
    · exact Or.inr (hq.initial i h)

open scoped Classical in
lemma maximal_piece (laws : ChartLaws I X f g) (join : JoinLaw I X f g)
    (start : I → FreeGroup I) (col : I → X) {S : Finset I} (hs : S.Nonempty) :
    ∃ T ⊆ S, ∃ P, Piece f g start col T P ∧
      ∀ U ⊆ S \ T, ∀ Q, Piece f g start col U Q → ∀ a, P a [] → ¬ Q a [] := by
  let F := S.powerset.filter (fun T => ∃ P, Piece f g start col T P)
  have hn : F.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨{i},Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi),single_piece laws start col i⟩⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image F Finset.card hn
  obtain ⟨ht,P,hp⟩ := Finset.mem_filter.mp hT
  have ts := Finset.mem_powerset.mp ht
  refine ⟨T,ts,P,hp,?_⟩
  intro U hu Q hq a pa qa
  have dis : Disjoint T U :=
    Finset.disjoint_left.mpr fun _ it iu => (Finset.mem_sdiff.mp (hu iu)).2 it
  have sub : T ∪ U ⊆ S := Finset.union_subset ts (fun _ iu => (Finset.mem_sdiff.mp (hu iu)).1)
  have hm := hmax (T ∪ U) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr sub,join_pieces join hp hq dis a pa qa⟩)
  have lt : T ⊂ T ∪ U := by
    obtain ⟨i,hi⟩ := hq.ne
    exact Finset.ssubset_def.mpr ⟨Finset.subset_union_left,
      fun h => (Finset.mem_sdiff.mp (hu hi)).2 (h (Finset.mem_union_right T hi))⟩
  exact (Finset.card_lt_card lt).not_ge hm

def Partitioned (f g : X → X → X) (start : I → FreeGroup I) (col : I → X)
    (S : Finset I) (A : Paths I X → Prop) : Prop :=
  (∀ P, A P → ∃ T ⊆ S, Piece f g start col T P) ∧
  (∀ P Q, A P → A Q → ∀ a, P a [] → Q a [] → P = Q) ∧
  (∀ i ∈ S, ∃ P, A P ∧ contains P (start i) i (col i))

lemma partition_paths (laws : ChartLaws I X f g) (join : JoinLaw I X f g)
    (start : I → FreeGroup I) (col : I → X) (S : Finset I) :
    ∃ A, Partitioned f g start col S A := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hs : S.Nonempty
  · obtain ⟨T,ts,P,hp,dis⟩ := maximal_piece laws join start col hs
    obtain ⟨A,hA,uA,cA⟩ := ih (S \ T) (Finset.sdiff_ssubset ts hp.ne)
    have sep : ∀ Q, A Q → ∀ a, P a [] → ¬ Q a [] := by
      intro Q hq
      obtain ⟨U,hu,h⟩ := hA Q hq
      exact dis U hu Q h
    refine ⟨fun R => R = P ∨ A R,?_,?_,?_⟩
    · rintro R (rfl|hr)
      · exact ⟨T,ts,hp⟩
      · obtain ⟨U,hu,h⟩ := hA R hr
        exact ⟨U,fun _ hx => (Finset.mem_sdiff.mp (hu hx)).1,h⟩
    · intro Q R hq hr a qa ra
      rcases hq with rfl|hq <;> rcases hr with rfl|hr
      · rfl
      · exact (sep _ hr a qa ra).elim
      · exact (sep _ hq a ra qa).elim
      · exact uA Q R hq hr a qa ra
    · intro i hi
      by_cases h : i ∈ T
      · exact ⟨P,Or.inl rfl,hp.initial i h⟩
      obtain ⟨Q,hq,he⟩ := cA i (Finset.mem_sdiff.mpr ⟨hi,h⟩)
      exact ⟨Q,Or.inr hq,he⟩
  · exact ⟨fun _ => False,fun _ h => h.elim,fun _ _ h => h.elim,fun i hi => (hs ⟨i,hi⟩).elim⟩

lemma assemble_paths (f g : X → X → X) (laws : ChartLaws I X f g)
    (join : JoinLaw I X f g) (S : Finset I) (start : I → FreeGroup I) (col : I → X) :
    ∃ E : EdgeSet (FreeGroup I) X, Consistent f g E ∧
      ∀ i ∈ S, E (start i) (start i * FreeGroup.of i) (col i) := by
  obtain ⟨A,hA,uA,cA⟩ := partition_paths laws join start col S
  have coh : ∀ P, A P → Coherent f g P := by
    intro P hp
    obtain ⟨_,_,h⟩ := hA P hp
    exact h.coherent
  refine ⟨fun a b x => ∃ P, A P ∧ edgeOf P a b x, ⟨?_,?_⟩,?_⟩
  · rintro a b x y ⟨P,hp,hx⟩ ⟨Q,hq,hy⟩
    obtain rfl := uA P Q hp hq a (edge_ends (coh P hp) hx).1 (edge_ends (coh Q hq) hy).1
    exact edge_unique (coh P hp) hx hy
  · rintro a b c x y ⟨P,hp,hx⟩ ⟨Q,hq,hy⟩
    obtain rfl := uA P Q hp hq b (edge_ends (coh P hp) hx).2 (edge_ends (coh Q hq) hy).1
    obtain ⟨e,d⟩ := edge_square (coh P hp) hx hy
    exact ⟨⟨P,hp,e⟩,P,hp,d⟩
  · intro i hi
    obtain ⟨P,hp,h⟩ := cA i hi
    exact ⟨P,hp,by simpa [contains,edgeOf] using h⟩

end Assembly

end Paths

structure Model where
  B : Type
  P : Type
  f : B → B → B
  g : B → B → B
  yb : IsYangBaxter f g
  step : B → Equiv.Perm P
  law : ∀ x y p, step (g x y) (step (f x y) p) = step y (step x p)
  vals : ℕ → B
  root : P

def Model.value (M : Model) (s : YBTerm) := s.eval M.f M.g M.vals

def Model.small (M : Model) : Prop := Finite M.B ∧ Finite M.P

open scoped Classical in
noncomputable def Model.leaves (M : Model) : YBTerm → M.P → Finset (M.P × ℕ)
  | .var n, p => {(p,n)}
  | .opF s t, p => M.leaves s p ∪ M.leaves t (M.step (M.value s) p)
  | .opG s t, p =>
    let q := (M.step (M.f (M.value s) (M.value t))).symm p
    M.leaves s q ∪ M.leaves t (M.step (M.value s) q)

open scoped Classical in
noncomputable def Model.marks (M : Model) (s t : YBTerm) :=
  M.leaves s M.root ∪ M.leaves t M.root

def MaximalMarks (M : Model) (s t : YBTerm) : Prop :=
  M.small ∧ ∀ N : Model, N.small → (N.marks s t).card ≤ (M.marks s t).card

def nLeaves : YBTerm → ℕ
  | .var _ => 1
  | .opF s t | .opG s t => nLeaves s + nLeaves t

lemma bound_marks (M : Model) (s t : YBTerm) :
    (M.marks s t).card ≤ nLeaves s + nLeaves t := by
  classical
  have aux : ∀ (w : YBTerm) (p : M.P), (M.leaves w p).card ≤ nLeaves w := by
    intro w
    induction w with
    | var n => intro p; simp [Model.leaves,nLeaves]
    | opF a b ha hb | opG a b ha hb =>
      intro p
      simp only [Model.leaves,nLeaves]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ha _) (hb _))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (aux s _) (aux t _))

lemma best_model (s t : YBTerm) : ∃ M : Model, MaximalMarks M s t := by
  classical
  let U : Model := ⟨Unit, Unit, fun _ _ => (), fun _ _ => (),
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,fun _ => Equiv.refl _,
    fun _ _ _ => rfl,fun _ => (),()⟩
  let P := fun n => ∃ M : Model, M.small ∧ (M.marks s t).card = n
  have hu : P (U.marks s t).card := ⟨U,⟨inferInstanceAs (Finite Unit),
    inferInstanceAs (Finite Unit)⟩,rfl⟩
  obtain ⟨M,hM,hm⟩ := Nat.findGreatest_spec (bound_marks U s t) hu
  refine ⟨M,hM,?_⟩
  intro N hN
  rw [hm]
  exact Nat.le_findGreatest (bound_marks N s t) (show P _ from ⟨N,hN,rfl⟩)

section Lift

variable (M : Model) {G H : Type} [Group G] [Group H]

abbrev Fibre (M : Model) (G : Type) := M.B × (M.P → G)

def upF (x y : Fibre M G) : Fibre M G :=
  (M.f x.1 y.1, fun q => y.2 (M.step x.1 q))

def upG (x y : Fibre M G) : Fibre M G :=
  (M.g x.1 y.1, fun p =>
    let q := (M.step (M.f x.1 y.1)).symm p
    let d := y.2 (M.step x.1 q)
    d⁻¹ * x.2 q * d)

def upStep (x : Fibre M G) : Equiv.Perm (M.P × G) where
  toFun z := (M.step x.1 z.1, z.2 * x.2 z.1)
  invFun z := ((M.step x.1).symm z.1, z.2 * (x.2 ((M.step x.1).symm z.1))⁻¹)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

lemma up_yb (G : Type) [Group G] :
    IsYangBaxter (upF M (G := G)) (upG M) := by
  obtain ⟨hf,hm,hg⟩ := M.yb
  refine ⟨?_,?_,?_⟩
  · intro x y z
    exact Prod.ext (hf x.1 y.1 z.1) (funext fun p => congrArg z.2 (M.law _ _ p))
  · intro x y z
    refine Prod.ext (hm x.1 y.1 z.1) ?_
    funext p
    obtain ⟨q,rfl⟩ := (M.step (M.f x.1 (M.f y.1 z.1))).surjective p
    simp only [upF,upG,hf,Equiv.symm_apply_apply,M.law]
  · intro x y z
    refine Prod.ext (hg x.1 y.1 z.1) ?_
    funext p
    obtain ⟨q,rfl⟩ := (M.step (M.f (M.g x.1 y.1) z.1)).surjective p
    obtain ⟨r,rfl⟩ := (M.step (M.f x.1 y.1)).surjective q
    have e := M.law (M.f x.1 y.1) (M.f (M.g x.1 y.1) z.1) r
    rw [hf,hm] at e
    conv => rhs; rw [← e]
    simp only [upF,upG,Equiv.symm_apply_apply,M.law]
    group

lemma up_law (x y : Fibre M G) (p : M.P × G) :
    upStep M (upG M x y) (upStep M (upF M x y) p) =
      upStep M y (upStep M x p) := by
  apply Prod.ext
  · exact M.law x.1 y.1 p.1
  · simp [upStep,upF,upG,mul_assoc]

def liftModel (init : M.P × ℕ → G) : Model where
  B := Fibre M G
  P := M.P × G
  f := upF M
  g := upG M
  yb := up_yb M G
  step := upStep M
  law := up_law M
  vals n := (M.vals n, fun p => init (p,n))
  root := (M.root,1)

lemma lift_small (h : M.small) [Finite G] (init : M.P × ℕ → G) :
    (liftModel M init).small := by
  obtain ⟨hb,hp⟩ := h
  exact ⟨inferInstanceAs (Finite (Fibre M G)), inferInstanceAs (Finite (M.P × G))⟩

def forgetMark (m : (M.P × G) × ℕ) : M.P × ℕ := (m.1.1,m.2)

def sendMark (k : G →* H) (m : (M.P × G) × ℕ) : (M.P × H) × ℕ :=
  ((m.1.1,k m.1.2),m.2)

lemma value_f (N : Model) (s t : YBTerm) :
    N.value (.opF s t) = N.f (N.value s) (N.value t) := rfl

lemma lift_value (init : M.P × ℕ → G) (s : YBTerm) :
    ((liftModel M init).value s : Fibre M G).1 = M.value s := by
  induction s with
  | var => rfl
  | opF s t hs ht => exact congrArg₂ M.f hs ht
  | opG s t hs ht => exact congrArg₂ M.g hs ht

lemma lift_map (init : M.P × ℕ → G) (k : G →* H) (s : YBTerm) (p : M.P) :
    ((liftModel M (k ∘ init)).value s : Fibre M H).2 p =
      k (((liftModel M init).value s : Fibre M G).2 p) := by
  induction s generalizing p with
  | var n => rfl
  | opF s t hs ht =>
    change (upF M ((liftModel M (k ∘ init)).value s : Fibre M H)
      ((liftModel M (k ∘ init)).value t)).2 p =
      k ((upF M ((liftModel M init).value s : Fibre M G) ((liftModel M init).value t)).2 p)
    simp only [upF,lift_value,ht]
  | opG s t hs ht =>
    change (upG M ((liftModel M (k ∘ init)).value s : Fibre M H)
      ((liftModel M (k ∘ init)).value t)).2 p =
      k ((upG M ((liftModel M init).value s : Fibre M G) ((liftModel M init).value t)).2 p)
    simp only [upG,lift_value,hs,ht,map_mul,map_inv]

open scoped Classical in
lemma image_marks (A B : Model) (r : A.P → B.P)
    (h : ∀ s p, r (A.step (A.value s) p) = B.step (B.value s) (r p))
    (hr : r A.root = B.root) (s t : YBTerm) :
    (A.marks s t).image (fun m => (r m.1,m.2)) = B.marks s t := by
  have hinv (s : YBTerm) (p : A.P) :
      r ((A.step (A.value s)).symm p) = (B.step (B.value s)).symm (r p) := by
    apply (B.step (B.value s)).injective
    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have aux (w : YBTerm) (p : A.P) :
      (A.leaves w p).image (fun m => (r m.1,m.2)) = B.leaves w (r p) := by
    induction w generalizing p with
    | var => simp [Model.leaves]
    | opF s t hs ht =>
      simp only [Model.leaves, Finset.image_union,hs,ht,h]
    | opG s t hs ht =>
      simp only [Model.leaves, Finset.image_union,hs,ht,h,← value_f,hinv]
  simp only [Model.marks, Finset.image_union, aux, hr]

open scoped Classical in
lemma marks_project (init : M.P × ℕ → G) (s t : YBTerm) :
    (((liftModel M init).marks s t : Finset ((M.P × G) × ℕ)).image (forgetMark M)) =
      M.marks s t := by
  refine image_marks (liftModel M init) M (fun p => (p : M.P × G).1) ?_ rfl s t
  intro w p
  exact congrArg (fun x => M.step x (p : M.P × G).1) (lift_value M init w)

lemma marks_map (init : M.P × ℕ → G) (k : G →* H) (s t : YBTerm) (m : (M.P × G) × ℕ)
    (hm : m ∈ (liftModel M init).marks s t) :
    sendMark M k m ∈ (liftModel M (k ∘ init)).marks s t := by
  classical
  let r : (liftModel M init).P → (liftModel M (k ∘ init)).P :=
    fun p => ((p : M.P × G).1, k (p : M.P × G).2)
  have eq : ∀ w p, r ((liftModel M init).step ((liftModel M init).value w) p) =
      (liftModel M (k ∘ init)).step ((liftModel M (k ∘ init)).value w) (r p) := by
    intro w p
    apply Prod.ext
    · exact congrArg (fun x => M.step x (p : M.P × G).1)
        ((lift_value M init w).trans (lift_value M (k ∘ init) w).symm)
    · change k ((p : M.P × G).2 * ((liftModel M init).value w : Fibre M G).2
          (p : M.P × G).1) =
        k (p : M.P × G).2 * ((liftModel M (k ∘ init)).value w : Fibre M H).2
          (p : M.P × G).1
      rw [map_mul,lift_map]
  rw [← image_marks _ _ r eq (Prod.ext rfl (map_one k))]
  exact Finset.mem_image_of_mem (fun z => (r z.1,z.2)) hm

end Lift

def FitsLetters {I : Type} (S : Finset (FreeGroup I)) (u : I → Equiv.Perm S) : Prop :=
  ∀ (i : I) (p : S), FreeGroup.of i * p.val ∈ S →
    (u i p).val = FreeGroup.of i * p.val

lemma fit_letters {I : Type} (S : Finset (FreeGroup I)) : ∃ u, FitsLetters S u := by
  classical
  have h : ∀ i : I, ∃ v : Equiv.Perm S, ∀ p : S, FreeGroup.of i * p.val ∈ S →
      (v p).val = FreeGroup.of i * p.val := by
    intro i
    let L := {p : S // FreeGroup.of i * p.val ∈ S}
    let l : L → S := fun p => p.val
    let r : L → S := fun p => ⟨FreeGroup.of i * p.val.val, p.property⟩
    have hr : Function.Injective r := by
      intro a b e
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val e)))
    obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair l r Subtype.val_injective hr
    exact ⟨v, fun p hp => congrArg Subtype.val (hv ⟨p,hp⟩)⟩
  choose v hv using h
  exact ⟨v,hv⟩

lemma fit_word {I : Type} (x p : FreeGroup I) :
    ∃ S : Finset (FreeGroup I), p ∈ S ∧ x * p ∈ S ∧
      ∀ T : Finset (FreeGroup I), S ⊆ T → ∀ u, FitsLetters T u →
        ∀ q : T, q.val = p → (FreeGroup.lift u x q).val = x * p := by
  classical
  induction x using FreeGroup.induction_on generalizing p with
  | C1 =>
    refine ⟨{p}, by simp, by simp, ?_⟩
    intro T ht u hu q hq
    simp [Equiv.Perm.one_apply,hq]
  | of i =>
    refine ⟨{p, FreeGroup.of i * p}, by simp, by simp, ?_⟩
    intro T ht u hu q hq
    subst p
    rw [FreeGroup.lift_apply_of]
    exact hu i q (ht (by simp))
  | inv_of i _ =>
    let v := (FreeGroup.of i)⁻¹ * p
    refine ⟨{p,v}, by simp, by simp [v], ?_⟩
    intro T ht u hu q hq
    let r : T := ⟨v,ht (by simp)⟩
    have hr : FreeGroup.of i * r.val = p := by simp [r,v]
    have he : u i r = q := Subtype.ext ((hu i r (by rw [hr]; exact ht (by simp))).trans
      (hr.trans hq.symm))
    rw [map_inv, FreeGroup.lift_apply_of, ← he, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  | mul x y hx hy =>
    obtain ⟨A,ha,ha',hA⟩ := hx (y*p)
    obtain ⟨B,hb,hb',hB⟩ := hy p
    rw [mul_assoc]
    refine ⟨A ∪ B, Finset.mem_union_right _ hb, Finset.mem_union_left _ ha', ?_⟩
    intro T ht u hu q hq
    rw [map_mul, Equiv.Perm.mul_apply]
    exact hA T (fun _ h => ht (Finset.mem_union_left _ h)) u hu _
      (hB T (fun _ h => ht (Finset.mem_union_right _ h)) u hu q hq)

lemma free_separate {I : Type} {a b : FreeGroup I}
    (h : ∀ (G : Type) [Group G] [Finite G] (k : FreeGroup I →* G), k a = k b) :
    a = b := by
  classical
  obtain ⟨A,ha,_,hA⟩ := fit_word a 1
  obtain ⟨B,_,_,hB⟩ := fit_word b 1
  let S := A ∪ B
  let q : S := ⟨1,Finset.mem_union_left _ ha⟩
  obtain ⟨u,hu⟩ := fit_letters S
  have h1 := hA S Finset.subset_union_left u hu q rfl
  have h2 := hB S Finset.subset_union_right u hu q rfl
  rw [h _ (FreeGroup.lift u)] at h1
  exact mul_right_cancel (h1.symm.trans h2)

abbrev Letters (M : Model) := M.P × ℕ

def freeModel (M : Model) : Model :=
  liftModel M (FreeGroup.of : Letters M → FreeGroup (Letters M))

def FiniteEq (s t : YBTerm) : Prop :=
  ∀ (X : Type) [Finite X] (f g : X → X → X), IsYangBaxter f g →
    ∀ ρ : ℕ → X, s.eval f g ρ = t.eval f g ρ

lemma free_value (M : Model) (h : M.small) (s t : YBTerm) (eq : FiniteEq s t) :
    (freeModel M).value s = (freeModel M).value t := by
  apply Prod.ext
  · have : Finite M.B := h.1
    exact (lift_value M FreeGroup.of s).trans
      ((eq M.B M.f M.g M.yb M.vals).trans (lift_value M FreeGroup.of t).symm)
  · funext p
    apply free_separate
    intro G _ _ k
    let N := liftModel M (k ∘ FreeGroup.of)
    have : Finite N.B := (lift_small M h (k ∘ FreeGroup.of)).1
    have hst : N.value s = N.value t := eq N.B N.f N.g N.yb N.vals
    exact (lift_map M FreeGroup.of k s p).symm.trans
      ((congrArg (fun x : Fibre M G => x.2 p) hst).trans (lift_map M FreeGroup.of k t p))

lemma same_anchor (M : Model) (s t : YBTerm) (best : MaximalMarks M s t)
    {m n : (M.P × FreeGroup (Letters M)) × ℕ}
    (hm : m ∈ (freeModel M).marks s t) (hn : n ∈ (freeModel M).marks s t)
    (h : forgetMark M m = forgetMark M n) : m.1.2 = n.1.2 := by
  classical
  apply free_separate
  intro G _ _ k
  let N := liftModel M (k ∘ FreeGroup.of)
  let S : Finset ((M.P × G) × ℕ) := N.marks s t
  have hi : Set.InjOn (forgetMark M (G := G)) (↑S) := by
    apply Finset.card_image_iff.mp
    apply Nat.le_antisymm Finset.card_image_le
    exact (best.2 N (lift_small M best.1 (k ∘ FreeGroup.of))).trans_eq
      (congrArg Finset.card (marks_project M (k ∘ FreeGroup.of) s t)).symm
  have e : sendMark M k m = sendMark M k n := by
    apply hi
    · exact marks_map M FreeGroup.of k s t m hm
    · exact marks_map M FreeGroup.of k s t n hn
    · exact h
  exact congrArg (fun z : (M.P × G) × ℕ => z.1.2) e

lemma anchors (M : Model) (s t : YBTerm) (best : MaximalMarks M s t) :
    ∃ start : Letters M → FreeGroup (Letters M),
      ∀ m ∈ ((freeModel M).marks s t : Finset ((M.P × FreeGroup (Letters M)) × ℕ)),
        start (forgetMark M m) = m.1.2 ∧ forgetMark M m ∈ M.marks s t := by
  classical
  let S : Finset ((M.P × FreeGroup (Letters M)) × ℕ) := (freeModel M).marks s t
  have he : S.image (forgetMark M) = M.marks s t := marks_project M FreeGroup.of s t
  have hex : ∀ i : Letters M, ∃ a : FreeGroup (Letters M),
      ∀ m ∈ S, forgetMark M m = i → a = m.1.2 := by
    intro i
    by_cases hi : i ∈ M.marks s t
    · rw [← he] at hi
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨n.1.2,fun m hm e => same_anchor M s t best hn hm e.symm⟩
    · refine ⟨1, ?_⟩
      intro m hm e
      exact (hi (he ▸ e ▸ Finset.mem_image_of_mem (forgetMark M) hm)).elim
  choose start hstart using hex
  refine ⟨start,?_⟩
  intro m hm
  refine ⟨hstart _ m hm rfl,?_⟩
  rw [← he]
  exact Finset.mem_image_of_mem _ hm

lemma free_square (M : Model) {X : Type} (f g : X → X → X)
    (E : EdgeSet (FreeGroup (Letters M)) X) (he : Consistent f g E)
    (x y : (freeModel M).B) (p : (freeModel M).P) (u v : X)
    (h1 : E (p : M.P × FreeGroup (Letters M)).2
      (((freeModel M).step x p) : M.P × FreeGroup (Letters M)).2 u)
    (h2 : E (((freeModel M).step x p) : M.P × FreeGroup (Letters M)).2
      (((freeModel M).step y ((freeModel M).step x p)) : M.P × FreeGroup (Letters M)).2 v) :
    let N := freeModel M
    let b := N.step (N.f x y) p
    E (p : M.P × FreeGroup (Letters M)).2 (b : M.P × FreeGroup (Letters M)).2 (f u v) ∧
      E (b : M.P × FreeGroup (Letters M)).2
        ((N.step (N.g x y) b) : M.P × FreeGroup (Letters M)).2 (g u v) := by
  let N := freeModel M
  let z := N.step x p
  let snd : N.P → FreeGroup (Letters M) := fun q => (q : M.P × FreeGroup (Letters M)).2
  have eq1 : snd p * ((snd z)⁻¹ * snd (N.step y z)) = snd (N.step (N.f x y) p) :=
    congrArg (fun a => snd p * a)
      (inv_mul_cancel_left (snd z)
        ((y : Fibre M (FreeGroup (Letters M))).2 (z : M.P × FreeGroup (Letters M)).1))
  have hh : E (snd p) (snd p * ((snd z)⁻¹ * snd (N.step y z))) (f u v) ∧
      E (snd p * ((snd z)⁻¹ * snd (N.step y z))) (snd (N.step y z)) (g u v) :=
    he.square h1 h2
  rw [eq1] at hh
  change E (snd p) (snd (N.step (N.f x y) p)) (f u v) ∧
    E (snd (N.step (N.f x y) p)) (snd (N.step (N.g x y) (N.step (N.f x y) p))) (g u v)
  rw [N.law]
  exact hh

lemma propagate (M : Model) {X : Type} (f g : X → X → X) (ρ : ℕ → X)
    (E : EdgeSet (FreeGroup (Letters M)) X) (he : Consistent f g E)
    (s : YBTerm) (p : M.P) (a : FreeGroup (Letters M))
    (hs : ∀ m ∈ ((freeModel M).leaves s (p,a) : Finset ((M.P × FreeGroup (Letters M)) × ℕ)),
      E m.1.2 (m.1.2 * FreeGroup.of (forgetMark M m)) (ρ m.2)) :
    E a (a * ((freeModel M).value s : Fibre M (FreeGroup (Letters M))).2 p)
      (s.eval f g ρ) := by
  classical
  let N := freeModel M
  let snd : N.P → FreeGroup (Letters M) := fun q => (q : M.P × FreeGroup (Letters M)).2
  have aux (w : YBTerm) (q : N.P)
      (h : ∀ m ∈ (N.leaves w q : Finset ((M.P × FreeGroup (Letters M)) × ℕ)),
        E m.1.2 (m.1.2 * FreeGroup.of (forgetMark M m)) (ρ m.2)) :
      E (snd q) (snd (N.step (N.value w) q)) (w.eval f g ρ) := by
    induction w generalizing q with
    | var n =>
      rw [Model.leaves] at h
      exact h (q,n) (Finset.mem_singleton_self _)
    | opF x y hx hy =>
      rw [Model.leaves] at h
      have h1 := hx q (fun m hm => h m (Finset.mem_union_left _ hm))
      have h2 := hy (N.step (N.value x) q) (fun m hm => h m (Finset.mem_union_right _ hm))
      exact (free_square M f g E he (N.value x) (N.value y) q _ _ h1 h2).1
    | opG x y hx hy =>
      let e := N.step (N.f (N.value x) (N.value y))
      obtain ⟨b,rfl⟩ := e.surjective q
      rw [Model.leaves] at h
      simp only [e,Equiv.symm_apply_apply] at h
      have h1 := hx b (fun m hm => h m (Finset.mem_union_left _ hm))
      have h2 := hy (N.step (N.value x) b) (fun m hm => h m (Finset.mem_union_right _ hm))
      exact (free_square M f g E he (N.value x) (N.value y) b _ _ h1 h2).2
  exact aux s (p,a) hs

end YBProof

open YBProof

theorem OMA.solution : type_of% @OMA.S_mo_320022.main := by
  classical
  intro s t eq X f g h ρ
  obtain ⟨M, best⟩ := best_model s t
  obtain ⟨start, hs⟩ := anchors M s t best
  have rules := braid_charts (Letters M) X f g h
  obtain ⟨E, he, hi⟩ := assemble_paths f g rules (join_paths f g rules
    (factor_inf _) (join_independent _ _) (span_overlap _ _))
    (M.marks s t) start (fun i => ρ i.2)
  have leaves : ∀ m ∈ ((freeModel M).marks s t : Finset ((M.P × FreeGroup (Letters M)) × ℕ)),
      E m.1.2 (m.1.2 * FreeGroup.of (forgetMark M m)) (ρ m.2) := by
    intro m hm
    obtain ⟨h1,h2⟩ := hs m hm
    have hx := hi _ h2
    rw [h1] at hx
    exact hx
  have es := propagate M f g ρ E he s M.root 1 (fun m hm =>
    leaves m (Finset.mem_union_left _ hm))
  have et := propagate M f g ρ E he t M.root 1 (fun m hm =>
    leaves m (Finset.mem_union_right _ hm))
  rw [free_value M best.1 s t eq] at es
  exact he.unique es et
