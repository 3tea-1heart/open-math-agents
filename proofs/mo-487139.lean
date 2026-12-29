import OMAStatements.S_mo_487139
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

namespace Frog
open OMA.S_mo_487139 Finset

lemma hop_eq {p : Population} {x y : Nat} (h : x < y) (hp : 0 < p x) (z : Nat) :
    hop p x y z + (if z = x then 1 else 0) = p z + (if z = y then 1 else 0) := by
  by_cases hx : z = x
  · subst z; simp [hop,ne_of_lt h]; omega
  · simp [hop,hx]; split <;> omega

def total (p : Population) (S : Finset Nat) := ∑ z ∈ S, p z

lemma totalHop {p : Population} {x y : Nat} (h : x < y) (hp : 0 < p x) (S : Finset Nat) :
    total (hop p x y) S + (if x ∈ S then 1 else 0) = total p S + (if y ∈ S then 1 else 0) := by
  simpa [total,Finset.sum_add_distrib] using
    (Finset.sum_congr rfl (fun z (_ : z ∈ S) => hop_eq h hp z))

lemma occAux {n} {p q : Population} {ms} (h : Plays n p ms q) (z : Nat) : p z ≤ (ms.map Prod.fst).count z + q z := by
  induction h with
  | done => simp
  | @step p q x y rest hxy hy hn tail ih =>
    have H := hop_eq hxy (by omega : 0 < p x) z
    by_cases hz : z = x
    · subst z
      simp only [List.map_cons,List.count_cons_self]
      simp [ne_of_lt hxy] at H
      omega
    · simp [List.count_cons,beq_iff_eq,hz,Ne.symm hz]
      simp [hz] at H
      omega

lemma occ_le {n} {p : Population} {ms} (h : Plays n p ms (pile n n)) (z : Nat) (hz : z < n) : p z ≤ (ms.map Prod.fst).count z := by
  simpa [pile,ne_of_lt hz] using occAux h z

def capacity (l : List Nat) (s e : Nat) := ∑ t ∈ Finset.Ico s e, (l.count t - (e-1-t))

lemma nextCap (x : Nat) (l : List Nat) (s e : Nat) : capacity (x::l) s e = capacity l s e + (if x ∈ Finset.Ico s e ∧ e-1-x ≤ l.count x then 1 else 0) := by
  unfold capacity
  have eq : ∀ t ∈ Finset.Ico s e, (x::l).count t - (e-1-t) = l.count t - (e-1-t) + (if t=x then (if e-1-x ≤ l.count x then 1 else 0) else 0) := by
    intro t _
    by_cases h : t=x
    · subst t; simp; split <;> omega
    · simp [h,Ne.symm h]
  rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib]
  simp
  split <;> split <;> simp_all

lemma capRun {n} {p q : Population} {ms} (h : Plays n p ms q) (s e : Nat) (hs : s ≤ e) (he : e ≤ n) :
    (∀ z < n, q z = 0) → min (e-s) (total p (Finset.range s)) + total p (Finset.Ico s e) ≤ capacity (ms.map Prod.fst) s e := by
  induction h with
  | done p =>
    intro ht
    have h1 : total p (Finset.range s) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have := Finset.mem_range.mp hz
      exact ht z (by omega)
    have h2 : total p (Finset.Ico s e) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have := (Finset.mem_Ico.mp hz).2
      exact ht z (by omega)
    simp [h1,h2]
  | @step p q x y rest hxy hy hn tail ih =>
    intro ht
    have hi := ih ht
    have h1 := totalHop hxy (by omega : 0 < p x) (Finset.range s)
    have h2 := totalHop hxy (by omega : 0 < p x) (Finset.Ico s e)
    have ha := occAux (Plays.step hxy hy hn tail) x
    rw [ht x (by omega)] at ha
    have hb : x < s → p x ≤ total p (Finset.range s) := by
      intro hxs
      exact Finset.single_le_sum (fun b _ => Nat.zero_le (p b)) (Finset.mem_range.mpr hxs)
    simp only [Finset.mem_range,Finset.mem_Ico] at h1 h2
    simp only [List.map_cons,List.count_cons_self,add_zero] at ha
    rw [List.map_cons,nextCap]
    simp only [Finset.mem_Ico]
    split <;> split at h1 <;> split at h1 <;> split at h2 <;> split at h2 <;> omega

lemma capStart {n} {ms} (h : Plays n (pile 0 n) ms (pile n n)) (s e : Nat) (hs : 0<s) (hse : s≤e) (he : e≤n) : e-s ≤ capacity (ms.map Prod.fst) s e := by
  have hh := capRun h s e hse he (fun z hz => by simp [pile,ne_of_lt hz])
  simpa [total,pile,hs,show ¬s≤0 by omega, Nat.min_eq_left (by omega : e-s≤n)] using hh


-- The first position contributing to the capacity separates two smaller intervals.
lemma cutAt (l : List ℕ) (s e : ℕ) (hc : 0 < capacity l s e) :
    ∃ x, s≤x ∧ x<e ∧ capacity l s e + (e-1-x) = l.count x + capacity l (x+1) e := by
  have w : ∃ x, s≤x ∧ x<e ∧ e-1-x < l.count x := by
    by_contra! h
    have : capacity l s e = 0 := sum_eq_zero fun i hi =>
      Nat.sub_eq_zero_of_le (h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    omega
  let x := Nat.find w
  obtain ⟨a,b,c⟩ : s≤x ∧ x<e ∧ e-1-x < l.count x := Nat.find_spec w
  have z : (∑ i ∈ Ico s x, (l.count i - (e-1-i))) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨p,q⟩ := mem_Ico.mp hi
    apply Nat.sub_eq_zero_of_le
    exact le_of_not_gt fun h => q.not_ge (Nat.find_min' w ⟨p,by omega,h⟩)
  refine ⟨x,a,b,?_⟩
  unfold capacity
  rw [← sum_Ico_consecutive _ a b.le,z,sum_eq_sum_Ico_succ_bot b]
  omega

-- Keep the depth free. The two bounds at depth k sum to the one at k+1.
lemma estimate {n : ℕ} (l : List ℕ)
    (H : ∀ s e, 0<s → s≤e → e≤n → e-s ≤ capacity l s e)
    (k s e : ℕ) (hs : 0<s) (he : s≤e) (hn : e≤n) :
    (e-s+1)*k + 1 + capacity l s e ≤ (∑ i ∈ Ico s e, l.count i) + (e-s) + 2^k := by
  induction k generalizing s e with
  | zero =>
    have : capacity l s e ≤ ∑ i ∈ Ico s e, l.count i :=
      sum_le_sum fun i _ => Nat.sub_le _ _
    rw [pow_zero,Nat.mul_zero]
    omega
  | succ k ih =>
    rcases he.eq_or_lt with rfl|lt
    · have h : k+1<2^(k+1) := Nat.lt_two_pow_self
      simpa [capacity] using Nat.succ_le_of_lt h
    obtain ⟨x,a,b,c⟩ := cutAt l s e (lt_of_lt_of_le (by omega) (H s e hs lt.le hn))
    have L := ih s x hs a (by omega)
    have R := ih (x+1) e (by omega) b hn
    have := H s x hs a (by omega)
    have eq : (e-s+1)*k = (x-s+1)*k + (e-(x+1)+1)*k := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.mul_succ,eq,pow_succ,← sum_Ico_consecutive l.count a b.le,sum_eq_sum_Ico_succ_bot b]
    omega

lemma lower {n ms} (hn : 0<n) (h : Plays n (pile 0 n) ms (pile n n)) (k : ℕ) :
    1+n*(k+1) ≤ ms.length + 2^k := by
  have totalBound (l : List ℕ) : (∑ i ∈ Ico 0 n, l.count i) ≤ l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.count_cons,beq_iff_eq,sum_add_distrib,List.length_cons]
      simp only [sum_ite_eq]
      split <;> omega
  let l := ms.map Prod.fst
  have t := totalBound l
  rw [sum_eq_sum_Ico_succ_bot hn,zero_add] at t
  have len : l.length = ms.length := List.length_map _
  have a : n ≤ l.count 0 := by simpa [pile,l] using occ_le h 0 hn
  have c : n-1 ≤ capacity l 1 n := capStart h 1 n (by decide) hn le_rfl
  have b := estimate l (capStart h) k 1 n (by decide) hn le_rfl
  rw [show n-1+1=n by omega] at b
  rw [Nat.mul_succ]
  omega

lemma chain {f p q r u v} (h : Plays f p u q) (h' : Plays f q v r) : Plays f p (u ++ v) r := by
  induction h with
  | done => exact h'
  | step hxy hy hf tail ih => exact Plays.step hxy hy hf (ih h')

def two (x y a b : Nat) (p : Population) := pile x a + pile y b + p

lemma send (f x y k r c : Nat) (p : Population) (hxy : x<y) (hf : y≤f) (hr : y≤x+r+1) :
    ∃ l, l.length = k ∧ Plays f (two x y (k+r) c p) l (two x y r (c+k) p) := by
  induction k generalizing c with
  | zero => exact ⟨[],rfl,by simpa using Plays.done (finish := f) (two x y r c p)⟩
  | succ k ih =>
    obtain ⟨l,hl,h⟩ := ih (c+1)
    have eq : hop (two x y (k+1+r) c p) x y = two x y (k+r) (c+1) p := by
      funext j
      simp only [hop,two,Pi.add_apply,pile]
      by_cases hj : j = x
      · subst j; simp [ne_of_lt hxy]; omega
      · simp [hj]; split <;> omega
    have he : c+1+k = c+(k+1) := by omega
    rw [he] at h
    refine ⟨(x,y)::l,by simp [hl],Plays.step hxy ?_ hf (eq.symm ▸ h)⟩
    simp [two,pile,Pi.add_apply,ne_of_lt hxy]; omega


lemma singletonPlay (s f : ℕ) (h : s+1≤f) (p : Population) :
    ∃ l, l.length=1 ∧ Plays f (pile s 1+p) l (pile (s+1) 1+p) := by
  have z (x : ℕ) : pile x 0=0 := by funext i; simp [pile]
  simpa [two,z] using send f s (s+1) 1 0 0 p (by omega) h (by omega)

-- Recursing on an arbitrary sub-board with spectators absorbs both padding and shifting.
lemma upper (k n : ℕ) (hn : 0<n) (lo : 2^k≤2*n) (hi : n≤2^k)
    (s f : ℕ) (hf : s+n≤f) (p : Population) :
    ∃ l, l.length+2^k=1+n*(k+1) ∧ Plays f (pile s n+p) l (pile (s+n) n+p) := by
  induction k generalizing n s p with
  | zero =>
    rw [pow_zero] at hi
    obtain rfl : n=1 := by omega
    obtain ⟨l,e,h⟩ := singletonPlay s f hf p
    exact ⟨l,by rw [e] <;> decide,h⟩
  | succ k ih =>
    rw [pow_succ] at lo hi ⊢
    by_cases z : n=1
    · subst n
      have : k<2^k := Nat.lt_two_pow_self
      obtain rfl : k=0 := by omega
      obtain ⟨l,e,h⟩ := singletonPlay s f hf p
      exact ⟨l,by rw [e] <;> decide,h⟩
    obtain ⟨a,b,ha,hb,d,g,rfl⟩ : ∃ a b : ℕ, 0<a ∧ 0<b ∧ a≤b ∧ b≤a+1 ∧ n=a+b :=
      ⟨n/2,n-n/2,by omega,by omega,by omega,by omega,by omega⟩
    have small : 2^k ≤ 2*a := by
      cases k with
      | zero => simp; omega
      | succ k => rw [pow_succ] at lo ⊢; omega
    let t := s+a
    let y := s+(a+b)
    let q := pile y 1+p
    obtain ⟨u,eu,pu⟩ := send f s t (b-1) a 0 q (by omega) (by omega) (by omega)
    obtain ⟨v,ev,pv⟩ := send f t y (a-1) b 1 p (by omega) hf (by omega)
    obtain ⟨l,el,pl⟩ := ih a ha small (by omega) s (by omega) (pile t (b-1)+q)
    obtain ⟨r,er,pr⟩ := ih b hb (by omega) (by omega) t (by omega) (pile y a+p)
    rw [show t+b=y by omega] at pr
    have h₀ : hop (pile s (a+b)+p) s y = two s t (b-1+a) 0 q := by
      funext i
      simp only [hop,two,pile,q,Pi.add_apply]
      split_ifs <;> omega
    have h₁ : two s t a (0+(b-1)) q = pile s a + (pile t (b-1)+q) := by
      simp [two,add_assoc]
    have h₂ : pile t a + (pile t (b-1)+q) = two t y (a-1+b) 1 p := by
      funext i
      simp only [two,pile,q,Pi.add_apply]
      split_ifs <;> omega
    have h₃ : two t y b (1+(a-1)) p = pile t b + (pile y a+p) := by
      simp [two,add_assoc,show 1+(a-1)=a by omega]
    have h₄ : pile y b + (pile y a+p) = pile y (a+b)+p := by
      funext i
      simp only [pile,Pi.add_apply]
      split <;> omega
    rw [← h₀,h₁] at pu
    rw [← h₂,h₃] at pv
    rw [h₄] at pr
    refine ⟨(s,y)::(u++l++v++r),?_,Plays.step (by omega : s<y) ?_ hf
      (chain (chain (chain pu pl) pv) pr)⟩
    · simp only [List.length_cons,List.length_append,eu,ev]
      rw [Nat.mul_succ (a+b) (k+1),Nat.add_mul]
      omega
    · simp [pile]; omega

end Frog

open OMA.S_mo_487139 in
theorem OMA.solution : type_of% @OMA.S_mo_487139.main := by
  intro n hn
  have lo : 2^Nat.clog 2 n ≤ 2*n := by
    cases h : Nat.clog 2 n with
    | zero => rw [pow_zero]; omega
    | succ k =>
      have := Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)
      rw [pow_succ]; omega
  obtain ⟨l,e,h⟩ := Frog.upper _ n hn lo (Nat.le_pow_clog (by decide) n) 0 n (by omega) 0
  simp only [zero_add,add_zero] at h
  refine ⟨⟨l,by unfold conjecturedCount; omega,h⟩,?_⟩
  rintro m ⟨moves,rfl,H⟩
  have := Frog.lower hn H (Nat.clog 2 n)
  unfold conjecturedCount
  omega
