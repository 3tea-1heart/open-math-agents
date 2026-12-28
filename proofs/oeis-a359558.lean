import OMAStatements.S_oeis_a359558
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.List.Defs
open OMA.S_oeis_a359558 Finset

def V (l : List ℕ) := (l.map weight).sum
abbrev Desc (l : List ℕ) := l.Pairwise (· > ·)
lemma sumCons (x l) : V (x::l) = weight x + V l := by simp [V]
lemma pos (i) : 1 ≤ weight i := Nat.fib_pos.2 (by omega)
lemma mono : StrictMono weight := Nat.fib_add_two_strictMono
lemma fib (n) : weight (n+2) = weight n + weight (n+1) := Nat.fib_add_two (n:=n+2)
lemma pair {i j : ℕ} (h : j < i) : weight i + weight j ≤ weight (i+1) := by
  cases i with
  | zero => omega
  | succ i =>
    change weight (i+1) + weight j ≤ weight (i+2)
    rw [fib,add_comm]
    exact Nat.add_le_add_right (mono.monotone (by omega)) _

-- The top index is either the greedy choice or one below it.
def bit : List ℕ → Bool
  | [] => false
  | a::l => decide (weight (a+1) ≤ V (a::l))
lemma cap (a l) (p : Desc (a::l)) : V (a::l) < weight (a+2) := by
  induction l generalizing a with
  | nil => rw [sumCons,fib]; have := pos (a+1); change weight a + 0 < _; omega
  | cons b l ih =>
    obtain ⟨q,h⟩ := List.pairwise_cons.mp p
    have z := ih b h
    have := mono.monotone (show b+2 ≤ a+1 by have := q b (by simp); omega)
    rw [sumCons,fib]; omega

lemma cross {a i l r} (p : Desc (a::l)) (e : V (a::l)=V (i::r)) (t : a<i) :
    i=a+1 ∧ bit (a::l)=true ∧ bit (i::r)=false := by
  have z := cap _ _ p
  have u : weight i ≤ V (i::r) := by rw [sumCons]; omega
  have q := mono.lt_iff_lt.mp (show weight i < weight (a+2) by omega)
  obtain rfl : i=a+1 := by omega
  refine ⟨rfl,?_,?_⟩ <;> simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not,Nat.add_assoc,Nat.reduceAdd] <;> omega

lemma agree {a i l r} (p : Desc (a::l)) (q : Desc (i::r)) (e : V (a::l)=V (i::r))
    (b : bit (a::l)=bit (i::r)) : a=i := by
  rcases lt_trichotomy a i with h|h|h
  · obtain ⟨-,u,v⟩ := cross p e h
    simp [u,v] at b
  · exact h
  obtain ⟨-,u,v⟩ := cross q e.symm h
  simp [u,v] at b

-- Three labels suffice for the last four terms. A nongreedy top
-- followed by a gap can share label 0 with two greedy choices.
def label : List ℕ → Fin 3
  | a::b::l => if bit (a::b::l) then if b+1=a then 2 else 0
               else if bit (b::l) then 1 else 0
  | _ => 0

lemma conflict {a i : ℕ} {l r : List ℕ} (p : Desc (a::l)) (q : Desc (i::r))
    (L : l.length=3) (R : r.length=3) (e : V (a::l)=V (i::r))
    (f : label (a::l)=label (i::r)) (lt : a<i) : False := by
  obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp L
  obtain ⟨j,k,m,rfl⟩ := List.length_eq_three.mp R
  obtain ⟨rfl,u,v⟩ := cross p e lt
  simp only [label,u,v,if_true,Bool.false_eq_true,if_false] at f
  have gap : b+1≠a := by intro h; rw [if_pos h] at f; split at f <;> contradiction
  have low : V [j,k,m] < weight (j+1) := by
    rw [if_neg gap] at f
    by_contra! h
    simp [bit,h] at f
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp p
  obtain ⟨h₃,h₄⟩ := List.pairwise_cons.mp h₂
  have ab : b+1<a := by have := h₁ b (by simp); omega
  have bc : c<b := h₃ c (by simp)
  have cd : d<c := (List.pairwise_cons.mp h₄).1 _ (by simp)
  have h := pair cd
  have z := pos k
  simp only [sumCons,show V []=0 from rfl,add_zero] at e low
  have e₁ : b+2=a := by
    by_contra t
    have := pair (show b+2<a by omega)
    have := mono.monotone (show c+1≤b+1 by omega)
    have := fib b
    omega
  have e₂ : c+1=b := by
    by_contra t
    have := pair (show c+1<b by omega)
    have := pair ab
    omega
  subst a b
  have := fib c
  have := fib (c+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  rcases le_or_gt d j with s|s
  · have := mono.monotone s; omega
  have := mono.monotone (show j+1≤d by omega)
  omega

lemma second {a b : ℕ} {l : List ℕ} (p : Desc (a::b::l)) (h : bit (a::b::l)=true)
    (z : bit (b::l)=false) : b+1=a := by
  have t := (List.pairwise_cons.mp p).1 b (by simp)
  by_contra u
  have := pair (show b+1<a by omega)
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not] at h z
  rw [sumCons] at h
  omega

lemma four {l r : List ℕ} (p : Desc l) (q : Desc r) (L₀ : l.length=4) (R₀ : r.length=4)
    (e : V l=V r) (f : label l=label r) : l=r := by
  obtain ⟨a,l,rfl,L⟩ := List.length_eq_succ_iff.mp L₀
  obtain ⟨i,r,rfl,R⟩ := List.length_eq_succ_iff.mp R₀
  have ha : i=a := le_antisymm (le_of_not_gt (conflict p q L R e f))
    (le_of_not_gt (conflict q p R L e.symm f.symm))
  subst i
  obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp L
  obtain ⟨j,k,m,rfl⟩ := List.length_eq_three.mp R
  have p' := (List.pairwise_cons.mp p).2
  have q' := (List.pairwise_cons.mp q).2
  have g : bit [a,b,c,d]=bit [a,j,k,m] := by simp only [bit,e]
  rw [sumCons a,sumCons a,add_right_inj] at e
  have bj : b=j := by
    simp only [label,g] at f
    cases u : bit [a,j,k,m] with
    | false =>
      rw [u] at f
      apply agree p' q' e
      cases x : bit [b,c,d] <;> cases y : bit [j,k,m] <;> simp [x,y] at f ⊢
    | true =>
      rw [u] at f
      have t := second p (g.trans u)
      have v := second q u
      by_cases h : b+1=a
      · by_cases s : j+1=a
        · omega
        simp [h,s] at f
      have s : j+1≠a := by intro s; simp [h,s] at f
      apply agree p' q' e
      exact (Bool.of_not_eq_false (mt t h)).trans (Bool.of_not_eq_false (mt v s)).symm
  subst j
  have h := pair ((List.pairwise_cons.mp (List.pairwise_cons.mp p').2).1 d (by simp))
  have t := pair ((List.pairwise_cons.mp (List.pairwise_cons.mp q').2).1 m (by simp))
  simp only [sumCons,show V []=0 from rfl,add_zero] at e
  have ck : c=k := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with s|s
    · have := mono.monotone (show c+1≤k from s); have := pos m; omega
    have := mono.monotone (show k+1≤c from s); have := pos d; omega
  subst k
  rw [mono.injective (show weight d=weight m by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a359558.main := by
  intro n s h
  let key (l : List ℕ) := (bit l,label l.tail)
  have inj : Set.InjOn key s := by
    intro l hl r hr e
    obtain ⟨p,L₀,t⟩ := h l hl
    obtain ⟨q,R₀,u⟩ := h r hr
    obtain ⟨a,l,rfl,L⟩ := List.length_eq_succ_iff.mp L₀
    obtain ⟨i,r,rfl,R⟩ := List.length_eq_succ_iff.mp R₀
    have g : V (a::l)=V (i::r) := t.trans u.symm
    obtain rfl := agree p q g (congrArg Prod.fst e)
    rw [sumCons,sumCons,add_right_inj] at g
    exact congrArg _ (four (List.pairwise_cons.mp p).2 (List.pairwise_cons.mp q).2 L R g
      (congrArg Prod.snd e))
  simpa using (card_le_card_of_injOn (t:=univ) key (fun x _ => mem_univ _) inj)
