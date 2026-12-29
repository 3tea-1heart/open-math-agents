import OMAStatements.S_oeis_a183983
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.SuccPred

open OMA.S_oeis_a183983 PowerSeries Finset
open scoped Classical

abbrev Grid (m n : ℕ) := Fin (m+2) × Fin (n+2) → Bool
def bit (x : Bool) : ℕ := if x then 1 else 0
def alt {α : Type} (a b : α) (k : ℕ) := if k%2=0 then a else b

theorem pair (a b k : ℕ) : alt a b k + alt a b (k+1) = a+b := by
  unfold alt
  split <;> split <;> omega

variable {m n : ℕ}
def D (A : Grid m n) (i : Fin (m+2)) (j : Fin (n+1)) :=
  bit (A (i,j.castSucc)) + bit (A (i,j.succ))

def Good (A : Grid m n) (s : ℕ) :=
  ∀ i : Fin (m+1), ∀ j, D A i.castSucc j + D A i.succ j = s

def Side (A : Grid m n) := ∃ a b : Fin 3, ∀ i j, D A i j = alt a.val b.val i.val
abbrev tr (A : Grid m n) : Grid n m := A ∘ Prod.swap

theorem transposeGood {A : Grid m n} {s} (h : Good A s) : Good (tr A) s := by
  intro j i
  have t := h i j
  unfold D at *
  simp only [tr, Function.comp_apply, Prod.swap_prod_mk]
  omega

theorem good {A : Grid m n} (p : Side A) : ∃ s, Good A s := by
  obtain ⟨a,b,h⟩ := p
  exact ⟨a.val+b.val,fun i j => by rw [h,h]; exact pair _ _ _⟩

-- Along each column of adjacent sums, the first two values repeat.
theorem profile {A : Grid m n} {s} (h : Good A s) (i j) :
    D A i j = alt (D A 0 j) (D A 1 j) i.val := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have a := h k j
    have b : D A 0 j + D A 1 j = s := h 0 j
    rw [ih] at a
    exact Nat.add_left_cancel (a.trans ((pair _ _ k.val).trans b).symm)

theorem side {A : Grid m n} {s} (h : Good A s) (i)
    (p : ∀ j, D A i j = D A i 0) : Side A := by
  have bound (u) : D A u 0 < 3 := by
    unfold D bit
    split <;> split <;> decide
  refine ⟨⟨_,bound 0⟩,⟨_,bound 1⟩,fun u j => ?_⟩
  change D A u j = alt (D A 0 0) (D A 1 0) u.val
  have a := p j
  rw [profile h i j,profile h i 0] at a
  have b : D A 0 j + D A 1 j = s := h 0 j
  have c : D A 0 0 + D A 1 0 = s := h 0 0
  rw [profile h]
  unfold alt at *
  split at a <;> split <;> omega

-- If the top row has two different consecutive sums, the two outer
-- columns have equal adjacent sums but different initial bits.
-- They must both alternate, with adjacent sums identically one.
theorem dichotomy {A : Grid m n} {s} (h : Good A s) : Side A ∨ Side (tr A) := by
  by_cases e : ∀ j : Fin n, D A 0 j.castSucc = D A 0 j.succ
  · refine .inl (side h 0 fun j => ?_)
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact (e i).symm.trans ih
  obtain ⟨j,r⟩ := not_forall.mp e
  let x (i) := bit (A (i,j.castSucc.castSucc))
  let y (i) := bit (A (i,j.succ.succ))
  have t := transposeGood h
  have eq (i : Fin (m+1)) : x i.castSucc+x i.succ = y i.castSucc+y i.succ := by
    have a := t j.castSucc i
    have b := t j.succ i
    rw [Fin.succ_castSucc] at a
    exact (Nat.add_right_cancel (a.trans ((add_comm _ _).trans b).symm))
  have E (i : Fin (m+2)) : x i ≠ y i := by
    induction i using Fin.induction with
    | zero =>
      unfold D at r
      rw [Fin.succ_castSucc] at r
      intro a
      exact r ((congrArg (· + _) a).trans (add_comm _ _))
    | succ k ih => have := eq k; omega
  have u (i : Fin (m+1)) : D (tr A) j.castSucc.castSucc i = 1 := by
    change x i.castSucc+x i.succ=1
    have a := E i.castSucc
    have b := eq i
    have c (k) : x k ≤ 1 ∧ y k ≤ 1 := by simp [x,y,bit]; split_ifs <;> decide
    have := c i.castSucc
    have := c i.succ
    omega
  exact .inr (side t _ fun i => (u i).trans (u 0).symm)

-- A row of constant adjacent sum is determined by its first two bits.
theorem periodic {f : Fin (n+2) → Bool} {a : ℕ}
    (h : ∀ j : Fin (n+1), bit (f j.castSucc) + bit (f j.succ) = a) (j) :
    f j = alt (f 0) (f 1) j.val := by
  have eq (i : ℕ) : bit (alt (f 0) (f 1) i) + bit (alt (f 0) (f 1) (i+1)) = a := by
    have b : bit (f 0) + bit (f 1) = a := h 0
    unfold alt
    split <;> split <;> omega
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have g := h i
    rw [ih] at g
    exact (show Function.Injective bit by intro x y; cases x <;> cases y <;> decide)
      (Nat.add_left_cancel (g.trans (eq i.val).symm))

def rows (n a : ℕ) := univ.filter fun f : Fin (n+2) → Bool =>
  ∀ j : Fin (n+1), bit (f j.castSucc) + bit (f j.succ) = a

def mult (a : ℕ) := if a = 1 then 2 else 1

theorem countRows (n : ℕ) (a : Fin 3) : (rows n a.val).card = mult a.val := by
  have small : ∀ x : Fin 3, (univ.filter fun p : Bool × Bool =>
      bit p.1+bit p.2=x.val).card = mult x.val := by decide
  rw [← small a]
  refine card_bij' (fun f _ => (f 0,f 1)) (fun p _ j => alt p.1 p.2 j.val) ?_ ?_ ?_ ?_
  · simp only [rows,mem_filter,mem_univ,true_and]
    exact fun f h => h 0
  · simp only [rows,mem_filter,mem_univ,true_and]
    intro p h j
    simp only [Fin.val_castSucc,Fin.val_succ,alt]
    split <;> split <;> omega
  · exact fun f h => funext fun j => (periodic (mem_filter.mp h).2 j).symm
  · exact fun p _ => rfl

theorem weights (k a b : ℕ) : (∏ i : Fin k, mult (alt a b i.val)) =
    mult a ^ ((k+1)/2) * mult b ^ (k/2) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    have p (i : Fin k) : alt a b i.succ.val = alt b a i.val := by
      simp only [Fin.val_succ,alt]
      split <;> split <;> omega
    simp_rw [p]
    rw [ih,show (k+1+1)/2=k/2+1 by omega,pow_succ]
    change mult a * _ = _
    ring

def total (k : ℕ) := (2 + 2^((k+1)/2)) * (2 + 2^(k/2))

theorem countSide (m n : ℕ) :
    (univ.filter (Side (m:=m) (n:=n))).card = total (m+2) := by
  let W (p : Fin 3 × Fin 3) (i : Fin (m+2)) := alt p.1.val p.2.val i.val
  have q (A : Grid m n) : (if Side A then 1 else 0) =
      ∑ p : Fin 3 × Fin 3, if ∀ i j, D A i j = W p i then 1 else 0 := by
    rw [sum_ite_zero]
    · simp [Side,W]; congr 1
    · intro p _ t _ h g
      exact Prod.ext (Fin.ext ((h 0 0).symm.trans (g 0 0)))
        (Fin.ext ((h 1 0).symm.trans (g 1 0)))
  rw [card_filter]
  simp_rw [q]
  rw [sum_comm]
  have c (p : Fin 3 × Fin 3) :
      (∑ A : Grid m n, if ∀ i j, D A i j = W p i then 1 else 0) =
        mult p.1.val ^ ((m+2+1)/2) * mult p.2.val ^ ((m+2)/2) := by
    rw [← weights, ← Equiv.sum_comp (Equiv.curry _ _ _).symm]
    have e (i) : (rows n (W p i)).card = mult (W p i) := by
      unfold W alt
      split <;> apply countRows
    change _ = ∏ i, mult (W p i)
    simp_rw [← e]
    rw [← Fintype.card_piFinset,← card_filter]
    congr 1
    ext u
    simp [Fintype.mem_piFinset,rows,D]
  simp_rw [c]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ,mult,total]
  ring

-- Both periods hold exactly for the 16 possible repeating tiles.
def tile (f : Bool × Bool → Bool) : Grid m n := fun (i,j) =>
  f (alt false true i.val,alt false true j.val)

theorem tiles (f : Bool × Bool → Bool) : Side (tile (m:=m) (n:=n) f) := by
  let a (b : Bool) : Fin 3 := ⟨bit (f (b,false)) + bit (f (b,true)), by
    unfold bit; split <;> split <;> decide⟩
  refine ⟨a false,a true,fun i j => ?_⟩
  simp only [D,tile,Fin.val_castSucc,Fin.val_succ,alt,a]
  split_ifs <;> omega

theorem tile_eq {A : Grid m n} (r : Side A) (c : Side (tr A)) :
    tile (fun q => A (if q.1 then 1 else 0,if q.2 then 1 else 0)) = A := by
  obtain ⟨a,b,h⟩ := r
  obtain ⟨u,v,g⟩ := c
  funext ⟨i,j⟩
  have p (k) := periodic (f:=fun l => A (k,l)) (h k) j
  have q := periodic (f:=fun k => A (k,j)) (g j) i
  rw [q,p,p]
  simp only [tile,alt]
  by_cases a : i.val%2=0 <;> by_cases b : j.val%2=0 <;> simp [a,b]

theorem allGrids (m n : ℕ) :
    (univ.filter fun A : Grid m n => ∃ s, Good A s).card + 16 = total (m+2) + total (n+2) := by
  let U : Finset (Grid m n) := univ.filter Side
  let V : Finset (Grid m n) := univ.filter fun A => Side (tr A)
  have e : (univ.filter fun A : Grid m n => ∃ s, Good A s) = U ∪ V := by
    ext A
    simp only [U,V,mem_union,mem_filter,mem_univ,true_and]
    constructor
    · exact fun ⟨s,h⟩ => dichotomy h
    rintro (p|p)
    · exact good p
    obtain ⟨s,h⟩ := good p
    exact ⟨s,transposeGood h⟩
  have i : (U ∩ V).card = 16 := by
    have z : (univ : Finset (Bool × Bool → Bool)).card = 16 := by decide
    rw [← z]
    symm
    refine card_bij (fun f _ => tile f) ?_ ?_ ?_
    · intro f _
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,tiles f⟩,
        mem_filter.mpr ⟨mem_univ _,tiles (f ∘ Prod.swap)⟩⟩
    · intro f _ g _ h
      funext ⟨x,y⟩
      have p := congrFun h (if x then 1 else 0,if y then 1 else 0)
      cases x <;> cases y <;> exact p
    · intro A h
      obtain ⟨r,c⟩ := mem_inter.mp h
      exact ⟨_,mem_univ _,tile_eq (mem_filter.mp r).2 (mem_filter.mp c).2⟩
  have v : V.card = total (n+2) := by
    rw [← countSide n m]
    refine card_bij' (fun A _ => tr A) (fun A _ => tr A) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  rw [e,← i,card_union_add_card_inter,v,countSide m n]

theorem jump (k : ℕ) : total (k+4) + 4 = 2 * total (k+2) + 8*2^k := by
  have e : 2^((k+2+1)/2) * 2^((k+2)/2) = 4*2^k := by
    rw [← pow_add,show (k+2+1)/2+(k+2)/2=k+2 by omega,pow_add]
    ring
  unfold total
  rw [show (k+4+1)/2=(k+2+1)/2+1 by omega,show (k+4)/2=(k+2)/2+1 by omega,
    pow_succ (2:ℕ) ((k+2+1)/2),pow_succ (2:ℕ) ((k+2)/2)]
  linarith only [e]

noncomputable def F (m : ℕ) := (univ.filter fun A : Grid m 5 => ∃ s, Good A s).card

theorem count (k) : A183983 (k+1) = F k / 4 := by
  unfold A183983 F
  congr 2
  ext A
  simp only [mem_filter,mem_univ,true_and,Good,D,blockSum,bit,add_assoc]
  rfl

theorem value (k) : F k + 16 = total (k+2) + 180 := by
  have h := allGrids k 5
  rw [show total (5+2)=180 by rfl] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a183983.main := by
  have raw (k) : F (k+2) + 168 = 2*F k + 8*2^k := by
    have a := value (k+2)
    have b := value k
    have d := jump k
    change total (k+2+2) + 4 = _ at d
    omega
  have a : F 0 = 180 := by
    have h := value 0
    rw [show total (0+2) = 16 by rfl] at h
    omega
  have b : F 1 = 188 := by
    have h := value 1
    rw [show total (1+2) = 24 by rfl] at h
    omega
  have z : A183983 1 = 45 := by rw [count 0, a]
  have o : A183983 2 = 47 := by rw [count 1, b]
  have step (n) : A183983 (n+3) + 42 = 2*A183983 (n+1) + 2*2^n := by
    have d : F n % 4 = 0 := by
      induction n using Nat.twoStepInduction with
      | zero | one => norm_num [a,b]
      | more k i j =>
        have := raw k
        omega
    rw [count, count]
    have := raw n
    change F (n+2) / 4 + 42 = 2 * (F n / 4) + 2*2^n
    omega
  generalize A183983 = seq at z o step ⊢
  have recur (k) : seq (k+5) + 6*seq (k+2) = 3*seq (k+4) + 4*seq (k+1) := by
    have p := step (k+1)
    have q := step (k+2)
    simp only [pow_add] at p q
    linarith only [step k, p, q]
  constructor
  · let f : PowerSeries ℤ := mk fun n => if n=0 then 0 else (seq n : ℤ)
    rw [show (1-X)*(1-2*X)*(1-2*X^2)*f = f-C 3*(X*f)+C 6*(X^3*f)-C 4*(X^4*f) by
          change _ = f-3*(X*f)+6*(X^3*f)-4*(X^4*f); ring,
        show (X : PowerSeries ℤ)*(45-88*X-91*X^2+176*X^3) =
          C 45*X-C 88*X^2-C 91*X^3+C 176*X^4 by
          change _ = 45*X-88*X^2-91*X^3+176*X^4; ring]
    have h := step 0
    have g := step 1
    norm_num [z,o] at h g
    ext (_|_|_|_|_|k) <;>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow] <;>
      simp [f, o, z] <;> try omega
    have r := recur k
    linarith only [r]
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction n using Nat.twoStepInduction with
    | zero | one => norm_num [Nat.even_iff, z, o]
    | more n i j =>
      have h := step n
      rw [show n+2+1 = n+3 by rfl, show (n+3)/2 = (n+1)/2+1 by omega,
        show (n+3+1)/2 = (n+1+1)/2+1 by omega, show n+3-1 = n+2 by omega]
      simp only [Nat.add_sub_cancel, Nat.even_iff, pow_succ] at i ⊢
      split at i <;> split <;> omega
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have r := recur k
    rw [show k+Nat.succ 4=k+5 by rfl,show k+5-1=k+4 by omega,show k+5-3=k+2 by omega,
      show k+5-4=k+1 by omega]
    omega
