import OMAStatements.S_oeis_a183984

-- Credit: @ceejcake

open OMA.S_oeis_a183984 Finset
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

theorem OMA.solution : type_of% @OMA.S_oeis_a183984.main := by
  have count (k : ℕ) : a (k+1) = (total (k+2) + 308) / 4 := by
    have u := allGrids k 6
    rw [show total (6+2) = 324 by rfl] at u
    have eq : (univ.filter fun A : Grid k 6 => ∃ s, Good A s).card =
        total (k+2) + 308 := by omega
    rw [a,← eq,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,card_filter,
        ← Equiv.sum_comp (Equiv.curry _ _ _)]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    have v : ∀ x : Bool, x.toNat = bit x := by decide
    simp only [isValid,subblockSum,Good,D,Equiv.curry_apply,v,add_assoc]
    congr 1
  constructor
  · rintro n hn ⟨k,hk⟩
    obtain _|k := k
    · omega
    rw [show n=k*2+1+1 by omega,count,show (k*2+1+1)/2-1=k by omega,
      show k*2+1+1-1=k*2+1 by omega]
    have e : total (k*2+1+2) = 4 + 12*2^k + 8*(2^k)^2 := by
      unfold total
      rw [show (k*2+1+2+1)/2=k+2 by omega,show (k*2+1+2)/2=k+1 by omega]
      rw [pow_add,pow_succ]; ring
    rw [e,pow_succ (2:ℕ) (k*2),pow_mul]
    omega
  · rintro n hn ⟨k,hk⟩
    rw [show n=k*2+1 by omega,count,show (k*2+1+1)/2=k+1 by omega,Nat.add_sub_cancel]
    have e : total (k*2+2) = 4 + 8*2^k + 4*(2^k)^2 := by
      unfold total
      rw [show (k*2+2+1)/2=k+1 by omega,show (k*2+2)/2=k+1 by omega,pow_succ]
      ring
    rw [e,pow_mul,pow_succ (2:ℕ) k]
    omega
