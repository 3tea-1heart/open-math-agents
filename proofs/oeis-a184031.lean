import OMAStatements.S_oeis_a184031

-- The unordered pairs in even rows agree, as do those in odd rows.
open Finset
abbrev Color := Fin 4
abbrev Grid (m n : ℕ) := Fin (m+2) × Fin (n+2) → Color
def P (a b : Color) : Multiset Color := {a,b}
def U := (univ : Finset (Color × Color)).image fun t => P t.1 t.2
theorem inU (a b) : P a b ∈ U := mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩

def alt {α : Type} (a b : α) (k : ℕ) := if k%2=0 then a else b

theorem sym : ∀ a b, P a b = P b a := by decide

theorem adjacent {α : Type} (a b : α) (i : ℕ) :
    (alt a b i = a ∧ alt a b (i+1) = b) ∨ (alt a b i = b ∧ alt a b (i+1) = a) := by
  unfold alt
  split_ifs <;> simp_all <;> omega

theorem pair (a b : Multiset Color) (k : ℕ) :
    alt a b k + alt a b (k+1) = a+b := by
  rcases adjacent a b k with h|h <;> rw [h.1,h.2]
  exact add_comm _ _

variable {m n : ℕ}
def D (A : Grid m n) (i : Fin (m+2)) (j : Fin (n+1)) :=
  P (A (i,j.castSucc)) (A (i,j.succ))

def Good (A : Grid m n) (s : Multiset Color) :=
  ∀ i : Fin (m+1), ∀ j, D A i.castSucc j + D A i.succ j = s

def Side (A : Grid m n) := ∃ p ∈ U ×ˢ U, ∀ i j, D A i j = alt p.1 p.2 i.val

abbrev tr (A : Grid m n) : Grid n m := A ∘ Prod.swap
open scoped Classical

theorem good {A : Grid m n} (p : Side A) : ∃ s, Good A s := by
  obtain ⟨⟨a,b⟩,_,h⟩ := p
  exact ⟨a+b,fun i j => by rw [h,h]; exact pair _ _ _⟩

theorem profile {A : Grid m n} {s} (h : Good A s) (i j) :
    D A i j = alt (D A 0 j) (D A 1 j) i.val := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have a := h k j
    rw [ih] at a
    exact add_left_cancel (a.trans ((pair _ _ k.val).trans (h 0 j)).symm)

theorem side {A : Grid m n} {s} (h : Good A s) (i)
    (p : ∀ j, D A i j = D A i 0) : Side A := by
  refine ⟨(D A 0 0,D A 1 0),mem_product.mpr ⟨inU _ _,inU _ _⟩,fun x j => ?_⟩
  have a := p j
  simp only [profile h i] at a
  have b : D A 0 j + D A 1 j = D A 0 0 + D A 1 0 := (h 0 j).trans (h 0 0).symm
  rw [profile h]
  unfold alt at a
  split at a
  · rw [a] at b ⊢; rw [add_left_cancel b]
  · rw [a] at b ⊢; rw [add_right_cancel b]

theorem periodic {f : Fin (n+2) → Color} {a}
    (h : ∀ j : Fin (n+1), P (f j.castSucc) (f j.succ) = a) (j) :
    f j = alt (f 0) (f 1) j.val := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have g := h i
    rw [ih] at g
    have b : P (f 0) (f 1) = a := h 0
    have c : ∀ a b d, P a b = P a d → b=d := by decide
    apply c _ _ _ (g.trans _)
    rcases adjacent (f 0) (f 1) i.val with p|p <;>
      simp only [Fin.val_castSucc,Fin.val_succ,p.1,p.2,← b]
    exact sym _ _

def rows (n : ℕ) (a : Multiset Color) := univ.filter fun f : Fin (n+2) → Color =>
  ∀ j : Fin (n+1), P (f j.castSucc) (f j.succ) = a

def mult (a : Multiset Color) := (univ.filter fun p : Color × Color => P p.1 p.2=a).card

theorem countRows (n a) : (rows n a).card = mult a := by
  refine card_bij' (fun f _ => (f 0,f 1)) (fun p _ j => alt p.1 p.2 j.val) ?_ ?_ ?_ ?_
  · exact fun f h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2 0⟩
  · simp only [rows,mem_filter,mem_univ,true_and]
    intro p h j
    rcases adjacent p.1 p.2 j.val with e|e <;> simp only [Fin.val_castSucc,Fin.val_succ,e.1,e.2,← h]
    exact sym _ _
  · exact fun f h => funext fun j => (periodic (mem_filter.mp h).2 j).symm
  · exact fun p _ => rfl

theorem weights (k : ℕ) (a b : Multiset Color) : (∏ i : Fin k, mult (alt a b i.val)) =
    mult a ^ ((k+1)/2) * mult b ^ (k/2) := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    have p (i : Fin k) : alt a b i.succ.val = alt b a i.val := by
      simp only [Fin.val_succ,alt]; split_ifs <;> first | rfl | omega
    simp_rw [p]
    rw [ih,show (k+1+1)/2=k/2+1 by omega,pow_succ]
    change mult a * _ = _
    ring

def total (k : ℕ) := (4 + 6*2^((k+1)/2)) * (4 + 6*2^(k/2))

theorem mass (k : ℕ) : (∑ a ∈ U, mult a ^ k) = 4 + 6*2^k := by
  have h : U.val.map mult = Multiset.replicate 4 1 + Multiset.replicate 6 2 := by decide
  change ((U.val.map mult).map (· ^ k)).sum = _
  simp [h]; ring

theorem countSide (m n : ℕ) :
    (univ.filter (Side (m:=m) (n:=n))).card = total (m+2) := by
  let W (p : Multiset Color × Multiset Color) (i : Fin (m+2)) := alt p.1 p.2 i.val
  have q (A : Grid m n) : (if Side A then 1 else 0) =
      ∑ p ∈ U ×ˢ U, if ∀ i j, D A i j = W p i then 1 else 0 := by
    rw [sum_ite_zero]
    · simp [Side,W]
    · intro p _ t _ h g
      exact Prod.ext ((h 0 0).symm.trans (g 0 0)) ((h 1 0).symm.trans (g 1 0))
  rw [card_filter]
  simp_rw [q]
  rw [sum_comm]
  have c (p : Multiset Color × Multiset Color) :
      (∑ A : Grid m n, if ∀ i j, D A i j = W p i then 1 else 0) =
        mult p.1 ^ ((m+2+1)/2) * mult p.2 ^ ((m+2)/2) := by
    rw [← weights, ← Equiv.sum_comp (Equiv.curry _ _ _).symm]
    simp_rw [← countRows n]
    rw [← Fintype.card_piFinset,← card_filter]
    congr 1
    ext u
    simp [Fintype.mem_piFinset,rows,D,W]
  simp_rw [c]
  rw [sum_product]
  simp_rw [← mul_sum, ← sum_mul, mass]
  rfl

theorem allGrids (k : ℕ) :
    (univ.filter fun A : Grid k 0 => ∃ s, Good A s).card = total (k+2) := by
  rw [← countSide k 0]
  congr 1
  ext A
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨s,h⟩ => side h 0 fun j => by rw [show j=0 by omega],good⟩

open PowerSeries OMA.S_oeis_a184031

theorem count (k) : a (k+1) = 9*2^k + 3*(2^((k+1)/2)+2^(k/2))+1 := by
  have z := allGrids k
  have g : a (k+1) = (univ.filter fun A : Grid k 0 => ∃ s, Good A s).card / 16 := by
    rw [a,card_filter,card_filter,← Equiv.sum_comp (Equiv.curry _ _ _)]
    congr 1
    refine sum_congr rfl fun A _ => ?_
    have e : ∀ a b c d, ({a,b,c,d} : Multiset Color) = P a b + P c d := by decide
    simp only [blk,Equiv.curry_apply,e,Good,D]
    congr 1
    apply propext
    constructor
    · exact fun h => ⟨_,fun i j => h i 0 j 0⟩
    exact fun ⟨s,h⟩ i i' j j' => (h i j).trans (h i' j').symm
  have h : total (k+2) = 16 * (9*2^k + 3*(2^((k+1)/2)+2^(k/2))+1) := by
    unfold total
    rw [show (k+2+1)/2=(k+1)/2+1 by omega, show (k+2)/2=k/2+1 by omega,
      pow_succ,pow_succ (2:ℕ) (k/2)]
    have w : 2^((k+1)/2)*2^(k/2)=(2:ℕ)^k := by
      rw [← pow_add,show (k+1)/2+k/2=k by omega]
    linarith
  rw [h] at z
  rw [g]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a184031.main := by
  have step (k) : a (k+3) + 1 = 2*a (k+1) + 18*2^k := by
    rw [count (k+2),count,show (k+2+1)/2=(k+1)/2+1 by omega,show (k+2)/2=k/2+1 by omega,
      pow_add,pow_succ (2:ℕ) ((k+1)/2),pow_succ (2:ℕ) (k/2)]
    ring
  have H := count
  generalize a = seq at H step ⊢
  refine ⟨?_,?_,?_⟩
  · let f : PowerSeries ℚ := mk fun n => if n=0 then 0 else (seq n : ℚ)
    rw [show f*((1-X)*(1-2*X)*(1-2*X^2)) = f-C 3*(X*f)+C 6*(X^3*f)-C 4*(X^4*f) by
          simp only [map_ofNat]; ring,
        show (X : PowerSeries ℚ)*(16-20*X-35*X^2+40*X^3) =
          C 16*X-C 20*X^2-C 35*X^3+C 40*X^4 by simp only [map_ofNat]; ring]
    ext (_|_|_|_|_|k) <;>
      simp only [map_add,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_X_pow_mul',coeff_X,coeff_X_pow] <;>
      simp [f]
    all_goals try norm_num [H 0,H 1,H 2,H 3]
    have p := step (k+1)
    have q := step (k+2)
    simp only [pow_add] at p q
    have r : seq (k+5) + 6*seq (k+2) = 3*seq (k+4) + 4*seq (k+1) := by
      linarith only [step k, p, q]
    qify at r
    linarith only [r]
  · rintro n h e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [H,show (k+1)/2=k/2+1 by omega,Nat.add_sub_cancel,
      Nat.add_sub_cancel,pow_succ (2:ℕ) (k/2)]
    ring
  · rintro (_|k) e
    · contradiction
    rw [H,show (k+1+1)/2=k/2+1 by omega,show (k+1)/2=k/2 by omega,
      Nat.add_sub_cancel,pow_succ (2:ℕ) (k/2)]
    ring
