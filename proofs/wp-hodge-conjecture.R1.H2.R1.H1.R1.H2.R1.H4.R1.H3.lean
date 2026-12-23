import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1

section

/-!
# Paired-frame formula for two distinguished two-forms

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I work directly with the ordered-deletion formula in the statement.
Two successive signed insertions give twice the wedge with an
alternating two-form. Swapping whole pairs makes four transpositions,
so the test form commutes with every power of the trace factor.

In the interleaved frame only adjacent matched pairs contribute to
multiplication by W. Deleting both slots skips exactly one frame
index, in order. The basic four-slot formula is the six signed terms
of the two-factor product. Its expansion as an ordered double sum
has zero diagonal. Thus every ordered pair of distinct indices survives
in d-2 deletions. Induction gives the factorial and the phase I^r,
without a metric, a determinant convention, or smoothness assumptions.

The signed two-deletion calculation adapts Yury Kudryashov's proof in
Mathlib to functions on tuples. I reuse my swap calculation for degree
two from the prior right kernel proof.
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Alternating/Uncurry/Fin.lean
https://github.com/William7743/open-math-agents/commit/9e2065502d2b4c14c694bb533508d1c88f7e68d7
https://github.com/William7743/open-math-agents/commit/acf482c2f0ec7224102b15180714f6a952bb5ec6

-/

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def alt (a : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) : ℂ :=
  ∑ i, (-1:ℤ)^i.val • a (v i) (i.removeNth v)

/-
The following two-deletion argument adapts
Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
to arbitrary functions on tuples.
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license. Authors: Yury Kudryashov
-/
open Fin in
lemma two_alt (a : E → E → (Fin q → E) → ℂ) (v : Fin (q+2) → E) :
    alt (fun x => alt (a x)) v =
      ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
        (a (v i.castSucc) (v j.succ) (j.removeNth (i.castSucc.removeNth v)) -
         a (v j.succ) (v i.castSucc) (j.removeNth (i.castSucc.removeNth v))) := by
  simp only [alt,Int.reduceNeg,Finset.smul_sum,sum_sum_eq_sum_triangle_add,val_castSucc,val_succ]
  refine Fintype.sum_congr _ _ fun i => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ici] at hj
  have h₁ : i.castSucc.removeNth v j = v j.succ := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc, hj]
  have h₂ : j.succ.removeNth v i = v i.castSucc := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt, hj]
  simp only [pow_add,mul_smul,pow_one,neg_one_smul,smul_neg,smul_sub,← sub_eq_add_neg,
    smul_comm ((-1:ℤ)^j.val),h₁,h₂]
  congr 4
  rw [removeNth_removeNth_eq_swap]
  simp [Fin.predAbove,hj,Fin.succAbove]

lemma flip (a : E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (a x)) = -alt (fun y => alt (fun x => a x y)) := by
  funext v
  rw [Pi.neg_apply,two_alt,two_alt]
  simp only [← Finset.sum_neg_distrib,← smul_neg,neg_sub]

lemma alt_neg (a : E → (Fin q → E) → ℂ) :
    alt (fun x => -a x) = -alt a := by
  funext v
  simp [alt,Finset.sum_neg_distrib]

lemma alt_mul (z : ℂ) (a : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) :
    alt (fun x y => z * a x y) v = z * alt a v := by
  simp only [alt,Finset.mul_sum,mul_smul_comm]

def times (a : E → E → ℂ) (b : (Fin q → E) → ℂ) (v : Fin (q+2) → E) :=
  ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
    (a (v i.castSucc) (v j.succ) * b (j.removeNth (i.castSucc.removeNth v)))

lemma doubled (a : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (b : (Fin q → E) → ℂ) (v : Fin (q+2) → E) :
    alt (fun x => alt (fun y t => a x y * b t)) v = 2 * times a b v := by
  rw [two_alt,times,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha (v i.castSucc) (v j.succ),mul_smul_comm,neg_mul,sub_neg_eq_add,two_mul]

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

lemma slide (f : E → E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (fun y => alt (f x y))) =
    alt (fun z => alt (fun x => alt (fun y => f x y z))) := by
  simp_rw [fun x => flip (f x)]
  rw [alt_neg,flip (fun x z => alt (fun y => f x y z)),neg_neg]

lemma interchange (f : E → E → E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (fun y => alt (fun z => alt (f x y z)))) =
    alt (fun z => alt (fun w => alt (fun x => alt (fun y => f x y z w)))) := by
  rw [slide (fun x y z => alt (f x y z))]
  exact congrArg alt (funext fun z => slide (fun x y w => f x y z w))

lemma four (a b : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (hb : ∀ x y, b y x = -b x y) (p : (Fin q → E) → ℂ) (v : Fin (q+4) → E) :
    alt (fun x => alt (fun y => alt (fun z => alt
      (fun w t => a x y * (b z w * p t))))) v = 2 * (2 * times a (times b p) v) := by
  have first (x y : E) :
      alt (fun z => alt (fun w t => a x y * (b z w * p t))) =
      fun r => 2 * (a x y * times b p r) := by
    funext r
    have l (z : E) :
        alt (fun w t => a x y * (b z w * p t)) =
        fun s => a x y * alt (fun w t => b z w * p t) s :=
      funext (alt_mul _ _)
    simp_rw [l]
    rw [alt_mul,doubled b hb,mul_left_comm]
  simp_rw [first]
  have i (x : E) :
      alt (fun y t => 2 * (a x y * times b p t)) =
      fun s => 2 * alt (fun y t => a x y * times b p t) s :=
    funext (alt_mul _ _)
  simp_rw [i]
  rw [alt_mul,doubled a ha]

lemma commute (a b : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (hb : ∀ x y, b y x = -b x y) (p : (Fin q → E) → ℂ) :
    times a (times b p) = times b (times a p) := by
  funext v
  have hz : (2:ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hz
  apply mul_left_cancel₀ hz
  rw [← four a b ha hb,← four b a hb ha,
    interchange (fun x y z w t => a x y * (b z w * p t))]
  simp_rw [fun (x y z w : E) t => mul_left_comm (a x y) (b z w) (p t)]

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def row (i : Fin (2*d)) : Fin d := ⟨i.val/2,by omega⟩

def frame (e f : Fin d → E) (i : Fin (2*d)) : E :=
  if i.val % 2 = 0 then e (row i) else f (row i)

def start (i : Fin (d+1)) : Fin (2*d+1) := ⟨2*i.val,by omega⟩

lemma start_inj : Injective (@start d) := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [start] at this
  omega

lemma start_left (e f : Fin (d+1) → E) (i : Fin (d+1)) :
    frame e f (start i).castSucc = e i := by
  have h : row (d:=d+1) (start i).castSucc = i := by
    ext
    simp [start,row]
  rw [frame,if_pos (show (start i).castSucc.val % 2 = 0 by simp [start]),h]

lemma start_right (e f : Fin (d+1) → E) (i : Fin (d+1)) :
    frame e f (start i).succ = f i := by
  have h : row (d:=d+1) (start i).succ = i := by
    ext
    simp only [row,start,Fin.val_succ]
    omega
  simp only [frame,h,if_neg (show (start i).succ.val % 2 ≠ 0 by
    simp only [start,Fin.val_succ]
    omega)]

lemma skip (i : Fin (d+1)) (j : Fin d) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.val_castSucc,if_pos h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),Fin.val_succ,if_neg h]

lemma remove_pair (e f : Fin (d+1) → E) (i : Fin (d+1)) :
    (start i).removeNth ((start i).castSucc.removeNth (frame e f)) =
      frame (e ∘ i.succAbove) (f ∘ i.succAbove) := by
  funext j
  let k := (start i).castSucc.succAbove ((start i).succAbove j)
  have kv : k.val = if j.val < 2*i.val then j.val else j.val+2 := by
    simp only [k,skip,start,Fin.val_castSucc]
    split_ifs <;> omega
  have same : k.val % 2 = j.val % 2 := by
    rw [kv]
    split <;> omega
  have kr : row (d:=d+1) k = i.succAbove (row j) := by
    ext
    rw [skip]
    by_cases g : (row j).val < i.val
    · rw [if_pos g]
      simp only [row] at g ⊢
      split at kv <;> omega
    · rw [if_neg g]
      simp only [row] at g ⊢
      split at kv <;> omega
  change frame e f k = _
  rw [frame,frame,same,kr]
  rfl

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def Standard (W : E → E → ℂ) (e f : Fin d → E) :=
  ∀ i j, W (e i) (e j) = 0 ∧ W (f i) (f j) = 0 ∧
    W (e i) (f j) = if i = j then Complex.I else 0

lemma different {W : E → E → ℂ} {e f : Fin d → E}
    (hw : ∀ x y, W y x = -W x y) (h : Standard W e f)
    (i j : Fin (2*d)) (hne : row i ≠ row j) :
    W (frame e f i) (frame e f j) = 0 := by
  rw [frame,frame]
  split <;> split
  · exact (h _ _).1
  · rw [(h _ _).2.2,if_neg hne]
  · rw [hw (e _) (f _),(h _ _).2.2,if_neg (Ne.symm hne),neg_zero]
  · exact (h _ _).2.1

lemma only_pairs {W : E → E → ℂ} {e f : Fin (d+1) → E}
    (hw : ∀ x y, W y x = -W x y) (h : Standard W e f)
    {i j : Fin (2*d+1)} (hij : i ≤ j)
    (hne : W (frame e f i.castSucc) (frame e f j.succ) ≠ 0) :
    i ∈ range start ∧ j = i := by
  have hr : row (d:=d+1) i.castSucc = row (d:=d+1) j.succ :=
    Classical.byContradiction fun nr => hne (different hw h i.castSucc j.succ nr)
  have hq := congrArg Fin.val hr
  simp only [row,Fin.val_succ,Fin.val_castSucc] at hq
  refine ⟨⟨⟨i.val/2,by omega⟩,?_⟩,by omega⟩
  ext
  simp only [start]
  omega

lemma paired {W : E → E → ℂ} {e f : Fin (d+1) → E}
    (hw : ∀ x y, W y x = -W x y) (h : Standard W e f)
    (p : (Fin (2*d) → E) → ℂ) :
    times W p (frame e f) = Complex.I *
      ∑ i : Fin (d+1), p (frame (e ∘ i.succAbove) (f ∘ i.succAbove)) := by
  rw [times,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective start start_inj
  · intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have z : W (frame e f i.castSucc) (frame e f j.succ) = 0 := by
      by_contra nz
      exact hi (only_pairs hw h (Finset.mem_Ici.mp hj) nz).1
    rw [z,zero_mul,smul_zero]
  · intro i
    rw [Finset.sum_eq_single_of_mem (start i) (Finset.mem_Ici.mpr le_rfl)]
    · rw [remove_pair,start_left,start_right,(h i i).2.2,if_pos rfl,← two_mul,
        pow_mul,neg_one_sq,one_pow,one_smul]
    · intro j hj ne
      have z : W (frame e f (start i).castSucc) (frame e f j.succ) = 0 := by
        by_contra nz
        exact ne (only_pairs hw h (Finset.mem_Ici.mp hj) nz).2
      rw [z,zero_mul,smul_zero]

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

lemma rest (A : Fin (d+1) → ℂ) (k : Fin (d+1)) :
    (∑ i, A (k.succAbove i)) = (∑ i, A i) - A k := by
  rw [Fin.sum_univ_succAbove A k]
  abel

lemma omission (A : Fin (d+1) → Fin (d+1) → ℂ)
    (h : ∀ i, A i i = 0) :
    (∑ k : Fin (d+1), ∑ i, ∑ j, A (k.succAbove i) (k.succAbove j)) =
      ((d:ℂ)-1) * (∑ i, ∑ j, A i j) := by
  have part (k : Fin (d+1)) :
      (∑ i, ∑ j, A (k.succAbove i) (k.succAbove j)) =
      (∑ i, ∑ j, A i j) - (∑ j, A k j) - (∑ i, A i k) := by
    simp_rw [fun i => rest (A (k.succAbove i)) k]
    rw [Finset.sum_sub_distrib,rest (fun i => ∑ j, A i j) k,rest (fun i => A i k) k,h k,
      sub_zero]
  simp_rw [part]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    show (∑ k, ∑ i, A i k) = ∑ i, ∑ k, A i k from Finset.sum_comm]
  ring

def table (B C : E → E → ℂ) (e f : Fin d → E) (i j : Fin d) :=
  2 * B (e i) (f i) * C (e j) (f j) -
  (2 * B (e i) (f j) * C (e j) (f i) +
    B (e i) (e j) * C (f i) (f j) + B (f i) (f j) * C (e i) (e j))

lemma total (B C : E → E → ℂ) (e f : Fin d → E) :
    (∑ i, ∑ j, table B C e f i j) =
      2 * (∑ i, B (e i) (f i)) * (∑ i, C (e i) (f i)) -
         ∑ i, ∑ j, (2 * B (e i) (f j) * C (e j) (f i) +
           B (e i) (e j) * C (f i) (f j) + B (f i) (f j) * C (e i) (e j)) := by
  simp only [table,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]

lemma diag {B : E → E → ℂ} (hb : ∀ x y, B y x = -B x y) (u : E) : B u u = 0 := by
  have h := hb u u
  have : 2 * B u u = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

lemma table_diag {B : E → E → ℂ} (hb : ∀ x y, B y x = -B x y)
    (C : E → E → ℂ) (e f : Fin d → E) (i : Fin d) :
    table B C e f i i = 0 := by
  simp [table,diag hb]

lemma table_omission {B : E → E → ℂ} (hb : ∀ x y, B y x = -B x y)
    (C : E → E → ℂ) (e f : Fin (d+1) → E) :
    (∑ k : Fin (d+1), ∑ i, ∑ j, table B C (e ∘ k.succAbove) (f ∘ k.succAbove) i j) =
      ((d:ℂ)-1) * (∑ i, ∑ j, table B C e f i j) :=
  by
    refine Eq.trans ?_ (omission (table B C e f) (table_diag hb C e f))
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp only [table,Function.comp_apply]

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

lemma quad (B C : E → E → ℂ) (e f : Fin 2 → E) :
    times C (fun v : Fin 2 → E => B (v 0) (v 1)) (frame e f) =
      C (e 0) (f 0) * B (e 1) (f 1) -
      C (e 0) (e 1) * B (f 0) (f 1) +
      C (e 0) (f 1) * B (f 0) (e 1) +
      C (f 0) (e 1) * B (e 0) (f 1) -
      C (f 0) (f 1) * B (e 0) (e 1) +
      C (e 1) (f 1) * B (e 0) (f 0) := by
  have a : Finset.Ici (0:Fin 3) = {0,1,2} := by decide
  have b : Finset.Ici (1:Fin 3) = {1,2} := by decide
  have c : Finset.Ici (2:Fin 3) = {2} := by decide
  rw [times,Fin.sum_univ_three,a,b,c]
  have h1 : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3)) := by decide
  have h2 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  simp only [Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton]
  norm_num
  ring!

lemma base {B C : E → E → ℂ} (hb : ∀ x y, B y x = -B x y)
    (hc : ∀ x y, C y x = -C x y) (e f : Fin 2 → E) :
    2 * times C (fun v : Fin 2 → E => B (v 0) (v 1)) (frame e f) =
      ∑ i, ∑ j, table B C e f i j := by
  rw [quad]
  simp only [Fin.sum_univ_two,table_diag hb,zero_add,add_zero]
  rw [table,table,hb (e 1) (f 0),hc (e 1) (f 0),hb (e 0) (e 1),hc (e 0) (e 1),
    hb (f 0) (f 1),hc (f 0) (f 1)]
  ring

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

lemma Standard.remove {W : E → E → ℂ} {e f : Fin (d+1) → E}
    (h : Standard W e f) (i : Fin (d+1)) :
    Standard W (e ∘ i.succAbove) (f ∘ i.succAbove) := by
  intro j k
  refine ⟨(h _ _).1,(h _ _).2.1,?_⟩
  simp only [Function.comp_apply,(h _ _).2.2,Fin.succAbove_right_injective.eq_iff]

lemma formula {B C W : E → E → ℂ} (hb : ∀ x y, B y x = -B x y)
    (hc : ∀ x y, C y x = -C x y) (hw : ∀ x y, W y x = -W x y)
    (T : ∀ m : ℕ, (Fin (2*(m+1)) → E) → ℂ)
    (t0 : T 0 = fun v => B (v 0) (v 1)) (r : ℕ)
    (step : ∀ m < r, T (m+1) = times W (T m))
    (e f : Fin (r+2) → E) (h : Standard W e f) :
    2 * times C (T r) (frame e f) =
      (Complex.I^r * (Nat.factorial r : ℂ)) *
        (∑ i, ∑ j, table B C e f i j) := by
  induction r with
  | zero =>
    rw [t0,base hb hc, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul]
  | succ r ih =>
    have each (i : Fin (r+2+1)) :=
      ih (fun m hm => step m (by omega)) _ _ (h.remove i)
    rw [step r (by omega),commute C W hc hw,paired hw h,mul_left_comm,Finset.mul_sum]
    simp_rw [each]
    rw [← Finset.mul_sum,table_omission hb,Nat.factorial_succ,pow_succ]
    push_cast
    ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma skew (a : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : a ![v,u] = -a ![u,v] := by
  have e : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact a.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)

theorem expansion : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro n r W C T step q A G ge d x e f h
  let M (V : AmbientForm (HSpace n) 2) (u v : HSpace n) := V x ![u,v]
  have sk (V) : ∀ u v, M V v u = -M V u v := skew _
  let R (m : ℕ) (v) := T m x v
  have zero : R 0 = fun v => M (T 0) (v 0) (v 1) := by
    funext v
    change T 0 x v = T 0 x ![v 0,v 1]
    exact congrArg (T 0 x) (by funext i; fin_cases i <;> rfl)
  have st (m) (hm : m < r) : R (m+1) = times (M W) (R m) :=
    funext fun v => step m hm x v
  have result := formula (sk (T 0)) (sk C) (sk W) R zero r st e f h
  rw [total] at result
  have eg : G x (frame e f) = times (M C) (R r) (frame e f) := ge x _
  exact (congrArg (fun y : ℂ => 2*y) eg).trans result

end
end PairedWedge

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  exact PairedWedge.expansion
