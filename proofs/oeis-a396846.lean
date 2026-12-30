import OMAStatements.S_oeis_a396846
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_oeis_a396846 Finset

-- Modulo eight the four target residues are one cubic polynomial.
abbrev R := ZMod 8
def p (x : R) : R := 7+2*x^3

-- Keep a common denominator whose square is one in R. This gives
-- a simultaneous interpretation of each sum in ℚ and in R.
def lift8 (x : ℚ) (y : R) : Prop :=
  ∃ d c : ℤ, (d:R)^2=1 ∧ x*d=c ∧ y*d=c

lemma total (s : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → R)
    (h : ∀ i ∈ s,lift8 (f i) (g i)) : lift8 (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,c,u,a,b⟩ := h i (mem_insert_self ..)
    obtain ⟨e,z,v,j,k⟩ := ih fun l hl => h l (mem_insert_of_mem hl)
    rw [sum_insert hi,sum_insert hi]
    refine ⟨d*e,c*e+z*d,?_,?_,?_⟩ <;> push_cast
    · rw [mul_pow,u,v,one_mul]
    · linear_combination (e:ℚ)*a + (d:ℚ)*j
    · linear_combination (e:R)*b + (d:R)*k

lemma triangular (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Icc 2 (m-1),(4:R)*k = 2*(m:R)*((m:R)-1)-4 := by
  obtain ⟨t,rfl⟩ : ∃ t,m=t+2 := ⟨m-2,by omega⟩
  clear hm
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show Icc 2 (t+1+2-1) = insert (t+2) (Icc 2 (t+2-1)) by
      ext x; simp only [mem_insert,mem_Icc];omega,
      sum_insert (by simp only [mem_Icc];omega),ih]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a396846.main := by
  intro a first recA n hn
  have formula (m : ℕ) (hm : 1 ≤ m) : (a m:R) = p m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m=1
      · subst m;rw [first];decide
      have hm2 : 2 ≤ m := by omega
      let f (k : ℕ) := (a (m-k):ℚ)*(a k:ℚ)*(4*(k:ℚ))/((4*k^2-1:ℕ):ℚ)
      have terms (k) (hk : k ∈ Icc 2 (m-1)) : lift8 (f k) (4*(k:R)) := by
        rw [mem_Icc] at hk
        have z : 1 < 4*k^2 := by nlinarith [hk.1]
        refine ⟨(4*k^2-1:ℕ),a (m-k)*a k*(4*(k:ℤ)),?_,?_,?_⟩
        · rw [Int.cast_natCast,Nat.cast_sub z.le]
          push_cast
          exact (show ∀ x : R,(4*x^2-1)^2=1 by decide) k
        · unfold f
          rw [Int.cast_natCast,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
          push_cast
          rfl
        · rw [Int.cast_natCast,Nat.cast_sub z.le]
          push_cast
          rw [ih (m-k) (by omega) (by omega),ih k (by omega) (by omega)]
          exact (show ∀ x y : R,4*x*(4*x^2-1)=p y*p x*(4*x) by decide) k (m-k:ℕ)
      obtain ⟨d,c,u,w,v⟩ := total _ _ _ terms
      rw [triangular m hm2] at v
      have e : a m * d = ((4*m^2-1:ℕ):ℤ)*(a (m-1)*d+c) := by
        apply Int.cast_injective (α:=ℚ)
        push_cast
        rw [recA m hm2,mul_assoc,add_mul]
        exact congrArg (fun t : ℚ => ((4*m^2-1:ℕ):ℚ)*((a (m-1):ℚ)*d+t)) w
      have q := congrArg (Int.cast (R:=R)) e
      push_cast at q
      rw [← v,← add_mul,← mul_assoc,ih (m-1) (by omega) (by omega),
        Nat.cast_sub (show 1≤4*m^2 by nlinarith),Nat.cast_sub hm] at q
      push_cast at q
      rw [show ∀ x : R,(4*x^2-1)*(p (x-1)+(2*x*(x-1)-4))=p x by decide] at q
      simpa only [mul_assoc,← pow_two,u,mul_one] using congrArg (· * (d:R)) q
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  rw [formula n hn,← ZMod.natCast_mod n 8]
  have c : ∀ x : Fin 8,p x.val = ((if x.val%4=1 then 1 else if x.val%4=3 then 5 else 7 : ℤ):R) := by decide
  simpa only [show (n%8)%4=n%4 by omega] using c ⟨n%8,by omega⟩
