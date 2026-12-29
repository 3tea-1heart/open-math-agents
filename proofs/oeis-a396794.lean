import OMAStatements.S_oeis_a396794
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.NormNum
open OMA.S_oeis_a396794 Finset

variable {a g : ℕ → ℤ} {p : ℤ} {n : ℕ}

-- Below degree n the series is the identity modulo p.
def Tangent (p : ℤ) (n : ℕ) (f : ℕ → ℤ) :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ i, 2 ≤ i → i < n → p ∣ f i

lemma one (g : ℕ → ℤ) (m) : powSeq g 1 m = g m := by
  rw [powSeq,sum_range_succ]
  have u : ∑ i ∈ range m, g i * powSeq g 0 (m-i) = 0 := by
    refine sum_eq_zero fun i h => ?_
    rw [mem_range] at h
    simp [powSeq,show m-i ≠ 0 by omega]
  rw [u]; simp [powSeq]

lemma diagonal (h : Tangent p n g) (k m : ℕ) (l : m ≤ k) :
    powSeq g k m = if m=k then 1 else 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [powSeq]
    cases m with
    | zero => simp [h.1]
    | succ m =>
      rw [sum_eq_single_of_mem 1 (by simp),h.2.1,one_mul,Nat.add_sub_cancel,ih _ (by omega)]
      · simp
      intro i hi e
      rw [mem_range] at hi
      by_cases t : i=0
      · simp [t,h.1]
      rw [ih _ (by omega),if_neg (by omega),mul_zero]

lemma off (h : Tangent p n g) (k m : ℕ) (l : k < m) (u : m ≤ n)
    (q : k=1 → m < n) : p ∣ powSeq g k m := by
  induction k generalizing m with
  | zero => simp [powSeq,show m≠0 by omega]
  | succ k ih =>
    rw [powSeq]
    apply Finset.dvd_sum
    intro i hi
    rw [mem_range] at hi
    by_cases e : i=0
    · simp [e,h.1]
    by_cases b : i=1
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega) (by omega)) _
    by_cases c : i=m
    · rw [c,Nat.sub_self,diagonal h k _ (by omega)]
      split
      · exact dvd_mul_of_dvd_left (h.2.2 _ (by omega) (by omega)) _
      simp
    exact dvd_mul_of_dvd_left (h.2.2 _ (by omega) (by omega)) _

-- Only the linear and top terms survive modulo p².
lemma ends (f : ℕ → ℤ) (hn : 2 ≤ n) (h : ∀ i, i < n → i≠1 → p*p ∣ f i) :
    (∑ i ∈ range (n+1), f i) ≡ f 1 + f n [ZMOD p*p] := by
  rw [sum_range_succ]
  exact (Int.sum_modEq_single (by simp [show 1<n by omega])
    (fun i hi e => Int.modEq_zero_iff_dvd.mpr (h i (mem_range.mp hi) e))).add_right _

lemma addComp (f : Tangent p n a) (h : Tangent p n g) (m : ℕ) (l : 2 ≤ m) (u : m ≤ n) :
    comp a g m ≡ g m + a m [ZMOD p*p] := by
  have e := ends (p:=p) (fun k => a k * powSeq g k m) l (by
    intro i hi t
    by_cases z : i=0
    · simp [z,f.1]
    exact mul_dvd_mul (f.2.2 i (by omega) (by omega)) (off h i m hi u (by omega)))
  simpa [comp,one,diagonal h m m le_rfl,f.2.1] using e

lemma copies (f : Tangent p n a) (hn : 2 ≤ n) (k : ℕ) :
    Tangent p n (iterComp a k) ∧ iterComp a k n ≡ (k:ℤ)*a n [ZMOD p*p] := by
  induction k with
  | zero =>
    simp [Tangent,iterComp,show n≠1 by omega]
    intro i l u
    simp [show i≠1 by omega]
  | succ k ih =>
    obtain ⟨g,e⟩ := ih
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simp [iterComp,comp,f.1]
    · simp [iterComp,comp,sum_range_succ,f.1,f.2.1,one,g.2.1]
    · intro i l u
      rw [iterComp]
      exact ((addComp f g i l u.le).of_dvd (dvd_mul_right p p)).dvd_iff.mpr
        (dvd_add (g.2.2 _ l u) (f.2.2 _ l u))
    rw [iterComp,Nat.cast_succ,add_mul,one_mul]
    exact (addComp f g n hn le_rfl).trans (e.add_right _)

lemma times (f : Tangent p n a) (g' : Tangent p n g) (hn : 2 ≤ n) :
    mulSeq a g (n+1) ≡ g n + a n [ZMOD p*p] := by
  rw [mulSeq,sum_range_succ,Nat.sub_self,g'.1,mul_zero,add_zero]
  have e := ends (p:=p) (fun i => a i*g (n+1-i)) hn (by
    intro i hi t
    by_cases z : i=0
    · simp [z,f.1]
    exact mul_dvd_mul (f.2.2 i (by omega) hi) (g'.2.2 _ (by omega) (by omega)))
  simpa [f.2.1,g'.2.1] using e

theorem OMA.solution : type_of% @OMA.S_oeis_a396794.main := by
  intro a h₀ h₁ h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have f : Tangent 4 n a :=
      ⟨h₀,h₁,fun i l u => Int.modEq_zero_iff_dvd.mp (ih i u l)⟩
    obtain ⟨g,e⟩ := copies f hn 1
    obtain ⟨j,t⟩ := copies f hn 3
    have r := (times g j hn).trans (t.add e)
    rw [h,if_neg (by omega)] at r
    unfold Int.ModEq at r ⊢
    split at r <;> norm_num at r <;> omega
