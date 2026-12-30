import OMAStatements.S_oeis_a234259
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

-- Transfer one row at a time as in the original proof.
open OMA.S_oeis_a234259

abbrev Row := Fin 2 → (Fin 3)

abbrev OK (r x : Row) : Prop := validBlock (r 0) (r 1) (x 0) (x 1)

def vals : List (Fin 3) := List.finRange 3

lemma vals_sum (h : (Fin 3) → ℕ) : ∑ v : (Fin 3), h v = (vals.map h).sum := by
  exact Fin.sum_univ_def h

def rsum (g : Row → ℕ) : ℕ := (vals.map (fun a => (vals.map (fun b => g ![a, b])).sum)).sum

lemma rsum_eq (g : Row → ℕ) : ∑ x : Row, g x = rsum g := by
  have e : ∀ u v : (Fin 3), (piFinTwoEquiv fun _ => (Fin 3)).symm (u, v) = ![u, v] := by
    intro u v
    funext i
    fin_cases i <;> rfl
  rw [← (piFinTwoEquiv fun _ => (Fin 3)).symm.sum_comp g, Fintype.sum_prod_type]
  simp only [e, vals_sum]
  rfl

def T (f : Row → ℕ) (r : Row) : ℕ := rsum (fun x => if OK r x then f x else 0)

def E : ℕ → Row → ℕ
  | 0 => fun _ => 1
  | m + 1 => T (E m)

def S (L : ℕ) (f : Row → ℕ) : ℕ :=
  ∑ A : Fin (L + 1) → Row,
    if (∀ i : Fin L, OK (A i.castSucc) (A i.succ)) then f (A (Fin.last L)) else 0

lemma valid_snoc {L : ℕ} (w : Fin (L + 1) → Row) (x : Row) :
    (∀ i : Fin (L + 1), OK (Fin.snoc (α := fun _ => Row) w x i.castSucc)
        (Fin.snoc (α := fun _ => Row) w x i.succ)) ↔
      (∀ i : Fin L, OK (w i.castSucc) (w i.succ)) ∧ OK (w (Fin.last L)) x := by
  rw [Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]

lemma pull (L : ℕ) (f : Row → ℕ) : S (L+1) f=S L (T f) := by
  unfold S
  rw [← (Fin.snocEquiv (n:=L+1) (fun _ => Row)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [T,← rsum_eq]
  simp only [Fin.snocEquiv_apply,Fin.snoc_last,valid_snoc]
  split <;> simp_all

lemma iter (m : ℕ) : ∀ L, S (L + m) (fun _ => 1) = S L (E m) := by
  induction m with
  | zero => intro L; rfl
  | succ m ih =>
    intro L
    rw [show L + (m + 1) = L + 1 + m by omega, ih (L + 1)]
    exact pull L (E m)

lemma S0 (f : Row → ℕ) : S 0 f = ∑ r, f r := by
  rw [← (Equiv.funUnique (Fin 1) Row).sum_comp f]
  unfold S
  refine Fintype.sum_congr _ _ (fun A => ?_)
  have h0 : ∀ i : Fin 0, OK (A i.castSucc) (A i.succ) := fun i => Fin.elim0 i
  exact (if_pos h0).trans rfl

lemma card_eq (n : ℕ) : A234259 n = S n (fun _ => 1) := by
  rw [A234259, Finset.card_filter, ← (Equiv.curry (Fin (n + 1)) (Fin 2) (Fin 3)).symm.sum_comp]
  unfold S
  exact Finset.sum_congr rfl (fun B _ => if_congr Iff.rfl rfl rfl)

lemma a_E (L m : ℕ) : A234259 (L + m) = S L (E m) := (card_eq _).trans (iter m L)

lemma a_val (m : ℕ) : A234259 m = rsum (E m) := by
  have h := a_E 0 m
  rw [Nat.zero_add, S0, rsum_eq] at h
  exact h

lemma ident (r : Row) : E 3 r + 12 * E 0 r = 2 * E 2 r + 6 * E 1 r := by
  obtain ⟨u, v, rfl⟩ : ∃ u v : (Fin 3), r = ![u, v] := ⟨r 0, r 1, by funext i; fin_cases i <;> rfl⟩
  revert u v
  decide +kernel

lemma rec_S (L : ℕ) : S L (E 3) + 12 * S L (E 0) = 2 * S L (E 2) + 6 * S L (E 1) := by
  unfold S
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  by_cases hA : ∀ i : Fin L, OK (A i.castSucc) (A i.succ)
  · simp only [if_pos hA]
    exact ident _
  · simp only [if_neg hA, mul_zero, add_zero]

lemma step (k : ℕ) : A234259 (k+3)+12*A234259 k=2*A234259 (k+2)+6*A234259 (k+1) := by
  have h := rec_S k
  rw [← a_E,← a_E,← a_E,← a_E] at h
  exact h

def H (n : ℕ) := if Even n then 5*6^(n/2) else 12*6^((n-1)/2)
lemma pair (n : ℕ) : H (n+2)=6*H n := by
  simp only [H,even_iff_two_dvd]
  split_ifs <;> try omega
  · rw [show (n+2)/2=n/2+1 by omega,pow_succ];ring
  · rw [show (n+2-1)/2=(n-1)/2+1 by omega,pow_succ];ring

lemma count : ∀ n, A234259 n=2^(2+n)+H n
  | 0 => by rw [a_val];decide +kernel
  | 1 => by rw [a_val];decide +kernel
  | 2 => by rw [a_val];decide +kernel
  | n+3 => by
    have h := step n
    rw [count n,count (n+1),count (n+2),pair n] at h
    rw [pair (n+1)]
    simp only [← Nat.add_assoc,pow_succ] at h ⊢
    omega

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a234259.main := by
  constructor
  · have a1 : A234259 1=20 := by rw [count];decide
    have a2 : A234259 2=46 := by rw [count];decide
    have a3 : A234259 3=104 := by rw [count];decide
    ext (_|_|_|_|m) <;>
      simp [a1,a2,a3,pow_succ,mul_add,mul_sub,sub_mul,mul_assoc,coeff_succ_X_mul,
        coeff_X,coeff_C_mul,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
    have h := congrArg (Nat.cast : ℕ → ℤ) (step (m+1))
    push_cast at h
    linear_combination h
  intro n _
  rw [count,H]
  split <;> rfl
