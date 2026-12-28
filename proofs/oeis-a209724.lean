import OMAStatements.S_oeis_a209724

namespace OMAA209724Helpers
open OMA.S_oeis_a209724 Finset
abbrev R := Fin 6 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := CW a c b e

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell CW; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 5, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : N n = count n (fun _ => 1) := by
  unfold N count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, f ![x0, x1, x2, x3, x4, x5] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 3 → ℕ) := f 0 + f 1 + f 2

lemma tot_eq (f : Fin 3 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_three f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  f ![x0, x1, x2, x3, x4, x5] else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) then f ![x0, x1, x2, x3, x4, x5] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- The weight at a column after prepending i columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => transfer (tab i)

lemma tally (i n : ℕ) : N (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab, funext (eval_push (tab i))]

def total (i : ℕ) := ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, tab i ![x0, x1, x2, x3, x4, x5]

set_option maxHeartbeats 3600000 in
lemma cert : (∀ x0 x1 x2 x3 x4 x5 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4, x5]
      tab 4 r + 2 * tab 1 r = tab 3 r + 2 * tab 2 r) ∧
    (∀ j < 3, total (j+1) = [32, 36, 40].getD j 0) := by decide +kernel

lemma small (i : ℕ) : N i = total i := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, total, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 4 r + 2 * tab 1 r = tab 3 r + 2 * tab 2 r := by
  rw [eta r]
  exact cert.1 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)

lemma recN (n : ℕ) : N (n+4) + 2 * N (n+1) = N (n+3) + 2 * N (n+2) := by
  rw [tally 4, tally 3, tally 2, tally 1]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : N 1 = 32 := (small 1).trans (cert.2 0 (by decide))
lemma v2 : N 2 = 36 := (small 2).trans (cert.2 1 (by decide))
lemma v3 : N 3 = 40 := (small 3).trans (cert.2 2 (by decide))

lemma stepN (n : ℕ) : N (n+3) + 24 = 2 * N (n+1) := by
  induction n with
  | zero => norm_num [v1,v3]
  | succ n =>
    have := recN n
    simp [Nat.add_assoc] at *
    omega

lemma forms (k : ℕ) : N (2*k+1) = 4 * (2 ^ (k+1) + 6) ∧
    N (2*k+2) = 4 * (3 * 2 ^ k + 6) := by
  induction k with
  | zero => norm_num [v1,v2]
  | succ k ih =>
    have h := stepN (2*k)
    have g := stepN (2*k+1)
    rw [Nat.mul_succ,pow_succ _ (k+1),pow_succ]
    simp [Nat.add_assoc] at g ⊢
    omega


lemma a724_odd (k : ℕ) : a (2*k+1) = 2 ^ (k+1) + 6 := by
  rw [a,(forms k).1]
  push_cast
  ring

lemma a724_even (k : ℕ) : a (2*k+2) = 3 * 2 ^ k + 6 := by
  rw [a,(forms k).2]
  push_cast
  ring

theorem not3_724 (i : ℕ) : ¬ 3 ∣ 2 ^ i := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  norm_num at this

/-- The equation of Reverter i Bigas in natural numbers: k = x y with (x + 1) (y + 1) = 2 A. -/
theorem rev_nat724 (A k : ℕ) (h : Rev (A : ℚ) k) :
    ∃ x y : ℕ, k = x * y ∧ 2 ≤ x ∧ 2 ≤ y ∧ (x + 1) * (y + 1) = 2 * A := by
  obtain ⟨x, hdvd, h1, h2, heq⟩ := h
  obtain ⟨y, rfl⟩ := hdvd
  have hx1 : (x : ℚ) + 1 ≠ 0 := by positivity
  have hq : (((x * y : ℕ) : ℚ) + x) * (x + 1) = 2 * x * A := by
    rw [heq]
    field_simp
    ring
  have hn : (x * y + x) * (x + 1) = 2 * x * A := by exact_mod_cast hq
  have hy : 2 ≤ y := by
    by_contra hy
    push Not at hy
    interval_cases y <;> simp at h2
  refine ⟨x, y, rfl, h1, hy, ?_⟩
  have hx0 : 0 < x := by omega
  apply Nat.eq_of_mul_eq_mul_left hx0
  have e : x * ((x + 1) * (y + 1)) = (x * y + x) * (x + 1) := by ring
  rw [e, hn]
  ring

theorem rev_main724 :
    a 1 = 8 ∧ ∀ n : ℕ, 1 < n → ∃ m : ℕ, a n = m ∧ IsLeast {k : ℕ | Rev (a (n - 1)) k} m := by
  refine ⟨by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, a724_odd]; norm_num, ?_⟩
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := Nat.exists_eq_add_of_le' hn
  rw [show p + 2 - 1 = p + 1 by omega]
  rcases Nat.even_or_odd p with ⟨i, hi⟩ | ⟨i, hi⟩
  · -- p = 2 i: the previous term is 2^(i+1) + 6, the term is 3 * 2^i + 6
    subst hi
    have hA : a (i + i + 1) = ((2 ^ (i + 1) + 6 : ℕ) : ℚ) := by
      rw [show i + i + 1 = 2 * i + 1 by omega, a724_odd]
      push_cast
      ring
    refine ⟨3 * 2 ^ i + 6, ?_, ?_, ?_⟩
    · rw [show i + i + 2 = 2 * i + 2 by omega, a724_even]
      push_cast
      ring
    · show Rev (a (i + i + 1)) (3 * 2 ^ i + 6)
      refine ⟨3, ⟨2 ^ i + 2, by ring⟩, by norm_num, ?_, ?_⟩
      · have : 0 < 2 ^ i := by positivity
        omega
      · rw [hA]
        push_cast
        rw [pow_succ]
        ring
    · intro k hk
      rw [Set.mem_ofPred_eq, hA] at hk
      obtain ⟨x, y, rfl, hx, hy, he⟩ := rev_nat724 _ _ hk
      have h3 := not3_724 (i + 2)
      have hp : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
      have he' : (x + 1) * (y + 1) = 4 * 2 ^ i + 12 := by rw [he, pow_succ]; ring
      have hx3 : 3 ≤ x := by
        by_contra hc
        have hx2 : x = 2 := by omega
        subst hx2
        apply h3
        rw [hp]
        omega
      have hy3 : 3 ≤ y := by
        by_contra hc
        have hy2 : y = 2 := by omega
        subst hy2
        apply h3
        rw [hp]
        omega
      have hxy : 3 * x + 3 * y ≤ x * y + 9 := by nlinarith
      nlinarith
  · -- p = 2 i + 1: the previous term is 3 * 2^i + 6, the term is 2^(i+2) + 6
    subst hi
    have hA : a (2 * i + 1 + 1) = ((3 * 2 ^ i + 6 : ℕ) : ℚ) := by
      rw [show 2 * i + 1 + 1 = 2 * i + 2 by omega, a724_even]
      push_cast
      ring
    refine ⟨2 ^ (i + 2) + 6, ?_, ?_, ?_⟩
    · rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega, a724_odd]
      push_cast
      ring
    · show Rev (a (2 * i + 1 + 1)) (2 ^ (i + 2) + 6)
      refine ⟨2, ⟨2 ^ (i + 1) + 3, by ring⟩, by norm_num, ?_, ?_⟩
      · have : 0 < 2 ^ (i + 2) := by positivity
        omega
      · rw [hA]
        push_cast
        rw [pow_succ, pow_succ]
        ring
    · intro k hk
      rw [Set.mem_ofPred_eq, hA] at hk
      obtain ⟨x, y, rfl, hx, hy, he⟩ := rev_nat724 _ _ hk
      have hp : 2 ^ (i + 2) = 4 * 2 ^ i := by rw [pow_add]; ring
      rw [hp]
      have hxy : 2 * x + 2 * y ≤ x * y + 4 := by nlinarith
      nlinarith

end OMAA209724Helpers

open OMA.S_oeis_a209724 OMAA209724Helpers PowerSeries

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209724.main := by
  refine ⟨rev_main724,?_,?_,?_⟩
  · unfold a
    ext (_|_|_|_|k) <;>
      simp [v1,v2,v3,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
    have h := recN k
    qify at h
    linear_combination h/4
  · rintro _ hn ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    rw [show j+1+(j+1) = 2*j+2 by omega,a724_even,show (2*j+2)/2-1 = j by omega]
  · rintro _ _ ⟨k,rfl⟩
    rw [a724_odd,show (2*k+1+1)/2 = k+1 by omega]
