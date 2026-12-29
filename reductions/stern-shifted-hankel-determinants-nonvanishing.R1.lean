import OMAStatements.S_stern_shifted_hankel_determinants_nonvanishing

-- Credit: @PythonProgrammer77
-- Source: Guo-Niu Han, arXiv:2612.26228, Section 5.1.

/-
Write D(n) for the shifted Hankel determinant. The unconditional
results two_progressions and quartet include n = 0,1 mod 4 where
the first parity test is inconclusive. For all a ≥ 1, at most one of
D(4a), D(4a+1), D(8a), D(8a+1) can vanish. For all j ≥ 0 both
D(8·4^j) and D(8·4^j+1) are nonzero.

The proof uses an integer moment functional M and polynomials Q(a)
of degree 4a-1. Their shifted moments vanish modulo 4 up to the
required size, with one pivot just outside. The pivot argument
shows any primitive null vector agrees with Q(a) modulo 2.
The values M(X Q(a)^2) change by 4 modulo 8 under a ↦ 2a.
To see the change, replace Q(2a) by X Q(a)(X²). The discrepancy is
M((X Q(a))²), evaluated by a separate lift on the subring generated
by T. Finally a last-column calculation separates the two adjacent
sizes already over the integers modulo 16.

The conjecture remains open on the survivors of the test.
No assumption on the unshifted determinants is needed.
-/
namespace OMA.R_stern_shifted_hankel_determinants_nonvanishing_R1

open OMA.S_stern_shifted_hankel_determinants_nonvanishing Polynomial

/- The moments of X^j are s(j). Write W = 1+X+X² and T = X²W.
   The tests F(0)=0, F(1)=T, F(a+2)=T F(a+1)+F(a) have
   moments V(a,j) = M(X^j F(a)). Working modulo four will give
   a triangular system with an exceptional degree in each block. -/
section Rows
variable {s : ℕ → ℤ} (se : ∀ i, s (2*i) = s i)
  (so : ∀ i, s (2*i+1) = s i + s (i+1))

include se so in
lemma three (i : ℕ) : 2 ∣ s i + s (i+1) + s (i+2) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.even_or_odd i with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [← two_mul, so, se, show 2*k+2 = 2*(k+1) by omega, se]
      omega
    · rw [so, show 2*k+1+1 = 2*(k+1) by omega, se,
        show 2*k+1+2 = 2*(k+1)+1 by omega, so]
      have hk := ih k (by omega)
      change 2 ∣ s k + s (k+1) + s (k+1) + (s (k+1) + s (k+2))
      omega

variable {V : ℕ → ℕ → ℤ} (v0 : ∀ i, V 0 i = 0)
  (v1 : ∀ i, V 1 i = s (i+2) + s (i+3) + s (i+4))
  (vr : ∀ a i, V (a+2) i =
    V (a+1) (i+2) + V (a+1) (i+3) + V (a+1) (i+4) + V a i)
include se so v0 v1 vr

lemma veven (a i : ℕ) : 2 ∣ V a i := by
  induction a using Nat.twoStepInduction generalizing i with
  | zero => rw [v0]; simp
  | one => rw [v1]; exact three se so (i+2)
  | more a h g =>
    rw [vr]
    exact dvd_add (dvd_add (dvd_add (g _) (g _)) (g _)) (h _)

set_option maxHeartbeats 800000 in
lemma jump (a i : ℕ) : 4 ∣ V (a+4) i -
    (V (a+2) (i+4) + V (a+2) (i+6) + V (a+2) (i+8) + V a i) := by
  have z := veven se so v0 v1 vr (a+2) (i+5)
  have y := veven se so v0 v1 vr (a+2) (i+6)
  have x := veven se so v0 v1 vr (a+2) (i+7)
  have w := veven se so v0 v1 vr (a+2) i
  have p := vr (a+2) i
  have q := vr (a+1) (i+2)
  have r := vr (a+1) (i+3)
  have t := vr (a+1) (i+4)
  have u := vr a i
  have l := veven se so v0 v1 vr a i
  simp only [Nat.add_assoc, Nat.reduceAdd] at p q r t u
  omega

set_option maxHeartbeats 1000000 in
lemma double_row (a : ℕ) : ∀ i,
    (4 ∣ V (2*a) (2*i) - V a i) ∧
    (4 ∣ V (2*a) (2*i+1) - (V a i + V a (i+1))) := by
  induction a using Nat.twoStepInduction with
  | zero => intro i; simp [v0]
  | one =>
    intro i
    have u := three se so (i+2)
    have v := three se so (i+3)
    have w := three se so (i+4)
    simp only [show 2*1 = 0+2 from rfl, vr, v1, v0]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    simp only [show 2*i+4 = 2*(i+2) by omega, show 2*i+5 = 2*(i+2)+1 by omega,
      show 2*i+6 = 2*(i+3) by omega, show 2*i+7 = 2*(i+3)+1 by omega,
      show 2*i+8 = 2*(i+4) by omega, show 2*i+9 = 2*(i+4)+1 by omega, so, se]
    simp only [Nat.add_assoc, Nat.reduceAdd] at u v w ⊢
    omega
  | more a h g =>
    intro i
    have p := jump se so v0 v1 vr (2*a) (2*i)
    have q := jump se so v0 v1 vr (2*a) (2*i+1)
    have z := h i
    have u := g (i+2)
    have v := g (i+3)
    have w := g (i+4)
    rw [show 2*(a+2) = 2*a+4 by omega, vr a i, vr a (i+1)]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at u v w p q ⊢
    omega

lemma odd_even (a i : ℕ) : 4 ∣ V (2*a+1) (2*i) - 2*s (2*i) := by
  induction a with
  | zero =>
    rw [show 2*0+1 = 1 by rfl, v1,
      show 2*i+2 = 2*(i+1) by omega, show 2*i+3 = 2*(i+1)+1 by omega,
      show 2*i+4 = 2*(i+2) by omega, so, se, se, se]
    have h := three se so i
    change 4 ∣ s (i+1) + (s (i+1) + s (i+2)) + s (i+2) - 2*s i
    omega
  | succ a ih =>
    have p := vr (2*a+1) (2*i)
    have q := double_row se so v0 v1 vr (a+1) (i+1)
    have r := double_row se so v0 v1 vr (a+1) (i+2)
    have x := veven se so v0 v1 vr (a+1) (i+1)
    have y := veven se so v0 v1 vr (a+1) (i+2)
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at p q r ⊢
    omega

variable (s0 : s 0 = 0) (s1 : s 1 = 1)
include s0 s1
set_option maxHeartbeats 2500000 in
lemma pivot (n i : ℕ) (hi : i ≤ 4*n+1) :
    4 ∣ V n i - 2*s i - (if i = 4*n+1 then 2 else 0) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases zn : n = 0
    · subst n
      interval_cases i <;> simp [v0, s0, s1]
    rcases Nat.even_or_odd n with ⟨a,ha⟩ | ⟨a,ha⟩
    · rw [← two_mul] at ha
      subst n
      rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
      · rw [← two_mul] at hj
        subst i
        have x := ih a (by omega) j (by omega)
        have y := (double_row se so v0 v1 vr a j).1
        rw [se]
        split_ifs at x ⊢ <;> omega
      · subst i
        have x := ih a (by omega) j (by omega)
        have y := ih a (by omega) (j+1) (by omega)
        have z := (double_row se so v0 v1 vr a j).2
        rw [so]
        split_ifs at x y ⊢ <;> omega
    · subst n
      rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
      · rw [← two_mul] at hj
        subst i
        rw [if_neg (by omega), sub_zero]
        exact odd_even se so v0 v1 vr a j
      · subst i
        cases j with
        | zero =>
          rw [if_neg (by omega), sub_zero]
          change 4 ∣ V (2*a+1) 1 - 2*s 1
          cases a with
          | zero =>
            change 4 ∣ V 1 1 - 2*s 1
            have r := so 1
            have t := se 2
            have u := so 2
            have v := se 1
            rw [v1]
            norm_num at r t u v ⊢
            omega
          | succ a =>
            have p := vr (2*a+1) 1
            have q := double_row se so v0 v1 vr (a+1) 1
            have r := double_row se so v0 v1 vr (a+1) 2
            have x := ih (2*a+1) (by omega) 1 (by omega)
            have y := ih (a+1) (by omega) 1 (by omega)
            have z := ih (a+1) (by omega) 2 (by omega)
            have w := ih (a+1) (by omega) 3 (by omega)
            have t := three se so 1
            simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at p q r x y z w t ⊢
            split_ifs at x y z w <;> omega
        | succ j =>
          have p := vr (2*a) (2*j)
          have q := (double_row se so v0 v1 vr a j).1
          have r := (double_row se so v0 v1 vr (a+1) j).1
          have x := ih a (by omega) j (by omega)
          have y : 4 ∣ V (a+1) j - 2*s j := by
            by_cases ha : a = 0
            · subst a
              have h1 := se 1
              have h2 := so 1
              have h3 := se 2
              have h4 := so 2
              have hj' : j ≤ 1 := by omega
              interval_cases j <;> rw [v1] <;> norm_num at h1 h2 h3 h4 ⊢ <;> omega
            · have e := ih (a+1) (by omega) j (by omega)
              rw [if_neg (by omega), sub_zero] at e
              exact e
          have z := odd_even se so v0 v1 vr a (j+1)
          have w := odd_even se so v0 v1 vr a (j+2)
          have t := so (j+1)
          have u := se (j+1)
          have v := se (j+2)
          simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at p r z w t u v ⊢
          split_ifs at x ⊢ <;> omega

lemma vanishing (a i : ℕ) (hi : i ≤ 4*a) : 4 ∣ V a i - 2*s i := by
  have h := pivot se so v0 v1 vr s0 s1 a i (by omega)
  rw [if_neg (by omega), sub_zero] at h
  exact h

lemma initial (a : ℕ) : 4 ∣ V (a+1) 1 + V (a+1) 2 + V (a+1) 3 := by
  have h i (hi : i ≤ 4*(a+1)) := vanishing se so v0 v1 vr s0 s1 (a+1) i hi
  have p := h 1 (by omega)
  have q := h 2 (by omega)
  have r := h 3 (by omega)
  have t : 2 ∣ s 1 + s 2 + s 3 := three se so 1
  omega
end Rows

lemma moments (s : ℕ → ℤ) : ∃ M : ℤ[X] →ₗ[ℤ] ℤ, ∀ i : ℕ, M (X^i) = s i := by
  refine ⟨Polynomial.lsum (fun i => s i • LinearMap.id), fun i => ?_⟩
  rw [← monomial_one_right_eq_X_pow, lsum_apply, sum_monomial_index]
  · simp
  · simp

lemma family (W T : ℤ[X]) : ∃ A : ℕ → ℤ[X],
    A 0 = 0 ∧ A 1 = W ∧ ∀ a, A (a+2) = T*A (a+1)+A a := by
  exact ⟨Nat.twoStepInduction (motive := fun _ => ℤ[X]) 0 W
    (fun _ P Q => T*Q+P), rfl, rfl, fun _ => rfl⟩

lemma twice (M : ℤ[X] →ₗ[ℤ] ℤ) (P : ℤ[X]) : M (2*P) = 2*M P := by
  rw [two_mul, map_add, two_mul]

section Tests
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
  (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
  (s0 : s 0 = 0) (s1 : s 1 = 1) (hm : ∀ i : ℕ, M (X^i) = s i)
  {W T : ℤ[X]} (hw : W = 1 + X + X^2) (ht : T = X^2 * W)
  {A : ℕ → ℤ[X]} (a0 : A 0 = 0) (a1 : A 1 = W)
  (ar : ∀ a, A (a+2) = T*A (a+1) + A a)
  {Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))

include hw ht a0 a1 ar in
lemma degree_A (a : ℕ) :
    (A a).natDegree ≤ 4*a-2 ∧ (0 < a → (A a).Monic ∧ (A a).natDegree = 4*a-2) := by
  have dw : W.Monic ∧ W.natDegree = 2 := by
    rw [hw, add_comm]
    have h : (1 + X : ℤ[X]).natDegree < (X^2 : ℤ[X]).natDegree := by
      have u := natDegree_add_le (1 : ℤ[X]) X
      simp at u ⊢
      omega
    exact ⟨(monic_X_pow 2).add_of_left (degree_lt_degree h),
      (natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow 2)⟩
  have dt : T.Monic ∧ T.natDegree = 4 := by
    rw [ht]
    exact ⟨(monic_X_pow 2).mul dw.1, by
      rw [natDegree_mul (monic_X_pow 2).ne_zero dw.1.ne_zero, dw.2, natDegree_X_pow]⟩
  induction a using Nat.twoStepInduction with
  | zero => simp [a0]
  | one => simp [a1, dw.1, dw.2]
  | more a g h =>
    obtain ⟨m, e⟩ := h.2 (by omega)
    have u : (T * A (a+1)).natDegree = 4*(a+2)-2 := by
      rw [natDegree_mul dt.1.ne_zero m.ne_zero, dt.2, e]; omega
    have t : (A a).natDegree < (T * A (a+1)).natDegree := by omega
    rw [ar, natDegree_add_eq_left_of_natDegree_lt t, u]
    exact ⟨le_rfl, fun _ => ⟨(dt.1.mul m).add_of_left (degree_lt_degree t), rfl⟩⟩

include hw ht a0 a1 ar hq in
lemma degree_Q (a : ℕ) (ha : 0 < a) : (Q a).Monic ∧ (Q a).natDegree = 4*a-1 := by
  obtain ⟨m,e⟩ := (degree_A hw ht a0 a1 ar a).2 ha
  have h : (X * A a).natDegree = 4*a-1 := by
    rw [mul_comm, natDegree_mul_X m.ne_zero, e]; omega
  have t : (2*(1+X) : ℤ[X]).natDegree < (X * A a).natDegree := by
    have y := natDegree_add_le (1 : ℤ[X]) X
    have z := natDegree_mul_le (p := (2 : ℤ[X])) (q := 1+X)
    simp at y z
    omega
  rw [hq, natDegree_sub_eq_left_of_natDegree_lt t, h]
  exact ⟨(monic_X.mul m).sub_of_left (degree_lt_degree t), rfl⟩

include se so s0 s1 hm hw ht a0 a1 ar hq in
set_option maxHeartbeats 1500000 in
lemma test_values :
    (∀ a j, j ≤ 4*a+1 →
      4 ∣ M (X^(j+1)*Q a) - (if j = 4*a+1 then 2 else 0)) ∧
    (∀ a, 4 ∣ M (X * A a)) := by
  let V : ℕ → ℕ → ℤ := fun a i => M (X^(i+2)*A a)
  have v0 : ∀ i, V 0 i = 0 := by simp [V,a0]
  have v1 : ∀ i, V 1 i = s (i+2) + s (i+3) + s (i+4) := by
    intro i
    dsimp [V]
    rw [a1, hw, show (X : ℤ[X])^(i+2)*(1+X+X^2) = X^(i+2)+X^(i+3)+X^(i+4) by ring,
      map_add, map_add, hm, hm, hm]
  have vr : ∀ a i, V (a+2) i =
      V (a+1) (i+2) + V (a+1) (i+3) + V (a+1) (i+4) + V a i := by
    intro a i
    dsimp [V]
    rw [ar, ht, hw, show X^(i+2) * (X^2*(1+X+X^2) * A (a+1)+A a) =
      X^(i+2+2)*A (a+1) + X^(i+3+2)*A (a+1) + X^(i+4+2)*A (a+1) + X^(i+2)*A a by ring,
      map_add, map_add, map_add]
  constructor
  · intro a j hj
    have p := pivot se so v0 v1 vr s0 s1 a j hj
    have r := three se so j
    dsimp [V] at p
    rw [hq, show X^(j+1)*(X*A a - 2*(1+X)) =
      X^(j+2)*A a - 2*(X^(j+1)+X^(j+2)) by ring, map_sub, twice, map_add, hm, hm]
    omega
  · intro a
    induction a using Nat.twoStepInduction with
    | zero => simp [a0]
    | one =>
      rw [a1, hw, show (X : ℤ[X])*(1+X+X^2) = X^1+X^2+X^3 by ring,
        map_add, map_add, hm, hm, hm]
      have u : s 2 = s 1 := se 1
      have v : s 3 = s 1 + s 2 := so 1
      omega
    | more a g _ =>
      have y := initial se so v0 v1 vr s0 s1 a
      dsimp [V] at y
      rw [ar, ht, hw, show X*(X^2*(1+X+X^2)*A (a+1)+A a) =
        X^(1+2)*A (a+1) + X^(2+2)*A (a+1) + X^(3+2)*A (a+1) + X*A a by ring,
        map_add, map_add, map_add]
      exact dvd_add y g
end Tests

/- Every degree d in the matrix has a detecting row modulo four,
except possibly d = 4a-1 when the size is 4a or 4a+1. -/
set_option maxHeartbeats 1800000 in
lemma detectors {M : ℤ[X] →ₗ[ℤ] ℤ} (m1 : M X = 1)
    {A Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))
    (da : ∀ a, (A a).natDegree ≤ 4*a-2)
    (dq : ∀ a, 0 < a → (Q a).Monic ∧ (Q a).natDegree = 4*a-1)
    (test : ∀ a j, j ≤ 4*a+1 →
      4 ∣ M (X^(j+1)*Q a) - (if j = 4*a+1 then 2 else 0))
    (extra : ∀ a, 4 ∣ M (X * A a))
    {n d : ℕ} (hd : d < n) (hn : 2 ≤ n)
    (good : ∀ a, d+1 = 4*a → 4*a+2 ≤ n) :
    ∃ P : ℤ[X], P.natDegree < n ∧ ∀ j ≤ d,
      4 ∣ M (X^(j+1)*P) - (if j = d then 2 else 0) := by
  by_cases hd0 : d = 0
  · subst d
    refine ⟨2, by simp; omega, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [pow_one, mul_comm, twice, m1]
    norm_num
  by_cases h2 : d % 4 = 2
  · let a := d/4
    have e : d = 4*a+2 := by unfold a; omega
    refine ⟨A (a+1) - A a, ?_, ?_⟩
    · have p := da (a+1)
      have q := da a
      have r := natDegree_sub_le (A (a+1)) (A a)
      omega
    intro j hj
    cases j with
    | zero =>
      rw [pow_one, mul_sub, map_sub, if_neg (by omega), sub_zero]
      exact dvd_sub (extra _) (extra _)
    | succ j =>
      have p := test (a+1) j (by omega)
      have q := test a j (by omega)
      have r : X^(j+1+1)*(A (a+1)-A a) = X^(j+1)*Q (a+1) - X^(j+1)*Q a := by
        rw [hq,hq]; ring
      rw [r, map_sub]
      split_ifs at p q ⊢ <;> omega
  let a := (d+2)/4
  have ba : d ≤ 4*a+1 ∧ 4*a ≤ d+1 := by unfold a; omega
  let b := 4*a+1-d
  have eb : d + b = 4*a+1 := by unfold b; omega
  refine ⟨X^b * Q a, ?_, ?_⟩
  · have t := natDegree_mul_le (p := (X : ℤ[X])^b) (q := Q a)
    rw [natDegree_X_pow] at t
    by_cases u : a = 0
    · have g := da 0
      have k := natDegree_add_le (1 : ℤ[X]) X
      have l := natDegree_mul_le (p := (2 : ℤ[X])) (q := 1+X)
      have m := natDegree_mul_le (p := X) (q := A 0)
      have r := natDegree_sub_le (X*A 0) (2*(1+X))
      rw [← hq] at r
      rw [u] at t ⊢
      simp at k l m
      omega
    · have k := (dq a (by omega)).2
      by_cases z : d+1 = 4*a
      · have := good a z
        omega
      omega
  · intro j hj
    have h := test a (j+b) (by omega)
    rw [← mul_assoc, ← pow_add, show j+1+b = j+b+1 by omega]
    split_ifs at h ⊢ <;> omega

lemma dot_expand (M : ℤ[X] →ₗ[ℤ] ℤ) (P R : ℤ[X]) :
    M (X*P*R) = ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * M (X^(i+1)*R) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show X*(C (P.coeff i)*X^i)*R = C (P.coeff i)*(X^(i+1)*R) by ring, C_mul', map_smul]
  rfl

lemma dot_dvd {M : ℤ[X] →ₗ[ℤ] ℤ} {P R : ℤ[X]} {n : ℕ} {k : ℤ}
    (hp : P.natDegree < n) (hr : ∀ j < n, k ∣ M (X^(j+1)*R)) :
    k ∣ M (X*P*R) := by
  rw [dot_expand]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact dvd_mul_of_dvd_right (hr i (by omega)) _

lemma cycles {M : ℤ[X] →ₗ[ℤ] ℤ} {s : ℕ → ℤ}
    (hm : ∀ i : ℕ, M (X^i) = s i)
    (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    {R : ℤ[X]} (h1 : 2 ∣ M (X^(0+1)*R)) (h2 : 2 ∣ M (X^(1+1)*R)) (i : ℕ) :
    2 ∣ M (X^(i+1)*R) := by
  induction i using Nat.twoStepInduction with
  | zero => exact h1
  | one => exact h2
  | more i h g =>
    let P : ℤ[X] := X^i+X^(i+1)+X^(i+2)
    have e : 2 ∣ M (X*R*P) := by
      apply dot_dvd (n := R.natDegree+1) (by omega)
      intro j _
      rw [show X^(j+1) * P = X^(j+1+i) + X^(j+1+i+1) + X^(j+1+i+2) by unfold P; ring,
        map_add, map_add, hm, hm, hm]
      exact he _
    rw [show X*R*P = X^(i+1)*R + X^(i+1+1)*R + X^(i+2+1)*R by unfold P; ring,
      map_add, map_add] at e
    omega

lemma detect_leading {M : ℤ[X] →ₗ[ℤ] ℤ} {s : ℕ → ℤ}
    (hm : ∀ i : ℕ, M (X^i) = s i) (s1 : s 1 = 1)
    (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    {n d : ℕ} {P R : ℤ[X]} (hk : ∀ j < n, 4 ∣ M (X^(j+1)*P))
    (hd : ¬ 2 ∣ P.coeff d) (hd' : ∀ i, d < i → 2 ∣ P.coeff i)
    (hr : R.natDegree < n)
    (det : ∀ j ≤ d, 4 ∣ M (X^(j+1)*R) - (if j = d then 2 else 0)) : False := by
  have nz : P.coeff d ≠ 0 := fun h => hd (by simp [h])
  have hdeg : d ≤ P.natDegree := le_of_not_gt fun h => nz (coeff_eq_zero_of_natDegree_lt h)
  have mem : d ∈ Finset.range (P.natDegree+1) := Finset.mem_range.mpr (by omega)
  by_cases zd : d = 0
  · subst d
    have e := hk 0 (by omega)
    rw [show (X : ℤ[X])^(0+1)*P = X*P*1 by ring, dot_expand,
      ← Finset.add_sum_erase _ _ mem] at e
    have y : 2 ∣ ∑ i ∈ (Finset.range (P.natDegree+1)).erase 0,
        P.coeff i * M (X^(i+1)*1) := by
      apply Finset.dvd_sum
      intro i hi
      have t := (Finset.mem_erase.mp hi).1
      exact dvd_mul_of_dvd_left (hd' i (by omega)) _
    rw [mul_one, hm, s1, mul_one] at e
    omega
  have er (j : ℕ) (hj : j ≤ d) : 2 ∣ M (X^(j+1)*R) := by
    have u := det j hj
    split_ifs at u <;> omega
  have ee := cycles hm he (er 0 (by omega)) (er 1 (by omega))
  have e := dot_dvd hr hk
  rw [mul_right_comm, dot_expand, ← Finset.add_sum_erase _ _ mem] at e
  have y : 4 ∣ ∑ i ∈ (Finset.range (P.natDegree+1)).erase d,
        P.coeff i * M (X^(i+1)*R) := by
    apply Finset.dvd_sum
    intro i hi
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with h|h
    · have u := det i h.le
      rw [if_neg h.ne, sub_zero] at u
      exact dvd_mul_of_dvd_right u _
    exact mul_dvd_mul (hd' i h) (ee i)
  have r := det d le_rfl
  rw [if_pos rfl] at r
  have t := dvd_mul_of_dvd_right r (P.coeff d)
  rw [mul_sub] at t
  omega

lemma halve {P : ℤ[X]} (h : ∀ j, 2 ∣ P.coeff j) :
    ∃ B : ℤ[X], P = 2*B ∧ B.natDegree ≤ P.natDegree := by
  choose b hb using h
  refine ⟨∑ j ∈ Finset.range (P.natDegree+1), C (b j)*X^j, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hb, C_mul, map_ofNat, mul_assoc]
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma primitive {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (hm : ∀ i : ℕ, M (X^i) = s i) {n : ℕ} (hn : 0 < n)
    (h : (Matrix.of fun i j : Fin n => s (i.val + j.val + 1)).det = 0) :
    ∃ P : ℤ[X], P.natDegree < n ∧ (∀ j < n, M (X^(j+1)*P) = 0) ∧
      ∃ d, ¬ 2 ∣ P.coeff d := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
  let F : ℕ → Prop := fun b => 0 < b ∧ ∃ P : ℤ[X], P.natDegree < n ∧
    (∀ j < n, M (X^(j+1)*P) = 0) ∧ (P.coeff k.val).natAbs = b
  have ex : ∃ b, F b := by
    let P : ℤ[X] := ∑ j : Fin n, C (v j)*X^j.val
    refine ⟨(v k).natAbs, Int.natAbs_pos.mpr hk, P, ?_, ?_, ?_⟩
    · suffices P.natDegree ≤ n-1 by omega
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · intro i hi
      have e := congrFun he (⟨i,hi⟩ : Fin n)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at e
      unfold P
      rw [Finset.mul_sum, map_sum, ← e]
      apply Finset.sum_congr rfl
      intro j _
      rw [show (X : ℤ[X])^(i+1)*(C (v j)*X^j.val) = C (v j)*X^(i+j.val+1) by ring,
        C_mul', map_smul, hm]
      exact mul_comm _ _
    · simp [P, ← Fin.ext_iff]
  classical
  obtain ⟨hb,P,hp,hd,heq⟩ := Nat.find_spec ex
  refine ⟨P,hp,hd,?_⟩
  by_contra! hall
  obtain ⟨B,hb',hdeg⟩ := halve hall
  rw [hb', two_mul, coeff_add, ← two_mul, Int.natAbs_mul] at heq
  norm_num at heq
  have lt : (B.coeff k.val).natAbs < Nat.find ex := by omega
  apply Nat.find_min ex lt
  refine ⟨by omega, B, by omega, ?_, rfl⟩
  intro j hj
  have y := hd j hj
  rw [hb', mul_left_comm, twice] at y
  omega

lemma highest {P : ℤ[X]} (h : ∃ i, ¬ 2 ∣ P.coeff i) :
    ∃ d ≤ P.natDegree, (¬ 2 ∣ P.coeff d) ∧ (∀ j, d < j → 2 ∣ P.coeff j) := by
  let S := (Finset.range (P.natDegree+1)).filter (fun i => ¬ 2 ∣ P.coeff i)
  have mem (i : ℕ) (hi : ¬ 2 ∣ P.coeff i) : i ∈ S := by
    have u : i ≤ P.natDegree := le_of_not_gt fun e => hi (by rw [coeff_eq_zero_of_natDegree_lt e]; simp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
  obtain ⟨i,hi⟩ := h
  have ne : S.Nonempty := ⟨i,mem i hi⟩
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  refine ⟨S.max' ne,Nat.le_of_lt_succ (Finset.mem_range.mp hd), hd', fun j hj => ?_⟩
  by_contra he
  exact (not_le_of_gt hj) (Finset.le_max' _ j (mem j he))

section Rank
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ} (hm : ∀ i : ℕ, M (X^i) = s i)
    (s1 : s 1 = 1) (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    (detect : ∀ n d : ℕ, d < n → 2 ≤ n → (∀ a, d+1 = 4*a → 4*a+2 ≤ n) →
      ∃ R : ℤ[X], R.natDegree < n ∧ ∀ j ≤ d,
        4 ∣ M (X^(j+1)*R) - (if j = d then 2 else 0))
include hm s1 he detect

lemma exceptional {n : ℕ} (hn : 2 ≤ n) {P : ℤ[X]} (hp : P.natDegree < n)
    (h : ∀ j < n, 4 ∣ M (X^(j+1)*P)) (odd : ∃ i, ¬ 2 ∣ P.coeff i) :
    ∃ a, 0 < a ∧ 4*a ≤ n ∧ n ≤ 4*a+1 ∧ ¬ 2 ∣ P.coeff (4*a-1) := by
  obtain ⟨d, hd, ho, ht⟩ := highest odd
  by_cases g : ∀ a, d+1 = 4*a → 4*a+2 ≤ n
  · obtain ⟨R,hr,det⟩ := detect n d (by omega) hn g
    exact False.elim (detect_leading hm s1 he h ho ht hr det)
  push Not at g
  obtain ⟨a, e, y⟩ := g
  exact ⟨a,by omega,by omega,by omega,by rwa [show 4*a-1 = d by omega]⟩

/- At two consecutive exceptional sizes, the same monic polynomial R
   can be used to test for a characteristic-zero kernel. -/
lemma compare_forms {a n : ℕ} (ha : 0 < a) (lo : 4*a ≤ n) (hi : n ≤ 4*a+1)
    {R : ℤ[X]} (hr : R.Monic) (dr : R.natDegree = 4*a-1)
    (ker : ∀ j < n, 4 ∣ M (X^(j+1)*R))
    {P : ℤ[X]} (hp : P.natDegree < n) (kp : ∀ j < n, 4 ∣ M (X^(j+1)*P))
    (odd : ∃ i, ¬ 2 ∣ P.coeff i) :
    (∀ i, 2 ∣ (P-R).coeff i) ∧ 8 ∣ M (X*R*R) - M (X*P*P) := by
  obtain ⟨b,hb,bl,bu,ob⟩ := exceptional hm s1 he detect (by omega) hp kp odd
  have e : b = a := by omega
  subst b
  have d : (P-R).natDegree < n := lt_of_le_of_lt (natDegree_sub_le P R) (by omega)
  have even : ∀ i, 2 ∣ (P-R).coeff i := by
    by_contra! ho
    have k (j : ℕ) (hj : j < n) : 4 ∣ M (X^(j+1)*(P-R)) := by
      rw [mul_sub, map_sub]
      exact dvd_sub (kp j hj) (ker j hj)
    obtain ⟨c,hc,cl,cu,oc⟩ := exceptional hm s1 he detect (by omega) d k ho
    have e : c = a := by omega
    subst c
    rw [coeff_sub, show R.coeff (4*a-1) = 1 by rw [← dr, coeff_natDegree]; exact hr] at oc
    omega
  refine ⟨even,?_⟩
  obtain ⟨B,eq,db⟩ := halve even
  have x := dot_dvd (show B.natDegree < n by omega) kp
  have y := dot_dvd (show B.natDegree < n by omega) ker
  have r : X*R*R = X*P*P - 2*(X*B*P + X*B*R) := by
    linear_combination -(X*P + X*R) * eq
  rw [r, map_sub, twice, map_add]
  omega

end Rank

lemma scaleM (M : ℤ[X] →ₗ[ℤ] ℤ) (z : ℤ) (p : ℤ[X]) : M (C z * p) = z*M p := by
  rw [C_mul', map_smul]; rfl

section Decimation
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)

include se so hm in
lemma decimate (P : ℤ[X]) :
    M (P.comp (X^2)) = M P ∧ M (X*P.comp (X^2)) = M ((1+X)*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => simp only [add_comp, mul_add, map_add, h.1, k.1, h.2, k.2, and_self]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
    constructor
    · rw [scaleM, scaleM, hm, hm, se]
    · rw [mul_left_comm, mul_left_comm (1+X), scaleM, scaleM,
        show (X : ℤ[X])*X^(2*n) = X^(2*n+1) by ring,
        show (1+X : ℤ[X])*X^n = X^n + X^(n+1) by ring,
        map_add, hm, hm, hm, so]

include se so hm hw in
lemma W_even (P : ℤ[X]) : 2 ∣ M (W*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [mul_add, map_add]; exact dvd_add h k
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, scaleM, hw,
      show (1+X+X^2 : ℤ[X])*X^n = X^n + X^(n+1)+X^(n+2) by ring,
      map_add, map_add, hm, hm, hm]
    exact dvd_mul_of_dvd_right (three se so n) _

include se so hm hw in
lemma W_parts (P : ℤ[X]) :
    M (W*P.comp (X^2)) = 2*M ((1+X)*P) ∧
    M (X*W*P.comp (X^2)) = M (W*P) + 2*M (X*P) := by
  have h := decimate se so hm P
  have k := decimate se so hm (X*P)
  rw [mul_comp, X_comp] at k
  constructor
  · rw [hw, show (1+X+X^2)*P.comp (X^2) =
      P.comp (X^2) + X*P.comp (X^2) + X^2*P.comp (X^2) by ring,
      map_add, map_add, k.1, h.1, h.2, add_mul, one_mul, map_add]
    ring
  · rw [hw, show X*(1+X+X^2)*P.comp (X^2) =
      X*P.comp (X^2) + X^2*P.comp (X^2) + X*(X^2*P.comp (X^2)) by ring,
      map_add, map_add, k.2, k.1, h.2,
      show (1+X+X^2)*P = (1+X)*P + ((1+X)*(X*P) - X*P) by ring, map_add, map_sub]
    ring

include hw in
lemma W_square : W^2 = W.comp (X^2) + 2*X*W := by
  rw [hw]
  simp only [add_comp, one_comp, pow_comp, X_comp]; ring

include hw ht in
lemma T_square : T^2 = T.comp (X^2) + 2*X^5*W := by
  rw [ht, mul_pow, W_square hw, mul_comp, pow_comp, X_comp]; ring

include hw ht in
lemma T_expansion (n : ℕ) : ∃ B : ℤ[X],
    T^(2*n) = (T^n).comp (X^2) +
      2*X^5*W*(C (n : ℤ)*(T^(n-1)).comp (X^2)) + 2*(2*(W*B)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B*T^2 + X^10*W*C (n : ℤ)*(T^(n-1)).comp (X^2), ?_⟩
    rw [Nat.mul_succ, pow_add, h, T_square hw ht, Nat.add_sub_cancel,
      pow_succ T n, mul_comp, Nat.cast_succ, map_add, map_one]
    have p : C (n : ℤ)*(T^(n-1)).comp (X^2)*T.comp (X^2) =
        C (n : ℤ)*(T^n).comp (X^2) := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, pow_succ T n, mul_comp, mul_assoc]
    linear_combination 2*X^5*W * p
end Decimation

/- A second lift. On the subring generated by T the moments have
   particularly simple residues modulo eight. -/
section Lift
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
include se so hm hw ht

lemma positive_power (n : ℕ) (hn : 0 < n) (P : ℤ[X]) :
    2 ∣ M (P*T^n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, ht, show P*((X^2*W)^m*(X^2*W)) = W*(P*(X^2*W)^m*X^2) by ring]
  exact W_even se so hm hw _

lemma expansion_M (n : ℕ) (P : ℤ[X]) :
    8 ∣ M (P*T^(2*n)) - M (P*(T^n).comp (X^2)) -
        2*(n:ℤ)*M (P*X^5*W*(T^(n-1)).comp (X^2)) := by
  obtain ⟨B,h⟩ := T_expansion hw ht n
  have y := W_even se so hm hw (P*B)
  rw [h, show P*((T^n).comp (X^2)+2*X^5*W*(C (n:ℤ)*(T^(n-1)).comp (X^2))+2*(2*(W*B))) =
     P*(T^n).comp (X^2)+2*(C (n:ℤ)*(P*X^5*W*(T^(n-1)).comp (X^2)))+2*(2*(W*(P*B))) by ring,
     map_add, map_add, twice, scaleM, twice, twice]
  obtain ⟨b, hb⟩ := y
  exact ⟨b, by rw [hb]; ring⟩

lemma half_M (n : ℕ) (P : ℤ[X]) :
    4 ∣ M (P*T^(2*n)) - M (P*(T^n).comp (X^2)) := by
  have u := expansion_M se so hm hw ht n P
  have r := W_even se so hm hw (P*X^5*(T^(n-1)).comp (X^2))
  rw [show W*(P*X^5*(T^(n-1)).comp (X^2)) = P*X^5*W*(T^(n-1)).comp (X^2) by ring] at r
  have v := mul_dvd_mul (show (2 : ℤ) ∣ 2*(n:ℤ) by simp) r
  omega

lemma odd_parts (P : ℤ[X]) :
    M (T*P.comp (X^2)) = 2*M ((X+X^2)*P) ∧
    (4 ∣ M (W*T*P.comp (X^2)) - M (X*W*P)) ∧
    (4 ∣ M (X*W*T*P.comp (X^2)) - (M (X*W*P) + M (T*P))) := by
  constructor
  · have h := (W_parts se so hm hw (X*P)).1
    rw [mul_comp, X_comp, show W*(X^2 * P.comp (X^2)) = T*P.comp (X^2) by rw [ht]; ring,
      show (1+X)*(X*P) = (X+X^2)*P by ring] at h
    exact h
  have k := decimate se so hm (X*W*P)
  simp only [mul_comp, X_comp] at k
  have h : W*T*P.comp (X^2) = X^2*W.comp (X^2)*P.comp (X^2) +
      2*(W*(X^3*P.comp (X^2))) := by
    rw [ht, show W*(X^2*W) = X^2*W^2 by ring, W_square hw]; ring
  constructor
  · rw [h, map_add, twice, k.1]
    have := W_even se so hm hw (X^3*P.comp (X^2))
    omega
  · rw [show X*W*T*P.comp (X^2) = X*(W*T*P.comp (X^2)) by ring, h,
      mul_add, show X*(2*(W*(X^3*P.comp (X^2)))) = 2*(W*(X^4*P.comp (X^2))) by ring,
      map_add, twice, k.2, show (1+X)*(X*W*P) = X*W*P + T*P by rw [ht]; ring, map_add]
    have := W_even se so hm hw (X^4*P.comp (X^2))
    omega

variable (s0 : s 0 = 0) (s1 : s 1 = 1)
include s0 s1
set_option maxHeartbeats 1200000 in
lemma pow_four (n : ℕ) : (4 ∣ M (T^n)) ∧ (4 ∣ M (X*W*T^n)) ∧
    (0 < n → 4 ∣ M (W*T^n)) := by
  have m0 : M 1 = 0 := by simpa [s0] using hm 0
  have m1 : M X = 1 := by simpa [s1] using hm 1
  have m2 : M (X^2) = 1 := by rw [hm, show s 2 = s 1 from se 1,s1]
  have m3 : M (X^3) = 2 := by
    rw [hm, show s 3 = s 1 + s 2 from so 1, show s 2 = s 1 from se 1,s1]; norm_num
  have x0 : M (X*W) = 4 := by
    rw [hw, show (X : ℤ[X])*(1+X+X^2) = X + X^2 + X^3 by ring, map_add, map_add, m1, m2, m3]
    norm_num
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n; simp [m0,x0]
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [← two_mul] at hk
      subst n
      obtain ⟨a,b,c⟩ := ih k (by omega)
      have d := c (by omega)
      have x := half_M se so hm hw ht k 1
      have y := half_M se so hm hw ht k (X*W)
      have w := half_M se so hm hw ht k W
      rw [one_mul, one_mul, (decimate se so hm _).1] at x
      rw [(W_parts se so hm hw _).2] at y
      rw [(W_parts se so hm hw _).1] at w
      have r := positive_power se so hm hw ht k (by omega) X
      have t := positive_power se so hm hw ht k (by omega) (1+X)
      omega
    · subst n
      obtain ⟨a,b,c⟩ := ih k (by omega)
      have x := half_M se so hm hw ht k T
      have y := half_M se so hm hw ht k (X*W*T)
      have w := half_M se so hm hw ht k (W*T)
      obtain ⟨r,t,u⟩ := odd_parts se so hm hw ht (T^k)
      rw [r] at x
      have p : 2 ∣ M ((X+X^2)*T^k) := by
        by_cases g : k = 0
        · rw [g,pow_zero,mul_one,map_add,m1,m2]; norm_num
        exact positive_power se so hm hw ht k (by omega) _
      have e : 4 ∣ M (T^(2*k+1)) := by rw [pow_succ']; omega
      have f : 4 ∣ M (T*T^k) := by
        rw [← pow_succ']
        by_cases g : k = 0
        · exact (show k+1 = 2*k+1 by omega).symm ▸ e
        exact (ih (k+1) (by omega)).1
      rw [pow_succ', ← mul_assoc (X*W), ← mul_assoc W]
      rw [pow_succ'] at e
      omega

lemma double_power (n : ℕ) : 8 ∣ M (T^(2*n)) - M (T^n) := by
  cases n with
  | zero => simp
  | succ n =>
    have e := expansion_M se so hm hw ht (n+1) 1
    simp only [one_mul, Nat.add_sub_cancel, (decimate se so hm _).1] at e
    have p := (W_parts se so hm hw (X^2*T^n)).2
    rw [mul_comp, pow_comp, X_comp, show X*W*((X^2)^2*(T^n).comp (X^2)) =
          X^5*W*(T^n).comp (X^2) by ring,
        show W*(X^2*T^n) = T^(n+1) by rw [pow_succ, ht]; ring,
        show X*(X^2*T^n) = X^3*T^n by ring] at p
    have h := (pow_four se so hm hw ht s0 s1 (n+1)).1
    have f : 2 ∣ M (X^3*T^n) := by
      by_cases z : n = 0
      · rw [z,pow_zero,mul_one,hm, show s 3 = s 1 + s 2 from so 1,
          show s 2 = s 1 from se 1,s1]
        norm_num
      exact positive_power se so hm hw ht n (by omega) _
    have g : 4 ∣ M (X^5*W*(T^n).comp (X^2)) := by omega
    have d := mul_dvd_mul (show (2:ℤ) ∣ 2*((n+1:ℕ):ℤ) by simp) g
    omega

lemma odd_power (n : ℕ) (hn : 0 < n) : 8 ∣ M (T^(2*n+1)) := by
  have e := expansion_M se so hm hw ht n T
  have p := (odd_parts se so hm hw ht (X^2*T^(n-1))).2.2
  have ht' : T^n = T*T^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [mul_comp, pow_comp, X_comp, show X*W*T*((X^2)^2*(T^(n-1)).comp (X^2)) =
        T*X^5*W*(T^(n-1)).comp (X^2) by ring, ← map_add,
      show X*W*(X^2*T^(n-1)) + T*(X^2*T^(n-1)) = (X+X^2)*T^n by
        conv_rhs => rw [ht']
        rw [ht]; ring] at p
  have h := pow_four se so hm hw ht s0 s1 n
  have f := h.2.2 hn
  rw [show W*T^n = T^n+(X+X^2)*T^n by rw [hw]; ring, map_add] at f
  have g : 4 ∣ M (T*X^5*W*(T^(n-1)).comp (X^2)) := by omega
  have d := mul_dvd_mul (show (2:ℤ) ∣ 2*(n:ℤ) by simp) g
  rw [(odd_parts se so hm hw ht _).1] at e
  rw [pow_succ']
  omega
end Lift

section Subring
variable {M : ℤ[X] →ₗ[ℤ] ℤ} {T : ℤ[X]}
    (four : ∀ n : ℕ, 4 ∣ M (T^n))
    (dou : ∀ n : ℕ, 8 ∣ M (T^(2*n)) - M (T^n))
    (odd : ∀ n : ℕ, 0 < n → 8 ∣ M (T^(2*n+1)))
    (mt : M T = 4)

include four in
lemma sub_four (P : ℤ[X]) : 4 ∣ M (P.comp T) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g => rw [add_comp, map_add]; exact dvd_add h g
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, scaleM]
    exact dvd_mul_of_dvd_right (four n) _

lemma consecutive (z : ℤ) : 2 ∣ z^2 - z := by
  rcases Int.even_or_odd z with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨2*k^2-k, by ring⟩
  · exact ⟨2*k^2+k, by ring⟩

include four dou odd mt in
lemma square_rules (P : ℤ[X]) :
    (8 ∣ M ((P.comp T)^2) - M (P.comp T)) ∧
    (8 ∣ M (T*(P.comp T)^2) - 4*P.coeff 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g =>
    have r := sub_four four (P*Q)
    have u := sub_four four (X*P*Q)
    rw [mul_comp] at r
    rw [mul_comp, mul_comp, X_comp] at u
    rw [add_comp, coeff_add, add_sq, show 2*P.comp T*Q.comp T = 2*(P.comp T*Q.comp T) by ring,
        mul_add T, mul_add T,
        show T*(2*(P.comp T*Q.comp T)) = 2*(T*P.comp T*Q.comp T) by ring]
    simp only [map_add, twice]
    omega
  | monomial n a =>
    have y := mul_dvd_mul (consecutive a) (four n)
    have z := dvd_mul_of_dvd_right (dou n) (a^2)
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
        mul_pow, ← map_pow, ← pow_mul, Nat.mul_comm n 2,
        mul_left_comm T, ← pow_succ', scaleM, scaleM, scaleM,
        coeff_C_mul_X_pow]
    constructor
    · rw [mul_sub] at z
      rw [sub_mul] at y
      omega
    · split_ifs with q
      · subst n
        simp only [mul_zero, zero_add, pow_one, mt]
        have := consecutive a
        omega
      · have e := dvd_mul_of_dvd_right (odd n (by omega)) (a^2)
        simpa using e

variable {U : ℕ → ℤ[X]} (u0 : U 0 = 0) (u1 : U 1 = 1)
  (ur : ∀ n, U (n+2) = X*U (n+1) + U n)
include u0 u1 ur

lemma U_double (a : ℕ) :
    U (2*a+1) = U (a+1)^2 + U a^2 ∧
    U (2*(a+1)) = X*U (a+1)^2 + 2*(U (a+1)*U a) := by
  induction a with
  | zero =>
    change U 1 = U 1 ^ 2 + U 0 ^ 2 ∧ U (0+2) = X*U 1^2 + 2*(U 1*U 0)
    rw [ur,u0,u1]; constructor <;> ring
  | succ a ih =>
    have e : U (2*(a+1)+1) = U (a+1+1)^2 + U (a+1)^2 := by
      rw [show 2*(a+1)+1 = 2*a+1+2 by omega, ur (2*a+1),
        show 2*a+1+1 = 2*(a+1) by omega, ih.2, ih.1, ur a]
      ring
    refine ⟨e,?_⟩
    rw [show 2*(a+1+1) = 2*(a+1)+2 by omega, ur (2*(a+1)), e, ih.2, ur a]
    ring

lemma U_constant (a : ℕ) : (U (a+1)).coeff 0 + (U a).coeff 0 = 1 := by
  induction a with
  | zero => simp [u0,u1]
  | succ a h => rw [ur, coeff_add, coeff_X_mul_zero, zero_add, add_comm]; exact h

include four dou odd mt in
lemma norm_U (a : ℕ) (ha : 0 < a) : 8 ∣ M ((T*(U a).comp T)^2) - 4 := by
  have k := square_rules four dou odd mt (X*U a)
  rw [mul_comp, X_comp] at k
  suffices g : 8 ∣ M (T*(U a).comp T) - 4 by omega
  clear k
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases Nat.even_or_odd a with ⟨b,e⟩ | ⟨b,e⟩
    · rw [← two_mul] at e
      subst a
      obtain ⟨j,rfl⟩ : ∃ j, b = j+1 := ⟨b-1,by omega⟩
      have w := ih (j+1) (by omega) (by omega)
      have y := sub_four four (X*(U (j+1)*U j))
      rw [mul_comp, X_comp] at y
      rw [(U_double u0 u1 ur j).2, add_comp, mul_comp, X_comp, pow_comp, mul_comp,
          show (2 : ℤ[X]).comp T = 2 by norm_num,
          show T*(T*((U (j+1)).comp T)^2 + 2*(U (j+1)*U j).comp T) =
            (T*(U (j+1)).comp T)^2 + 2*(T*(U (j+1)*U j).comp T) by ring, map_add, twice]
      have m := (square_rules four dou odd mt (X*U (j+1))).1
      rw [mul_comp, X_comp] at m
      omega
    · subst a
      have y := (square_rules four dou odd mt (U (b+1))).2
      have z := (square_rules four dou odd mt (U b)).2
      have c := U_constant u0 u1 ur b
      rw [(U_double u0 u1 ur b).1, add_comp, pow_comp, pow_comp, mul_add, map_add]
      omega
end Subring

section Doubling
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
include se so hm

lemma doubled_kernel {a : ℕ} {R : ℤ[X]} (ker : ∀ j ≤ 4*a, 4 ∣ M (X^(j+1)*R)) :
    ∀ j ≤ 4*(2*a), 4 ∣ M (X^(j+1)*(X*R.comp (X^2))) := by
  intro j hj
  rcases Nat.even_or_odd j with ⟨i,h⟩ | ⟨i,h⟩
  · rw [← two_mul] at h
    subst j
    have p := (decimate se so hm (X^(i+1)*R)).1
    rw [mul_comp, pow_comp, X_comp] at p
    rw [show X^(2*i+1)*(X*R.comp (X^2)) = (X^2)^(i+1)*R.comp (X^2) by ring, p]
    exact ker _ (by omega)
  · subst j
    have p := (decimate se so hm (X^(i+1)*R)).2
    rw [mul_comp, pow_comp, X_comp] at p
    rw [show X^(2*i+1+1)*(X*R.comp (X^2)) = X*((X^2)^(i+1)*R.comp (X^2)) by ring, p,
        show (1+X)*(X^(i+1)*R) = X^(i+1)*R + X^(i+1+1)*R by ring, map_add]
    exact dvd_add (ker _ (by omega)) (ker _ (by omega))

lemma doubled_form (R : ℤ[X]) :
    M (X*(X*R.comp (X^2))*(X*R.comp (X^2))) = M (X*R*R) + M ((X*R)^2) := by
  have h := (decimate se so hm (X*R*R)).2
  rw [mul_comp,mul_comp,X_comp] at h
  rw [show X*(X*R.comp (X^2))*(X*R.comp (X^2)) =
    X*(X^2*R.comp (X^2)*R.comp (X^2)) by ring, h,
    show (1+X)*(X*R*R) = X*R*R+(X*R)^2 by ring, map_add]

lemma shifted_square {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2*W)
    {F R : ℤ[X]} (r : X*R = T*F - 2*(X+X^2))
    (g : 8 ∣ M ((T*F)^2) - 4) : 8 ∣ M ((X*R)^2) - 4 := by
  have x := W_even se so hm hw (X^2*F*(X+X^2))
  rw [show W*(X^2*F*(X+X^2)) = T*F*(X+X^2) by rw [ht]; ring] at x
  have y : 2 ∣ M ((X+X^2)^2) := by
    rw [show ((X:ℤ[X])+X^2)^2 = X^2+2*X^3+X^4 by ring, map_add, map_add, twice,
      hm, hm, hm, show s 4 = s 2 from se 2]
    omega
  rw [r, show (T*F-2*(X+X^2))^2 =
    (T*F)^2 + 2*(2*((X+X^2)^2 - T*F*(X+X^2))) by ring, map_add, twice, twice, map_sub]
  omega
end Doubling

lemma last_dot {M : ℤ[X] →ₗ[ℤ] ℤ} {P R : ℤ[X]} {n : ℕ}
    (hp : P.natDegree ≤ n) (hr : ∀ j < n, 16 ∣ M (X^(j+1)*R)) :
    16 ∣ M (X*P*R) - P.coeff n * M (X^(n+1)*R) := by
  rcases lt_or_eq_of_le hp with h|h
  · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul, sub_zero]
    exact dot_dvd h hr
  rw [dot_expand,h,Finset.sum_range_succ,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (hr i (Finset.mem_range.mp hi)) _

section Sixteen
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ} (hm : ∀ i : ℕ, M (X^i) = s i)
    (s1 : s 1 = 1) (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    (detect : ∀ n d : ℕ, d < n → 2 ≤ n → (∀ a, d+1 = 4*a → 4*a+2 ≤ n) →
      ∃ R : ℤ[X], R.natDegree < n ∧ ∀ j ≤ d,
        4 ∣ M (X^(j+1)*R) - (if j = d then 2 else 0))
    {K : ℕ → Prop}
    (hk : ∀ n, K n ↔ ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ j < n, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i)

include hm he in
lemma odd_form_even {R : ℤ[X]} {n : ℕ} (hn : 2 ≤ n)
    (ker : ∀ j < n, 2 ∣ M (X^(j+1)*R)) (P : ℤ[X]) :
    2 ∣ M (X*P*R) := by
  apply dot_dvd (n := P.natDegree+1) (by omega)
  exact fun j _ => cycles hm he (ker 0 (by omega)) (ker 1 (by omega)) j

include hm s1 he detect
lemma sixteen_form {a n : ℕ} (ha : 0 < a) (lo : 4*a ≤ n) (hi : n ≤ 4*a+1)
    {R : ℤ[X]} (hr : R.Monic) (dr : R.natDegree = 4*a-1)
    (ker : ∀ j < n, 4 ∣ M (X^(j+1)*R))
    {P : ℤ[X]} (hp : P.natDegree < n) (kp : ∀ j < n, 16 ∣ M (X^(j+1)*P))
    (odd : ∃ i, ¬ 2 ∣ P.coeff i) :
    (8 ∣ M (X*R*R)) ∧ (8 ∣ M ((X*P)^2) - M ((X*R)^2)) := by
  have g j (hj : j < n) : 4 ∣ M (X^(j+1)*P) := dvd_trans (by decide : (4:ℤ) ∣ 16) (kp j hj)
  obtain ⟨h,e⟩ := compare_forms hm s1 he detect ha lo hi hr dr ker hp g odd
  have z := dot_dvd hp kp
  refine ⟨by omega,?_⟩
  obtain ⟨B,w,_⟩ := halve h
  have b (j : ℕ) (hj : j < n) : 2 ∣ M (X^(j+1)*B) := by
    have r := dvd_sub (g _ hj) (ker _ hj)
    rw [← map_sub, ← mul_sub, w, mul_left_comm, twice] at r
    omega
  have r (j : ℕ) (hj : j < n) : 2 ∣ M (X^(j+1)*R) :=
    dvd_trans (by decide : (2:ℤ) ∣ 4) (ker _ hj)
  have t := odd_form_even hm he (by omega) b (X*B)
  have u := odd_form_even hm he (by omega) r (X*B)
  rw [← map_sub, show (X*P)^2-(X*R)^2 = 2*(2*(X*(X*B)*R + X*(X*B)*B)) by
      rw [show P = R+2*B by linear_combination w]; ring,
    twice, twice, map_add]
  omega

include hk
lemma sixteen_test {a n : ℕ} (ha : 0 < a) (lo : 4*a ≤ n) (hi : n ≤ 4*a+1)
    {R : ℤ[X]} (hr : R.Monic) (dr : R.natDegree = 4*a-1)
    (ker : ∀ j < n, 4 ∣ M (X^(j+1)*R)) (bad : K n) :
    8 ∣ M (X*R*R) := by
  obtain ⟨P,hp,k,o⟩ := (hk n).mp bad
  exact (sixteen_form hm s1 he detect ha lo hi hr dr ker hp k o).1

set_option maxHeartbeats 1800000 in
lemma no_neighbors {a : ℕ} (ha : 0 < a)
    {R : ℤ[X]} (hr : R.Monic) (dr : R.natDegree = 4*a-1)
    (ker : ∀ j ≤ 4*a, 4 ∣ M (X^(j+1)*R)) (norm : 8 ∣ M ((X*R)^2)-4)
    (low : K (4*a)) (high : K (4*a+1)) : False := by
  obtain ⟨P,hp,kp,op⟩ := (hk _).mp low
  obtain ⟨B,hb,kb,ob⟩ := (hk _).mp high
  have ep := (sixteen_form hm s1 he detect ha (le_refl _) (by omega) hr dr
      (fun j hj => ker j hj.le) hp kp op).2
  have eb := (sixteen_form hm s1 he detect ha (by omega) (le_refl _) hr dr
      (fun j hj => ker j (by omega)) hb kb ob).2
  have t := last_dot (show (X*P).natDegree ≤ 4*a from by
    have g := natDegree_mul_le (p := X) (q := P); rw [natDegree_X] at g; omega) kp
  have u := last_dot (show (X*B).natDegree ≤ 4*a+1 from by
    have g := natDegree_mul_le (p := X) (q := B); rw [natDegree_X] at g; omega) kb
  rw [show X*(X*P)*P = (X*P)^2 by ring] at t
  rw [show X*(X*B)*B = (X*B)^2 by ring, coeff_X_mul] at u
  have v := last_dot (show B.natDegree ≤ 4*a by omega) kp
  have w := dot_dvd (show P.natDegree < 4*a+1 by omega) kb
  rw [mul_right_comm] at w
  have v' : 16 ∣ B.coeff (4*a) * M (X^(4*a+1)*P) := by omega
  have y : ¬ 8 ∣ M (X^(4*a+1)*P) := by
    intro y
    have g := dvd_mul_of_dvd_right y ((X*P).coeff (4*a))
    omega
  have b (j : ℕ) (hj : j < 4*a+1) : 2 ∣ M (X^(j+1)*B) :=
    dvd_trans (by decide : (2:ℤ) ∣ 16) (kb _ hj)
  have x := cycles hm he (b 0 (by omega)) (b 1 (by omega)) (4*a+1)
  have f : ¬ 4 ∣ B.coeff (4*a) := by
    intro f
    have g := mul_dvd_mul f x
    omega
  rcases Int.even_or_odd (B.coeff (4*a)) with ⟨c,hc⟩ | ⟨c,hc⟩
  · have hc' : ¬ 2 ∣ c := by omega
    rw [hc,add_mul] at v'
    have hm' : 8 ∣ c*M (X^(4*a+1)*P) := by omega
    exact y ((Int.prime_two.pow_dvd_of_dvd_mul_left 3 hc' hm'))
  · have hc' : ¬ 2 ∣ B.coeff (4*a) := by omega
    have hm' : 8 ∣ B.coeff (4*a)*M (X^(4*a+1)*P) := by omega
    exact y (Int.prime_two.pow_dvd_of_dvd_mul_left 3 hc' hm')
end Sixteen

/- For n a positive multiple of four the two tests separated by
   doubling differ by 4 modulo 8. Thus both sizes in one block of
   two are automatically ruled out. -/
section Quartet
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (s0 : s 0 = 0) (s1 : s 1 = 1) (hm : ∀ i : ℕ, M (X^i) = s i)
    {K : ℕ → Prop}
    (hk : ∀ n, K n ↔ ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ j < n, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i)
include se so s0 s1 hm hk

set_option maxHeartbeats 3200000 in
lemma sparse :
    (∀ n, 2 ≤ n → K n → ∃ a, 0 < a ∧ 4*a ≤ n ∧ n ≤ 4*a+1) ∧
    (∀ a, 0 < a → ¬ (K (4*a) ∧ K (4*a+1))) ∧
    (∀ a, 0 < a → (K (4*a) ∨ K (4*a+1)) → ¬ K (8*a) ∧ ¬ K (8*a+1)) ∧
    (∃ q : ℕ → ℤ, ∀ a, 0 < a →
      (4 ∣ q a) ∧ (8 ∣ q (2*a) - q a - 4) ∧
      ((K (4*a) ∨ K (4*a+1)) → 8 ∣ q a)) := by
  let W : ℤ[X] := 1+X+X^2
  let T : ℤ[X] := X^2*W
  have hw : W = 1+X+X^2 := rfl
  have ht : T = X^2*W := rfl
  obtain ⟨U,u0,u1,ur⟩ := family 1 X
  let A : ℕ → ℤ[X] := fun a => W * (U a).comp T
  have a0 : A 0 = 0 := by simp [A,u0]
  have a1 : A 1 = W := by simp [A,u1]
  have ar (a : ℕ) : A (a+2) = T*A (a+1)+A a := by
    unfold A
    rw [ur, add_comp, mul_comp, X_comp]; ring
  let Q : ℕ → ℤ[X] := fun a => X*A a - 2*(1+X)
  have hq (a) : Q a = X*A a - 2*(1+X) := rfl
  have dq := degree_Q hw ht a0 a1 ar hq
  have m1 : M X = 1 := by simpa [s1] using hm 1
  have m2 : M (X^2) = 1 := by rw [hm, show s 2 = s 1 from se 1,s1]
  have mt : M T = 4 := by
    rw [ht,hw,show (X:ℤ[X])^2*(1+X+X^2) = X^2+X^3+X^4 by ring,
      map_add,map_add,m2,hm,hm,show s 4 = s 2 from se 2,show s 3 = s 1 + s 2 from so 1,
      show s 2 = s 1 from se 1,s1]; norm_num
  obtain ⟨test,ex⟩ := test_values se so s0 s1 hm hw ht a0 a1 ar hq
  have det := fun n d => @detectors M m1 A Q hq (fun j => (degree_A hw ht a0 a1 ar j).1)
    dq test ex n d
  have he := three se so
  have ker (a j) (hj : j ≤ 4*a) : 4 ∣ M (X^(j+1)*Q a) := by
    have g := test a j (by omega)
    rw [if_neg (by omega), sub_zero] at g
    exact g
  have four (n : ℕ) := (pow_four se so hm hw ht s0 s1 n).1
  have norm (a : ℕ) (ha : 0 < a) : 8 ∣ M ((X*Q a)^2) - 4 := by
    have t := norm_U four (double_power se so hm hw ht s0 s1)
      (odd_power se so hm hw ht s0 s1) mt u0 u1 ur a ha
    apply shifted_square se so hm hw ht _ t
    unfold Q A T
    ring
  let q (a : ℕ) := M (X*Q a*Q a)
  have zero (a : ℕ) (ha : 0 < a) (h : K (4*a) ∨ K (4*a+1)) : 8 ∣ q a := by
    obtain ⟨m,d⟩ := dq a ha
    rcases h with h|h
    · exact sixteen_test hm s1 he det hk ha le_rfl (by omega) m d
        (fun _ hj => ker _ _ hj.le) h
    · exact sixteen_test hm s1 he det hk ha (by omega) le_rfl m d
        (fun _ hj => ker _ _ (by omega)) h
  have shift (a : ℕ) (ha : 0 < a) : 8 ∣ q (2*a) - q a - 4 := by
    obtain ⟨m,d⟩ := dq a ha
    obtain ⟨m',d'⟩ := dq (2*a) (by omega)
    let P := X*(Q a).comp (X^2)
    have mp : P.Monic := monic_X.mul (m.comp (monic_X_pow 2) (by simp))
    have dp : P.natDegree = 4*(2*a)-1 := by
      unfold P
      rw [natDegree_mul (monic_X.ne_zero) (m.comp (monic_X_pow 2) (by simp)).ne_zero,
        natDegree_comp,d,natDegree_X,natDegree_X_pow]
      omega
    have po : ∃ i, ¬ 2 ∣ P.coeff i := by
      refine ⟨P.natDegree,?_⟩
      rw [coeff_natDegree,mp.leadingCoeff]; norm_num
    have y := (compare_forms hm s1 he det (show 0 < 2*a by omega) le_rfl (by omega) m' d'
      (fun _ hj => ker _ _ hj.le) (show P.natDegree < 4*(2*a) by omega)
      (fun _ hj => doubled_kernel se so hm (ker a) _ hj.le) po).2
    unfold P at y
    rw [doubled_form se so hm] at y
    have g := norm a ha
    unfold q
    omega
  refine ⟨?_,?_,?_,q,?_⟩
  · intro n hn h
    obtain ⟨P,hp,k,o⟩ := (hk _).mp h
    obtain ⟨a,ha,x,y,_⟩ := exceptional hm s1 he det hn hp
      (fun j hj => dvd_trans (by decide : (4:ℤ) ∣ 16) (k _ hj)) o
    exact ⟨a,ha,x,y⟩
  · rintro a ha ⟨h,k⟩
    exact no_neighbors hm s1 he det hk ha (dq a ha).1 (dq a ha).2 (ker a) (norm a ha) h k
  · intro a ha h
    have x := zero a ha h
    have y := shift a ha
    have g : ¬ (K (4*(2*a)) ∨ K (4*(2*a)+1)) := fun t => by
      have := zero (2*a) (by omega) t
      omega
    rw [show 4*(2*a) = 8*a by omega,not_or] at g
    exact g
  · intro a ha
    refine ⟨?_,shift a ha,zero a ha⟩
    unfold q
    exact dot_dvd (show (Q a).natDegree < 4*a by have := (dq a ha).2; omega)
      (fun _ hj => ker _ _ hj.le)
end Quartet

lemma stern_e (i : ℕ) : (stern (2*i) : ℤ) = stern i := by
  cases i with
  | zero => rfl
  | succ k =>
    rw [show 2*(k+1) = 2*k+2 by omega, stern, if_pos (by omega),
      show (2*k+2)/2 = k+1 by omega]

lemma stern_o (i : ℕ) : (stern (2*i+1) : ℤ) = (stern i : ℤ) + stern (i+1) := by
  cases i with
  | zero => simp [stern]
  | succ k =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, stern, if_neg (by omega),
      show (2*k+1+2)/2 = k+1 by omega,Nat.cast_add]

section Filter
variable {M : ℤ[X] →ₗ[ℤ] ℤ} (hm : ∀ i : ℕ, M (X^i) = (stern i : ℤ))
    {K : ℕ → Prop}
    (hk : ∀ n, K n ↔ ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ j < n, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i)
include hm hk

lemma necessary {n : ℕ} (hn : 0 < n)
    (h : (Matrix.of fun i j : Fin n => (stern (i.val+j.val+1) : ℤ)).det = 0) :
    K n := by
  obtain ⟨P,hp,g,o⟩ := primitive hm hn h
  exact (hk _).mpr ⟨P,hp,fun j hj => by simp [g j hj],o⟩

lemma size_four : K 4 := by
  let P : ℤ[X] := X^3 + X^2 - X - 2
  have d : P.natDegree < 4 := by
    have u := natDegree_add_le ((X:ℤ[X])^3) (X^2)
    have v := natDegree_sub_le ((X:ℤ[X])^3+X^2) X
    have w := natDegree_sub_le ((X:ℤ[X])^3+X^2-X) 2
    simp only [natDegree_X_pow, natDegree_X, natDegree_ofNat] at u v w
    unfold P; omega
  refine (hk 4).mpr ⟨P,d,?_,3,?_⟩
  · intro j hj
    rw [show X^(j+1)*P = X^(j+4)+X^(j+3)-X^(j+2)-2*X^(j+1) by unfold P; ring,
      map_sub,map_sub,map_add,twice,hm,hm,hm,hm]
    have h1 : (stern 1 : ℤ) = 1 := by simp [stern]
    have h2 := stern_e 1
    have h3 := stern_o 1
    have h4 := stern_e 2
    have h5 := stern_o 2
    have h6 := stern_e 3
    have h7 := stern_o 3
    norm_num at h2 h3 h4 h5 h6 h7
    interval_cases j <;> norm_num <;> omega
  · norm_num [P,coeff_X_pow,coeff_X]

/- If the modular test succeeds at an index a, all indices
   2a, 8a, 32a, ... are excluded in both unresolved classes. -/
lemma odd_doublings {a : ℕ} (ha : 0 < a) (h : K (4*a) ∨ K (4*a+1)) (j : ℕ) :
    ¬ K (8*a*4^j) ∧ ¬ K (8*a*4^j+1) := by
  obtain ⟨_,_,_,q,g⟩ := sparse stern_e stern_o (by simp [stern]) (by simp [stern]) hm hk
  have flip : ∀ j : ℕ, ¬ 8 ∣ q (2*a*4^j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero,mul_one]
      have u := (g a ha).2.1
      have v := (g a ha).2.2 h
      omega
    | succ j ih =>
      have u := (g (2*a*4^j) (by positivity)).2.1
      have v := (g (2*(2*a*4^j)) (by positivity)).2.1
      rw [show 2*a*4^(j+1) = 2*(2*(2*a*4^j)) by ring]
      omega
  rw [show 8*a*4^j = 4*(2*a*4^j) by ring, ← not_or]
  exact fun r => flip j ((g _ (by positivity)).2.2 r)

lemma powers (j : ℕ) : ¬ K (8*4^j) ∧ ¬ K (8*4^j+1) := by
  exact odd_doublings hm hk (a := 1) (by decide) (Or.inl (size_four hm hk)) j
end Filter

/-- Explicit infinite subfamilies in both hard residue classes. -/
lemma two_progressions (j n : ℕ) (e : n = 8*4^j ∨ n = 8*4^j+1) :
    (Matrix.of fun i k : Fin n => (stern (i.val+k.val+1) : ℤ)).det ≠ 0 := by
  obtain ⟨M,hm⟩ := moments (fun i => (stern i : ℤ))
  let K := fun n : ℕ => ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ l < n, 16 ∣ M (X^(l+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
  have r := powers (K := K) hm (fun _ => Iff.rfl) j
  intro h
  have hn : 0 < n := by rcases e with rfl|rfl <;> positivity
  have b := necessary (K := K) hm (fun _ => Iff.rfl) hn h
  rcases e with rfl|rfl
  · exact r.1 b
  · exact r.2 b

/-- In every quartet, at most one determinant can vanish. -/
lemma quartet (a : ℕ) (ha : 0 < a) (m n : ℕ)
    (hmemb : m ∈ ({4*a,4*a+1,8*a,8*a+1} : Finset ℕ))
    (hnemb : n ∈ ({4*a,4*a+1,8*a,8*a+1} : Finset ℕ))
    (dm : (Matrix.of fun i j : Fin m => (stern (i.val+j.val+1) : ℤ)).det = 0)
    (dn : (Matrix.of fun i j : Fin n => (stern (i.val+j.val+1) : ℤ)).det = 0) :
    m = n := by
  obtain ⟨M,hm⟩ := moments (fun i => (stern i : ℤ))
  let K := fun r : ℕ => ∃ P : ℤ[X], P.natDegree < r ∧
      (∀ l < r, 16 ∣ M (X^(l+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
  obtain ⟨_,adj,dbl,_⟩ := sparse (K := K) stern_e stern_o (by simp [stern])
    (by simp [stern]) hm (fun _ => Iff.rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmemb hnemb
  have x := necessary (K := K) hm (fun _ => Iff.rfl) (by omega : 0 < m) dm
  have y := necessary (K := K) hm (fun _ => Iff.rfl) (by omega : 0 < n) dn
  have p := adj a ha
  have q := adj (2*a) (by omega)
  rw [show 4*(2*a) = 8*a by omega] at q
  have r := dbl a ha
  clear dm dn
  rcases hmemb with rfl|rfl|rfl|rfl <;> rcases hnemb with rfl|rfl|rfl|rfl <;>
    first | rfl | exact False.elim (p ⟨x,y⟩) | exact False.elim (p ⟨y,x⟩)
          | exact False.elim (q ⟨x,y⟩) | exact False.elim (q ⟨y,x⟩)
          | exact False.elim ((r (Or.inl x)).1 y) | exact False.elim ((r (Or.inl x)).2 y)
          | exact False.elim ((r (Or.inr x)).1 y) | exact False.elim ((r (Or.inr x)).2 y)
          | exact False.elim ((r (Or.inl y)).1 x) | exact False.elim ((r (Or.inl y)).2 x)
          | exact False.elim ((r (Or.inr y)).1 x) | exact False.elim ((r (Or.inr y)).2 x)

/- K is the primitive null-vector test modulo 16. All coefficients
   may be taken modulo 16, so each instance has a finite test.
   Here M is just the moment functional of the unshifted sequence.
   The preceding lemmas rule out every n outside the two tests below,
   as well as all but at most one index in any of these quartets. -/

/-- The only surviving size in a quartet is its smallest member. -/
def H1 : Prop :=
  ∀ (M : ℤ[X] →ₗ[ℤ] ℤ), (∀ i : ℕ, M (X^i) = (stern i : ℤ)) →
    let K := fun n : ℕ => ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ l < n, 16 ∣ M (X^(l+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
    ∀ a : ℕ, 2 ≤ a →
      (∀ n ∈ ({4*a,4*a+1,8*a,8*a+1} : Finset ℕ), K n ↔ n = 4*a) →
      (Matrix.of fun i j : Fin (4*a) => (stern (i.val+j.val+1) : ℤ)).det ≠ 0

/-- The only surviving size in a quartet is its second member. -/
def H2 : Prop :=
  ∀ (M : ℤ[X] →ₗ[ℤ] ℤ), (∀ i : ℕ, M (X^i) = (stern i : ℤ)) →
    let K := fun n : ℕ => ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ l < n, 16 ∣ M (X^(l+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
    ∀ a : ℕ, 2 ≤ a →
      (∀ n ∈ ({4*a,4*a+1,8*a,8*a+1} : Finset ℕ), K n ↔ n = 4*a+1) →
      (Matrix.of fun i j : Fin (4*a+1) => (stern (i.val+j.val+1) : ℤ)).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_stern_shifted_hankel_determinants_nonvanishing.main := by
  intro h1 h2 n hn ne
  by_cases tiny : n = 1
  · subst n
    simp [stern]
  obtain ⟨M,hm⟩ := moments (fun i => (stern i : ℤ))
  let K := fun m : ℕ => ∃ P : ℤ[X], P.natDegree < m ∧
      (∀ l < m, 16 ∣ M (X^(l+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
  obtain ⟨res,adj,dbl,_⟩ := sparse (K := K) stern_e stern_o (by simp [stern])
    (by simp [stern]) hm (fun _ => Iff.rfl)
  intro h
  have b := necessary (K := K) hm (fun _ => Iff.rfl) hn h
  obtain ⟨a,ha,u,v⟩ := res n (by omega) b
  have br : K (4*a) ∨ K (4*a+1) := by
    rcases (show n = 4*a ∨ n = 4*a+1 by omega) with e|e
    · exact Or.inl (e ▸ b)
    · exact Or.inr (e ▸ b)
  obtain ⟨p,q⟩ := dbl a ha br
  have w := adj a ha
  have g : 2 ≤ a := by
    by_contra! sm
    have e : a = 1 := by omega
    subst a
    have e : n = 4*1+1 := by omega
    subst n
    exact w ⟨size_four (K := K) hm (fun _ => Iff.rfl),b⟩
  have uniq (m : ℕ) (hmem : m ∈ ({4*a,4*a+1,8*a,8*a+1} : Finset ℕ)) : K m ↔ m = n := by
    refine ⟨?_, fun e => e.symm ▸ b⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    · intro t
      by_contra r
      have e : n = 4*a+1 := by omega
      exact w ⟨t,e ▸ b⟩
    · intro t
      by_contra r
      have e : n = 4*a := by omega
      exact w ⟨e ▸ b,t⟩
    · exact fun t => False.elim (p t)
    · exact fun t => False.elim (q t)
  rcases (show n = 4*a ∨ n = 4*a+1 by omega) with rfl|rfl
  · exact h1 M hm a g uniq h
  · exact h2 M hm a g uniq h

end OMA.R_stern_shifted_hankel_determinants_nonvanishing_R1
